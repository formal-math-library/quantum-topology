import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StabilisationFunctor
import Canon.Other.Proofs.LinkHomology.Soergel.GradedBimodule
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Bimodules and the factorizations that stabilise them

A presentation of a graded bimodule is a factorization, exact above level `0`, whose level `0` maps
onto the bimodule with the image of the lowering part as kernel, the external variables acting
from the left or from the right. A map of bimodules has a unique lift up to homotopy, which gives
an additive functor from presented bimodules to `hmf_w`.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

open GradedFreeModule MatrixFactorization MatrixFactorization.LevelGrading

variable {σ : Type} {r : ℕ}

/-- The operators of the external variables on bimodules: `inl i` is `x_i` from the left and
`inr i` is `x_i` from the right. -/
def sideAction (side : σ → Fin r ⊕ Fin r) : MvPolynomial σ ℚ →ₐ[ℚ] EnvelopingRing ℚ r :=
  aeval fun i => Sum.elim leftVar rightVar (side i)

/-- A monomial raises the degree by twice its degree. -/
lemma sideAction_monomial_smul_mem (side : σ → Fin r ⊕ Fin r) (B : GradedBimodule ℚ r)
    (a : σ →₀ ℕ) (c : ℚ) {d : ℤ} {x : B.carrier} (hx : x ∈ B.grading d) :
    sideAction side (monomial a c) • x ∈ B.grading (d + 2 * (a.degree : ℤ)) := by
  induction a using Finsupp.induction generalizing c with
  | zero =>
    rw [monomial_zero', ← algebraMap_eq, AlgHom.commutes, algebraMap_smul]
    simpa using Submodule.smul_mem _ c hx
  | single_add i j a hi hj ih =>
    clear hi hj
    induction j with
    | zero => simpa using ih c
    | succ j ihj =>
      have hmul : (monomial (Finsupp.single i (j + 1) + a) c : MvPolynomial σ ℚ) =
          X i * monomial (Finsupp.single i j + a) c := by
        rw [X, monomial_mul, one_mul, Finsupp.single_add, add_comm (Finsupp.single i j), add_assoc]
      rw [hmul, map_mul, mul_smul]
      have hdeg : (Finsupp.single i (j + 1) + a).degree = (Finsupp.single i j + a).degree + 1 := by
        simp only [map_add, Finsupp.degree_single]
        omega
      rw [hdeg, Nat.cast_succ, mul_add, mul_one, ← add_assoc]
      rw [sideAction, aeval_X]
      cases side i with
      | inl l => exact B.leftVar_smul_mem l ihj
      | inr l => exact B.rightVar_smul_mem l ihj

/-- A presentation of a graded bimodule by a factorization in `hmf_w` that stabilises it: level
`0` maps onto the bimodule with kernel the image of the lowering part, which is exact above
level `0`. -/
structure Presentation (side : σ → Fin r ⊕ Fin r) (n : ℕ) (w : MvPolynomial σ ℚ) where
  /-- The bimodule. -/
  bimodule : GradedBimodule ℚ r
  /-- The factorization. -/
  factorization : MatrixFactorization n w
  /-- Its levels. -/
  levels : LevelGrading factorization
  isExact : levels.IsExact
  offset_eq : levels.offset = 0
  hasFiniteCohomology : factorization.HasFiniteCohomology
  /-- The projection of level `0` to the bimodule. -/
  proj : factorization.Carrier →+ bimodule.carrier
  proj_smul : ∀ (p : MvPolynomial σ ℚ) v, proj (p • v) = sideAction side p • proj v
  proj_basis_mem : ∀ i, levels.level i = 0 →
    proj (factorization.basis i) ∈ bimodule.grading (factorization.degree i)
  proj_surjective : ∀ x : bimodule.carrier,
    ∃ v ∈ factorization.levelPart levels.level 0, proj v = x
  proj_lower : ∀ i, levels.level i = 1 → proj (levels.lower (factorization.basis i)) = 0
  proj_ker : ∀ v ∈ factorization.levelPart levels.level 0, proj v = 0 →
    v ∈ LinearMap.range levels.lower

namespace Presentation

variable {side : σ → Fin r ⊕ Fin r} {n : ℕ} {w : MvPolynomial σ ℚ}

instance : Category (Presentation side n w) where
  Hom P Q := P.bimodule ⟶ Q.bimodule
  id P := 𝟙 P.bimodule
  comp f g := f ≫ g

instance : Preadditive (Presentation side n w) where
  homGroup P Q := inferInstanceAs (AddCommGroup (P.bimodule ⟶ Q.bimodule))
  add_comp P Q R f f' g := Preadditive.add_comp P.bimodule Q.bimodule R.bimodule f f' g
  comp_add P Q R f g g' := Preadditive.comp_add P.bimodule Q.bimodule R.bimodule f g g'

/-- The bimodule that is presented, as a functor. -/
@[simps]
def forget : Presentation side n w ⥤ GradedBimodule ℚ r where
  obj P := P.bimodule
  map f := f

instance : (forget (side := side) (n := n) (w := w)).Additive where

instance : (forget (side := side) (n := n) (w := w)).Full where
  map_surjective f := ⟨f, rfl⟩

instance : (forget (side := side) (n := n) (w := w)).Faithful where

variable (P Q : Presentation side n w)

/-- The projection of a combination of basis vectors of level `0`. -/
lemma proj_mem_iSup {v : P.factorization.Carrier}
    (hv : v ∈ P.factorization.levelPart P.levels.level 0) {S : Set ℤ}
    (h : ∀ j m, (P.factorization.basis.repr v j).coeff m ≠ 0 →
      2 * (m.degree : ℤ) + P.factorization.degree j ∈ S) :
    P.proj v ∈ ⨆ e ∈ S, P.bimodule.grading e := by
  rw [← P.factorization.basis.linearCombination_repr v, Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun j hj => ?_
  rw [P.proj_smul, ← (P.factorization.basis.repr v j).support_sum_monomial_coeff, map_sum,
    Finset.sum_smul]
  refine Submodule.sum_mem _ fun m hm => ?_
  refine Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem (h j m ?_) ?_)
  · exact mem_support_iff.1 hm
  · rw [add_comm]
    exact sideAction_monomial_smul_mem side _ m _
      (P.proj_basis_mem j (mem_levelPart.1 hv j (Finsupp.mem_support_iff.1 hj)))

/-- A homogeneous element of the bimodule is the projection of a homogeneous vector. -/
lemma exists_homogeneous_preimage {x : P.bimodule.carrier} {d : ℤ}
    (hx : x ∈ P.bimodule.grading d) :
    ∃ v ∈ P.factorization.levelPart P.levels.level 0,
      IsHomogeneousVector (M := P.factorization.toGradedFreeModule) v d 0 ∧ P.proj v = x := by
  obtain ⟨v, hv, rfl⟩ := P.proj_surjective x
  set v' := P.factorization.vectorPart d 0 v with hv'
  have hv'l : v' ∈ P.factorization.levelPart P.levels.level 0 := vectorPart_mem_levelPart hv d 0
  refine ⟨v', hv'l, isHomogeneousVector_vectorPart _ _ _, ?_⟩
  have h₁ : P.proj v' ∈ P.bimodule.grading d := by
    have h := P.proj_mem_iSup hv'l (S := {d}) fun j m hm =>
      (isHomogeneousVector_vectorPart d 0 v j m hm).2
    simpa using h
  have h₂ : P.proj (v - v') ∈ ⨆ e ∈ ({d}ᶜ : Set ℤ), P.bimodule.grading e := by
    refine P.proj_mem_iSup (Submodule.sub_mem _ hv hv'l) fun j m hm hd => hm ?_
    have hlev : P.factorization.parity j = 0 := by
      rw [P.levels.parity_eq, P.offset_eq, add_zero,
        mem_levelPart.1 (Submodule.sub_mem _ hv hv'l) j ?_, Int.cast_zero]
      exact fun h0 => hm (by rw [h0, coeff_zero])
    have hd' : 2 * (m.degree : ℤ) + P.factorization.degree j = d := hd
    rw [map_sub, Finsupp.sub_apply, hv', repr_vectorPart, ← lcoeff_apply, map_sub, lcoeff_apply,
      lcoeff_apply, coeff_coordinatePart,
      if_pos ⟨hlev, hd'⟩, sub_self]
  refine (sub_eq_zero.1 ?_).symm
  rw [← map_sub]
  refine Submodule.disjoint_def.1 (P.bimodule.isInternal.submodule_iSupIndep d) _ ?_ ?_
  · rw [map_sub]
    exact Submodule.sub_mem _ hx h₁
  · simpa [iSup_and] using h₂

variable {P Q}

/-- A map of bimodules on homogeneous representatives of the basis vectors of level `0`. -/
lemma exists_representative (f : P ⟶ Q) (i : P.factorization.Index) :
    ∃ y ∈ Q.factorization.levelPart Q.levels.level 0,
      IsHomogeneousVector (M := Q.factorization.toGradedFreeModule) y
          (P.factorization.degree i + 0) (P.factorization.parity i + 0) ∧
        (P.levels.level i = 0 →
          Q.proj y = GradedBimodule.Hom.toLinearMap f (P.proj (P.factorization.basis i))) := by
  by_cases hi : P.levels.level i = 0
  · obtain ⟨y, hyl, hyh, hy⟩ :=
      Q.exists_homogeneous_preimage (GradedBimodule.Hom.map_mem f (P.proj_basis_mem i hi))
    refine ⟨y, hyl, ?_, fun _ => hy⟩
    rw [add_zero, add_zero, P.levels.parity_eq, P.offset_eq, hi, Int.cast_zero, add_zero]
    exact hyh
  · exact ⟨0, Submodule.zero_mem _, isHomogeneousVector_zero _ _, fun h => absurd h hi⟩

/-- The map in level `0` of a map of bimodules, on chosen representatives. -/
def representative (f : P ⟶ Q) :
    P.factorization.Carrier →ₗ[MvPolynomial σ ℚ] Q.factorization.Carrier :=
  P.factorization.basis.constr (MvPolynomial σ ℚ) fun i => (exists_representative f i).choose

/-- The chosen representatives are representatives. -/
lemma representative_spec (f : P ⟶ Q) (i : P.factorization.Index) :
    representative f (P.factorization.basis i) ∈ Q.factorization.levelPart Q.levels.level 0 ∧
      IsHomogeneousVector (M := Q.factorization.toGradedFreeModule)
          (representative f (P.factorization.basis i))
          (P.factorization.degree i + 0) (P.factorization.parity i + 0) ∧
        (P.levels.level i = 0 → Q.proj (representative f (P.factorization.basis i)) =
          GradedBimodule.Hom.toLinearMap f (P.proj (P.factorization.basis i))) := by
  rw [representative, Module.Basis.constr_basis]
  exact (exists_representative f i).choose_spec

/-- On level `0` a map that induces a map of bimodules on the basis induces it. -/
lemma proj_apply_of_mem (f : P ⟶ Q)
    (g : P.factorization.Carrier →ₗ[MvPolynomial σ ℚ] Q.factorization.Carrier)
    (h : ∀ i, P.levels.level i = 0 → Q.proj (g (P.factorization.basis i)) =
      GradedBimodule.Hom.toLinearMap f (P.proj (P.factorization.basis i)))
    {v : P.factorization.Carrier} (hv : v ∈ P.factorization.levelPart P.levels.level 0) :
    Q.proj (g v) = GradedBimodule.Hom.toLinearMap f (P.proj v) := by
  rw [← P.factorization.basis.linearCombination_repr v, Finsupp.linearCombination_apply,
    Finsupp.sum]
  simp only [map_sum, map_smul, P.proj_smul, Q.proj_smul]
  exact Finset.sum_congr rfl fun i hi => congrArg _
    (h i (mem_levelPart.1 hv i (Finsupp.mem_support_iff.1 hi)))

/-- The projection of a representative of a vector of level `0`. -/
lemma proj_representative (f : P ⟶ Q) {v : P.factorization.Carrier}
    (hv : v ∈ P.factorization.levelPart P.levels.level 0) :
    Q.proj (representative f v) = GradedBimodule.Hom.toLinearMap f (P.proj v) :=
  proj_apply_of_mem f _ (fun i hi => (representative_spec f i).2.2 hi) hv

/-- Representatives are in level `0`. -/
lemma representative_mem (f : P ⟶ Q) (v : P.factorization.Carrier) :
    representative f v ∈ Q.factorization.levelPart Q.levels.level 0 := by
  rw [← P.factorization.basis.linearCombination_repr v, Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (representative_spec f j).1

/-- A vector of level `0` lowered from level `1`. -/
lemma lower_mem_levelPart_zero {i : P.factorization.Index} (hi : P.levels.level i = 1) :
    P.levels.lower (P.factorization.basis i) ∈ P.factorization.levelPart P.levels.level 0 := by
  have h := P.levels.lower_mem (basis_mem_levelPart i)
  rwa [hi, sub_self] at h

variable (side n w)

/-- The data of the stabilisation of presented bimodules. -/
def stabilisationData : StabilisationData n w (Presentation side n w) where
  obj P := P.factorization
  hasFiniteCohomology P := P.hasFiniteCohomology
  grading P := P.levels
  offset := 0
  offset_eq P := P.offset_eq
  isExact P := P.isExact
  bottom := representative
  bottom_isHomogeneous f := isHomogeneousMap_of_basis fun i => (representative_spec f i).2.1
  bottom_mem f i _ := (representative_spec f i).1
  bottom_lower {P Q} f i hi := Q.proj_ker _ (representative_mem f _) (by
    rw [proj_representative f (lower_mem_levelPart_zero hi), P.proj_lower i hi, map_zero])
  bottom_id P i hi := P.proj_ker _
    (Submodule.sub_mem _ (representative_mem _ _) (hi ▸ basis_mem_levelPart i)) (by
      rw [map_sub, (representative_spec _ i).2.2 hi]
      exact sub_self _)
  bottom_comp {P Q R} f g i hi := R.proj_ker _
    (Submodule.sub_mem _ (representative_mem _ _) (representative_mem _ _)) (by
      rw [map_sub, (representative_spec _ i).2.2 hi,
        proj_representative g (representative_spec f i).1, (representative_spec f i).2.2 hi]
      exact sub_self _)
  bottom_add {P Q} f g i hi := Q.proj_ker _
    (Submodule.sub_mem _ (representative_mem _ _)
      (Submodule.add_mem _ (representative_mem _ _) (representative_mem _ _))) (by
      rw [map_sub, map_add, (representative_spec _ i).2.2 hi, (representative_spec _ i).2.2 hi,
        (representative_spec _ i).2.2 hi]
      exact sub_self _)

/-- The stabilisation: a presented bimodule goes to its factorization and a map to the class of
its lifts. -/
def stabilisation : Presentation side n w ⥤ HMF n w :=
  (stabilisationData side n w).functor

instance : (stabilisation side n w).Additive :=
  inferInstanceAs (stabilisationData side n w).functor.Additive

variable {side n w}

/-- A map of factorizations that induces a map of bimodules in level `0` represents its
stabilisation. -/
lemma stabilisation_map {f : P ⟶ Q} {g : P.factorization ⟶ Q.factorization}
    (hr : RaisesBy P.levels.level Q.levels.level g.1 0)
    (h0 : ∀ i, P.levels.level i = 0 →
      Q.proj (levelComponent P.levels.level Q.levels.level g.1 0 (P.factorization.basis i)) =
        GradedBimodule.Hom.toLinearMap f (P.proj (P.factorization.basis i))) :
    (stabilisation side n w).map f =
      ObjectProperty.homMk ((CategoryTheory.Quotient.functor _).map g) := by
  refine (stabilisationData side n w).functor_map_eq f g hr fun i hi => Q.proj_ker _ ?_ ?_
  · have h := levelComponent_apply_mem (ν := P.levels.level) (μ := Q.levels.level) (f := g.1)
      (s := 0) (basis_mem_levelPart i)
    rw [show P.levels.level i + 0 = 0 from by rw [add_zero]; exact hi] at h
    exact Submodule.sub_mem _ h (representative_mem f _)
  · exact (map_sub Q.proj _ _).trans (sub_eq_zero.2
      ((h0 i hi).trans ((representative_spec f i).2.2 hi).symm))

end Presentation

end Canon.LinkHomology.KhovanovRozansky
