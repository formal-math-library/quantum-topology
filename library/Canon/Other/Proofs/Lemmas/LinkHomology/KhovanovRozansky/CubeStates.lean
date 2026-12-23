import Canon.Other.Proofs.Lemmas.LinkHomology.ComplexDecomposition
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.RowOperations
import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.TangleComplex

/-!
# The complex of a marked diagram as a cube of states

Without markless circles the terms of `C(D)` are the sums over resolutions of one Koszul
factorization each, with the quantum shift in its degree, and the differential has the maps at
one crossing with their cube signs as its entries.
-/

noncomputable section

open CategoryTheory

namespace Canon.LinkHomology.KhovanovRozansky

open GradedFreeModule MatrixFactorization
open Canon.Lemmas.LinkHomology (StateDecomposition)

namespace MatrixFactorization

variable {σ : Type} {n : ℕ} {w : MvPolynomial σ ℚ} {M N P : MatrixFactorization n w}
  {hM : M.HasFiniteCohomology} {hN : N.HasFiniteCohomology} {hP : P.HasFiniteCohomology}

/-- The class in `hmf_w` of a map of factorizations with finite cohomology. -/
abbrev HMF.mapOfHom (hM : M.HasFiniteCohomology) (hN : N.HasFiniteCohomology) (g : M ⟶ N) :
    (⟨⟨M⟩, hM⟩ : HMF n w) ⟶ ⟨⟨N⟩, hN⟩ :=
  ObjectProperty.homMk ((CategoryTheory.Quotient.functor (homotopic n w)).map g)

lemma HMF.mapOfHom_comp (g : M ⟶ N) (g' : N ⟶ P) :
    HMF.mapOfHom hM hP (g ≫ g') = HMF.mapOfHom hM hN g ≫ HMF.mapOfHom hN hP g' :=
  ObjectProperty.hom_ext _ ((CategoryTheory.Quotient.functor _).map_comp g g')

variable (hM hN) in
/-- Taking classes is additive. -/
def HMF.mapOfHomAdd : (M ⟶ N) →+ ((⟨⟨M⟩, hM⟩ : HMF n w) ⟶ ⟨⟨N⟩, hN⟩) :=
  AddMonoidHom.mk' (HMF.mapOfHom hM hN) fun _ _ => ObjectProperty.hom_ext _ rfl

end MatrixFactorization

namespace Marking

variable {b : ℕ} {D : VirtualTangleDiagram b} (μ : Marking D) (n : ℕ) {ε : Fin b → Bool}
  (hε : D.isInward = ε)

/-- The Koszul factorization of a resolution with the quantum shift in its degree. -/
def stateFactorization (s : Finset (Fin D.numCrossings)) :
    MatrixFactorization n (boundaryPotential n ε) :=
  koszulFactorization (μ.first n s) (μ.second s) (μ.rowDegree n s)
    (-(s.card : ℤ) + quantumShift D n s) (hε ▸ μ.sum_first_mul_second n s)
    (fun r => (μ.hasTotalDegree_rows n s r).1) fun r => (μ.hasTotalDegree_rows n s r).2

lemma stateFactorization_hasFiniteCohomology (s : Finset (Fin D.numCrossings)) :
    (μ.stateFactorization n hε s).HasFiniteCohomology :=
  hasFiniteCohomology_koszul n (μ.X_pow_mem_entryIdeal n s)

/-- The object of `hmf_w` of a resolution. -/
def stateObj (s : Finset (Fin D.numCrossings)) : HMF n (boundaryPotential n ε) :=
  ⟨⟨μ.stateFactorization n hε s⟩, μ.stateFactorization_hasFiniteCohomology n hε s⟩

/-- The map at the crossing `c` into the resolution `t`, as a map of factorizations. -/
def stateEdge (t : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings) (hc : EndsAt D t c) :
    μ.stateFactorization n hε (symmDiff t {c}) ⟶ μ.stateFactorization n hε t :=
  ⟨LinearMap.restrictScalars (M := Finset (Fin μ.numRows) → μ.Ring)
      (M₂ := Finset (Fin μ.numRows) → μ.Ring) (MvPolynomial (Fin b) ℚ) (μ.neighbourMap n t c),
    fun u v m h => by
      obtain ⟨h₁, h₂⟩ := μ.neighbourMap_isHomogeneousMap n t c u v m h
      have hq := quantumShift_symmDiff n hc
      refine ⟨h₁, ?_⟩
      simp only [stateFactorization, koszulFactorization, koszulModule] at h₂ ⊢
      omega,
    LinearMap.ext fun v => μ.neighbourMap_koszulDifferential n t c v⟩

variable [IsEmpty μ.MarklessCircle]

/-- The summand of a resolution. -/
def stateSummand (s : Finset (Fin D.numCrossings)) (l : ℤ) (h : height D s = l) :
    μ.Summand n l :=
  (⟨s, h⟩, isEmptyElim)

lemma eq_stateSummand {l : ℤ} (x : μ.Summand n l) : x = μ.stateSummand n x.1.1 l x.1.2 :=
  Prod.ext rfl (Subsingleton.elim _ _)

/-- A summand is the factorization of its resolution. -/
def summandIso (s : Finset (Fin D.numCrossings)) (l : ℤ) (h : height D s = l) :
    μ.stateFactorization n hε s ≅ μ.summand n hε l (μ.stateSummand n s l h) where
  hom := ⟨LinearMap.id, fun u v m hm => by
      obtain ⟨h₁, h₂⟩ :=
        isHomogeneousMap_id (M := (μ.stateFactorization n hε s).toGradedFreeModule) u v m hm
      refine ⟨?_, ?_⟩
      · show _ + (Fintype.card μ.MarklessCircle : ZMod 2) = _
        rw [Fintype.card_eq_zero, Nat.cast_zero, add_zero]
        exact h₁
      · simp only [summand, stateSummand, shift, circleDegree, Finset.univ_eq_empty,
          Finset.sum_empty, stateFactorization, koszulPart, koszulFactorization, koszulModule]
          at h₂ ⊢
        omega,
    (congrArg (· ∘ₗ LinearMap.id) ((shift_differential _ _ _).trans
      (if_pos (by rw [Fintype.card_eq_zero, Nat.cast_zero])))).trans rfl⟩
  inv := ⟨LinearMap.id, fun u v m hm => by
      obtain ⟨h₁, h₂⟩ :=
        isHomogeneousMap_id (M := (μ.stateFactorization n hε s).toGradedFreeModule) u v m hm
      refine ⟨?_, ?_⟩
      · show _ = _ + (Fintype.card μ.MarklessCircle : ZMod 2) + 0
        rw [Fintype.card_eq_zero, Nat.cast_zero, add_zero]
        exact h₁
      · simp only [summand, stateSummand, shift, circleDegree, Finset.univ_eq_empty,
          Finset.sum_empty, stateFactorization, koszulPart, koszulFactorization, koszulModule]
          at h₂ ⊢
        omega,
    Eq.symm ((congrArg (LinearMap.id ∘ₗ ·) ((shift_differential _ _ _).trans
      (if_pos (by rw [Fintype.card_eq_zero, Nat.cast_zero])))).trans rfl)⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The inclusion of a resolution into its term. -/
def stateIncl (s : Finset (Fin D.numCrossings)) (l : ℤ) (h : height D s = l) :
    μ.stateFactorization n hε s ⟶ MatrixFactorization.pi (μ.summand n hε l) :=
  piLift _ fun y => if e : μ.stateSummand n s l h = y then
    (μ.summandIso n hε s l h).hom ≫ eqToHom (congrArg (μ.summand n hε l) e)
  else 0

/-- The projection of a term to a resolution. -/
def stateProj (s : Finset (Fin D.numCrossings)) (l : ℤ) (h : height D s = l) :
    MatrixFactorization.pi (μ.summand n hε l) ⟶ μ.stateFactorization n hε s :=
  piProj (μ.summand n hε l) (μ.stateSummand n s l h) ≫
    (μ.summandIso n hε s l h).inv

lemma stateIncl_piProj (s : Finset (Fin D.numCrossings)) (l : ℤ) (h : height D s = l) :
    μ.stateIncl n hε s l h ≫ piProj (μ.summand n hε l) (μ.stateSummand n s l h) =
      (μ.summandIso n hε s l h).hom := by
  rw [stateIncl, piLift_piProj, dif_pos rfl, eqToHom_refl, Category.comp_id]

lemma stateIncl_piProj_ne (s : Finset (Fin D.numCrossings)) (l : ℤ) (h : height D s = l)
    (y : μ.Summand n l) (hy : μ.stateSummand n s l h ≠ y) :
    μ.stateIncl n hε s l h ≫ piProj (μ.summand n hε l) y = 0 := by
  rw [stateIncl, piLift_piProj, dif_neg hy]

lemma stateSummand_inj {s t : Finset (Fin D.numCrossings)} {l : ℤ} {h : height D s = l}
    {h' : height D t = l} (e : μ.stateSummand n s l h = μ.stateSummand n t l h') : s = t :=
  congrArg (fun x => x.1.1) e

lemma stateIncl_proj_self (s : Finset (Fin D.numCrossings)) (l : ℤ) (h : height D s = l) :
    μ.stateIncl n hε s l h ≫ μ.stateProj n hε s l h = 𝟙 _ := by
  rw [stateProj, ← Category.assoc, stateIncl_piProj, Iso.hom_inv_id]

lemma stateIncl_proj_ne (s t : Finset (Fin D.numCrossings)) (l : ℤ) (h : height D s = l)
    (h' : height D t = l) (hst : s ≠ t) :
    μ.stateIncl n hε s l h ≫ μ.stateProj n hε t l h' = 0 := by
  rw [stateProj, ← Category.assoc,
    stateIncl_piProj_ne _ _ _ _ _ _ _ fun e => hst (μ.stateSummand_inj n e), Limits.zero_comp]

lemma sum_stateProj_incl (l : ℤ) :
    ∑ s : {s : Finset (Fin D.numCrossings) // height D s = l},
      μ.stateProj n hε s.1 l s.2 ≫ μ.stateIncl n hε s.1 l s.2 = 𝟙 _ := by
  refine hom_pi_ext fun y => ?_
  obtain ⟨s, hs, rfl⟩ : ∃ s hs, y = μ.stateSummand n s l hs := ⟨_, _, μ.eq_stateSummand n y⟩
  rw [Preadditive.sum_comp, Finset.sum_eq_single ⟨s, hs⟩ ?_ (by simp), Category.id_comp]
  · rw [Category.assoc, stateIncl_piProj, stateProj, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  · intro t _ ht
    rw [Category.assoc, stateIncl_piProj_ne _ _ _ _ _ _ _ fun e => ht
      (Subtype.ext (μ.stateSummand_inj n e)), Limits.comp_zero]

/-- `C(D)` decomposed into its resolutions. -/
def cubeStates :
    StateDecomposition (μ.cubeComplex n hε) (height D) (μ.stateObj n hε) where
  incl s l h := HMF.mapOfHom _ _ (μ.stateIncl n hε s l h)
  proj s l h := HMF.mapOfHom _ _ (μ.stateProj n hε s l h)
  incl_proj_self s l h := (HMF.mapOfHom_comp _ _).symm.trans
    ((congrArg (HMF.mapOfHom _ _) (μ.stateIncl_proj_self n hε s l h)).trans
      (ObjectProperty.hom_ext _ ((CategoryTheory.Quotient.functor _).map_id _)))
  incl_proj_ne s t l h h' hst := (HMF.mapOfHom_comp _ _).symm.trans
    ((congrArg (HMF.mapOfHom _ _) (μ.stateIncl_proj_ne n hε s t l h h' hst)).trans
      (map_zero (HMF.mapOfHomAdd _ _)))
  total l := (Finset.sum_congr rfl fun _ _ => (HMF.mapOfHom_comp _ _).symm).trans
    ((map_sum (HMF.mapOfHomAdd _ _) _ _).symm.trans
      ((congrArg (HMF.mapOfHomAdd _ _) (μ.sum_stateProj_incl n hε l)).trans
        (ObjectProperty.hom_ext _ ((CategoryTheory.Quotient.functor _).map_id _))))

lemma cubeStates_entry (s t : Finset (Fin D.numCrossings)) (l : ℤ) (h : height D s = l)
    (h' : height D t = l + 1) :
    (μ.cubeStates n hε).entry s t l h h' = HMF.mapOfHom _ _
      (μ.stateIncl n hε s l h ≫ μ.cubeDifferential n hε l ≫ μ.stateProj n hε t (l + 1) h') := by
  simp only [StateDecomposition.entry, cubeStates, cubeComplex, CochainComplex.of_d]
  exact ((HMF.mapOfHom_comp (hN := μ.chains_hasFiniteCohomology n hε l) _ _).trans
    (congrArg _
      (HMF.mapOfHom_comp (hN := μ.chains_hasFiniteCohomology n hε (l + 1)) _ _))).symm

/-- The value of an entry before passing to classes. -/
lemma stateEntry_apply (s t : Finset (Fin D.numCrossings)) (l : ℤ) (h : height D s = l)
    (h' : height D t = l + 1) (v : Finset (Fin μ.numRows) → μ.Ring) :
    (μ.stateIncl n hε s l h ≫ μ.cubeDifferential n hε l ≫ μ.stateProj n hε t (l + 1) h').1 v =
      ∑ c, if EndsAt D t c ∧ symmDiff t {c} = s then
        edgeSign D t c • μ.neighbourMap n t c v else 0 := by
  refine (cubeMap_apply μ n hε l _ (μ.stateSummand n t (l + 1) h')).trans
    (Finset.sum_congr rfl fun c _ => ?_)
  by_cases hc : EndsAt D t c
  · have hl : height D (symmDiff t {c}) = l := by linarith [height_symmDiff hc, h']
    refine (dif_pos hc).trans ?_
    by_cases hs : symmDiff t {c} = s
    · subst hs
      rw [if_pos ⟨hc, rfl⟩]
      exact congrArg (fun g => edgeSign D t c • μ.neighbourMap n t c g)
        (LinearMap.congr_fun (congrArg Subtype.val
          (μ.stateIncl_piProj n hε (symmDiff t {c}) l h)) v)
    · rw [if_neg fun e => hs e.2]
      refine (congrArg (fun g => edgeSign D t c • μ.neighbourMap n t c g)
        (LinearMap.congr_fun (congrArg Subtype.val (μ.stateIncl_piProj_ne n hε s l h
          (μ.stateSummand n (symmDiff t {c}) l hl)
          fun e => hs (μ.stateSummand_inj n e).symm)) v)).trans ?_
      show edgeSign D t c • μ.neighbourMap n t c 0 = 0
      rw [map_zero, smul_zero]
  · exact (dif_neg hc).trans (if_neg fun e => hc e.1).symm

/-- The entry between neighbours is the map at their crossing with its sign. -/
theorem cubeStates_entry_edge (t : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings)
    (hc : EndsAt D t c) (l : ℤ) (h : height D (symmDiff t {c}) = l) (h' : height D t = l + 1) :
    (μ.cubeStates n hε).entry (symmDiff t {c}) t l h h' =
      edgeSign D t c • HMF.mapOfHom (μ.stateFactorization_hasFiniteCohomology n hε _)
        (μ.stateFactorization_hasFiniteCohomology n hε t) (μ.stateEdge n hε t c hc) := by
  refine (μ.cubeStates_entry n hε _ t l h h').trans ?_
  refine Eq.trans (congrArg (HMF.mapOfHom _ _) (?_ : _ = edgeSign D t c • μ.stateEdge n hε t c hc))
    (map_zsmul (HMF.mapOfHomAdd _ _) _ _)
  refine MatrixFactorization.hom_ext (LinearMap.ext fun v => ?_)
  refine (μ.stateEntry_apply n hε _ t l h h' v).trans ?_
  rw [Finset.sum_eq_single c ?_ (by simp), if_pos ⟨hc, rfl⟩]
  · rfl
  · intro d _ hd
    refine if_neg fun e => hd ?_
    have hmem := Finset.ext_iff.1 (symmDiff_right_injective t e.2) d
    simpa using hmem

/-- The entry between resolutions that are not neighbours vanishes. -/
theorem cubeStates_entry_eq_zero (s t : Finset (Fin D.numCrossings)) (l : ℤ)
    (h : height D s = l) (h' : height D t = l + 1)
    (hst : ∀ c, EndsAt D t c → symmDiff t {c} ≠ s) :
    (μ.cubeStates n hε).entry s t l h h' = 0 := by
  refine (μ.cubeStates_entry n hε s t l h h').trans ?_
  refine Eq.trans ?_ (map_zero (HMF.mapOfHomAdd (μ.stateFactorization_hasFiniteCohomology n hε s)
    (μ.stateFactorization_hasFiniteCohomology n hε t)))
  refine congrArg (HMF.mapOfHom (μ.stateFactorization_hasFiniteCohomology n hε s)
    (μ.stateFactorization_hasFiniteCohomology n hε t)) ?_
  exact MatrixFactorization.hom_ext (LinearMap.ext fun v =>
    (μ.stateEntry_apply n hε s t l h h' v).trans
      (Finset.sum_eq_zero fun c _ => if_neg fun e => hst c e.1 e.2))

end Marking

end Canon.LinkHomology.KhovanovRozansky
