/-
Small p-DG algebras and modules for examples.
-/
import Canon.Algebra.PDG.Module
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Data.Matrix.Basis
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Small p-DG algebras and modules

Over `𝔽₂` at `p = 2`, `δ = 1`: the field, the dual numbers, the module of the dual numbers with
differential `ε`, the matrices of size two with zero differential; over any ring of
characteristic `p`: the polynomials in a variable of degree `2` with `∂ x = x²`.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace PDG

namespace Fixture

/-- The field with two elements. -/
abbrev K := ZMod 2

section Pieces

variable {V : Type} [AddCommGroup V] [_root_.Module K V] (P Q : Submodule K V)

/-- Two pieces, in the degrees `0` and `1`. -/
def pieces (i : ℤ) : Submodule K V :=
  if i = 0 then P else if i = 1 then Q else ⊥

/-- Two complementary pieces form a grading. -/
theorem isInternal_pieces (h : IsCompl P Q) : DirectSum.IsInternal (pieces P Q) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_def.2 fun i => ?_)
    (eq_top_iff.2 (h.sup_eq_top ▸ sup_le (le_iSup_of_le 0 ?_) (le_iSup_of_le 1 ?_)))
  · rcases eq_or_ne i 0 with rfl | h0
    · refine Disjoint.mono_right (iSup₂_le fun j hj => ?_) (show Disjoint (pieces P Q 0) Q by
        simpa [pieces] using h.disjoint)
      simp only [pieces, hj, if_false]
      split_ifs <;> simp
    · rcases eq_or_ne i 1 with rfl | h1
      · refine Disjoint.mono_right (iSup₂_le fun j hj => ?_) (show Disjoint (pieces P Q 1) P by
          simpa [pieces] using h.disjoint.symm)
        simp only [pieces, hj, if_false]
        split_ifs <;> simp
      · simp [pieces, h0, h1]
  · simp [pieces]
  · simp [pieces]

end Pieces

/-- `𝔽₂` as a p-DG algebra, in degree `0` with zero differential. -/
abbrev baseAlg : Alg K 2 1 where
  carrier := K
  grading := pieces ⊤ ⊥
  d := 0
  isPDGAlgebra :=
    { graded :=
        { one_mem := Submodule.mem_top
          mul_mem := fun i j a b ha hb => by
            rcases eq_or_ne i 0 with rfl | hi
            · rcases eq_or_ne j 0 with rfl | hj
              · exact Submodule.mem_top
              · simp [pieces, hj] at hb
                simp [hb]
            · simp [pieces, hi] at ha
              simp [ha] }
      isInternal := isInternal_pieces _ _ isCompl_top_bot
      leibniz := fun a b => by simp
      map_mem := fun i a _ => zero_mem _
      pow_eq_zero := by simp }

/-- The zero module over a p-DG algebra. -/
abbrev zeroMod (A : Alg K 2 1) : Mod A where
  carrier := PUnit
  grading _ := ⊥
  d := 0
  isInternal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_def.2 fun _ => disjoint_bot_left) (Subsingleton.elim _ _)
  smul_mem _ _ _ _ _ _ := by simp
  map_mem _ _ _ := by simp
  leibniz _ _ := Subsingleton.elim _ _
  pow_eq_zero := Subsingleton.elim _ _

/-- The one-dimensional complex in degree `0`. -/
abbrev pointMod : Mod baseAlg where
  carrier := K
  isModule := inferInstanceAs (_root_.Module K K)
  isScalarTower := inferInstanceAs (IsScalarTower K K K)
  grading := pieces ⊤ ⊥
  d := 0
  isInternal := isInternal_pieces _ _ isCompl_top_bot
  smul_mem := baseAlg.isPDGAlgebra.graded.mul_mem
  map_mem _ _ _ := zero_mem _
  leibniz a m := (zero_add _).symm.trans (by simp [baseAlg])
  pow_eq_zero := by simp

/-- The morphism from the zero module. -/
def fromZero {A : Alg K 2 1} (M : Mod A) : zeroMod A ⟶ M :=
  ⟨0, fun _ _ _ => zero_mem _, fun _ => by simp⟩

/-- The dual numbers over `𝔽₂`. -/
abbrev D := TrivSqZeroExt K K

/-- The scalars and the multiples of `ε` in the dual numbers form the pieces of a grading, in the
degrees `0` and `1`. -/
def dualGrading : ℤ → Submodule K D :=
  pieces (LinearMap.ker (TrivSqZeroExt.sndHom K K))
    (LinearMap.ker (TrivSqZeroExt.fstHom K K K).toLinearMap)

/-- Membership in the pieces of the dual numbers. -/
theorem mem_dualGrading {i : ℤ} {x : D} :
    x ∈ dualGrading i ↔ (x.fst ≠ 0 → i = 0) ∧ (x.snd ≠ 0 → i = 1) := by
  rcases eq_or_ne i 0 with rfl | h0
  · simp [dualGrading, pieces]
  · rcases eq_or_ne i 1 with rfl | h1
    · simp [dualGrading, pieces]
    · simp only [dualGrading, pieces, h0, h1, if_false, imp_false, not_not, Submodule.mem_bot]
      exact TrivSqZeroExt.ext_iff

/-- The pieces of the dual numbers form a grading. -/
theorem isInternal_dualGrading : DirectSum.IsInternal dualGrading := by
  refine isInternal_pieces _ _ (IsCompl.of_eq ?_ (eq_top_iff.2 fun x _ => ?_))
  · refine eq_bot_iff.2 fun x hx => ?_
    obtain ⟨h₁, h₂⟩ := Submodule.mem_inf.1 hx
    exact (Submodule.mem_bot K).2 (TrivSqZeroExt.ext (by simpa using h₂) (by simpa using h₁))
  · rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq x]
    exact Submodule.add_mem_sup (by simp) (by simp)

/-- The dual numbers as a p-DG algebra with zero differential. -/
abbrev dualAlg : Alg K 2 1 where
  carrier := D
  grading := dualGrading
  d := 0
  isPDGAlgebra :=
    { graded :=
        { one_mem := mem_dualGrading.2 (by simp)
          mul_mem := fun i j a b ha hb => by
            rw [mem_dualGrading] at ha hb ⊢
            refine ⟨fun h => ?_, fun h => ?_⟩
            · rw [TrivSqZeroExt.fst_mul] at h
              rw [ha.1 (left_ne_zero_of_mul h), hb.1 (right_ne_zero_of_mul h), add_zero]
            · rw [TrivSqZeroExt.snd_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
                smul_eq_mul] at h
              rcases eq_or_ne ((a : D).fst * (b : D).snd) 0 with h' | h'
              · rw [h', zero_add] at h
                rw [ha.2 (left_ne_zero_of_mul h), hb.1 (right_ne_zero_of_mul h), add_zero]
              · rw [ha.1 (left_ne_zero_of_mul h'), hb.2 (right_ne_zero_of_mul h'), zero_add] }
      isInternal := isInternal_dualGrading
      leibniz := fun a b => by simp
      map_mem := fun i a _ => zero_mem _
      pow_eq_zero := by simp }

/-- The dual numbers with the differential `ε`. -/
abbrev twistMod : Mod dualAlg where
  carrier := D
  isModule := inferInstanceAs (_root_.Module D D)
  isScalarTower := inferInstanceAs (IsScalarTower K D D)
  grading := dualGrading
  d := LinearMap.mulLeft K DualNumber.eps
  isInternal := isInternal_dualGrading
  smul_mem := dualAlg.isPDGAlgebra.graded.mul_mem
  map_mem i m hm := by
    have h := dualAlg.isPDGAlgebra.graded.mul_mem
      (show (DualNumber.eps : D) ∈ dualGrading 1 from mem_dualGrading.2 (by simp)) hm
    rwa [add_comm] at h
  leibniz a m := by
    show DualNumber.eps * ((a : D) * m) = (0 : D) * m + (a : D) * (DualNumber.eps * m)
    ring
  pow_eq_zero := LinearMap.ext fun x => by
    simp [pow_two, ← mul_assoc]

/-- The action of an element of the algebra on a module. -/
def smulOf {A : Alg K 2 1} (M : Mod A) (a : A.carrier) (m : M.carrier) : M.carrier :=
  a • m

/-- The matrices of size two over `𝔽₂`. -/
abbrev M₂ := Matrix (Fin 2) (Fin 2) K

/-- The degree of the entry `(r, s)` is `s - r`. -/
def matGrading (i : ℤ) : Submodule K M₂ where
  carrier := {a | ∀ r s : Fin 2, a r s ≠ 0 → ((s : ℕ) : ℤ) - (r : ℕ) = i}
  zero_mem' := by simp
  add_mem' {a b} ha hb r s h := by
    rcases eq_or_ne (a r s) 0 with h' | h'
    · exact hb r s (by simpa [h'] using h)
    · exact ha r s h'
  smul_mem' c a ha r s h := ha r s fun h' => h (by simp [h'])

/-- The matrix units are homogeneous. -/
theorem single_mem_matGrading (r s : Fin 2) (c : K) :
    Matrix.single r s c ∈ matGrading (((s : ℕ) : ℤ) - (r : ℕ)) := fun r' s' h => by
  rw [Matrix.single_apply] at h
  split_ifs at h with h'
  · rw [h'.1, h'.2]
  · exact absurd rfl h

/-- The pieces of the matrices form a grading. -/
theorem isInternal_matGrading : DirectSum.IsInternal matGrading := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_def.2 fun i => ?_)
    (eq_top_iff.2 fun a _ => ?_)
  · let P : Submodule K M₂ :=
      { carrier := {a | ∀ r s : Fin 2, ((s : ℕ) : ℤ) - (r : ℕ) = i → a r s = 0}
        zero_mem' := by simp
        add_mem' := fun ha hb r s h => by simp [ha r s h, hb r s h]
        smul_mem' := fun c a ha r s h => by simp [ha r s h] }
    have hle : ⨆ (j) (_ : j ≠ i), matGrading j ≤ P := iSup₂_le fun j hj a ha r s h =>
      by_contra fun h' => hj ((ha r s h').symm.trans h)
    refine Disjoint.mono_right hle (Submodule.disjoint_def.2 fun a ha hP =>
      Matrix.ext fun r s => ?_)
    exact by_contra fun h' => h' (hP r s (ha r s h'))
  · rw [Matrix.matrix_eq_sum_single a]
    exact Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun s _ =>
      Submodule.mem_iSup_of_mem _ (single_mem_matGrading r s _)

/-- The matrices of size two as a p-DG algebra with zero differential. -/
abbrev matAlg : Alg K 2 1 where
  carrier := M₂
  grading := matGrading
  d := 0
  isPDGAlgebra :=
    { graded :=
        { one_mem := fun r s h => by
            rw [Matrix.one_apply] at h
            split_ifs at h with h'
            · simp [h']
            · exact absurd rfl h
          mul_mem := fun i j a b ha hb r s h => by
            rw [Matrix.mul_apply] at h
            obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
            have := ha r t (left_ne_zero_of_mul ht)
            have := hb t s (right_ne_zero_of_mul ht)
            omega }
      isInternal := isInternal_matGrading
      leibniz := fun a b => by simp
      map_mem := fun i a _ => zero_mem _
      pow_eq_zero := by simp }

section Poly

variable (k : Type) [CommRing k]

/-- The derivation of `k[X]` with `∂ X = X²`. -/
def polyDif : MvPolynomial (Fin 1) k →ₗ[k] MvPolynomial (Fin 1) k :=
  (mkDerivation k fun i => (X i : MvPolynomial (Fin 1) k) ^ 2).toLinearMap

/-- The grading of `k[X]` in which `X` has degree `2`. -/
def polyGrading : ℤ → Submodule k (MvPolynomial (Fin 1) k) :=
  weightedHomogeneousSubmodule k fun _ : Fin 1 => (2 : ℤ)

/-- `∂ (c X^e) = e c X^(e+1)`. -/
theorem polyDif_monomial (e : ℕ) (c : k) :
    polyDif k (monomial (Finsupp.single 0 e) c) =
      monomial (Finsupp.single 0 (e + 1)) ((e : k) * c) := by
  simp only [polyDif, Derivation.coeFn_coe, mkDerivation_monomial]
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp
  rw [Finsupp.sum_single_index (by simp)]
  simp [X_pow_eq_monomial, monomial_mul, smul_monomial, mul_comm]
  congr 2
  ext
  simp [Fin.default_eq_zero]
  omega

/-- Every exponent vector of one variable is `single 0 e`. -/
theorem eq_single (s : Fin 1 →₀ ℕ) : s = Finsupp.single 0 (s 0) :=
  Finsupp.ext fun i => by rw [Subsingleton.elim i 0, Finsupp.single_eq_same]

/-- The iterates of `∂` on a monomial. -/
theorem polyDif_pow_monomial (m e : ℕ) (c : k) :
    (polyDif k ^ m) (monomial (Finsupp.single 0 e) c) =
      monomial (Finsupp.single 0 (e + m)) (((e.ascFactorial m : ℕ) : k) * c) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih, polyDif_monomial, Nat.ascFactorial_succ, add_assoc]
    congr 1
    push_cast
    ring

/-- The properties of `∂` other than nilpotency. -/
theorem polyDif_spec :
    SetLike.GradedMonoid (polyGrading k) ∧ DirectSum.IsInternal (polyGrading k) ∧
      IsLeibniz (polyDif k) ∧ ∀ i, ∀ a ∈ polyGrading k i, polyDif k a ∈ polyGrading k (i + 2) := by
  let _ : GradedAlgebra (polyGrading k) := weightedGradedAlgebra k _
  refine ⟨(weightedGradedAlgebra k fun _ : Fin 1 => (2 : ℤ)).toGradedMonoid,
    DirectSum.Decomposition.isInternal (polyGrading k), fun a b => ?_, fun i a ha => ?_⟩
  · simp only [polyDif, Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul]
    ring
  · rw [a.as_sum, map_sum]
    refine Submodule.sum_mem _ fun s hs => ?_
    have hw : Finsupp.weight (fun _ : Fin 1 => (2 : ℤ)) s = i :=
      ha (mem_support_iff.1 hs)
    rw [eq_single s, polyDif_monomial]
    refine (mem_weightedHomogeneousSubmodule _ _ _ _).2 ?_
    refine isWeightedHomogeneous_monomial _ _ _ ?_
    rw [eq_single s] at hw
    rw [← hw]
    simp [Finsupp.weight_single]

/-- Example. In characteristic `p` the polynomials in one variable with `∂ X = X²` are a p-DG
algebra of degree `2`. -/
theorem isPDGAlgebra_polyDif (p : ℕ) [Fact p.Prime] [CharP k p] :
    IsPDGAlgebra p 2 (polyGrading k) (polyDif k) := by
  obtain ⟨hg, hi, hl, hm⟩ := polyDif_spec k
  refine ⟨hg, hi, hl, hm, LinearMap.ext fun a => ?_⟩
  rw [a.as_sum, map_sum, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [eq_single s, polyDif_pow_monomial]
  have hdvd : p ∣ (s 0).ascFactorial p :=
    (Nat.dvd_factorial (Fact.out : p.Prime).pos le_rfl).trans (Nat.factorial_dvd_ascFactorial _ _)
  rw [(CharP.cast_eq_zero_iff k p _).2 hdvd]
  simp

end Poly

end Fixture

end PDG

end
