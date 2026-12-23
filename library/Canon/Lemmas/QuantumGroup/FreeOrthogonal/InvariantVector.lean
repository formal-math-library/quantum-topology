import Canon.Lemmas.QuantumGroup.FreeOrthogonal.HaarInstances
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.QParameter
import Canon.QuantumGroup.Corepresentation
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The invariant vectors of the square of the fundamental corepresentation of `O⁺(F)`

For admissible `F` the intertwiners from the trivial corepresentation to `u ⊗ u` are the
multiples of `t_F = ∑ i, eᵢ ⊗ F eᵢ`.

## Main results

* `FreeOrth.intertwiners_trivial_fundamental_sq`: `Mor(1, u ⊗ u) = ℂ t_F`.
* `FreeOrth.finrank_intertwiners_trivial_fundamental_sq`: it is one-dimensional.
-/

noncomputable section

namespace FreeOrth

open Matrix CompactMatrixQuantumGroup

variable {n : ℕ}

/-- The only Temperley–Lieb operators from no factor to two factors are multiples of the cup. -/
theorem TL_zero_two_le (D : CupData n) : TL D 0 2 ≤ Submodule.span ℂ {D.cupVec} := by
  have h₀ : ∀ {q : ℕ} {u u' : TMat n 0 q}, UpChain D D 0 u u' →
      (∀ hq : q = 0, castM rfl hq u = 1) ∧ ∀ hq : q = 2, castM rfl hq u = D.cupVec := by
    intro q u u' hu
    induction hu with
    | refl => exact ⟨fun hq => by simp, fun hq => absurd hq (by omega)⟩
    | step i hw ih =>
      rename_i r w w'
      refine ⟨fun hq => absurd hq (by omega), fun hq => ?_⟩
      obtain rfl : r = 0 := by omega
      obtain rfl : i = (0 : Fin 1) := Fin.ext (by have := i.isLt; omega)
      have := ih.1 rfl
      rw [castM_rfl] at this ⊢
      rw [this, Matrix.mul_one, D.cupAt_zero]
  intro x hx
  have key : ∀ a ∈ NF D D 0 2, a.1 ∈ Submodule.span ℂ {D.cupVec} := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨j, z, u, u', v, v', hu, hv, e, -⟩ := ha
      obtain rfl : j = 0 := Nat.le_zero.mp hv.le
      have e₁ := (h₀ hu).2 rfl
      have e₂ := (h₀ hv).1 rfl
      rw [castM_rfl] at e₁ e₂
      rw [e, e₁, e₂, conjTranspose_one, Matrix.mul_one]
      exact Submodule.smul_mem _ z (Submodule.subset_span rfl)
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul r a _ ha => exact Submodule.smul_mem _ r ha
  exact key (x, x) (TLPair.mem_NF rfl hx)

variable {F : GL (Fin n) ℂ}

/-- The vector `∑ i, eᵢ ⊗ F eᵢ` as a matrix from the trivial corepresentation to `u ⊗ u`. -/
def invariantVector (F : GL (Fin n) ℂ) :
    Matrix (Fin ((UnitaryCorep.fundamental (freeOrthogonal F)).tensor
        (UnitaryCorep.fundamental (freeOrthogonal F))).dim)
      (Fin (UnitaryCorep.trivial (freeOrthogonal F)).dim) ℂ :=
  Matrix.of fun p _ => (F : Matrix (Fin n) (Fin n) ℂ)
    ((finProdFinEquiv (m := n) (n := n)).symm p).2 ((finProdFinEquiv (m := n) (n := n)).symm p).1

/-- For admissible `F` the intertwiners from `1` to `u ⊗ u` are the multiples of `t_F`. -/
theorem intertwiners_trivial_fundamental_sq [NeZero n] {c : ℝ} (hF : IsAdmissibleParameter F c) :
    UnitaryCorep.intertwiners (UnitaryCorep.trivial (freeOrthogonal F))
        ((UnitaryCorep.fundamental (freeOrthogonal F)).tensor
          (UnitaryCorep.fundamental (freeOrthogonal F))) =
      Submodule.span ℂ {invariantVector F} := by
  have hc := ne_zero_of_mul_conj ((Matrix.isUnit_iff_isUnit_det _).mp F.isUnit) hF
  obtain ⟨z, hz, hD⟩ := CupData.exists_ofAdmissible_mat
    (F : Matrix (Fin n) (Fin n) ℂ) c hc hF
  have hM := isTLModel_freeOrthogonal hc hz hF hD
  set D := CupData.ofAdmissible (F : Matrix (Fin n) (Fin n) ℂ) c hc hF
  set u := (freeOrthogonal F).fund
  let e : (Fin 0 → Fin n) ≃ Fin 1 := Equiv.ofUnique _ _
  let f : (Fin 2 → Fin n) ≃ Fin (n * n) := (finTwoArrowEquiv _).trans finProdFinEquiv
  have hf : ∀ I : Fin 2 → Fin n, finProdFinEquiv.symm (f I) = (I 0, I 1) := fun I =>
    Equiv.symm_apply_apply finProdFinEquiv _
  have hw : (finKron u u).submatrix f f = wordPow u 2 := by
    ext I J
    refine (finKron_apply u u (I 0) (I 1) (J 0) (J 1)).trans ?_
    simp [wordPow_apply, List.ofFn_succ]
  have h1 : (1 : Matrix (Fin 1) (Fin 1) (freeOrthogonal F).carrier).submatrix e e =
      wordPow u 0 := by rw [wordPow_zero, Matrix.submatrix_one_equiv]
  have hval : ∀ (I : Fin 2 → Fin n) (q : Fin 1),
      invariantVector F (f I) q = (F : Matrix (Fin n) (Fin n) ℂ) (I 1) (I 0) := fun I _ =>
    congrArg (fun x : Fin n × Fin n => (F : Matrix (Fin n) (Fin n) ℂ) x.2 x.1) (hf I)
  have hvec : (invariantVector F).submatrix f e = z⁻¹ • D.cupVec := by
    ext I J
    refine (hval I (e J)).trans (Eq.symm ?_)
    rw [Matrix.smul_apply, CupData.cupVec, Matrix.of_apply, hD, Matrix.smul_apply,
      Matrix.transpose_apply, smul_eq_mul, smul_eq_mul, inv_mul_cancel_left₀ hz]
  refine le_antisymm (fun T hT => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
  · have hX := submatrix_mem_intertwiners (A := (freeOrthogonal F).carrier) e f
      (v := (1 : Matrix (Fin 1) (Fin 1) (freeOrthogonal F).carrier)) (w := finKron u u) (T := T) hT
    rw [hw, h1] at hX
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1
      (TL_zero_two_le D (hM.intertwiners_le 0 2 hX))
    refine Submodule.mem_span_singleton.2 ⟨r * z, ?_⟩
    refine Matrix.ext fun p q => ?_
    obtain ⟨I, rfl⟩ := f.surjective p
    obtain ⟨J, rfl⟩ := e.surjective q
    refine Eq.trans ?_ (congrFun (congrFun hr I) J)
    refine (congrArg ((r * z) * ·) (hval I (e J))).trans ?_
    simp [CupData.cupVec, hD, mul_assoc]
  · have hX : z⁻¹ • D.cupVec ∈ intertwiners (wordPow u 0) (wordPow u 2) :=
      hM.le_intertwiners 0 2 (Submodule.smul_mem _ _ (TLPair.cup (D := D) (D' := D)))
    rw [← hvec, ← hw, ← h1] at hX
    have h := submatrix_mem_intertwiners e.symm f.symm hX
    have hid : ((invariantVector F).submatrix f e).submatrix f.symm e.symm = invariantVector F :=
      Matrix.ext fun p q =>
        congrArg₂ (invariantVector F) (f.apply_symm_apply p) (e.apply_symm_apply q)
    simp only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] at h
    exact hid ▸ h

/-- For admissible `F` the space of intertwiners from `1` to `u ⊗ u` is one-dimensional. -/
theorem finrank_intertwiners_trivial_fundamental_sq [NeZero n] {c : ℝ}
    (hF : IsAdmissibleParameter F c) :
    Module.finrank ℂ (UnitaryCorep.intertwiners (UnitaryCorep.trivial (freeOrthogonal F))
      ((UnitaryCorep.fundamental (freeOrthogonal F)).tensor
        (UnitaryCorep.fundamental (freeOrthogonal F)))) = 1 := by
  rw [intertwiners_trivial_fundamental_sq hF]
  refine finrank_span_singleton fun h => ?_
  have hdet : IsUnit (F : Matrix (Fin n) (Fin n) ℂ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp F.isUnit
  refine hdet.ne_zero (Matrix.det_eq_zero_of_row_eq_zero (0 : Fin n) fun b => ?_)
  have h' := congrFun (congrFun h (finProdFinEquiv (b, (0 : Fin n)))) (0 : Fin 1)
  exact (congrArg (fun x : Fin n × Fin n => (F : Matrix (Fin n) (Fin n) ℂ) x.2 x.1)
    (Equiv.symm_apply_apply finProdFinEquiv (b, (0 : Fin n)))).symm.trans h'

end FreeOrth
