/-
The interior bounds at a Nahm pole.
-/
import Canon.Lemmas.Gauge.NahmPole.Frobenius
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.InteriorBound
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.SecondOrder

/-!
# The interior bounds in a window

For matrices the Frobenius inner product is an invariant pairing, and in a window the Higgs field
is `O(1/y)`.  Hence every iterated covariant derivative of it has the bound of the scaling.

## Main results

* `KapustinWitten.StatementNotions.IsPoleWindow.exists_covIter_bound`: the bounds in a window.
-/

open Set Filter Topology
open scoped ContDiff Matrix Matrix.Norms.Frobenius

noncomputable section

namespace KapustinWitten.StatementNotions

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {t : Fin 3 → Matrix n n ℂ} {ε : ℝ} {Ω : Set Coord} {e : Coord → Matrix (Fin 4) (Fin 4) ℝ}
  {A Φ : Coord → Fin 4 → Matrix n n ℂ}

/-- The Frobenius inner product pairs invariantly in a window. -/
theorem IsPoleWindow.exists_isInvariantPairing (h : IsPoleWindow G t ε Ω e A Φ)
    (hG : Gauge.IsCompactSimpleUnitaryGroup G) :
    ∃ B : Matrix n n ℂ →L[ℝ] Matrix n n ℂ →L[ℝ] ℝ,
      IsInvariantPairing Ω (frameComp e A) B := by
  let _ := Gauge.frobeniusInner n
  refine ⟨innerSL ℝ, fun x y => real_inner_comm y x, fun x => real_inner_self_eq_norm_sq x,
    fun z hz a x y => ?_⟩
  have hmem : frameComp e A z a ∈ Submodule.span ℝ (Gauge.lieAlgebra G) :=
    Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ (h.mem z hz μ).1
  exact Gauge.re_trace_commutator (Gauge.conjTranspose_eq_neg_of_mem_lieAlgebra hG.mem_unitaryGroup
    ((Gauge.mem_span_lieAlgebra_iff hG.isClosed).1 hmem))

/-- The Higgs field of a window is `O(1/y)`. -/
theorem IsPoleWindow.exists_frameComp_bound (h : IsPoleWindow G t ε Ω e A Φ) {K : Set Coord}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ, ∀ z ∈ K ∩ upperPart, ∀ b, z 3 * ‖frameComp e Φ z b‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.bound K hK hKΩ
  have hg : ∀ (b : Fin 4), ContinuousOn
      (fun z : Coord => ∑ μ, |(e z)⁻¹ μ b| * (|C| * |z 3| ^ ε +
        ‖∑ a : Fin 3, e z a.castSucc μ • t a‖)) K := fun b => by
    refine continuousOn_finsetSum _ fun μ _ => ((h.contDiffOn_inv μ b).continuousOn.mono
      hKΩ).abs.mul ((continuousOn_const.mul ((continuous_apply 3).abs.continuousOn.rpow_const
        fun z _ => Or.inr h.exponent.le)).add (ContinuousOn.norm ?_))
    exact continuousOn_finsetSum _ fun a _ =>
      ((h.coframe _ μ).continuousOn.mono hKΩ).smul continuousOn_const
  choose L hL using fun b => hK.exists_bound_of_continuousOn (hg b)
  refine ⟨∑ b, |L b|, fun z hz b => le_trans ?_
    (Finset.single_le_sum (fun b _ => abs_nonneg (L b)) (Finset.mem_univ b))⟩
  have hy : 0 < z 3 := hz.2
  refine le_trans ?_ (le_trans (le_abs_self _)
    ((Real.norm_eq_abs _).ge.trans ((hL b z hz.1).trans (le_abs_self _))))
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hy.le).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [norm_smul, Real.norm_eq_abs, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h1 := (hC z hz μ).2
  have h2 : ‖Φ z μ‖ ≤ ‖Φ z μ - poleForm t e z μ‖ + ‖poleForm t e z μ‖ := by
    simpa using norm_add_le (Φ z μ - poleForm t e z μ) (poleForm t e z μ)
  have h3 : z 3 * ‖poleForm t e z μ‖ = ‖∑ a : Fin 3, e z a.castSucc μ • t a‖ := by
    rw [poleForm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hy, ← mul_assoc,
      mul_inv_cancel₀ hy.ne', one_mul]
  have h4 : z 3 * (C * z 3 ^ (ε - 1)) ≤ |C| * |z 3| ^ ε := by
    rw [abs_of_pos hy, Real.rpow_sub_one hy.ne', mul_left_comm, mul_div_cancel₀ _ hy.ne']
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hy.le ε)
  calc z 3 * ‖Φ z μ‖ ≤ z 3 * (C * z 3 ^ (ε - 1)) + z 3 * ‖poleForm t e z μ‖ :=
        (mul_le_mul_of_nonneg_left (h2.trans (add_le_add h1 le_rfl)) hy.le).trans_eq (mul_add _ _ _)
    _ ≤ _ := add_le_add h4 h3.le

/-- **Interior bounds in a window**: `D^l Φ = O(y^(-|l|-1))` in the frame. -/
theorem IsPoleWindow.exists_covIter_bound (h : IsPoleWindow G t ε Ω e A Φ)
    (hG : Gauge.IsCompactSimpleUnitaryGroup G) (l : List (Fin 4)) (b : Fin 4) {K : Set Coord}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ, ∀ z ∈ K ∩ upperPart,
      ‖covIter (fun w => (e w)⁻¹) (frameComp e A) l (fun w => frameComp e Φ w b) z‖ ≤
        C * z 3 ^ (-(l.length : ℝ) - 1) := by
  obtain ⟨B, hB⟩ := h.exists_isInvariantPairing hG
  exact h.isInteriorSystem.exists_covIter_bound hB
    (fun K hK hKΩ => h.exists_frameComp_bound hK hKΩ) l b hK hKΩ

end KapustinWitten.StatementNotions

end
