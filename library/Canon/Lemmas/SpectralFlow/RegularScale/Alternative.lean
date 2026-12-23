/-
The Fredholm alternative for operators of order one on smooth sections.
-/
import Canon.Lemmas.SpectralFlow.RegularScale.Regularity
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-!
# The Fredholm alternative on smooth sections

Let `T` be solvable on the space `S` of smooth sections, let every point that lies in all orders of
its scale be smooth, and let `Q` be bounded in every high order.  If `T - Q`, which need not be
symmetric, is injective, then it is onto and its inverse raises the order by one.

## Main results

* `SpectralFlow.SolvableOperator.surjective_sub_of_injective`: injective operators are onto.
* `SpectralFlow.SolvableOperator.exists_norm_embed_le_of_injective`: their inverses are bounded.
-/

open Module UniformSpace

noncomputable section

namespace SpectralFlow.SolvableOperator

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  (hT : SolvableOperator T)
  (hcore : ∀ x : Completion S, (∀ n, x ∈ (hT.inclusion ^ n).range) → ∃ s : S, (s : _) = x)
  {Q : End ℝ S} {k : ℕ} (hQ : ∀ n, k ≤ n → hT.IsScaleBounded n n Q)
  (hinj : Function.Injective (T - Q))

include hcore hQ hinj

/-- The extension of an injective operator to the orders `k + 1` and `k` is invertible, and it
reflects smooth sections. -/
private theorem exists_units_of_injective : ∃ F : (Completion S →L[ℝ] Completion S)ˣ,
    (∀ v, (F : Completion S →L[ℝ] Completion S) (hT.embed (k + 1) v) = hT.embed k ((T - Q) v)) ∧
      ∀ z w, (F : Completion S →L[ℝ] Completion S) z = hT.embed k w →
        ∃ v, hT.embed (k + 1) v = z := by
  set C : Completion S →L[ℝ] Completion S :=
    (scaleMap (hQ k le_rfl) - hT.shiftConst • ContinuousLinearMap.id ℝ (Completion S)).comp
      hT.inclusion with hC
  have hCz (z : Completion S) : C z =
      scaleMap (hQ k le_rfl) (hT.inclusion z) - hT.shiftConst • hT.inclusion z := rfl
  have hF (v : S) : hT.embed (k + 1) v - C (hT.embed (k + 1) v) = hT.embed k ((T - Q) v) := by
    rw [hCz, inclusion_embed, scaleMap_embed, LinearMap.sub_apply, map_sub, ← hT.baseMap_embed,
      baseMap_eq]
    simp [inclusion_embed]
    abel
  have hcomm (n : ℕ) (y : Completion S) : scaleMap (hQ k le_rfl) ((hT.inclusion ^ n) y) =
      (hT.inclusion ^ n) (scaleMap (hQ (k + n) (Nat.le_add_right k n)) y) :=
    DFunLike.congr_fun (ext_embed (hT := hT) (m := k + n)
      (f := (scaleMap (hQ k le_rfl)).comp (hT.inclusion ^ n))
      (f' := (hT.inclusion ^ n).comp (scaleMap (hQ (k + n) (Nat.le_add_right k n)))) fun u => by
        simp only [ContinuousLinearMap.comp_apply, inclusion_pow_embed, scaleMap_embed]) y
  have hreg {z : Completion S} {w : S} (h : z - C z = hT.embed k w) :
      ∃ v, hT.embed (k + 1) v = z := by
    have h1 (n : ℕ) : z ∈ (hT.inclusion ^ n).range := by
      induction n with
      | zero => exact ⟨z, rfl⟩
      | succ n ih =>
        obtain ⟨y, hy⟩ := ih
        have hy' : hT.inclusion z = (hT.inclusion ^ (n + 1)) y := by
          rw [← hy, pow_succ']
          rfl
        refine ⟨hT.embed (k + (n + 1)) w + (scaleMap (hQ (k + (n + 1)) (Nat.le_add_right _ _)) y -
          hT.shiftConst • y), ?_⟩
        rw [ContinuousLinearMap.coe_coe, map_add, inclusion_pow_embed, ← h, map_sub, map_smul,
          ← hcomm, ← hy', hCz]
        abel
    obtain ⟨s, rfl⟩ := hcore z h1
    exact ⟨(hT.shiftEquiv ^ (k + 1)).symm s, by rw [embed_apply, LinearEquiv.apply_symm_apply]⟩
  have hK : IsCompactOperator C := hT.isCompactOperator_inclusion.clm_comp
    (scaleMap (hQ k le_rfl) - hT.shiftConst • ContinuousLinearMap.id ℝ (Completion S))
  obtain ⟨F, hF'⟩ := (hK.hasEigenvalue_or_mem_resolventSet one_ne_zero).resolve_left fun h => by
    obtain ⟨z, hz, hz0⟩ := h.exists_hasEigenvector
    have h2 : z - C z = hT.embed k 0 := by
      rw [map_zero, sub_eq_zero]
      simpa using (End.mem_eigenspace_iff.1 hz).symm
    obtain ⟨v, rfl⟩ := hreg h2
    rw [hF] at h2
    exact hz0 (by rw [hinj ((hT.embed_injective k h2).trans (map_zero _).symm), map_zero])
  have hFz (z : Completion S) : (F : Completion S →L[ℝ] Completion S) z = z - C z := by
    rw [hF']
    simp
  exact ⟨F, fun v => (hFz _).trans (hF v), fun z w h => hreg ((hFz z).symm.trans h)⟩

/-- **The Fredholm alternative** on smooth sections: an operator which is solvable up to a term of
order zero is onto if it is injective. -/
theorem surjective_sub_of_injective : Function.Surjective (T - Q) := by
  obtain ⟨F, hF, hreg⟩ := hT.exists_units_of_injective hcore hQ hinj
  intro w
  have h1 : (↑F * ↑F⁻¹ : Completion S →L[ℝ] Completion S) (hT.embed k w) = hT.embed k w := by
    rw [F.mul_inv]
    rfl
  obtain ⟨v, hv⟩ := hreg _ _ h1
  exact ⟨v, hT.embed_injective k (by rw [← hF, hv]; exact h1)⟩

/-- The inverse of an injective operator raises the order by one. -/
theorem exists_norm_embed_le_of_injective :
    ∃ C : ℝ, ∀ v, ‖hT.embed (k + 1) v‖ ≤ C * ‖hT.embed k ((T - Q) v)‖ := by
  obtain ⟨F, hF, -⟩ := hT.exists_units_of_injective hcore hQ hinj
  refine ⟨‖(↑F⁻¹ : Completion S →L[ℝ] Completion S)‖, fun v => ?_⟩
  have h1 : (↑F⁻¹ * ↑F : Completion S →L[ℝ] Completion S) (hT.embed (k + 1) v) =
      hT.embed (k + 1) v := by
    rw [F.inv_mul]
    rfl
  rw [← hF]
  conv_lhs => rw [← h1]
  exact (↑F⁻¹ : Completion S →L[ℝ] Completion S).le_opNorm _

end SpectralFlow.SolvableOperator
