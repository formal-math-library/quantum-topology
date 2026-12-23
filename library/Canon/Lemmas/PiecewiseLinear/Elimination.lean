import Mathlib.Data.Sign.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Tactic.Linarith

/-!
# Elimination of coordinates

The signs of finitely many affine functionals on a product `V × W` that can be had over a point of
`W` depend only on the signs of finitely many affine functionals at this point (Fourier and
Motzkin).

## Main results

* `PiecewiseLinear.exists_functionals_snd`
-/

open Finset SignType

namespace PiecewiseLinear

/-- A real number lies among finitely many others as a given one does among numbers in the same
order. -/
theorem exists_sign_sub_eq {ι : Type*} (S : Finset ι) {r s : ι → ℝ}
    (h : ∀ i ∈ S, ∀ j ∈ S, sign (r i - r j) = sign (s i - s j)) (x : ℝ) :
    ∃ y : ℝ, ∀ i ∈ S, sign (x - r i) = sign (y - s i) := by
  classical
  by_cases hx : ∃ i ∈ S, r i = x
  · obtain ⟨i, hi, rfl⟩ := hx
    exact ⟨s i, fun j hj => h i hi j hj⟩
  push Not at hx
  obtain ⟨y, hlo, hhi⟩ := Order.exists_between_finsets ((S.filter (r · < x)).image s)
    ((S.filter (x < r ·)).image s) (by
      simp only [mem_image, mem_filter]
      rintro _ ⟨i, ⟨hi, hix⟩, rfl⟩ _ ⟨j, ⟨hj, hjx⟩, rfl⟩
      have := h i hi j hj
      rwa [sign_neg (sub_neg.2 (hix.trans hjx)), eq_comm, sign_eq_neg_one_iff, sub_neg] at this)
  refine ⟨y, fun i hi => ?_⟩
  rcases lt_or_gt_of_ne (hx i hi) with h' | h'
  · rw [sign_pos (sub_pos.2 h'),
      sign_pos (sub_pos.2 (hlo _ (mem_image_of_mem s (mem_filter.2 ⟨hi, h'⟩))))]
  · rw [sign_neg (sub_neg.2 h'),
      sign_neg (sub_neg.2 (hhi _ (mem_image_of_mem s (mem_filter.2 ⟨hi, h'⟩))))]

variable {V W P : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup P] [Module ℝ P]

/-- **Elimination of one direction.**  The signs of some functionals on a line of the direction `e`
are determined by the signs of finitely many combinations of them that are constant on it. -/
theorem exists_functionals_line (Λ : Finset (P →ᵃ[ℝ] ℝ)) (e : P) :
    ∃ M : Finset (P →ᵃ[ℝ] ℝ), (M : Set (P →ᵃ[ℝ] ℝ)) ⊆ Submodule.span ℝ (Λ : Set (P →ᵃ[ℝ] ℝ)) ∧
      (∀ μ ∈ M, μ.linear e = 0) ∧ ∀ p q : P, (∀ μ ∈ M, sign (μ p) = sign (μ q)) →
        ∃ t : ℝ, ∀ ℓ ∈ Λ, sign (ℓ p) = sign (ℓ (q + t • e)) := by
  classical
  let Λ' := Λ.filter fun ℓ => ℓ.linear e ≠ 0
  let d : (P →ᵃ[ℝ] ℝ) → (P →ᵃ[ℝ] ℝ) := fun ℓ => (ℓ.linear e)⁻¹ • ℓ
  have hd {ℓ : P →ᵃ[ℝ] ℝ} (hℓ : ℓ ∈ Λ') : d ℓ ∈ Submodule.span ℝ (Λ : Set (P →ᵃ[ℝ] ℝ)) :=
    Submodule.smul_mem _ _ (Submodule.subset_span (mem_of_mem_filter ℓ hℓ))
  refine ⟨Λ.filter (fun ℓ => ℓ.linear e = 0) ∪ (Λ' ×ˢ Λ').image fun x => d x.2 - d x.1,
    fun μ hμ => ?_, fun μ hμ => ?_, fun p q h => ?_⟩
  · rcases mem_union.1 hμ with hμ | hμ
    · exact Submodule.subset_span (mem_of_mem_filter μ hμ)
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hμ
      exact sub_mem (hd (mem_product.1 hx).2) (hd (mem_product.1 hx).1)
  · rcases mem_union.1 hμ with hμ | hμ
    · exact (mem_filter.1 hμ).2
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hμ
      simp [d, inv_mul_cancel₀ (mem_filter.1 (mem_product.1 hx).1).2,
        inv_mul_cancel₀ (mem_filter.1 (mem_product.1 hx).2).2]
  · obtain ⟨t, ht⟩ := exists_sign_sub_eq Λ' (r := fun ℓ => -d ℓ p) (s := fun ℓ => -d ℓ q)
      (fun i hi j hj => by
        have := h _ (mem_union_right _ (mem_image.2 ⟨(i, j), mem_product.2 ⟨hi, hj⟩, rfl⟩))
        simpa [neg_add_eq_sub] using this) 0
    refine ⟨t, fun ℓ hℓ => ?_⟩
    have hline : ℓ (q + t • e) = ℓ q + t * ℓ.linear e := by
      rw [add_comm, ← vadd_eq_add, ℓ.map_vadd, map_smul, smul_eq_mul, vadd_eq_add, add_comm]
    rw [hline]
    by_cases he : ℓ.linear e = 0
    · rw [he, mul_zero, add_zero]
      exact h ℓ (mem_union_left _ (mem_filter.2 ⟨hℓ, he⟩))
    · have h1 : ℓ p = ℓ.linear e * (0 - -d ℓ p) := by simp [d, mul_inv_cancel_left₀ he]
      have h2 : ℓ q + t * ℓ.linear e = ℓ.linear e * (t - -d ℓ q) := by
        simp only [d, AffineMap.coe_smul, Pi.smul_apply, smul_eq_mul, sub_neg_eq_add, mul_add,
          mul_inv_cancel_left₀ he]
        ring
      rw [h1, h2, sign_mul, sign_mul, ht ℓ (mem_filter.2 ⟨hℓ, he⟩)]

/-- **Elimination of finitely many directions.** -/
theorem exists_functionals_span (B : Finset P) (Λ : Finset (P →ᵃ[ℝ] ℝ)) :
    ∃ M : Finset (P →ᵃ[ℝ] ℝ), (M : Set (P →ᵃ[ℝ] ℝ)) ⊆ Submodule.span ℝ (Λ : Set (P →ᵃ[ℝ] ℝ)) ∧
      (∀ μ ∈ M, ∀ e ∈ B, μ.linear e = 0) ∧ ∀ p q : P, (∀ μ ∈ M, sign (μ p) = sign (μ q)) →
        ∃ u ∈ Submodule.span ℝ (B : Set P), ∀ ℓ ∈ Λ, sign (ℓ p) = sign (ℓ (q + u)) := by
  classical
  induction B using Finset.induction_on generalizing Λ with
  | empty => exact ⟨Λ, Submodule.subset_span, by simp, fun p q h => ⟨0, zero_mem _, by simpa⟩⟩
  | insert e B _ ih =>
    obtain ⟨M, hM, hMe, h⟩ := exists_functionals_line Λ e
    obtain ⟨N, hN, hNB, h'⟩ := ih M
    have he : ∀ μ ∈ Submodule.span ℝ (M : Set (P →ᵃ[ℝ] ℝ)), μ.linear e = 0 := fun μ hμ => by
      induction hμ using Submodule.span_induction with
      | mem μ hμ => exact hMe μ hμ
      | zero => simp
      | add μ ν _ _ h h' => simp [h, h']
      | smul c μ _ h => simp [h]
    refine ⟨N, hN.trans (Submodule.span_le.2 hM), fun μ hμ => (forall_mem_insert _ _ _).2
      ⟨he μ (hN hμ), hNB μ hμ⟩, fun p q hpq => ?_⟩
    · obtain ⟨u, hu, hpu⟩ := h' p q hpq
      obtain ⟨t, ht⟩ := h p (q + u) hpu
      refine ⟨u + t • e, add_mem (Submodule.span_mono (by simp) hu)
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))), fun ℓ hℓ => ?_⟩
      rw [ht ℓ hℓ, add_assoc]

/-- **Elimination of a factor.**  Over two points of `W` at which finitely many functionals have the
same signs, some given functionals on `V × W` take the same signs. -/
theorem exists_functionals_snd [Module.Finite ℝ V] (Λ : Finset (V × W →ᵃ[ℝ] ℝ)) :
    ∃ M : Finset (W →ᵃ[ℝ] ℝ), ∀ x y y', (∀ μ ∈ M, sign (μ y) = sign (μ y')) →
      ∃ x', ∀ ℓ ∈ Λ, sign (ℓ (x, y)) = sign (ℓ (x', y')) := by
  classical
  obtain ⟨B, hB⟩ := (Module.Finite.fg_top : (⊤ : Submodule ℝ V).FG)
  obtain ⟨M, -, hMB, h⟩ := exists_functionals_span (B.image (LinearMap.inl ℝ V W)) Λ
  have hM : ∀ μ ∈ M, ∀ x y, μ (x, y) = μ (0, y) := fun μ hμ x y => by
    have h0 : μ.linear.comp (LinearMap.inl ℝ V W) = 0 := LinearMap.ext_on hB fun e he =>
      hMB μ hμ _ (mem_image_of_mem _ he)
    have h1 := μ.map_vadd (0, y) (x, 0)
    rw [show μ.linear (x, 0) = 0 from LinearMap.congr_fun h0 x] at h1
    simpa using h1
  refine ⟨M.image fun μ => μ.comp (LinearMap.inr ℝ V W).toAffineMap, fun x y y' hy => ?_⟩
  obtain ⟨u, hu, hℓ⟩ := h (x, y) (0, y') fun μ hμ => by
    rw [hM μ hμ]
    exact hy _ (mem_image_of_mem _ hμ)
  rw [coe_image, ← Submodule.map_span, hB] at hu
  obtain ⟨x', -, rfl⟩ := Submodule.mem_map.1 hu
  exact ⟨x', by simpa using hℓ⟩

end PiecewiseLinear
