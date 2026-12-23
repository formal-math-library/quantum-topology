/-
Small zeros near a glued one lie in the glued family.
-/
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Surjectivity of glueing

A small zero of a map that is linear with a right inverse, up to a quadratic remainder, is
determined by its component in the kernel of the linear part. So when that kernel is a line, a
continuous family of small zeros that sweeps the line near the origin contains every small zero
there: what is near a broken chain in the glued norm is in the image of glueing.

* `FarTopology.InstantonClosed.eq_of_kernelPart_eq`: a small zero is determined by its kernel
  component.
* `FarTopology.InstantonClosed.mem_image_of_bracketed`: the zeros bracketed by a family belong to it.
* `FarTopology.InstantonClosed.exists_mem_image_of_near_line`: a family near a segment of the line
  contains all zeros whose component is shorter.
-/

open Set

noncomputable section

namespace FarTopology.InstantonClosed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {D : E →L[ℝ] F} {R : F →L[ℝ] E} {N : E → F} {a : F} {c b r : ℝ}

/-- Small zeros with the same component along the kernel are equal. -/
theorem eq_of_kernelPart_eq (hc : 0 ≤ c) (hb : 0 ≤ b) (hRb : ∀ w, ‖R w‖ ≤ c * ‖w‖)
    (hN : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖N x - N y‖ ≤ b * (‖x‖ + ‖y‖) * ‖x - y‖)
    (hsmall : 2 * (c * b * r) < 1) {x y : E} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r)
    (hx0 : a + D x + N x = 0) (hy0 : a + D y + N y = 0) (h : x - R (D x) = y - R (D y)) :
    x = y := by
  have hd : x - y = R (D x) - R (D y) := by
    rw [← sub_eq_zero] at h ⊢
    rw [← h]
    abel
  have hD : D x - D y = -(N x - N y) := by
    have := sub_eq_zero.2 (hx0.trans hy0.symm)
    rw [eq_neg_iff_add_eq_zero, ← this]
    abel
  have h1 : ‖x - y‖ ≤ 2 * (c * b * r) * ‖x - y‖ := calc
    ‖x - y‖ = ‖R (D x - D y)‖ := by rw [hd, map_sub]
    _ ≤ c * ‖N x - N y‖ := by rw [hD]; exact (hRb _).trans_eq (by rw [norm_neg])
    _ ≤ c * (b * (r + r) * ‖x - y‖) :=
      mul_le_mul_of_nonneg_left ((hN x y hx hy).trans (by gcongr)) hc
    _ = _ := by ring
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by nlinarith [norm_nonneg (x - y)]))

/-- When the kernel is the line seen by `l`, a small zero bracketed by a continuous family of
small zeros belongs to the family. -/
theorem mem_image_of_bracketed (hc : 0 ≤ c) (hb : 0 ≤ b) (hR : ∀ w, D (R w) = w)
    (hRb : ∀ w, ‖R w‖ ≤ c * ‖w‖)
    (hN : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖N x - N y‖ ≤ b * (‖x‖ + ‖y‖) * ‖x - y‖)
    (hsmall : 2 * (c * b * r) < 1) (l : E →L[ℝ] ℝ)
    (hl : ∀ k, D k = 0 → l k = 0 → k = 0) {γ : ℝ → E} {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁)
    (hγ : ContinuousOn γ (Icc s₀ s₁)) (hγr : ∀ s ∈ Icc s₀ s₁, ‖γ s‖ ≤ r)
    (hγ0 : ∀ s ∈ Icc s₀ s₁, a + D (γ s) + N (γ s) = 0) {x : E} (hx : ‖x‖ ≤ r)
    (hx0 : a + D x + N x = 0) (h₀ : l (γ s₀ - R (D (γ s₀))) ≤ l (x - R (D x)))
    (h₁ : l (x - R (D x)) ≤ l (γ s₁ - R (D (γ s₁)))) : x ∈ γ '' Icc s₀ s₁ := by
  let φ : E →L[ℝ] ℝ := l.comp (ContinuousLinearMap.id ℝ E - R.comp D)
  have hφ : ∀ z, φ z = l (z - R (D z)) := fun z => rfl
  obtain ⟨s, hs', he⟩ := intermediate_value_Icc hs (φ.continuous.comp_continuousOn hγ)
    (show φ x ∈ Icc (φ (γ s₀)) (φ (γ s₁)) by rw [hφ, hφ, hφ]; exact ⟨h₀, h₁⟩)
  refine ⟨s, hs', eq_of_kernelPart_eq hc hb hRb hN hsmall (hγr s hs') hx (hγ0 s hs') hx0 ?_⟩
  refine sub_eq_zero.1 (hl _ (by simp [hR]) ?_)
  rw [map_sub, ← hφ, ← hφ]
  exact sub_eq_zero.2 he

/-- A family of small zeros within `η` of a segment of the line contains every small zero whose
component is shorter than the segment by the error. -/
theorem exists_mem_image_of_near_line (hc : 0 ≤ c) (hb : 0 ≤ b) (hR : ∀ w, D (R w) = w)
    (hRb : ∀ w, ‖R w‖ ≤ c * ‖w‖)
    (hN : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖N x - N y‖ ≤ b * (‖x‖ + ‖y‖) * ‖x - y‖)
    (hsmall : 2 * (c * b * r) < 1) (l : E →L[ℝ] ℝ)
    (hl : ∀ k, D k = 0 → l k = 0 → k = 0) {v : E} (hv : D v = 0) (hlv : l v = 1) {γ : ℝ → E}
    {σ η : ℝ} (hσ : 0 ≤ σ) (hγ : ContinuousOn γ (Icc (-σ) σ)) (hγr : ∀ s ∈ Icc (-σ) σ, ‖γ s‖ ≤ r)
    (hγ0 : ∀ s ∈ Icc (-σ) σ, a + D (γ s) + N (γ s) = 0)
    (hnear : ∀ s ∈ Icc (-σ) σ, ‖γ s - s • v‖ ≤ η) {x : E} (hx : ‖x‖ ≤ r)
    (hx0 : a + D x + N x = 0)
    (hshort : |l (x - R (D x))| + ‖l.comp (ContinuousLinearMap.id ℝ E - R.comp D)‖ * η ≤ σ) :
    ∃ s ∈ Icc (-σ) σ, γ s = x := by
  set φ : E →L[ℝ] ℝ := l.comp (ContinuousLinearMap.id ℝ E - R.comp D) with hφdef
  have hφ : ∀ z, φ z = l (z - R (D z)) := fun z => rfl
  have hline : ∀ s : ℝ, φ (s • v) = s := fun s => by simp [hφ, hv, hlv]
  have herr : ∀ s ∈ Icc (-σ) σ, |φ (γ s) - s| ≤ ‖φ‖ * η := fun s hs => by
    have h := φ.le_opNorm_of_le (hnear s hs)
    rwa [map_sub, hline, Real.norm_eq_abs] at h
  have hσ' : -σ ≤ σ := by linarith
  obtain ⟨hlo, hhi⟩ := abs_le.1 (le_refl |l (x - R (D x))|)
  obtain ⟨hlo₁, hhi₁⟩ := abs_le.1 (herr (-σ) (left_mem_Icc.2 hσ'))
  obtain ⟨hlo₂, hhi₂⟩ := abs_le.1 (herr σ (right_mem_Icc.2 hσ'))
  obtain ⟨s, hs, he⟩ := mem_image_of_bracketed hc hb hR hRb hN hsmall l hl hσ' hγ hγr hγ0 hx hx0
    (by rw [← hφ (γ _)]; linarith) (by rw [← hφ (γ _)]; linarith)
  exact ⟨s, hs, he⟩

end FarTopology.InstantonClosed

end
