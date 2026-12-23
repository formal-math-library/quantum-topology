/-
The winding of the lines behind the pages and of the axes of the handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedField

/-!
# The winding near the edges of the pages

The height of the plug vanishes on the collars. So the winding has length one on the lines behind
the pages and on the axes of the handles.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.norm_winding_line`
* `SeibergWitten.HeegaardPlug.AlignedField.norm_winding_axis`
-/

open Complex Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  (N : AlignedField F A H P ν ε δ μ B) {j : Fin g ⊕ Fin g}

include N

/-- The winding in the pages, at the points of the collars. -/
theorem AlignedField.norm_winding_page {z : ℂ} {t : ℝ} (hz : |z.im| < δ)
    (h : (P j z, t) ∈ F.page.source) : ‖F.winding (F.page (P j z, t))‖ = 1 := by
  rw [F.winding_page _ h, N.height_eq_zero j z hz, norm_exp]
  simp

/-- The winding on **the lines** behind the pages. -/
theorem AlignedField.norm_winding_line (hμ : 0 < μ) {p : ℂ × ℝ}
    (hp : p ∈ lineDomain δ μ (-δ) (N.delay j)) : ‖F.winding (N.line j p)‖ = 1 := by
  obtain ⟨t, ht, hpt⟩ := N.exists_page_eq_line j p hp
  rw [← hpt]
  have h1 := hp.2
  have h2 : 0 ≤ δ := (pos_of_mul_pos_left ((abs_nonneg _).trans_lt h1) (Real.exp_pos _).le).le
  exact N.norm_winding_page (h1.trans_le (mul_le_of_le_one_right h2 (Real.exp_le_one_iff.2
    (div_nonpos_of_nonpos_of_nonneg (by linarith [le_max_right p.2 0]) hμ.le)))) ht

/-- The winding on **the axes** of the handles. -/
theorem AlignedField.norm_winding_axis (hδ : 0 < δ) {r : ℝ} (hr : r ∈ Ioo 0 B) :
    ‖F.winding (N.handle j (spacePoint (r, 0)))‖ = 1 := by
  obtain ⟨t, ht, hrt⟩ := N.exists_page_eq_axis j r hr
  rw [← hrt]
  exact N.norm_winding_page (by simpa) ht

end SeibergWitten.HeegaardPlug
