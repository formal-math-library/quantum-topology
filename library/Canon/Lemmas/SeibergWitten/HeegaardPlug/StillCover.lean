/-
The strips of lines that do not move cover these lines.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillStrip

/-!
# The strips cover the still lines

The points of a generator are joined to the zeros of an aligned field by still lines. Each point has
a strip, and the strips cover these lines except for the parts of the axes near the zeros.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.exists_eq_of_mem_stillLines_of_strips`
-/

open Complex Set SymmetricProductSpace
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {y : SymmetricProductSpace S g} {x : Fin g ⊕ Fin g → ℝ}

/-- **The strips cover the still lines**, except for the first parts of the axes. -/
theorem AlignedField.exists_eq_of_mem_stillLines_of_strips (hμ : 0 < μ) (hd : 0 ≤ d)
    (hε : ε ∈ Ioc 0 (1 / 4)) {J : Fin g → Fin g} (hJ : Function.Surjective J)
    (hy : ∀ q, q ∈ points y ↔ ∃ i, q = P (.inl i) (x (.inl i))) {v : M → Fin 3 → ℝ} {a₀ b₁ κ α : ℝ}
    {K : Fin g → ℝ} {u : Fin g → ℂ} {F₁ : Fin g → ℂ → ℝ × M} {E : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]}
    {R : Fin g → Set ℝ} {m c' : Fin g → ℂ → ℝ} {A₁ A₁' Q : Fin g → ℂ → ℂ →L[ℝ] ℂ}
    {y₀ y₁ y₂ y₃ : Fin g → ℝ} (h : ∀ i, N.IsStillStrip v y x a₀ b₁ i (J i) (K i) κ α (u i) (F₁ i)
      (E i) (R i) (m i) (c' i) (A₁ i) (A₁' i) (Q i) (y₀ i) (y₁ i) (y₂ i) (y₃ i)) {z : M}
    (hz : z ∈ N.stillLines y x) (t : ℝ) :
    (∃ k, ∃ r ∈ Icc 0 b₁, N.handle k (spacePoint (r, 0)) = z) ∨
      ∃ i ζ, ζ.re ∈ Ioo (y₀ i) (1 - y₃ i) ∧ F₁ i ζ = (t, z) := by
  have hε' : 0 < 1 - 2 * ε := by linarith [hε.2]
  have hk (k : Fin g ⊕ Fin g) : ∃ i, k = .inl i ∨ k = .inr (J i) := by
    rcases k with i | j
    · exact ⟨i, .inl rfl⟩
    · obtain ⟨i, rfl⟩ := hJ j
      exact ⟨i, .inr rfl⟩
  have hy0 (i : Fin g) : y₀ i < 0 ∧ y₃ i < 0 := by
    have h1 (k) : 0 < N.delay k := lt_of_le_of_lt (by positivity) (N.lt_delay k)
    constructor <;> by_contra h2 <;> have h3 := mul_nonneg hε'.le (not_lt.1 h2)
    · linarith [(h i).lt_delay.1, h1 (.inr (J i))]
    · linarith [(h i).lt_delay.2, h1 (.inl i)]
  rcases hz with (⟨ζ, hζ, q, hq, -, hqz⟩ | ⟨k, s, hs, hsz⟩) | ⟨k, r, hr, hrz⟩
  · -- between the pages
    obtain ⟨i, rfl⟩ := (hy q).1 hq
    set z₀ : ℂ := (ζ - ε) / (1 - 2 * ε : ℝ) with hz₀
    have h1 : z₀.re ∈ Icc 0 1 := by
      rw [hz₀, div_ofReal_re, sub_re, ofReal_re]
      exact ⟨div_nonneg (by linarith [hζ.1]) hε'.le, (div_le_one hε').2 (by linarith [hζ.2])⟩
    have h2 := (h i).page z₀ h1
    rw [hz₀, mul_div_cancel₀ _ (ofReal_ne_zero.2 hε'.ne'), add_sub_cancel, ← hz₀] at h2
    have h3 := ((h i).add_eq z₀ (t / (1 - 2 * ε))).1
    rw [h2.trans hqz, mul_div_cancel₀ _ hε'.ne', zero_add] at h3
    refine .inr ⟨i, _, ?_, h3⟩
    simp only [add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      add_zero]
    exact ⟨(hy0 i).1.trans_le h1.1, by linarith [h1.2, (hy0 i).2]⟩
  · -- behind the pages
    obtain ⟨i, hi⟩ := hk k
    have h1 : edgeCoord (zeroSign k) (edgeCoord (zeroSign k) ⟨-s / (1 - 2 * ε), t / (1 - 2 * ε)⟩) =
        ⟨-s / (1 - 2 * ε), t / (1 - 2 * ε)⟩ :=
      edgeCoord_edgeCoord (by rcases hi with rfl | rfl <;> simp [zeroSign]) _
    have h2 : (1 - 2 * ε) * (-s / (1 - 2 * ε)) = -s := mul_div_cancel₀ _ hε'.ne'
    have h3 := (h i).line k hi (edgeCoord (zeroSign k) ⟨-s / (1 - 2 * ε), t / (1 - 2 * ε)⟩)
      (by rw [h1]; exact div_nonpos_of_nonpos_of_nonneg (by linarith [hs.1]) hε'.le)
      (by rw [neckTime, h1, h2]; exact div_pos (by linarith [hs.2]) hμ)
    simp only [h1, neg_mul, h2, neg_neg] at h3
    refine .inr ⟨i, _, ?_, h3.trans (Prod.ext (mul_div_cancel₀ _ hε'.ne') hsz)⟩
    have h4 : 0 ≤ s / (1 - 2 * ε) := div_nonneg hs.1 hε'.le
    rcases hi with rfl | rfl <;>
      simp only [edgeCoord, zeroSign, Sum.elim_inl, Sum.elim_inr, neg_div]
    · have h5 : s / (1 - 2 * ε) < -y₃ i :=
        (div_lt_iff₀' hε').2 (by linarith [(h i).lt_delay.2, hs.2])
      exact ⟨by linarith [(hy0 i).1], by linarith⟩
    · have h5 : s / (1 - 2 * ε) < -y₀ i :=
        (div_lt_iff₀' hε').2 (by linarith [(h i).lt_delay.1, hs.2])
      exact ⟨by linarith, by linarith [(hy0 i).2]⟩
  · -- the axes
    obtain hr' | hr' := le_or_gt r b₁
    · exact .inl ⟨k, r, ⟨hr.1, hr'⟩, hrz⟩
    · obtain ⟨i, hi⟩ := hk k
      obtain ⟨ζ, hζ, h1⟩ := (h i).exists_axis k hi t r ⟨hr', hr.2⟩
      exact .inr ⟨i, ζ, hζ, h1.trans (by rw [hrz])⟩

end SeibergWitten.HeegaardPlug
