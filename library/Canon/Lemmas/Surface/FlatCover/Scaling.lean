/-
Stretch maps scale the horizontal and the vertical lengths of deck transformations.
-/
import Canon.Lemmas.Surface.FlatCover.Basic

/-!
# Stretching long deck transformations

A lift which multiplies the vertical measure by `c` and the horizontal one by `c⁻¹` carries
horizontal and vertical segments to such segments and sides of leaves to sides of leaves, so the
conjugate of a deck transformation which is horizontally long by `H` is so by `c * H`.

* `Surface.FlatCover.HLong.stretch`, `HLong.mono`.
-/

open Complex Filter Topology Set

namespace Surface.FlatCover

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {D : FlatCover G X}
  {Φ : X ≃ₜ X} {θ : G ≃* G} {c : ℝ} {γ : G}

/-- A stretch map carries sides of a set to sides of its image. -/
theorem Separates.stretch (hΦ : D.IsStretch Φ θ c) {L : Set X} (h : Separates γ L) :
    Separates (θ γ) (Φ '' L) := by
  obtain ⟨y, hy⟩ := h
  refine ⟨Φ y, hy.mono fun k ⟨h1, h2, h3⟩ => ?_⟩
  have e1 : θ γ ^ k • Φ y = Φ (γ ^ k • y) := by rw [hΦ.1, map_pow]
  have e2 : (θ γ)⁻¹ ^ k • Φ y = Φ (γ⁻¹ ^ k • y) := by rw [hΦ.1, map_pow, map_inv]
  have e3 : (Φ '' L)ᶜ = Φ '' Lᶜ := by rw [Set.image_compl_eq Φ.bijective]
  rw [e1, e2]
  refine ⟨fun hm => h1 (Φ.injective.mem_set_image.1 hm),
    fun hm => h2 (Φ.injective.mem_set_image.1 hm), fun hm => h3 ?_⟩
  rw [e3, ← Homeomorph.image_connectedComponentIn Φ (by exact h1)] at hm
  exact Φ.injective.mem_set_image.1 hm

/-- The image of a horizontal segment. -/
theorem IsHSeg.stretch (hΦ : D.IsStretch Φ θ c) {g : ℝ → X} {s : Set ℝ} (h : D.IsHSeg g s) :
    D.IsHSeg (fun t => Φ (g (t / c))) ((c * ·) '' s) := by
  have := hΦ.2 _ _ h
  rw [IsHSeg]
  convert this using 1
  rw [image_image, image_image]
  exact image_congr fun t _ => Complex.ext (by simp) (by simp)

/-- The image of a vertical segment. -/
theorem IsVSeg.stretch (hΦ : D.IsStretch Φ θ c) {g : ℝ → X} {s : Set ℝ} (h : D.IsVSeg g s) :
    D.IsVSeg (fun t => Φ (g (t * c))) ((· / c) '' s) := by
  have := hΦ.2 _ _ h
  rw [IsVSeg]
  convert this using 1
  rw [image_image, image_image]
  exact image_congr fun t _ => Complex.ext (by simp) (by simp)

/-- A stretch carries a complete vertical segment to one with rescaled parameter. -/
theorem IsVSeg.stretch_univ (hΦ : D.IsStretch Φ θ c) (hc : c ≠ 0) {g : ℝ → X}
    (h : D.IsVSeg g univ) : D.IsVSeg (fun t => Φ (g (t * c))) univ := by
  have e : (fun t : ℝ => t / c) '' univ = univ :=
    eq_univ_of_forall fun t => ⟨t * c, trivial, mul_div_cancel_right₀ t hc⟩
  exact e ▸ h.stretch hΦ

/-- The conjugate of a horizontally long deck transformation is longer by the factor. -/
theorem HLong.stretch (hΦ : D.IsStretch Φ θ c) (hc : 0 < c) {H : ℝ} (h : D.HLong γ H) :
    D.HLong (θ γ) (c * H) := by
  obtain ⟨g, a, m₀, m₁, ha, hg, hm₀, hm₁, e₀, e₁, s₀, s₁⟩ := h
  refine ⟨fun t => Φ (g (t / c)), c * a, fun t => Φ (m₀ (t * c)), fun t => Φ (m₁ (t * c)),
    by gcongr, ?_, hm₀.stretch_univ hΦ hc.ne', hm₁.stretch_univ hΦ hc.ne', by simp [e₀],
    by simp [e₁, mul_div_cancel_left₀ a hc.ne'], ?_, ?_⟩
  · have := hg.stretch hΦ
    rwa [Set.image_mul_left_Icc' hc, mul_zero] at this
  all_goals
    have key : ∀ m : ℝ → X, range (fun t => Φ (m (t * c))) = Φ '' range m := fun m => by
      rw [← range_comp]
      exact Function.Surjective.range_comp (f := fun t : ℝ => t * c)
        (fun t => ⟨t / c, div_mul_cancel₀ t hc.ne'⟩) (Φ ∘ m)
    rw [key]
  exacts [s₀.stretch hΦ, s₁.stretch hΦ]

/-- Longer is long. -/
theorem HLong.mono {H H' : ℝ} (h : D.HLong γ H) (hH : H' ≤ H) : D.HLong γ H' := by
  obtain ⟨g, a, m₀, m₁, ha, hh⟩ := h
  exact ⟨g, a, m₀, m₁, hH.trans ha, hh⟩

end Surface.FlatCover
