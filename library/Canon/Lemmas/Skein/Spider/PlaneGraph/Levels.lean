/-
Labelled plane sets whose points move along the horizontal lines.
-/
import Canon.Lemmas.Jordan.CutHomeomorph
import Canon.Lemmas.Skein.Spider.PlaneGraph.Point

/-!
# Points that move along horizontal lines

A homeomorphism of the plane that keeps the heights, and the order of the points on every
horizontal line, carries points of labelled plane graphs below the real line onto such points.  For
near such a point it agrees with a homeomorphism that fixes the upper half plane.

## Main result

* `Skein.PlanarWebSignature.IsWebPoint.image_of_im_eq`
-/

open Set Topology Filter

namespace Skein.PlanarWebSignature

variable {S : PlanarWebSignature} {G : Set ℂ} {ν : ℂ → ℂ → Set (S.Colour ⊕ S.Vertex)} {z : ℂ}

/-- A homeomorphism that keeps the heights, and the order on every horizontal line, agrees near a
point below the real line with one that fixes the upper half plane. -/
theorem exists_homeomorph_of_im_eq {Λ : ℂ ≃ₜ ℂ} (him : ∀ z, (Λ z).im = z.im)
    (hre : ∀ z w, z.im = w.im → z.re < w.re → (Λ z).re < (Λ w).re) (hz : z.im < 0) :
    ∃ ψ : ℂ ≃ₜ ℂ, (∀ w, 0 ≤ w.im → ψ w = w) ∧ ∀ᶠ w in 𝓝 z, ψ w = Λ w := by
  let r (y : ℝ) : ℝ := min 1 (max 0 (2 * y / z.im))
  have hr : Continuous r := by fun_prop
  have hr₀ (y : ℝ) : 0 ≤ r y := le_min zero_le_one (le_max_left _ _)
  have hr₁ (y : ℝ) : r y ≤ 1 := min_le_left _ _
  have hΛ : Continuous fun w => (Λ w).re := Complex.continuous_re.comp Λ.continuous
  let k (w : ℂ) : ℂ := ⟨(1 - r w.im) * w.re + r w.im * (Λ w).re, w.im⟩
  have hk : Continuous k := Complex.equivRealProdCLM.symm.continuous.comp (.prodMk
    (by fun_prop) Complex.continuous_im)
  have hlt {w w' : ℂ} (h : w.im = w'.im) (h' : w.re < w'.re) : (k w).re < (k w').re := by
    have h₁ := hre w w' h h'
    have h₂ := hr₀ w'.im
    simp only [k, h]
    rcases (hr₁ w'.im).eq_or_lt with h₃ | h₃
    · rw [h₃]
      linarith
    · nlinarith
  have hb : Function.Bijective k := by
    constructor
    · intro w w' h
      have h₀ : (k w).im = (k w').im := congrArg Complex.im h
      have him : w.im = w'.im := h₀
      refine Complex.ext ?_ him
      rcases lt_trichotomy w.re w'.re with h₁ | h₁ | h₁
      exacts [absurd (congrArg Complex.re h) (hlt him h₁).ne, h₁,
        absurd (congrArg Complex.re h) (hlt him.symm h₁).ne']
    · intro w
      have ha : (Λ.symm w).im = w.im := by rw [← him, Λ.apply_symm_apply]
      have hmono {x x' : ℝ} (h : x ≤ x') : (Λ ⟨x, w.im⟩).re ≤ (Λ ⟨x', w.im⟩).re :=
        h.eq_or_lt.elim (fun h => by rw [h]) fun h => (hre ⟨x, w.im⟩ ⟨x', w.im⟩ rfl h).le
      have hw : (Λ ⟨(Λ.symm w).re, w.im⟩).re = w.re := by
        rw [show (⟨(Λ.symm w).re, w.im⟩ : ℂ) = Λ.symm w from Complex.ext rfl ha.symm,
          Λ.apply_symm_apply]
      have hx : Continuous fun x : ℝ => (k ⟨x, w.im⟩).re :=
        Complex.continuous_re.comp (hk.comp (Complex.equivRealProdCLM.symm.continuous.comp
          (.prodMk continuous_id continuous_const)))
      have hmin : (k ⟨min (Λ.symm w).re w.re, w.im⟩).re ≤ w.re := by
        have h₁ := hmono (min_le_left (Λ.symm w).re w.re)
        have h₂ := min_le_right (Λ.symm w).re w.re
        rw [hw] at h₁
        simp only [k]
        nlinarith [hr₀ w.im, hr₁ w.im]
      have hmax : w.re ≤ (k ⟨max (Λ.symm w).re w.re, w.im⟩).re := by
        have h₁ := hmono (le_max_left (Λ.symm w).re w.re)
        have h₂ := le_max_right (Λ.symm w).re w.re
        rw [hw] at h₁
        simp only [k]
        nlinarith [hr₀ w.im, hr₁ w.im]
      obtain ⟨x, -, h⟩ := intermediate_value_Icc min_le_max hx.continuousOn ⟨hmin, hmax⟩
      exact ⟨⟨x, w.im⟩, Complex.ext h rfl⟩
  obtain ⟨ψ, hψ⟩ := Jordan.exists_homeomorph_of_bijective hk hb
  refine ⟨ψ, fun w hw => ?_, ?_⟩
  · have : r w.im = 0 := by
      rw [show r w.im = min 1 (max 0 (2 * w.im / z.im)) from rfl,
        max_eq_left (div_nonpos_of_nonneg_of_nonpos (by positivity) hz.le),
        min_eq_right zero_le_one]
    simp [hψ, k, this]
  · have : ∀ᶠ w in 𝓝 z, w.im < z.im / 2 :=
      Complex.continuous_im.continuousAt.eventually_lt_const (by linarith)
    filter_upwards [this] with w hw
    have h₁ : 1 ≤ 2 * w.im / z.im := by
      rw [le_div_iff_of_neg hz]
      linarith
    have : r w.im = 1 := min_eq_left (h₁.trans (le_max_right _ _))
    exact (hψ w).trans (Complex.ext (by simp [k, this]) (him w).symm)

/-- A labelled plane set with the same points and labels near a point. -/
theorem IsWebPoint.congr (h : IsWebPoint G ν z) {G' : Set ℂ}
    {ν' : ℂ → ℂ → Set (S.Colour ⊕ S.Vertex)} (hG : ∀ᶠ w in 𝓝 z, w ∈ G' ↔ w ∈ G)
    (hν : ∀ᶠ w in 𝓝[G'] z, ∀ᶠ w' in 𝓝[G'] w, ν' w w' = ν w w') : IsWebPoint G' ν' z := by
  obtain ⟨t, d, ψ, h₁, h₂⟩ := h
  refine ⟨t, d, ψ, h₁, ?_⟩
  filter_upwards [h₂, eventually_eventually_nhds.2 hG, eventually_nhdsWithin_iff.1 hν]
    with w h₃ h₄ h₅
  have h₆ := h₄.self_of_nhds
  refine ⟨h₆.trans h₃.1, fun hw => ?_⟩
  have h₇ : 𝓝[G'] w = 𝓝[G] w := by
    refine nhdsWithin_eq_iff_eventuallyEq.2 ?_
    filter_upwards [h₄] with w' h using propext h
  filter_upwards [h₇ ▸ h₃.2 (h₆.1 hw), h₅ hw] with w' h h' using h'.trans h

/-- **Points of labelled plane graphs move along horizontal lines.** -/
theorem IsWebPoint.image_of_im_eq (h : IsWebPoint G ν z) (hz : z.im < 0) {Λ : ℂ ≃ₜ ℂ}
    (him : ∀ z, (Λ z).im = z.im)
    (hre : ∀ z w, z.im = w.im → z.re < w.re → (Λ z).re < (Λ w).re) :
    IsWebPoint (Λ '' G) (fun w w' => ν (Λ.symm w) (Λ.symm w')) (Λ z) := by
  obtain ⟨ψ, h₁, h₂⟩ := exists_homeomorph_of_im_eq him hre hz
  have h₃ : ∀ᶠ w in 𝓝 (Λ z), ψ.symm w = Λ.symm w := by
    have : Tendsto Λ.symm (𝓝 (Λ z)) (𝓝 z) := by
      simpa using Λ.symm.continuous.tendsto (Λ z)
    filter_upwards [this.eventually h₂] with w hw
    rw [ψ.symm_apply_eq, hw, Λ.apply_symm_apply]
  have h₄ := h.image h₁
  rw [h₂.self_of_nhds] at h₄
  refine h₄.congr ?_ ?_
  · filter_upwards [h₃] with w hw
    have key (φ : ℂ ≃ₜ ℂ) : w ∈ φ '' G ↔ φ.symm w ∈ G := by
      rw [← φ.symm.injective.mem_set_image, image_image]
      simp
    rw [key, key, hw]
  · filter_upwards [nhdsWithin_le_nhds (eventually_eventually_nhds.2 h₃)] with w hw
    filter_upwards [nhdsWithin_le_nhds hw] with w' hw'
    rw [hw.self_of_nhds, hw']

end Skein.PlanarWebSignature
