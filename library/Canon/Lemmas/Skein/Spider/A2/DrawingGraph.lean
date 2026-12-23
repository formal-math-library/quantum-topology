/-
The drawing of a web in the disc is a trivalent graph.
-/
import Canon.Lemmas.Skein.Spider.A2.DiskGraph
import Canon.Lemmas.Skein.Spider.Drawing.Charts
import Canon.Lemmas.Skein.Spider.Drawing.Edges

/-!
# The drawing of a web in the disc is a trivalent graph

The lower half plane with the drawing of a web with trivalent vertices is carried into the disc. The
image is a trivalent graph in the sense of the source, given by local models.

## Main results

* `Skein.WebDrawing.isTrivalentDiskGraph_image`: the drawing of a web in the disc is a trivalent
  graph.
-/

open Set Metric Topology Filter Kuperberg

namespace Skein.WebDrawing

variable {W : Numbers} {z₀ : ℂ}

/-- Near a point below the real line the drawing is a line or consists of three rays. -/
theorem Numbers.IsTrivalent.exists_homeomorph (hW : W.IsTrivalent) (hz₀ : z₀ ∈ W.drawing)
    (him : z₀.im < 0) : ∃ Γ ∈ ({{z | z.im = 0}, diskTripod} : Set (Set ℂ)),
      ∃ E : ℂ ≃ₜ ℂ, E z₀ = 0 ∧ ∀ᶠ z in 𝓝 z₀, z ∈ W.drawing ↔ E z ∈ Γ := by
  by_cases hp : ∃ j < W.length, z₀ = W.point j
  · obtain ⟨j, hj, rfl⟩ := hp
    have key : ∀ g : C(ℝ, ℝ), g (W.point j).re = (W.point j).im →
        (∀ᶠ z in 𝓝 (W.point j), z ∈ W.drawing ↔ z.im = g z.re) →
        ∃ E : ℂ ≃ₜ ℂ, E (W.point j) = 0 ∧ ∀ᶠ z in 𝓝 (W.point j), z ∈ W.drawing ↔ (E z).im = 0 :=
      fun g hg h => ⟨shear _ g, Complex.ext (sub_self _) (sub_eq_zero.2 hg.symm),
        h.mono fun z hz => hz.trans sub_eq_zero.symm⟩
    rcases hW j hj with ⟨hl, hu⟩ | ⟨hl, hu⟩ | ⟨hl, hu⟩
    · exact ⟨_, .inl rfl, key ⟨fun x => _ + 2 * |x - _|, by fun_prop⟩ (by simp)
        (Numbers.eventually_cup hj hl hu)⟩
    · exact ⟨_, .inl rfl, key ⟨fun x => _ - 2 * |x - _|, by fun_prop⟩ (by simp)
        (Numbers.eventually_cap hj hl hu)⟩
    · refine ⟨_, .inr rfl, shear (W.point j).re
        ⟨fun x => (W.point j).im + |x - (W.point j).re|, by fun_prop⟩,
        Complex.ext (sub_self _) (by simp [shear]),
        (Numbers.eventually_vertex hj hl hu).mono fun z hz => ?_⟩
      rw [hz]
      refine or_congr sub_eq_zero.symm (Iff.trans (and_congr_right fun h => ?_)
        (and_congr_left' sub_eq_zero.symm))
      simp [shear, h]
  · push Not at hp
    obtain ⟨f, hf, h⟩ := Numbers.exists_eventually_iff hz₀ hp
    refine ⟨_, .inl rfl, swapAxes.trans (shear z₀.im f), ?_, ?_⟩
    · exact Complex.ext (sub_self _) (sub_eq_zero.2 hf)
    · filter_upwards [h, Complex.continuous_im.continuousAt.eventually_lt_const him] with z hz hz0
      rw [hz hz0.le]
      exact sub_eq_zero.symm

/-- Near an end the drawing is a ray. -/
theorem Numbers.IsTrivalent.exists_homeomorph_ray (hW : W.IsTrivalent) (hz₀ : z₀ ∈ W.drawing)
    (him : z₀.im = 0) : ∃ E : ℂ ≃ₜ ℂ, E z₀ = 0 ∧ ∀ᶠ z in 𝓝 z₀, (z.im ≤ 0 ↔ 0 ≤ (E z).im) ∧
      (z ∈ W.drawing ↔ (E z).re = 0 ∧ 0 ≤ (E z).im) := by
  have hp : ∀ j < W.length, z₀ ≠ W.point j := by
    rintro j hj rfl
    have h := (Numbers.height_le_height (W := W)).2 (Nat.succ_le_of_lt hj)
    rw [Numbers.height_length, Numbers.height_succ] at h
    change W.height j + 1 = 0 at him
    linarith
  obtain ⟨f, hf, h⟩ := Numbers.exists_eventually_iff hz₀ hp
  let E := (swapAxes.trans (shear z₀.im f)).trans
    (Homeomorph.mulLeft₀ (-Complex.I) (neg_ne_zero.2 Complex.I_ne_zero))
  have hE : ∀ z, E z = ⟨z.re - f z.im, -z.im⟩ := fun z => by
    change -Complex.I * (⟨z.im - z₀.im, z.re - f z.im⟩ : ℂ) = _
    exact Complex.ext (by simp) (by simp [him])
  refine ⟨E, ?_, h.mono fun z hz => ?_⟩
  · rw [hE, hf, sub_self, him, neg_zero]
    rfl
  · rw [hE]
    refine ⟨neg_nonneg.symm, fun hzD => ⟨?_, ?_⟩, fun h => ?_⟩
    · exact sub_eq_zero.2 ((hz (hW.drawing_subset hzD)).1 hzD)
    · exact neg_nonneg.2 (hW.drawing_subset hzD)
    · exact (hz (neg_nonneg.1 h.2)).2 (sub_eq_zero.1 h.1)

variable {φ : OpenPartialHomeomorph ℂ ℂ} {p : ℂ}

/-- The image of a set of the lower half plane has the same local models. -/
theorem hasDiskModel_image (hφ : {z | z.im ≤ 0} ⊆ φ.source)
    (hp : φ '' {z | z.im ≤ 0} = closedBall 0 1 \ {p}) {D Γ H : Set ℂ} (hD : D ⊆ {z | z.im ≤ 0})
    (hz₀ : z₀.im ≤ 0) (E : ℂ ≃ₜ ℂ) (hE : E z₀ = 0)
    (h : ∀ᶠ z in 𝓝 z₀, (z.im ≤ 0 ↔ E z ∈ H) ∧ (z ∈ D ↔ E z ∈ Γ)) :
    HasDiskModel (φ '' D) H Γ (φ z₀) := by
  have h₀ : φ z₀ ≠ p := (hp ▸ mem_image_of_mem φ hz₀ : φ z₀ ∈ closedBall 0 1 \ {p}).2
  obtain ⟨U, hU, hUo, hzU⟩ := _root_.eventually_nhds_iff.1
    (h.and ((φ.continuousAt (hφ hz₀)).eventually_ne h₀))
  let e := (φ.restrOpen U hUo).symm.transHomeomorph E
  have hs : e.source = φ '' (φ.source ∩ U) := by
    rw [← φ.restrOpen_source U hUo]
    exact (φ.restrOpen U hUo).image_source_eq_target.symm
  have he : ∀ z ∈ φ.source, e (φ z) = E z := fun z hz => congrArg E (φ.left_inv hz)
  have key : ∀ A B : Set ℂ, (∀ z ∈ φ.source ∩ U, φ z ∈ A ↔ E z ∈ B) →
      e '' (A ∩ e.source) = B ∩ e.target := fun A B hAB => by
    rw [← e.image_source_eq_target, hs]
    ext w
    constructor
    · rintro ⟨_, ⟨hA, z, hz, rfl⟩, rfl⟩
      exact ⟨he z hz.1 ▸ (hAB z hz).1 hA, _, ⟨z, hz, rfl⟩, rfl⟩
    · rintro ⟨hB, _, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨_, ⟨(hAB z hz).2 (he z hz.1 ▸ hB), z, hz, rfl⟩, rfl⟩
  refine ⟨e, hs ▸ ⟨z₀, ⟨hφ hz₀, hzU⟩, rfl⟩, (he z₀ (hφ hz₀)).trans hE, key _ _ fun z hz => ?_,
    key _ _ fun z hz => ?_⟩
  · rw [← (hU z hz.2).1.1]
    constructor
    · intro hzb
      obtain ⟨w, hw, e⟩ := hp.symm.subset ⟨hzb, (hU z hz.2).2⟩
      rwa [← φ.injOn (hφ hw) hz.1 e]
    · exact fun hz => (hp.subset ⟨z, hz, rfl⟩).1
  · rw [← (hU z hz.2).1.2]
    constructor
    · rintro ⟨w, hw, e⟩
      rwa [← φ.injOn (hφ (hD hw)) hz.1 e]
    · exact mem_image_of_mem φ

/-- The drawing of a web with trivalent vertices, in the disc, is a trivalent graph. -/
theorem isTrivalentDiskGraph_image (hW : W.IsTrivalent) (hs : {z | z.im ≤ 0} ⊆ φ.source)
    (hi : φ '' {z | z.im ≤ 0} = closedBall 0 1 \ {p})
    (hr : ∀ z, z.im ≤ 0 → (‖φ z‖ = 1 ↔ z.im = 0)) : IsTrivalentDiskGraph (φ '' W.drawing) := by
  have hD := hW.drawing_subset
  have hb : φ '' W.drawing ⊆ closedBall 0 1 :=
    (image_mono hD).trans (hi.subset.trans sdiff_subset)
  refine ⟨hb, fun x _ => ?_⟩
  by_cases hx : x ∈ φ '' W.drawing
  · obtain ⟨z, hz, rfl⟩ := hx
    rcases (show z.im ≤ 0 from hD hz).lt_or_eq with h0 | h0
    · obtain ⟨Γ, hΓ, E, hE, h⟩ := hW.exists_homeomorph hz h0
      refine .inr (.inl ⟨(mem_closedBall_zero_iff.1 (hb ⟨z, hz, rfl⟩)).lt_of_ne
        fun h => h0.ne ((hr z h0.le).1 h), Γ, hΓ, hasDiskModel_image hs hi hD h0.le E hE ?_⟩)
      filter_upwards [h, Complex.continuous_im.continuousAt.eventually_lt_const h0]
        with w hw hw0 using ⟨iff_of_true hw0.le trivial, hw⟩
    · obtain ⟨E, hE, h⟩ := hW.exists_homeomorph_ray hz h0
      exact .inr (.inr ⟨(hr z h0.le).2 h0, hasDiskModel_image hs hi hD h0.le E hE h⟩)
  · exact .inl ⟨_, (hW.isCompact_drawing.image_of_continuousOn
      (φ.continuousOn.mono (hD.trans hs))).isClosed.isOpen_compl.mem_nhds hx, inter_compl_self _⟩

end Skein.WebDrawing
