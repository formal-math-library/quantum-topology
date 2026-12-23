/-
The parity of the marked points enclosed by a curve diagram of the plane.
-/
import Canon.Lemmas.MarkedSurface.PlanarParity
import Canon.Lemmas.MarkedSurface.ResolutionCharts
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Jordan.Eilenberg

/-!
# The marked points enclosed by a curve diagram of the plane

A compact subset `K` of the plane that is a line or a cross near each of its points has a
checkerboard colouring of its complement that vanishes near infinity, the *outer colouring*, and
this colouring is unique off `K`.  A point off `K` is *enclosed an odd number of times* if its
colour is `1`.

* `MarkedSurface.IsOuterColouring K χ`: the function `χ` is a colouring of the complement of `K`
  in the whole plane that vanishes outside a compact set.
* `MarkedSurface.exists_isOuterColouring`, `MarkedSurface.IsOuterColouring.eq_of_notMem`:
  existence and uniqueness.
* `MarkedSurface.IsOuterColouring.image`: a homeomorphism of the plane carries outer colourings
  to outer colourings.
* `MarkedSurface.IsOuterColouring.add`: the sum of the outer colourings of two transverse sets
  is the outer colouring of their union.
* `MarkedSurface.IsOuterColouring.eq_of_isResolution`: resolving a crossing does not change the
  colour of a marked point.
* `MarkedSurface.IsOuterColouring.add_indicator`: adding the boundary circle of a disc that
  misses the set changes the colouring by the indicator function of the open disc.
* `MarkedSurface.markedSign M K`: the sign `(-1) ^ n` in `ZMod 3`, with `n` the number of the
  points of the finite set `M` that `K` encloses an odd number of times; its behaviour under
  these operations.
-/

open Topology Filter Set

namespace MarkedSurface

variable {K K' K₁ K₂ B C : Set ℂ} {χ χ' χ₁ χ₂ : ℂ → ZMod 2}

/-- The function `χ` is the *outer colouring* of the complement of `K`: a checkerboard colouring
on the whole plane that vanishes outside a compact set. -/
def IsOuterColouring (K : Set ℂ) (χ : ℂ → ZMod 2) : Prop :=
  IsColouring K univ χ ∧ ∀ᶠ z in cocompact ℂ, χ z = 0

/-- **Existence of the outer colouring.**  The complement of a compact subset of the plane that
is a line or a cross near each of its points has a checkerboard colouring that vanishes near
infinity. -/
theorem exists_isOuterColouring (hK : IsCompact K)
    (heven : ∀ a ∈ K, PlanarAt K a {z | z.im = 0} ∨ PlanarAt K a cross) :
    ∃ χ, IsOuterColouring K χ := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  have hre : ∀ a ∈ K, -(R + 1) < a.re := by
    intro a ha
    have h1 : ‖a‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hR ha
    have h2 := Complex.abs_re_le_norm a
    have h3 := neg_abs_le a.re
    linarith
  obtain ⟨χ, hχ, h0⟩ := exists_isColouring_of_left hK.isClosed isOpen_univ (N := R + 1)
    (fun a _ ha => heven a ha) (fun _ _ _ _ => mem_univ _) (fun _ _ => mem_univ _) hre
  refine ⟨χ, hχ, ?_⟩
  have hP : IsPreconnected (Metric.closedBall (0 : ℂ) (|R| + 1))ᶜ :=
    Jordan.isPreconnected_compl_closedBall 0 _
  have hz₀ : (⟨-(|R| + 2), 0⟩ : ℂ) ∈ (Metric.closedBall (0 : ℂ) (|R| + 1))ᶜ := by
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
    have h1 : |(-(|R| + 2) : ℝ)| ≤ ‖(⟨-(|R| + 2), 0⟩ : ℂ)‖ :=
      Complex.abs_re_le_norm ⟨-(|R| + 2), 0⟩
    rw [abs_neg, abs_of_pos (by positivity)] at h1
    linarith
  have hPK : ∀ w ∈ (Metric.closedBall (0 : ℂ) (|R| + 1))ᶜ, w ∉ K := fun w hw hwK =>
    hw (Metric.closedBall_subset_closedBall (by linarith [le_abs_self R]) (hR hwK))
  filter_upwards [(isCompact_closedBall (0 : ℂ) (|R| + 1)).compl_mem_cocompact] with z hz
  rw [hχ.eq_of_isPreconnected hP (subset_univ _) hPK hz hz₀]
  exact h0 _ (show -(|R| + 2) < -(R + 1) by linarith [le_abs_self R])

/-- **Uniqueness of the outer colouring.**  Two outer colourings of the complement of a compact
subset of the plane that is a line or a cross near each of its points agree off the set. -/
theorem IsOuterColouring.eq_of_notMem (hK : IsCompact K)
    (heven : ∀ a ∈ K, PlanarAt K a {z | z.im = 0} ∨ PlanarAt K a cross)
    (h : IsOuterColouring K χ) (h' : IsOuterColouring K χ') {z : ℂ} (hz : z ∉ K) :
    χ z = χ' z := by
  obtain ⟨c, hc⟩ := h.1.exists_eq_add isOpen_univ isPreconnected_univ
    (fun a _ ha => heven a ha) h'.1
  obtain ⟨w, hw, hw', hwK⟩ := (h.2.and (h'.2.and hK.compl_mem_cocompact)).exists
  have h0 : c = 0 := by
    have h1 := hc w (mem_univ _) hwK
    rw [hw, hw', zero_add] at h1
    exact h1.symm
  rw [hc z (mem_univ _) hz, h0, add_zero]

/-- A homeomorphism of the plane carries an outer colouring of the complement of `K` to an outer
colouring of the complement of the image of `K`. -/
theorem IsOuterColouring.image (h : IsOuterColouring K χ) (e : ℂ ≃ₜ ℂ) :
    IsOuterColouring (e '' K) (χ ∘ e.symm) := by
  refine ⟨⟨fun z _ hz => ?_, fun a _ ha V hV => ?_⟩, ?_⟩
  · have hz' : e.symm z ∉ K := fun hzK => hz ⟨e.symm z, hzK, e.apply_symm_apply z⟩
    exact (e.symm.continuous.tendsto z).eventually (h.1.1 _ (mem_univ _) hz')
  · obtain ⟨b, hb, rfl⟩ := ha
    have hV' : e ⁻¹' V ∈ 𝓝 b := e.continuous.continuousAt.preimage_mem_nhds hV
    obtain ⟨w, hw, w', hw', hwK, hw'K, hne⟩ := h.1.2 b (mem_univ _) hb _ hV'
    refine ⟨e w, hw, e w', hw', ?_, ?_, ?_⟩
    · rintro ⟨x, hx, hxw⟩
      exact hwK (e.injective hxw ▸ hx)
    · rintro ⟨x, hx, hxw⟩
      exact hw'K (e.injective hxw ▸ hx)
    · simpa only [Function.comp_apply, e.symm_apply_apply] using hne
  · exact e.symm.isClosedEmbedding.tendsto_cocompact.eventually h.2

/-- The sum of outer colourings of the complements of two closed sets that meet transversally,
as the two coordinate axes in a chart at each common point, is an outer colouring of the
complement of their union. -/
theorem IsOuterColouring.add (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂)
    (htr : ∀ p ∈ K₁ ∩ K₂, ∃ e : OpenPartialHomeomorph ℂ ℂ, p ∈ e.source ∧ e p = 0 ∧
      e '' (K₁ ∩ e.source) = {z | z.im = 0} ∩ e.target ∧
      e '' (K₂ ∩ e.source) = {z | z.re = 0} ∩ e.target)
    (h₁ : IsOuterColouring K₁ χ₁) (h₂ : IsOuterColouring K₂ χ₂) :
    IsOuterColouring (K₁ ∪ K₂) fun z => χ₁ z + χ₂ z := by
  -- at a point of one set off the other, the colouring of the other set is locally constant
  have key : ∀ {A B : Set ℂ} {φ ψ : ℂ → ZMod 2}, IsClosed B → IsOuterColouring A φ →
      IsOuterColouring B ψ → ∀ a ∈ A, a ∉ B → ∀ V ∈ 𝓝 a, ∃ w ∈ V, ∃ w' ∈ V,
        (w ∉ A ∧ w ∉ B) ∧ (w' ∉ A ∧ w' ∉ B) ∧ φ w ≠ φ w' ∧ ψ w = ψ w' := by
    intro A B φ ψ hB hφ hψ a haA haB V hV
    have hV' : V ∩ ({w | ψ w = ψ a} ∩ Bᶜ) ∈ 𝓝 a :=
      inter_mem hV (inter_mem (hψ.1.1 a (mem_univ _) haB) (hB.isOpen_compl.mem_nhds haB))
    obtain ⟨w, hw, w', hw', hwA, hw'A, hne⟩ := hφ.1.2 a (mem_univ _) haA _ hV'
    exact ⟨w, hw.1, w', hw'.1, ⟨hwA, hw.2.2⟩, ⟨hw'A, hw'.2.2⟩, hne,
      hw.2.1.trans hw'.2.1.symm⟩
  refine ⟨⟨fun z _ hz => ?_, fun a _ ha V hV => ?_⟩, ?_⟩
  · rw [mem_union, not_or] at hz
    filter_upwards [h₁.1.1 z (mem_univ _) hz.1, h₂.1.1 z (mem_univ _) hz.2] with w hw hw'
    rw [hw, hw']
  · by_cases ha₁ : a ∈ K₁
    · by_cases ha₂ : a ∈ K₂
      · -- a common point: two adjacent quadrants of the chart
        obtain ⟨e, hae, he0, h1, h2⟩ := htr a ⟨ha₁, ha₂⟩
        rw [image_inter_source_eq_iff] at h1 h2
        obtain ⟨U, hUV, hU, haU⟩ := mem_nhds_iff.1 hV
        obtain ⟨r, hr, hrt, hrU⟩ := exists_ball_subset_chart e hae he0 hU haU
        have hr3 : 0 < r / 3 := by positivity
        have hp : (⟨r / 3, r / 3⟩ : ℂ) ∈ Metric.ball (0 : ℂ) r :=
          mk_mem_ball_zero (by rw [abs_of_pos hr3]; linarith)
        have hp' : (⟨-(r / 3), r / 3⟩ : ℂ) ∈ Metric.ball (0 : ℂ) r :=
          mk_mem_ball_zero (by rw [abs_neg, abs_of_pos hr3]; linarith)
        have hx := e.map_target (hrt hp)
        have hy := e.map_target (hrt hp')
        have hex := e.right_inv (hrt hp)
        have hey := e.right_inv (hrt hp')
        have hconv : ∀ {s : Set ℂ}, Convex ℝ s → IsPreconnected (Metric.ball (0 : ℂ) r ∩ s) :=
          fun hs => ((convex_ball (0 : ℂ) r).inter hs).isPreconnected
        have heq : χ₁ (e.symm ⟨r / 3, r / 3⟩) = χ₁ (e.symm ⟨-(r / 3), r / 3⟩) :=
          h₁.1.eq_of_chart e h1 (hconv (convex_halfSpace_im_gt 0))
            (inter_subset_left.trans hrt) (subset_univ _)
            (fun w hw hw0 => (ne_of_gt hw.2) hw0) hx (by rw [hex]; exact ⟨hp, hr3⟩)
            hy (by rw [hey]; exact ⟨hp', hr3⟩)
        have hne : χ₂ (e.symm ⟨r / 3, r / 3⟩) ≠ χ₂ (e.symm ⟨-(r / 3), r / 3⟩) :=
          h₂.1.ne_of_chart e h2 hr hrt (show (0 : ℂ).re = 0 from rfl) (mem_univ _)
            (hconv (convex_halfSpace_re_gt 0)) (hconv (convex_halfSpace_re_lt 0))
            (inter_subset_left.trans hrt) (inter_subset_left.trans hrt) (subset_univ _)
            (subset_univ _) (fun w hw hw0 => (ne_of_gt hw.2) hw0)
            (fun w hw hw0 => (ne_of_lt hw.2) hw0)
            (fun w hw hw0 => (lt_or_gt_of_ne hw0).symm.imp (fun h => ⟨hw, h⟩) fun h => ⟨hw, h⟩)
            hx (by rw [hex]; exact ⟨hp, hr3⟩) hy (by rw [hey]; exact ⟨hp', neg_lt_zero.2 hr3⟩)
        have hoff : ∀ {x y : ℝ}, x ≠ 0 → y ≠ 0 → (⟨x, y⟩ : ℂ) ∈ Metric.ball (0 : ℂ) r →
            e.symm ⟨x, y⟩ ∈ V ∧ e.symm ⟨x, y⟩ ∉ K₁ ∪ K₂ := by
          intro x y hx0 hy0 hxy
          have hs := e.map_target (hrt hxy)
          have he := e.right_inv (hrt hxy)
          refine ⟨hUV (hrU ⟨hs, by rwa [mem_preimage, he]⟩), ?_⟩
          rintro (hK | hK)
          · have := (h1 _ hs).1 hK
            rw [he] at this
            exact hy0 this
          · have := (h2 _ hs).1 hK
            rw [he] at this
            exact hx0 this
        obtain ⟨hxV, hxK⟩ := hoff hr3.ne' hr3.ne' hp
        obtain ⟨hyV, hyK⟩ := hoff (neg_ne_zero.2 hr3.ne') hr3.ne' hp'
        refine ⟨_, hxV, _, hyV, hxK, hyK, ?_⟩
        change χ₁ _ + χ₂ _ ≠ χ₁ _ + χ₂ _
        rw [heq]
        exact fun h => hne (add_left_cancel h)
      · obtain ⟨w, hw, w', hw', hwK, hw'K, hne, heq⟩ := key hK₂ h₁ h₂ a ha₁ ha₂ V hV
        refine ⟨w, hw, w', hw', not_or.2 hwK, not_or.2 hw'K, ?_⟩
        change χ₁ _ + χ₂ _ ≠ χ₁ _ + χ₂ _
        rw [heq]
        exact fun h => hne (add_right_cancel h)
    · obtain ⟨w, hw, w', hw', hwK, hw'K, hne, heq⟩ :=
        key hK₁ h₂ h₁ a (ha.resolve_left ha₁) ha₁ V hV
      refine ⟨w, hw, w', hw', not_or.2 hwK.symm, not_or.2 hw'K.symm, ?_⟩
      change χ₁ _ + χ₂ _ ≠ χ₁ _ + χ₂ _
      rw [heq]
      exact fun h => hne (add_left_cancel h)
  · filter_upwards [h₁.2, h₂.2] with z hz hz'
    rw [hz, hz', add_zero]

/-! ### Resolving a crossing -/

/-- The closed square `|re z| + |im z| ≤ 1` is convex. -/
theorem convex_square : Convex ℝ {z : ℂ | |z.re| + |z.im| ≤ 1} := by
  intro z hz w hw a b ha hb hab
  simp only [mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
    smul_eq_mul] at hz hw ⊢
  have h1 := abs_add_le (a * z.re) (b * w.re)
  have h2 := abs_add_le (a * z.im) (b * w.im)
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h1 h2
  have h3 := mul_le_mul_of_nonneg_left hz ha
  have h4 := mul_le_mul_of_nonneg_left hw hb
  linarith

/-- The preimage under a chart of a compact convex subset of its image does not separate the
plane. -/
theorem isPreconnected_compl_symm_image (e : OpenPartialHomeomorph ℂ ℂ) {Q : Set ℂ}
    (hQ : IsCompact Q) (hQc : Convex ℝ Q) (hQt : Q ⊆ e.target) :
    IsPreconnected (e.symm '' Q)ᶜ := by
  have hD : IsCompact (e.symm '' Q) := hQ.image_of_continuousOn (e.continuousOn_symm.mono hQt)
  have hDs : e.symm '' Q ⊆ e.source := by
    rintro _ ⟨w, hw, rfl⟩
    exact e.map_target (hQt hw)
  refine Jordan.isPreconnected_compl_of_forall_hasLogOn hD fun f hf h0 => ?_
  have h1 : ContinuousLog.HasLogOn (fun w => f (e.symm w)) Q :=
    ContinuousLog.hasLogOn_of_isCompact_convex hQ hQc
      (hf.comp (e.continuousOn_symm.mono hQt) (mapsTo_image _ _))
      fun w hw => h0 _ (mem_image_of_mem _ hw)
  have h2 : MapsTo e (e.symm '' Q) Q := by
    rintro _ ⟨w, hw, rfl⟩
    rwa [e.right_inv (hQt hw)]
  refine (h1.comp (e.continuousOn.mono hDs) h2).congr fun x hx => ?_
  rw [e.left_inv (hDs hx)]

/-- Resolving a crossing does not change the colour of a marked point: the outer colourings of
a set and of one of its resolutions agree at every marked point off the set, since the
complement of the square in which the crossing is replaced is connected. -/
theorem IsOuterColouring.eq_of_isResolution {M : Set ℂ} {p : ℂ} (hK : IsCompact K)
    (heven : ∀ a ∈ K, PlanarAt K a {z | z.im = 0} ∨ PlanarAt K a cross)
    (hres : IsResolution M K p K₁ K₂) (h : IsOuterColouring K χ)
    (h₁ : IsOuterColouring K₁ χ₁) {m : ℂ} (hm : m ∈ M) (hmK : m ∉ K) : χ m = χ₁ m := by
  obtain ⟨e, -, -, hQt, hM, hKe, hK₁e, -, hK₁, -⟩ := hres
  rw [image_inter_source_eq_iff] at hKe hK₁e
  have hDc : IsCompact (e.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1}) :=
    isCompact_square.image_of_continuousOn (e.continuousOn_symm.mono hQt)
  have hDs : e.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1} ⊆ e.source := by
    rintro _ ⟨w, hw, rfl⟩
    exact e.map_target (hQt hw)
  have hU : IsOpen (e.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1})ᶜ := hDc.isClosed.isOpen_compl
  -- the two sets agree off the square
  have hagree : ∀ x ∉ e.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1}, (x ∈ K₁ ↔ x ∈ K) := by
    intro x hxD
    by_cases hx : x ∈ e.source
    · have h1 : 1 < |(e x).re| + |(e x).im| := by
        by_contra hle
        exact hxD ⟨e x, not_lt.1 hle, e.left_inv hx⟩
      rw [hKe x hx, hK₁e x hx]
      constructor
      · rintro (⟨-, hc⟩ | ⟨h2, -⟩)
        · exact hc
        · exact absurd h2 h1.ne'
      · exact fun hc => Or.inl ⟨h1.le, hc⟩
    · have h1 : x ∈ K₁ \ e.source ↔ x ∈ K \ e.source := by rw [hK₁]
      simpa only [Set.mem_sdiff, hx, not_false_iff, and_true] using h1
  -- so the colouring of the resolution is a colouring of the complement of `K` off the square
  have hcol : IsColouring K (e.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1})ᶜ χ₁ := by
    refine ⟨fun z hz hzK => h₁.1.1 z (mem_univ _) fun hzK₁ => hzK ((hagree z hz).1 hzK₁),
      fun a ha haK V hV => ?_⟩
    obtain ⟨w, hw, w', hw', hwK, hw'K, hne⟩ := h₁.1.2 a (mem_univ _) ((hagree a ha).2 haK) _
      (inter_mem hV (hU.mem_nhds ha))
    exact ⟨w, hw.1, w', hw'.1, fun hwK' => hwK ((hagree w hw.2).2 hwK'),
      fun hwK' => hw'K ((hagree w' hw'.2).2 hwK'), hne⟩
  obtain ⟨c, hc⟩ := (h.1.mono (subset_univ _)).exists_eq_add hU
    (isPreconnected_compl_symm_image e isCompact_square convex_square hQt)
    (fun a _ ha => heven a ha) hcol
  -- far away both colourings vanish, so the constant is zero
  obtain ⟨w, hw, hw', hwK, hwD⟩ :=
    (h.2.and (h₁.2.and (inter_mem hK.compl_mem_cocompact hDc.compl_mem_cocompact))).exists
  have h0 : c = 0 := by
    have h1 := hc w hwD hwK
    rw [hw, hw', zero_add] at h1
    exact h1.symm
  have hmD : m ∉ e.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1} := by
    intro hmD
    have h1 := hM m ⟨hDs hmD, hm⟩
    obtain ⟨w, hw, rfl⟩ := hmD
    rw [e.right_inv (hQt hw)] at h1
    exact absurd hw (not_le.2 h1)
  rw [hc m hmD hmK, h0, add_zero]

/-! ### Adding the boundary circle of a disc -/

/-- The image of an injective map of the closed unit disc, without the image of the unit
circle, is the image of the open unit disc. -/
theorem range_diff_image_sphere {S : Type*} {f : Metric.closedBall (0 : ℂ) 1 → S}
    (hf : Function.Injective f) :
    range f \ f '' {z | ‖(z : ℂ)‖ = 1} = f '' {z | ‖(z : ℂ)‖ < 1} := by
  ext y
  constructor
  · rintro ⟨⟨x, rfl⟩, hy⟩
    have hx : ‖(x : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
    exact ⟨x, lt_of_le_of_ne hx fun h => hy ⟨x, h, rfl⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨mem_range_self x, ?_⟩
    rintro ⟨x', hx', h⟩
    rw [hf h] at hx'
    exact (ne_of_lt hx) hx'

/-- A closed disc of the plane is compact. -/
theorem IsDisk.isCompact_disc (hD : IsDisk B C) : IsCompact B := by
  obtain ⟨f, hf, rfl, -⟩ := hD
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  exact isCompact_range hf.continuous

/-- The boundary circle of a closed disc lies in the disc. -/
theorem IsDisk.circle_subset (hD : IsDisk B C) : C ⊆ B := by
  obtain ⟨f, hf, rfl, rfl⟩ := hD
  exact image_subset_range _ _

/-- A closed disc of the plane without its boundary circle is open. -/
theorem IsDisk.isOpen_diff (hD : IsDisk B C) : IsOpen (B \ C) := by
  obtain ⟨f, hf, rfl, rfl⟩ := hD
  rw [range_diff_image_sphere hf.injective]
  exact Brouwer.isOpen_image_ball_of_continuous_of_injective (E := ℂ) (F := ℂ) (H := ℂ) rfl
    continuous_id Function.injective_id (fun q => ⟨OpenPartialHomeomorph.refl ℂ, mem_univ q⟩)
    hf.continuous hf.injective

/-- The points of the boundary circle of a closed disc are limits of points of the disc off
the circle. -/
theorem IsDisk.subset_closure_diff (hD : IsDisk B C) : C ⊆ closure (B \ C) := by
  obtain ⟨f, hf, rfl, rfl⟩ := hD
  rw [range_diff_image_sphere hf.injective]
  rintro _ ⟨u, -, rfl⟩
  refine image_closure_subset_closure_image hf.continuous (mem_image_of_mem f ?_)
  rw [closure_subtype]
  have himage : ((↑) : Metric.closedBall (0 : ℂ) 1 → ℂ) '' {z | ‖(z : ℂ)‖ < 1} =
      Metric.ball 0 1 := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mem_ball_zero_iff.2 hx
    · intro hz
      exact ⟨⟨z, Metric.ball_subset_closedBall hz⟩, mem_ball_zero_iff.1 hz, rfl⟩
  rw [himage, closure_ball (0 : ℂ) one_ne_zero]
  exact u.2

/-- The points of the boundary circle of a closed disc of the plane are limits of points off
the disc: by the invariance of domain, the inverse of the embedding of the unit disc maps the
interior of the disc onto an open subset of the closed unit disc. -/
theorem IsDisk.subset_closure_compl (hD : IsDisk B C) : C ⊆ closure Bᶜ := by
  obtain ⟨f, hf, rfl, rfl⟩ := hD
  rintro _ ⟨u, hu, rfl⟩
  by_contra hcl
  classical
  have hint : f u ∈ interior (range f) := by
    rw [closure_compl] at hcl
    exact not_not.1 hcl
  let g : ℂ → ℂ := fun y =>
    if hy : y ∈ range f then ((hf.toHomeomorph.symm ⟨y, hy⟩ : Metric.closedBall (0 : ℂ) 1) : ℂ)
    else 0
  have hgf : ∀ x, g (f x) = x := by
    intro x
    simp only [g, dif_pos (mem_range_self x), hf.toHomeomorph_symm_apply]
  have hgc : ContinuousOn g (range f) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hres : (range f).domRestrict g =
        fun y => ((hf.toHomeomorph.symm y : Metric.closedBall (0 : ℂ) 1) : ℂ) := by
      funext y
      simp only [g, domRestrict_apply, dif_pos y.2, Subtype.coe_eta]
    rw [hres]
    exact continuous_subtype_val.comp hf.toHomeomorph.symm.continuous
  have hginj : InjOn g (range f) := by
    rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩ hxx'
    rw [hgf, hgf] at hxx'
    rw [Subtype.ext hxx']
  have hopen : IsOpen (g '' interior (range f)) :=
    Brouwer.isOpen_image_of_injOn isOpen_interior (hgc.mono interior_subset)
      (hginj.mono interior_subset)
  have hsub : g '' interior (range f) ⊆ Metric.closedBall 0 1 := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, rfl⟩ := interior_subset hy
    rw [hgf]
    exact x.2
  have hu' : (u : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [← interior_closedBall (0 : ℂ) one_ne_zero]
    exact interior_maximal hsub hopen ⟨f u, hint, hgf u⟩
  exact (mem_ball_zero_iff.1 hu').ne hu

open Classical in
/-- Adding to a closed set the boundary circle of a closed disc that misses it changes the
outer colouring by the indicator function of the open disc. -/
theorem IsOuterColouring.add_indicator (hD : IsDisk B C) (hK' : IsClosed K')
    (hBK : B ∩ K' = ∅) (h : IsOuterColouring K' χ') :
    IsOuterColouring (K' ∪ C) fun z => χ' z + if z ∈ B \ C then 1 else 0 := by
  have hB : IsCompact B := hD.isCompact_disc
  have hCB : C ⊆ B := hD.circle_subset
  have hO : IsOpen (B \ C) := hD.isOpen_diff
  have hBK' : ∀ z ∈ B, z ∉ K' := fun z hz hzK => eq_empty_iff_forall_notMem.1 hBK z ⟨hz, hzK⟩
  refine ⟨⟨fun z _ hz => ?_, fun a _ ha V hV => ?_⟩, ?_⟩
  · have hzK : z ∉ K' := fun h' => hz (Or.inl h')
    have hzC : z ∉ C := fun h' => hz (Or.inr h')
    by_cases hzB : z ∈ B
    · filter_upwards [h.1.1 z (mem_univ z) hzK, hO.mem_nhds ⟨hzB, hzC⟩] with w hw hwO
      rw [hw, if_pos hwO, if_pos ⟨hzB, hzC⟩]
    · filter_upwards [h.1.1 z (mem_univ z) hzK, hB.isClosed.isOpen_compl.mem_nhds hzB]
        with w hw hwB
      rw [hw, if_neg fun h' => hwB h'.1, if_neg fun h' => hzB h'.1]
  · rcases ha with ha | ha
    · have haB : a ∉ B := fun h' => hBK' a h' ha
      obtain ⟨w, hw, w', hw', hwK, hw'K, hne⟩ := h.1.2 a (mem_univ a) ha (V ∩ Bᶜ)
        (inter_mem hV (hB.isClosed.isOpen_compl.mem_nhds haB))
      refine ⟨w, hw.1, w', hw'.1, fun h' => h'.elim hwK fun hC => hw.2 (hCB hC),
        fun h' => h'.elim hw'K fun hC => hw'.2 (hCB hC), ?_⟩
      beta_reduce
      rw [if_neg fun h' => hw.2 h'.1, if_neg fun h' => hw'.2 h'.1, add_zero, add_zero]
      exact hne
    · have haK : a ∉ K' := hBK' a (hCB ha)
      have hW : V ∩ {w | χ' w = χ' a} ∩ K'ᶜ ∈ 𝓝 a :=
        inter_mem (inter_mem hV (h.1.1 a (mem_univ a) haK)) (hK'.isOpen_compl.mem_nhds haK)
      obtain ⟨w, ⟨⟨hwV, hwχ⟩, hwK⟩, hwO⟩ :=
        mem_closure_iff_nhds.1 (hD.subset_closure_diff ha) _ hW
      obtain ⟨w', ⟨⟨hw'V, hw'χ⟩, hw'K⟩, hw'B⟩ :=
        mem_closure_iff_nhds.1 (hD.subset_closure_compl ha) _ hW
      refine ⟨w, hwV, w', hw'V, fun h' => h'.elim hwK hwO.2,
        fun h' => h'.elim hw'K fun hC => hw'B (hCB hC), ?_⟩
      beta_reduce
      rw [if_pos hwO, if_neg fun h' => hw'B h'.1, show χ' w = χ' a from hwχ,
        show χ' w' = χ' a from hw'χ, add_zero]
      intro heq
      have h10 : (1 : ZMod 2) = 0 := add_left_cancel (a := χ' a) (by rw [heq, add_zero])
      exact absurd h10 (by decide)
  · filter_upwards [h.2, hB.compl_mem_cocompact] with z hz hzB
    rw [hz, if_neg fun h' => hzB h'.1, add_zero]

/-! ### The sign of the enclosed marked points -/

/-- The sign `1` of the colour `0` and `-1` of the colour `1`, in `ZMod 3`. -/
def paritySign (a : ZMod 2) : ZMod 3 := if a = 0 then 1 else -1

/-- The sign is multiplicative. -/
theorem paritySign_add (a b : ZMod 2) : paritySign (a + b) = paritySign a * paritySign b := by
  revert a b
  decide

open Classical in
/-- The sign `(-1) ^ n` in `ZMod 3`, where `n` is the number of the points of the finite set `M`
that have colour `1` in an outer colouring of the complement of `K`; it is `1` if there is no
outer colouring. -/
noncomputable def markedSign (M : Finset ℂ) (K : Set ℂ) : ZMod 3 :=
  if h : ∃ χ, IsOuterColouring K χ then ∏ m ∈ M, paritySign (Classical.choose h m) else 1

/-- The sign of the enclosed marked points is computed by every outer colouring. -/
theorem markedSign_eq {M : Finset ℂ} (hK : IsCompact K)
    (heven : ∀ a ∈ K, PlanarAt K a {z | z.im = 0} ∨ PlanarAt K a cross)
    (hM : ∀ m ∈ M, m ∉ K) (h : IsOuterColouring K χ) :
    markedSign M K = ∏ m ∈ M, paritySign (χ m) := by
  have hex : ∃ χ, IsOuterColouring K χ := ⟨χ, h⟩
  rw [markedSign, dif_pos hex]
  refine Finset.prod_congr rfl fun m hm => ?_
  rw [(Classical.choose_spec hex).eq_of_notMem hK heven h (hM m hm)]

/-- The empty set encloses no marked point. -/
theorem markedSign_empty (M : Finset ℂ) : markedSign M ∅ = 1 := by
  have h : IsOuterColouring ∅ fun _ => (0 : ZMod 2) :=
    ⟨⟨fun _ _ _ => Eventually.of_forall fun _ => rfl, fun _ _ ha => (notMem_empty _ ha).elim⟩,
      Eventually.of_forall fun _ => rfl⟩
  rw [markedSign_eq isCompact_empty (fun a ha => (notMem_empty a ha).elim)
    (fun m _ => notMem_empty m) h]
  simp [paritySign]

/-- A homeomorphism of the plane that fixes the marked points does not change the sign of the
enclosed marked points. -/
theorem markedSign_image {M : Finset ℂ} (hK : IsCompact K)
    (heven : ∀ a ∈ K, PlanarAt K a {z | z.im = 0} ∨ PlanarAt K a cross) (e : ℂ ≃ₜ ℂ)
    (heven' : ∀ a ∈ e '' K, PlanarAt (e '' K) a {z | z.im = 0} ∨ PlanarAt (e '' K) a cross)
    (he : ∀ m ∈ M, e m = m) (hM : ∀ m ∈ M, m ∉ K) :
    markedSign M (e '' K) = markedSign M K := by
  obtain ⟨χ, hχ⟩ := exists_isOuterColouring hK heven
  have hM' : ∀ m ∈ M, m ∉ e '' K := by
    rintro m hm ⟨x, hx, hxm⟩
    have : x = m := e.injective (hxm.trans (he m hm).symm)
    exact hM m hm (this ▸ hx)
  rw [markedSign_eq (hK.image e.continuous) heven' hM' (hχ.image e), markedSign_eq hK heven hM hχ]
  refine Finset.prod_congr rfl fun m hm => ?_
  have : e.symm m = m := by
    rw [Homeomorph.symm_apply_eq, he m hm]
  rw [Function.comp_apply, this]

/-- Resolving a crossing does not change the sign of the enclosed marked points. -/
theorem markedSign_of_isResolution {M : Finset ℂ} {p : ℂ} (hK : IsCompact K)
    (heven : ∀ a ∈ K, PlanarAt K a {z | z.im = 0} ∨ PlanarAt K a cross)
    (hK₁ : IsCompact K₁)
    (heven₁ : ∀ a ∈ K₁, PlanarAt K₁ a {z | z.im = 0} ∨ PlanarAt K₁ a cross)
    (hres : IsResolution (M : Set ℂ) K p K₁ K₂) (hM : ∀ m ∈ M, m ∉ K)
    (hM₁ : ∀ m ∈ M, m ∉ K₁) : markedSign M K₁ = markedSign M K := by
  obtain ⟨χ, hχ⟩ := exists_isOuterColouring hK heven
  obtain ⟨χ₁, hχ₁⟩ := exists_isOuterColouring hK₁ heven₁
  rw [markedSign_eq hK₁ heven₁ hM₁ hχ₁, markedSign_eq hK heven hM hχ]
  refine Finset.prod_congr rfl fun m hm => ?_
  rw [hχ.eq_of_isResolution hK heven hres hχ₁ (Finset.mem_coe.2 hm) (hM m hm)]

/-- Adding the boundary circle of a closed disc that misses a set multiplies the sign of the
enclosed marked points by `(-1) ^ n`, with `n` the number of marked points in the disc. -/
theorem markedSign_union_circle {M : Finset ℂ} (hD : IsDisk B C) (hK' : IsCompact K')
    (heven' : ∀ a ∈ K', PlanarAt K' a {z | z.im = 0} ∨ PlanarAt K' a cross)
    (hC : IsCompact C)
    (heven : ∀ a ∈ K' ∪ C, PlanarAt (K' ∪ C) a {z | z.im = 0} ∨ PlanarAt (K' ∪ C) a cross)
    (hBK : B ∩ K' = ∅) (hM : ∀ m ∈ M, m ∉ K' ∪ C) :
    markedSign M (K' ∪ C) = markedSign M K' * (-1) ^ (B ∩ (M : Set ℂ)).ncard := by
  classical
  obtain ⟨χ', hχ'⟩ := exists_isOuterColouring hK' heven'
  rw [markedSign_eq (hK'.union hC) heven hM (hχ'.add_indicator hD hK'.isClosed hBK),
    markedSign_eq hK' heven' (fun m hm hmK => hM m hm (Or.inl hmK)) hχ']
  simp only [paritySign_add, Finset.prod_mul_distrib]
  congr 1
  have hset : B ∩ (M : Set ℂ) = ((M.filter fun m => m ∈ B : Finset ℂ) : Set ℂ) := by
    ext m
    simp [and_comm]
  rw [hset, ncard_coe_finset, ← Finset.prod_const, Finset.prod_filter]
  refine Finset.prod_congr rfl fun m hm => ?_
  have hmC : m ∉ C := fun hmC => hM m hm (Or.inr hmC)
  by_cases hmB : m ∈ B
  · rw [if_pos (show m ∈ B \ C from ⟨hmB, hmC⟩), if_pos hmB]
    rfl
  · rw [if_neg (fun h : m ∈ B \ C => hmB h.1), if_neg hmB]
    rfl

/-- The sign of the marked points enclosed by the union of two transverse sets is the product
of the signs for the two sets. -/
theorem markedSign_union {M : Finset ℂ} (hK₁ : IsCompact K₁)
    (heven₁ : ∀ a ∈ K₁, PlanarAt K₁ a {z | z.im = 0} ∨ PlanarAt K₁ a cross)
    (hK₂ : IsCompact K₂)
    (heven₂ : ∀ a ∈ K₂, PlanarAt K₂ a {z | z.im = 0} ∨ PlanarAt K₂ a cross)
    (heven : ∀ a ∈ K₁ ∪ K₂, PlanarAt (K₁ ∪ K₂) a {z | z.im = 0} ∨ PlanarAt (K₁ ∪ K₂) a cross)
    (htr : ∀ p ∈ K₁ ∩ K₂, ∃ e : OpenPartialHomeomorph ℂ ℂ, p ∈ e.source ∧ e p = 0 ∧
      e '' (K₁ ∩ e.source) = {z | z.im = 0} ∩ e.target ∧
      e '' (K₂ ∩ e.source) = {z | z.re = 0} ∩ e.target)
    (hM : ∀ m ∈ M, m ∉ K₁ ∪ K₂) :
    markedSign M (K₁ ∪ K₂) = markedSign M K₁ * markedSign M K₂ := by
  obtain ⟨χ₁, hχ₁⟩ := exists_isOuterColouring hK₁ heven₁
  obtain ⟨χ₂, hχ₂⟩ := exists_isOuterColouring hK₂ heven₂
  rw [markedSign_eq (hK₁.union hK₂) heven hM (hχ₁.add hK₁.isClosed hK₂.isClosed htr hχ₂),
    markedSign_eq hK₁ heven₁ (fun m hm hmK => hM m hm (Or.inl hmK)) hχ₁,
    markedSign_eq hK₂ heven₂ (fun m hm hmK => hM m hm (Or.inr hmK)) hχ₂]
  simp only [paritySign_add, Finset.prod_mul_distrib]

end MarkedSurface
