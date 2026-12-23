/-
Homeomorphisms that carry drawn webs with their labels carry strands to strands.
-/
import Canon.Lemmas.Skein.Spider.Drawing.CarriedFaces
import Canon.Lemmas.Skein.Spider.Drawing.LabelledIsotopy
import Canon.Lemmas.Skein.Spider.Drawing.Slices
import Canon.Lemmas.Skein.Spider.Drawing.Stars

/-!
# Strands of drawings that are carried onto each other

A homeomorphism of the plane that carries one drawn web with its labels onto another keeps the sides
of each strand and its colour, or it exchanges the sides and the strand is read in the other
direction.

## Main results

* `Skein.PlanarWebSignature.CarriesLabels.exists_corresponds`: the strand that is carried to a given
  strand.
-/

open Complex Set Topology Filter

namespace Skein.WebDrawing

open Numbers

/-- The rays of a line go up and down in turn. -/
theorem lt_im_add_mul_exp (z : ℂ) {r : ℝ} (hr : 0 < r) (s : ℝ) (k : ℤ) :
    (Even k → z.im < (z + r * exp ((slopeAngle s - k * Real.pi : ℝ) * I)).im) ∧
      (¬ Even k → (z + r * exp ((slopeAngle s - k * Real.pi : ℝ) * I)).im < z.im) := by
  have hc := mul_pos hr (Real.cos_arctan_pos s)
  constructor
  · rintro ⟨q, rfl⟩
    have e : slopeAngle s - (q + q : ℤ) * Real.pi = slopeAngle s - q * (2 * Real.pi) := by
      push_cast
      ring
    rw [e, exp_sub_mul_two_pi, add_mul_exp_slopeAngle]
    simpa using hc
  · intro hk
    obtain ⟨q, rfl⟩ := Int.not_even_iff_odd.1 hk
    have e : slopeAngle s - (2 * q + 1 : ℤ) * Real.pi =
        slopeAngle s - Real.pi - q * (2 * Real.pi) := by
      push_cast
      ring
    rw [e, exp_sub_mul_two_pi, add_mul_exp_slopeAngle_sub_pi]
    simpa using hc

end Skein.WebDrawing

namespace Skein.PlanarWebSignature

open WebDrawing

variable {S : PlanarWebSignature} {t : List S.Colour} {d d' : S.Web [] t} {ψ : ℂ ≃ₜ ℂ}

/-- The points of the pieces have integral heights. -/
theorem ne_point_of_forall_ne {W : Numbers} {z : ℂ} (hz : ∀ n : ℤ, z.im ≠ n) (j : ℕ) :
    z ≠ W.point j := fun e => hz (2 * j - 2 * W.length + 1) <| by
  rw [e]
  simp [Numbers.point, Numbers.height]

/-- A homeomorphism that carries the labels of a drawn web carries each strand, with its sides and
its colour, to a strand, read in the same or in the opposite direction. -/
theorem CarriesLabels.exists_corresponds (h : CarriesLabels ψ d.1 d'.1) {x' : ℕ × ℕ}
    (hx' : x' ∈ (numbers d').strandIndex) :
    ∃ s x, (numbers d).Corresponds (numbers d') (vertexLayers d.1) (vertexLayers d'.1) ψ s x x' ∧
      (levelWord [] d'.1 x'.1)[x'.2]? = bif s then (levelWord [] d.1 x.1)[x.2]? else
        ((levelWord [] d.1 x.1)[x.2]?).map S.dual := by
  have hD : ψ '' (numbers d).drawing = (numbers d').drawing := by
    rw [← drawing_eq, ← drawing_eq, h.image_drawing]
  have hS : ψ '' ((numbers d).drawing \ (numbers d).nodes (vertexLayers d.1)) =
      (numbers d').drawing \ (numbers d').nodes (vertexLayers d'.1) := by
    rw [image_sdiff ψ.injective, hD, ← nodes_eq, ← nodes_eq, h.image_nodes]
  obtain ⟨z, hz', hi, hi'⟩ := (isGraph_numbers d).exists_mem_strandSet hD hx'
  have hzD : z ∈ (numbers d).drawing := ψ.injective.mem_set_image.1
    (hD ▸ Numbers.strandSet_subset_drawing hx' hz')
  obtain ⟨x, hx, hz⟩ := (isGraph_numbers d).exists_strandSet ⟨hzD, fun ⟨j, _, _, e⟩ =>
    ne_point_of_forall_ne hi j e⟩
  obtain ⟨s, hg, hc⟩ := (isGraph_numbers d).seesComponents_strand hx hz hi
  obtain ⟨s', hg', hc'⟩ := (isGraph_numbers d').seesComponents_strand hx' hz' hi'
  obtain ⟨c, hxc⟩ : ∃ c, (levelWord [] d.1 x.1)[x.2]? = some c :=
    ⟨_, List.getElem?_eq_getElem hx.2⟩
  obtain ⟨c', hxc'⟩ : ∃ c, (levelWord [] d'.1 x'.1)[x'.2]? = some c :=
    ⟨_, List.getElem?_eq_getElem hx'.2⟩
  have hV := eventually_view_eq d (fun j _ => ne_point_of_forall_ne hi j) hx.1 hxc hz
  have hV' := eventually_view_eq d' (fun j _ => ne_point_of_forall_ne hi' j) hx'.1 hxc' hz'
  have ht : Tendsto (fun r : ℝ => z + r * exp ((Numbers.slopeAngle s - (0 : ℤ) * Real.pi : ℝ) * I))
      (𝓝[>] 0) (𝓝[drawing d.1] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun r : ℝ =>
          z + r * exp ((Numbers.slopeAngle s - (0 : ℤ) * Real.pi : ℝ) * I) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [hg.eventually_iff] with r hr
      rw [drawing_eq]
      exact (hr _).2 ⟨0, rfl⟩
  obtain ⟨k, hk⟩ := hc.exists_shift hg hg' (isOrientationPreservingAt_of_fix h.fix z) hD hS
    (Numbers.image_outside h.fix hD) hc'
  have h₀ := (hk 0).1.eventually (p := fun w => (Even k → (ψ z).im < w.im) ∧
    (¬Even k → w.im < (ψ z).im)) (eventually_map.2 (eventually_mem_nhdsWithin.mono fun ρ hρ => by
      simpa only [zero_add] using lt_im_add_mul_exp (ψ z) hρ s' k))
  have h₂ := ht.eventually (h.view_eq z (drawing_eq d ▸ hzD))
  have h₃ := ht.eventually ((CarriesLabels.tendsto h.image_drawing z).eventually hV')
  obtain ⟨r, hdir, h₁, h₂, h₃, hr⟩ :=
    (h₀.and ((ht.eventually hV).and (h₂.and (h₃.and self_mem_nhdsWithin)))).exists
  obtain ⟨-, hE, hF⟩ := hk 0
  have hF' := (hk 1).2.2
  have hup := (lt_im_add_mul_exp z hr s 0).1 (by simp)
  rw [h₁, h₃] at h₂
  refine ⟨decide (Even k), x, ⟨hx, hx', hE, ?_⟩, ?_⟩
  · by_cases hk : Even k
    · simp [hk, Int.even_add] at hF hF' ⊢
      exact ⟨hF', hF⟩
    · simp [hk, Int.even_add] at hF hF' ⊢
      exact ⟨hF, hF'⟩
  · rw [hxc, hxc']
    have hcol := (Set.ext_iff.1 h₂ (.inl c)).1 (.inl ⟨hup, rfl⟩)
    by_cases hk : Even k
    · obtain ⟨-, e⟩ | ⟨hlt, -⟩ := hcol
      · simp [hk, Sum.inl.inj e]
      · exact absurd hlt (hdir.1 hk).not_gt
    · obtain ⟨hlt, -⟩ | ⟨-, e⟩ := hcol
      · exact absurd hlt (hdir.2 hk).not_gt
      · simp [hk, Sum.inl.inj e, S.dual_dual _]

end Skein.PlanarWebSignature
