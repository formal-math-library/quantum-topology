/-
Orientations of isometries that a local homeomorphism relates.
-/
import Canon.Lemmas.Hyperbolic.OrientedStructure

/-!
# Isometries related by a local homeomorphism

A local homeomorphism `F` of hyperbolic space to itself preserves the orientation everywhere or
reverses it everywhere.  So an isometry `g` with `F ∘ f = g ∘ F` preserves the orientation if `f`
does.

## Main result

* `RefinedNotions.mem_orientationPreserving_of_isLocalHomeomorph`
-/

noncomputable section

open Hyperbolic Hyperbolic.UpperHalfSpace Set Topology

namespace RefinedNotions

/-- Near every point a local homeomorphism is injective in coordinates. -/
theorem exists_injOn_coordinateMap {F : UpperHalfSpace → UpperHalfSpace} (hF : IsLocalHomeomorph F)
    (p : UpperHalfSpace) : ∃ U : Set (ℂ × ℝ), IsOpen U ∧ coords p ∈ U ∧
      ContinuousOn (coordinateMap F) U ∧ InjOn (coordinateMap F) U := by
  obtain ⟨e, hp, he⟩ := hF p
  refine ⟨coords '' e.source, isOpenEmbedding_coords.isOpenMap _ e.open_source,
    mem_image_of_mem _ hp, ?_, ?_⟩
  · rintro _ ⟨q, -, rfl⟩
    exact (continuousAt_coordinateMap hF.continuous q.t_pos).continuousWithinAt
  · rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ h
    rw [coordinateMap_coords, coordinateMap_coords, he] at h
    rw [e.injOn hq hq' (coords_injective h)]

/-- A local homeomorphism or its mirror image preserves the orientation at every point. -/
theorem isOrientationPreservingAt_or {F : UpperHalfSpace → UpperHalfSpace}
    (hF : IsLocalHomeomorph F) :
    (∀ p, IsOrientationPreservingAt (coordinateMap F) (coords p)) ∨
      ∀ p, IsOrientationPreservingAt (conjHeight ∘ coordinateMap F) (coords p) := by
  have hor : ∀ p, IsOrientationPreservingAt (coordinateMap F) (coords p) ∨
      IsOrientationPreservingAt (conjHeight ∘ coordinateMap F) (coords p) := fun p => by
    obtain ⟨U, hU, hp, hc, hi⟩ := exists_injOn_coordinateMap hF p
    exact LocalDegree.isOrientationPreservingAt_or_comp_of_det_neg
      (by simp [Complex.finrank_real_complex]) hU hc hi hp conjHeight det_conjHeight_neg
  have hopen : IsClopen {p | IsOrientationPreservingAt (coordinateMap F) (coords p)} := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun p hp => ?_⟩, isOpen_iff_mem_nhds.2 fun p hp => ?_⟩ <;>
      obtain ⟨U, hU, hpU, hc, hi⟩ := exists_injOn_coordinateMap hF p
    · have h := (hor p).resolve_left hp
      filter_upwards [continuous_coords.continuousAt.eventually
        (LocalDegree.eventually_isOrientationPreservingAt' hU
          (conjHeight.continuous.comp_continuousOn hc)
          (fun y hy z hz e => hi hy hz (conjHeight.injective e)) hpU h)] with q hq hq'
      obtain ⟨V, hV, hqV, hc', hi'⟩ := exists_injOn_coordinateMap hF q
      exact LocalDegree.not_isOrientationPreservingAt_comp_of_det_neg hV hc' hi' hqV conjHeight
        det_conjHeight_neg hq' hq
    · exact continuous_coords.continuousAt.eventually
        (LocalDegree.eventually_isOrientationPreservingAt' hU hc hi hpU hp)
  rcases isClopen_iff.1 hopen with h | h
  · exact .inr fun p => (hor p).resolve_left fun hp => absurd (h ▸ hp : p ∈ (∅ : Set _))
      (notMem_empty p)
  · exact .inl fun p => eq_univ_iff_forall.1 h p

/-- Maps read in coordinates compose near the coordinates of a point. -/
theorem coordinateMap_comp_eventuallyEq (F G : UpperHalfSpace → UpperHalfSpace)
    (p : UpperHalfSpace) :
    coordinateMap F ∘ coordinateMap G =ᶠ[𝓝 (coords p)] coordinateMap (F ∘ G) := by
  filter_upwards [isOpenEmbedding_coords.isOpen_range.mem_nhds (mem_range_self p)]
  rintro _ ⟨q, rfl⟩
  rw [Function.comp_apply, coordinateMap_coords, coordinateMap_coords, coordinateMap_coords]
  rfl

/-- The mirror image of a map, read in coordinates. -/
theorem coordinateMap_reflection_comp_eventuallyEq (F : UpperHalfSpace → UpperHalfSpace)
    (p : UpperHalfSpace) :
    conjHeight ∘ coordinateMap F =ᶠ[𝓝 (coords p)] coordinateMap (reflection ∘ F) := by
  filter_upwards [isOpenEmbedding_coords.isOpen_range.mem_nhds (mem_range_self p)]
  rintro _ ⟨q, rfl⟩
  rw [Function.comp_apply, coordinateMap_coords, coordinateMap_coords, Function.comp_apply,
    coords_reflection]

/-- **An isometry that a local homeomorphism relates to one that preserves the orientation**
preserves it, too. -/
theorem mem_orientationPreserving_of_isLocalHomeomorph {F : UpperHalfSpace → UpperHalfSpace}
    (hF : IsLocalHomeomorph F) {f g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hf : f ∈ orientationPreserving) (h : ∀ p, F (f p) = g (F p)) : g ∈ orientationPreserving := by
  -- it suffices to treat maps that preserve the orientation
  have key : ∀ {F : UpperHalfSpace → UpperHalfSpace} {g : UpperHalfSpace ≃ᵢ UpperHalfSpace},
      IsLocalHomeomorph F → (∀ p, F (f p) = g (F p)) →
      (∀ p, IsOrientationPreservingAt (coordinateMap F) (coords p)) →
        g ∈ orientationPreserving := fun {F g} hF h hpos => by
    obtain ⟨B, rfl⟩ := hf
    obtain ⟨A, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection g
    · exact ⟨A, rfl⟩
    let p : UpperHalfSpace := UpperHalfSpace.mk 0 1 one_pos
    obtain ⟨U, hU, hp, hc, hi⟩ := exists_injOn_coordinateMap hF p
    refine absurd ?_ (LocalDegree.not_isOrientationPreservingAt_comp_of_det_neg hU hc hi hp
      conjHeight det_conjHeight_neg (hpos p))
    have h1 : IsOrientationPreservingAt (coordinateMap (F ∘ moebius B)) (coords p) := by
      refine (IsOrientationPreservingAt.comp (k := coordinateMap F) ?_
        (isOrientationPreservingAt_moebius B (x := coords p) p.t_pos)).congr
          (coordinateMap_comp_eventuallyEq F (moebius B) p)
      rw [coordinateMap_coords]
      exact hpos _
    rw [show F ∘ moebius B = moebius A ∘ reflection ∘ F from funext h] at h1
    have h2 : IsOrientationPreservingAt (coordinateMap (reflection ∘ F)) (coords p) := by
      have h3 := (isOrientationPreservingAt_moebius A⁻¹
        (x := coords (moebius A (reflection (F p)))) (t_pos _))
      refine (IsOrientationPreservingAt.comp (g := coordinateMap (moebius A ∘ reflection ∘ F))
        (k := coordinateMap (moebius A⁻¹)) ?_ h1).congr
        ((coordinateMap_comp_eventuallyEq _ _ p).trans (.of_eq ?_))
      · rwa [coordinateMap_coords]
      · congr 1
        funext q
        simp [map_inv]
    exact h2.congr (coordinateMap_reflection_comp_eventuallyEq F p).symm
  rcases isOrientationPreservingAt_or hF with hpos | hpos
  · exact key hF h hpos
  · have h1 := reflection_mul_mul_reflection_mem (key (F := reflection ∘ F)
      (g := reflection * g * reflection)
      (reflection.toHomeomorph.isLocalHomeomorph.comp hF) (fun p => by
        simp only [Function.comp_apply, IsometryEquiv.mul_apply, reflection_reflection, h])
      fun p => (hpos p).congr (coordinateMap_reflection_comp_eventuallyEq F p))
    rwa [show reflection * (reflection * g * reflection) * reflection = g from by
      rw [mul_assoc, mul_assoc, reflection_mul_reflection, mul_one, ← mul_assoc,
        reflection_mul_reflection, one_mul]] at h1

end RefinedNotions
