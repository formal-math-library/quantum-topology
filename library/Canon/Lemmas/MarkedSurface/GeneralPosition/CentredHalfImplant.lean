/-
Implanting a homeomorphism of the unit half-disc of a half-planar chart.
-/
import Canon.Lemmas.MarkedSurface.GeneralPosition.MarkedTools

/-!
# Moving a subset by a homeomorphism of a half-disc of a half-planar chart

A homeomorphism `H` of the plane which is the identity off the open unit disc and on the closed
lower half-plane is isotopic to the identity by the Alexander trick, through homeomorphisms with
the same two properties; in particular these preserve the closed upper half-plane and fix the
origin.  Carried to a Hausdorff space by a half-planar chart whose image contains the closed unit
half-disc, the isotopy moves every subset `L` by an ambient isotopy which fixes the marked
points, provided that the only marked point over the half-disc is the centre: the new subset
agrees with `L` off the half-disc of the chart, and its picture in the chart is the image under
`H` of the picture of `L`.

* `MarkedSurface.exists_homeomorph_implant_halfDisc`: the homeomorphism of the space.
* `MarkedSurface.ambientIsotopic_implant_halfDisc`: the move, the new subset described point by
  point.
* `MarkedSurface.ambientIsotopic_implant_halfDisc_image`: the move, the picture of the new
  subset described as an image.
-/

open Set Metric Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-- The closed unit half-disc is a compact subset of the closed upper half-plane. -/
theorem isCompact_halfDisc : IsCompact {z : halfPlane | ‖(z : ℂ)‖ ≤ 1} := by
  have hcl : IsClosed (halfPlane : Set ℂ) := isClosed_le continuous_const Complex.continuous_im
  have h := hcl.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_closedBall (0 : ℂ) 1)
  have he : {z : halfPlane | ‖(z : ℂ)‖ ≤ 1} = Subtype.val ⁻¹' closedBall (0 : ℂ) 1 := by
    ext z
    rw [mem_preimage, mem_closedBall_zero_iff, mem_ofPred_eq]
  rw [he]
  exact h

/-- **A homeomorphism of a half-disc implanted through a half-planar chart.**  Let the target of
the half-planar chart `f` of the Hausdorff space `S` contain the closed unit half-disc, no marked
point lying over the half-disc except over its centre, and let `H` be a homeomorphism of the
plane which is the identity off the open unit disc and on the closed lower half-plane.  Then
there is a homeomorphism `h` of `S` which carries every subset to an ambient isotopic one, is
the identity off the half-disc of the chart, maps this half-disc into itself and reads `H` in
the chart. -/
theorem exists_homeomorph_implant_halfDisc [T2Space S] (f : OpenPartialHomeomorph S halfPlane)
    (hf : ∀ z : halfPlane, ‖(z : ℂ)‖ ≤ 1 → z ∈ f.target)
    (hM : ∀ x ∈ f.source ∩ M, ‖(f x : ℂ)‖ ≤ 1 → (f x : ℂ) = 0)
    (H : ℂ ≃ₜ ℂ) (hH : ∀ z : ℂ, 1 ≤ ‖z‖ ∨ z.im ≤ 0 → H z = z) :
    ∃ h : S ≃ₜ S, (∀ A : Set S, AmbientIsotopic M A (h '' A)) ∧
      (∀ x, x ∉ f.symm '' {z : halfPlane | ‖(z : ℂ)‖ ≤ 1} → h x = x) ∧
      (∀ x ∈ f.symm '' {z : halfPlane | ‖(z : ℂ)‖ ≤ 1},
        h x ∈ f.symm '' {z : halfPlane | ‖(z : ℂ)‖ ≤ 1}) ∧
      ∀ x ∈ f.source, h x ∈ f.source ∧ (f (h x) : ℂ) = H (f x) := by
  obtain ⟨G, G', hG, hG', hl, hr, hfix, h0, h1, hform⟩ :=
    exists_isotopy_disc H fun z hz => hH z (Or.inl hz)
  -- the family fixes the closed lower half-plane
  have hlow : ∀ (t : unitInterval) (z : ℂ), z.im ≤ 0 → G t z = z := by
    intro t z hz
    rcases eq_or_ne (t : ℝ) 0 with ht | ht
    · rw [show t = 0 from Subtype.ext ht, h0]
    · have h2 : ((t : ℝ)⁻¹ • z).im ≤ 0 := by
        rw [Complex.smul_im, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 t.2.1) hz
      rw [hform t ht, hH _ (Or.inr h2), smul_smul, mul_inv_cancel₀ ht, one_smul]
  -- hence it preserves the closed upper half-plane, and so does the inverse family
  have hup : ∀ (t : unitInterval) (z : ℂ), z ∈ halfPlane → G t z ∈ halfPlane := by
    intro t z hz
    by_contra hneg
    have hneg' : ¬ (0 : ℝ) ≤ (G t z).im := hneg
    have h3 : G t (G t z) = G t z := hlow t _ (not_le.1 hneg').le
    have h4 : G t z = z := by
      have h5 := congrArg (G' t) h3
      rwa [hl, hl] at h5
    rw [h4] at hneg
    exact hneg hz
  have hup' : ∀ (t : unitInterval) (z : ℂ), z ∈ halfPlane → G' t z ∈ halfPlane := by
    intro t z hz
    by_contra hneg
    have hneg' : ¬ (0 : ℝ) ≤ (G' t z).im := hneg
    have h3 : G t (G' t z) = G' t z := hlow t _ (not_le.1 hneg').le
    rw [hr] at h3
    rw [← h3] at hneg
    exact hneg hz
  -- the family preserves the closed unit disc
  have hdisc : ∀ (t : unitInterval) (z : ℂ), ‖z‖ ≤ 1 → ‖G t z‖ ≤ 1 := by
    intro t z hz
    by_contra hgt
    have h3 : G t (G t z) = G t z := hfix t _ (not_le.1 hgt).le
    have h4 : G t z = z := by
      have h5 := congrArg (G' t) h3
      rwa [hl, hl] at h5
    rw [h4] at hgt
    exact hgt hz
  -- the two families on the closed upper half-plane
  let Gh : unitInterval → halfPlane → halfPlane := fun t z => ⟨G t z, hup t z z.2⟩
  let Gh' : unitInterval → halfPlane → halfPlane := fun t z => ⟨G' t z, hup' t z z.2⟩
  have hGh : Continuous fun x : unitInterval × halfPlane => Gh x.1 x.2 :=
    (hG.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have hGh' : ∀ t, Continuous (Gh' t) := fun t =>
    ((hG' t).comp continuous_subtype_val).subtype_mk _
  have hsupp : ∀ (t : unitInterval) (z : halfPlane),
      z ∉ {z : halfPlane | ‖(z : ℂ)‖ ≤ 1} → Gh t z = z := fun t z hz =>
    Subtype.ext (hfix t z (not_le.1 hz).le)
  have hMfix : ∀ x ∈ f.source ∩ M, ∀ t, Gh t (f x) = f x := fun x hx t => by
    refine Subtype.ext ?_
    show G t (f x) = f x
    rcases le_or_gt ‖(f x : ℂ)‖ 1 with h | h
    · rw [hM x hx h]
      exact hlow t 0 (by simp)
    · exact hfix t _ h.le
  obtain ⟨h, hiso, hoff, hon⟩ := exists_homeomorph_of_chart_isotopy f isCompact_halfDisc
    (fun z hz => hf z hz) Gh Gh' hGh hGh' (fun t z => Subtype.ext (hl t z))
    (fun t z => Subtype.ext (hr t z)) hsupp (fun z => Subtype.ext (h0 z)) hMfix
  -- the time-one map in the chart
  have ht : ∀ x ∈ f.source, Gh 1 (f x) ∈ f.target := fun x hx => by
    by_cases hxC : f x ∈ {z : halfPlane | ‖(z : ℂ)‖ ≤ 1}
    · exact hf _ (hdisc 1 _ hxC)
    · rw [hsupp 1 _ hxC]
      exact f.map_source hx
  refine ⟨h, hiso, hoff, ?_, fun x hx => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hs : f.symm z ∈ f.source := f.map_target (hf z hz)
    refine ⟨Gh 1 z, hdisc 1 _ hz, ?_⟩
    rw [hon _ hs, f.right_inv (hf z hz)]
  · rw [hon x hx]
    refine ⟨f.map_target (ht x hx), ?_⟩
    rw [f.right_inv (ht x hx)]
    exact h1 _

/-- A homeomorphism `H` of the plane which is the identity off the open unit disc and on the
closed lower half-plane, carried to the surface by a half-planar chart whose image contains the
closed unit half-disc, no marked point lying over the half-disc except over its centre, moves
every subset by an ambient isotopy of the marked surface: the new subset agrees with the old one
off the half-disc of the chart, and a point of the chart lies in it exactly when its picture is
the image under `H` of the picture of a point of the old subset. -/
theorem ambientIsotopic_implant_halfDisc [T2Space S] (f : OpenPartialHomeomorph S halfPlane)
    (hf : ∀ z : halfPlane, ‖(z : ℂ)‖ ≤ 1 → z ∈ f.target)
    (hM : ∀ x ∈ f.source ∩ M, ‖(f x : ℂ)‖ ≤ 1 → (f x : ℂ) = 0)
    (H : ℂ ≃ₜ ℂ) (hH : ∀ z : ℂ, 1 ≤ ‖z‖ ∨ z.im ≤ 0 → H z = z) (L : Set S) :
    ∃ L' : Set S, AmbientIsotopic M L L' ∧
      L' \ f.symm '' {z : halfPlane | ‖(z : ℂ)‖ ≤ 1} =
        L \ f.symm '' {z : halfPlane | ‖(z : ℂ)‖ ≤ 1} ∧
      ∀ x ∈ f.source, (x ∈ L' ↔ ∃ y ∈ L ∩ f.source, (f x : ℂ) = H (f y : ℂ)) := by
  obtain ⟨h, hiso, hoff, hin, hon⟩ := exists_homeomorph_implant_halfDisc f hf hM H hH
  refine ⟨h '' L, hiso L, ?_, fun x hx => ⟨?_, ?_⟩⟩
  · ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hxC⟩
      have hyC : y ∉ f.symm '' {z : halfPlane | ‖(z : ℂ)‖ ≤ 1} := fun hyC => hxC (hin y hyC)
      rw [hoff y hyC] at hxC ⊢
      exact ⟨hy, hxC⟩
    · rintro ⟨hxL, hxC⟩
      exact ⟨⟨x, hxL, hoff x hxC⟩, hxC⟩
  · rintro ⟨y, hy, rfl⟩
    have hys : y ∈ f.source := by
      by_contra hys
      have hyC : y ∉ f.symm '' {z : halfPlane | ‖(z : ℂ)‖ ≤ 1} := by
        rintro ⟨z, hz, rfl⟩
        exact hys (f.map_target (hf z hz))
      rw [hoff y hyC] at hx
      exact hys hx
    exact ⟨y, ⟨hy, hys⟩, (hon y hys).2⟩
  · rintro ⟨y, ⟨hy, hys⟩, hxy⟩
    refine ⟨y, hy, f.injOn (hon y hys).1 hx (Subtype.ext ?_)⟩
    rw [(hon y hys).2, hxy]

/-- The move of `MarkedSurface.ambientIsotopic_implant_halfDisc`, the new subset described by
its picture in the chart: it is the image under `H` of the picture of the old subset. -/
theorem ambientIsotopic_implant_halfDisc_image [T2Space S]
    (f : OpenPartialHomeomorph S halfPlane)
    (hf : ∀ z : halfPlane, ‖(z : ℂ)‖ ≤ 1 → z ∈ f.target)
    (hM : ∀ x ∈ f.source ∩ M, ‖(f x : ℂ)‖ ≤ 1 → (f x : ℂ) = 0)
    (H : ℂ ≃ₜ ℂ) (hH : ∀ z : ℂ, 1 ≤ ‖z‖ ∨ z.im ≤ 0 → H z = z) (L : Set S) :
    ∃ L' : Set S, AmbientIsotopic M L L' ∧
      L' \ f.symm '' {z : halfPlane | ‖(z : ℂ)‖ ≤ 1} =
        L \ f.symm '' {z : halfPlane | ‖(z : ℂ)‖ ≤ 1} ∧
      (fun x => (f x : ℂ)) '' (L' ∩ f.source) =
        H '' ((fun x => (f x : ℂ)) '' (L ∩ f.source)) := by
  obtain ⟨h, hiso, hoff, hin, hon⟩ := exists_homeomorph_implant_halfDisc f hf hM H hH
  refine ⟨h '' L, hiso L, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hxC⟩
      have hyC : y ∉ f.symm '' {z : halfPlane | ‖(z : ℂ)‖ ≤ 1} := fun hyC => hxC (hin y hyC)
      rw [hoff y hyC] at hxC ⊢
      exact ⟨hy, hxC⟩
    · rintro ⟨hxL, hxC⟩
      exact ⟨⟨x, hxL, hoff x hxC⟩, hxC⟩
  · ext w
    constructor
    · rintro ⟨_, ⟨⟨y, hy, rfl⟩, hxs⟩, rfl⟩
      have hys : y ∈ f.source := by
        by_contra hys
        have hyC : y ∉ f.symm '' {z : halfPlane | ‖(z : ℂ)‖ ≤ 1} := by
          rintro ⟨z, hz, rfl⟩
          exact hys (f.map_target (hf z hz))
        rw [hoff y hyC] at hxs
        exact hys hxs
      exact ⟨f y, ⟨y, ⟨hy, hys⟩, rfl⟩, ((hon y hys).2).symm⟩
    · rintro ⟨_, ⟨y, ⟨hy, hys⟩, rfl⟩, rfl⟩
      exact ⟨h y, ⟨⟨y, hy, rfl⟩, (hon y hys).1⟩, (hon y hys).2⟩

end MarkedSurface
