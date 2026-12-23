/-
Link diagrams on a surface: images under diffeomorphisms of the surface.
-/
import Canon.Lemmas.SurfaceDiagram.Chart
import Canon.Lemmas.SurfaceDiagram.Components
import Canon.Lemmas.SurfaceDiagram.TimeDiffeo
import Canon.Lemmas.Surface.BoundaryCount

/-!
# Images of link diagrams under diffeomorphisms

A diffeomorphism of the surface that fixes the marked points carries every link diagram to a
link diagram, its image.  This file constructs the image and shows that the local models, the
crossing charts and the surgeries of a diagram are carried to those of the image.  Isotopy of
diagrams is restated through the time-one diffeomorphism of an isotopy.

## Main definitions

* `Skein.SurfaceDiagram.map φ hφ D`: the image of the diagram `D` under the diffeomorphism `φ`.

## Main results

* `Skein.SurfaceDiagram.isBoundaryPoint_homeomorph_iff`: a homeomorphism of the surface
  preserves the boundary.
* `Skein.SurfaceDiagram.IsArcAt.image`, `IsCrossingAt.image`, `IsEndAt.image`: the local models
  of a set are carried to those of its image.
* `Skein.SurfaceDiagram.exists_isImage`: every diagram has an image.
* `Skein.SurfaceDiagram.IsImage.isotopic`, `IsotopicB.exists_isImage`: isotopy through the
  time-one diffeomorphism.
* `Skein.SurfaceDiagram.IsCrossingChart.image`, `IsSurgery.image`: crossing charts and surgeries
  are carried to those of the image.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

namespace SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}

/-! ### The time-`t` map of an isotopy -/

@[simp]
theorem timeDiffeo_apply (Φ : (ℝ × F) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × F))
    (hΦ : ∀ x, (Φ x).1 = x.1) (t : ℝ) (p : F) : timeDiffeo Φ hΦ t p = (Φ (t, p)).2 :=
  rfl

/-! ### Homeomorphisms preserve the boundary -/

/-- A homeomorphism of the surface preserves its boundary. -/
theorem isBoundaryPoint_homeomorph_iff (φ : F ≃ₜ F) (p : F) :
    (𝓡∂ 2).IsBoundaryPoint (φ p) ↔ (𝓡∂ 2).IsBoundaryPoint p := by
  rw [← not_iff_not, ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
    ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
    ← Surface.isPlanarAt_iff_isInteriorPoint (𝓡∂ 2) finrank_euclideanSpace_fin,
    ← Surface.isPlanarAt_iff_isInteriorPoint (𝓡∂ 2) finrank_euclideanSpace_fin]
  exact Surface.isPlanarAt_homeomorph_iff φ

/-- A homeomorphism of the surface carries the boundary onto itself. -/
theorem image_boundary_homeomorph (φ : F ≃ₜ F) :
    φ '' (𝓡∂ 2).boundary F = (𝓡∂ 2).boundary F := by
  ext q
  obtain ⟨p, rfl⟩ := φ.surjective q
  rw [φ.injective.mem_set_image]
  exact (isBoundaryPoint_homeomorph_iff φ p).symm

/-! ### Local models of the image of a set -/

/-- Smooth local coordinates composed with a diffeomorphism of the surface are smooth local
coordinates. -/
theorem IsSmoothChart.comp_diffeomorph {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {e : OpenPartialHomeomorph F H'}
    (he : IsSmoothChart J e) (φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F) :
    IsSmoothChart J (φ.toHomeomorph.transOpenPartialHomeomorph e) := by
  refine ⟨?_, ?_⟩
  · rw [Homeomorph.transOpenPartialHomeomorph_source, Homeomorph.transOpenPartialHomeomorph_apply]
    exact he.1.comp φ.contMDiff.contMDiffOn fun q hq => hq
  · exact φ.symm.contMDiff.comp_contMDiffOn he.2

/-- The image of an arc under a diffeomorphism is an arc. -/
theorem IsArcAt.image {K : Set F} {p : F} (h : IsArcAt K p) (φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F) :
    IsArcAt (φ '' K) (φ p) := by
  obtain ⟨e, he, hp, hp0, hK⟩ := isArcAt_iff.1 h
  refine isArcAt_iff.2 ⟨φ.symm.toHomeomorph.transOpenPartialHomeomorph e,
    he.comp_diffeomorph φ.symm, ?_, ?_, fun q hq => ?_⟩
  · simpa using hp
  · simpa using hp0
  · have hq' : φ.symm q ∈ e.source := by simpa using hq
    rw [φ.image_eq_preimage_symm, mem_preimage, hK _ hq']
    simp

/-- The image of the end of an arc under a diffeomorphism is the end of an arc. -/
theorem IsEndAt.image {K : Set F} {p : F} (h : IsEndAt K p) (φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F) :
    IsEndAt (φ '' K) (φ p) := by
  obtain ⟨e, he, hp, hp0, hK⟩ := isEndAt_iff.1 h
  refine isEndAt_iff.2 ⟨φ.symm.toHomeomorph.transOpenPartialHomeomorph e,
    he.comp_diffeomorph φ.symm, ?_, ?_, fun q hq => ?_⟩
  · simpa using hp
  · simpa using hp0
  · have hq' : φ.symm q ∈ e.source := by simpa using hq
    rw [φ.image_eq_preimage_symm, mem_preimage, hK _ hq']
    simp

/-- The image of a crossing under a diffeomorphism is a crossing, with the image of the marked
pair of corners. -/
theorem IsCrossingAt.image {K : Set F} {p : F} {N : Set F}
    (h : IsCrossingAt K p ((fun q => q ∈ N : F → Prop) : Filter.Germ (𝓝 p) Prop))
    (φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F) :
    IsCrossingAt (φ '' K) (φ p)
      ((fun q => φ.symm q ∈ N : F → Prop) : Filter.Germ (𝓝 (φ p)) Prop) := by
  obtain ⟨e, he, hp, hp0, hK, hm⟩ := isCrossingAt_iff.1 h
  refine isCrossingAt_iff.2 ⟨φ.symm.toHomeomorph.transOpenPartialHomeomorph e,
    he.comp_diffeomorph φ.symm, ?_, ?_, fun q hq => ?_, ?_⟩
  · simpa using hp
  · simpa using hp0
  · have hq' : φ.symm q ∈ e.source := by simpa using hq
    rw [φ.image_eq_preimage_symm, mem_preimage, hK _ hq']
    simp
  · rw [germ_eq_iff] at hm ⊢
    have ht : Filter.Tendsto φ.symm (𝓝 (φ p)) (𝓝 p) := by
      have := φ.symm.continuous.continuousAt (x := φ p)
      rwa [ContinuousAt, φ.symm_apply_apply] at this
    filter_upwards [ht.eventually hm] with x hx
    simpa using hx

/-- The image of a crossing under a diffeomorphism, at a point given as an image. -/
theorem IsCrossingAt.image_symm {K : Set F} {q : F} {N : Set F} (φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F)
    (h : IsCrossingAt K (φ.symm q)
      ((fun x => x ∈ N : F → Prop) : Filter.Germ (𝓝 (φ.symm q)) Prop)) :
    IsCrossingAt (φ '' K) q ((fun x => φ.symm x ∈ N : F → Prop) : Filter.Germ (𝓝 q) Prop) := by
  have h1 := h.image φ
  have key : ∀ q' : F, q' = q →
      IsCrossingAt (φ '' K) q' ((fun x => φ.symm x ∈ N : F → Prop) : Filter.Germ (𝓝 q') Prop) →
      IsCrossingAt (φ '' K) q ((fun x => φ.symm x ∈ N : F → Prop) : Filter.Germ (𝓝 q) Prop) := by
    rintro q' rfl h'
    exact h'
  exact key _ (φ.apply_symm_apply q) h1

/-! ### The image of a diagram -/

/-- The image of a link diagram under a diffeomorphism of the surface that fixes the marked
points: its curves are the images of the curves, and its marked corners are the images of the
marked corners. -/
noncomputable def map [IsManifold (𝓡∂ 2) ∞ F]
    (φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F) (hφ : ∀ b ∈ B, φ b = b) (D : SurfaceDiagram B) :
    SurfaceDiagram B where
  carrier := φ '' D.carrier
  mark q := (D.mark (φ.symm q)).compTendsto φ.symm (φ.symm.continuous.tendsto q)
  isCompact_carrier := D.isCompact_carrier.image φ.continuous
  local_model := by
    rintro _ ⟨p, hp, rfl⟩
    rcases D.local_model p hp with h | h | h
    · exact Or.inl (h.image φ)
    · refine Or.inr (Or.inl ?_)
      obtain ⟨N, hN⟩ := exists_germ_eq (D.mark (φ.symm (φ p)))
      rw [hN, Filter.Germ.coe_compTendsto]
      refine IsCrossingAt.image_symm φ ?_
      rw [← hN, φ.symm_apply_apply]
      exact h
    · exact Or.inr (Or.inr (h.image φ))
  mark_eq := by
    intro q hq
    obtain ⟨N, hN⟩ := exists_germ_eq (D.mark (φ.symm q))
    have h1 : ¬ IsCrossingAt D.carrier (φ.symm q) (D.mark (φ.symm q)) := by
      intro h
      apply hq
      rw [hN, Filter.Germ.coe_compTendsto]
      rw [hN] at h
      exact IsCrossingAt.image_symm φ h
    rw [D.mark_eq _ h1, Filter.Germ.coe_compTendsto]
    rfl
  end_mem := by
    rintro _ ⟨p, hp, rfl⟩ hb
    obtain ⟨hpB, b, hb, hbp⟩ :=
      D.end_mem p hp ((isBoundaryPoint_homeomorph_iff φ.toHomeomorph p).1 hb)
    refine ⟨fun h => hpB ?_, b, hb, ?_⟩
    · have h1 : φ p = p := φ.injective (hφ _ h)
      rwa [h1] at h
    · have h1 := connectedComponentIn_image_homeomorph φ.toHomeomorph ((𝓡∂ 2).boundary F) p
      rw [image_boundary_homeomorph] at h1
      change b ∈ connectedComponentIn ((𝓡∂ 2).boundary F) (φ.toHomeomorph p)
      rw [h1]
      exact ⟨b, hbp, hφ b hb⟩

@[simp]
theorem map_carrier [IsManifold (𝓡∂ 2) ∞ F]
    (φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F) (hφ : ∀ b ∈ B, φ b = b) (D : SurfaceDiagram B) :
    (map φ hφ D).carrier = φ '' D.carrier :=
  rfl

/-- The marked corners of the image of a diagram are the images of its marked corners. -/
theorem map_mark [IsManifold (𝓡∂ 2) ∞ F]
    (φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F) (hφ : ∀ b ∈ B, φ b = b) (D : SurfaceDiagram B)
    {q : F} {N : Set F}
    (h : D.mark (φ.symm q) = ((fun x => x ∈ N : F → Prop) : Filter.Germ (𝓝 (φ.symm q)) Prop)) :
    (map φ hφ D).mark q = ((fun x => φ.symm x ∈ N : F → Prop) : Filter.Germ (𝓝 q) Prop) := by
  change (D.mark (φ.symm q)).compTendsto φ.symm (φ.symm.continuous.tendsto q) = _
  rw [h, Filter.Germ.coe_compTendsto]
  rfl

/-- The diagram `map φ hφ D` is the image of `D` under `φ`. -/
theorem isImage_map [IsManifold (𝓡∂ 2) ∞ F]
    (φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F) (hφ : ∀ b ∈ B, φ b = b) (D : SurfaceDiagram B) :
    IsImage φ D (map φ hφ D) := by
  refine ⟨rfl, fun p N hN => ?_⟩
  obtain ⟨N₀, hN₀⟩ := exists_germ_eq (D.mark p)
  have h1 : D.mark (φ.symm (φ p)) =
      ((fun x => x ∈ N₀ : F → Prop) : Filter.Germ (𝓝 (φ.symm (φ p))) Prop) :=
    (mark_congr D (φ.symm_apply_apply p) _).2 hN₀
  rw [map_mark φ hφ D h1, germ_eq_iff] at hN
  rw [hN₀, germ_eq_iff]
  filter_upwards [(φ.continuous.tendsto p).eventually hN] with x hx
  simpa using hx

/-- Every link diagram has an image under a diffeomorphism of the surface that fixes the marked
points. -/
theorem exists_isImage [IsManifold (𝓡∂ 2) ∞ F]
    (φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F) (hφ : ∀ b ∈ B, φ b = b) (D : SurfaceDiagram B) :
    ∃ D' : SurfaceDiagram B, IsImage φ D D' :=
  ⟨map φ hφ D, isImage_map φ hφ D⟩

/-! ### Isotopy and the time-one diffeomorphism -/

/-- The time-one map of an isotopy fixing the marked points carries every diagram to an isotopic
diagram. -/
theorem IsImage.isotopic [IsManifold (𝓡∂ 2) ∞ F] {D D' : SurfaceDiagram B}
    (Φ : (ℝ × F) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × F))
    (hΦ : ∀ x, (Φ x).1 = x.1) (h0 : ∀ p, Φ (0, p) = (0, p)) (hB : ∀ t, ∀ b ∈ B, Φ (t, b) = (t, b))
    (h : IsImage (timeDiffeo Φ hΦ 1) D D') : D.IsotopicB D' :=
  ⟨Φ, hΦ, h0, hB, h⟩

/-- Isotopic diagrams are images of one another under a diffeomorphism fixing the marked
points. -/
theorem IsotopicB.exists_isImage [IsManifold (𝓡∂ 2) ∞ F]
    {D D' : SurfaceDiagram B} (h : D.IsotopicB D') :
    ∃ φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F, (∀ b ∈ B, φ b = b) ∧ IsImage φ D D' ∧
      ∀ D₁ D₁' : SurfaceDiagram B, IsImage φ D₁ D₁' → D₁.IsotopicB D₁' := by
  obtain ⟨Φ, hΦ, h0, hB, him⟩ := h
  refine ⟨timeDiffeo Φ hΦ 1, fun b hb => ?_, him, fun D₁ D₁' h₁ => ⟨Φ, hΦ, h0, hB, h₁⟩⟩
  rw [timeDiffeo_apply, hB 1 b hb]

/-! ### Crossing charts and surgeries of the image -/

/-- The image of a crossing chart under a diffeomorphism. -/
theorem IsCrossingChart.image [IsManifold (𝓡∂ 2) ∞ F] {D D' : SurfaceDiagram B} {p : F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (h : IsCrossingChart D p e)
    (φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F) (him : IsImage φ D D') :
    IsCrossingChart D' (φ p) (φ.symm.toHomeomorph.transOpenPartialHomeomorph e) := by
  refine ⟨h.isSmoothChart.comp_diffeomorph φ.symm, ?_, ?_, h.closedBall_subset, fun q hq => ?_, ?_⟩
  · simpa using h.mem_source
  · simpa using h.map_eq_zero
  · have hq' : φ.symm q ∈ e.source := by simpa using hq
    rw [← him.1, φ.image_eq_preimage_symm, mem_preimage, h.mem_iff _ hq']
    simp
  · refine (him.mark_iff φ.toHomeomorph p
      {q | 0 < (φ.symm.toHomeomorph.transOpenPartialHomeomorph e) q 0 *
        (φ.symm.toHomeomorph.transOpenPartialHomeomorph e) q 1}).2 ?_
    rw [h.mark_eq, germ_eq_iff]
    exact Filter.Eventually.of_forall fun q => by simp

/-- The image of a surgery under a diffeomorphism. -/
theorem IsSurgery.image [IsManifold (𝓡∂ 2) ∞ F] {D D' D₁ D₁' : SurfaceDiagram B}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {P : Set (EuclideanSpace ℝ (Fin 2))}
    (h : IsSurgery D D₁ e P) (φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F) (him : IsImage φ D D')
    (him₁ : IsImage φ D₁ D₁') :
    IsSurgery D' D₁' (φ.symm.toHomeomorph.transOpenPartialHomeomorph e) P := by
  have hinj : Function.Injective (φ : F → F) := φ.injective
  have hsurj : Function.Surjective (φ : F → F) := φ.surjective
  have hmem : ∀ p, φ p ∈ D'.carrier ↔ p ∈ D.carrier := fun p => by
    rw [← him.1, hinj.mem_set_image]
  have hmem₁ : ∀ p, φ p ∈ D₁'.carrier ↔ p ∈ D₁.carrier := fun p => by
    rw [← him₁.1, hinj.mem_set_image]
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · obtain ⟨p, rfl⟩ := hsurj q
    have hp : p ∈ e.source := by simpa using hq
    refine ⟨?_, ?_⟩
    · rw [hmem₁, (h.1 p hp).1]
      simp
    · refine ((him₁.mark_iff φ.toHomeomorph p ∅).2 ?_).trans ?_
      · rw [(h.1 p hp).2]
        rfl
      · rfl
  · obtain ⟨p, rfl⟩ := hsurj q
    have hp : p ∉ e.source := by simpa using hq
    refine ⟨?_, ?_⟩
    · rw [hmem₁, hmem, (h.2 p hp).1]
    · obtain ⟨N, hN⟩ := exists_germ_eq (D'.mark (φ p))
      rw [hN]
      refine (him₁.mark_iff φ.toHomeomorph p N).2 ?_
      rw [(h.2 p hp).2]
      exact him.2 p N hN

end SurfaceDiagram

end Skein
