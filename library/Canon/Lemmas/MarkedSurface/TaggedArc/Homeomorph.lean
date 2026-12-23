/-
Homeomorphisms of a surface with marked points carry arcs to arcs.
-/
import Canon.Lemmas.Manifold.Orientation.SurfaceInjection
import Canon.Lemmas.MarkedSurface.TaggedArc.ArcClass
import Canon.MarkedSurface.TaggedArc.Tagged

/-!
# Arcs and homeomorphisms

A homeomorphism of a surface `S` that maps the marked points onto themselves carries the curves
that represent arcs to such curves and respects isotopy, so it acts on the arcs.  It preserves
punctures, end points, compatibility and the monogons with one puncture.

* `MarkedSurface.image_boundary_eq`: a homeomorphism of a surface preserves the boundary.
* `MarkedSurface.IsSimpleArcCurve.image`: images of curves that represent arcs.
* `MarkedSurface.Arc.IsRepresentative.of_ambientIsotopic`: isotopic curves represent one arc.
* `MarkedSurface.AmbientIsotopic.image_of_image_eq`: images of isotopic curves are isotopic.
-/

open Set Metric

namespace MarkedSurface

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S] {M : Finset S}
  {g : S ≃ₜ S}

/-- A homeomorphism of a surface sends exactly the interior points to interior points. -/
theorem isInteriorPoint_homeomorph_iff (g : S ≃ₜ S) (x : S) :
    I.IsInteriorPoint (g x) ↔ I.IsInteriorPoint x := by
  refine ⟨fun h => ?_, Manifold.isInteriorPoint_of_continuous_injective g.continuous g.injective⟩
  simpa using Manifold.isInteriorPoint_of_continuous_injective (I := I) (I' := I)
    g.symm.continuous g.symm.injective h

/-- A homeomorphism of a surface sends exactly the boundary points to boundary points. -/
theorem mem_boundary_homeomorph_iff (g : S ≃ₜ S) (x : S) :
    g x ∈ I.boundary S ↔ x ∈ I.boundary S := by
  rw [← not_iff_not, ← Set.mem_compl_iff, ← Set.mem_compl_iff, I.compl_boundary]
  exact isInteriorPoint_homeomorph_iff g x

/-- A homeomorphism of a surface maps the boundary onto itself. -/
theorem image_boundary_eq (g : S ≃ₜ S) : g '' I.boundary S = I.boundary S := by
  ext y
  obtain ⟨x, rfl⟩ := g.surjective y
  rw [g.injective.mem_set_image, mem_boundary_homeomorph_iff g x]

omit [IsManifold I 1 S] in
/-- A point is marked exactly when its image under a homeomorphism preserving the marked points
is. -/
theorem mem_marked_homeomorph_iff (hg : g '' (M : Set S) = M) (x : S) : g x ∈ M ↔ x ∈ M := by
  constructor
  · intro h
    have h' : g x ∈ g '' (M : Set S) := by rw [hg]; exact h
    exact g.injective.mem_set_image.1 h'
  · intro h
    have h' := mem_image_of_mem g (show x ∈ (M : Set S) from h)
    rwa [hg] at h'

omit [IsManifold I 1 S] in
/-- The inverse of a homeomorphism preserving the marked points preserves them. -/
theorem symm_image_marked (hg : g '' (M : Set S) = M) : g.symm '' (M : Set S) = M := by
  conv_lhs => rw [← hg]
  exact g.toEquiv.symm_image_image _

/-- A homeomorphism preserving the marked points preserves the punctures. -/
theorem isPuncture_homeomorph_iff (hg : g '' (M : Set S) = M) (x : S) :
    IsPuncture I M (g x) ↔ IsPuncture I M x :=
  and_congr (mem_marked_homeomorph_iff hg x) (isInteriorPoint_homeomorph_iff g x)

/-- The image of a curve cutting out an unpunctured monogon or digon cuts one out. -/
theorem CutsOutUnpuncturedPolygon.image (hg : g '' (M : Set S) = M) {C : Set S}
    (h : CutsOutUnpuncturedPolygon I M C) : CutsOutUnpuncturedPolygon I M (g '' C) := by
  obtain ⟨e, hc, hinj, hC, hCb, hm⟩ := h
  refine ⟨g ∘ e, g.continuous.comp hc, fun z w hzw => ?_, ?_, ?_, fun z hz => ?_⟩
  · exact (hinj z w (g.injective hzw)).imp id
      fun h => ⟨(mem_marked_homeomorph_iff hg _).2 h.1, h.2⟩
  · rw [image_comp]
    exact image_mono hC
  · rw [image_comp]
    exact (image_mono hCb).trans (by rw [image_union, image_boundary_eq g])
  · have := hm z ((mem_marked_homeomorph_iff hg _).1 hz)
    exact ⟨this.1, mem_image_of_mem g this.2⟩

/-- The image of a curve that represents an arc represents an arc. -/
theorem IsSimpleArcCurve.image (hg : g '' (M : Set S) = M) {C : Set S}
    (h : IsSimpleArcCurve I M C) : IsSimpleArcCurve I M (g '' C) := by
  refine ⟨?_, fun hp => h.2 ?_⟩
  · obtain ⟨⟨γ, hc, rfl, h0, h1, hinj, hin⟩, -⟩ := h
    refine ⟨g ∘ γ, g.continuous.comp hc, range_comp g γ,
      (mem_marked_homeomorph_iff hg _).2 h0,
      (mem_marked_homeomorph_iff hg _).2 h1, fun s t h => hinj s t (g.injective h),
      fun t ht ht' => ⟨fun hm => (hin t ht ht').1 ((mem_marked_homeomorph_iff hg _).1 hm),
        fun hb => (hin t ht ht').2 ((mem_boundary_homeomorph_iff g _).1 hb)⟩⟩
  · have := hp.image (symm_image_marked hg)
    simpa [image_image] using this

/-- A curve isotopic to a representative of an arc is one. -/
theorem Arc.IsRepresentative.of_ambientIsotopic {a : Arc I M} {C C' : Set S}
    (h : a.IsRepresentative C) (hiso : AmbientIsotopic (↑M) C C') : a.IsRepresentative C' := by
  obtain ⟨hC, rfl⟩ := h
  obtain ⟨f, -, -, hfix, rfl⟩ := id hiso
  exact ⟨hC.image ((image_congr (hfix 1)).trans (image_id' _)), (Arc.mk_eq_mk_iff.2 hiso).symm⟩

omit [ChartedSpace H S] [IsManifold I 1 S] in
/-- A homeomorphism preserving the marked points carries isotopic curves to isotopic curves: the
isotopy is conjugated. -/
theorem AmbientIsotopic.image_of_image_eq (hg : g '' (M : Set S) = M) {C C' : Set S}
    (h : AmbientIsotopic (↑M) C C') : AmbientIsotopic (↑M) (g '' C) (g '' C') := by
  obtain ⟨h, hc, h0, hfix, rfl⟩ := h
  refine ⟨fun t => g.symm.trans ((h t).trans g), ?_, ?_, fun t x hx => ?_, ?_⟩
  · exact g.continuous.comp (hc.comp
      (continuous_fst.prodMk (g.symm.continuous.comp continuous_snd)))
  · ext x
    simp [h0]
  · obtain ⟨y, hy, rfl⟩ := hg.symm ▸ hx
    simp [hfix t y hy]
  · simp [image_image]

end MarkedSurface
