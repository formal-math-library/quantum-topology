import Canon.Bridge.Proofs.Manifold.LocalDegree
import Canon.Lemmas.Topology.OrientationPreserving
import Canon.Other.Proofs.QuantumInvariant.StringNet.Graph
import Canon.Published3.StringNet.NetGraph

/-!
# Oriented surfaces and embedded discs for string nets

The orientations of a topological surface in the proofs are the official ones: charts with values in
the plane that cover the interior and whose changes of coordinates preserve orientation.  The
embedded discs are the same.

## Main results

* `Published3.Links.NetDisc.atlas`, `Published3.Links.NetDisc.atlas_bijective`: the orientations of
  the proofs as official ones.
* `Published3.Links.NetDisc.interior_atlas`: the interior of the surface.
* `Published3.Links.NetDisc.isNetDisc_iff`: the embedded discs.
-/

open Set Filter Topology

namespace Published3.Links.NetDisc

universe s

/-- A map of the plane that is continuous near a point preserves orientation there in the proofs
exactly when it does so officially. -/
theorem isPlaneOrientationPreservingAt_iff {g : ℂ → ℂ} {p : ℂ}
    (hg : ∀ᶠ y in 𝓝 p, ContinuousAt g y) :
    Canon.IsPlaneOrientationPreservingAt g p ↔ IsOrientationPreservingAt g p := by
  let L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  constructor
  · intro h
    have hc : ∀ᶠ y in 𝓝 (L p), ContinuousAt (L ∘ g ∘ L.symm) y :=
      ((L.symm.continuous.tendsto' (L p) p (L.symm_apply_apply p)).eventually hg).mono fun y hy =>
        L.continuous.continuousAt.comp (hy.comp L.symm.continuous.continuousAt)
    have := (Bridge.preservingAt_of_otherPreservingAt hc h).conj L.symm
    rw [L.symm_apply_apply] at this
    refine this.congr (.of_forall fun y => ?_)
    simp
  · intro h
    exact Bridge.otherPreservingAt_of_preservingAt (h.conj L)

variable {S : Type s} [TopologicalSpace S]

/-- A point with a chart to the plane is an interior point. -/
theorem mem_manifoldInterior (e : OpenPartialHomeomorph S ℂ) {x : S} (hx : x ∈ e.source) :
    x ∈ Canon.manifoldInterior 2 S :=
  ⟨e.trans Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph, by simpa⟩

/-- A change of coordinates is continuous near the points where it is defined. -/
theorem eventually_continuousAt_change {e e' : OpenPartialHomeomorph S ℂ} {x : S}
    (hx : x ∈ e.source ∩ e'.source) : ∀ᶠ y in 𝓝 (e x), ContinuousAt (e' ∘ e.symm) y := by
  have h : e x ∈ (e.symm.trans e').source :=
    ⟨e.map_source hx.1, by simpa [e.left_inv hx.1] using hx.2⟩
  exact ((e.symm.trans e').open_source.eventually_mem h).mono fun y hy =>
    (e.symm.trans e').continuousAt hy

/-- An orientation of a surface, as an official one. -/
def atlas (o : Canon.SurfaceOrientation S) : OrientedAtlas S :=
  ⟨o.charts, fun e x hx => by
      obtain ⟨e', he', hx'⟩ := o.exists_chart x (mem_manifoldInterior e hx)
      exact mem_biUnion he' hx',
    fun e he e' he' x hx => (isPlaneOrientationPreservingAt_iff
      (eventually_continuousAt_change hx)).1 (o.compatible e he e' he' x hx)⟩

/-- **Orientations.** The orientations of the proofs are the official ones. -/
theorem atlas_bijective : Function.Bijective (atlas (S := S)) := by
  refine ⟨fun o o' h => ?_, fun o => ⟨⟨o.1, fun x ⟨e, hx⟩ => ?_, fun e he e' he' x hx => ?_⟩, rfl⟩⟩
  · cases o
    cases o'
    simpa [atlas] using h
  · simpa using o.2.1 (e.trans
      Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph) (by simpa)
  · exact (isPlaneOrientationPreservingAt_iff (eventually_continuousAt_change hx)).2
      (o.2.2 e he e' he' x hx)

/-- The interior of the surface. -/
theorem interior_atlas (o : Canon.SurfaceOrientation S) :
    (atlas o).interior = Canon.manifoldInterior 2 S := by
  refine Subset.antisymm (iUnion₂_subset fun e _ x hx => mem_manifoldInterior e hx) fun x hx => ?_
  obtain ⟨e, he, hx'⟩ := o.exists_chart x hx
  exact mem_biUnion he hx'

/-- The open unit square is a neighbourhood of its points in the unit square. -/
theorem unitSquare_mem_nhds {z : ℂ} (hz : z ∈ Canon.StringNet.openUnitSquare) :
    Canon.StringNet.unitSquare ∈ 𝓝 z :=
  mem_of_superset ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hz)
    (Complex.reProdIm_subset_iff.2 (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))

/-- The embedded discs of the proofs are the official ones. -/
theorem isNetDisc_iff {o : Canon.SurfaceOrientation S} {U : Set S} {h : ℂ → S} :
    IsNetDisc (atlas o) U h ↔ Canon.StringNet.IsEmbeddedSquare o U h := by
  have hc (hh : IsEmbedding (Canon.StringNet.unitSquare.domRestrict h)) {z : ℂ}
      (hz : z ∈ Canon.StringNet.openUnitSquare) : ∀ᶠ y in 𝓝 z, ContinuousAt h y :=
    (((isOpen_Ioo.reProdIm isOpen_Ioo).eventually_mem hz)).mono fun y hy =>
      (continuousOn_iff_continuous_domRestrict.2 hh.continuous).continuousAt
        (unitSquare_mem_nhds hy)
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨h₁, h₂, fun z hz => ?_⟩
    obtain ⟨e, he, hze, hp⟩ := h₃ z hz
    refine ⟨mem_manifoldInterior e hze, (hc h₁ hz).self_of_nhds, fun e' he' hze' => ?_⟩
    have hcz := (hc h₁ hz).self_of_nhds
    have hs : ∀ᶠ y in 𝓝 z, h y ∈ e.source ∩ e'.source :=
      hcz.eventually ((e.open_source.inter e'.open_source).eventually_mem ⟨hze, hze'⟩)
    refine (isPlaneOrientationPreservingAt_iff ?_).2 ?_
    · filter_upwards [hs, hc h₁ hz] with y hy hy'
      exact (e'.continuousAt hy.2).comp hy'
    · refine (IsOrientationPreservingAt.comp (k := e' ∘ e.symm) (g := e ∘ h)
        ((atlas o).2.2 e he e' he' (h z) ⟨hze, hze'⟩) hp).congr (hs.mono fun y hy => ?_)
      exact congrArg e' (e.left_inv hy.1)
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨h₁, h₂, fun z hz => ?_⟩
    obtain ⟨hi, hcz, hp⟩ := h₃ z hz
    obtain ⟨e, he, hze⟩ := o.exists_chart _ hi
    refine ⟨e, he, hze, (isPlaneOrientationPreservingAt_iff ?_).1 (hp e he hze)⟩
    filter_upwards [hcz.eventually (e.open_source.eventually_mem hze), hc h₁ hz] with y hy hy'
    exact (e.continuousAt hy).comp hy'

end Published3.Links.NetDisc
