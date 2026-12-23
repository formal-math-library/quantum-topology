/-
The parametrisation of a neighbourhood of an interior edge of a smooth ideal triangulation by
the plane, and its correction along the edge.
-/
import Canon.Lemmas.Surface.FlatComparison.EdgeStrip
import Canon.Lemmas.Surface.Cut.SideFace
import Canon.Lemmas.Manifold.Seam.Smoothing
import Canon.Lemmas.Brouwer.InvarianceOfDimension

/-!
# A neighbourhood of an interior edge of a smooth ideal triangulation

Let `lam` be an ideal triangulation of a surface `S` and let the side `k` of the face `f` be
glued to another side.  The chart `Surface.IdealRealization.edgeStrip f k hb` of the glued space
of triangles identifies a neighbourhood of the edge with the open subset `Surface.stripRegion`
of the plane.  Composing its inverse with the homeomorphism of the triangulation gives a
parametrisation `lam.edgeParam f k hb` of a neighbourhood of the edge in `S` by
`Surface.stripRegion`: the edge is the line `t = 0`, the face `f` is above it and the face on the
other side of the edge is below.

When the triangulation is smooth, this parametrisation is smooth on each of the two closed
half-planes, with bijective differential, but the two halves need not fit smoothly along the
line.  They do after the upper half has been reparametrised by a diffeomorphism of the plane
supported near the line: this is the seam lemma
`Manifold.Seam.exists_homeomorph_isLocalDiffeomorphAt`.

## Main definitions

* `Surface.IdealTriangulation.edgeParam`: the parametrisation of a neighbourhood of an edge with
  two sides.

## Main statements

* `Surface.IdealTriangulation.IsSmooth.contMDiffOn_edgeParam_upper`,
  `Surface.IdealTriangulation.IsSmooth.contMDiffOn_edgeParam_lower`: the parametrisation is
  smooth on each closed half of its domain.
* `Surface.IdealTriangulation.IsSmooth.bijective_mfderivWithin_edgeParam_upper`,
  `Surface.IdealTriangulation.IsSmooth.bijective_mfderivWithin_edgeParam_lower`: its
  differential within each closed half is bijective.
* `Surface.IdealTriangulation.isInteriorPoint_edgeParam`: its values are interior points of the
  surface.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Surface

namespace IdealTriangulation

open IdealRealization

variable {S : Type*} [TopologicalSpace S] {F E : Type*}

section Topological

variable (lam : IdealTriangulation S F E) [hs : Fact (SideLeTwo lam.side)] (f : F) (k : Fin 3)
  (hb : ¬ IsBoundarySide lam.side f k)

/-- The parametrisation, by the open subset `Surface.stripRegion` of the plane, of a
neighbourhood in the surface of the edge carrying the side `k` of the face `f`, a side glued to
another side: the inverse of the chart `Surface.IdealRealization.edgeStrip` of the glued space of
triangles followed by the homeomorphism of the triangulation. -/
def edgeParam : OpenPartialHomeomorph (ℝ × ℝ) S :=
  (edgeStrip f k hb).symm.toOpenPartialHomeomorph.transHomeomorph lam.toHomeomorph

/-- The parametrisation of a neighbourhood of an edge, in terms of the chart of the glued
space. -/
theorem edgeParam_apply (p : ℝ × ℝ) :
    lam.edgeParam f k hb p = lam.toHomeomorph ((edgeStrip f k hb).symm p) :=
  rfl

/-- Above the line, the parametrisation of a neighbourhood of an edge is the face of the chosen
side, read in the coordinates adapted to that side. -/
theorem edgeParam_of_nonneg {p : ℝ × ℝ} (hp : 0 ≤ p.2) :
    lam.edgeParam f k hb p = lam.sideFace f k (stripInv p) := by
  rw [edgeParam_apply, edgeStrip_symm_of_nonneg f k hb hp]
  rfl

/-- Below the line, the parametrisation of a neighbourhood of an edge is the face of the other
side of the edge, read in the coordinates adapted to that side and turned by the half-turn. -/
theorem edgeParam_of_nonpos {p : ℝ × ℝ} (hp : p ∈ stripRegion) (hp0 : p.2 ≤ 0) :
    lam.edgeParam f k hb p = lam.sideFace (partner lam.side f k).1 (partner lam.side f k).2
      (edgeFlip (stripInv p)) := by
  rw [edgeParam_apply, edgeStrip_symm_of_nonpos f k hb hp hp0]
  rfl

/-- The parametrisation of a neighbourhood of an edge with two sides takes its values in the
interior of the surface. -/
theorem isInteriorPoint_edgeParam [ChartedSpace (EuclideanHalfSpace 2) S] {p : ℝ × ℝ}
    (hp : p ∈ stripRegion) : (𝓡∂ 2).IsInteriorPoint (lam.edgeParam f k hb p) := by
  rw [edgeParam_apply, Brouwer.isInteriorPoint_iff_of_isOpenEmbedding (𝓡∂ 2) (𝓡∂ 2)
    lam.toHomeomorph.isOpenEmbedding]
  exact isInteriorPoint_of_mem_edgeNhd hb ((edgeStrip f k hb).map_target hp)

end Topological

/-- The points of the strip region on or above the line are sent by the parametrisation of the
strip to adapted coordinates of points of the ideal triangle. -/
theorem stripInv_mem_sideDomain {p : ℝ × ℝ} (hp : p ∈ stripRegion) (hp0 : 0 ≤ p.2) (k : Fin 3) :
    stripInv p ∈ sideDomain k :=
  mem_sideDomain_of_mem_edgeRegion k hp (by rwa [stripInv_zero])

/-- The points of the strip region on or below the line are sent by the parametrisation of the
strip, followed by the half-turn, to adapted coordinates of points of the ideal triangle. -/
theorem edgeFlip_stripInv_mem_sideDomain {p : ℝ × ℝ} (hp : p ∈ stripRegion) (hp0 : p.2 ≤ 0)
    (k : Fin 3) : edgeFlip (stripInv p) ∈ sideDomain k :=
  mem_sideDomain_of_mem_edgeRegion k (edgeFlip_mem_edgeRegion hp)
    (by rw [edgeFlip_zero, stripInv_zero]; linarith)

/-- The closed upper half of the strip region has unique derivatives. -/
theorem uniqueDiffWithinAt_stripRegion_upper {p : ℝ × ℝ} (hp : p ∈ stripRegion)
    (hp0 : 0 ≤ p.2) : UniqueDiffWithinAt ℝ (stripRegion ∩ {p : ℝ × ℝ | 0 ≤ p.2}) p := by
  rw [inter_comm]
  exact (LineGerm.uniqueDiffOn_setOf_snd_nonneg.inter isOpen_stripRegion) p ⟨hp0, hp⟩

/-- The closed lower half of the strip region has unique derivatives. -/
theorem uniqueDiffWithinAt_stripRegion_lower {p : ℝ × ℝ} (hp : p ∈ stripRegion)
    (hp0 : p.2 ≤ 0) : UniqueDiffWithinAt ℝ (stripRegion ∩ {p : ℝ × ℝ | p.2 ≤ 0}) p := by
  rw [inter_comm]
  exact (Manifold.Seam.uniqueDiffOn_setOf_snd_nonpos.inter isOpen_stripRegion) p ⟨hp0, hp⟩

/-- The closed upper half of the strip region is a neighbourhood of its points above the
line. -/
theorem stripRegion_inter_upper_mem_nhds {p : ℝ × ℝ} (hp : p ∈ stripRegion) (hp0 : 0 < p.2) :
    stripRegion ∩ {p : ℝ × ℝ | 0 ≤ p.2} ∈ 𝓝 p :=
  Filter.mem_of_superset ((isOpen_stripRegion.inter
    (isOpen_lt continuous_const continuous_snd)).mem_nhds ⟨hp, hp0⟩)
    fun x hx => ⟨hx.1, show (0 : ℝ) ≤ x.2 from le_of_lt (show (0 : ℝ) < x.2 from hx.2)⟩

/-- The closed lower half of the strip region is a neighbourhood of its points below the
line. -/
theorem stripRegion_inter_lower_mem_nhds {p : ℝ × ℝ} (hp : p ∈ stripRegion) (hp0 : p.2 < 0) :
    stripRegion ∩ {p : ℝ × ℝ | p.2 ≤ 0} ∈ 𝓝 p :=
  Filter.mem_of_superset ((isOpen_stripRegion.inter
    (isOpen_lt continuous_snd continuous_const)).mem_nhds ⟨hp, hp0⟩)
    fun x hx => ⟨hx.1, show x.2 ≤ (0 : ℝ) from le_of_lt (show x.2 < (0 : ℝ) from hx.2)⟩

variable [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {lam : IdealTriangulation S F E}

/-- A map of a subset of the plane into the surface which is a face of a smooth ideal
triangulation, read in adapted coordinates, composed with a smooth map, is smooth on that
subset. -/
theorem IsSmooth.contMDiffOn_sideFace_comp (h : lam.IsSmooth (𝓡∂ 2) o) (g : F) (j : Fin 3)
    {T : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} (hT : ContDiff ℝ ∞ T) {A : Set (ℝ × ℝ)}
    (hA : MapsTo T A (sideDomain j)) {q : ℝ × ℝ → S}
    (hq : ∀ p ∈ A, q p = lam.sideFace g j (T p)) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ q A :=
  ((h.contMDiffOn_sideFace g j).comp hT.contMDiff.contMDiffOn hA).congr hq

/-- A map of a subset of the plane into the surface which is a face of a smooth ideal
triangulation, read in adapted coordinates, composed with a smooth map `T`, has a bijective
differential within that subset at the points where the derivative of `T` is bijective. -/
theorem IsSmooth.bijective_mfderivWithin_sideFace_comp (h : lam.IsSmooth (𝓡∂ 2) o) (g : F)
    (j : Fin 3) {T : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} (hT : ContDiff ℝ ∞ T) {A : Set (ℝ × ℝ)}
    (hA : MapsTo T A (sideDomain j)) {q : ℝ × ℝ → S}
    (hq : ∀ p ∈ A, q p = lam.sideFace g j (T p)) {p : ℝ × ℝ} (hp : p ∈ A)
    (hu : UniqueDiffWithinAt ℝ A p) (hTb : Bijective (fderiv ℝ T p)) :
    Bijective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) q A p) := by
  have h1 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) q A p =
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (lam.sideFace g j ∘ T) A p :=
    mfderivWithin_congr hq (hq p hp)
  have h2 := mfderivWithin_comp p
    ((h.contMDiffOn_sideFace g j (T p) (hA hp)).mdifferentiableWithinAt (by simp))
    (hT.contMDiff.mdifferentiableAt (by simp)).mdifferentiableWithinAt hA
    hu.uniqueMDiffWithinAt
  have h3 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) T A p = fderiv ℝ T p := by
    rw [mfderivWithin_eq_fderivWithin, (hT.differentiable (by simp) p).fderivWithin hu]
  rw [h1, h2, h3]
  exact (h.bijective_mfderivWithin_sideFace g j (hA hp)).comp hTb

variable [hs : Fact (SideLeTwo lam.side)] (f : F) (k : Fin 3)
  (hb : ¬ IsBoundarySide lam.side f k)

/-- The parametrisation of a neighbourhood of an edge of a smooth ideal triangulation is smooth
on the closed upper half of its domain. -/
theorem IsSmooth.contMDiffOn_edgeParam_upper (h : lam.IsSmooth (𝓡∂ 2) o) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (lam.edgeParam f k hb)
      ((lam.edgeParam f k hb).source ∩ {p | 0 ≤ p.2}) :=
  h.contMDiffOn_sideFace_comp f k contDiff_stripInv
    (fun _ hp => stripInv_mem_sideDomain hp.1 hp.2 k)
    fun _ hp => lam.edgeParam_of_nonneg f k hb hp.2

/-- The parametrisation of a neighbourhood of an edge of a smooth ideal triangulation is smooth
on the closed lower half of its domain. -/
theorem IsSmooth.contMDiffOn_edgeParam_lower (h : lam.IsSmooth (𝓡∂ 2) o) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (lam.edgeParam f k hb)
      ((lam.edgeParam f k hb).source ∩ {p | p.2 ≤ 0}) :=
  h.contMDiffOn_sideFace_comp _ _ (contDiff_edgeFlip.comp contDiff_stripInv)
    (fun _ hp => edgeFlip_stripInv_mem_sideDomain hp.1 hp.2 _)
    fun _ hp => lam.edgeParam_of_nonpos f k hb hp.1 hp.2

/-- The differential of the parametrisation of a neighbourhood of an edge of a smooth ideal
triangulation, within the closed upper half of its domain, is bijective. -/
theorem IsSmooth.bijective_mfderivWithin_edgeParam_upper (h : lam.IsSmooth (𝓡∂ 2) o)
    {p : ℝ × ℝ} (hp : p ∈ stripRegion) (hp0 : 0 ≤ p.2) :
    Bijective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (lam.edgeParam f k hb)
      ((lam.edgeParam f k hb).source ∩ {p | 0 ≤ p.2}) p) :=
  h.bijective_mfderivWithin_sideFace_comp f k contDiff_stripInv
    (fun _ hp => stripInv_mem_sideDomain hp.1 hp.2 k)
    (fun _ hp => lam.edgeParam_of_nonneg f k hb hp.2) ⟨hp, hp0⟩
    (uniqueDiffWithinAt_stripRegion_upper hp hp0) (bijective_fderiv_stripInv p)

/-- The differential of the parametrisation of a neighbourhood of an edge of a smooth ideal
triangulation, within the closed lower half of its domain, is bijective. -/
theorem IsSmooth.bijective_mfderivWithin_edgeParam_lower (h : lam.IsSmooth (𝓡∂ 2) o)
    {p : ℝ × ℝ} (hp : p ∈ stripRegion) (hp0 : p.2 ≤ 0) :
    Bijective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (lam.edgeParam f k hb)
      ((lam.edgeParam f k hb).source ∩ {p | p.2 ≤ 0}) p) :=
  h.bijective_mfderivWithin_sideFace_comp _ _ (contDiff_edgeFlip.comp contDiff_stripInv)
    (fun _ hp => edgeFlip_stripInv_mem_sideDomain hp.1 hp.2 _)
    (fun _ hp => lam.edgeParam_of_nonpos f k hb hp.1 hp.2) ⟨hp, hp0⟩
    (uniqueDiffWithinAt_stripRegion_lower hp hp0) (bijective_fderiv_edgeFlip_stripInv p)

/-- Off the line, the parametrisation of a neighbourhood of an edge of a smooth ideal
triangulation is smooth. -/
theorem IsSmooth.contMDiffAt_edgeParam (h : lam.IsSmooth (𝓡∂ 2) o) {p : ℝ × ℝ}
    (hp : p ∈ stripRegion) (hp0 : p.2 ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (lam.edgeParam f k hb) p := by
  rcases lt_or_gt_of_ne hp0 with h0 | h0
  · exact (h.contMDiffOn_edgeParam_lower f k hb p ⟨hp, h0.le⟩).contMDiffAt
      (stripRegion_inter_lower_mem_nhds hp h0)
  · exact (h.contMDiffOn_edgeParam_upper f k hb p ⟨hp, h0.le⟩).contMDiffAt
      (stripRegion_inter_upper_mem_nhds hp h0)

/-- Off the line, the differential of the parametrisation of a neighbourhood of an edge of a
smooth ideal triangulation is bijective. -/
theorem IsSmooth.bijective_mfderiv_edgeParam (h : lam.IsSmooth (𝓡∂ 2) o) {p : ℝ × ℝ}
    (hp : p ∈ stripRegion) (hp0 : p.2 ≠ 0) :
    Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (lam.edgeParam f k hb) p) := by
  rcases lt_or_gt_of_ne hp0 with h0 | h0
  · rw [← mfderivWithin_of_mem_nhds (stripRegion_inter_lower_mem_nhds hp h0)]
    exact h.bijective_mfderivWithin_edgeParam_lower f k hb hp h0.le
  · rw [← mfderivWithin_of_mem_nhds (stripRegion_inter_upper_mem_nhds hp h0)]
    exact h.bijective_mfderivWithin_edgeParam_upper f k hb hp h0.le

end IdealTriangulation

end Surface
