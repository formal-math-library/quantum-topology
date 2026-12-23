/-
Examples of irreducible curve diagrams: straight and bent arcs of the plane, a loop on the torus;
images of diagrams under homeomorphisms; the skein algebra of a one-point space.
-/
import Canon.Lemmas.MarkedSurface.SkeinBasic
import Canon.Lemmas.MarkedSurface.SphereCharts
import Canon.Lemmas.MarkedSurface.NoCircleInArc
import Canon.Lemmas.MarkedSurface.Isotopy
import Canon.Lemmas.Topology.CircleDegree
import Canon.Lemmas.Topology.CircleMaps
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Examples of irreducible curve diagrams

This file collects the concrete diagrams on which integer laminations, bangles, bands and
bracelets are tested, and the general facts that produce them.

## Segments of the plane

The plane `ℂ` with a set `M` of marked points is the simplest marked surface on which arcs can
be written down: the straight segment between two marked points `a ≠ b` that passes through no
other marked point is a simple arc, an irreducible curve diagram that is connected away from its
end points.  Two general facts are used: a diagram on which a continuous real function is
injective has no removable loop and no monogon, and ambient isotopic subsets contain the same
marked points.

* `MarkedSurface.not_isLoopRemoval_of_injOn`, `MarkedSurface.not_hasMonogon_of_injOn`,
  `MarkedSurface.AmbientIsotopic.inter_marked_eq`
* `MarkedSurface.mem_segment_iff_coord`, `MarkedSurface.isIrreducible_segment`,
  `MarkedSurface.isConnected_segment_diff`

## Images under homeomorphisms

A homeomorphism `h : S ≃ₜ T` carries every notion of the theory of curve diagrams on the marked
surface `(S, M)` to the same notion on `(T, h '' M)`.

* `MarkedSurface.PlanarAt.image`, `MarkedSurface.HalfPlanarAt.image`,
  `MarkedSurface.IsCurveDiagram.image`, `MarkedSurface.AmbientIsotopic.image`,
  `MarkedSurface.IsDisk.image`, `MarkedSurface.IsLoopRemoval.image`,
  `MarkedSurface.HasMonogon.image`, `MarkedSurface.IsIrreducible.image`

## A bent arc

In the plane with marked points `0` and `1`, the vertical shears `z ↦ z + t g(re z) i` with
`g x = x (1 - x)` form an isotopy that fixes `0` and `1` and moves the segment from `0` to `1`
onto the arc of the parabola `y = x (1 - x)`.  So this arc is an irreducible diagram, different
from the segment, ambient isotopic to it, and meeting it only in the two marked points.

* `MarkedSurface.shear`, `MarkedSurface.ambientIsotopic_segment_parabola`,
  `MarkedSurface.isIrreducible_parabola`, `MarkedSurface.isConnected_parabola_diff`,
  `MarkedSurface.segment_inter_parabola`, `MarkedSurface.segment_ne_parabola`

## A loop on the torus

On the torus `Circle × Circle`, without marked points, the loop `Circle × {1}` is a curve
diagram: near each of its points the product of two local inverses of the exponential map of the
circle is a planar chart in which the loop is a line.  The loop bounds no closed disc: a disc
would contract the loop, while the projection to the first factor restricts to a homeomorphism
of the circle, of degree `±1`.  So the loop is an irreducible diagram.

* `MarkedSurface.planarAt_torus_loop`, `MarkedSurface.not_isDisk_of_subset_torus_loop`,
  `MarkedSurface.isIrreducible_torus_loop`, `MarkedSurface.isConnected_torus_loop`,
  `MarkedSurface.ambientIsotopic_torus_loops`

## The one-point space

A space with at most one point contains no closed disc and has no planar chart whose image
contains a square, so its skein algebra maps onto the integers and `2 ≠ 0` in it.

* `MarkedSurface.not_isDisk_of_subsingleton`, `MarkedSurface.not_isResolution_of_subsingleton`,
  `MarkedSurface.SkeinAlgebra.exists_ringHom_int_of_subsingleton`,
  `MarkedSurface.SkeinAlgebra.two_ne_zero_of_subsingleton`
-/

open Topology

namespace MarkedSurface

/-! ### Segments of the plane -/

section General

variable {S : Type*} [TopologicalSpace S]

/-- A subset on which some continuous real function is injective contains no boundary circle of
a disc, so no loop can be removed from it. -/
theorem not_isLoopRemoval_of_injOn {M K K' P : Set S} {φ : S → ℝ} (hφ : ContinuousOn φ K)
    (hinj : Set.InjOn φ K) : ¬ IsLoopRemoval M K K' P := by
  rintro ⟨B, C, ⟨f, hf, -, rfl⟩, hK, -⟩
  refine not_image_unit_circle_subset_of_injOn hf.continuous hf.injective hφ hinj ?_
  rw [hK]
  exact Set.subset_union_right

/-- A subset on which some continuous real function is injective has no monogon. -/
theorem not_hasMonogon_of_injOn {M K : Set S} {φ : S → ℝ} (hφ : ContinuousOn φ K)
    (hinj : Set.InjOn φ K) : ¬ HasMonogon M K := by
  rintro ⟨B, C, K', p, ⟨f, hf, -, rfl⟩, -, hK, -⟩
  refine not_image_unit_circle_subset_of_injOn hf.continuous hf.injective hφ hinj ?_
  rw [hK]
  exact Set.subset_union_right

/-- Ambient isotopic subsets contain the same marked points. -/
theorem AmbientIsotopic.inter_marked_eq {M K K' : Set S} (h : AmbientIsotopic M K K') :
    K ∩ M = K' ∩ M := by
  obtain ⟨H, -, -, hM, rfl⟩ := h
  ext x
  constructor
  · rintro ⟨hxK, hxM⟩
    exact ⟨⟨x, hxK, hM 1 x hxM⟩, hxM⟩
  · rintro ⟨⟨y, hyK, hyx⟩, hxM⟩
    have : y = x := (H 1).injective (hyx.trans (hM 1 x hxM).symm)
    exact ⟨this ▸ hyK, hxM⟩

end General

/-- The ray of the positive real axis, as the star with the single direction `1`. -/
theorem mem_star_one_iff {z : ℂ} : z ∈ star {1} ↔ z.im = 0 ∧ 0 ≤ z.re := by
  constructor
  · rintro ⟨u, hu, t, ht, rfl⟩
    rw [Finset.mem_singleton] at hu
    subst hu
    simp [ht]
  · rintro ⟨him, hre⟩
    exact ⟨1, Finset.mem_singleton_self _, z.re, hre, by
      rw [mul_one]
      exact Complex.ext rfl (by simp [him])⟩

/-- The segment from `a` to `b ≠ a` in the affine coordinate `w = (z - a) * (b - a)⁻¹`, which
sends `a` to `0` and `b` to `1`: the point `z` lies on the segment exactly when `w` is real and
between `0` and `1`. -/
theorem mem_segment_iff_coord {a b z : ℂ} (hab : a ≠ b) :
    z ∈ segment ℝ a b ↔ ((z - a) * (b - a)⁻¹).im = 0 ∧ 0 ≤ ((z - a) * (b - a)⁻¹).re ∧
      ((z - a) * (b - a)⁻¹).re ≤ 1 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [segment_eq_image']
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have h : (a + t • (b - a) - a) * (b - a)⁻¹ = (t : ℂ) := by
      rw [add_sub_cancel_left, Complex.real_smul, mul_assoc, mul_inv_cancel₀ hba, mul_one]
    rw [h]
    exact ⟨Complex.ofReal_im t, by simpa using ht0, by simpa using ht1⟩
  · rintro ⟨him, h0, h1⟩
    refine ⟨((z - a) * (b - a)⁻¹).re, ⟨h0, h1⟩, ?_⟩
    have hw : (((z - a) * (b - a)⁻¹).re : ℂ) = (z - a) * (b - a)⁻¹ :=
      Complex.ext (by simp) (by simp [him])
    change a + ((z - a) * (b - a)⁻¹).re • (b - a) = z
    rw [Complex.real_smul, hw, mul_assoc, inv_mul_cancel₀ hba, mul_one, add_sub_cancel]

/-- At an interior point `p` of the segment from `a` to `b`, the segment is a line in a planar
chart. -/
theorem planarAt_segment_line {a b p : ℂ} (hab : a ≠ b) (hp : p ∈ segment ℝ a b) (hpa : p ≠ a)
    (hpb : p ≠ b) : PlanarAt (segment ℝ a b) p {z | z.im = 0} := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hc : (b - a)⁻¹ ≠ 0 := inv_ne_zero hba
  obtain ⟨him, h0, h1⟩ := (mem_segment_iff_coord hab).1 hp
  set w₀ : ℂ := (p - a) * (b - a)⁻¹ with hw₀
  have hV : IsOpen {z : ℂ | 0 < ((z - a) * (b - a)⁻¹).re ∧ ((z - a) * (b - a)⁻¹).re < 1} := by
    have hcont : Continuous fun z : ℂ => ((z - a) * (b - a)⁻¹).re := by fun_prop
    exact (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)
  have hw0 : w₀ ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hpa) hc
  have hw1 : w₀ ≠ 1 := by
    intro h
    apply hpb
    have : p - a = b - a := by
      have h2 := congrArg (fun x => x * (b - a)) h
      simpa [hw₀, mul_assoc, inv_mul_cancel₀ hba] using h2
    exact sub_left_injective this
  have hre0 : 0 < w₀.re := lt_of_le_of_ne h0 fun h => hw0 (Complex.ext h.symm him)
  have hre1 : w₀.re < 1 := lt_of_le_of_ne h1 fun h => hw1 (Complex.ext h him)
  refine exists_chart_plane hV ⟨hre0, hre1⟩
    (affineHomeomorph (b - a)⁻¹ (-(a * (b - a)⁻¹) - w₀) hc) ?_ ?_
  · rw [affineHomeomorph_apply, hw₀]
    ring
  · intro z hz
    have hφ : affineHomeomorph (b - a)⁻¹ (-(a * (b - a)⁻¹) - w₀) hc z =
        (z - a) * (b - a)⁻¹ - w₀ := by
      rw [affineHomeomorph_apply]
      ring
    rw [mem_segment_iff_coord hab, hφ]
    change _ ↔ ((z - a) * (b - a)⁻¹ - w₀).im = 0
    rw [Complex.sub_im, him, sub_zero]
    exact ⟨fun h => h.1, fun h => ⟨h, hz.1.le, hz.2.le⟩⟩

/-- At its end point `a`, the segment from `a` to `b` is a single ray in a planar chart. -/
theorem planarAt_segment_left {a b : ℂ} (hab : a ≠ b) :
    PlanarAt (segment ℝ a b) a (star {1}) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hc : (b - a)⁻¹ ≠ 0 := inv_ne_zero hba
  have hV : IsOpen {z : ℂ | ((z - a) * (b - a)⁻¹).re < 1} := by
    have hcont : Continuous fun z : ℂ => ((z - a) * (b - a)⁻¹).re := by fun_prop
    exact isOpen_lt hcont continuous_const
  refine exists_chart_plane hV (by simp) (affineHomeomorph (b - a)⁻¹ (-(a * (b - a)⁻¹)) hc) ?_ ?_
  · rw [affineHomeomorph_apply]
    ring
  · intro z hz
    have hφ : affineHomeomorph (b - a)⁻¹ (-(a * (b - a)⁻¹)) hc z = (z - a) * (b - a)⁻¹ := by
      rw [affineHomeomorph_apply]
      ring
    rw [mem_segment_iff_coord hab, hφ, mem_star_one_iff]
    have hz' : ((z - a) * (b - a)⁻¹).re < 1 := hz
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hz'.le⟩⟩

/-- The straight segment between two marked points `a ≠ b` of the plane that passes through no
other marked point is an irreducible curve diagram: a simple arc from `a` to `b`. -/
theorem isIrreducible_segment {M : Set ℂ} {a b : ℂ} (hab : a ≠ b) (ha : a ∈ M) (hb : b ∈ M)
    (hM : ∀ m ∈ M, m ∈ segment ℝ a b → m = a ∨ m = b) : IsIrreducible M (segment ℝ a b) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hline : ∀ p ∈ segment ℝ a b, p ∉ M → PlanarAt (segment ℝ a b) p {z | z.im = 0} :=
    fun p hp hpM => planarAt_segment_line hab hp (fun h => hpM (h ▸ ha)) (fun h => hpM (h ▸ hb))
  have hφ : ContinuousOn (fun z : ℂ => ((z - a) * (b - a)⁻¹).re) (segment ℝ a b) := by
    have : Continuous fun z : ℂ => ((z - a) * (b - a)⁻¹).re := by fun_prop
    exact this.continuousOn
  have hinj : Set.InjOn (fun z : ℂ => ((z - a) * (b - a)⁻¹).re) (segment ℝ a b) := by
    intro z hz z' hz' h
    have h1 := (mem_segment_iff_coord hab).1 hz
    have h2 := (mem_segment_iff_coord hab).1 hz'
    have h3 : (z - a) * (b - a)⁻¹ = (z' - a) * (b - a)⁻¹ := Complex.ext h (h1.1.trans h2.1.symm)
    have h4 : z - a = z' - a := mul_right_cancel₀ (inv_ne_zero hba) h3
    exact sub_left_injective h4
  refine ⟨⟨?_, fun p hp hpM => Or.inl (hline p hp hpM), ?_,
    (Set.toFinite {a, b}).subset fun p hp => hM p hp.2 hp.1⟩, hline,
    fun K' => not_isLoopRemoval_of_injOn hφ hinj, fun K' p => not_isLoopRemoval_of_injOn hφ hinj,
    not_hasMonogon_of_injOn hφ hinj⟩
  · rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  · intro p hp hpM
    refine ⟨{1}, Finset.singleton_nonempty _, by simp, Or.inl ?_⟩
    rcases hM p hpM hp with rfl | rfl
    · exact planarAt_segment_left hab
    · rw [segment_symm]
      exact planarAt_segment_left hab.symm

/-- The segment between two marked points `a ≠ b` that passes through no other marked point is
connected after the marked points are removed: what remains is the open segment. -/
theorem isConnected_segment_diff {M : Set ℂ} {a b : ℂ} (hab : a ≠ b)
    (hM : ∀ m ∈ M, m ∈ segment ℝ a b → m = a ∨ m = b) (ha : a ∈ M) (hb : b ∈ M) :
    IsConnected (segment ℝ a b \ M) := by
  have h : segment ℝ a b \ M = openSegment ℝ a b := by
    ext z
    constructor
    · rintro ⟨hz, hzM⟩
      exact mem_openSegment_of_ne_left_right (fun h => hzM (h ▸ ha)) (fun h => hzM (h ▸ hb)) hz
    · intro hz
      refine ⟨openSegment_subset_segment ℝ a b hz, fun hzM => ?_⟩
      rcases hM z hzM (openSegment_subset_segment ℝ a b hz) with rfl | rfl
      · exact hab (left_mem_openSegment_iff.1 hz)
      · exact hab (right_mem_openSegment_iff.1 hz)
  rw [h]
  exact (convex_openSegment a b).isConnected ⟨midpoint ℝ a b, midpoint_mem_openSegment a b⟩

/-! ### Images under homeomorphisms -/

section HomeomorphImage

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]

/-- A homeomorphism carries a planar chart of `K` at `p` to a planar chart of the image of `K`
at the image of `p`, with the same model. -/
theorem PlanarAt.image (h : S ≃ₜ T) {K : Set S} {p : S} {A : Set ℂ} (hK : PlanarAt K p A) :
    PlanarAt (h '' K) (h p) A := by
  obtain ⟨e, hp, hp0, hKe⟩ := hK
  refine ⟨h.symm.transOpenPartialHomeomorph e, ?_, ?_, ?_⟩
  · change h.symm (h p) ∈ e.source
    rwa [h.symm_apply_apply]
  · change e (h.symm (h p)) = 0
    rwa [h.symm_apply_apply]
  · rw [image_inter_source_eq_iff] at hKe ⊢
    intro y hy
    have hy' : h.symm y ∈ e.source := hy
    change y ∈ h '' K ↔ e (h.symm y) ∈ A
    rw [← hKe _ hy']
    constructor
    · rintro ⟨x, hx, rfl⟩
      rwa [h.symm_apply_apply]
    · intro hx
      exact ⟨h.symm y, hx, h.apply_symm_apply y⟩

/-- A homeomorphism carries a half-planar chart of `K` at `p` to a half-planar chart of the
image of `K` at the image of `p`, with the same model. -/
theorem HalfPlanarAt.image (h : S ≃ₜ T) {K : Set S} {p : S} {A : Set ℂ}
    (hK : HalfPlanarAt K p A) : HalfPlanarAt (h '' K) (h p) A := by
  obtain ⟨e, hp, hp0, hKe⟩ := hK
  refine ⟨h.symm.transOpenPartialHomeomorph e, ?_, ?_, ?_⟩
  · change h.symm (h p) ∈ e.source
    rwa [h.symm_apply_apply]
  · change (e (h.symm (h p)) : ℂ) = 0
    rwa [h.symm_apply_apply]
  · rw [image_inter_source_eq_iff] at hKe ⊢
    intro y hy
    have hy' : h.symm y ∈ e.source := hy
    change y ∈ h '' K ↔ e (h.symm y) ∈ (fun z : halfPlane => (z : ℂ)) ⁻¹' A
    rw [← hKe _ hy']
    constructor
    · rintro ⟨x, hx, rfl⟩
      rwa [h.symm_apply_apply]
    · intro hx
      exact ⟨h.symm y, hx, h.apply_symm_apply y⟩

/-- A homeomorphism carries curve diagrams to curve diagrams. -/
theorem IsCurveDiagram.image (h : S ≃ₜ T) {M K : Set S} (hK : IsCurveDiagram M K) :
    IsCurveDiagram (h '' M) (h '' K) := by
  refine ⟨hK.isCompact.image h.continuous, ?_, ?_, (hK.finite_marked.image h).subset ?_⟩
  rotate_left 2
  · rintro _ ⟨⟨p, hp, rfl⟩, m, hm, hmp⟩
    exact ⟨p, ⟨hp, by rwa [← h.injective hmp]⟩, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩ hpM
    have hpM' : p ∉ M := fun hm => hpM ⟨p, hm, rfl⟩
    rcases hK.unmarked p hp hpM' with h1 | h1
    · exact Or.inl (h1.image h)
    · exact Or.inr (h1.image h)
  · rintro _ ⟨p, hp, rfl⟩ hpM
    have hpM' : p ∈ M := by
      obtain ⟨m, hm, hmp⟩ := hpM
      rwa [← h.injective hmp]
    obtain ⟨dirs, hne, hnorm, h1⟩ := hK.marked p hp hpM'
    refine ⟨dirs, hne, hnorm, ?_⟩
    rcases h1 with h1 | ⟨h1, h2⟩
    · exact Or.inl (h1.image h)
    · exact Or.inr ⟨h1, h2.image h⟩

/-- A homeomorphism carries an ambient isotopy to an ambient isotopy: conjugate every stage. -/
theorem AmbientIsotopic.image (h : S ≃ₜ T) {M K K' : Set S} (hK : AmbientIsotopic M K K') :
    AmbientIsotopic (h '' M) (h '' K) (h '' K') := by
  obtain ⟨g, hc, h0, hM, rfl⟩ := hK
  refine ⟨fun t => (h.symm.trans (g t)).trans h, ?_, ?_, ?_, ?_⟩
  · exact h.continuous.comp (hc.comp (continuous_fst.prodMk (h.symm.continuous.comp continuous_snd)))
  · ext x
    simp [h0]
  · rintro t _ ⟨m, hm, rfl⟩
    simp [hM t m hm]
  · ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨g 1 x, ⟨x, hx, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨h x, ⟨x, hx, rfl⟩, by simp⟩

/-- A homeomorphism carries a closed disc with its boundary circle to a closed disc with its
boundary circle. -/
theorem IsDisk.image (h : S ≃ₜ T) {B C : Set S} (hB : IsDisk B C) : IsDisk (h '' B) (h '' C) := by
  obtain ⟨f, hf, rfl, rfl⟩ := hB
  refine ⟨h ∘ f, h.isEmbedding.comp hf, ?_, ?_⟩
  · rw [Set.range_comp]
  · rw [Set.image_comp]

/-- A homeomorphism carries a removable loop to a removable loop. -/
theorem IsLoopRemoval.image (h : S ≃ₜ T) {M K K' P : Set S} (hK : IsLoopRemoval M K K' P) :
    IsLoopRemoval (h '' M) (h '' K) (h '' K') (h '' P) := by
  obtain ⟨B, C, hBC, rfl, h1, rfl, h3⟩ := hK
  refine ⟨h '' B, h '' C, hBC.image h, Set.image_union _ _ _, ?_, ?_, ?_⟩
  · rw [← Set.image_inter h.injective, h1, Set.image_empty]
  · rw [← Set.image_inter h.injective]
  · rw [← Set.image_inter h.injective, h3, Set.image_empty]

/-- A homeomorphism carries a monogon to a monogon. -/
theorem HasMonogon.image (h : S ≃ₜ T) {M K : Set S} (hK : HasMonogon M K) :
    HasMonogon (h '' M) (h '' K) := by
  obtain ⟨B, C, K', p, hBC, hcl, rfl, h1, h2, h3⟩ := hK
  refine ⟨h '' B, h '' C, h '' K', h p, hBC.image h, (h.isClosed_image).2 hcl,
    Set.image_union _ _ _, ?_, ?_, Set.mem_image_of_mem h h3⟩
  · rw [← Set.image_inter h.injective, ← Set.image_singleton]
    exact Set.image_mono h1
  · rw [← Set.image_inter h.injective, h2, Set.image_singleton]

/-- A homeomorphism carries irreducible diagrams to irreducible diagrams. -/
theorem IsIrreducible.image (h : S ≃ₜ T) {M K : Set S} (hK : IsIrreducible M K) :
    IsIrreducible (h '' M) (h '' K) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hK
  have hM : h.symm '' (h '' M) = M := by
    rw [← Set.image_comp]
    simp
  have hK' : h.symm '' (h '' K) = K := by
    rw [← Set.image_comp]
    simp
  refine ⟨h1.image h, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ hpM
    exact (h2 p hp fun hm => hpM ⟨p, hm, rfl⟩).image h
  · intro K'' hrem
    have := hrem.image h.symm
    rw [hM, hK', Set.image_empty] at this
    exact h3 _ this
  · intro K'' p hrem
    have := hrem.image h.symm
    rw [hM, hK', Set.image_singleton] at this
    exact h4 _ _ this
  · intro hmon
    have := hmon.image h.symm
    rw [hM, hK'] at this
    exact h5 this

end HomeomorphImage

/-! ### A bent arc -/

/-- The vertical shear `z ↦ z + g(re z) i` of the plane by a continuous real function `g`. -/
noncomputable def shear (g : ℝ → ℝ) (hg : Continuous g) : ℂ ≃ₜ ℂ where
  toFun z := z + (g z.re : ℂ) * Complex.I
  invFun z := z - (g z.re : ℂ) * Complex.I
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The value of a shear. -/
theorem shear_apply (g : ℝ → ℝ) (hg : Continuous g) (z : ℂ) :
    shear g hg z = z + (g z.re : ℂ) * Complex.I := rfl

/-- The shear by the function `x ↦ x (1 - x)` maps the segment from `0` to `1` onto the arc of
the parabola `y = x (1 - x)` over `0 ≤ x ≤ 1`. -/
theorem shear_image_segment :
    shear (fun x => x * (1 - x)) (by fun_prop) '' segment ℝ (0 : ℂ) 1 =
      {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ z.im = z.re * (1 - z.re)} := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_segment_iff_coord zero_ne_one] at hw
    have hw' : w.im = 0 ∧ 0 ≤ w.re ∧ w.re ≤ 1 := by simpa using hw
    simp [shear_apply, hw'.1, hw'.2.1, hw'.2.2]
  · rintro ⟨h0, h1, him⟩
    refine ⟨(z.re : ℂ), ?_, ?_⟩
    · rw [mem_segment_iff_coord zero_ne_one]
      simp [h0, h1]
    · apply Complex.ext <;> simp [shear_apply, him]

/-- The segment from `0` to `1` is ambient isotopic, by an isotopy of the plane that fixes `0`
and `1`, to the arc of the parabola `y = x (1 - x)` over `0 ≤ x ≤ 1`. -/
theorem ambientIsotopic_segment_parabola :
    AmbientIsotopic ({0, 1} : Set ℂ) (segment ℝ (0 : ℂ) 1)
      {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ z.im = z.re * (1 - z.re)} := by
  refine ⟨fun t => shear (fun x => (t : ℝ) * (x * (1 - x))) (by fun_prop), ?_, ?_, ?_, ?_⟩
  · simp only [shear_apply]
    fun_prop
  · ext z
    simp [shear_apply]
  · rintro t x (rfl | rfl) <;> simp [shear_apply]
  · rw [← shear_image_segment]
    congr 1
    ext z
    simp [shear_apply]

/-- The arc of the parabola `y = x (1 - x)` over `0 ≤ x ≤ 1` is an irreducible curve diagram of
the plane with marked points `0` and `1`. -/
theorem isIrreducible_parabola :
    IsIrreducible ({0, 1} : Set ℂ) {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ z.im = z.re * (1 - z.re)} := by
  have h := (isIrreducible_segment (M := ({0, 1} : Set ℂ)) zero_ne_one (by simp) (by simp)
    (fun m hm _ => hm)).image (shear (fun x => x * (1 - x)) (by fun_prop))
  rw [shear_image_segment, Set.image_pair] at h
  simpa [shear_apply] using h

/-- The arc of the parabola `y = x (1 - x)` over `0 ≤ x ≤ 1` is connected after its two end
points are removed. -/
theorem isConnected_parabola_diff :
    IsConnected ({z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ z.im = z.re * (1 - z.re)} \ ({0, 1} : Set ℂ)) := by
  have h := (isConnected_segment_diff (M := ({0, 1} : Set ℂ)) zero_ne_one (fun m hm _ => hm)
    (by simp) (by simp)).image (shear (fun x => x * (1 - x)) (by fun_prop))
    (shear (fun x => x * (1 - x)) (by fun_prop)).continuous.continuousOn
  rw [Set.image_sdiff (shear (fun x => x * (1 - x)) (by fun_prop)).injective, shear_image_segment,
    Set.image_pair] at h
  simpa [shear_apply] using h

/-- The segment from `0` to `1` and the arc of the parabola `y = x (1 - x)` over `0 ≤ x ≤ 1`
meet only in the points `0` and `1`. -/
theorem segment_inter_parabola :
    segment ℝ (0 : ℂ) 1 ∩ {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ z.im = z.re * (1 - z.re)} ⊆ {0, 1} := by
  rintro z ⟨hz, -, -, him⟩
  rw [mem_segment_iff_coord zero_ne_one] at hz
  have hz' : z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ 1 := by simpa using hz
  rw [hz'.1] at him
  rcases mul_eq_zero.1 him.symm with h | h
  · exact Or.inl (Complex.ext h hz'.1)
  · exact Or.inr (Complex.ext (by simp; linarith) hz'.1)

/-- The arc of the parabola `y = x (1 - x)` over `0 ≤ x ≤ 1` is not the segment from `0` to
`1`: it passes through `1/2 + i/4`. -/
theorem segment_ne_parabola :
    segment ℝ (0 : ℂ) 1 ≠ {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ z.im = z.re * (1 - z.re)} := by
  intro h
  have h1 : (⟨1 / 2, 1 / 4⟩ : ℂ) ∈ {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ z.im = z.re * (1 - z.re)} := by
    norm_num
  rw [← h, mem_segment_iff_coord zero_ne_one] at h1
  norm_num at h1

/-! ### A loop on the torus -/

/-- At each of its points, the loop `Circle × {1}` of the torus is a line in a planar chart. -/
theorem planarAt_torus_loop {p : Circle × Circle} (hp : p ∈ {q : Circle × Circle | q.2 = 1}) :
    PlanarAt {q : Circle × Circle | q.2 = 1} p {z : ℂ | z.im = 0} := by
  obtain ⟨t, ht⟩ := Circle.exp_surjective p.1
  obtain ⟨e₁, ht₁, he₁⟩ := isLocalHomeomorph_circleExp t
  obtain ⟨e₂, ht₂, he₂⟩ := isLocalHomeomorph_circleExp 0
  have h1 : e₁.symm p.1 = t := by
    rw [← ht, he₁]
    exact e₁.left_inv ht₁
  have h2 : e₂.symm 1 = 0 := by
    rw [← Circle.exp_zero, he₂]
    exact e₂.left_inv ht₂
  have hp2 : p.2 = 1 := hp
  have hmem : p ∈ (e₁.symm.prod e₂.symm).source := by
    refine ⟨?_, ?_⟩
    · change p.1 ∈ e₁.target
      rw [← ht, he₁]
      exact e₁.map_source ht₁
    · change p.2 ∈ e₂.target
      rw [hp2, ← Circle.exp_zero, he₂]
      exact e₂.map_source ht₂
  obtain ⟨e, hpe, hpv, hK⟩ := exists_chart_of_forall (e₁.symm.prod e₂.symm) hmem isOpen_univ
    (Set.mem_univ _) ((Homeomorph.addRight ((-t, 0) : ℝ × ℝ)).trans
      Complex.equivRealProdCLM.symm.toHomeomorph)
    (K := {q : Circle × Circle | q.2 = 1}) (A := {z : ℂ | z.im = 0}) (by
      rintro ⟨z, w⟩ ⟨-, hw⟩ -
      have hw' : w ∈ e₂.target := hw
      change w = 1 ↔ (Complex.equivRealProdCLM.symm ((e₁.symm z, e₂.symm w) + (-t, 0))).im = 0
      have him : (Complex.equivRealProdCLM.symm ((e₁.symm z, e₂.symm w) + (-t, 0))).im =
          e₂.symm w := by
        rw [Complex.equivRealProdCLM_symm_apply]
        simp
      rw [him]
      constructor
      · rintro rfl
        exact h2
      · intro h0
        have : e₂ (e₂.symm w) = w := e₂.right_inv hw'
        rw [h0, ← he₂, Circle.exp_zero] at this
        exact this.symm)
  refine ⟨e, hpe, ?_, hK⟩
  rw [hpv]
  change Complex.equivRealProdCLM.symm ((e₁.symm p.1, e₂.symm p.2) + (-t, 0)) = 0
  rw [h1, hp2, h2]
  simp

/-- No boundary circle of a closed disc of the torus lies on the loop `Circle × {1}`. -/
theorem not_isDisk_of_subset_torus_loop {B C : Set (Circle × Circle)} (h : IsDisk B C)
    (hC : C ⊆ {q : Circle × Circle | q.2 = 1}) : False := by
  obtain ⟨f, hf, -, rfl⟩ := h
  have hJ : ∀ z : Circle, (z : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := fun z => by
    rw [mem_closedBall_zero_iff, Circle.norm_coe]
  let J : C(Circle, Metric.closedBall (0 : ℂ) 1) :=
    ⟨fun z => ⟨(z : ℂ), hJ z⟩, Continuous.subtype_mk continuous_subtype_val hJ⟩
  let F : C(Metric.closedBall (0 : ℂ) 1, Circle) :=
    ⟨fun w => (f w).1, continuous_fst.comp hf.continuous⟩
  have hsnd : ∀ z : Circle, (f (J z)).2 = 1 := fun z => hC ⟨J z, Circle.norm_coe z, rfl⟩
  have hinj : Function.Injective (F.comp J) := by
    intro z w hzw
    have h1 : f (J z) = f (J w) := Prod.ext hzw ((hsnd z).trans (hsnd w).symm)
    exact Circle.ext (congrArg (fun x : Metric.closedBall (0 : ℂ) 1 => (x : ℂ)) (hf.injective h1))
  have hsurj : Function.Surjective (F.comp J) :=
    Circle.surjective_of_continuous_of_injective (F.comp J).continuous hinj
  let s : Circle ≃ₜ Circle :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (F.comp J) ⟨hinj, hsurj⟩)
      (F.comp J).continuous
  have hs : (s : C(Circle, Circle)) = F.comp J := by
    ext z
    rfl
  have hcontr : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have hnull : (F.comp J).Nullhomotopic := by
    have h1 : (F.comp (ContinuousMap.id _)).Nullhomotopic :=
      (contractible_iff_id_nullhomotopic _).1 hcontr |>.comp_right F
    exact h1.comp_left J
  have h0 : Circle.degree (F.comp J) = 0 := Circle.degree_eq_zero_iff_nullhomotopic.2 hnull
  rcases Circle.degree_homeomorph s with h1 | h1 <;> rw [hs, h0] at h1 <;> norm_num at h1

/-- The loop `Circle × {1}` of the torus without marked points is an irreducible curve
diagram. -/
theorem isIrreducible_torus_loop :
    IsIrreducible (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} := by
  refine ⟨⟨?_, fun p hp _ => Or.inl (planarAt_torus_loop hp), fun p _ hp => absurd hp
    (Set.notMem_empty p), by simp⟩, fun p hp _ => planarAt_torus_loop hp, ?_, ?_, ?_⟩
  · exact (isClosed_eq continuous_snd continuous_const).isCompact
  · rintro K' ⟨B, C, hBC, hK, -⟩
    exact not_isDisk_of_subset_torus_loop hBC (hK ▸ Set.subset_union_right)
  · rintro K' p ⟨B, C, hBC, hK, -⟩
    exact not_isDisk_of_subset_torus_loop hBC (hK ▸ Set.subset_union_right)
  · rintro ⟨B, C, K', p, hBC, -, hK, -⟩
    exact not_isDisk_of_subset_torus_loop hBC (hK ▸ Set.subset_union_right)

/-- The loop `Circle × {1}` of the torus is connected. -/
theorem isConnected_torus_loop :
    IsConnected ({q : Circle × Circle | q.2 = 1} \ (∅ : Set (Circle × Circle))) := by
  have h : {q : Circle × Circle | q.2 = 1} \ (∅ : Set (Circle × Circle)) =
      Set.range fun z : Circle => ((z, 1) : Circle × Circle) := by
    ext ⟨z, w⟩
    simp [eq_comm]
  rw [h]
  exact isConnected_range (by fun_prop)

/-- Half a turn of the circle is the point `-1`. -/
theorem circle_exp_pi : Circle.exp Real.pi = -1 := by
  apply Circle.ext
  rw [Circle.coe_exp]
  simp

/-- The loops `Circle × {1}` and `Circle × {-1}` of the torus are ambient isotopic: rotate the
second factor by half a turn. -/
theorem ambientIsotopic_torus_loops :
    AmbientIsotopic (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1}
      {q : Circle × Circle | q.2 = -1} := by
  refine ⟨fun t => (Homeomorph.refl Circle).prodCongr
    (Homeomorph.mulRight (Circle.exp ((t : ℝ) * Real.pi))), ?_, ?_, fun _ x hx => absurd hx
      (Set.notMem_empty x), ?_⟩
  · change Continuous fun x : unitInterval × (Circle × Circle) =>
      (x.2.1, x.2.2 * Circle.exp ((x.1 : ℝ) * Real.pi))
    fun_prop
  · ext x <;> simp
  · ext ⟨z, w⟩
    constructor
    · rintro ⟨⟨z', w'⟩, hw', hzw⟩
      have hw'' : w' = 1 := hw'
      have h2 : w' * Circle.exp ((1 : ℝ) * Real.pi) = w := congrArg Prod.snd hzw
      change w = -1
      rw [← h2, hw'', one_mul, one_mul, circle_exp_pi]
    · intro hw
      have hw' : w = -1 := hw
      refine ⟨(z, 1), rfl, ?_⟩
      change ((z, 1 * Circle.exp ((1 : ℝ) * Real.pi)) : Circle × Circle) = (z, w)
      rw [one_mul, one_mul, circle_exp_pi, hw']

/-! ### The one-point space -/

section PointSpace

variable {S : Type*} [TopologicalSpace S] [Subsingleton S]

/-- A space with at most one point contains no closed disc. -/
theorem not_isDisk_of_subsingleton {B C : Set S} : ¬ IsDisk B C := by
  rintro ⟨f, hf, -, -⟩
  have h : (⟨0, by simp⟩ : Metric.closedBall (0 : ℂ) 1) = ⟨1, by simp⟩ :=
    hf.injective (Subsingleton.elim _ _)
  simpa using congrArg Subtype.val h

/-- In a space with at most one point no diagram has a crossing to resolve. -/
theorem not_isResolution_of_subsingleton {M K K₁ K₂ : Set S} {p : S} :
    ¬ IsResolution M K p K₁ K₂ := by
  rintro ⟨e, -, -, hsq, -⟩
  have h0 : (0 : ℂ) ∈ e.target := hsq (by simp)
  have h1 : (1 : ℂ) ∈ e.target := hsq (by simp)
  have h : (0 : ℂ) = 1 := e.symm.injOn h0 h1 (Subsingleton.elim _ _)
  exact zero_ne_one h

namespace SkeinAlgebra

/-- The skein algebra of a marked space with at most one point has a ring homomorphism to the
integers, which sends the class of every curve diagram to `1`. -/
theorem exists_ringHom_int_of_subsingleton (M : Set S) :
    ∃ F : SkeinAlgebra M →+* ℤ, ∀ K, IsCurveDiagram M K → F (mk M K) = 1 :=
  exists_lift (fun _ => 1) (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ h => absurd h not_isResolution_of_subsingleton)
    (fun _ _ _ _ h => by
      obtain ⟨B, C, hBC, -⟩ := h
      exact absurd hBC not_isDisk_of_subsingleton)
    (fun _ _ _ _ _ h => by
      obtain ⟨B, C, hBC, -⟩ := h
      exact absurd hBC not_isDisk_of_subsingleton)
    (fun _ _ h => by
      obtain ⟨B, C, K', p, hBC, -⟩ := h
      exact absurd hBC not_isDisk_of_subsingleton)
    (fun _ _ _ _ _ _ => (one_mul 1).symm) rfl

/-- In the skein algebra of a marked space with at most one point, `2 ≠ 0`. -/
theorem two_ne_zero_of_subsingleton (M : Set S) : (2 : SkeinAlgebra M) ≠ 0 := by
  obtain ⟨F, -⟩ := exists_ringHom_int_of_subsingleton M
  intro h
  have h2 : F 2 = 0 := by rw [h, map_zero]
  rw [map_ofNat] at h2
  norm_num at h2

end SkeinAlgebra

end PointSpace

end MarkedSurface
