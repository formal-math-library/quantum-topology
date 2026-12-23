/-
Curve diagrams: the unit circle of the plane as a loop, the diameters of the closed unit disc as
arcs, resolutions of crossings, and the Ptolemy relation for two crossing diameters.
-/
import Canon.Lemmas.MarkedSurface.SkeinBasic
import Canon.Lemmas.MarkedSurface.RoundCircle
import Canon.Lemmas.MarkedSurface.ResolutionCharts
import Canon.Lemmas.MarkedSurface.IrreducibleDiagrams

/-!
# The unit circle and the diameters of the disc as curve diagrams, and resolutions

## The unit circle

The plane `ℂ` with a set `M` of marked points off the unit circle `Metric.sphere 0 1`.

* `MarkedSurface.isCurveDiagram_unit_circle`: the unit circle is a curve diagram, a simple loop.
* `MarkedSurface.isLoopRemoval_unit_circle_iff`: the only disc bounded by the unit circle is the
  closed unit disc, so the circle is removed as a loop exactly with the empty remainder and the
  marked points of the closed unit disc.
* `MarkedSurface.isIrreducible_unit_circle`: if two marked points lie in the unit disc, the unit
  circle is irreducible.
* `MarkedSurface.not_hasMonogon_of_inter_eq_empty`: a diagram through no marked point has no
  monogon.

## Diameters of the closed unit disc

The closed unit disc `Metric.closedBall 0 1` of the plane, a compact surface with boundary, with
a set `M` of marked points, and the diameter through a point `p` of the unit circle whose end
points `p` and `-p` are the only marked points on it.

* `MarkedSurface.isCurveDiagram_diameter`: the diameter is a curve diagram, with half-plane
  charts at its end points.
* `MarkedSurface.isIrreducible_diameter`: it is irreducible, a simple arc.
* `MarkedSurface.isConnected_diameter_diff`: without its end points it is connected.

## Resolutions

On a Hausdorff space the two resolutions of a curve diagram at a crossing are curve diagrams.
Hence the crossing relation of the skein algebra holds for every resolution of every diagram
(`MarkedSurface.SkeinAlgebra.mk_eq_add_of_isResolution_of_t2`), and removing a kink changes the
sign of the class (`MarkedSurface.SkeinAlgebra.mk_eq_neg_of_kink`).

## The two diameters on the axes

The closed unit disc with marked points on the unit circle, among them `1`, `i`, `-1`, `-i`.
The two diameters on the axes form a curve diagram with one crossing, whose two resolutions are
pairs of broken lines that join neighbouring marked points (file `ResolutionCharts`).

* `MarkedSurface.transverse_disc_diameters`: the two diameters meet transversally.
* `MarkedSurface.SkeinAlgebra.mk_eq_mul_of_disjoint`: the class of a diagram that is the union
  of two disjoint closed sets is the product of the classes of the two sets.
* `MarkedSurface.SkeinAlgebra.mk_disc_diameters_mul_eq`: the Ptolemy relation, the product of
  the classes of the two diameters as a sum of two products of classes of broken lines.
* `MarkedSurface.isIrreducible_of_disjoint_of_injOn`: a closed and open piece of a diagram
  without crossings on which a continuous real function is injective is irreducible.
* `MarkedSurface.isIrreducible_disc_brokenLine`: each of the four broken lines is irreducible,
  a simple arc.

## The disc between two graphs

* `MarkedSurface.isDisk_graphRegion`: the region between the graphs of `-m` and `m` over an
  interval, for a continuous positive function `m`, is a closed disc bounded by the closed
  curve `MarkedSurface.graphCurve` (file `ResolutionCharts`).
-/

open Metric

namespace MarkedSurface

/-! ### The unit circle -/

section circle

/-- A diagram without a marked point on it has no monogon at a marked point. -/
theorem not_hasMonogon_of_inter_eq_empty {S : Type*} [TopologicalSpace S] {M K : Set S}
    (h : M ∩ K = ∅) : ¬ HasMonogon M K := by
  rintro ⟨B, C, K', p, -, -, hK, -, hBM, hpC⟩
  have hpM : p ∈ B ∩ M := by
    rw [hBM]
    exact rfl
  have hpK : p ∈ K := by
    rw [hK]
    exact Or.inr hpC
  have : p ∈ M ∩ K := ⟨hpM.2, hpK⟩
  rw [h] at this
  exact this

variable {M : Set ℂ}

/-- The unit circle of the plane is a curve diagram as soon as no marked point lies on it: a
simple loop. -/
theorem isCurveDiagram_unit_circle (hM : M ∩ sphere (0 : ℂ) 1 = ∅) :
    IsCurveDiagram M (sphere (0 : ℂ) 1) := by
  rw [← setOf_norm_eq_one] at hM ⊢
  exact ⟨isCompact_unit_circle, fun _ hp _ => Or.inl (exists_chart_unit_circle hp),
    fun p hp hpM => absurd (show p ∈ M ∩ {z : ℂ | ‖z‖ = 1} from ⟨hpM, hp⟩)
      (by rw [hM]; exact Set.notMem_empty p),
    by rw [Set.inter_comm, hM]; exact Set.finite_empty⟩

/-- The unit circle of the plane is locally a line at each of its points. -/
theorem planarAt_unit_circle {p : ℂ} (hp : p ∈ sphere (0 : ℂ) 1) :
    PlanarAt (sphere (0 : ℂ) 1) p {z | z.im = 0} := by
  rw [← setOf_norm_eq_one] at hp ⊢
  exact exists_chart_unit_circle hp

/-- The discs bounded by the unit circle of the plane: the unit circle is a loop bounding a disc
that misses the rest `K'` of the diagram and contains the marked points `P` exactly if `K'` is
empty and `P` is the set of the marked points in the closed unit disc. -/
theorem isLoopRemoval_unit_circle_iff {K' P : Set ℂ} (hM : M ∩ sphere (0 : ℂ) 1 = ∅) :
    IsLoopRemoval M (sphere (0 : ℂ) 1) K' P ↔ K' = ∅ ∧ P = closedBall (0 : ℂ) 1 ∩ M := by
  have hball : closedBall (0 : ℂ) 1 = {z : ℂ | ‖z‖ ≤ 1} := by
    ext z
    simp
  rw [← setOf_norm_eq_one] at hM ⊢
  rw [hball]
  constructor
  · exact fun h => eq_of_loopRemoval_unit_circle (j := id) continuous_id Function.injective_id h
  · rintro ⟨rfl, rfl⟩
    exact exists_loopRemoval_unit_circle hM

/-- If two different marked points lie in the closed unit disc and none on the unit circle, the
unit circle is an irreducible diagram of the plane: the only disc that it bounds contains two
marked points. -/
theorem isIrreducible_unit_circle (hM : M ∩ sphere (0 : ℂ) 1 = ∅) {a b : ℂ} (hab : a ≠ b)
    (ha : a ∈ closedBall (0 : ℂ) 1 ∩ M) (hb : b ∈ closedBall (0 : ℂ) 1 ∩ M) :
    IsIrreducible M (sphere (0 : ℂ) 1) := by
  refine ⟨isCurveDiagram_unit_circle hM, fun _ hp _ => planarAt_unit_circle hp, ?_, ?_,
    not_hasMonogon_of_inter_eq_empty hM⟩
  · intro K' h
    have h3 := ((isLoopRemoval_unit_circle_iff hM).1 h).2
    rw [← h3] at ha
    exact ha
  · intro K' p h
    have h3 := ((isLoopRemoval_unit_circle_iff hM).1 h).2
    rw [← h3] at ha hb
    exact hab (ha.trans hb.symm)

/-- The unit circle without the marked points is connected when no marked point lies on it. -/
theorem isConnected_unit_circle_diff (hM : M ∩ sphere (0 : ℂ) 1 = ∅) :
    IsConnected (sphere (0 : ℂ) 1 \ M) := by
  have h : sphere (0 : ℂ) 1 \ M = sphere (0 : ℂ) 1 := by
    refine Set.Subset.antisymm Set.sdiff_subset fun z hz => ⟨hz, fun hzM => ?_⟩
    have : z ∈ M ∩ sphere (0 : ℂ) 1 := ⟨hzM, hz⟩
    rw [hM] at this
    exact this
  rw [h, ← setOf_norm_eq_one]
  exact isConnected_unit_circle

end circle

/-! ### Diameters of the closed unit disc -/

section diameter

open Complex

variable {p : ℂ}

/-- On the diameter through `p` of the unit circle, a point is `s p` with `s` its coordinate
`re (x * conj p)`. -/
theorem re_mul_conj_of_eq_mul (hp : ‖p‖ = 1) {x : ℂ} {s : ℝ} (hx : x = s * p) :
    (x * (starRingEnd ℂ) p).re = s := by
  rw [hx, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hp]
  simp

/-- A point `s p` on the diameter through the point `p` of the unit circle has norm `|s|`. -/
theorem norm_eq_abs_of_eq_mul (hp : ‖p‖ = 1) {x : ℂ} {s : ℝ} (hx : x = s * p) :
    ‖x‖ = |s| := by
  rw [hx, norm_mul, hp, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- The diameter through `-p` is the diameter through `p`. -/
theorem diameter_neg (p : ℂ) :
    {x : closedBall (0 : ℂ) 1 | ∃ s : ℝ, (x : ℂ) = s * -p} =
      {x : closedBall (0 : ℂ) 1 | ∃ s : ℝ, (x : ℂ) = s * p} := by
  ext x
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨-s, by rw [hs]; push_cast; ring⟩
  · rintro ⟨s, hs⟩
    exact ⟨-s, by rw [hs]; push_cast; ring⟩

/-- Near a point of the open unit disc, a diameter of the closed unit disc is a line. -/
theorem planarAt_diameter (hp : ‖p‖ = 1) {x : closedBall (0 : ℂ) 1}
    (hx : ∃ s : ℝ, (x : ℂ) = s * p) (hxn : ‖(x : ℂ)‖ < 1) :
    PlanarAt {x : closedBall (0 : ℂ) 1 | ∃ s : ℝ, (x : ℂ) = s * p} x {z | z.im = 0} := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp
  have hcp : (starRingEnd ℂ) p ≠ 0 := (map_ne_zero _).2 hp0
  have hpp : p * (starRingEnd ℂ) p = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hp]
    simp
  obtain ⟨s₀, hs₀⟩ := hx
  obtain ⟨e, h1, h2, h3⟩ := exists_chart_subtype (V := ball 0 1) isOpen_ball
    ball_subset_closedBall (mem_ball_zero_iff.2 hxn)
    ((Homeomorph.addRight (-(x : ℂ))).trans (Homeomorph.mulRight₀ _ hcp))
    (K := {x : closedBall (0 : ℂ) 1 | ∃ s : ℝ, (x : ℂ) = s * p}) (A := {z : ℂ | z.im = 0})
    (fun y _ => by
      change (∃ s : ℝ, (y : ℂ) = s * p) ↔ (((y : ℂ) + -(x : ℂ)) * (starRingEnd ℂ) p).im = 0
      constructor
      · rintro ⟨s, hs⟩
        have : ((y : ℂ) + -(x : ℂ)) * (starRingEnd ℂ) p = ((s - s₀ : ℝ) : ℂ) := by
          rw [hs, hs₀]
          push_cast
          linear_combination ((s : ℂ) - s₀) * hpp
        rw [this, Complex.ofReal_im]
      · intro h
        refine ⟨s₀ + (((y : ℂ) + -(x : ℂ)) * (starRingEnd ℂ) p).re, ?_⟩
        have h4 : ((y : ℂ) + -(x : ℂ)) * (starRingEnd ℂ) p =
            (((((y : ℂ) + -(x : ℂ)) * (starRingEnd ℂ) p).re : ℝ) : ℂ) :=
          Complex.ext (by simp) (by simpa using h)
        push_cast
        rw [← h4, hs₀]
        linear_combination (-(y : ℂ) + s₀ * p) * hpp)
  refine ⟨e, h1, h2.trans ?_, h3⟩
  change ((x : ℂ) + -(x : ℂ)) * (starRingEnd ℂ) p = 0
  rw [add_neg_cancel, zero_mul]

/-- If the marked points on a diameter of the closed unit disc are its two end points, the
points of the diameter that are not marked lie in the open unit disc. -/
theorem norm_lt_one_of_mem_diameter (hp : ‖p‖ = 1) {M : Set (closedBall (0 : ℂ) 1)}
    (hM : ∀ x : closedBall (0 : ℂ) 1, (∃ s : ℝ, (x : ℂ) = s * p) →
      (x ∈ M ↔ (x : ℂ) = p ∨ (x : ℂ) = -p)) {x : closedBall (0 : ℂ) 1}
    (hx : ∃ s : ℝ, (x : ℂ) = s * p) (hxM : x ∉ M) : ‖(x : ℂ)‖ < 1 := by
  refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 x.2) fun hn => ?_
  obtain ⟨s, hs⟩ := hx
  refine hxM ((hM x ⟨s, hs⟩).2 ?_)
  rw [norm_eq_abs_of_eq_mul hp hs] at hn
  rcases (abs_eq (zero_le_one' ℝ)).1 hn with h | h
  · left
    rw [hs, h, Complex.ofReal_one, one_mul]
  · right
    rw [hs, h]
    push_cast
    ring

/-- At its end point `p` on the unit circle, the diameter through `p` of the closed unit disc is
a ray in a half-plane chart: the ray from `0` through `i`. -/
theorem halfPlanarAt_diameter (hp : ‖p‖ = 1) {x : closedBall (0 : ℂ) 1} (hx : (x : ℂ) = p) :
    HalfPlanarAt {x : closedBall (0 : ℂ) 1 | ∃ s : ℝ, (x : ℂ) = s * p} x (star {I}) := by
  have hxn : ‖(x : ℂ)‖ = 1 := by rw [hx, hp]
  refine exists_halfPlane_chart_disk hxn isOpen_univ (Set.mem_univ _) fun y hy _ => ?_
  have h1 := I_mul_sub_div_add_mem_ray_iff hxn (mem_closedBall_zero_iff.1 y.2) hy
  change (∃ s : ℝ, (y : ℂ) = s * p) ↔ ∃ u ∈ ({I} : Finset ℂ), ∃ t : ℝ, 0 ≤ t ∧ _ = t * u
  simp only [Finset.mem_singleton, exists_eq_left]
  rw [h1, hx]

/-- A diameter of the closed unit disc whose two end points are marked, and which passes through
no other marked point, is a curve diagram: an arc between two marked points of the boundary. -/
theorem isCurveDiagram_diameter (hp : ‖p‖ = 1) {M : Set (closedBall (0 : ℂ) 1)}
    (hM : ∀ x : closedBall (0 : ℂ) 1, (∃ s : ℝ, (x : ℂ) = s * p) →
      (x ∈ M ↔ (x : ℂ) = p ∨ (x : ℂ) = -p)) :
    IsCurveDiagram M {x : closedBall (0 : ℂ) 1 | ∃ s : ℝ, (x : ℂ) = s * p} := by
  have hcpt : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hK : {x : closedBall (0 : ℂ) 1 | ∃ s : ℝ, (x : ℂ) = s * p} =
      {x : closedBall (0 : ℂ) 1 | ((x : ℂ) * (starRingEnd ℂ) p).im = 0} := by
    have hpp : p * (starRingEnd ℂ) p = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hp]
      simp
    ext x
    constructor
    · rintro ⟨s, hs⟩
      have h1 : (x : ℂ) * (starRingEnd ℂ) p = (s : ℂ) := by
        rw [hs]
        linear_combination (s : ℂ) * hpp
      change ((x : ℂ) * (starRingEnd ℂ) p).im = 0
      rw [h1, Complex.ofReal_im]
    · intro h
      refine ⟨((x : ℂ) * (starRingEnd ℂ) p).re, ?_⟩
      have h4 : (x : ℂ) * (starRingEnd ℂ) p = ((((x : ℂ) * (starRingEnd ℂ) p).re : ℝ) : ℂ) :=
        Complex.ext (by simp) (by simpa using h)
      rw [← h4]
      linear_combination (-(x : ℂ)) * hpp
  refine ⟨?_, fun x hx hxM => ?_, fun x hx hxM => ?_,
    ((Set.toFinite ({p, -p} : Set ℂ)).preimage Subtype.val_injective.injOn).subset
      fun x hx => (hM x hx.1).1 hx.2⟩
  · rw [hK]
    exact (isClosed_eq (by fun_prop) continuous_const).isCompact
  · exact Or.inl (planarAt_diameter hp hx (norm_lt_one_of_mem_diameter hp hM hx hxM))
  · refine ⟨{I}, Finset.singleton_nonempty _, by simp, Or.inr ⟨by simp, ?_⟩⟩
    rcases (hM x hx).1 hxM with h | h
    · exact halfPlanarAt_diameter hp h
    · rw [← diameter_neg]
      exact halfPlanarAt_diameter (by rw [norm_neg, hp]) h

/-- A diameter of the closed unit disc whose two end points are marked, and which passes through
no other marked point, is an irreducible diagram: a simple arc. -/
theorem isIrreducible_diameter (hp : ‖p‖ = 1) {M : Set (closedBall (0 : ℂ) 1)}
    (hM : ∀ x : closedBall (0 : ℂ) 1, (∃ s : ℝ, (x : ℂ) = s * p) →
      (x ∈ M ↔ (x : ℂ) = p ∨ (x : ℂ) = -p)) :
    IsIrreducible M {x : closedBall (0 : ℂ) 1 | ∃ s : ℝ, (x : ℂ) = s * p} := by
  have hφ : ContinuousOn (fun x : closedBall (0 : ℂ) 1 => ((x : ℂ) * (starRingEnd ℂ) p).re)
      {x : closedBall (0 : ℂ) 1 | ∃ s : ℝ, (x : ℂ) = s * p} := by
    have : Continuous fun x : closedBall (0 : ℂ) 1 => ((x : ℂ) * (starRingEnd ℂ) p).re := by
      fun_prop
    exact this.continuousOn
  have hinj : Set.InjOn (fun x : closedBall (0 : ℂ) 1 => ((x : ℂ) * (starRingEnd ℂ) p).re)
      {x : closedBall (0 : ℂ) 1 | ∃ s : ℝ, (x : ℂ) = s * p} := by
    rintro x ⟨s, hs⟩ y ⟨t, ht⟩ h
    change ((x : ℂ) * (starRingEnd ℂ) p).re = ((y : ℂ) * (starRingEnd ℂ) p).re at h
    rw [re_mul_conj_of_eq_mul hp hs, re_mul_conj_of_eq_mul hp ht] at h
    exact Subtype.ext (by rw [hs, ht, h])
  exact ⟨isCurveDiagram_diameter hp hM,
    fun x hx hxM => planarAt_diameter hp hx (norm_lt_one_of_mem_diameter hp hM hx hxM),
    fun K' => not_isLoopRemoval_of_injOn hφ hinj, fun K' q => not_isLoopRemoval_of_injOn hφ hinj,
    not_hasMonogon_of_injOn hφ hinj⟩

/-- A diameter of the closed unit disc without its two marked end points is connected: what
remains is the open segment between the end points. -/
theorem isConnected_diameter_diff (hp : ‖p‖ = 1) {M : Set (closedBall (0 : ℂ) 1)}
    (hM : ∀ x : closedBall (0 : ℂ) 1, (∃ s : ℝ, (x : ℂ) = s * p) →
      (x ∈ M ↔ (x : ℂ) = p ∨ (x : ℂ) = -p)) :
    IsConnected ({x : closedBall (0 : ℂ) 1 | ∃ s : ℝ, (x : ℂ) = s * p} \ M) := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp
  have himg : Subtype.val '' ({x : closedBall (0 : ℂ) 1 | ∃ s : ℝ, (x : ℂ) = s * p} \ M) =
      openSegment ℝ (-p) p := by
    ext z
    constructor
    · rintro ⟨x, ⟨⟨s, hs⟩, hxM⟩, rfl⟩
      have hlt := norm_lt_one_of_mem_diameter hp hM ⟨s, hs⟩ hxM
      rw [norm_eq_abs_of_eq_mul hp hs, abs_lt] at hlt
      refine ⟨(1 - s) / 2, (1 + s) / 2, by linarith, by linarith, by ring, ?_⟩
      rw [hs]
      simp only [Complex.real_smul]
      push_cast
      ring
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      have hz : a • -p + b • p = ((b - a : ℝ) : ℂ) * p := by
        simp only [Complex.real_smul]
        push_cast
        ring
      have hn : ‖a • -p + b • p‖ = |b - a| := norm_eq_abs_of_eq_mul hp hz
      have hlt : |b - a| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
      refine ⟨⟨a • -p + b • p, mem_closedBall_zero_iff.2 (by rw [hn]; exact hlt.le)⟩,
        ⟨⟨b - a, hz⟩, fun hzM => ?_⟩, rfl⟩
      have h1 := (hM _ ⟨b - a, hz⟩).1 hzM
      have h2 : ‖a • -p + b • p‖ = 1 := by
        rcases h1 with h | h
        · rw [show a • -p + b • p = p from h, hp]
        · rw [show a • -p + b • p = -p from h, norm_neg, hp]
      rw [hn] at h2
      exact absurd h2 (ne_of_lt hlt)
  refine ⟨?_, (Topology.IsInducing.subtypeVal.isPreconnected_image).1 ?_⟩
  · refine ⟨⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, by simp⟩, fun h0 => ?_⟩
    rcases (hM _ ⟨0, by simp⟩).1 h0 with h | h
    · exact hp0 h.symm
    · exact hp0 (neg_eq_zero.1 h.symm)
  · rw [himg]
    exact (convex_openSegment (-p) p).isPreconnected

/-- The diameter of the closed unit disc through `1` is the set of its real points. -/
theorem diameter_one :
    {x : closedBall (0 : ℂ) 1 | ∃ s : ℝ, (x : ℂ) = s * 1} =
      {x : closedBall (0 : ℂ) 1 | (x : ℂ).im = 0} := by
  ext x
  constructor
  · rintro ⟨s, hs⟩
    change (x : ℂ).im = 0
    rw [hs]
    simp
  · intro h
    exact ⟨(x : ℂ).re, by rw [mul_one]; exact Complex.ext (by simp) (by simpa using h)⟩

/-- The diameter of the closed unit disc through `i` is the set of its imaginary points. -/
theorem diameter_I :
    {x : closedBall (0 : ℂ) 1 | ∃ s : ℝ, (x : ℂ) = s * I} =
      {x : closedBall (0 : ℂ) 1 | (x : ℂ).re = 0} := by
  ext x
  constructor
  · rintro ⟨s, hs⟩
    change (x : ℂ).re = 0
    rw [hs]
    simp
  · intro h
    exact ⟨(x : ℂ).im, Complex.ext (by simpa using h) (by simp)⟩

end diameter

/-! ### Resolutions -/

section resolution

variable {S : Type*} [TopologicalSpace S] [T2Space S] {M K K₁ K₂ : Set S} {p : S}

namespace SkeinAlgebra

/-- The crossing relation (C) on a Hausdorff space: the class of a curve diagram is the sum of
the classes of its two resolutions at a crossing.  The resolutions need no hypothesis: they are
curve diagrams. -/
theorem mk_eq_add_of_isResolution_of_t2 (hK : IsCurveDiagram M K)
    (h : IsResolution M K p K₁ K₂) : mk M K = mk M K₁ + mk M K₂ :=
  mk_eq_add_of_isResolution hK (h.isCurveDiagram_left hK) (h.isCurveDiagram_right hK) h

/-- Removing a kink changes the sign: if one resolution `K₁` of the diagram `K` at a crossing is
the other resolution `K₂` together with a loop that bounds a disc without marked points and
disjoint from `K₂`, then `⟨K⟩ = -⟨K₂⟩`. -/
theorem mk_eq_neg_of_kink (hK : IsCurveDiagram M K) (h : IsResolution M K p K₁ K₂)
    (hl : IsLoopRemoval M K₁ K₂ ∅) : mk M K = -mk M K₂ := by
  rw [mk_eq_add_of_isResolution_of_t2 hK h, mk_eq_neg_two_mul_of_isLoopRemoval
    (h.isCurveDiagram_left hK) (h.isCurveDiagram_right hK) hl]
  ring

end SkeinAlgebra

end resolution

/-! ### The two diameters of the closed unit disc on the axes: the Ptolemy relation -/

section crossedDiameters

open Complex

variable {M : Set (closedBall (0 : ℂ) 1)}

/-- The two diameters of the closed unit disc on the axes meet transversally, at the centre, if
all marked points lie on the unit circle. -/
theorem transverse_disc_diameters (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1) :
    Transverse M {x : closedBall (0 : ℂ) 1 | (x : ℂ).im = 0}
      {x : closedBall (0 : ℂ) 1 | (x : ℂ).re = 0} := by
  have h0 : ∀ p : closedBall (0 : ℂ) 1, p ∈ {x : closedBall (0 : ℂ) 1 | (x : ℂ).im = 0} ∩
      {x : closedBall (0 : ℂ) 1 | (x : ℂ).re = 0} → (p : ℂ) = 0 :=
    fun p hp => Complex.ext hp.2 hp.1
  refine ⟨fun p hp _ => ?_, fun p hp hpM => ?_⟩
  · have hp0 := h0 p hp
    refine ⟨subtypeChart (closedBall (0 : ℂ) 1) isOpen_ball ball_subset_closedBall p, ?_, hp0,
      ?_, ?_⟩
    · change (p : ℂ) ∈ ball (0 : ℂ) 1
      rw [hp0]
      exact mem_ball_self one_pos
    · rw [image_inter_source_eq_iff]
      exact fun x _ => Iff.rfl
    · rw [image_inter_source_eq_iff]
      exact fun x _ => Iff.rfl
  · have h1 := hM p hpM
    rw [h0 p hp, norm_zero] at h1
    exact absurd h1 zero_ne_one

/-- The marked points on a diameter of the closed unit disc on an axis are its two end points,
if all marked points lie on the unit circle and the four end points of the two diameters on the
axes are marked. -/
theorem mem_marked_iff_of_mem_diameter (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1)
    (h4 : ∀ x : closedBall (0 : ℂ) 1, (x : ℂ) ∈ cross → ‖(x : ℂ)‖ = 1 → x ∈ M) {p : ℂ}
    (hp : ‖p‖ = 1) (hpc : p ∈ cross) (x : closedBall (0 : ℂ) 1)
    (hx : ∃ s : ℝ, (x : ℂ) = s * p) : x ∈ M ↔ (x : ℂ) = p ∨ (x : ℂ) = -p := by
  have hpc' : p.re = 0 ∨ p.im = 0 := hpc
  constructor
  · intro hxM
    obtain ⟨s, hs⟩ := hx
    have h1 : |s| = 1 := by rw [← norm_eq_abs_of_eq_mul hp hs, hM x hxM]
    rcases (abs_eq (zero_le_one' ℝ)).1 h1 with h | h
    · left
      rw [hs, h, Complex.ofReal_one, one_mul]
    · right
      rw [hs, h]
      push_cast
      ring
  · rintro (h | h)
    · exact h4 x (by rw [h]; exact hpc) (by rw [h, hp])
    · refine h4 x ?_ (by rw [h, norm_neg, hp])
      rw [h]
      change (-p).re = 0 ∨ (-p).im = 0
      simpa using hpc'

/-- The crossing relation for the two diameters of the closed unit disc on the axes: the product
of their classes is the sum of the classes of the two resolutions of their union at the
centre. -/
theorem SkeinAlgebra.mk_disc_diameters_mul (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1)
    (h4 : ∀ x : closedBall (0 : ℂ) 1, (x : ℂ) ∈ cross → ‖(x : ℂ)‖ = 1 → x ∈ M) :
    SkeinAlgebra.mk M {x : closedBall (0 : ℂ) 1 | (x : ℂ).im = 0} *
        SkeinAlgebra.mk M {x : closedBall (0 : ℂ) 1 | (x : ℂ).re = 0} =
      SkeinAlgebra.mk M {x : closedBall (0 : ℂ) 1 | 2 * (x : ℂ) ∈ smoothing 1} +
        SkeinAlgebra.mk M {x : closedBall (0 : ℂ) 1 | 2 * (x : ℂ) ∈ smoothing (-1)} := by
  have hK := isCurveDiagram_disc_cross hM h4
  have hu : {x : closedBall (0 : ℂ) 1 | (x : ℂ).im = 0} ∪
      {x : closedBall (0 : ℂ) 1 | (x : ℂ).re = 0} =
        {x : closedBall (0 : ℂ) 1 | (x : ℂ) ∈ cross} := by
    ext x
    exact or_comm
  have h1 : IsCurveDiagram M {x : closedBall (0 : ℂ) 1 | (x : ℂ).im = 0} := by
    rw [← diameter_one]
    exact isCurveDiagram_diameter (by simp)
      (mem_marked_iff_of_mem_diameter hM h4 (by simp) (Or.inr (by simp)))
  have h2 : IsCurveDiagram M {x : closedBall (0 : ℂ) 1 | (x : ℂ).re = 0} := by
    rw [← diameter_I]
    exact isCurveDiagram_diameter (by simp)
      (mem_marked_iff_of_mem_diameter hM h4 (by simp) (Or.inl (by simp)))
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  rw [← SkeinAlgebra.mk_union_of_transverse h1 h2 (by rw [hu]; exact hK)
    (transverse_disc_diameters hM), hu]
  exact SkeinAlgebra.mk_eq_add_of_isResolution_of_t2 hK
    (isResolution_disc_cross hM (p := ⟨0, h0⟩) rfl)

/-- A curve diagram that is the union of two disjoint closed sets: both sets are curve diagrams,
and the class of the diagram is the product of their classes. -/
theorem SkeinAlgebra.mk_eq_mul_of_disjoint {S : Type*} [TopologicalSpace S] {M K A B : Set S}
    (hK : IsCurveDiagram M K) (hAB : K = A ∪ B) (hA : IsClosed A) (hB : IsClosed B)
    (hd : Disjoint A B) :
    IsCurveDiagram M A ∧ IsCurveDiagram M B ∧
      SkeinAlgebra.mk M K = SkeinAlgebra.mk M A * SkeinAlgebra.mk M B := by
  have hA' : K ∩ Bᶜ = A := by
    rw [hAB, Set.union_inter_distrib_right, Set.inter_compl_self, Set.union_empty]
    exact Set.inter_eq_left.2 (Set.disjoint_left.1 hd)
  have hB' : K ∩ Aᶜ = B := by
    rw [hAB, Set.union_inter_distrib_right, Set.inter_compl_self, Set.empty_union]
    exact Set.inter_eq_left.2 (Set.disjoint_right.1 hd)
  have h1 : IsCurveDiagram M A := by
    rw [← hA']
    refine hK.inter_of_isOpen hB.isOpen_compl ?_
    rw [hA']
    exact hK.isCompact.of_isClosed_subset hA (hAB ▸ Set.subset_union_left)
  have h2 : IsCurveDiagram M B := by
    rw [← hB']
    refine hK.inter_of_isOpen hA.isOpen_compl ?_
    rw [hB']
    exact hK.isCompact.of_isClosed_subset hB (hAB ▸ Set.subset_union_right)
  refine ⟨h1, h2, ?_⟩
  have htr : Transverse M A B :=
    ⟨fun p hp _ => absurd hp.2 (Set.disjoint_left.1 hd hp.1),
      fun p hp _ => absurd hp.2 (Set.disjoint_left.1 hd hp.1)⟩
  rw [hAB]
  exact SkeinAlgebra.mk_union_of_transverse h1 h2 (hAB ▸ hK) htr

/-- **The Ptolemy relation** in the closed unit disc with marked points on the unit circle,
among them `1`, `i`, `-1` and `-i`: the product of the classes of the two diameters on the axes
is the sum of two products of classes of broken lines that join neighbouring marked points,
`1` to `i` and `-1` to `-i` in the first product, `1` to `-i` and `-1` to `i` in the second. -/
theorem SkeinAlgebra.mk_disc_diameters_mul_eq (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1)
    (h4 : ∀ x : closedBall (0 : ℂ) 1,
      (x : ℂ) = 1 ∨ (x : ℂ) = I ∨ (x : ℂ) = -1 ∨ (x : ℂ) = -I → x ∈ M) :
    SkeinAlgebra.mk M {x : closedBall (0 : ℂ) 1 | (x : ℂ).im = 0} *
        SkeinAlgebra.mk M {x : closedBall (0 : ℂ) 1 | (x : ℂ).re = 0} =
      SkeinAlgebra.mk M {x : closedBall (0 : ℂ) 1 | (x : ℂ) ∈
          segment ℝ (1 : ℂ) (1 / 2) ∪ segment ℝ (1 / 2) (I / 2) ∪ segment ℝ (I / 2) I} *
        SkeinAlgebra.mk M {x : closedBall (0 : ℂ) 1 | (x : ℂ) ∈
          segment ℝ (-1 : ℂ) (-1 / 2) ∪ segment ℝ (-1 / 2) (-I / 2) ∪ segment ℝ (-I / 2) (-I)} +
      SkeinAlgebra.mk M {x : closedBall (0 : ℂ) 1 | (x : ℂ) ∈
          segment ℝ (1 : ℂ) (1 / 2) ∪ segment ℝ (1 / 2) (-I / 2) ∪ segment ℝ (-I / 2) (-I)} *
        SkeinAlgebra.mk M {x : closedBall (0 : ℂ) 1 | (x : ℂ) ∈
          segment ℝ (-1 : ℂ) (-1 / 2) ∪ segment ℝ (-1 / 2) (I / 2) ∪ segment ℝ (I / 2) I} := by
  have h4' : ∀ x : closedBall (0 : ℂ) 1, (x : ℂ) ∈ cross → ‖(x : ℂ)‖ = 1 → x ∈ M :=
    fun x hx hn => h4 x (eq_of_mem_cross_of_norm_eq_one hx hn)
  have hK := isCurveDiagram_disc_cross hM h4'
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hres := isResolution_disc_cross hM (p := ⟨0, h0⟩) rfl
  have hcl : ∀ a b c d e f : ℂ, IsClosed {x : closedBall (0 : ℂ) 1 | (x : ℂ) ∈
      segment ℝ a b ∪ segment ℝ c d ∪ segment ℝ e f} := fun a b c d e f =>
    (((isClosed_segment_complex a b).union (isClosed_segment_complex c d)).union
      (isClosed_segment_complex e f)).preimage continuous_subtype_val
  -- the two resolutions split into two broken lines each
  have p1 := fun z : ℂ =>
    half_le_of_mem_brokenLine (σ := 1) (τ := 1) (by norm_num) (by norm_num) (z := z)
  have p2 := fun z : ℂ =>
    half_le_of_mem_brokenLine (σ := -1) (τ := -1) (by norm_num) (by norm_num) (z := z)
  have p3 := fun z : ℂ =>
    half_le_of_mem_brokenLine (σ := 1) (τ := -1) (by norm_num) (by norm_num) (z := z)
  have p4 := fun z : ℂ =>
    half_le_of_mem_brokenLine (σ := -1) (τ := 1) (by norm_num) (by norm_num) (z := z)
  simp only [Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_mul] at p1 p2 p3 p4
  have hsplit₁ := SkeinAlgebra.mk_eq_mul_of_disjoint (hres.isCurveDiagram_left hK)
    (A := {x : closedBall (0 : ℂ) 1 | (x : ℂ) ∈
      segment ℝ (1 : ℂ) (1 / 2) ∪ segment ℝ (1 / 2) (I / 2) ∪ segment ℝ (I / 2) I})
    (B := {x : closedBall (0 : ℂ) 1 | (x : ℂ) ∈
      segment ℝ (-1 : ℂ) (-1 / 2) ∪ segment ℝ (-1 / 2) (-I / 2) ∪ segment ℝ (-I / 2) (-I)})
    (Set.ext fun x => two_mul_mem_smoothing_one_iff (mem_closedBall_zero_iff.1 x.2))
    (hcl _ _ _ _ _ _) (hcl _ _ _ _ _ _)
    (Set.disjoint_left.2 fun x hx hx' => by
      have h1 := p1 _ hx
      have h2 := p2 _ hx'
      linarith)
  have hsplit₂ := SkeinAlgebra.mk_eq_mul_of_disjoint (hres.isCurveDiagram_right hK)
    (A := {x : closedBall (0 : ℂ) 1 | (x : ℂ) ∈
      segment ℝ (1 : ℂ) (1 / 2) ∪ segment ℝ (1 / 2) (-I / 2) ∪ segment ℝ (-I / 2) (-I)})
    (B := {x : closedBall (0 : ℂ) 1 | (x : ℂ) ∈
      segment ℝ (-1 : ℂ) (-1 / 2) ∪ segment ℝ (-1 / 2) (I / 2) ∪ segment ℝ (I / 2) I})
    (Set.ext fun x => two_mul_mem_smoothing_neg_one_iff (mem_closedBall_zero_iff.1 x.2))
    (hcl _ _ _ _ _ _) (hcl _ _ _ _ _ _)
    (Set.disjoint_left.2 fun x hx hx' => by
      have h1 := p3 _ hx
      have h2 := p4 _ hx'
      linarith)
  rw [SkeinAlgebra.mk_disc_diameters_mul hM h4', hsplit₁.2.2, hsplit₂.2.2]

/-- Whether a set looks like `A` near `p` depends only on the set in an open neighbourhood of
`p`. -/
private theorem planarAt_of_inter_eq {S : Type*} [TopologicalSpace S] {K K' U : Set S} {p : S}
    {A : Set ℂ} (hK : PlanarAt K p A) (hU : IsOpen U) (hp : p ∈ U) (h : K ∩ U = K' ∩ U) :
    PlanarAt K' p A := by
  obtain ⟨e, hpe, hp0, hKe⟩ := hK
  rw [image_inter_source_eq_iff] at hKe
  refine ⟨e.restrOpen U hU, ⟨hpe, hp⟩, hp0, ?_⟩
  rw [image_inter_source_eq_iff]
  rintro x ⟨hx, hxU⟩
  have h1 : x ∈ K' ↔ x ∈ K := by
    have h2 : x ∈ K ∩ U ↔ x ∈ K' ∩ U := by rw [h]
    exact ⟨fun hx' => (h2.2 ⟨hx', hxU⟩).1, fun hx' => (h2.1 ⟨hx', hxU⟩).1⟩
  exact h1.trans (hKe x hx)

/-- A closed piece `A` of a curve diagram `K`, disjoint from the closed rest `B` of `K`, is an
irreducible diagram if `K` is a line in a chart at each point of `A` that is not marked and some
continuous real function is injective on `A`: then `A` is a simple arc. -/
theorem isIrreducible_of_disjoint_of_injOn {S : Type*} [TopologicalSpace S] {M K A B : Set S}
    (hK : IsCurveDiagram M K) (hAB : K = A ∪ B) (hA : IsClosed A) (hB : IsClosed B)
    (hd : Disjoint A B) (hline : ∀ p ∈ A, p ∉ M → PlanarAt K p {z | z.im = 0})
    {φ : S → ℝ} (hφ : ContinuousOn φ A) (hinj : Set.InjOn φ A) : IsIrreducible M A := by
  have hA' : K ∩ Bᶜ = A ∩ Bᶜ := by
    rw [hAB, Set.union_inter_distrib_right, Set.inter_compl_self, Set.union_empty]
  refine ⟨(SkeinAlgebra.mk_eq_mul_of_disjoint hK hAB hA hB hd).1, fun p hp hpM => ?_,
    fun K' => not_isLoopRemoval_of_injOn hφ hinj, fun K' q => not_isLoopRemoval_of_injOn hφ hinj,
    not_hasMonogon_of_injOn hφ hinj⟩
  exact planarAt_of_inter_eq (hline p hp hpM) hB.isOpen_compl (Set.disjoint_left.1 hd hp) hA'

/-- A point of the unit circle whose double lies on a smoothing of the cross lies on the
cross. -/
theorem mem_cross_of_two_mul_mem_smoothing {ε : ℝ} {z : ℂ} (hn : ‖z‖ = 1)
    (hz : 2 * z ∈ smoothing ε) : z ∈ cross := by
  have h2 : 2 ≤ |(2 * z).re| + |(2 * z).im| := by
    have h3 := Complex.norm_le_abs_re_add_abs_im (2 * z)
    rw [norm_mul, hn, Complex.norm_two] at h3
    linarith
  rcases hz with ⟨-, h⟩ | ⟨h, -⟩
  · change (2 * z).re = 0 ∨ (2 * z).im = 0 at h
    change z.re = 0 ∨ z.im = 0
    simpa using h
  · linarith

/-- A broken line that is one of the two pieces of a half-size smoothing of the cross in the
closed unit disc is an irreducible diagram, if `1`, `i`, `-1` and `-i` are marked and the
smoothing is a curve diagram. -/
theorem isIrreducible_disc_brokenLine_of_smoothing
    (h4 : ∀ x : closedBall (0 : ℂ) 1,
      (x : ℂ) = 1 ∨ (x : ℂ) = I ∨ (x : ℂ) = -1 ∨ (x : ℂ) = -I → x ∈ M)
    {ε : ℝ} (hε : ε ≠ 0)
    (hKd : IsCurveDiagram M {x : closedBall (0 : ℂ) 1 | 2 * (x : ℂ) ∈ smoothing ε})
    {σ τ : ℝ} (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1) {B : Set ℂ} (hB : IsClosed B)
    (hBd : ∀ z ∈ B, σ * z.re + τ * z.im < 1 / 2)
    (hsplit : ∀ z : ℂ, ‖z‖ ≤ 1 → (2 * z ∈ smoothing ε ↔
      z ∈ segment ℝ (σ : ℂ) ((σ : ℂ) / 2) ∪ segment ℝ ((σ : ℂ) / 2) ((τ : ℂ) * I / 2) ∪
        segment ℝ ((τ : ℂ) * I / 2) ((τ : ℂ) * I) ∨ z ∈ B)) :
    IsIrreducible M {x : closedBall (0 : ℂ) 1 | (x : ℂ) ∈
      segment ℝ (σ : ℂ) ((σ : ℂ) / 2) ∪ segment ℝ ((σ : ℂ) / 2) ((τ : ℂ) * I / 2) ∪
        segment ℝ ((τ : ℂ) * I / 2) ((τ : ℂ) * I)} := by
  have hAB : {x : closedBall (0 : ℂ) 1 | 2 * (x : ℂ) ∈ smoothing ε} =
      {x : closedBall (0 : ℂ) 1 | (x : ℂ) ∈
        segment ℝ (σ : ℂ) ((σ : ℂ) / 2) ∪ segment ℝ ((σ : ℂ) / 2) ((τ : ℂ) * I / 2) ∪
          segment ℝ ((τ : ℂ) * I / 2) ((τ : ℂ) * I)} ∪ {x : closedBall (0 : ℂ) 1 | (x : ℂ) ∈ B} :=
    Set.ext fun x => hsplit x (mem_closedBall_zero_iff.1 x.2)
  have hAc : IsClosed {x : closedBall (0 : ℂ) 1 | (x : ℂ) ∈
      segment ℝ (σ : ℂ) ((σ : ℂ) / 2) ∪ segment ℝ ((σ : ℂ) / 2) ((τ : ℂ) * I / 2) ∪
        segment ℝ ((τ : ℂ) * I / 2) ((τ : ℂ) * I)} :=
    (((isClosed_segment_complex _ _).union (isClosed_segment_complex _ _)).union
      (isClosed_segment_complex _ _)).preimage continuous_subtype_val
  have hBc : IsClosed {x : closedBall (0 : ℂ) 1 | (x : ℂ) ∈ B} :=
    hB.preimage continuous_subtype_val
  refine isIrreducible_of_disjoint_of_injOn hKd hAB hAc hBc
    (Set.disjoint_left.2 fun x hx hx' => ?_) (fun x hx hxM => ?_)
    (φ := fun x => σ * (x : ℂ).re - τ * (x : ℂ).im) (Continuous.continuousOn (by fun_prop))
    fun x hx y hy h => Subtype.ext (injOn_brokenLine hσ hτ hx hy h)
  · have h1 := half_le_of_mem_brokenLine hσ hτ hx
    have h2 := hBd _ hx'
    linarith
  · have hxK : 2 * (x : ℂ) ∈ smoothing ε :=
      (hsplit x (mem_closedBall_zero_iff.1 x.2)).2 (Or.inl hx)
    refine planarAt_disc_smoothing_line hε hxK
      (lt_of_le_of_ne (mem_closedBall_zero_iff.1 x.2) fun hn => hxM ?_)
    exact h4 x (eq_of_mem_cross_of_norm_eq_one (mem_cross_of_two_mul_mem_smoothing hn hxK) hn)

/-- In the closed unit disc with marked points on the unit circle, among them `1`, `i`, `-1` and
`-i`, the broken line from the real sign `σ` through `σ / 2` and `τ i / 2` to `τ i` is an
irreducible diagram: a simple arc between two neighbouring ones of the four marked points. -/
theorem isIrreducible_disc_brokenLine (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1)
    (h4 : ∀ x : closedBall (0 : ℂ) 1,
      (x : ℂ) = 1 ∨ (x : ℂ) = I ∨ (x : ℂ) = -1 ∨ (x : ℂ) = -I → x ∈ M)
    {σ τ : ℝ} (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1) :
    IsIrreducible M {x : closedBall (0 : ℂ) 1 | (x : ℂ) ∈
      segment ℝ (σ : ℂ) ((σ : ℂ) / 2) ∪ segment ℝ ((σ : ℂ) / 2) ((τ : ℂ) * I / 2) ∪
        segment ℝ ((τ : ℂ) * I / 2) ((τ : ℂ) * I)} := by
  have h4' : ∀ x : closedBall (0 : ℂ) 1, (x : ℂ) ∈ cross → ‖(x : ℂ)‖ = 1 → x ∈ M :=
    fun x hx hn => h4 x (eq_of_mem_cross_of_norm_eq_one hx hn)
  have hK := isCurveDiagram_disc_cross hM h4'
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hres := isResolution_disc_cross hM (p := ⟨0, h0⟩) rfl
  have hK1 := hres.isCurveDiagram_left hK
  have hK2 := hres.isCurveDiagram_right hK
  have hB : IsClosed (segment ℝ ((-σ : ℝ) : ℂ) (((-σ : ℝ) : ℂ) / 2) ∪
      segment ℝ (((-σ : ℝ) : ℂ) / 2) (((-τ : ℝ) : ℂ) * I / 2) ∪
        segment ℝ (((-τ : ℝ) : ℂ) * I / 2) (((-τ : ℝ) : ℂ) * I)) :=
    ((isClosed_segment_complex _ _).union (isClosed_segment_complex _ _)).union
      (isClosed_segment_complex _ _)
  have hBd : ∀ z ∈ segment ℝ ((-σ : ℝ) : ℂ) (((-σ : ℝ) : ℂ) / 2) ∪
      segment ℝ (((-σ : ℝ) : ℂ) / 2) (((-τ : ℝ) : ℂ) * I / 2) ∪
        segment ℝ (((-τ : ℝ) : ℂ) * I / 2) (((-τ : ℝ) : ℂ) * I),
      σ * z.re + τ * z.im < 1 / 2 := by
    intro z hz
    have h1 := half_le_of_mem_brokenLine (σ := -σ) (τ := -τ) (by rw [neg_sq]; exact hσ)
      (by rw [neg_sq]; exact hτ) hz
    linarith
  have hσ' : σ = 1 ∨ σ = -1 := sq_eq_one_iff.1 hσ
  have hτ' : τ = 1 ∨ τ = -1 := sq_eq_one_iff.1 hτ
  rcases hσ' with rfl | rfl <;> rcases hτ' with rfl | rfl
  · refine isIrreducible_disc_brokenLine_of_smoothing h4 one_ne_zero hK1 hσ hτ hB hBd ?_
    intro z hz
    simpa only [Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_mul, neg_neg] using
      two_mul_mem_smoothing_one_iff hz
  · refine isIrreducible_disc_brokenLine_of_smoothing h4 (neg_ne_zero.2 one_ne_zero) hK2 hσ hτ
      hB hBd ?_
    intro z hz
    simpa only [Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_mul, neg_neg] using
      two_mul_mem_smoothing_neg_one_iff hz
  · refine isIrreducible_disc_brokenLine_of_smoothing h4 (neg_ne_zero.2 one_ne_zero) hK2 hσ hτ
      hB hBd ?_
    intro z hz
    simpa only [Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_mul, neg_neg] using
      (two_mul_mem_smoothing_neg_one_iff hz).trans or_comm
  · refine isIrreducible_disc_brokenLine_of_smoothing h4 one_ne_zero hK1 hσ hτ hB hBd ?_
    intro z hz
    simpa only [Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_mul, neg_neg] using
      (two_mul_mem_smoothing_one_iff hz).trans or_comm

end crossedDiameters

/-! ### The disc between two graphs -/

section graphRegion

open Set

/-- The closed unit disc of the plane is a closed disc whose boundary circle is the unit
circle. -/
theorem isDisk_closedBall : IsDisk (closedBall (0 : ℂ) 1) (sphere (0 : ℂ) 1) := by
  refine ⟨Subtype.val, Topology.IsEmbedding.subtypeVal, Subtype.range_coe, ?_⟩
  ext z
  simp only [mem_image, mem_ofPred_eq, Subtype.exists, mem_closedBall, dist_zero_right,
    exists_and_left, exists_prop, exists_eq_right_right, mem_sphere_iff_norm, sub_zero]
  exact ⟨fun h => h.1, fun h => ⟨h, h.le⟩⟩

/-- The region between the graphs of `-m` and `m` over an interval, for a continuous positive
function `m`, is a closed disc, bounded by the two graphs and the vertical segments between
their end points. -/
theorem isDisk_graphRegion {m : ℝ → ℝ} (hm : Continuous m) (hpos : ∀ x, 0 < m x) {a b : ℝ}
    (hab : a < b) : IsDisk (graphRegion a b m) (graphCurve a b m) := by
  obtain ⟨g, hg1, hg2⟩ := exists_homeomorph_image_closedBall_eq_rect hab
    (by norm_num : (-1 : ℝ) < 1)
  have h1 := (isDisk_closedBall.image g).image (fibreScaleHomeomorph m hm hpos)
  rw [hg1, hg2] at h1
  rw [← image_fibreScale_rect (fun x => (hpos x).le), ←
    image_fibreScale_frontier_rect (fun x => (hpos x).le) hab.le]
  exact h1

end graphRegion

end MarkedSurface
