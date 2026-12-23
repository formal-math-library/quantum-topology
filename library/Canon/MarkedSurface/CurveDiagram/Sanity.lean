/-
Tests for curve diagrams, ambient isotopy, crossings and resolutions.
-/
import Canon.MarkedSurface.CurveDiagram
import Canon.Knot.Ambient
import Canon.Skein.AmbientIsotopyB
import Canon.Lemmas.MarkedSurface.SphereDiagrams
import Canon.Lemmas.MarkedSurface.StarRigidity
import Canon.Lemmas.MarkedSurface.Isotopy
import Canon.Lemmas.MarkedSurface.RoundCircle
import Canon.Lemmas.MarkedSurface.ResolutionCharts
import Canon.Lemmas.MarkedSurface.ClopenParts
import Canon.Lemmas.MarkedSurface.ResolutionChartChange
import Canon.Lemmas.MarkedSurface.SimpleCurves
import Canon.Lemmas.Topology.OpenArcFinite
import Canon.Lemmas.Topology.OpenArcEnds
import Mathlib.Topology.Separation.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Tests for curve diagrams on marked surfaces

The examples live on the plane `ℂ` and on the sphere `OnePoint ℂ`, where a subset of the form
`A ∪ {∞}` is written `(↑) '' A ∪ {∞}`.
-/

namespace MarkedSurface

open Topology OnePoint

/-! ### Local models -/

/-- The star with the single direction `1` is the closed positive real half-line. -/
theorem star_singleton_one : star {1} = {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} :=
  Set.ext fun _ => mem_star_singleton_one

/-- The star with the single direction `i` is the closed upper imaginary half-line. -/
theorem star_singleton_I : star {Complex.I} = {z : ℂ | z.re = 0 ∧ 0 ≤ z.im} :=
  Set.ext fun _ => mem_star_singleton_I

/-- The star with the two directions `1` and `-1` is the real line. -/
theorem star_pair : star {1, -1} = {z : ℂ | z.im = 0} :=
  star_pair_eq_line

/-- The star with the four directions `1`, `i`, `-1`, `-i` is the cross. -/
theorem star_four : star {1, Complex.I, -1, -Complex.I} = cross :=
  cross_eq_rays.symm

/-- The star without directions is empty, and every other star contains the origin. -/
theorem star_empty_and_zero_mem :
    star ∅ = ∅ ∧ ∀ dirs : Finset ℂ, dirs.Nonempty → (0 : ℂ) ∈ star dirs := by
  refine ⟨?_, fun dirs ⟨u, hu⟩ => ⟨u, hu, 0, le_refl _, by simp⟩⟩
  ext z
  simp [star]

/-- A smoothing of the cross does not pass through the origin. -/
theorem zero_notMem_smoothing (ε : ℝ) : (0 : ℂ) ∉ smoothing ε := by
  rintro (⟨h, -⟩ | ⟨h, -⟩) <;> norm_num at h

/-- Outside the open square, both smoothings are the cross. -/
theorem mem_smoothing_iff_of_one_lt {ε : ℝ} {z : ℂ} (hz : 1 < |z.re| + |z.im|) :
    z ∈ smoothing ε ↔ z ∈ cross :=
  ⟨fun h => h.elim (fun h => h.2) fun h => absurd h.1 (ne_of_gt hz),
    fun h => Or.inl ⟨hz.le, h⟩⟩

/-- The smoothing with sign `1` contains the side of the square from `1` to `i`, and the
smoothing with sign `-1` meets that side only in its end points. -/
theorem segment_mem_smoothing {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ((1 - t : ℝ) + (t : ℝ) * Complex.I : ℂ) ∈ smoothing 1 ∧
      (((1 - t : ℝ) + (t : ℝ) * Complex.I : ℂ) ∈ smoothing (-1) ↔ t = 0 ∨ t = 1) := by
  have hre : ((1 - t : ℝ) + (t : ℝ) * Complex.I : ℂ).re = 1 - t := by simp
  have him : ((1 - t : ℝ) + (t : ℝ) * Complex.I : ℂ).im = t := by simp
  have habs : |1 - t| + |t| = 1 := by
    rw [abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonneg h0]
    ring
  constructor
  · refine Or.inr ⟨by rw [hre, him, habs], ?_⟩
    rw [hre, him, one_mul]
    exact mul_nonneg (sub_nonneg.2 h1) h0
  · constructor
    · rintro (⟨-, h | h⟩ | ⟨-, h⟩)
      · rw [hre] at h
        exact Or.inr (by linarith)
      · rw [him] at h
        exact Or.inl h
      · rw [hre, him] at h
        have h' : (1 - t) * t ≤ 0 := by linarith
        rcases mul_nonpos_iff.1 h' with ⟨-, h2⟩ | ⟨h2, -⟩
        · exact Or.inl (le_antisymm h2 h0)
        · exact Or.inr (by linarith)
    · rintro (rfl | rfl)
      · exact Or.inl ⟨by rw [hre, him, habs], Or.inr (by simp)⟩
      · exact Or.inl ⟨by rw [hre, him, habs], Or.inl (by simp)⟩

/-- The quarter turn `z ↦ i z` exchanges the two smoothings of the cross. -/
theorem I_mul_mem_smoothing {ε : ℝ} {z : ℂ} : Complex.I * z ∈ smoothing ε ↔ z ∈ smoothing (-ε) := by
  have hre : (Complex.I * z).re = -z.im := by simp
  have him : (Complex.I * z).im = z.re := by simp
  unfold smoothing cross
  simp only [Set.mem_ofPred_eq, hre, him, abs_neg, neg_eq_zero]
  rw [add_comm |z.im| |z.re|, or_comm (a := z.im = 0)]
  have h : ε * (-z.im * z.re) = -ε * (z.re * z.im) := by ring
  rw [h]

/-! ### Curve diagrams -/

/-- The empty set is a curve diagram, whatever the marked points. -/
theorem isCurveDiagram_empty_test {S : Type*} [TopologicalSpace S] (M : Set S) :
    IsCurveDiagram M (∅ : Set S) :=
  ⟨isCompact_empty, fun _ hp => hp.elim, fun _ hp => hp.elim, by simp⟩

/-- A great circle of the sphere, the real line with `∞`, is a curve diagram without marked
points: a simple loop. -/
theorem isCurveDiagram_sphere_line :
    IsCurveDiagram (∅ : Set (OnePoint ℂ)) ((↑) '' {z : ℂ | z.im = 0} ∪ {∞}) :=
  isCurveDiagram_realCircle fun p _ => Set.notMem_empty p

/-- The same great circle is a curve diagram when `0` is marked: a loop based at the marked
point, two strands of which end there. -/
theorem isCurveDiagram_sphere_line_marked :
    IsCurveDiagram ({((0 : ℂ) : OnePoint ℂ)} : Set (OnePoint ℂ))
      ((↑) '' {z : ℂ | z.im = 0} ∪ {∞}) :=
  isCurveDiagram_realCircle_marked_zero

/-- On the sphere with the two marked points `0` and `∞`, the closed positive real half-line
with `∞` is a curve diagram: an arc from one marked point to the other. -/
theorem isCurveDiagram_sphere_ray :
    IsCurveDiagram ({((0 : ℂ) : OnePoint ℂ), ∞} : Set (OnePoint ℂ))
      ((↑) '' {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} ∪ {∞}) :=
  isCurveDiagram_ray

/-- The same arc is not a curve diagram when only `∞` is marked: an arc must end at marked
points, and at the unmarked point `0` a single strand ends. -/
theorem not_isCurveDiagram_sphere_ray :
    ¬ IsCurveDiagram ({∞} : Set (OnePoint ℂ))
      ((↑) '' {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} ∪ {∞}) := by
  intro h
  have h0 : ((0 : ℂ) : OnePoint ℂ) ∈
      ((↑) '' {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} ∪ {∞} : Set (OnePoint ℂ)) :=
    coe_mem_image_coe_union_infty.2 ⟨rfl, le_refl _⟩
  obtain ⟨e₂, h₂, h₂0, h₂K⟩ := planarAt_ray_zero
  have hcard1 : ({1} : Finset ℂ).card = 1 := Finset.card_singleton 1
  rcases h.unmarked _ h0 (OnePoint.coe_ne_infty 0) with ⟨e₁, h₁, h₁0, h₁K⟩ | ⟨e₁, h₁, h₁0, h₁K⟩
  · have := card_eq_two_of_line (D := {1}) (by simp) e₁ e₂ h₁ h₁0 h₁K h₂ h₂0 h₂K
    omega
  · have h₁K' : e₁ '' (((↑) '' {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} ∪ {∞} : Set (OnePoint ℂ)) ∩
        e₁.source) = {z : ℂ | z.re = 0 ∨ z.im = 0} ∩ e₁.target := h₁K
    rw [cross_eq_rays] at h₁K'
    have := card_eq_of_charts (D := {1, Complex.I, -1, -Complex.I}) (D' := {1}) (by simp)
      (by simp) e₁ e₂ h₁ h₁0 h₁K' h₂ h₂0 h₂K
    have h4 : ({1, Complex.I, -1, -Complex.I} : Finset ℂ).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair] <;>
        norm_num [Complex.ext_iff]
    omega

/-- A diagram contains only finitely many marked points: the real great circle of the sphere is
not a curve diagram when all of its points are marked.  It is compact, and at each of its points
two strands end, rays in opposite directions in a planar chart; but it would consist of
infinitely many arcs. -/
theorem not_isCurveDiagram_sphere_line_all_marked :
    ¬ IsCurveDiagram ((↑) '' {z : ℂ | z.im = 0} ∪ {∞} : Set (OnePoint ℂ))
        ((↑) '' {z : ℂ | z.im = 0} ∪ {∞}) ∧
      IsCompact ((↑) '' {z : ℂ | z.im = 0} ∪ {∞} : Set (OnePoint ℂ)) ∧
      ∀ p ∈ ((↑) '' {z : ℂ | z.im = 0} ∪ {∞} : Set (OnePoint ℂ)),
        PlanarAt ((↑) '' {z : ℂ | z.im = 0} ∪ {∞} : Set (OnePoint ℂ)) p (star {1, -1}) := by
  refine ⟨fun h => ?_, isCompact_realCircle, fun p hp => ?_⟩
  · have hfin := h.finite_marked
    rw [Set.inter_self] at hfin
    refine Set.infinite_of_injective_forall_mem (f := fun t : ℝ => ((t : ℂ) : OnePoint ℂ))
      (fun s t hst => Complex.ofReal_injective (OnePoint.coe_injective hst)) (fun t => ?_) hfin
    exact coe_mem_image_coe_union_infty.2 (Complex.ofReal_im t)
  · rw [star_pair_eq_line]
    exact planarAt_realCircle hp

/-- Two great circles of the sphere, the two axes with `∞`, form a curve diagram without marked
points; it has two crossings, at `0` and at `∞`. -/
theorem isCurveDiagram_sphere_cross :
    IsCurveDiagram (∅ : Set (OnePoint ℂ)) ((↑) '' cross ∪ {∞}) :=
  isCurveDiagram_crossCircles fun p _ => Set.notMem_empty p

/-- Whether a subset is a curve diagram depends only on which of its points are marked. -/
theorem isCurveDiagram_iff_of_inter_eq {S : Type*} [TopologicalSpace S] {M M' K : Set S}
    (hM : K ∩ M = K ∩ M') : IsCurveDiagram M K ↔ IsCurveDiagram M' K :=
  ⟨fun h => h.congr_marked hM, fun h => h.congr_marked hM.symm⟩

/-- The number of strands that end at a point is well defined: two planar charts at the same
point show stars with the same number of rays. -/
theorem card_eq_of_planarAt_star {S : Type*} [TopologicalSpace S] {K : Set S} {p : S}
    {D D' : Finset ℂ} (hD : ∀ u ∈ D, ‖u‖ = 1) (hD' : ∀ u ∈ D', ‖u‖ = 1)
    (h : PlanarAt K p (star D)) (h' : PlanarAt K p (star D')) : D.card = D'.card := by
  obtain ⟨e₁, h₁, h₁0, h₁K⟩ := h
  obtain ⟨e₂, h₂, h₂0, h₂K⟩ := h'
  exact card_eq_of_charts hD hD' e₁ e₂ h₁ h₁0 h₁K h₂ h₂0 h₂K

/-- A point of a subset is not both on a single line and a transverse double point. -/
theorem not_planarAt_line_and_cross {S : Type*} [TopologicalSpace S] {K : Set S} {p : S}
    (h : PlanarAt K p {z | z.im = 0}) (h' : PlanarAt K p cross) : False := by
  obtain ⟨e₁, h₁, h₁0, h₁K⟩ := h
  obtain ⟨e₂, h₂, h₂0, h₂K⟩ := h'
  exact not_line_and_cross e₁ e₂ h₁ h₁0 h₁K h₂ h₂0 h₂K

/-- The real line of the plane is not a curve diagram: it is not compact. -/
theorem not_isCurveDiagram_plane_line : ¬ IsCurveDiagram (∅ : Set ℂ) {z : ℂ | z.im = 0} := by
  intro h
  obtain ⟨r, hr⟩ := h.isCompact.isBounded.subset_closedBall 0
  have hmem : ((|r| + 1 : ℝ) : ℂ) ∈ {z : ℂ | z.im = 0} := Complex.ofReal_im _
  have h1 := hr hmem
  rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at h1
  linarith [le_abs_self r]

/-- If a subset is a line, a cross or a star in a chart at `p`, more generally a set that has
nonzero points arbitrarily close to the origin, then it has a point other than `p`. -/
theorem exists_mem_ne_of_planarAt {S : Type*} [TopologicalSpace S] {K : Set S} {p : S}
    {A : Set ℂ} (h : PlanarAt K p A) (hA : ∀ ε > 0, ∃ a ∈ A, a ≠ 0 ∧ ‖a‖ < ε) :
    ∃ q ∈ K, q ≠ p := by
  obtain ⟨e, hp, hp0, himg⟩ := h
  have h0 : (0 : ℂ) ∈ e.target := hp0 ▸ e.map_source hp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 e.open_target 0 h0
  obtain ⟨a, haA, ha0, haε⟩ := hA ε hε
  have ha : a ∈ A ∩ e.target := ⟨haA, hball (by rwa [mem_ball_zero_iff])⟩
  rw [← himg] at ha
  obtain ⟨q, ⟨hqK, -⟩, hqa⟩ := ha
  refine ⟨q, hqK, ?_⟩
  rintro rfl
  exact ha0 (hqa ▸ hp0)

/-- The real line has nonzero points arbitrarily close to the origin. -/
theorem exists_real_ne_zero_norm_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℂ, a.im = 0 ∧ a ≠ 0 ∧ ‖a‖ < ε := by
  refine ⟨((ε / 2 : ℝ) : ℂ), Complex.ofReal_im _, ?_, ?_⟩
  · exact Complex.ofReal_ne_zero.2 (by positivity)
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith

/-- If finitely many strands, at least one, leave `p` in a planar chart, then the subset has a
point other than `p`. -/
theorem exists_mem_ne_of_planarAt_star {S : Type*} [TopologicalSpace S] {K : Set S} {p : S}
    {dirs : Finset ℂ} (hne : dirs.Nonempty) (hunit : ∀ u ∈ dirs, ‖u‖ = 1)
    (h : PlanarAt K p (star dirs)) : ∃ q ∈ K, q ≠ p := by
  obtain ⟨u, hu⟩ := hne
  refine exists_mem_ne_of_planarAt h fun ε hε => ?_
  refine ⟨((ε / 2 : ℝ) : ℂ) * u, ⟨u, hu, ε / 2, by positivity, rfl⟩, ?_, ?_⟩
  · refine mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) ?_
    rw [← norm_ne_zero_iff, hunit u hu]
    exact one_ne_zero
  · rw [norm_mul, hunit u hu, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    linarith

/-- If finitely many strands, at least one, leave `p` inwards in a half-planar chart, then the
subset has a point other than `p`. -/
theorem exists_mem_ne_of_halfPlanarAt_star {S : Type*} [TopologicalSpace S] {K : Set S} {p : S}
    {dirs : Finset ℂ} (hne : dirs.Nonempty) (hunit : ∀ u ∈ dirs, ‖u‖ = 1)
    (hpos : ∀ u ∈ dirs, 0 < u.im) (h : HalfPlanarAt K p (star dirs)) : ∃ q ∈ K, q ≠ p := by
  obtain ⟨u, hu⟩ := hne
  obtain ⟨e, hp, hp0, himg⟩ := h
  have h0 : e p ∈ e.target := e.map_source hp
  obtain ⟨U, hU, hUe⟩ := isOpen_induced_iff.1 e.open_target
  have h0U : (0 : ℂ) ∈ U := by
    have : e p ∈ Subtype.val ⁻¹' U := hUe ▸ h0
    rwa [Set.mem_preimage, hp0] at this
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU 0 h0U
  have hmem : (0 : ℝ) ≤ (((ε / 2 : ℝ) : ℂ) * u).im := by
    rw [Complex.im_ofReal_mul]
    have := hpos u hu
    positivity
  have hnorm : ‖((ε / 2 : ℝ) : ℂ) * u‖ < ε := by
    rw [norm_mul, hunit u hu, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    linarith
  have ha : (⟨((ε / 2 : ℝ) : ℂ) * u, hmem⟩ : halfPlane) ∈
      (fun z : halfPlane => (z : ℂ)) ⁻¹' star dirs ∩ e.target := by
    refine ⟨⟨u, hu, ε / 2, by positivity, rfl⟩, ?_⟩
    rw [← hUe]
    exact hball (by rwa [mem_ball_zero_iff])
  rw [← himg] at ha
  obtain ⟨q, ⟨hqK, -⟩, hqa⟩ := ha
  refine ⟨q, hqK, ?_⟩
  rintro rfl
  have h1 : ((ε / 2 : ℝ) : ℂ) * u = 0 := by
    rw [← hp0, hqa]
  have hu0 : u ≠ 0 := by
    rw [← norm_ne_zero_iff, hunit u hu]
    exact one_ne_zero
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) hu0 h1

/-- A curve diagram is never a single point, marked or not, in the interior or on the boundary:
at least one strand passes through or ends at each of its points. -/
theorem IsCurveDiagram.ne_singleton {S : Type*} [TopologicalSpace S] {M K : Set S}
    (h : IsCurveDiagram M K) (p : S) : K ≠ {p} := by
  rintro rfl
  have key : ∃ q ∈ ({p} : Set S), q ≠ p := by
    by_cases hpM : p ∈ M
    · obtain ⟨dirs, hne, hunit, h1 | ⟨hpos, h1⟩⟩ := h.marked p rfl hpM
      · exact exists_mem_ne_of_planarAt_star hne hunit h1
      · exact exists_mem_ne_of_halfPlanarAt_star hne hunit hpos h1
    · rcases h.unmarked p rfl hpM with h1 | h1
      · exact exists_mem_ne_of_planarAt h1 fun ε hε => exists_real_ne_zero_norm_lt hε
      · refine exists_mem_ne_of_planarAt h1 fun ε hε => ?_
        obtain ⟨a, ha, ha'⟩ := exists_real_ne_zero_norm_lt hε
        exact ⟨a, Or.inr ha, ha'⟩
  obtain ⟨q, hq, hqp⟩ := key
  exact hqp hq

/-- A single point of the plane that is not marked is not a curve diagram. -/
theorem not_isCurveDiagram_plane_point : ¬ IsCurveDiagram (∅ : Set ℂ) {0} := fun h =>
  h.ne_singleton 0 rfl

/-- A single marked point of the plane is not a curve diagram: at least one strand of a diagram
ends at each marked point on it. -/
theorem not_isCurveDiagram_plane_marked_point : ¬ IsCurveDiagram ({0} : Set ℂ) {0} := fun h =>
  h.ne_singleton 0 rfl

/-- On the closed upper half-plane, with the boundary point `0` and the interior point `i`
marked, the segment from `0` to `i` is a curve diagram: an arc from a marked point on the
boundary to a puncture. -/
theorem isCurveDiagram_halfPlane_segment :
    IsCurveDiagram {z : halfPlane | (z : ℂ) = 0 ∨ (z : ℂ) = Complex.I}
      {z : halfPlane | (z : ℂ).re = 0 ∧ (z : ℂ).im ≤ 1} := by
  refine ⟨?_, ?_, ?_, ((Set.toFinite ({0, Complex.I} : Set ℂ)).preimage
    Subtype.val_injective.injOn).subset fun z hz => hz.2⟩
  · have hK : {z : halfPlane | (z : ℂ).re = 0 ∧ (z : ℂ).im ≤ 1} =
        Subtype.val ⁻¹' ({w : ℂ | w.re = 0} ∩ Metric.closedBall 0 1) := by
      ext z
      have hz : 0 ≤ (z : ℂ).im := z.2
      constructor
      · rintro ⟨hre, him⟩
        refine ⟨hre, ?_⟩
        rw [mem_closedBall_zero_iff]
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        rw [hre, abs_zero, zero_add, abs_of_nonneg hz]
        exact him
      · rintro ⟨hre, hball⟩
        rw [mem_closedBall_zero_iff] at hball
        exact ⟨hre, (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans hball)⟩
    rw [hK]
    have hclosed : IsClosed (halfPlane : Set ℂ) :=
      isClosed_le continuous_const Complex.continuous_im
    exact hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage
      ((isCompact_closedBall (0 : ℂ) 1).inter_left
        (isClosed_eq Complex.continuous_re continuous_const))
  · intro p hp hpM
    obtain ⟨hre, him⟩ : (p : ℂ).re = 0 ∧ (p : ℂ).im ≤ 1 := hp
    have hp0 : (p : ℂ) ≠ 0 := fun h => hpM (Or.inl h)
    have hpI : (p : ℂ) ≠ Complex.I := fun h => hpM (Or.inr h)
    have him0 : 0 < (p : ℂ).im :=
      lt_of_le_of_ne p.2 fun h => hp0 (Complex.ext hre h.symm)
    have him1 : (p : ℂ).im < 1 :=
      lt_of_le_of_ne him fun h => hpI (Complex.ext (by simp [hre]) (by simp [h]))
    left
    refine exists_chart_upper him0 (V := {w | w.im < 1})
      (isOpen_lt Complex.continuous_im continuous_const) him1
      ((Homeomorph.addRight (-(p : ℂ))).trans
        (Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero)) (by simp) ?_
    intro z _ hz
    have hz' : (z : ℂ).im < 1 := hz
    change (z : ℂ).re = 0 ∧ (z : ℂ).im ≤ 1 ↔ (Complex.I * ((z : ℂ) + -(p : ℂ))).im = 0
    simp [hre, hz'.le]
  · intro p hp hpM
    rcases hpM with hp0 | hpI
    · refine ⟨{Complex.I}, Finset.singleton_nonempty _, by simp, Or.inr ⟨by simp, ?_⟩⟩
      obtain ⟨e, h1, h2, h3⟩ := exists_chart_self (T := halfPlane)
        (V := {z : halfPlane | (z : ℂ).im < 1})
        (isOpen_lt (Complex.continuous_im.comp continuous_subtype_val) continuous_const)
        (z₀ := p) (by change (p : ℂ).im < 1; rw [hp0]; simp) (Homeomorph.refl halfPlane)
        (K := {z : halfPlane | (z : ℂ).re = 0 ∧ (z : ℂ).im ≤ 1})
        (A := (fun z : halfPlane => (z : ℂ)) ⁻¹' star {Complex.I}) (by
          intro z hz
          have hz' : (z : ℂ).im < 1 := hz
          have hz0 : 0 ≤ (z : ℂ).im := z.2
          change (z : ℂ).re = 0 ∧ (z : ℂ).im ≤ 1 ↔ (z : ℂ) ∈ star {Complex.I}
          rw [mem_star_singleton_I]
          simp [hz'.le, hz0])
      refine ⟨e, h1, ?_, h3⟩
      rw [h2]
      exact hp0
    · refine ⟨{-Complex.I}, Finset.singleton_nonempty _, by simp, Or.inl ?_⟩
      refine exists_chart_upper (z₀ := p) (by rw [hpI]; simp) isOpen_univ (Set.mem_univ _)
        (Homeomorph.addRight (-Complex.I)) (by simp [hpI]) ?_
      intro z _ _
      change (z : ℂ).re = 0 ∧ (z : ℂ).im ≤ 1 ↔ (z : ℂ) + -Complex.I ∈ star {-Complex.I}
      rw [mem_star_singleton_neg_I]
      simp

/-! ### Ambient isotopy -/

/-- Every subset is ambient isotopic to itself. -/
theorem ambientIsotopic_refl {S : Type*} [TopologicalSpace S] (M K : Set S) :
    AmbientIsotopic M K K :=
  ⟨fun _ => Homeomorph.refl S, continuous_snd, rfl, fun _ _ _ => rfl, Set.image_id K⟩

/-- Ambient isotopy is symmetric. -/
theorem AmbientIsotopic.symm {S : Type*} [TopologicalSpace S] {M K K' : Set S}
    (h : AmbientIsotopic M K K') : AmbientIsotopic M K' K :=
  exists_isotopy_symm h

/-- Ambient isotopy is transitive. -/
theorem AmbientIsotopic.trans {S : Type*} [TopologicalSpace S] {M K K' K'' : Set S}
    (h : AmbientIsotopic M K K') (h' : AmbientIsotopic M K' K'') : AmbientIsotopic M K K'' :=
  exists_isotopy_trans h h'

/-- On the sphere with the marked points `0` and `∞`, a quarter turn about these points moves
the arc along the positive real half-line to the arc along the positive imaginary half-line. -/
theorem ambientIsotopic_sphere_rotation :
    AmbientIsotopic ({((0 : ℂ) : OnePoint ℂ), ∞} : Set (OnePoint ℂ))
      ((↑) '' {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} ∪ {∞})
      ((↑) '' {z : ℂ | z.re = 0 ∧ 0 ≤ z.im} ∪ {∞}) := by
  obtain ⟨h, hc, h0, hzero, hinf, h1⟩ := exists_isotopy_mul Complex.I_ne_zero
  refine ⟨h, hc, h0, ?_, ?_⟩
  · rintro t x (rfl | rfl)
    · exact hzero t
    · exact hinf t
  · have h1inf : h 1 ∞ = ∞ := hinf 1
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      induction x using OnePoint.rec with
      | infty =>
        rw [h1inf]
        exact infty_mem_image_coe_union_infty
      | coe z =>
        have hz : z.im = 0 ∧ 0 ≤ z.re := coe_mem_image_coe_union_infty.1 hx
        rw [h1, coe_mem_image_coe_union_infty]
        change (Complex.I * z).re = 0 ∧ 0 ≤ (Complex.I * z).im
        simp [hz.1, hz.2]
    · intro hy
      induction y using OnePoint.rec with
      | infty => exact ⟨∞, infty_mem_image_coe_union_infty, h1inf⟩
      | coe w =>
        have hw : w.re = 0 ∧ 0 ≤ w.im := coe_mem_image_coe_union_infty.1 hy
        refine ⟨((-Complex.I * w : ℂ) : OnePoint ℂ), coe_mem_image_coe_union_infty.2 ?_, ?_⟩
        · change (-Complex.I * w).im = 0 ∧ 0 ≤ (-Complex.I * w).re
          simp [hw.1, hw.2]
        · rw [h1, ← mul_assoc]
          simp

/-- Without marked points, ambient isotopy on a marked surface is ambient isotopy of subsets of
a space, as used for knots. -/
theorem ambientIsotopic_empty_iff {S : Type*} [TopologicalSpace S] (K K' : Set S) :
    AmbientIsotopic (∅ : Set S) K K' ↔ Knot.AmbientIsotopic K K' :=
  ⟨fun ⟨h, h1, h2, _, h4⟩ => ⟨h, h1, h2, h4⟩,
    fun ⟨h, h1, h2, h4⟩ => ⟨h, h1, h2, fun _ _ hx => hx.elim, h4⟩⟩

open scoped Manifold in
/-- On a smooth surface without marked points, subsets that a smooth isotopy with compact support
carries to each other, as for links in `Skein.AmbientIsotopic`, are ambient isotopic. -/
theorem ambientIsotopic_of_smooth {E H S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace S] [ChartedSpace H S]
    {K K' : Set S} (h : Skein.AmbientIsotopic I K K') : AmbientIsotopic (∅ : Set S) K K' := by
  obtain ⟨Φ, h1, h0, -, hK⟩ := h
  have hs : ∀ p, (Φ.symm p).1 = p.1 := fun p => by
    rw [← h1 (Φ.symm p), Φ.apply_symm_apply]
  have key : ∀ t x, (t, (Φ (t, x)).2) = Φ (t, x) := fun t x => Prod.ext (h1 (t, x)).symm rfl
  have keys : ∀ t y, (t, (Φ.symm (t, y)).2) = Φ.symm (t, y) := fun t y =>
    Prod.ext (hs (t, y)).symm rfl
  refine ⟨fun t =>
    { toFun := fun x => (Φ ((t : ℝ), x)).2
      invFun := fun y => (Φ.symm ((t : ℝ), y)).2
      left_inv := fun x => by
        change (Φ.symm ((t : ℝ), (Φ ((t : ℝ), x)).2)).2 = x
        rw [key, Φ.symm_apply_apply]
      right_inv := fun y => by
        change (Φ ((t : ℝ), (Φ.symm ((t : ℝ), y)).2)).2 = y
        rw [keys, Φ.apply_symm_apply]
      continuous_toFun := continuous_snd.comp (Φ.continuous.comp (by fun_prop))
      continuous_invFun := continuous_snd.comp (Φ.symm.continuous.comp (by fun_prop)) },
    continuous_snd.comp (Φ.continuous.comp (by fun_prop)), ?_, fun _ _ hx => hx.elim, hK⟩
  ext x
  exact congrArg Prod.snd (h0 x)

/-- More marked points allow fewer isotopies. -/
theorem AmbientIsotopic.mono {S : Type*} [TopologicalSpace S] {M M' K K' : Set S}
    (hM : M ⊆ M') (h : AmbientIsotopic M' K K') : AmbientIsotopic M K K' := by
  obtain ⟨h, h1, h2, h3, h4⟩ := h
  exact ⟨h, h1, h2, fun t x hx => h3 t x (hM hx), h4⟩

/-- Ambient isotopic subsets are homeomorphic. -/
theorem AmbientIsotopic.nonempty_homeomorph {S : Type*} [TopologicalSpace S] {M K K' : Set S}
    (h : AmbientIsotopic M K K') : Nonempty (K ≃ₜ K') := by
  obtain ⟨h, -, -, -, rfl⟩ := h
  exact ⟨(h 1).image K⟩

/-- An ambient isotopy does not move the marked points: a marked point of `K` lies on every
subset that is ambient isotopic to `K`. -/
theorem AmbientIsotopic.mem_of_mem_marked {S : Type*} [TopologicalSpace S] {M K K' : Set S}
    (h : AmbientIsotopic M K K') {x : S} (hxM : x ∈ M) (hxK : x ∈ K) : x ∈ K' := by
  obtain ⟨h, -, -, h3, rfl⟩ := h
  exact ⟨x, hxK, h3 1 x hxM⟩

/-- On a `T₁` space with finitely many marked points, two subsets are ambient isotopic exactly
when an isotopy of the space that starts at the identity and maps the set of marked points onto
itself at every time carries one to the other: such an isotopy fixes every marked point. -/
theorem ambientIsotopic_iff_of_finite {S : Type*} [TopologicalSpace S] [T1Space S]
    {M K K' : Set S} (hM : M.Finite) :
    AmbientIsotopic M K K' ↔
      ∃ h : unitInterval → S ≃ₜ S, Continuous (fun x : unitInterval × S => h x.1 x.2) ∧
        h 0 = Homeomorph.refl S ∧ (∀ t, h t '' M = M) ∧ h 1 '' K = K' := by
  constructor
  · rintro ⟨h, hc, h0, hfix, h1⟩
    refine ⟨h, hc, h0, fun t => ?_, h1⟩
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hfix t x hx]
      exact hx
    · intro hy
      exact ⟨y, hy, hfix t y hy⟩
  · rintro ⟨h, hc, h0, hM', h1⟩
    refine ⟨h, hc, h0, fun t x hx => ?_, h1⟩
    have hcont : Continuous fun s : unitInterval => h s x :=
      hc.comp (Continuous.prodMk continuous_id continuous_const)
    have hsub : Set.range (fun s : unitInterval => h s x) ⊆ M := by
      rintro _ ⟨s, rfl⟩
      exact (hM' s) ▸ Set.mem_image_of_mem _ hx
    have hpre : IsPreconnected (Set.range fun s : unitInterval => h s x) :=
      isPreconnected_range hcont
    have hss : (Set.range fun s : unitInterval => h s x).Subsingleton := by
      by_contra hne
      exact hpre.infinite_of_nontrivial (Set.not_subsingleton_iff.1 hne) (hM.subset hsub)
    have := hss (Set.mem_range_self t) (Set.mem_range_self (0 : unitInterval))
    simpa [h0] using this

/-- In the plane without marked points, a translation moves the point `0` to the point `1`. -/
theorem ambientIsotopic_plane_translation : AmbientIsotopic (∅ : Set ℂ) {0} {1} := by
  refine ⟨fun t => Homeomorph.addRight ((t : ℝ) : ℂ), ?_, ?_, fun _ _ hx => hx.elim, ?_⟩
  · exact continuous_snd.add
      (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst))
  · ext z
    simp
  · simp

/-- In the plane with the marked point `0`, no isotopy moves the point `0` to the point `1`. -/
theorem not_ambientIsotopic_plane_marked : ¬ AmbientIsotopic ({0} : Set ℂ) {0} {1} := fun h =>
  zero_ne_one (h.mem_of_mem_marked (Set.mem_singleton 0) (Set.mem_singleton 0))

/-- In the plane with the marked point `0`, a dilation moves the point `1` to the point `2`. -/
theorem ambientIsotopic_plane_dilation : AmbientIsotopic ({0} : Set ℂ) {1} {2} := by
  have hne : ∀ t : unitInterval, ((1 + (t : ℝ) : ℝ) : ℂ) ≠ 0 := fun t =>
    Complex.ofReal_ne_zero.2 (by linarith [t.2.1])
  refine ⟨fun t => Homeomorph.mulLeft₀ ((1 + (t : ℝ) : ℝ) : ℂ) (hne t), ?_, ?_, ?_, ?_⟩
  · exact (Complex.continuous_ofReal.comp
      (continuous_const.add (continuous_subtype_val.comp continuous_fst))).mul continuous_snd
  · ext z
    simp
  · intro t x hx
    have hx0 : x = 0 := hx
    simp [hx0]
  · simp
    norm_num

/-- **Marked points rest during an isotopy**: on a cylinder with two marked points a Dehn twist
moves the segment between them to an arc that no isotopy reaches. -/
theorem not_ambientIsotopic_cylinder_twist :
    ¬ AmbientIsotopic ({(1, 0), (1, 1)} : Set (Circle × ℝ))
      {p | p.1 = 1 ∧ p.2 ∈ Set.Icc 0 1}
      {p | p.1 = Circle.exp (2 * Real.pi * p.2) ∧ p.2 ∈ Set.Icc 0 1} := by
  rintro ⟨h, hc, h0, hM, h1⟩
  have hF : Continuous fun x : unitInterval × unitInterval => h x.1 ((1 : Circle), (x.2 : ℝ)) :=
    hc.comp (continuous_fst.prodMk (continuous_const.prodMk
      (continuous_subtype_val.comp continuous_snd)))
  have hs : Continuous fun s : unitInterval => h 1 ((1 : Circle), (s : ℝ)) :=
    hF.comp (continuous_const.prodMk continuous_id)
  have ha (t : unitInterval) : h t ((1 : Circle), (0 : ℝ)) = (1, 0) := hM t _ (Or.inl rfl)
  have hb (t : unitInterval) : h t ((1 : Circle), (1 : ℝ)) = (1, 1) := hM t _ (Or.inr rfl)
  have hK (s : unitInterval) : (h 1 ((1 : Circle), (s : ℝ))).1 =
      Circle.exp (2 * Real.pi * (h 1 ((1 : Circle), (s : ℝ))).2) :=
    (h1.le (Set.mem_image_of_mem (h 1) (show ((1 : Circle), (s : ℝ)) ∈ _ from ⟨rfl, s.2⟩))).1
  let γ : C(unitInterval, Circle) := ⟨fun s => (h 1 ((1 : Circle), (s : ℝ))).1, hs.fst⟩
  have H : (ContinuousMap.const unitInterval (1 : Circle)).HomotopicRel γ {0, 1} :=
    ⟨{ toFun := fun x => (h x.1 ((1 : Circle), (x.2 : ℝ))).1
       continuous_toFun := hF.fst
       map_zero_left := fun s => by simp [h0]
       map_one_left := fun s => rfl
       prop' := by
        rintro t s (rfl | rfl)
        · simp [ha]
        · simp [hb] }⟩
  have hγ : γ 0 = Circle.exp 0 := by simp [γ, ha]
  have h2 := Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel H 0 (by simp) hγ
  have h3 := (Circle.isCoveringMap_exp.eq_liftPath_iff' hγ (Γ := ⟨fun s =>
    2 * Real.pi * (h 1 ((1 : Circle), (s : ℝ))).2, continuous_const.mul hs.snd⟩)).2
      ⟨funext fun s => (hK s).symm, by simp [ha]⟩
  rw [Circle.isCoveringMap_exp.liftPath_const (by simp), ← h3] at h2
  simp [hb, Real.pi_ne_zero] at h2

/-- On a discrete space nothing moves: the two points of `Bool` are not ambient isotopic. -/
theorem not_ambientIsotopic_bool : ¬ AmbientIsotopic (∅ : Set Bool) {false} {true} := by
  rintro ⟨h, h1, h2, -, h4⟩
  have hc : Continuous fun t : unitInterval => h t false :=
    h1.comp (continuous_id.prodMk continuous_const)
  have h01 : h 0 false = h 1 false := PreconnectedSpace.constant inferInstance hc
  rw [h2] at h01
  have : h 1 false ∈ ({true} : Set Bool) := h4 ▸ Set.mem_image_of_mem _ rfl
  rw [← h01] at this
  exact Bool.false_ne_true this

/-- Only the empty set is ambient isotopic to the empty set. -/
theorem ambientIsotopic_empty_left_iff {S : Type*} [TopologicalSpace S] (M K : Set S) :
    AmbientIsotopic M ∅ K ↔ K = ∅ := by
  constructor
  · rintro ⟨h, -, -, -, rfl⟩
    exact Set.image_empty _
  · rintro rfl
    exact ambientIsotopic_refl M ∅

/-! ### Crossings -/

/-- The origin is a crossing of the two axes of the plane. -/
theorem isCrossing_plane_cross : IsCrossing (∅ : Set ℂ) cross 0 :=
  ⟨Or.inl rfl, Set.notMem_empty 0,
    exists_chart_plane isOpen_univ (Set.mem_univ _) (Homeomorph.refl ℂ) rfl fun _ _ => Iff.rfl⟩

/-- On the sphere, the two great circles through `0` and `∞` cross at `0` and at `∞`. -/
theorem isCrossing_sphere_cross :
    IsCrossing (∅ : Set (OnePoint ℂ)) ((↑) '' cross ∪ {∞}) ((0 : ℂ) : OnePoint ℂ) ∧
      IsCrossing (∅ : Set (OnePoint ℂ)) ((↑) '' cross ∪ {∞}) ∞ :=
  ⟨⟨coe_mem_image_coe_union_infty.2 (Or.inl rfl), Set.notMem_empty _, planarAt_crossCircles_zero⟩,
    ⟨infty_mem_image_coe_union_infty, Set.notMem_empty _, planarAt_crossCircles_infty⟩⟩

/-- A point of a single line is not a crossing. -/
theorem not_isCrossing_plane_line : ¬ IsCrossing (∅ : Set ℂ) {z : ℂ | z.im = 0} 0 := fun h =>
  not_planarAt_line_and_cross
    (exists_chart_plane isOpen_univ (Set.mem_univ _) (Homeomorph.refl ℂ) rfl fun _ _ => Iff.rfl)
    h.2.2

/-- The other points of the two great circles are not crossings. -/
theorem not_isCrossing_sphere_cross {x : ℂ} (hx : x ∈ cross) (hx0 : x ≠ 0) :
    ¬ IsCrossing (∅ : Set (OnePoint ℂ)) ((↑) '' cross ∪ {∞}) (x : OnePoint ℂ) := fun h =>
  not_planarAt_line_and_cross (planarAt_crossCircles_of_ne hx hx0) h.2.2

/-- A marked point is never a crossing. -/
theorem not_isCrossing_of_mem {S : Type*} [TopologicalSpace S] {M K : Set S} {p : S}
    (hp : p ∈ M) : ¬ IsCrossing M K p := fun h => h.2.1 hp

/-- A crossing of `K` is a point of `K`, and `K` has further points. -/
theorem IsCrossing.mem_and_exists_ne {S : Type*} [TopologicalSpace S] {M K : Set S} {p : S}
    (h : IsCrossing M K p) : p ∈ K ∧ ∃ q ∈ K, q ≠ p := by
  refine ⟨h.1, exists_mem_ne_of_planarAt h.2.2 fun ε hε => ?_⟩
  obtain ⟨a, ha, ha'⟩ := exists_real_ne_zero_norm_lt hε
  exact ⟨a, Or.inr ha, ha'⟩

/-- Exactly four strands leave a crossing: if a diagram is a star in a planar chart at a
crossing, then the star has four rays. -/
theorem IsCrossing.card_eq_four {S : Type*} [TopologicalSpace S] {M K : Set S} {p : S}
    (h : IsCrossing M K p) {D : Finset ℂ} (hD : ∀ u ∈ D, ‖u‖ = 1)
    (hp : PlanarAt K p (star D)) : D.card = 4 := by
  have h4 : PlanarAt K p (star {1, Complex.I, -1, -Complex.I}) := by
    rw [star_four]
    exact h.2.2
  have hnorm : ∀ u ∈ ({1, Complex.I, -1, -Complex.I} : Finset ℂ), ‖u‖ = 1 := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> simp
  rw [card_eq_of_planarAt_star hD hnorm hp h4, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_pair]
  · norm_num [Complex.ext_iff]
  · norm_num [Complex.ext_iff]
  · norm_num [Complex.ext_iff]

/-- Each point of a curve diagram that is not marked is either a crossing or a point at which
the diagram is a line in a planar chart, and not both. -/
theorem IsCurveDiagram.planarAt_line_iff_not_isCrossing {S : Type*} [TopologicalSpace S]
    {M K : Set S} {p : S} (h : IsCurveDiagram M K) (hp : p ∈ K) (hpM : p ∉ M) :
    PlanarAt K p {z | z.im = 0} ↔ ¬ IsCrossing M K p := by
  constructor
  · exact fun hl hc => not_planarAt_line_and_cross hl hc.2.2
  · intro hc
    rcases h.unmarked p hp hpM with hl | hx
    · exact hl
    · exact absurd ⟨hp, hpM, hx⟩ hc

/-- At a point that is not marked a curve diagram has two or four strands: if it is a star in a
planar chart there, then the star has two or four rays.  So a diagram has no triple point, and
no strand of it ends at a point that is not marked. -/
theorem IsCurveDiagram.card_eq_two_or_four {S : Type*} [TopologicalSpace S] {M K : Set S}
    (h : IsCurveDiagram M K) {p : S} (hp : p ∈ K) (hpM : p ∉ M) {D : Finset ℂ}
    (hD : ∀ u ∈ D, ‖u‖ = 1) (hs : PlanarAt K p (star D)) : D.card = 2 ∨ D.card = 4 := by
  rcases h.unmarked p hp hpM with hl | hx
  · left
    have h2 : PlanarAt K p (star {1, -1}) := by
      rw [star_pair]
      exact hl
    have hnorm : ∀ u ∈ ({1, -1} : Finset ℂ), ‖u‖ = 1 := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> simp
    rw [card_eq_of_planarAt_star hD hnorm hs h2, Finset.card_pair]
    norm_num [Complex.ext_iff]
  · exact Or.inr (IsCrossing.card_eq_four ⟨hp, hpM, hx⟩ hD hs)

/-- Three great circles of the sphere through `0` and `∞` are not a curve diagram: they meet in
a triple point. -/
theorem not_isCurveDiagram_sphere_three_lines :
    ¬ IsCurveDiagram (∅ : Set (OnePoint ℂ))
      ((↑) '' star {1, Complex.I, -1, -Complex.I, 3 / 5 + 4 / 5 * Complex.I,
        -(3 / 5 + 4 / 5 * Complex.I)} ∪ {∞}) := by
  intro h
  have hζ : ‖(3 / 5 + 4 / 5 * Complex.I : ℂ)‖ = 1 := by
    have : (3 / 5 + 4 / 5 * Complex.I : ℂ) = ((3 / 5 : ℝ) : ℂ) + ((4 / 5 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [this, Complex.norm_add_mul_I, Real.sqrt_eq_one]
    norm_num
  have hD : ∀ u ∈ ({1, Complex.I, -1, -Complex.I, 3 / 5 + 4 / 5 * Complex.I,
      -(3 / 5 + 4 / 5 * Complex.I)} : Finset ℂ), ‖u‖ = 1 := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · simp
    · simp
    · exact hζ
    · rw [norm_neg]
      exact hζ
  have hcard : ({1, Complex.I, -1, -Complex.I, 3 / 5 + 4 / 5 * Complex.I,
      -(3 / 5 + 4 / 5 * Complex.I)} : Finset ℂ).card = 6 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_pair]
    all_goals norm_num [Complex.ext_iff]
  have h0 : ((0 : ℂ) : OnePoint ℂ) ∈ ((↑) '' star {1, Complex.I, -1, -Complex.I,
      3 / 5 + 4 / 5 * Complex.I, -(3 / 5 + 4 / 5 * Complex.I)} ∪ {∞} : Set (OnePoint ℂ)) :=
    coe_mem_image_coe_union_infty.2 ⟨1, by simp, 0, le_refl _, by simp⟩
  have hs : PlanarAt ((↑) '' star {1, Complex.I, -1, -Complex.I, 3 / 5 + 4 / 5 * Complex.I,
      -(3 / 5 + 4 / 5 * Complex.I)} ∪ {∞} : Set (OnePoint ℂ)) ((0 : ℂ) : OnePoint ℂ)
      (star {1, Complex.I, -1, -Complex.I, 3 / 5 + 4 / 5 * Complex.I,
        -(3 / 5 + 4 / 5 * Complex.I)}) :=
    exists_chart_sphere_coe isOpen_univ (Set.mem_univ 0) (Homeomorph.refl ℂ) rfl
      fun z _ => coe_mem_image_coe_union_infty
  rcases h.card_eq_two_or_four h0 (Set.notMem_empty _) hD hs with h2 | h4
  · rw [hcard] at h2
    norm_num at h2
  · rw [hcard] at h4
    norm_num at h4

/-! ### Resolutions -/

/-- On the sphere, the two great circles through `0` and `∞` are resolved at `0` into the two
smoothings of the cross. -/
theorem isResolution_sphere_cross :
    IsResolution (∅ : Set (OnePoint ℂ)) ((↑) '' cross ∪ {∞}) ((0 : ℂ) : OnePoint ℂ)
      ((↑) '' smoothing 1 ∪ {∞}) ((↑) '' smoothing (-1) ∪ {∞}) := by
  have key : ∀ A : Set ℂ,
      finiteChart '' (((↑) '' A ∪ {∞} : Set (OnePoint ℂ)) ∩ finiteChart.source) =
        A ∩ finiteChart.target := by
    intro A
    rw [image_inter_source_eq_iff]
    intro x hx
    obtain ⟨z, rfl⟩ := exists_coe_of_mem_finiteChart_source hx
    rw [finiteChart_coe, coe_mem_image_coe_union_infty]
  refine ⟨finiteChart, coe_mem_finiteChart_source 0, finiteChart_coe 0, ?_, ?_, key _, key _,
    key _, ?_, ?_⟩
  · rw [finiteChart_target]
    exact Set.subset_univ _
  · exact fun x hx => hx.2.elim
  · rw [image_coe_union_infty_diff_finiteChart_source,
      image_coe_union_infty_diff_finiteChart_source]
  · rw [image_coe_union_infty_diff_finiteChart_source,
      image_coe_union_infty_diff_finiteChart_source]

/-- A diagram is resolved only at its crossings. -/
theorem IsResolution.isCrossing {S : Type*} [TopologicalSpace S] {M K K₁ K₂ : Set S} {p : S}
    (h : IsResolution M K p K₁ K₂) : IsCrossing M K p := by
  obtain ⟨e, hp, hp0, hsq, hM, hK, -⟩ := h
  refine ⟨?_, ?_, e, hp, hp0, hK⟩
  · rw [image_inter_source_eq_iff] at hK
    rw [hK p hp, hp0]
    exact Or.inl rfl
  · intro hpM
    have := hM p ⟨hp, hpM⟩
    rw [hp0] at this
    norm_num at this

/-- The crossing point lies on neither resolution. -/
theorem IsResolution.notMem {S : Type*} [TopologicalSpace S] {M K K₁ K₂ : Set S} {p : S}
    (h : IsResolution M K p K₁ K₂) : p ∉ K₁ ∧ p ∉ K₂ := by
  obtain ⟨e, hp, hp0, -, -, -, hK₁, hK₂, -⟩ := h
  rw [image_inter_source_eq_iff] at hK₁ hK₂
  rw [hK₁ p hp, hK₂ p hp, hp0]
  exact ⟨zero_notMem_smoothing 1, zero_notMem_smoothing (-1)⟩

/-- The two resolutions of a crossing are different subsets. -/
theorem IsResolution.ne {S : Type*} [TopologicalSpace S] {M K K₁ K₂ : Set S} {p : S}
    (h : IsResolution M K p K₁ K₂) : K₁ ≠ K₂ := by
  obtain ⟨e, hp, hp0, hsq, -, -, hK₁, hK₂, -⟩ := h
  rw [image_inter_source_eq_iff] at hK₁ hK₂
  have hmem := segment_mem_smoothing (t := 1 / 2) (by norm_num) (by norm_num)
  set w : ℂ := ((1 - 1 / 2 : ℝ) + ((1 / 2 : ℝ) : ℂ) * Complex.I : ℂ) with hw
  have hwt : w ∈ e.target := by
    refine hsq ?_
    have hre : w.re = 1 / 2 := by simp [hw]; norm_num
    have him : w.im = 1 / 2 := by simp [hw]
    change |w.re| + |w.im| ≤ 1
    rw [hre, him]
    norm_num
  intro hK
  have h1 : e.symm w ∈ K₁ := by
    rw [hK₁ _ (e.map_target hwt), e.right_inv hwt]
    exact hmem.1
  rw [hK, hK₂ _ (e.map_target hwt), e.right_inv hwt, hmem.2] at h1
  norm_num at h1

/-- The two resolutions of a crossing are not ordered. -/
theorem IsResolution.swap {S : Type*} [TopologicalSpace S] {M K K₁ K₂ : Set S} {p : S}
    (h : IsResolution M K p K₁ K₂) : IsResolution M K p K₂ K₁ := by
  obtain ⟨e, hp, hp0, hsq, hM, hK, hK₁, hK₂, h1, h2⟩ := h
  rw [image_inter_source_eq_iff] at hK hK₁ hK₂
  have hre : ∀ z : ℂ, (Complex.I * z).re = -z.im := fun z => by simp
  have him : ∀ z : ℂ, (Complex.I * z).im = z.re := fun z => by simp
  refine ⟨e.transHomeomorph (Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero), hp, ?_, ?_, ?_,
    ?_, ?_, ?_, h2, h1⟩
  · change Complex.I * e p = 0
    rw [hp0, mul_zero]
  · intro z hz
    change (Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero).symm z ∈ e.target
    refine hsq ?_
    have hz' : |z.re| + |z.im| ≤ 1 := hz
    change |(Complex.I⁻¹ * z).re| + |(Complex.I⁻¹ * z).im| ≤ 1
    simp only [Complex.inv_I, neg_mul, Complex.neg_re, Complex.neg_im, hre, him, abs_neg,
      neg_neg]
    rwa [add_comm]
  · intro x hx
    change 1 < |(Complex.I * e x).re| + |(Complex.I * e x).im|
    rw [hre, him, abs_neg, add_comm]
    exact hM x hx
  · rw [image_inter_source_eq_iff]
    intro x hx
    change x ∈ K ↔ (Complex.I * e x).re = 0 ∨ (Complex.I * e x).im = 0
    rw [hre, him, neg_eq_zero, or_comm]
    exact hK x hx
  · rw [image_inter_source_eq_iff]
    intro x hx
    change x ∈ K₂ ↔ Complex.I * e x ∈ smoothing 1
    rw [I_mul_mem_smoothing]
    exact hK₂ x hx
  · rw [image_inter_source_eq_iff]
    intro x hx
    change x ∈ K₁ ↔ Complex.I * e x ∈ smoothing (-1)
    rw [I_mul_mem_smoothing, neg_neg]
    exact hK₁ x hx

/-- A diagram is not a resolution of itself. -/
theorem not_isResolution_self {S : Type*} [TopologicalSpace S] {M K K₂ : Set S} {p : S} :
    ¬ IsResolution M K p K K₂ := fun h => h.notMem.1 h.isCrossing.1

/-! ### The closed unit disc, a compact surface with boundary -/

/-- A diameter of the closed unit disc, with its two end points on the boundary circle marked,
is a curve diagram: an arc between two marked points of the boundary. -/
theorem isCurveDiagram_disc_diameter :
    IsCurveDiagram {x : Metric.closedBall (0 : ℂ) 1 | (x : ℂ) = 1 ∨ (x : ℂ) = -1}
      {x : Metric.closedBall (0 : ℂ) 1 | (x : ℂ).im = 0} := by
  have hcpt : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  refine ⟨?_, ?_, ?_, ((Set.toFinite ({1, -1} : Set ℂ)).preimage
    Subtype.val_injective.injOn).subset fun x hx => hx.2⟩
  · exact (isClosed_eq (Complex.continuous_im.comp continuous_subtype_val)
      continuous_const).isCompact
  · intro p hp hpM
    have hp' : (p : ℂ).im = 0 := hp
    have hpn : ‖(p : ℂ)‖ < 1 := by
      refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 p.2) fun h => hpM ?_
      have h1 : |(p : ℂ).re| = 1 := (Complex.abs_re_eq_norm.2 hp').trans h
      rcases (abs_eq (zero_le_one' ℝ)).1 h1 with h2 | h2
      · exact Or.inl (Complex.ext h2 hp')
      · exact Or.inr (Complex.ext (by simpa using h2) (by simpa using hp'))
    left
    obtain ⟨e, h1, h2, h3⟩ := exists_chart_subtype (V := Metric.ball 0 1) Metric.isOpen_ball
      Metric.ball_subset_closedBall (mem_ball_zero_iff.2 hpn) (Homeomorph.addRight (-(p : ℂ)))
      (K := {x : Metric.closedBall (0 : ℂ) 1 | (x : ℂ).im = 0}) (A := {z : ℂ | z.im = 0})
      (fun x _ => by simp [hp'])
    exact ⟨e, h1, by simpa using h2, h3⟩
  · intro p hp hpM
    have hp' : (p : ℂ).im = 0 := hp
    have hpn : ‖(p : ℂ)‖ = 1 := by
      rcases hpM with h | h <;> simp [h]
    refine ⟨{Complex.I}, Finset.singleton_nonempty _, by simp, Or.inr ⟨by simp, ?_⟩⟩
    refine exists_halfPlane_chart_disk hpn isOpen_univ (Set.mem_univ _) fun x hx _ => ?_
    have h1 := I_mul_sub_div_add_mem_ray_iff hpn (mem_closedBall_zero_iff.1 x.2) hx
    change (x : ℂ).im = 0 ↔ ∃ u ∈ ({Complex.I} : Finset ℂ), ∃ t : ℝ, 0 ≤ t ∧ _ = t * u
    simp only [Finset.mem_singleton, exists_eq_left]
    rw [h1]
    constructor
    · intro hx0
      rcases hpM with h | h
      · exact ⟨(x : ℂ).re, by rw [h, mul_one]; exact Complex.ext rfl (by simpa using hx0)⟩
      · exact ⟨-(x : ℂ).re, by rw [h]; exact Complex.ext (by simp) (by simpa using hx0)⟩
    · rintro ⟨s, hs⟩
      rw [hs]
      simp [hp']

/-- A curve diagram on the closed unit disc meets the boundary circle only in marked points: the
disc has no planar chart at a point of its boundary. -/
theorem IsCurveDiagram.mem_marked_of_norm_eq_one {M K : Set (Metric.closedBall (0 : ℂ) 1)}
    (h : IsCurveDiagram M K) {p : Metric.closedBall (0 : ℂ) 1} (hp : p ∈ K)
    (hpn : ‖(p : ℂ)‖ = 1) : p ∈ M := by
  by_contra hpM
  rcases h.unmarked p hp hpM with ⟨e, he, -⟩ | ⟨e, he, -⟩
  · exact not_exists_chart_closedBall_of_norm_eq_one hpn ⟨e, he⟩
  · exact not_exists_chart_closedBall_of_norm_eq_one hpn ⟨e, he⟩

/-- If only one end point of the diameter is marked, the diameter is not a curve diagram: an arc
ends at marked points, and the disc has no planar chart at a point of its boundary. -/
theorem not_isCurveDiagram_disc_diameter :
    ¬ IsCurveDiagram {x : Metric.closedBall (0 : ℂ) 1 | (x : ℂ) = 1}
      {x : Metric.closedBall (0 : ℂ) 1 | (x : ℂ).im = 0} := by
  intro h
  have hmem : (-1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  have h1 : (-1 : ℂ) = 1 := h.mem_marked_of_norm_eq_one (p := ⟨-1, hmem⟩) (by simp) (by simp)
  norm_num at h1

/-- The boundary circle of the closed unit disc, with one marked point on it, is not a curve
diagram: the strands of a diagram do not run along the boundary of the surface. -/
theorem not_isCurveDiagram_disc_boundary :
    ¬ IsCurveDiagram {x : Metric.closedBall (0 : ℂ) 1 | (x : ℂ) = 1}
      {x : Metric.closedBall (0 : ℂ) 1 | ‖(x : ℂ)‖ = 1} := by
  intro h
  have hmem : (-1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  have h1 : (-1 : ℂ) = 1 := h.mem_marked_of_norm_eq_one (p := ⟨-1, hmem⟩) (by simp) (by simp)
  norm_num at h1

/-! ### Resolutions of diagrams are diagrams -/

/-- On a Hausdorff surface the two resolutions of a curve diagram at a crossing are curve
diagrams. -/
theorem isCurveDiagram_of_isResolution {S : Type*} [TopologicalSpace S] [T2Space S]
    {M K K₁ K₂ : Set S} {p : S} (h : IsResolution M K p K₁ K₂) (hK : IsCurveDiagram M K) :
    IsCurveDiagram M K₁ ∧ IsCurveDiagram M K₂ :=
  ⟨h.isCurveDiagram_left hK, h.isCurveDiagram_right hK⟩

/-- On the sphere, the two resolutions at `0` of the two great circles through `0` and `∞`, the
two smoothings of the cross completed by `∞`, are curve diagrams. -/
theorem isCurveDiagram_sphere_smoothing :
    IsCurveDiagram (∅ : Set (OnePoint ℂ)) ((↑) '' smoothing 1 ∪ {∞}) ∧
      IsCurveDiagram (∅ : Set (OnePoint ℂ)) ((↑) '' smoothing (-1) ∪ {∞}) :=
  isCurveDiagram_of_isResolution isResolution_sphere_cross isCurveDiagram_sphere_cross

/-! ### Invariance under homeomorphisms and ambient isotopy -/

/-- A homeomorphism of `S` carries a planar chart of `K` at `p` to a planar chart of the image
of `K` at the image of `p`. -/
theorem planarAt_image {S : Type*} [TopologicalSpace S] (g : S ≃ₜ S) {K : Set S} {p : S}
    {A : Set ℂ} (h : PlanarAt K p A) : PlanarAt (g '' K) (g p) A := by
  obtain ⟨e, hp, hp0, hK⟩ := h
  rw [image_inter_source_eq_iff] at hK
  refine ⟨g.symm.toOpenPartialHomeomorph.trans e, ?_, ?_, ?_⟩
  · simpa using hp
  · simpa using hp0
  · rw [image_inter_source_eq_iff]
    intro x hx
    have hx' : g.symm x ∈ e.source := by simpa using hx
    have hmem : x ∈ g '' K ↔ g.symm x ∈ K :=
      ⟨fun ⟨y, hy, hyx⟩ => by rw [← hyx, g.symm_apply_apply]; exact hy,
        fun hy => ⟨g.symm x, hy, g.apply_symm_apply x⟩⟩
    rw [hmem, hK _ hx']
    rfl

/-- A homeomorphism of `S` carries a half-planar chart of `K` at `p` to a half-planar chart of
the image of `K` at the image of `p`. -/
theorem halfPlanarAt_image {S : Type*} [TopologicalSpace S] (g : S ≃ₜ S) {K : Set S} {p : S}
    {A : Set ℂ} (h : HalfPlanarAt K p A) : HalfPlanarAt (g '' K) (g p) A := by
  obtain ⟨e, hp, hp0, hK⟩ := h
  rw [image_inter_source_eq_iff] at hK
  refine ⟨g.symm.toOpenPartialHomeomorph.trans e, ?_, ?_, ?_⟩
  · simpa using hp
  · simpa using hp0
  · rw [image_inter_source_eq_iff]
    intro x hx
    have hx' : g.symm x ∈ e.source := by simpa using hx
    have hmem : x ∈ g '' K ↔ g.symm x ∈ K :=
      ⟨fun ⟨y, hy, hyx⟩ => by rw [← hyx, g.symm_apply_apply]; exact hy,
        fun hy => ⟨g.symm x, hy, g.apply_symm_apply x⟩⟩
    rw [hmem, hK _ hx']
    rfl

/-- A homeomorphism of `S` that fixes the marked points carries curve diagrams to curve
diagrams. -/
theorem isCurveDiagram_image {S : Type*} [TopologicalSpace S] {M K : Set S} (g : S ≃ₜ S)
    (hM : ∀ x ∈ M, g x = x) (h : IsCurveDiagram M K) : IsCurveDiagram M (g '' K) := by
  have hmem : ∀ y : S, g y ∈ M → y ∈ M := fun y hy => by
    have h1 : g (g y) = g y := hM _ hy
    rw [← g.injective h1]
    exact hy
  refine ⟨h.isCompact.image g.continuous, ?_, ?_, (h.finite_marked.image g).subset ?_⟩
  rotate_left 2
  · rintro _ ⟨⟨y, hy, rfl⟩, hyM⟩
    exact ⟨y, ⟨hy, hmem y hyM⟩, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩ hyM
    have hyM' : y ∉ M := fun hy' => hyM (by rw [hM y hy']; exact hy')
    exact (h.unmarked y hy hyM').imp (planarAt_image g) (planarAt_image g)
  · rintro _ ⟨y, hy, rfl⟩ hyM
    obtain ⟨dirs, hne, hnorm, hch⟩ := h.marked y hy (hmem y hyM)
    exact ⟨dirs, hne, hnorm, hch.imp (planarAt_image g) fun h' => ⟨h'.1, halfPlanarAt_image g h'.2⟩⟩

/-- Being a curve diagram is invariant under ambient isotopy. -/
theorem AmbientIsotopic.isCurveDiagram_iff {S : Type*} [TopologicalSpace S] {M K K' : Set S}
    (h : AmbientIsotopic M K K') : IsCurveDiagram M K ↔ IsCurveDiagram M K' := by
  obtain ⟨h, -, -, hfix, rfl⟩ := h
  refine ⟨isCurveDiagram_image (h 1) (hfix 1), fun hK => ?_⟩
  have hsymm : ∀ x ∈ M, (h 1).symm x = x := fun x hx => by
    rw [Homeomorph.symm_apply_eq, hfix 1 x hx]
  have := isCurveDiagram_image (h 1).symm hsymm hK
  rwa [Set.image_image, Set.image_congr fun x _ => (h 1).symm_apply_apply x, Set.image_id'] at this

/-- An ambient isotopy does not change the crossings: the final homeomorphism maps the
crossings of `K` onto the crossings of `K'`. -/
theorem AmbientIsotopic.exists_isCrossing_iff {S : Type*} [TopologicalSpace S] {M K K' : Set S}
    (h : AmbientIsotopic M K K') :
    ∃ g : S ≃ₜ S, g '' K = K' ∧ ∀ p : S, IsCrossing M K' (g p) ↔ IsCrossing M K p := by
  obtain ⟨h, -, -, hfix, rfl⟩ := h
  refine ⟨h 1, rfl, fun p => ?_⟩
  have hM : p ∈ M ↔ h 1 p ∈ M :=
    ⟨fun hp => by rw [hfix 1 p hp]; exact hp, fun hp => by
      have h1 : h 1 (h 1 p) = h 1 p := hfix 1 _ hp
      rw [← (h 1).injective h1]
      exact hp⟩
  constructor
  · rintro ⟨hpK, hpM, hcr⟩
    refine ⟨(h 1).injective.mem_set_image.1 hpK, fun hp => hpM (hM.1 hp), ?_⟩
    have := planarAt_image (h 1).symm hcr
    rwa [Set.image_image, Set.image_congr fun x _ => (h 1).symm_apply_apply x, Set.image_id',
      Homeomorph.symm_apply_apply] at this
  · rintro ⟨hpK, hpM, hcr⟩
    exact ⟨Set.mem_image_of_mem _ hpK, fun hp => hpM (hM.2 hp), planarAt_image (h 1) hcr⟩

/-! ### Resolutions and crossings -/

/-- In a chart in which `K` is the cross, `K` is a line near each of its points other than the
centre of the chart. -/
theorem planarAt_line_of_cross_chart {S : Type*} [TopologicalSpace S] {K : Set S}
    (e : OpenPartialHomeomorph S ℂ) (hK : e '' (K ∩ e.source) = cross ∩ e.target) {q : S}
    (hq : q ∈ e.source) (hqK : q ∈ K) (hq0 : e q ≠ 0) : PlanarAt K q {z | z.im = 0} := by
  rw [image_inter_source_eq_iff] at hK
  have hw : e q ∈ cross := (hK q hq).1 hqK
  set w := e q with hw_def
  have hV : IsOpen (Metric.ball w ‖w‖) := Metric.isOpen_ball
  have hwV : w ∈ Metric.ball w ‖w‖ := Metric.mem_ball_self (norm_pos_iff.2 hq0)
  rcases hw with hre | him
  · -- `w` is on the imaginary axis
    have key : ∀ z ∈ Metric.ball w ‖w‖, z.im ≠ 0 := by
      intro z hz hz0
      rw [Metric.mem_ball, Complex.dist_eq] at hz
      have h1 : |(z - w).im| ≤ ‖z - w‖ := Complex.abs_im_le_norm _
      have h2 : ‖w‖ = |w.im| := by
        rw [← Complex.re_add_im w, hre]
        simp
      rw [Complex.sub_im, hz0, zero_sub, abs_neg] at h1
      linarith
    obtain ⟨e', h1, h2, h3⟩ := exists_chart_of_forall e hq hV hwV
      ((Homeomorph.addRight (-w)).trans (Homeomorph.mulRight₀ Complex.I Complex.I_ne_zero))
      (K := K) (A := {z : ℂ | z.im = 0}) fun y hy hyV => by
        rw [hK y hy]
        change (e y).re = 0 ∨ (e y).im = 0 ↔ ((e y + -w) * Complex.I).im = 0
        have : ((e y + -w) * Complex.I).im = (e y).re := by simp [hre]
        rw [this]
        exact ⟨fun h => h.resolve_right (key _ hyV), Or.inl⟩
    refine ⟨e', h1, h2.trans ?_, h3⟩
    change (w + -w) * Complex.I = 0
    simp
  · -- `w` is on the real axis
    have key : ∀ z ∈ Metric.ball w ‖w‖, z.re ≠ 0 := by
      intro z hz hz0
      rw [Metric.mem_ball, Complex.dist_eq] at hz
      have h1 : |(z - w).re| ≤ ‖z - w‖ := Complex.abs_re_le_norm _
      have h2 : ‖w‖ = |w.re| := by
        rw [← Complex.re_add_im w, him]
        simp
      rw [Complex.sub_re, hz0, zero_sub, abs_neg] at h1
      linarith
    obtain ⟨e', h1, h2, h3⟩ := exists_chart_of_forall e hq hV hwV (Homeomorph.addRight (-w))
      (K := K) (A := {z : ℂ | z.im = 0}) fun y hy hyV => by
        rw [hK y hy]
        change (e y).re = 0 ∨ (e y).im = 0 ↔ (e y + -w).im = 0
        have : (e y + -w).im = (e y).im := by simp [him]
        rw [this]
        exact ⟨fun h => h.resolve_left (key _ hyV), Or.inr⟩
    refine ⟨e', h1, h2.trans ?_, h3⟩
    change w + -w = 0
    simp

/-- Resolving a crossing removes it and creates no other: on a Hausdorff space, the crossings
of the first resolution are the crossings of `K` other than `p`. -/
theorem IsResolution.isCrossing_left_iff {S : Type*} [TopologicalSpace S] [T2Space S]
    {M K K₁ K₂ : Set S} {p : S} (h : IsResolution M K p K₁ K₂) (q : S) :
    IsCrossing M K₁ q ↔ IsCrossing M K q ∧ q ≠ p := by
  obtain ⟨e, hp, hp0, hD, hM, hKe, hK₁e, -, hout, -⟩ := h
  have hclosed : IsClosed (e.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1}) :=
    (isCompact_square.image_of_continuousOn (e.continuousOn_symm.mono hD)).isClosed
  have hnot : ∀ x : S, x ∉ e.source → x ∉ e.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1} := by
    rintro _ hx ⟨z, hz, rfl⟩
    exact hx (e.map_target (hD hz))
  constructor
  · rintro ⟨hq₁, hqM, hcr⟩
    by_cases hqs : q ∈ e.source
    · exact (not_planarAt_line_and_cross
        (exists_line_chart_of_resolution one_ne_zero e hK₁e hq₁ hqs) hcr).elim
    · have hqD := hnot q hqs
      obtain ⟨e', h1, h2, h3⟩ := hcr
      refine ⟨⟨(mem_resolution_iff_of_notMem e hKe hK₁e hout hqD).1 hq₁, hqM,
        e'.restrOpen _ hclosed.isOpen_compl, ⟨h1, hqD⟩, h2, ?_⟩, ?_⟩
      · rw [image_inter_source_eq_iff]
        rintro y ⟨hy, hyD⟩
        exact (mem_resolution_iff_of_notMem e hKe hK₁e hout hyD).symm.trans
          ((image_inter_source_eq_iff e').1 h3 y hy)
      · rintro rfl
        exact hqs hp
  · rintro ⟨⟨hqK, hqM, hcr⟩, hqp⟩
    have hqs : q ∉ e.source := fun hqs =>
      not_planarAt_line_and_cross (planarAt_line_of_cross_chart e hKe hqs hqK fun h0 =>
        hqp (e.injOn hqs hp (h0.trans hp0.symm))) hcr
    have hq₁ : q ∈ K₁ := by
      have : q ∈ K₁ \ e.source := hout.symm ▸ ⟨hqK, hqs⟩
      exact this.1
    obtain ⟨-, htr⟩ := mem_and_exists_chart_of_resolution (T := ℂ) e hD hM hKe hK₁e hout hq₁
      (Or.inl hqs)
    obtain ⟨e', h1, h2, h3⟩ := hcr
    obtain ⟨e'', g1, g2, g3⟩ := htr e' _ h1 h3
    exact ⟨hq₁, hqM, e'', g1, g2.trans h2, g3⟩

/-- The same for the second resolution: its crossings are the crossings of `K` other than
`p`.  So each resolution has one crossing fewer than `K`. -/
theorem IsResolution.isCrossing_right_iff {S : Type*} [TopologicalSpace S] [T2Space S]
    {M K K₁ K₂ : Set S} {p : S} (h : IsResolution M K p K₁ K₂) (q : S) :
    IsCrossing M K₂ q ↔ IsCrossing M K q ∧ q ≠ p :=
  h.swap.isCrossing_left_iff q

/-! ### Immersed loops -/

/-- The diagrams of the source are curve diagrams, for loops in the plane: the image of an
immersed loop that avoids the marked points and whose only multiple points are transverse double
points is a curve diagram.  The loop is a `C¹` map `γ` of period `1` with nowhere vanishing
derivative; two parameters with the same image that do not differ by an integer have independent
velocities, and of three parameters with the same image two differ by an integer. -/
theorem isCurveDiagram_range_of_immersion {γ : ℝ → ℂ} {M : Set ℂ} (hγ : ContDiff ℝ 1 γ)
    (hper : Function.Periodic γ 1) (hM : ∀ t, γ t ∉ M) (himm : ∀ t, deriv γ t ≠ 0)
    (htrans : ∀ s t, γ s = γ t → (∀ n : ℤ, s - t ≠ n) →
      (deriv γ s * (starRingEnd ℂ) (deriv γ t)).im ≠ 0)
    (hdouble : ∀ r s t, γ r = γ s → γ s = γ t →
      (∃ n : ℤ, r - s = n) ∨ (∃ n : ℤ, s - t = n) ∨ ∃ n : ℤ, r - t = n) :
    IsCurveDiagram M (Set.range γ) :=
  isCurveDiagram_range_of_periodic hγ hper hM himm htrans hdouble

/-- The crossings of the image of such an immersed loop are its double points. -/
theorem isCrossing_range_iff_of_immersion {γ : ℝ → ℂ} {M : Set ℂ} (hγ : ContDiff ℝ 1 γ)
    (hper : Function.Periodic γ 1) (hM : ∀ t, γ t ∉ M) (himm : ∀ t, deriv γ t ≠ 0)
    (htrans : ∀ s t, γ s = γ t → (∀ n : ℤ, s - t ≠ n) →
      (deriv γ s * (starRingEnd ℂ) (deriv γ t)).im ≠ 0)
    (hdouble : ∀ r s t, γ r = γ s → γ s = γ t →
      (∃ n : ℤ, r - s = n) ∨ (∃ n : ℤ, s - t = n) ∨ ∃ n : ℤ, r - t = n) (p : ℂ) :
    IsCrossing M (Set.range γ) p ↔ ∃ s t, γ s = p ∧ γ t = p ∧ ∀ n : ℤ, s - t ≠ n := by
  constructor
  · rintro ⟨⟨t₀, rfl⟩, -, hcross⟩
    by_contra hcon
    refine not_planarAt_line_and_cross
      (planarAt_line_range_of_periodic hγ hper (himm t₀) fun s hs => ?_) hcross
    by_contra hs'
    exact hcon ⟨s, t₀, hs, rfl, fun n hn => hs' ⟨n, hn⟩⟩
  · rintro ⟨s, t, rfl, hst, hn⟩
    refine ⟨Set.mem_range_self s, hM s, planarAt_cross_range_of_periodic hγ hper hst
      (htrans s t hst.symm hn) fun r hr => ?_⟩
    rcases hdouble r s t hr hst.symm with h | ⟨n, h⟩ | h
    · exact Or.inl h
    · exact absurd h (hn n)
    · exact Or.inr h

/-- The figure-eight curve `t ↦ sin 2πt + i sin 4πt` is an immersed loop of this kind, so its
image is a curve diagram in the plane without marked points. -/
theorem isCurveDiagram_eightCurve :
    IsCurveDiagram (∅ : Set ℂ) (Set.range fun t : ℝ =>
      (Real.sin (2 * Real.pi * t) : ℂ) + (Real.sin (2 * (2 * Real.pi * t)) : ℂ) * Complex.I) :=
  isCurveDiagram_range_of_immersion contDiff_eightCurve eightCurve_periodic
    (fun _ => Set.notMem_empty _) deriv_eightCurve_ne_zero (fun _ _ => eightCurve_transverse)
    fun _ _ _ => eightCurve_no_triple

/-- The figure-eight has exactly one crossing, the origin. -/
theorem isCrossing_eightCurve_iff (p : ℂ) :
    IsCrossing (∅ : Set ℂ) (Set.range fun t : ℝ =>
      (Real.sin (2 * Real.pi * t) : ℂ) + (Real.sin (2 * (2 * Real.pi * t)) : ℂ) * Complex.I) p ↔
      p = 0 := by
  change IsCrossing (∅ : Set ℂ) (Set.range eightCurve) p ↔ p = 0
  rw [isCrossing_range_iff_of_immersion contDiff_eightCurve eightCurve_periodic
    (fun _ => Set.notMem_empty _) deriv_eightCurve_ne_zero (fun _ _ => eightCurve_transverse)
    fun _ _ _ => eightCurve_no_triple]
  constructor
  · rintro ⟨s, t, rfl, hst, hn⟩
    rcases eightCurve_eq_imp hst.symm with ⟨n, h⟩ | ⟨hs, -, -⟩
    · exact absurd h (hn n)
    · exact eightCurve_eq_zero hs
  · rintro rfl
    refine ⟨0, 1 / 2, eightCurve_zero, eightCurve_half, fun n hn => ?_⟩
    have h1 : (2 : ℝ) * n = -1 := by linarith
    have h2 : (2 : ℤ) * n = -1 := by exact_mod_cast h1
    omega

/-! ### A diagram has finitely many crossings -/

/-- The ray in the direction `u ≠ 0`, in coordinates: the points `z` with `z / u` real and
nonnegative. -/
theorem mem_star_singleton_iff {u z : ℂ} (hu : u ≠ 0) :
    z ∈ star {u} ↔ (z / u).im = 0 ∧ 0 ≤ (z / u).re := by
  constructor
  · rintro ⟨v, hv, t, ht, rfl⟩
    rw [Finset.mem_singleton] at hv
    subst hv
    rw [mul_div_cancel_right₀ _ hu]
    exact ⟨Complex.ofReal_im t, by simpa using ht⟩
  · rintro ⟨him, hre⟩
    refine ⟨u, Finset.mem_singleton_self u, (z / u).re, hre, ?_⟩
    have h : ((z / u).re : ℂ) = z / u := Complex.ext (by simp) (by simp [him])
    rw [h, div_mul_cancel₀ _ hu]

/-- A star with nonzero directions is a closed subset of the plane. -/
theorem isClosed_star {D : Finset ℂ} (hD : ∀ u ∈ D, u ≠ 0) : IsClosed (star D) := by
  have h : star D = ⋃ u ∈ D, star {u} := by
    ext z
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨u, hu, t, ht, rfl⟩
      exact ⟨u, hu, u, Finset.mem_singleton_self u, t, ht, rfl⟩
    · rintro ⟨u, hu, v, hv, t, ht, rfl⟩
      rw [Finset.mem_singleton] at hv
      subst hv
      exact ⟨v, hu, t, ht, rfl⟩
  rw [h]
  refine D.finite_toSet.isClosed_biUnion fun u hu => ?_
  have h' : star {u} = {z : ℂ | (z / u).im = 0 ∧ 0 ≤ (z / u).re} :=
    Set.ext fun z => mem_star_singleton_iff (hD u hu)
  rw [h']
  exact (isClosed_eq (Complex.continuous_im.comp (continuous_id.div_const u))
    continuous_const).inter
    (isClosed_le continuous_const (Complex.continuous_re.comp (continuous_id.div_const u)))

/-- In a chart in which `K` is a star, `K` is a line near each of its points other than the
centre of the chart. -/
theorem planarAt_line_of_star_chart {S : Type*} [TopologicalSpace S] {K : Set S}
    {dirs : Finset ℂ} (hdirs : ∀ u ∈ dirs, ‖u‖ = 1) (e : OpenPartialHomeomorph S ℂ)
    (hK : ∀ x ∈ e.source, (x ∈ K ↔ e x ∈ star dirs)) {q : S} (hq : q ∈ e.source) (hqK : q ∈ K)
    (hq0 : e q ≠ 0) : PlanarAt K q {z | z.im = 0} := by
  classical
  obtain ⟨u, hu, t, ht, hw⟩ := (hK q hq).1 hqK
  have hu0 : u ≠ 0 := fun h => by
    have := hdirs u hu
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have ht0 : 0 < t := lt_of_le_of_ne ht fun h => hq0 (by rw [hw, ← h]; simp)
  have hne : ∀ v ∈ dirs.erase u, v ≠ 0 := fun v hv h => by
    have := hdirs v (Finset.mem_of_mem_erase hv)
    rw [h, norm_zero] at this
    exact zero_ne_one this
  -- the point `e q` is on no other ray
  have hnot : e q ∉ star (dirs.erase u) := by
    rintro ⟨v, hv, s, hs, hsv⟩
    have hvu : v ≠ u := Finset.ne_of_mem_erase hv
    have hnorm : t = s := by
      have h1 : ‖(t : ℂ) * u‖ = ‖(s : ℂ) * v‖ := by rw [← hw, hsv]
      rw [norm_mul, norm_mul, hdirs u hu, hdirs v (Finset.mem_of_mem_erase hv), mul_one, mul_one,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht, Real.norm_of_nonneg hs] at h1
      exact h1
    apply hvu
    have h2 : (t : ℂ) * u = (t : ℂ) * v := by rw [← hw, hsv, hnorm]
    exact (mul_left_cancel₀ (by exact_mod_cast ht0.ne') h2).symm
  have hV : IsOpen (Metric.ball (e q) t ∩ (star (dirs.erase u))ᶜ) :=
    Metric.isOpen_ball.inter (isClosed_star hne).isOpen_compl
  obtain ⟨e', h1, h2, h3⟩ := exists_chart_of_forall e hq hV ⟨Metric.mem_ball_self ht0, hnot⟩
    ((Homeomorph.addRight (-(e q))).trans (Homeomorph.mulRight₀ u⁻¹ (inv_ne_zero hu0)))
    (K := K) (A := {z : ℂ | z.im = 0}) fun y hy hyV => by
      rw [hK y hy]
      change e y ∈ star dirs ↔ ((e y + -(e q)) * u⁻¹).im = 0
      constructor
      · rintro ⟨v, hv, s, hs, hsv⟩
        have hvu : v = u := by
          by_contra hvu
          exact hyV.2 ⟨v, Finset.mem_erase.2 ⟨hvu, hv⟩, s, hs, hsv⟩
        rw [hsv, hw, hvu]
        have : ((s : ℂ) * u + -((t : ℂ) * u)) * u⁻¹ = ((s - t : ℝ) : ℂ) := by
          rw [← neg_mul, ← add_mul, mul_inv_cancel_right₀ hu0]
          push_cast
          ring
        rw [this]
        exact Complex.ofReal_im _
      · intro him
        set r : ℝ := ((e y + -(e q)) * u⁻¹).re with hr
        have hr' : ((r : ℝ) : ℂ) = (e y + -(e q)) * u⁻¹ :=
          Complex.ext (by simp [hr]) (by simp [him])
        have hy' : e y = ((t + r : ℝ) : ℂ) * u := by
          have : e y = e q + (e y + -(e q)) * u⁻¹ * u := by
            rw [inv_mul_cancel_right₀ hu0]
            ring
          rw [this, ← hr', hw]
          push_cast
          ring
        refine ⟨u, hu, t + r, ?_, hy'⟩
        have hdist : ‖e y - e q‖ < t := by
          have := hyV.1
          rwa [Metric.mem_ball, Complex.dist_eq] at this
        have habs : |r| = ‖e y - e q‖ := by
          have h4 : e y - e q = (r : ℂ) * u := by
            rw [hr', inv_mul_cancel_right₀ hu0]
            ring
          rw [h4, norm_mul, hdirs u hu, mul_one, Complex.norm_real, Real.norm_eq_abs]
        have := abs_lt.1 (habs ▸ hdist)
        linarith [this.1]
  refine ⟨e', h1, h2.trans ?_, h3⟩
  change (e q + -(e q)) * u⁻¹ = 0
  simp

/-- Every point of a curve diagram has a neighbourhood that contains no crossing of the diagram
other than the point itself. -/
theorem IsCurveDiagram.exists_isOpen_forall_isCrossing {S : Type*} [TopologicalSpace S]
    {M K : Set S} (h : IsCurveDiagram M K) {p : S} (hp : p ∈ K) :
    ∃ U : Set S, IsOpen U ∧ p ∈ U ∧ ∀ q ∈ U, IsCrossing M K q → q = p := by
  by_cases hpM : p ∈ M
  · obtain ⟨dirs, -, hnorm, ⟨e, he, he0, heK⟩ | ⟨hpos, e, he, he0, heK⟩⟩ := h.marked p hp hpM
    · refine ⟨e.source, e.open_source, he, fun q hq hcr => ?_⟩
      by_contra hqp
      exact not_planarAt_line_and_cross (planarAt_line_of_star_chart hnorm e
        ((image_inter_source_eq_iff e).1 heK) hq hcr.1
        fun h0 => hqp (e.injOn hq he (h0.trans he0.symm))) hcr.2.2
    · -- a marked point on the boundary: the other points of the chart have planar charts
      have hV : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
      have hVX : {w : ℂ | 0 < w.im} ⊆ halfPlane := fun w hw => (le_of_lt hw : 0 ≤ w.im)
      refine ⟨e.source, e.open_source, he, fun q hq hcr => ?_⟩
      by_contra hqp
      have hK' := (image_inter_source_eq_iff e).1 heK
      have hmem : (e q : ℂ) ∈ star dirs := (hK' q hq).1 hcr.1
      have hne : (e q : ℂ) ≠ 0 := fun h0 =>
        hqp (e.injOn hq he (Subtype.ext (h0.trans he0.symm)))
      have him : 0 < (e q : ℂ).im := by
        obtain ⟨u, hu, t, ht, htu⟩ := hmem
        have ht0 : 0 < t := lt_of_le_of_ne ht fun h => hne (by rw [htu, ← h]; simp)
        rw [htu]
        simpa using mul_pos ht0 (hpos u hu)
      have h0 : (0 : ℂ) ∈ halfPlane := (le_refl _ : (0 : ℝ) ≤ (0 : ℂ).im)
      set e' := e.trans (subtypeChart halfPlane hV hVX ⟨0, h0⟩) with he'
      have hsrc : ∀ x, x ∈ e'.source ↔ x ∈ e.source ∧ 0 < (e x : ℂ).im := fun x => Iff.rfl
      exact not_planarAt_line_and_cross (planarAt_line_of_star_chart hnorm e'
        (fun x hx => hK' x ((hsrc x).1 hx).1) ((hsrc q).2 ⟨hq, him⟩) hcr.1 hne) hcr.2.2
  · rcases h.unmarked p hp hpM with ⟨e, he, he0, heK⟩ | ⟨e, he, he0, heK⟩
    · refine ⟨e.source, e.open_source, he, fun q hq hcr => ?_⟩
      have hK' := (image_inter_source_eq_iff e).1 heK
      have him : (e q).im = 0 := (hK' q hq).1 hcr.1
      obtain ⟨e', h1, h2, h3⟩ := exists_chart_of_forall e hq isOpen_univ (Set.mem_univ _)
        (Homeomorph.addRight (-(e q))) (K := K) (A := {z : ℂ | z.im = 0}) fun y hy _ => by
          rw [hK' y hy]
          change (e y).im = 0 ↔ (e y + -(e q)).im = 0
          simp [him]
      exact (not_planarAt_line_and_cross ⟨e', h1, h2.trans (add_neg_cancel (e q)), h3⟩
        hcr.2.2).elim
    · refine ⟨e.source, e.open_source, he, fun q hq hcr => ?_⟩
      by_contra hqp
      exact not_planarAt_line_and_cross (planarAt_line_of_cross_chart e heK hq hcr.1
        fun h0 => hqp (e.injOn hq he (h0.trans he0.symm))) hcr.2.2

/-- A curve diagram has finitely many crossings. -/
theorem IsCurveDiagram.finite_setOf_isCrossing {S : Type*} [TopologicalSpace S] {M K : Set S}
    (h : IsCurveDiagram M K) : {p : S | IsCrossing M K p}.Finite := by
  choose U hU hpU hcr using fun p (hp : p ∈ K) => h.exists_isOpen_forall_isCrossing hp
  obtain ⟨t, ht⟩ := h.isCompact.elim_nhds_subcover' U fun p hp => (hU p hp).mem_nhds (hpU p hp)
  refine (t.finite_toSet.image Subtype.val).subset fun q hq => ?_
  obtain ⟨x, hx, hqx⟩ := Set.mem_iUnion₂.1 (ht hq.1)
  exact ⟨x, hx, (hcr x x.2 q hqx hq).symm⟩

/-- A curve diagram is a line in a planar chart at all but finitely many of its points: it has
finitely many marked points and crossings, and at every other point it is a line.  So it is the
image of finitely many loops and arcs. -/
theorem IsCurveDiagram.finite_setOf_marked_or_isCrossing {S : Type*} [TopologicalSpace S]
    {M K : Set S} (h : IsCurveDiagram M K) :
    {p : S | p ∈ K ∩ M ∨ IsCrossing M K p}.Finite ∧
      ∀ p ∈ K, ¬ (p ∈ K ∩ M ∨ IsCrossing M K p) → PlanarAt K p {z | z.im = 0} := by
  refine ⟨h.finite_marked.union h.finite_setOf_isCrossing, fun p hp hnot => ?_⟩
  rw [not_or] at hnot
  have hpM : p ∉ M := fun hpM => hnot.1 ⟨hp, hpM⟩
  exact (h.unmarked p hp hpM).resolve_right fun hc => hnot.2 ⟨hp, hpM, hc⟩

/-! ### Diagrams are local: disjoint unions -/

/-- Whether `K` has a given planar chart at `p` depends only on `K` near `p`. -/
theorem planarAt_of_inter_eq {S : Type*} [TopologicalSpace S] {K K' U : Set S} {p : S}
    {A : Set ℂ} (hU : IsOpen U) (hp : p ∈ U) (h : K ∩ U = K' ∩ U) (hK : PlanarAt K p A) :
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

/-- Whether `K` has a given half-planar chart at `p` depends only on `K` near `p`. -/
theorem halfPlanarAt_of_inter_eq {S : Type*} [TopologicalSpace S] {K K' U : Set S} {p : S}
    {A : Set ℂ} (hU : IsOpen U) (hp : p ∈ U) (h : K ∩ U = K' ∩ U) (hK : HalfPlanarAt K p A) :
    HalfPlanarAt K' p A := by
  obtain ⟨e, hpe, hp0, hKe⟩ := hK
  rw [image_inter_source_eq_iff] at hKe
  refine ⟨e.restrOpen U hU, ⟨hpe, hp⟩, hp0, ?_⟩
  rw [image_inter_source_eq_iff]
  rintro x ⟨hx, hxU⟩
  have h1 : x ∈ K' ↔ x ∈ K := by
    have h2 : x ∈ K ∩ U ↔ x ∈ K' ∩ U := by rw [h]
    exact ⟨fun hx' => (h2.2 ⟨hx', hxU⟩).1, fun hx' => (h2.1 ⟨hx', hxU⟩).1⟩
  exact h1.trans (hKe x hx)

/-- A curve diagram stays one when a closed set that does not meet it is added, if the added set
is itself a curve diagram: on a Hausdorff space the union of two disjoint curve diagrams is a
curve diagram. -/
theorem IsCurveDiagram.union_of_disjoint {S : Type*} [TopologicalSpace S] [T2Space S]
    {M K₁ K₂ : Set S} (h₁ : IsCurveDiagram M K₁) (h₂ : IsCurveDiagram M K₂)
    (hd : Disjoint K₁ K₂) : IsCurveDiagram M (K₁ ∪ K₂) := by
  have key : ∀ {K K' : Set S}, IsCurveDiagram M K → IsCurveDiagram M K' → Disjoint K K' →
      (∀ p ∈ K, p ∉ M → PlanarAt (K ∪ K') p {z | z.im = 0} ∨ PlanarAt (K ∪ K') p cross) ∧
      ∀ p ∈ K, p ∈ M → ∃ dirs : Finset ℂ, dirs.Nonempty ∧ (∀ u ∈ dirs, ‖u‖ = 1) ∧
        (PlanarAt (K ∪ K') p (star dirs) ∨
          ((∀ u ∈ dirs, 0 < u.im) ∧ HalfPlanarAt (K ∪ K') p (star dirs))) := by
    intro K K' hK hK' hdisj
    have hU : IsOpen K'ᶜ := hK'.isCompact.isClosed.isOpen_compl
    have heq : K ∩ K'ᶜ = (K ∪ K') ∩ K'ᶜ := by
      rw [Set.union_inter_distrib_right, Set.inter_compl_self, Set.union_empty]
    have hmem : ∀ p ∈ K, p ∈ K'ᶜ := fun p hp hp' => Set.disjoint_left.1 hdisj hp hp'
    refine ⟨fun p hp hpM => ?_, fun p hp hpM => ?_⟩
    · exact (hK.unmarked p hp hpM).imp (planarAt_of_inter_eq hU (hmem p hp) heq)
        (planarAt_of_inter_eq hU (hmem p hp) heq)
    · obtain ⟨dirs, hne, hnorm, hch⟩ := hK.marked p hp hpM
      exact ⟨dirs, hne, hnorm, hch.imp (planarAt_of_inter_eq hU (hmem p hp) heq)
        fun h' => ⟨h'.1, halfPlanarAt_of_inter_eq hU (hmem p hp) heq h'.2⟩⟩
  have k₁ := key h₁ h₂ hd
  have k₂ := key h₂ h₁ hd.symm
  rw [Set.union_comm K₂ K₁] at k₂
  refine ⟨h₁.isCompact.union h₂.isCompact, fun p hp hpM => ?_, fun p hp hpM => ?_,
    by rw [Set.union_inter_distrib_right]; exact h₁.finite_marked.union h₂.finite_marked⟩
  · exact hp.elim (fun hp => k₁.1 p hp hpM) fun hp => k₂.1 p hp hpM
  · exact hp.elim (fun hp => k₁.2 p hp hpM) fun hp => k₂.2 p hp hpM

/-- On a Hausdorff space the union of two curve diagrams in general position is a curve
diagram: if every common point of the two is unmarked and has a planar chart in which the first
diagram is the real axis and the second the imaginary axis, then the union is a curve diagram
and every common point is a crossing of it.  Near a point of only one of the two the union is
that diagram. -/
theorem IsCurveDiagram.union_of_transverse {S : Type*} [TopologicalSpace S] [T2Space S]
    {M K₁ K₂ : Set S} (h₁ : IsCurveDiagram M K₁) (h₂ : IsCurveDiagram M K₂)
    (h : ∀ p ∈ K₁ ∩ K₂, p ∉ M ∧ ∃ e : OpenPartialHomeomorph S ℂ, p ∈ e.source ∧ e p = 0 ∧
      e '' (K₁ ∩ e.source) = {z | z.im = 0} ∩ e.target ∧
      e '' (K₂ ∩ e.source) = {z | z.re = 0} ∩ e.target) :
    IsCurveDiagram M (K₁ ∪ K₂) ∧ ∀ p ∈ K₁ ∩ K₂, IsCrossing M (K₁ ∪ K₂) p := by
  have hcross : ∀ p ∈ K₁ ∩ K₂, IsCrossing M (K₁ ∪ K₂) p := by
    intro p hp
    obtain ⟨hpM, e, hpe, hp0, e₁, e₂⟩ := h p hp
    refine ⟨Or.inl hp.1, hpM, e, hpe, hp0, ?_⟩
    rw [image_inter_source_eq_iff] at e₁ e₂ ⊢
    intro x hx
    rw [Set.mem_union, e₁ x hx, e₂ x hx]
    exact or_comm
  have key : ∀ {K K' : Set S}, IsCurveDiagram M K → IsCurveDiagram M K' →
      (∀ p ∈ K, p ∉ K' → p ∉ M →
        PlanarAt (K ∪ K') p {z | z.im = 0} ∨ PlanarAt (K ∪ K') p cross) ∧
      ∀ p ∈ K, p ∉ K' → p ∈ M → ∃ dirs : Finset ℂ, dirs.Nonempty ∧ (∀ u ∈ dirs, ‖u‖ = 1) ∧
        (PlanarAt (K ∪ K') p (star dirs) ∨
          ((∀ u ∈ dirs, 0 < u.im) ∧ HalfPlanarAt (K ∪ K') p (star dirs))) := by
    intro K K' hK hK'
    have hU : IsOpen K'ᶜ := hK'.isCompact.isClosed.isOpen_compl
    have heq : K ∩ K'ᶜ = (K ∪ K') ∩ K'ᶜ := by
      rw [Set.union_inter_distrib_right, Set.inter_compl_self, Set.union_empty]
    refine ⟨fun p hp hp' hpM => ?_, fun p hp hp' hpM => ?_⟩
    · exact (hK.unmarked p hp hpM).imp (planarAt_of_inter_eq hU hp' heq)
        (planarAt_of_inter_eq hU hp' heq)
    · obtain ⟨dirs, hne, hnorm, hch⟩ := hK.marked p hp hpM
      exact ⟨dirs, hne, hnorm, hch.imp (planarAt_of_inter_eq hU hp' heq)
        fun h' => ⟨h'.1, halfPlanarAt_of_inter_eq hU hp' heq h'.2⟩⟩
  have k₁ := key h₁ h₂
  have k₂ := key h₂ h₁
  rw [Set.union_comm K₂ K₁] at k₂
  refine ⟨⟨h₁.isCompact.union h₂.isCompact, fun p hp hpM => ?_, fun p hp hpM => ?_,
    by rw [Set.union_inter_distrib_right]; exact h₁.finite_marked.union h₂.finite_marked⟩,
    hcross⟩
  · by_cases hp₁ : p ∈ K₁
    · by_cases hp₂ : p ∈ K₂
      · exact Or.inr (hcross p ⟨hp₁, hp₂⟩).2.2
      · exact k₁.1 p hp₁ hp₂ hpM
    · exact k₂.1 p (hp.resolve_left hp₁) hp₁ hpM
  · by_cases hp₁ : p ∈ K₁
    · by_cases hp₂ : p ∈ K₂
      · exact absurd hpM (h p ⟨hp₁, hp₂⟩).1
      · exact k₁.2 p hp₁ hp₂ hpM
    · exact k₂.2 p (hp.resolve_left hp₁) hp₁ hpM

/-- A curve diagram is a finite collection of curves: it has only finitely many parts that are
closed and have closed complement in it, the unions of its components, and each of these parts
is a curve diagram. -/
theorem IsCurveDiagram.finite_setOf_isCurveDiagram_part {S : Type*} [TopologicalSpace S]
    {M K : Set S} (hK : IsCurveDiagram M K) :
    {A : Set S | A ⊆ K ∧ IsClosed A ∧ IsClosed (K \ A)}.Finite ∧
      ∀ A : Set S, A ⊆ K → IsClosed A → IsClosed (K \ A) → IsCurveDiagram M A :=
  ⟨hK.finite_setOf_isClosed_diff, fun _ hA hc hd => hK.of_isClosed_diff hA hc hd⟩

/-! ### Immersed arcs -/

/-- The diagrams of the source are curve diagrams, for arcs in the plane: the image of an
immersed arc that ends at marked points, avoids the marked points otherwise, and whose only
multiple points are transverse double points is a curve diagram.  The arc is the restriction to
`[a, b]` of a `C¹` map `γ` with nonvanishing derivative; two different parameters with the same
image have independent velocities, and no three parameters have the same image. -/
theorem isCurveDiagram_image_Icc_of_immersion {γ : ℝ → ℂ} {M : Set ℂ} {a b : ℝ} (hab : a < b)
    (hγ : ContDiff ℝ 1 γ) (ha : γ a ∈ M) (hb : γ b ∈ M) (hM : ∀ t ∈ Set.Ioo a b, γ t ∉ M)
    (himm : ∀ t ∈ Set.Icc a b, deriv γ t ≠ 0)
    (htrans : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, γ s = γ t → s ≠ t →
      (deriv γ s * (starRingEnd ℂ) (deriv γ t)).im ≠ 0)
    (hdouble : ∀ r ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, γ r = γ s → γ s = γ t →
      r = s ∨ s = t ∨ r = t) :
    IsCurveDiagram M (γ '' Set.Icc a b) :=
  isCurveDiagram_image_Icc hab hγ ha hb hM himm htrans hdouble

/-- An arc ends at marked points: if the initial point of an immersed arc is not marked, and
the arc does not return to it, then the image of the arc is not a curve diagram. -/
theorem not_isCurveDiagram_image_Icc_of_notMem {γ : ℝ → ℂ} {M : Set ℂ} {a b : ℝ} (hab : a < b)
    (hγ : ContDiff ℝ 1 γ) (ha : γ a ∉ M) (himm : deriv γ a ≠ 0)
    (h : ∀ s ∈ Set.Icc a b, γ s = γ a → s = a) : ¬ IsCurveDiagram M (γ '' Set.Icc a b) := by
  intro hK
  have hray := planarAt_star_image_Icc_left hγ hab himm h
  rcases hK.unmarked (γ a) (Set.mem_image_of_mem γ ⟨le_rfl, hab.le⟩) ha with hline | hcross
  · rw [← star_pair] at hline
    have := card_eq_of_planarAt_star (by simp) (by simp) hray hline
    rw [Finset.card_singleton, Finset.card_pair (by norm_num)] at this
    norm_num at this
  · rw [← star_four] at hcross
    have hcard : ({1, Complex.I, -1, -Complex.I} : Finset ℂ).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
      · norm_num [Complex.ext_iff]
      · norm_num [Complex.ext_iff]
      · norm_num [Complex.ext_iff]
    have := card_eq_of_planarAt_star (by simp) (by simp) hray hcross
    rw [Finset.card_singleton, hcard] at this
    norm_num at this

/-- The crossings of the image of such an immersed arc are its double points. -/
theorem isCrossing_image_Icc_iff_of_immersion {γ : ℝ → ℂ} {M : Set ℂ} {a b : ℝ} (hab : a < b)
    (hγ : ContDiff ℝ 1 γ) (ha : γ a ∈ M) (hb : γ b ∈ M) (hM : ∀ t ∈ Set.Ioo a b, γ t ∉ M)
    (himm : ∀ t ∈ Set.Icc a b, deriv γ t ≠ 0)
    (htrans : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, γ s = γ t → s ≠ t →
      (deriv γ s * (starRingEnd ℂ) (deriv γ t)).im ≠ 0)
    (hdouble : ∀ r ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, γ r = γ s → γ s = γ t →
      r = s ∨ s = t ∨ r = t) (p : ℂ) :
    IsCrossing M (γ '' Set.Icc a b) p ↔
      ∃ s ∈ Set.Ioo a b, ∃ t ∈ Set.Ioo a b, s ≠ t ∧ γ s = p ∧ γ t = p := by
  have hint : ∀ s ∈ Set.Icc a b, γ s ∉ M → s ∈ Set.Ioo a b := by
    intro s hs hsM
    refine ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩
    · rintro rfl
      exact hsM ha
    · rintro rfl
      exact hsM hb
  constructor
  · rintro ⟨⟨t₀, ht₀, rfl⟩, hpM, hcross⟩
    have ht₀' := hint t₀ ht₀ hpM
    by_contra hcon
    refine not_planarAt_line_and_cross
      (planarAt_line_image_Icc hγ ht₀' (himm t₀ ht₀) fun s hs hsp => ?_) hcross
    by_contra hne
    exact hcon ⟨s, hint s hs (hsp ▸ hpM), t₀, ht₀', hne, hsp, rfl⟩
  · rintro ⟨s, hs, t, ht, hne, rfl, hst⟩
    have hs' := Set.Ioo_subset_Icc_self hs
    have ht' := Set.Ioo_subset_Icc_self ht
    refine ⟨Set.mem_image_of_mem γ hs', hM s hs, planarAt_cross_image_Icc hγ hs ht hst
      (htrans s hs' t ht' hst.symm hne) fun r hr hrp => ?_⟩
    rcases hdouble r hr s hs' t ht' hrp hst.symm with h | h | h
    · exact Or.inl h
    · exact absurd h hne
    · exact Or.inr h

/-- The nodal cubic `t ↦ (t² - 1) + i t (t² - 1)` is at `3 - 6i` at the parameter `-2`. -/
theorem nodalCubic_neg_two : nodalCubic (-2) = 3 - 6 * Complex.I := by
  apply Complex.ext <;> simp [nodalCubic] <;> norm_num

/-- The nodal cubic `t ↦ (t² - 1) + i t (t² - 1)` is at `3 + 6i` at the parameter `2`. -/
theorem nodalCubic_two : nodalCubic 2 = 3 + 6 * Complex.I := by
  apply Complex.ext <;> simp [nodalCubic] <;> norm_num

/-- The arc of the nodal cubic `t ↦ (t² - 1) + i t (t² - 1)` between the parameters `-2` and
`2`, with its two end points `3 - 6i` and `3 + 6i` marked, is an immersed arc of this kind, so
it is a curve diagram; it is no longer one if only the final point is marked. -/
theorem isCurveDiagram_nodalCubic :
    IsCurveDiagram {3 - 6 * Complex.I, 3 + 6 * Complex.I}
        ((fun t : ℝ => ((t ^ 2 - 1 : ℝ) : ℂ) + ((t * (t ^ 2 - 1) : ℝ) : ℂ) * Complex.I) ''
          Set.Icc (-2) 2) ∧
      ¬ IsCurveDiagram {3 + 6 * Complex.I}
        ((fun t : ℝ => ((t ^ 2 - 1 : ℝ) : ℂ) + ((t * (t ^ 2 - 1) : ℝ) : ℂ) * Complex.I) ''
          Set.Icc (-2) 2) := by
  rw [← nodalCubic_neg_two, ← nodalCubic_two]
  change IsCurveDiagram {nodalCubic (-2), nodalCubic 2} (nodalCubic '' Set.Icc (-2) 2) ∧
    ¬ IsCurveDiagram {nodalCubic 2} (nodalCubic '' Set.Icc (-2) 2)
  refine ⟨isCurveDiagram_image_Icc_of_immersion (by norm_num) contDiff_nodalCubic (by simp)
    (by simp) (fun t ht => nodalCubic_notMem ht) (fun t _ => deriv_nodalCubic_ne_zero t)
    (fun s _ t _ => nodalCubic_transverse) (fun r _ s _ t _ => nodalCubic_no_triple),
    not_isCurveDiagram_image_Icc_of_notMem (by norm_num) contDiff_nodalCubic ?_
      (deriv_nodalCubic_ne_zero _) fun s hs h => ?_⟩
  · intro h
    rcases nodalCubic_eq_imp (Set.mem_singleton_iff.1 h) with h1 | ⟨h1, -⟩ <;> norm_num at h1
  · rcases nodalCubic_eq_imp h with h1 | ⟨h1, h2⟩
    · exact h1
    · have : s = 2 := by linarith
      rw [this] at h1
      norm_num at h1

/-- The arc of the nodal cubic has exactly one crossing, the origin. -/
theorem isCrossing_nodalCubic_iff (p : ℂ) :
    IsCrossing {3 - 6 * Complex.I, 3 + 6 * Complex.I}
        ((fun t : ℝ => ((t ^ 2 - 1 : ℝ) : ℂ) + ((t * (t ^ 2 - 1) : ℝ) : ℂ) * Complex.I) ''
          Set.Icc (-2) 2) p ↔ p = 0 := by
  rw [← nodalCubic_neg_two, ← nodalCubic_two]
  change IsCrossing {nodalCubic (-2), nodalCubic 2} (nodalCubic '' Set.Icc (-2) 2) p ↔ p = 0
  rw [isCrossing_image_Icc_iff_of_immersion (by norm_num) contDiff_nodalCubic (by simp)
    (by simp) (fun t ht => nodalCubic_notMem ht) (fun t _ => deriv_nodalCubic_ne_zero t)
    (fun s _ t _ => nodalCubic_transverse) (fun r _ s _ t _ => nodalCubic_no_triple)]
  constructor
  · rintro ⟨s, -, t, -, hne, rfl, hst⟩
    rcases nodalCubic_eq_imp hst.symm with h | ⟨h, -⟩
    · exact absurd h hne
    · have h1 : (s - 1) * (s + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.1 h1 with h2 | h2
      · rw [show s = 1 by linarith]
        exact nodalCubic_one
      · rw [show s = -1 by linarith]
        exact nodalCubic_neg_one
  · rintro rfl
    exact ⟨1, by norm_num, -1, by norm_num, by norm_num, nodalCubic_one, nodalCubic_neg_one⟩

/-! ### Existence of resolutions -/

/-- Every crossing can be resolved: if the set of marked points is closed, a crossing `p` of `K`
has a pair of resolutions.  A chart in which `K` is a cross near `p` is rescaled until the
closed square fits into it and misses the images of the marked points; then the cross is
replaced by its two smoothings inside the chart. -/
theorem IsCrossing.exists_isResolution {S : Type*} [TopologicalSpace S] {M K : Set S} {p : S}
    (hM : IsClosed M) (h : IsCrossing M K p) : ∃ K₁ K₂ : Set S, IsResolution M K p K₁ K₂ := by
  obtain ⟨-, hpM, e, hpe, hp0, hK⟩ := h
  -- the part of the chart that avoids the marked points
  have hV : IsOpen (e '' (e.source \ M)) :=
    e.isOpen_image_of_subset_source (e.open_source.sdiff hM) Set.sdiff_subset
  have h0V : (0 : ℂ) ∈ e '' (e.source \ M) := ⟨p, ⟨hpe, hpM⟩, hp0⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hV 0 h0V
  have hr : (0 : ℝ) < ρ / 2 := by positivity
  have hrc : ((ρ / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  -- a point of the square of size `ρ / 2` is the image of a point that is not marked
  have hsq : ∀ z : ℂ, |z.re| + |z.im| ≤ 1 →
      ((ρ / 2 : ℝ) : ℂ) * z ∈ e '' (e.source \ M) := by
    intro z hz
    refine hball ?_
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    have h1 : ‖z‖ ≤ 1 := (Complex.norm_le_abs_re_add_abs_im z).trans hz
    nlinarith
  -- the rescaled chart
  let φ : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ ((ρ / 2 : ℝ) : ℂ) hrc).symm
  have hφ : ∀ z : ℂ, ((ρ / 2 : ℝ) : ℂ) * φ z = z := fun z =>
    (Homeomorph.mulLeft₀ ((ρ / 2 : ℝ) : ℂ) hrc).apply_symm_apply z
  have hφcross : ∀ z : ℂ, φ z ∈ cross ↔ z ∈ cross := by
    intro z
    have hz : z = ((ρ / 2 : ℝ) : ℂ) * φ z := (hφ z).symm
    constructor
    · rintro (h1 | h1)
      · left
        rw [hz, Complex.re_ofReal_mul, h1, mul_zero]
      · right
        rw [hz, Complex.im_ofReal_mul, h1, mul_zero]
    · rintro (h1 | h1)
      · left
        rw [hz, Complex.re_ofReal_mul] at h1
        exact (mul_eq_zero.1 h1).resolve_left hr.ne'
      · right
        rw [hz, Complex.im_ofReal_mul] at h1
        exact (mul_eq_zero.1 h1).resolve_left hr.ne'
  let e' : OpenPartialHomeomorph S ℂ := e.transHomeomorph φ
  have hsource : e'.source = e.source := rfl
  have htarget : ∀ z : ℂ, z ∈ e'.target ↔ ((ρ / 2 : ℝ) : ℂ) * z ∈ e.target := fun z => Iff.rfl
  have hval : ∀ x : S, e' x = φ (e x) := fun x => rfl
  have hK' : ∀ x ∈ e'.source, (x ∈ K ↔ e' x ∈ cross) := by
    intro x hx
    rw [hval, hφcross]
    exact (image_inter_source_eq_iff e).1 hK x hx
  -- the resolutions
  have key : ∀ ε : ℝ, ∃ K₁ : Set S, e' '' (K₁ ∩ e'.source) = smoothing ε ∩ e'.target ∧
      K₁ \ e'.source = K \ e'.source := by
    intro ε
    refine ⟨(K \ e'.source) ∪ e'.symm '' (smoothing ε ∩ e'.target), ?_, ?_⟩
    · rw [image_inter_source_eq_iff]
      intro x hx
      constructor
      · rintro (⟨-, hx'⟩ | ⟨z, ⟨hz, hzt⟩, rfl⟩)
        · exact absurd hx hx'
        · rwa [e'.right_inv hzt]
      · intro hxs
        exact Or.inr ⟨e' x, ⟨hxs, e'.map_source hx⟩, e'.left_inv hx⟩
    · ext x
      constructor
      · rintro ⟨hx | ⟨z, ⟨-, hzt⟩, rfl⟩, hx'⟩
        · exact hx
        · exact absurd (e'.map_target hzt) hx'
      · exact fun hx => ⟨Or.inl hx, hx.2⟩
  obtain ⟨K₁, hK₁, hK₁'⟩ := key 1
  obtain ⟨K₂, hK₂, hK₂'⟩ := key (-1)
  refine ⟨K₁, K₂, e', hpe, ?_, ?_, ?_, (image_inter_source_eq_iff e').2 hK', hK₁, hK₂, hK₁', hK₂'⟩
  · rw [hval, hp0]
    have := hφ 0
    exact (mul_eq_zero.1 this).resolve_left hrc
  · intro z hz
    rw [htarget]
    obtain ⟨x, ⟨hx, -⟩, hxz⟩ := hsq z hz
    rw [← hxz]
    exact e.map_source hx
  · rintro x ⟨hx, hxM⟩
    by_contra hle
    obtain ⟨y, ⟨hy, hyM⟩, hyx⟩ := hsq (e' x) (not_lt.1 hle)
    rw [hval, hφ] at hyx
    exact hyM (e.injOn hy hx hyx ▸ hxM)

/-- Resolving a crossing of a curve diagram: on a Hausdorff space with a closed set of marked
points, each crossing `p` of a curve diagram `K` has a pair of resolutions; both are curve
diagrams, and their crossings are the crossings of `K` other than `p`. -/
theorem IsCurveDiagram.exists_isResolution {S : Type*} [TopologicalSpace S] [T2Space S]
    {M K : Set S} {p : S} (hM : IsClosed M) (hK : IsCurveDiagram M K) (hp : IsCrossing M K p) :
    ∃ K₁ K₂ : Set S, IsResolution M K p K₁ K₂ ∧ IsCurveDiagram M K₁ ∧ IsCurveDiagram M K₂ ∧
      (∀ q, IsCrossing M K₁ q ↔ IsCrossing M K q ∧ q ≠ p) ∧
      ∀ q, IsCrossing M K₂ q ↔ IsCrossing M K q ∧ q ≠ p := by
  obtain ⟨K₁, K₂, h⟩ := hp.exists_isResolution hM
  exact ⟨K₁, K₂, h, (isCurveDiagram_of_isResolution h hK).1,
    (isCurveDiagram_of_isResolution h hK).2, h.isCrossing_left_iff, h.isCrossing_right_iff⟩

/-- The figure-eight curve can be resolved at its crossing, and its two resolutions are curve
diagrams without crossings. -/
theorem exists_isResolution_eightCurve :
    ∃ K₁ K₂ : Set ℂ, IsResolution ∅ (Set.range fun t : ℝ =>
        (Real.sin (2 * Real.pi * t) : ℂ) + (Real.sin (2 * (2 * Real.pi * t)) : ℂ) * Complex.I)
        0 K₁ K₂ ∧
      (IsCurveDiagram ∅ K₁ ∧ ∀ q, ¬ IsCrossing ∅ K₁ q) ∧
      IsCurveDiagram ∅ K₂ ∧ ∀ q, ¬ IsCrossing ∅ K₂ q := by
  obtain ⟨K₁, K₂, h, h₁, h₂, hc₁, hc₂⟩ := isCurveDiagram_eightCurve.exists_isResolution
    isClosed_empty ((isCrossing_eightCurve_iff 0).2 rfl)
  refine ⟨K₁, K₂, h, ⟨h₁, fun q hq => ?_⟩, h₂, fun q hq => ?_⟩
  · exact ((hc₁ q).1 hq).2 ((isCrossing_eightCurve_iff q).1 ((hc₁ q).1 hq).1)
  · exact ((hc₂ q).1 hq).2 ((isCrossing_eightCurve_iff q).1 ((hc₂ q).1 hq).1)

/-! ### Resolutions in a rescaled chart -/

/-- Multiplication by a nonzero complex number `c` is the end of an isotopy of the sphere that
fixes `0` and `∞`: every subset `A ∪ {∞}` is ambient isotopic to `c A ∪ {∞}` on the sphere
marked at `0` and `∞`. -/
theorem ambientIsotopic_sphere_mul {c : ℂ} (hc : c ≠ 0) (A : Set ℂ) :
    AmbientIsotopic ({((0 : ℂ) : OnePoint ℂ), ∞} : Set (OnePoint ℂ)) ((↑) '' A ∪ {∞})
      ((↑) '' ((fun z : ℂ => c * z) '' A) ∪ {∞}) := by
  obtain ⟨h, hcont, h0, hzero, hinf, h1⟩ := exists_isotopy_mul hc
  refine ⟨h, hcont, h0, ?_, ?_⟩
  · rintro t x (rfl | rfl)
    · exact hzero t
    · exact hinf t
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      induction x using OnePoint.rec with
      | infty =>
        rw [hinf 1]
        exact infty_mem_image_coe_union_infty
      | coe z =>
        rw [h1, coe_mem_image_coe_union_infty]
        exact ⟨z, coe_mem_image_coe_union_infty.1 hx, rfl⟩
    · intro hy
      induction y using OnePoint.rec with
      | infty => exact ⟨∞, infty_mem_image_coe_union_infty, hinf 1⟩
      | coe w =>
        obtain ⟨a, ha, rfl⟩ := coe_mem_image_coe_union_infty.1 hy
        exact ⟨(a : OnePoint ℂ), coe_mem_image_coe_union_infty.2 ha, h1 a⟩

/-- The size of the square does not matter, on the sphere: for a real number `c ≠ 0`, resolving
the two great circles through `0` and `∞` at `0` in the chart `z ↦ z / c` gives the two
smoothings of the cross scaled by `c`, and each of them is ambient isotopic to the smoothing
with the same sign that the chart `z ↦ z` gives. -/
theorem isResolution_sphere_cross_scaled {c : ℝ} (hc : c ≠ 0) :
    IsResolution (∅ : Set (OnePoint ℂ)) ((↑) '' cross ∪ {∞}) ((0 : ℂ) : OnePoint ℂ)
        ((↑) '' ((fun z : ℂ => (c : ℂ) * z) '' smoothing 1) ∪ {∞})
        ((↑) '' ((fun z : ℂ => (c : ℂ) * z) '' smoothing (-1)) ∪ {∞}) ∧
      AmbientIsotopic (∅ : Set (OnePoint ℂ)) ((↑) '' smoothing 1 ∪ {∞})
        ((↑) '' ((fun z : ℂ => (c : ℂ) * z) '' smoothing 1) ∪ {∞}) ∧
      AmbientIsotopic (∅ : Set (OnePoint ℂ)) ((↑) '' smoothing (-1) ∪ {∞})
        ((↑) '' ((fun z : ℂ => (c : ℂ) * z) '' smoothing (-1)) ∪ {∞}) := by
  have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
  refine ⟨?_, (ambientIsotopic_sphere_mul hcc _).mono (Set.empty_subset _),
    (ambientIsotopic_sphere_mul hcc _).mono (Set.empty_subset _)⟩
  let φ : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ (c : ℂ) hcc).symm
  have hφ : ∀ z : ℂ, (c : ℂ) * φ z = z := fun z =>
    (Homeomorph.mulLeft₀ (c : ℂ) hcc).apply_symm_apply z
  have hφ' : ∀ z : ℂ, φ ((c : ℂ) * z) = z := fun z =>
    (Homeomorph.mulLeft₀ (c : ℂ) hcc).symm_apply_apply z
  have hval : ∀ z : ℂ, finiteChart.transHomeomorph φ (z : OnePoint ℂ) = φ z := fun z => by
    change φ (finiteChart (z : OnePoint ℂ)) = φ z
    rw [finiteChart_coe]
  have key : ∀ A : Set ℂ, finiteChart.transHomeomorph φ ''
      (((↑) '' ((fun z : ℂ => (c : ℂ) * z) '' A) ∪ {∞} : Set (OnePoint ℂ)) ∩
        (finiteChart.transHomeomorph φ).source) = A ∩ (finiteChart.transHomeomorph φ).target := by
    intro A
    rw [image_inter_source_eq_iff]
    intro x hx
    obtain ⟨z, rfl⟩ := exists_coe_of_mem_finiteChart_source hx
    rw [hval, coe_mem_image_coe_union_infty]
    constructor
    · rintro ⟨a, ha, rfl⟩
      change φ ((c : ℂ) * a) ∈ A
      rwa [hφ']
    · intro hz
      exact ⟨φ z, hz, hφ z⟩
  have hcross : (fun z : ℂ => (c : ℂ) * z) '' cross = cross := by
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      rcases ha with ha | ha
      · exact Or.inl (by simp [ha])
      · exact Or.inr (by simp [ha])
    · intro hz
      refine ⟨φ z, ?_, hφ z⟩
      have hz' : z = (c : ℂ) * φ z := (hφ z).symm
      rcases hz with hz | hz
      · left
        rw [hz', Complex.re_ofReal_mul] at hz
        exact (mul_eq_zero.1 hz).resolve_left hc
      · right
        rw [hz', Complex.im_ofReal_mul] at hz
        exact (mul_eq_zero.1 hz).resolve_left hc
  have keyK := key cross
  rw [hcross] at keyK
  refine ⟨finiteChart.transHomeomorph φ, coe_mem_finiteChart_source 0, ?_, ?_, ?_, keyK, key _,
    key _, ?_, ?_⟩
  · rw [hval]
    exact (mul_eq_zero.1 (hφ 0)).resolve_left hcc
  · intro z _
    change φ.symm z ∈ finiteChart.target
    rw [finiteChart_target]
    exact Set.mem_univ _
  · exact fun x hx => hx.2.elim
  · change _ \ finiteChart.source = _ \ finiteChart.source
    rw [image_coe_union_infty_diff_finiteChart_source,
      image_coe_union_infty_diff_finiteChart_source]
  · change _ \ finiteChart.source = _ \ finiteChart.source
    rw [image_coe_union_infty_diff_finiteChart_source,
      image_coe_union_infty_diff_finiteChart_source]

/-! ### Resolutions and marked points -/

/-- A resolution meets the marked points where the diagram does: the square in which the
crossing is replaced contains no marked point. -/
theorem IsResolution.inter_marked {S : Type*} [TopologicalSpace S] {M K K₁ K₂ : Set S} {p : S}
    (h : IsResolution M K p K₁ K₂) : K₁ ∩ M = K ∩ M ∧ K₂ ∩ M = K ∩ M := by
  obtain ⟨e, -, -, -, hM, hK, hK₁, hK₂, hd₁, hd₂⟩ := h
  rw [image_inter_source_eq_iff] at hK hK₁ hK₂
  have key : ∀ (ε : ℝ) (K' : Set S), (∀ x ∈ e.source, (x ∈ K' ↔ e x ∈ smoothing ε)) →
      K' \ e.source = K \ e.source → K' ∩ M = K ∩ M := by
    intro ε K' hK' hd
    ext x
    by_cases hxs : x ∈ e.source
    · constructor
      · rintro ⟨hx, hxM⟩
        refine ⟨(hK x hxs).2 ?_, hxM⟩
        exact (mem_smoothing_iff_of_one_lt (hM x ⟨hxs, hxM⟩)).1 ((hK' x hxs).1 hx)
      · rintro ⟨hx, hxM⟩
        refine ⟨(hK' x hxs).2 ?_, hxM⟩
        exact (mem_smoothing_iff_of_one_lt (hM x ⟨hxs, hxM⟩)).2 ((hK x hxs).1 hx)
    · constructor
      · rintro ⟨hx, hxM⟩
        have : x ∈ K' \ e.source := ⟨hx, hxs⟩
        rw [hd] at this
        exact ⟨this.1, hxM⟩
      · rintro ⟨hx, hxM⟩
        have : x ∈ K \ e.source := ⟨hx, hxs⟩
        rw [← hd] at this
        exact ⟨this.1, hxM⟩
  exact ⟨key 1 K₁ hK₁ hd₁, key (-1) K₂ hK₂ hd₂⟩

/-- A marked point on an arm of the cross stays on both resolutions.  With the point `1 / 2` of
the plane marked, the two axes can be resolved at the origin, but not into the two smoothings
along the unit square, which miss `1 / 2`: the square has to be smaller. -/
theorem not_isResolution_plane_cross_marked :
    (∃ K₁ K₂ : Set ℂ, IsResolution ({1 / 2} : Set ℂ) cross 0 K₁ K₂) ∧
      ¬ IsResolution ({1 / 2} : Set ℂ) cross 0 (smoothing 1) (smoothing (-1)) := by
  constructor
  · refine IsCrossing.exists_isResolution isClosed_singleton
      ⟨isCrossing_plane_cross.1, ?_, isCrossing_plane_cross.2.2⟩
    norm_num
  · intro h
    have hmem : (1 / 2 : ℂ) ∈ cross ∩ ({1 / 2} : Set ℂ) := ⟨Or.inr (by simp), rfl⟩
    rw [← h.inter_marked.1] at hmem
    have h1 : (1 / 2 : ℂ) ∈ smoothing 1 := hmem.1
    rcases h1 with ⟨h2, -⟩ | ⟨h2, -⟩
    · norm_num at h2
    · norm_num at h2

/-! ### Stars of great half-circles on the sphere -/

/-- The inverse of a unit complex number is its conjugate. -/
theorem inv_eq_conj_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) : u⁻¹ = starRingEnd ℂ u := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hu]
  simp

/-- The inversion of the plane maps the star with unit directions `D` to the star with the
conjugate directions. -/
theorem inv_mem_star_iff {D : Finset ℂ} (hD : ∀ u ∈ D, ‖u‖ = 1) {z : ℂ} (hz : z ≠ 0) :
    z⁻¹ ∈ star D ↔ z ∈ star (D.image (starRingEnd ℂ)) := by
  constructor
  · rintro ⟨u, hu, t, ht, hzt⟩
    refine ⟨starRingEnd ℂ u, Finset.mem_image_of_mem _ hu, t⁻¹, inv_nonneg.2 ht, ?_⟩
    rw [← inv_eq_conj_of_norm_eq_one (hD u hu), Complex.ofReal_inv, ← mul_inv, ← hzt, inv_inv]
  · rintro ⟨v, hv, t, ht, rfl⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    refine ⟨u, hu, t⁻¹, inv_nonneg.2 ht, ?_⟩
    rw [← inv_eq_conj_of_norm_eq_one (hD u hu), mul_inv, inv_inv, Complex.ofReal_inv]

/-- Finitely many great half-circles from `0` to `∞`: at `0` they are the star of their
directions. -/
theorem planarAt_sphere_star_zero (D : Finset ℂ) :
    PlanarAt ((↑) '' star D ∪ {∞} : Set (OnePoint ℂ)) ((0 : ℂ) : OnePoint ℂ) (star D) :=
  exists_chart_sphere_coe isOpen_univ (Set.mem_univ _) (Homeomorph.refl ℂ) rfl fun _ _ =>
    coe_mem_image_coe_union_infty

/-- Finitely many great half-circles from `0` to `∞`: at `∞` they are the star of the conjugate
directions. -/
theorem planarAt_sphere_star_infty {D : Finset ℂ} (hD : ∀ u ∈ D, ‖u‖ = 1) (hne : D.Nonempty) :
    PlanarAt ((↑) '' star D ∪ {∞} : Set (OnePoint ℂ)) ∞ (star (D.image (starRingEnd ℂ))) := by
  refine exists_chart_sphere_infty isOpen_univ (Set.mem_univ _) (Homeomorph.refl ℂ) rfl ?_
  intro z _
  rw [sphereInv_coe_mem_image_coe_union_infty]
  change _ ↔ z ∈ star (D.image (starRingEnd ℂ))
  by_cases hz : z = 0
  · subst hz
    exact ⟨fun _ => star_empty_and_zero_mem.2 _ (hne.image _), fun _ => Or.inl rfl⟩
  · rw [inv_mem_star_iff hD hz]
    exact ⟨fun h => h.resolve_left hz, Or.inr⟩

/-- Two rays from the origin with distinct unit directions meet only at the origin. -/
theorem eq_of_mul_eq_mul_of_norm_eq_one {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 < t) (h : (t : ℂ) * u = s * v) : u = v := by
  have hnorm := congrArg norm h
  rw [norm_mul, norm_mul, hu, hv, mul_one, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht, abs_of_nonneg hs] at hnorm
  rw [← hnorm] at h
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ht.ne') h

/-- Finitely many great half-circles from `0` to `∞`: away from the two poles they are a line in
a planar chart. -/
theorem planarAt_sphere_star_of_pos {D : Finset ℂ} (hD : ∀ u ∈ D, ‖u‖ = 1) {u : ℂ} (hu : u ∈ D)
    {t : ℝ} (ht : 0 < t) :
    PlanarAt ((↑) '' star D ∪ {∞} : Set (OnePoint ℂ)) (((t : ℂ) * u : ℂ) : OnePoint ℂ)
      {z | z.im = 0} := by
  have hu1 : ‖u‖ = 1 := hD u hu
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu1
  have hconj : starRingEnd ℂ u * u = 1 := by
    rw [← inv_eq_conj_of_norm_eq_one hu1, inv_mul_cancel₀ hu0]
  have hc0 : starRingEnd ℂ u ≠ 0 := fun h => by simp [h] at hconj
  refine exists_chart_sphere_coe
    (V := (star (D.erase u))ᶜ ∩ {z | 0 < (starRingEnd ℂ u * z).re}) ?_ ⟨?_, ?_⟩
    ((Homeomorph.addRight (-((t : ℂ) * u))).trans (Homeomorph.mulLeft₀ (starRingEnd ℂ u) hc0))
    (by simp) ?_
  · refine (isClosed_star fun v hv => ?_).isOpen_compl.inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_const.mul continuous_id)))
    intro h0
    have := hD v (Finset.mem_of_mem_erase hv)
    simp [h0] at this
  · rintro ⟨v, hv, s, hs, hsv⟩
    exact (Finset.ne_of_mem_erase hv)
      (eq_of_mul_eq_mul_of_norm_eq_one hu1 (hD v (Finset.mem_of_mem_erase hv)) hs ht hsv).symm
  · change 0 < (starRingEnd ℂ u * ((t : ℂ) * u)).re
    rw [mul_left_comm, hconj, mul_one, Complex.ofReal_re]
    exact ht
  · rintro z ⟨hz1, hz2⟩
    have hz2' : 0 < (starRingEnd ℂ u * z).re := hz2
    rw [coe_mem_image_coe_union_infty]
    change z ∈ star D ↔ (starRingEnd ℂ u * (z + -((t : ℂ) * u))).im = 0
    have him : (starRingEnd ℂ u * (z + -((t : ℂ) * u))).im = (starRingEnd ℂ u * z).im := by
      rw [mul_add, mul_neg, mul_left_comm, hconj, mul_one, Complex.add_im, Complex.neg_im,
        Complex.ofReal_im, neg_zero, add_zero]
    have hdiv : z / u = starRingEnd ℂ u * z := by
      rw [div_eq_mul_inv, inv_eq_conj_of_norm_eq_one hu1, mul_comm]
    rw [him]
    constructor
    · rintro ⟨v, hv, s, hs, rfl⟩
      by_cases hvu : v = u
      · subst hvu
        rw [mul_left_comm, hconj, mul_one, Complex.ofReal_im]
      · exact absurd ⟨v, Finset.mem_erase.2 ⟨hvu, hv⟩, s, hs, rfl⟩ hz1
    · intro h0
      have hmem : z ∈ star {u} := (mem_star_singleton_iff hu0).2 (by
        rw [hdiv]
        exact ⟨h0, hz2'.le⟩)
      obtain ⟨v, hv, s, hs, rfl⟩ := hmem
      rw [Finset.mem_singleton] at hv
      subst hv
      exact ⟨v, hu, s, hs, rfl⟩

/-- On the sphere with the two marked points `0` and `∞`, finitely many great half-circles from
`0` to `∞`, the closed rays in distinct unit directions completed by `∞`, form a curve diagram:
arcs between the two marked points, any number of which may end at a marked point. -/
theorem isCurveDiagram_sphere_star {D : Finset ℂ} (hD : ∀ u ∈ D, ‖u‖ = 1) (hne : D.Nonempty) :
    IsCurveDiagram ({((0 : ℂ) : OnePoint ℂ), ∞} : Set (OnePoint ℂ)) ((↑) '' star D ∪ {∞}) := by
  have hD0 : ∀ u ∈ D, u ≠ 0 := fun u hu h0 => by
    have := hD u hu
    simp [h0] at this
  refine ⟨isCompact_image_coe_union_infty (isClosed_star hD0), ?_, ?_,
    (Set.toFinite _).inter_of_right _⟩
  · intro p hp hpM
    induction p using OnePoint.rec with
    | infty => exact absurd (Or.inr rfl) hpM
    | coe x =>
      obtain ⟨u, hu, t, ht, rfl⟩ := coe_mem_image_coe_union_infty.1 hp
      have ht0 : t ≠ 0 := fun h0 => hpM (Or.inl (by simp [h0]))
      exact Or.inl (planarAt_sphere_star_of_pos hD hu (lt_of_le_of_ne ht (Ne.symm ht0)))
  · intro p _ hpM
    rcases hpM with rfl | rfl
    · exact ⟨D, hne, hD, Or.inl (planarAt_sphere_star_zero D)⟩
    · refine ⟨D.image (starRingEnd ℂ), hne.image _, fun v hv => ?_,
        Or.inl (planarAt_sphere_star_infty hD hne)⟩
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
      rw [RCLike.norm_conj]
      exact hD u hu

/-- If the point `0` is not marked, such half-circles form a curve diagram only if there are two
or four of them: one half-circle would end at `0`, and three or more than four would meet in a
multiple point that is not a transverse double point. -/
theorem card_eq_two_or_four_of_isCurveDiagram_sphere_star {M : Set (OnePoint ℂ)}
    (h0 : ((0 : ℂ) : OnePoint ℂ) ∉ M) {D : Finset ℂ} (hD : ∀ u ∈ D, ‖u‖ = 1) (hne : D.Nonempty)
    (h : IsCurveDiagram M ((↑) '' star D ∪ {∞})) : D.card = 2 ∨ D.card = 4 :=
  h.card_eq_two_or_four
    (coe_mem_image_coe_union_infty.2 (star_empty_and_zero_mem.2 D hne)) h0 hD
    (planarAt_sphere_star_zero D)

/-- The complex number `3 / 5 + 4 / 5 * i` has norm `1`. -/
theorem norm_three_fifths_add_four_fifths_I : ‖(3 / 5 + 4 / 5 * Complex.I : ℂ)‖ = 1 := by
  have h : ‖(3 / 5 + 4 / 5 * Complex.I : ℂ)‖ ^ 2 = 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h

/-- The star with the six directions `±1`, `±i`, `±(3 / 5 + 4 / 5 * i)` is the union of three
lines through the origin: the two axes and the line `4 * re z = 3 * im z`. -/
theorem star_six :
    star {1, Complex.I, -1, -Complex.I, 3 / 5 + 4 / 5 * Complex.I,
      -(3 / 5 + 4 / 5 * Complex.I)} = cross ∪ {z : ℂ | 4 * z.re = 3 * z.im} := by
  ext z
  constructor
  · rintro ⟨u, hu, t, ht, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inr (by simp))
    · exact Or.inl (Or.inl (by simp))
    · exact Or.inl (Or.inr (by simp))
    · exact Or.inl (Or.inl (by simp))
    · refine Or.inr ?_
      change 4 * ((t : ℂ) * (3 / 5 + 4 / 5 * Complex.I)).re =
        3 * ((t : ℂ) * (3 / 5 + 4 / 5 * Complex.I)).im
      simp
      ring
    · refine Or.inr ?_
      change 4 * ((t : ℂ) * -(3 / 5 + 4 / 5 * Complex.I)).re =
        3 * ((t : ℂ) * -(3 / 5 + 4 / 5 * Complex.I)).im
      simp
      ring
  · rintro (hz | hz)
    · rw [← star_four] at hz
      obtain ⟨u, hu, t, ht, rfl⟩ := hz
      refine ⟨u, ?_, t, ht, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      tauto
    · have hz' : 4 * z.re = 3 * z.im := hz
      rcases le_total 0 z.re with h | h
      · refine ⟨3 / 5 + 4 / 5 * Complex.I, by simp, 5 / 3 * z.re, by positivity, ?_⟩
        apply Complex.ext
        · simp
          ring
        · simp
          linarith
      · refine ⟨-(3 / 5 + 4 / 5 * Complex.I), by simp, -(5 / 3 * z.re), by linarith, ?_⟩
        apply Complex.ext
        · simp
          ring
        · simp
          linarith

/-- The three great circles of `not_isCurveDiagram_sphere_three_lines` do form a curve diagram
once their two common points `0` and `∞` are marked: six arcs from one marked point to the
other.  Only the triple points kept them from being a diagram. -/
theorem isCurveDiagram_sphere_three_lines_marked :
    IsCurveDiagram ({((0 : ℂ) : OnePoint ℂ), ∞} : Set (OnePoint ℂ))
      ((↑) '' star {1, Complex.I, -1, -Complex.I, 3 / 5 + 4 / 5 * Complex.I,
        -(3 / 5 + 4 / 5 * Complex.I)} ∪ {∞}) := by
  refine isCurveDiagram_sphere_star (fun u hu => ?_) ⟨1, by simp⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · simp
  · simp
  · simp
  · simp
  · exact norm_three_fifths_add_four_fifths_I
  · rw [norm_neg]
    exact norm_three_fifths_add_four_fifths_I

/-- A circle in the closed unit disc that touches the boundary circle from inside, here the
circle of radius `1 / 2` about `1 / 2`, is not a curve diagram when the point of contact is not
marked. -/
theorem not_isCurveDiagram_disc_tangent_circle {M : Set (Metric.closedBall (0 : ℂ) 1)}
    (hM : ∀ x ∈ M, (x : ℂ) ≠ 1) :
    ¬ IsCurveDiagram M {x : Metric.closedBall (0 : ℂ) 1 | ‖(x : ℂ) - 1 / 2‖ = 1 / 2} := by
  intro h
  have hmem : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  have h1 : (⟨1, hmem⟩ : Metric.closedBall (0 : ℂ) 1) ∈
      {x : Metric.closedBall (0 : ℂ) 1 | ‖(x : ℂ) - 1 / 2‖ = 1 / 2} := by
    change ‖(1 : ℂ) - 1 / 2‖ = 1 / 2
    norm_num
  exact hM _ (h.mem_marked_of_norm_eq_one h1 (by simp)) rfl

/-! ### A figure-eight with explicit resolutions: the bow-tie -/

section bowTie

open Set Complex

/-- The bow-tie: the boundaries of the two triangles with vertices `0`, `2 + 2i`, `2 - 2i` and
`0`, `-2 + 2i`, `-2 - 2i`.  It consists of the two diagonals over `|re z| ≤ 2` and of the two
vertical sides, and is a closed curve that crosses itself once, at the origin. -/
def bowTie : Set ℂ :=
  {z | |z.re| ≤ 2 ∧ |z.im| = |z.re|} ∪ {z | |z.re| = 2 ∧ |z.im| ≤ 2}

/-- The bow-tie in which the parts of the two diagonals inside the square `|re z|, |im z| ≤ 1`
are replaced by the upper and the lower side of that square: a closed curve without crossings
that runs around both triangles. -/
def bowTieJoined : Set ℂ :=
  {z | |z.re| ≤ 2 ∧ |z.im| = max |z.re| 1} ∪ {z | |z.re| = 2 ∧ |z.im| ≤ 2}

/-- The bow-tie in which the parts of the two diagonals inside the square `|re z|, |im z| ≤ 1`
are replaced by the left and the right side of that square: the boundaries of two trapezia, one
on each side of the imaginary axis. -/
def bowTieSplit : Set ℂ :=
  {z | 1 ≤ |z.re| ∧ |z.re| ≤ 2 ∧ |z.im| = |z.re|} ∪ {z | |z.re| = 2 ∧ |z.im| ≤ 2} ∪
    {z | |z.re| = 1 ∧ |z.im| ≤ 1}

/-- The bow-tie is the closed curve between the graphs of `-|x|` and `|x|` over `[-2, 2]`. -/
theorem bowTie_eq_graphCurve : bowTie = graphCurve (-2) 2 fun x => |x| := by
  ext z
  simp only [bowTie, graphCurve, mem_union, mem_ofPred_eq, mem_Icc]
  generalize z.re = x
  generalize |z.im| = b
  grind

/-- The joined bow-tie is the closed curve between the graphs of `-max |x| 1` and `max |x| 1`
over `[-2, 2]`. -/
theorem bowTieJoined_eq_graphCurve : bowTieJoined = graphCurve (-2) 2 fun x => max |x| 1 := by
  ext z
  simp only [bowTieJoined, graphCurve, mem_union, mem_ofPred_eq, mem_Icc]
  generalize z.re = x
  generalize |z.im| = b
  grind

/-- The part of the split bow-tie in the right half-plane is the closed curve between the
graphs of `-max |x| 1` and `max |x| 1` over `[1, 2]`, the boundary of a trapezium. -/
theorem bowTieSplit_inter_right :
    bowTieSplit ∩ {z : ℂ | 0 < z.re} = graphCurve 1 2 fun x => max |x| 1 := by
  ext z
  simp only [bowTieSplit, graphCurve, mem_union, mem_inter_iff, mem_ofPred_eq, mem_Icc]
  generalize z.re = x
  generalize |z.im| = b
  grind

/-- The part of the split bow-tie in the left half-plane is the closed curve between the graphs
of `-max |x| 1` and `max |x| 1` over `[-2, -1]`, the boundary of a trapezium. -/
theorem bowTieSplit_inter_left :
    bowTieSplit ∩ {z : ℂ | z.re < 0} = graphCurve (-2) (-1) fun x => max |x| 1 := by
  ext z
  simp only [bowTieSplit, graphCurve, mem_union, mem_inter_iff, mem_ofPred_eq, mem_Icc]
  generalize z.re = x
  generalize |z.im| = b
  grind

/-- The bow-tie is resolved at its crossing `0` into the joined and the split bow-tie, also in
the presence of marked points, as long as these lie outside the square `|re z|, |im z| ≤ 1` in
which the crossing is replaced: in the chart `z ↦ z (1 - i) / 2` of the open square
`|re z|, |im z| < 2`, which turns the two diagonals into the two axes, the joined and the split
bow-tie are the two smoothings of the cross. -/
theorem isResolution_bowTie_marked {M : Set ℂ} (hM : ∀ m ∈ M, 1 < max |m.re| |m.im|) :
    IsResolution M bowTie 0 bowTieJoined bowTieSplit := by
  have hc : ((1 - I) / 2 : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  have hU : IsOpen {z : ℂ | |z.re| < 2 ∧ |z.im| < 2} :=
    (isOpen_lt (continuous_abs.comp continuous_re) continuous_const).and
      (isOpen_lt (continuous_abs.comp continuous_im) continuous_const)
  set e : OpenPartialHomeomorph ℂ ℂ :=
    (OpenPartialHomeomorph.ofSet _ hU).transHomeomorph (Homeomorph.mulLeft₀ _ hc) with he
  have hsrc : ∀ z : ℂ, z ∈ e.source ↔ |z.re| < 2 ∧ |z.im| < 2 := fun z => Iff.rfl
  have hre : ∀ z : ℂ, (e z).re = (z.re + z.im) / 2 := fun z => by
    change ((1 - I) / 2 * z).re = _
    simp
    ring
  have him : ∀ z : ℂ, (e z).im = (z.im - z.re) / 2 := fun z => by
    change ((1 - I) / 2 * z).im = _
    simp
    ring
  have hinv : ((1 - I) / 2 : ℂ)⁻¹ = 1 + I :=
    inv_eq_of_mul_eq_one_right (by linear_combination (-1 / 2 : ℂ) * I_sq)
  have htgt : ∀ w : ℂ, w ∈ e.target ↔ |w.re - w.im| < 2 ∧ |w.re + w.im| < 2 := fun w => by
    have h1 : ((1 + I) * w).re = w.re - w.im := by simp
    have h2 : ((1 + I) * w).im = w.re + w.im := by
      simp
      ring
    change |(((1 - I) / 2)⁻¹ * w).re| < 2 ∧ |(((1 - I) / 2)⁻¹ * w).im| < 2 ↔ _
    rw [hinv, h1, h2]
  refine ⟨e, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsrc]
    simp
  · change (1 - I) / 2 * (0 : ℂ) = 0
    simp
  · intro w hw
    rw [htgt]
    have hw' : |w.re| + |w.im| ≤ 1 := hw
    exact ⟨lt_of_le_of_lt ((abs_sub _ _).trans hw') one_lt_two,
      lt_of_le_of_lt ((abs_add_le _ _).trans hw') one_lt_two⟩
  · intro x hx
    rw [hre, him, abs_half_add_add_abs_half_sub]
    exact hM x hx.2
  · rw [image_inter_source_eq_iff]
    intro z hz
    rw [hsrc] at hz
    change _ ↔ (e z).re = 0 ∨ (e z).im = 0
    rw [hre, him, half_add_eq_zero_or_half_sub_eq_zero_iff]
    simp only [bowTie, mem_union, mem_ofPred_eq]
    generalize |z.re| = a at *
    generalize |z.im| = b at *
    clear * - hz
    grind
  · rw [image_inter_source_eq_iff]
    intro z hz
    rw [hsrc] at hz
    change _ ↔ (1 ≤ |(e z).re| + |(e z).im| ∧ ((e z).re = 0 ∨ (e z).im = 0)) ∨
      (|(e z).re| + |(e z).im| = 1 ∧ 0 ≤ 1 * ((e z).re * (e z).im))
    rw [hre, him, half_add_eq_zero_or_half_sub_eq_zero_iff, abs_half_add_add_abs_half_sub,
      one_mul, half_add_mul_half_sub_nonneg_iff]
    simp only [bowTieJoined, mem_union, mem_ofPred_eq]
    generalize |z.re| = a at *
    generalize |z.im| = b at *
    clear * - hz
    grind
  · rw [image_inter_source_eq_iff]
    intro z hz
    rw [hsrc] at hz
    change _ ↔ (1 ≤ |(e z).re| + |(e z).im| ∧ ((e z).re = 0 ∨ (e z).im = 0)) ∨
      (|(e z).re| + |(e z).im| = 1 ∧ 0 ≤ -1 * ((e z).re * (e z).im))
    rw [hre, him, half_add_eq_zero_or_half_sub_eq_zero_iff, abs_half_add_add_abs_half_sub,
      half_add_mul_half_sub_nonpos_iff]
    simp only [bowTieSplit, mem_union, mem_ofPred_eq]
    generalize |z.re| = a at *
    generalize |z.im| = b at *
    clear * - hz
    grind
  · ext z
    simp only [bowTie, bowTieJoined, mem_sdiff, hsrc, mem_union, mem_ofPred_eq]
    generalize |z.re| = a
    generalize |z.im| = b
    clear * - a b
    grind
  · ext z
    simp only [bowTie, bowTieSplit, mem_sdiff, hsrc, mem_union, mem_ofPred_eq]
    generalize |z.re| = a
    generalize |z.im| = b
    clear * - a b
    grind

/-- A connected and a disconnected resolution.  The bow-tie is resolved at its crossing `0`
into the joined and the split bow-tie: in the chart `z ↦ z (1 - i) / 2` of the open square
`|re z|, |im z| < 2`, which turns the two diagonals into the two axes, these are the two
smoothings of the cross.  The bow-tie is connected.  The joined bow-tie is connected: this
resolution does not increase the number of components.  The split bow-tie is not connected: it
does not meet the imaginary axis, and its parts on the two sides of the axis are connected, so
this resolution has two components. -/
theorem isResolution_bowTie :
    IsResolution (∅ : Set ℂ) bowTie 0 bowTieJoined bowTieSplit ∧ IsConnected bowTie ∧
      IsConnected bowTieJoined ∧ ¬ IsConnected bowTieSplit ∧
      IsConnected (bowTieSplit ∩ {z : ℂ | 0 < z.re}) ∧
      IsConnected (bowTieSplit ∩ {z : ℂ | z.re < 0}) := by
  have hmax : Continuous fun x : ℝ => max |x| 1 := continuous_abs.max continuous_const
  have hpos : ∀ x : ℝ, 0 ≤ max |x| 1 := fun x => le_max_of_le_left (abs_nonneg x)
  refine ⟨isResolution_bowTie_marked fun m hm => hm.elim, ?_, ?_, fun h => ?_, ?_, ?_⟩
  · rw [bowTie_eq_graphCurve]
    exact isConnected_graphCurve continuous_abs abs_nonneg (by norm_num)
  · rw [bowTieJoined_eq_graphCurve]
    exact isConnected_graphCurve hmax hpos (by norm_num)
  · obtain ⟨z, hz, hz0⟩ := h.isPreconnected.intermediate_value₂ (a := (-2 : ℂ)) (b := (2 : ℂ))
      (f := Complex.re) (g := fun _ => (0 : ℝ)) (by simp [bowTieSplit]) (by simp [bowTieSplit])
      Complex.continuous_re.continuousOn continuousOn_const (by simp) (by simp)
    simp only [bowTieSplit, mem_union, mem_ofPred_eq, hz0, abs_zero] at hz
    norm_num at hz
  · rw [bowTieSplit_inter_right]
    exact isConnected_graphCurve hmax hpos (by norm_num)
  · rw [bowTieSplit_inter_left]
    exact isConnected_graphCurve hmax hpos (by norm_num)

/-- A closed curve with corners is locally a line.  For a continuous positive function `m`, the
closed curve made of the graphs of `-m` and `m` over an interval `[a, b]` and of the two
vertical segments that join their end points is a line in a chart at each of its points, the
four corners included. -/
theorem planarAt_graphCurve {m : ℝ → ℝ} (hm : Continuous m) (hpos : ∀ x, 0 < m x) {a b : ℝ}
    (hab : a < b) {p : ℂ}
    (hp : p ∈ {z : ℂ | z.re ∈ Icc a b ∧ |z.im| = m z.re} ∪
      {z : ℂ | (z.re = a ∨ z.re = b) ∧ |z.im| ≤ m z.re}) :
    PlanarAt ({z : ℂ | z.re ∈ Icc a b ∧ |z.im| = m z.re} ∪
      {z : ℂ | (z.re = a ∨ z.re = b) ∧ |z.im| ≤ m z.re}) p {z | z.im = 0} := by
  change p ∈ graphCurve a b m at hp
  change PlanarAt (graphCurve a b m) p _
  obtain ⟨g, -, hg2⟩ := exists_homeomorph_image_closedBall_eq_rect hab
    (by norm_num : (-1 : ℝ) < 1)
  rw [← image_fibreScale_frontier_rect (fun x => (hpos x).le) hab.le, ← hg2] at hp ⊢
  obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hp
  have h1 : PlanarAt (Metric.sphere (0 : ℂ) 1) q {z | z.im = 0} := by
    rw [← setOf_norm_eq_one]
    exact exists_chart_unit_circle (by simpa using hq)
  exact planarAt_image (fibreScaleHomeomorph m hm hpos) (planarAt_image g h1)

/-- The bow-tie is a curve diagram of the plane without marked points, with exactly one
crossing, the origin; the joined and the split bow-tie, its two resolutions there, are curve
diagrams without crossings. -/
theorem isCurveDiagram_bowTie :
    (IsCurveDiagram (∅ : Set ℂ) bowTie ∧ ∀ p, IsCrossing (∅ : Set ℂ) bowTie p ↔ p = 0) ∧
      (IsCurveDiagram (∅ : Set ℂ) bowTieJoined ∧ ∀ p, ¬ IsCrossing (∅ : Set ℂ) bowTieJoined p) ∧
      IsCurveDiagram (∅ : Set ℂ) bowTieSplit ∧ ∀ p, ¬ IsCrossing (∅ : Set ℂ) bowTieSplit p := by
  have hcross : PlanarAt bowTie 0 cross := by
    obtain ⟨e, h0, he0, -, -, hK, -⟩ := isResolution_bowTie.1
    exact ⟨e, h0, he0, hK⟩
  have hline : ∀ p ∈ bowTie, p ≠ 0 → PlanarAt bowTie p {z | z.im = 0} := by
    intro p hp hp0
    have hre : p.re ≠ 0 := by
      intro h
      apply hp0
      simp only [bowTie, mem_union, mem_ofPred_eq, h, abs_zero] at hp
      rcases hp with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact Complex.ext h (abs_eq_zero.1 h2)
      · norm_num at h1
    obtain ⟨r, hr0, hrp⟩ : ∃ r : ℝ, 0 < r ∧ r < |p.re| :=
      ⟨|p.re| / 2, by positivity, by linarith [abs_pos.2 hre]⟩
    have hU : IsOpen {z : ℂ | r < |z.re|} :=
      isOpen_lt continuous_const (continuous_abs.comp continuous_re)
    have heq : ({z : ℂ | z.re ∈ Icc (-2 : ℝ) 2 ∧ |z.im| = max |z.re| r} ∪
        {z : ℂ | (z.re = -2 ∨ z.re = 2) ∧ |z.im| ≤ max |z.re| r}) ∩ {z : ℂ | r < |z.re|} =
          bowTie ∩ {z : ℂ | r < |z.re|} := by
      ext z
      simp only [bowTie, mem_union, mem_inter_iff, mem_ofPred_eq, mem_Icc]
      generalize z.re = x
      generalize |z.im| = b
      clear * - hr0
      grind
    have hp' : p ∈ ({z : ℂ | z.re ∈ Icc (-2 : ℝ) 2 ∧ |z.im| = max |z.re| r} ∪
        {z : ℂ | (z.re = -2 ∨ z.re = 2) ∧ |z.im| ≤ max |z.re| r}) ∩ {z : ℂ | r < |z.re|} := by
      rw [heq]
      exact ⟨hp, hrp⟩
    exact planarAt_of_inter_eq hU hrp heq (planarAt_graphCurve
      (m := fun x => max |x| r) (continuous_abs.max continuous_const)
      (fun x => lt_max_of_lt_right hr0) (by norm_num) hp'.1)
  have hK : IsCurveDiagram (∅ : Set ℂ) bowTie := by
    refine ⟨?_, fun p hp _ => ?_, fun p _ hpM => hpM.elim, by simp⟩
    · rw [bowTie_eq_graphCurve]
      exact isCompact_graphCurve continuous_abs abs_nonneg (by norm_num)
    · by_cases hp0 : p = 0
      · exact Or.inr (hp0 ▸ hcross)
      · exact Or.inl (hline p hp hp0)
  have hiff : ∀ p, IsCrossing (∅ : Set ℂ) bowTie p ↔ p = 0 := by
    intro p
    constructor
    · intro h
      by_contra hp0
      exact not_planarAt_line_and_cross (hline p h.1 hp0) h.2.2
    · rintro rfl
      exact ⟨by simp [bowTie], notMem_empty _, hcross⟩
  have hres := isResolution_bowTie.1
  refine ⟨⟨hK, hiff⟩, ⟨hres.isCurveDiagram_left hK, fun p hp => ?_⟩,
    hres.isCurveDiagram_right hK, fun p hp => ?_⟩
  · exact ((hres.isCrossing_left_iff p).1 hp).2 ((hiff p).1 ((hres.isCrossing_left_iff p).1 hp).1)
  · exact ((hres.isCrossing_right_iff p).1 hp).2
      ((hiff p).1 ((hres.isCrossing_right_iff p).1 hp).1)

end bowTie

/-! ### The number of crossings -/

/-- Ambient isotopic subsets have the same number of crossings. -/
theorem AmbientIsotopic.ncard_setOf_isCrossing {S : Type*} [TopologicalSpace S] {M K K' : Set S}
    (h : AmbientIsotopic M K K') :
    {p : S | IsCrossing M K p}.ncard = {p : S | IsCrossing M K' p}.ncard := by
  obtain ⟨g, -, hg⟩ := h.exists_isCrossing_iff
  have himg : {p : S | IsCrossing M K' p} = g '' {p : S | IsCrossing M K p} := by
    ext q
    constructor
    · intro hq
      refine ⟨g.symm q, ?_, g.apply_symm_apply q⟩
      have hq' : IsCrossing M K' (g (g.symm q)) := by rwa [g.apply_symm_apply]
      exact (hg _).1 hq'
    · rintro ⟨p, hp, rfl⟩
      exact (hg p).2 hp
  rw [himg, Set.ncard_image_of_injective _ g.injective]

/-- Each resolution of a curve diagram at a crossing has one crossing fewer than the diagram
(the first entry of the complexity of Definition 3.5 of the source drops under the reduction
(C)). -/
theorem IsResolution.ncard_setOf_isCrossing {S : Type*} [TopologicalSpace S] [T2Space S]
    {M K K₁ K₂ : Set S} {p : S} (hK : IsCurveDiagram M K) (h : IsResolution M K p K₁ K₂) :
    {q : S | IsCrossing M K q}.ncard = {q : S | IsCrossing M K₁ q}.ncard + 1 ∧
      {q : S | IsCrossing M K q}.ncard = {q : S | IsCrossing M K₂ q}.ncard + 1 := by
  have hfin : {q : S | IsCrossing M K q}.Finite := hK.finite_setOf_isCrossing
  have hp : p ∈ {q : S | IsCrossing M K q} := h.isCrossing
  have h₁ : {q : S | IsCrossing M K₁ q} = {q : S | IsCrossing M K q} \ {p} := by
    ext q
    exact h.isCrossing_left_iff q
  have h₂ : {q : S | IsCrossing M K₂ q} = {q : S | IsCrossing M K q} \ {p} := by
    ext q
    exact h.isCrossing_right_iff q
  rw [h₁, h₂]
  exact ⟨(Set.ncard_sdiff_singleton_add_one hp hfin).symm,
    (Set.ncard_sdiff_singleton_add_one hp hfin).symm⟩

/-! ### The resolutions of a crossing do not depend on the chart -/

/-- **The two resolutions of a crossing do not depend on the chart.**  Let the space be
Hausdorff and the set of marked points closed, as on a surface with finitely many marked
points.  If `K₁`, `K₂` are the two resolutions of `K` at the crossing `p` found in one chart, and
`K₁'`, `K₂'` those found in another chart, then `K₁'`, `K₂'` are ambient isotopic to `K₁`, `K₂`,
in this order or in the opposite order: a change of chart that reverses the orientation
exchanges the two smoothings of the cross. -/
theorem isResolution_chart_independent {S : Type*} [TopologicalSpace S] [T2Space S]
    {M K K₁ K₂ K₁' K₂' : Set S} {p : S} (hM : IsClosed M) (h : IsResolution M K p K₁ K₂)
    (h' : IsResolution M K p K₁' K₂') :
    (AmbientIsotopic M K₁ K₁' ∧ AmbientIsotopic M K₂ K₂') ∨
      (AmbientIsotopic M K₁ K₂' ∧ AmbientIsotopic M K₂ K₁') :=
  h.ambientIsotopic_or hM h'

/-- With finitely many marked points on a Hausdorff space, each resolution of a crossing found
in one chart is ambient isotopic to one of the two resolutions found in any other chart. -/
theorem isResolution_chart_independent_of_finite {S : Type*} [TopologicalSpace S] [T2Space S]
    {M K K₁ K₂ K₁' K₂' : Set S} {p : S} (hM : M.Finite) (h : IsResolution M K p K₁ K₂)
    (h' : IsResolution M K p K₁' K₂') :
    (AmbientIsotopic M K₁ K₁' ∨ AmbientIsotopic M K₁ K₂') ∧
      (AmbientIsotopic M K₂ K₂' ∨ AmbientIsotopic M K₂ K₁') := by
  rcases isResolution_chart_independent hM.isClosed h h' with ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨Or.inl a, Or.inl b⟩
  · exact ⟨Or.inr a, Or.inr b⟩

/-! ### Connected diagrams without crossings: simple closed curves and simple arcs -/

/-- A connected curve diagram without crossings and without marked points on it is a simple
closed curve: the image of an embedding of the circle. -/
theorem IsCurveDiagram.exists_isEmbedding_circle {S : Type*} [TopologicalSpace S] [T2Space S]
    {M K : Set S} (hK : IsCurveDiagram M K) (hc : ∀ p, ¬ IsCrossing M K p) (hM : K ∩ M = ∅)
    (hconn : IsConnected K) : ∃ γ : Circle → S, IsEmbedding γ ∧ Set.range γ = K := by
  have hKM : K \ M = K := by
    ext x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, fun hxM => (Set.eq_empty_iff_forall_notMem.1 hM) x
      ⟨hx, hxM⟩⟩⟩
  have hconn' : IsConnected (K \ M) := hKM.symm ▸ hconn
  have hcomp : IsCompact (K \ M) := hKM.symm ▸ hK.isCompact
  have : ConnectedSpace ↥(K \ M) := isConnected_iff_connectedSpace.1 hconn'
  have : CompactSpace ↥(K \ M) := isCompact_iff_compactSpace.1 hcomp
  obtain ⟨F, hF, hφ, hcover⟩ := hK.exists_finite_cover_isOpenEmbedding hc
  rcases OpenArc.exists_isOpenEmbedding_or_circle_of_finite_cover hF hφ hcover with
    ⟨χ, hχ, hrange⟩ | ⟨γ, hγ, hrange⟩
  · exfalso
    have h1 : IsCompact (χ '' Set.univ) := by
      rw [Set.image_univ, hrange]
      exact isCompact_univ
    exact noncompact_univ ℝ (hχ.isEmbedding.isCompact_iff.2 h1)
  · refine ⟨Subtype.val ∘ γ, IsEmbedding.subtypeVal.comp hγ, ?_⟩
    rw [Set.range_comp, hrange, Set.image_univ, Subtype.range_coe, hKM]

/-- A curve diagram without crossings that passes through marked points and is connected after
the marked points are removed is a simple arc: the image of a path that starts and ends at
marked points, avoids the marked points in between, and is injective except that its two end
points may agree. -/
theorem IsCurveDiagram.exists_path_range_eq {S : Type*} [TopologicalSpace S] [T2Space S]
    {M K : Set S} (hK : IsCurveDiagram M K) (hc : ∀ p, ¬ IsCrossing M K p)
    (hM : (K ∩ M).Nonempty) (hconn : IsConnected (K \ M)) :
    ∃ γ : unitInterval → S, Continuous γ ∧ Set.range γ = K ∧ γ 0 ∈ M ∧ γ 1 ∈ M ∧
      (∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M) ∧
      ∀ s t, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  have : ConnectedSpace ↥(K \ M) := isConnected_iff_connectedSpace.1 hconn
  obtain ⟨F, hF, hφ, hcover⟩ := hK.exists_finite_cover_isOpenEmbedding hc
  rcases OpenArc.exists_isOpenEmbedding_or_circle_of_finite_cover hF hφ hcover with
    ⟨χ, hχ, hrange⟩ | ⟨γ, hγ, hrange⟩
  · exact OpenArc.exists_continuous_unitInterval_of_isOpenEmbedding_diff hK.isCompact
      hK.finite_marked (fun m hm => hK.mem_closure_diff hm) hχ hrange
  · exfalso
    obtain ⟨m, hm⟩ := hM
    have hcomp : IsCompact (K \ M) := by
      have h1 : IsCompact (Set.range (Subtype.val ∘ γ)) := isCompact_range
        (continuous_subtype_val.comp hγ.continuous)
      rwa [Set.range_comp, hrange, Set.image_univ, Subtype.range_coe] at h1
    have hmem := hK.mem_closure_diff hm
    rw [hcomp.isClosed.closure_eq] at hmem
    exact hmem.2 hm.2

/-- A curve diagram without crossings is a finite union of simple closed curves that avoid the
marked points and of simple arcs between marked points, any two of which meet at most in marked
points.  A simple closed curve is the image of an embedding of the circle; a simple arc is the
image of a path that starts and ends at marked points, avoids the marked points in between, and
is injective except that its two end points may agree. -/
theorem exists_simple_curves_of_forall_not_isCrossing {S : Type*} [TopologicalSpace S]
    [T2Space S] {M K : Set S} (hK : IsCurveDiagram M K) (hc : ∀ p, ¬ IsCrossing M K p) :
    ∃ 𝒞 : Set (Set S), 𝒞.Finite ∧ ⋃₀ 𝒞 = K ∧
      (∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, C ≠ C' → C ∩ C' ⊆ M) ∧
      ∀ C ∈ 𝒞, (C ∩ M = ∅ ∧ ∃ γ : Circle → S, IsEmbedding γ ∧ Set.range γ = C) ∨
        ∃ γ : unitInterval → S, Continuous γ ∧ Set.range γ = C ∧ γ 0 ∈ M ∧ γ 1 ∈ M ∧
          (∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M) ∧
          ∀ s t, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) :=
  hK.exists_finite_simple_curves hc

end MarkedSurface
