/-
Tests for the skein algebra of a marked surface at `q = 1` and for irreducible diagrams.
-/
import Canon.MarkedSurface.Skein
import Canon.Surface.Curve
import Canon.Lemmas.MarkedSurface.SkeinBasic
import Canon.Lemmas.MarkedSurface.CircleDiagram
import Canon.MarkedSurface.CurveDiagram.Sanity
import Canon.Lemmas.MarkedSurface.SphereDiagrams
import Canon.Lemmas.MarkedSurface.CayleyDisk
import Canon.Lemmas.MarkedSurface.StarRigidity
import Canon.Lemmas.MarkedSurface.SphereCharts
import Canon.Lemmas.MarkedSurface.PlanarParity
import Canon.Lemmas.MarkedSurface.ClopenParts
import Canon.Lemmas.MarkedSurface.CircleOnLine
import Canon.Lemmas.MarkedSurface.WindingParity
import Canon.Lemmas.MarkedSurface.TorusDoubleLoop
import Canon.Lemmas.MarkedSurface.Naturality
import Canon.Lemmas.MarkedSurface.TorusDiagonals
import Canon.Lemmas.MarkedSurface.TorusAxes
import Canon.Lemmas.MarkedSurface.PlaneSubspace
import Canon.Lemmas.MarkedSurface.SimpleEnd
import Canon.Lemmas.MarkedSurface.DiscParity
import Canon.Lemmas.MarkedSurface.DiscLens
import Canon.Lemmas.MarkedSurface.DiscAlexander
import Canon.Lemmas.MarkedSurface.DiskBoundary
import Canon.Lemmas.MarkedSurface.Numbering.Eval
import Canon.Lemmas.MarkedSurface.EndGrading
import Canon.Lemmas.MarkedSurface.Basis.DiagramModule
import Canon.Lemmas.MarkedSurface.Basis.Irreducible
import Mathlib.Algebra.DualNumber

/-!
# Tests for the skein algebra of a marked surface

The examples live on the sphere `OnePoint ℂ`, where a subset of the form `A ∪ {∞}` is written
`(↑) '' A ∪ {∞}`.  The real great circle `{z | z.im = 0} ∪ {∞}` bounds the two closed
hemispheres `{z | 0 ≤ z.im} ∪ {∞}` and `{z | z.im ≤ 0} ∪ {∞}`.  The examples with several
punctures live in the plane `ℂ`, where the parity of the crossings of a diagram and of the
marked points that it encloses gives a ring homomorphism from the skein algebra to `ZMod 3`.
The loop that runs twice around the torus `Circle × Circle` is resolved explicitly.  A
homeomorphism that preserves the marked points induces an automorphism of the skein algebra.
The examples with marked points on the boundary live on the closed unit disc of `ℂ` with marked
points on the unit circle: the Ptolemy relation for the two diameters on the axes, a lens of two
arcs with the same end points, whose class is the square of the class of either arc, and a ring
homomorphism to the dual numbers over `ZMod 3` that does not vanish on an arc between two marked
points.  There a homeomorphism of the disc that fixes the unit circle does not change classes.
A second ring homomorphism, to the group algebra of `ZMod 3` over `ZMod 2`, counts numberings of
the complement of a diagram and does not vanish on the lens nor on any power of an arc.  With the
grading of the skein algebra by the number of strands that end at a marked point, no power of
that arc is an integer combination of its other powers.

The product of diagrams adds no relation: as an abelian group the skein algebra of a surface with
finitely many marked points is the free abelian group on the diagrams modulo ambient isotopy and the
reductions (C), (U), (P), (M), and transverse union is well defined on that quotient.
-/

namespace MarkedSurface

open Topology OnePoint

/-! ### Discs -/

/-- The closed upper hemisphere of the sphere is a disc bounded by the real great circle. -/
theorem isDisk_upper_hemisphere :
    IsDisk ((↑) '' {z : ℂ | 0 ≤ z.im} ∪ {∞} : Set (OnePoint ℂ))
      ((↑) '' {z : ℂ | z.im = 0} ∪ {∞}) :=
  ⟨cayleyDisk Complex.I, isEmbedding_cayleyDisk Complex.I_ne_zero, range_cayleyDisk_I,
    image_circle_cayleyDisk_I⟩

/-- The closed lower hemisphere of the sphere is a disc bounded by the real great circle. -/
theorem isDisk_lower_hemisphere :
    IsDisk ((↑) '' {z : ℂ | z.im ≤ 0} ∪ {∞} : Set (OnePoint ℂ))
      ((↑) '' {z : ℂ | z.im = 0} ∪ {∞}) :=
  ⟨cayleyDisk (-Complex.I), isEmbedding_cayleyDisk (neg_ne_zero.2 Complex.I_ne_zero),
    range_cayleyDisk_neg_I, image_circle_cayleyDisk_neg_I⟩

/-- A subset bounds a disc, in the sense used for curves on surfaces, exactly when it is the
boundary circle of some closed disc. -/
theorem boundsDisk_iff_exists_isDisk {S : Type*} [TopologicalSpace S] (C : Set S) :
    Surface.BoundsDisk C ↔ ∃ B, IsDisk B C :=
  ⟨fun ⟨f, hf, hC⟩ => ⟨Set.range f, f, hf, rfl, hC⟩, fun ⟨_, f, hf, _, hC⟩ => ⟨f, hf, hC⟩⟩

/-- The boundary circle of a closed disc is a nonempty proper subset of the disc, and the disc
is compact. -/
theorem IsDisk.ssubset_and_isCompact {S : Type*} [TopologicalSpace S] {B C : Set S}
    (h : IsDisk B C) : C ⊂ B ∧ C.Nonempty ∧ IsCompact B := by
  obtain ⟨f, hf, rfl, rfl⟩ := h
  have hcompact : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  refine ⟨⟨Set.image_subset_range _ _, fun hsub => ?_⟩, ?_, isCompact_range hf.continuous⟩
  · obtain ⟨w, hw, hw0⟩ := hsub ⟨⟨0, by simp⟩, rfl⟩
    have hw' : ‖(w : ℂ)‖ = 1 := hw
    have := congrArg (fun x : Metric.closedBall (0 : ℂ) 1 => ‖(x : ℂ)‖) (hf.injective hw0)
    simp only [norm_zero] at this
    rw [hw'] at this
    exact one_ne_zero this
  · exact ⟨f ⟨1, by simp⟩, ⟨1, by simp⟩, by simp, rfl⟩

/-! ### Loops that bound discs, monogons, transverse position -/

/-- On the sphere without marked points, the real great circle is a loop that bounds a disc
without marked points. -/
theorem isLoopRemoval_sphere_line :
    IsLoopRemoval (∅ : Set (OnePoint ℂ)) ((↑) '' {z : ℂ | z.im = 0} ∪ {∞}) ∅ ∅ :=
  ⟨_, _, isDisk_upper_hemisphere, (Set.empty_union _).symm, Set.inter_empty _,
    Set.inter_empty _, Set.empty_inter _⟩

/-- On the sphere with the marked points `i` and `-i`, the real great circle is a loop that
bounds a disc with exactly one marked point, the upper hemisphere with `i`. -/
theorem isLoopRemoval_sphere_line_punctured :
    IsLoopRemoval ({((Complex.I : ℂ) : OnePoint ℂ), ((-Complex.I : ℂ) : OnePoint ℂ)} :
      Set (OnePoint ℂ)) ((↑) '' {z : ℂ | z.im = 0} ∪ {∞}) ∅
      {((Complex.I : ℂ) : OnePoint ℂ)} := by
  refine ⟨_, _, isDisk_upper_hemisphere, (Set.empty_union _).symm, Set.inter_empty _, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨hxB, rfl | rfl⟩
      · rfl
      · have : (0 : ℝ) ≤ (-Complex.I).im := coe_mem_image_coe_union_infty.1 hxB
        norm_num at this
    · rintro rfl
      exact ⟨coe_mem_image_coe_union_infty.2 (by simp), Or.inl rfl⟩
  · ext x
    constructor
    · rintro ⟨rfl, hxC⟩
      have : Complex.I.im = 0 := coe_mem_image_coe_union_infty.1 hxC
      norm_num at this
    · exact fun h => h.elim

/-- A loop that is removed is a nonempty part of the diagram, disjoint from the rest, and the
marked points counted lie in the surface's marked set. -/
theorem IsLoopRemoval.ssubset {S : Type*} [TopologicalSpace S] {M K K' P : Set S}
    (h : IsLoopRemoval M K K' P) : K' ⊂ K ∧ P ⊆ M := by
  obtain ⟨B, C, hBC, rfl, hBK', rfl, -⟩ := h
  obtain ⟨⟨hCB, -⟩, ⟨c, hc⟩, -⟩ := hBC.ssubset_and_isCompact
  refine ⟨⟨Set.subset_union_left, fun hsub => ?_⟩, Set.inter_subset_right⟩
  have hcK' : c ∈ K' := hsub (Or.inr hc)
  have : c ∈ B ∩ K' := ⟨hCB hc, hcK'⟩
  rw [hBK'] at this
  exact this

/-- On the sphere with the marked point `0`, the real great circle is a monogon: a loop based at
the marked point that bounds a disc without further marked points. -/
theorem hasMonogon_sphere_line :
    HasMonogon ({((0 : ℂ) : OnePoint ℂ)} : Set (OnePoint ℂ))
      ((↑) '' {z : ℂ | z.im = 0} ∪ {∞}) := by
  refine ⟨_, _, ∅, ((0 : ℂ) : OnePoint ℂ), isDisk_upper_hemisphere, isClosed_empty,
    (Set.empty_union _).symm, by simp, ?_, coe_mem_image_coe_union_infty.2 rfl⟩
  ext x
  constructor
  · rintro ⟨-, hx⟩
    exact hx
  · rintro rfl
    exact ⟨coe_mem_image_coe_union_infty.2 (le_refl (0 : ℝ)), rfl⟩

/-- On the sphere with the marked point `0`, no loop of the real great circle bounds a disc that
relations (U) or (P) could remove: the boundary of such a disc passes through the marked
point. -/
theorem not_isLoopRemoval_sphere_line_marked (K' P : Set (OnePoint ℂ)) :
    ¬ IsLoopRemoval ({((0 : ℂ) : OnePoint ℂ)} : Set (OnePoint ℂ))
      ((↑) '' {z : ℂ | z.im = 0} ∪ {∞}) K' P := by
  rintro ⟨B, C, ⟨f, hf, rfl, rfl⟩, hK, -, hBM, hPC⟩
  have h0 := zero_mem_of_image_circle_subset_realCircle hf.continuous hf.injective
    (hK ▸ Set.subset_union_right)
  have h0P : ((0 : ℂ) : OnePoint ℂ) ∈ P := hBM ▸ ⟨Set.image_subset_range _ _ h0, rfl⟩
  have : ((0 : ℂ) : OnePoint ℂ) ∈ P ∩ f '' {w | ‖(w : ℂ)‖ = 1} := ⟨h0P, h0⟩
  rw [hPC] at this
  exact this

/-- Without marked points there are no monogons, and a monogon always sits at a marked point of
the diagram. -/
theorem HasMonogon.exists_mem_marked {S : Type*} [TopologicalSpace S] {M K : Set S}
    (h : HasMonogon M K) : ∃ p ∈ K, p ∈ M := by
  obtain ⟨B, C, K', p, -, -, rfl, -, hBM, hpC⟩ := h
  have : p ∈ B ∩ M := hBM ▸ Set.mem_singleton p
  exact ⟨p, Or.inr hpC, this.2⟩

/-- On the sphere without marked points, the real and the imaginary great circle meet
transversally, at `0` and at `∞`. -/
theorem transverse_sphere_circles :
    Transverse (∅ : Set (OnePoint ℂ)) ((↑) '' {z : ℂ | z.im = 0} ∪ {∞})
      ((↑) '' {z : ℂ | z.re = 0} ∪ {∞}) := by
  refine ⟨fun p hp _ => ?_, fun p _ hp => hp.elim⟩
  induction p using OnePoint.rec with
  | infty => exact exists_chart_realCircle_imagCircle_infty
  | coe x =>
    have him : x.im = 0 := coe_mem_image_coe_union_infty.1 hp.1
    have hre : x.re = 0 := coe_mem_image_coe_union_infty.1 hp.2
    have hx : x = 0 := Complex.ext hre him
    subst hx
    exact exists_chart_realCircle_imagCircle_zero

/-- A subset is transverse to itself only if all its points are marked. -/
theorem Transverse.subset_of_self {S : Type*} [TopologicalSpace S] {M K : Set S}
    (h : Transverse M K K) : K ⊆ M := by
  intro p hp
  by_contra hpM
  obtain ⟨e, hpe, hp0, h1, h2⟩ := h.1 p ⟨hp, hp⟩ hpM
  have h0 : (0 : ℂ) ∈ e.target := hp0 ▸ e.map_source hpe
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 e.open_target 0 h0
  have hmem : ((ε / 2 : ℝ) : ℂ) ∈ {z : ℂ | z.im = 0} ∩ e.target := by
    refine ⟨Complex.ofReal_im _, hball ?_⟩
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith
  rw [← h1, h2] at hmem
  have : (ε / 2 : ℝ) = 0 := by simpa using hmem.1
  linarith

/-! ### The skein algebra -/

/-- The class of the empty diagram is the unit of the skein algebra. -/
theorem mk_empty_eq_one {S : Type*} [TopologicalSpace S] (M : Set S) :
    SkeinAlgebra.mk M (∅ : Set S) = 1 :=
  SkeinAlgebra.mk_empty M

/-- The class of a subset that is not a curve diagram is `0` by convention: for instance the
class of a single point. -/
theorem mk_plane_point : SkeinAlgebra.mk (∅ : Set ℂ) {0} = 0 :=
  SkeinAlgebra.mk_of_not_isCurveDiagram fun h => by
    have hreal : ∀ ε > 0, ∃ a ∈ {z : ℂ | z.im = 0}, a ≠ 0 ∧ ‖a‖ < ε := by
      intro ε hε
      refine ⟨((ε / 2 : ℝ) : ℂ), Complex.ofReal_im _, ?_, ?_⟩
      · exact Complex.ofReal_ne_zero.2 (by positivity)
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        linarith
    have key : ∀ A : Set ℂ, {z : ℂ | z.im = 0} ⊆ A → ¬ PlanarAt ({0} : Set ℂ) 0 A := by
      rintro A hA ⟨e, hp, hp0, himg⟩
      have h0 : (0 : ℂ) ∈ e.target := hp0 ▸ e.map_source hp
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 e.open_target 0 h0
      obtain ⟨a, haA, ha0, haε⟩ := hreal ε hε
      have ha : a ∈ A ∩ e.target := ⟨hA haA, hball (by rwa [mem_ball_zero_iff])⟩
      rw [← himg] at ha
      obtain ⟨q, ⟨hqK, -⟩, hqa⟩ := ha
      have hq0 : q = 0 := hqK
      rw [hq0, hp0] at hqa
      exact ha0 hqa.symm
    rcases h.unmarked 0 rfl (Set.notMem_empty 0) with h1 | h1
    · exact key _ (Set.Subset.refl _) h1
    · exact key _ (fun z hz => Or.inr hz) h1

/-- The skein algebra of any marked surface is a nonzero ring. -/
theorem skeinAlgebra_one_ne_zero {S : Type*} [TopologicalSpace S] (M : Set S) :
    (1 : SkeinAlgebra M) ≠ 0 :=
  SkeinAlgebra.one_ne_zero M

/-- Ambient isotopic diagrams have the same class. -/
theorem mk_eq_of_ambientIsotopic_test {S : Type*} [TopologicalSpace S] {M K K' : Set S}
    (hK : IsCurveDiagram M K) (hK' : IsCurveDiagram M K') (h : AmbientIsotopic M K K') :
    SkeinAlgebra.mk M K = SkeinAlgebra.mk M K' :=
  SkeinAlgebra.mk_eq_of_ambientIsotopic hK hK' h

/-- Relation (C): a diagram is the sum of its two resolutions at a crossing. -/
theorem mk_eq_add_of_isResolution_test {S : Type*} [TopologicalSpace S] {M K K₁ K₂ : Set S}
    {p : S} (hK : IsCurveDiagram M K) (hK₁ : IsCurveDiagram M K₁) (hK₂ : IsCurveDiagram M K₂)
    (h : IsResolution M K p K₁ K₂) :
    SkeinAlgebra.mk M K = SkeinAlgebra.mk M K₁ + SkeinAlgebra.mk M K₂ :=
  SkeinAlgebra.mk_eq_add_of_isResolution hK hK₁ hK₂ h

/-- Relation (U) on the sphere without marked points: the real great circle bounds the closed
upper hemisphere, a disc without marked points, so it is a loop that relation (U) removes, and
its class is `-2`. -/
theorem mk_sphere_line :
    IsDisk ((↑) '' {z : ℂ | 0 ≤ z.im} ∪ {∞} : Set (OnePoint ℂ))
        ((↑) '' {z : ℂ | z.im = 0} ∪ {∞}) ∧
      IsLoopRemoval (∅ : Set (OnePoint ℂ)) ((↑) '' {z : ℂ | z.im = 0} ∪ {∞}) ∅ ∅ ∧
      SkeinAlgebra.mk (∅ : Set (OnePoint ℂ)) ((↑) '' {z : ℂ | z.im = 0} ∪ {∞}) = -2 := by
  refine ⟨isDisk_upper_hemisphere, isLoopRemoval_sphere_line, ?_⟩
  rw [SkeinAlgebra.mk_eq_neg_two_mul_of_isLoopRemoval
    (isCurveDiagram_realCircle fun p _ => Set.notMem_empty p) (isCurveDiagram_empty _)
    isLoopRemoval_sphere_line, SkeinAlgebra.mk_empty, mul_one]

/-- Relation (P) on the sphere with the marked points `i` and `-i`: the real great circle is a
loop around the puncture `i`, which relation (P) removes; it has no monogon, since no marked
point lies on it; and its class is `2`. -/
theorem mk_sphere_line_punctured :
    IsLoopRemoval ({((Complex.I : ℂ) : OnePoint ℂ), ((-Complex.I : ℂ) : OnePoint ℂ)} :
        Set (OnePoint ℂ)) ((↑) '' {z : ℂ | z.im = 0} ∪ {∞}) ∅ {((Complex.I : ℂ) : OnePoint ℂ)} ∧
      ¬ HasMonogon ({((Complex.I : ℂ) : OnePoint ℂ), ((-Complex.I : ℂ) : OnePoint ℂ)} :
        Set (OnePoint ℂ)) ((↑) '' {z : ℂ | z.im = 0} ∪ {∞}) ∧
      SkeinAlgebra.mk ({((Complex.I : ℂ) : OnePoint ℂ), ((-Complex.I : ℂ) : OnePoint ℂ)} :
        Set (OnePoint ℂ)) ((↑) '' {z : ℂ | z.im = 0} ∪ {∞}) = 2 := by
  have hoff : ∀ p ∈ ((↑) '' {z : ℂ | z.im = 0} ∪ {∞} : Set (OnePoint ℂ)),
      p ∉ ({((Complex.I : ℂ) : OnePoint ℂ), ((-Complex.I : ℂ) : OnePoint ℂ)} :
        Set (OnePoint ℂ)) := by
    rintro p hp (rfl | rfl)
    · have : Complex.I.im = 0 := coe_mem_image_coe_union_infty.1 hp
      norm_num at this
    · have : (-Complex.I).im = 0 := coe_mem_image_coe_union_infty.1 hp
      norm_num at this
  refine ⟨isLoopRemoval_sphere_line_punctured, fun h => ?_, ?_⟩
  · obtain ⟨p, hpK, hpM⟩ := h.exists_mem_marked
    exact hoff p hpK hpM
  · rw [SkeinAlgebra.mk_eq_two_mul_of_isLoopRemoval (isCurveDiagram_realCircle hoff)
      (isCurveDiagram_empty _) isLoopRemoval_sphere_line_punctured, SkeinAlgebra.mk_empty,
      mul_one]

/-- Relation (M) on the sphere with the marked point `0`: the real great circle, a loop based at
the marked point, has a monogon there; neither relation (U) nor relation (P) removes it, since
the marked point lies on the loop; and its class is `0`. -/
theorem mk_sphere_line_marked :
    HasMonogon ({((0 : ℂ) : OnePoint ℂ)} : Set (OnePoint ℂ))
        ((↑) '' {z : ℂ | z.im = 0} ∪ {∞}) ∧
      (∀ K' P : Set (OnePoint ℂ), ¬ IsLoopRemoval ({((0 : ℂ) : OnePoint ℂ)} : Set (OnePoint ℂ))
        ((↑) '' {z : ℂ | z.im = 0} ∪ {∞}) K' P) ∧
      SkeinAlgebra.mk ({((0 : ℂ) : OnePoint ℂ)} : Set (OnePoint ℂ))
        ((↑) '' {z : ℂ | z.im = 0} ∪ {∞}) = 0 :=
  ⟨hasMonogon_sphere_line, not_isLoopRemoval_sphere_line_marked,
    SkeinAlgebra.mk_eq_zero_of_hasMonogon isCurveDiagram_realCircle_marked_zero
      hasMonogon_sphere_line⟩

/-- The product on the sphere without marked points: the real and the imaginary great circle
are in transverse position, while the real great circle is not transverse to itself; their
union is the product of two unknotted loops, so its class is `4`. -/
theorem mk_sphere_cross :
    Transverse (∅ : Set (OnePoint ℂ)) ((↑) '' {z : ℂ | z.im = 0} ∪ {∞})
        ((↑) '' {z : ℂ | z.re = 0} ∪ {∞}) ∧
      ¬ Transverse (∅ : Set (OnePoint ℂ)) ((↑) '' {z : ℂ | z.im = 0} ∪ {∞})
        ((↑) '' {z : ℂ | z.im = 0} ∪ {∞}) ∧
      SkeinAlgebra.mk (∅ : Set (OnePoint ℂ)) ((↑) '' cross ∪ {∞}) = 4 := by
  refine ⟨transverse_sphere_circles, fun h => h.subset_of_self (Or.inr rfl), ?_⟩
  have hunion : ((↑) '' cross ∪ {∞} : Set (OnePoint ℂ)) =
      ((↑) '' {z : ℂ | z.im = 0} ∪ {∞}) ∪ ((↑) '' {z : ℂ | z.re = 0} ∪ {∞}) := by
    ext x
    induction x using OnePoint.rec with
    | infty => simp
    | coe z =>
      rw [coe_mem_image_coe_union_infty, Set.mem_union, coe_mem_image_coe_union_infty,
        coe_mem_image_coe_union_infty]
      exact or_comm
  have h1 := isCurveDiagram_realCircle (M := ∅) fun p _ => Set.notMem_empty p
  have h2 := isCurveDiagram_imagCircle (M := ∅) fun p _ => Set.notMem_empty p
  have h12 := isCurveDiagram_crossCircles (M := ∅) fun p _ => Set.notMem_empty p
  have hmk2 : SkeinAlgebra.mk (∅ : Set (OnePoint ℂ)) ((↑) '' {z : ℂ | z.re = 0} ∪ {∞}) = -2 := by
    have hloop : IsLoopRemoval (∅ : Set (OnePoint ℂ)) ((↑) '' {z : ℂ | z.re = 0} ∪ {∞}) ∅ ∅ := by
      refine ⟨_, _, ⟨cayleyDisk 1, isEmbedding_cayleyDisk one_ne_zero,
        range_cayleyDisk one_ne_zero, image_circle_cayleyDisk one_ne_zero⟩, ?_,
        Set.inter_empty _, Set.inter_empty _, Set.empty_inter _⟩
      rw [Set.empty_union]
      simp
    rw [SkeinAlgebra.mk_eq_neg_two_mul_of_isLoopRemoval h2 (isCurveDiagram_empty _) hloop,
      SkeinAlgebra.mk_empty, mul_one]
  rw [hunion, SkeinAlgebra.mk_union_of_transverse h1 h2 (hunion ▸ h12)
    transverse_sphere_circles, mk_sphere_line.2.2, hmk2]
  norm_num

/-- The skein algebra is generated, as a ring, by the classes of the curve diagrams. -/
theorem closure_range_mk {S : Type*} [TopologicalSpace S] (M : Set S) :
    Subring.closure (Set.range (SkeinAlgebra.mk M)) = ⊤ := by
  have key : ∀ f : MvPolynomial (Diagram M) ℤ,
      SkeinAlgebra.ofPolynomial M f ∈ Subring.closure (Set.range (SkeinAlgebra.mk M)) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      rw [eq_intCast MvPolynomial.C a, map_intCast]
      exact intCast_mem _ a
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | mul_X p K hp =>
      rw [map_mul]
      refine mul_mem hp (Subring.subset_closure ⟨K.1, ?_⟩)
      exact SkeinAlgebra.mk_of_isCurveDiagram K.2
  rw [eq_top_iff]
  rintro x -
  obtain ⟨f, rfl⟩ := SkeinAlgebra.ofPolynomial_surjective M x
  exact key f

/-- The universal property of the skein algebra: a function on subsets with values in a
commutative ring that satisfies the defining relations on curve diagrams extends uniquely to a
ring homomorphism. -/
theorem existsUnique_lift {S : Type*} [TopologicalSpace S] {M : Set S} {R : Type*} [CommRing R]
    (φ : Set S → R)
    (hiso : ∀ K K', IsCurveDiagram M K → IsCurveDiagram M K' → AmbientIsotopic M K K' →
      φ K = φ K')
    (hC : ∀ K K₁ K₂ p, IsCurveDiagram M K → IsCurveDiagram M K₁ → IsCurveDiagram M K₂ →
      IsResolution M K p K₁ K₂ → φ K = φ K₁ + φ K₂)
    (hU : ∀ K K', IsCurveDiagram M K → IsCurveDiagram M K' → IsLoopRemoval M K K' ∅ →
      φ K = -2 * φ K')
    (hP : ∀ K K' p, IsCurveDiagram M K → IsCurveDiagram M K' → IsLoopRemoval M K K' {p} →
      φ K = 2 * φ K')
    (hM : ∀ K, IsCurveDiagram M K → HasMonogon M K → φ K = 0)
    (hmul : ∀ K₁ K₂, IsCurveDiagram M K₁ → IsCurveDiagram M K₂ → IsCurveDiagram M (K₁ ∪ K₂) →
      Transverse M K₁ K₂ → φ (K₁ ∪ K₂) = φ K₁ * φ K₂)
    (hone : φ ∅ = 1) :
    ∃! F : SkeinAlgebra M →+* R, ∀ K, IsCurveDiagram M K → F (SkeinAlgebra.mk M K) = φ K := by
  obtain ⟨F, hF⟩ := SkeinAlgebra.exists_lift φ hiso hC hU hP hM hmul hone
  refine ⟨F, hF, fun G hG => SkeinAlgebra.ringHom_ext fun K hK => ?_⟩
  rw [hG K hK, hF K hK]

/-- A ring homomorphism to `ZMod 2` sends the empty diagram to `1` and every other diagram to
`0`. -/
theorem exists_ringHom_zmod_two_test {S : Type*} [TopologicalSpace S] (M : Set S) :
    ∃ F : SkeinAlgebra M →+* ZMod 2, F (SkeinAlgebra.mk M ∅) = 1 ∧
      ∀ K : Set S, K.Nonempty → F (SkeinAlgebra.mk M K) = 0 :=
  SkeinAlgebra.exists_ringHom_zmod_two M

/-! ### Irreducible diagrams -/

/-- The empty diagram is irreducible. -/
theorem isIrreducible_empty {S : Type*} [TopologicalSpace S] (M : Set S) :
    IsIrreducible M (∅ : Set S) := by
  refine ⟨isCurveDiagram_empty M, fun p hp => hp.elim, fun K' h => ?_, fun K' p h => ?_,
    fun h => ?_⟩
  · exact h.ssubset.1.2 (Set.empty_subset _)
  · exact h.ssubset.1.2 (Set.empty_subset _)
  · obtain ⟨p, hp, -⟩ := h.exists_mem_marked
    exact hp

/-- On the sphere with the marked points `0` and `∞`, the arc along the positive real half-line
is irreducible: it has no crossing and contains no loop at all. -/
theorem isIrreducible_sphere_ray :
    IsIrreducible ({((0 : ℂ) : OnePoint ℂ), ∞} : Set (OnePoint ℂ))
      ((↑) '' {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} ∪ {∞}) := by
  have hnocircle : ∀ B C : Set (OnePoint ℂ), IsDisk B C →
      ¬ C ⊆ ((↑) '' {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} ∪ {∞} : Set (OnePoint ℂ)) := by
    rintro B C ⟨f, hf, -, rfl⟩
    exact not_image_circle_subset_ray hf.continuous hf.injective
  refine ⟨isCurveDiagram_ray, ?_, ?_, ?_, ?_⟩
  · intro p hp hpM
    induction p using OnePoint.rec with
    | infty => exact absurd (Or.inr rfl) hpM
    | coe x =>
      have hx : x.im = 0 ∧ 0 ≤ x.re := coe_mem_image_coe_union_infty.1 hp
      have hx0 : x ≠ 0 := fun h => hpM (Or.inl (by rw [h]))
      exact planarAt_ray_of_pos hx.1
        (lt_of_le_of_ne hx.2 fun h => hx0 (Complex.ext h.symm hx.1))
  · rintro K' ⟨B, C, hBC, hK, -⟩
    exact hnocircle B C hBC (hK ▸ Set.subset_union_right)
  · rintro K' p ⟨B, C, hBC, hK, -⟩
    exact hnocircle B C hBC (hK ▸ Set.subset_union_right)
  · rintro ⟨B, C, K', p, hBC, -, hK, -⟩
    exact hnocircle B C hBC (hK ▸ Set.subset_union_right)

/-- An unknotted loop is not irreducible: relation (U) applies. -/
theorem not_isIrreducible_sphere_line :
    ¬ IsIrreducible (∅ : Set (OnePoint ℂ)) ((↑) '' {z : ℂ | z.im = 0} ∪ {∞}) := fun h =>
  h.2.2.1 ∅ isLoopRemoval_sphere_line

/-- A loop around a single puncture is not irreducible: relation (P) applies. -/
theorem not_isIrreducible_sphere_line_punctured :
    ¬ IsIrreducible ({((Complex.I : ℂ) : OnePoint ℂ), ((-Complex.I : ℂ) : OnePoint ℂ)} :
      Set (OnePoint ℂ)) ((↑) '' {z : ℂ | z.im = 0} ∪ {∞}) := fun h =>
  h.2.2.2.1 ∅ _ isLoopRemoval_sphere_line_punctured

/-- A loop that bounds a monogon at a marked point is not irreducible: relation (M) applies. -/
theorem not_isIrreducible_sphere_line_marked :
    ¬ IsIrreducible ({((0 : ℂ) : OnePoint ℂ)} : Set (OnePoint ℂ))
      ((↑) '' {z : ℂ | z.im = 0} ∪ {∞}) := fun h =>
  h.2.2.2.2 hasMonogon_sphere_line

/-- An irreducible diagram has no crossing. -/
theorem IsIrreducible.not_isCrossing {S : Type*} [TopologicalSpace S] {M K : Set S}
    (h : IsIrreducible M K) (p : S) : ¬ IsCrossing M K p := by
  rintro ⟨hpK, hpM, e₂, h₂, h₂0, h₂K⟩
  obtain ⟨e₁, h₁, h₁0, h₁K⟩ := h.2.1 p hpK hpM
  exact not_line_and_cross e₁ e₂ h₁ h₁0 h₁K h₂ h₂0 h₂K

/-- A subset is an irreducible diagram exactly when it is a curve diagram of complexity
`(0, 0)`: it has no crossing, no loop of it bounds a disc with at most one marked point, none
of them on the loop, that misses the rest of the diagram, and it has no monogon at a marked
point. -/
theorem isIrreducible_iff_forall_not_isCrossing {S : Type*} [TopologicalSpace S] {M K : Set S} :
    IsIrreducible M K ↔ IsCurveDiagram M K ∧ (∀ p, ¬ IsCrossing M K p) ∧
      (∀ K' P : Set S, P.Subsingleton → ¬ IsLoopRemoval M K K' P) ∧ ¬ HasMonogon M K := by
  constructor
  · intro h
    refine ⟨h.1, h.not_isCrossing, fun K' P hP hl => ?_, h.2.2.2.2⟩
    rcases hP.eq_empty_or_singleton with rfl | ⟨p, rfl⟩
    · exact h.2.2.1 K' hl
    · exact h.2.2.2.1 K' p hl
  · rintro ⟨hK, hc, hl, hm⟩
    exact ⟨hK, fun p hp hpM => (hK.planarAt_line_iff_not_isCrossing hp hpM).2 (hc p),
      fun K' => hl K' ∅ Set.subsingleton_empty, fun K' p => hl K' {p} Set.subsingleton_singleton,
      hm⟩

/-- Two great circles that cross are not irreducible. -/
theorem not_isIrreducible_sphere_cross :
    ¬ IsIrreducible (∅ : Set (OnePoint ℂ)) ((↑) '' cross ∪ {∞}) := fun h =>
  h.not_isCrossing ((0 : ℂ) : OnePoint ℂ)
    ⟨coe_mem_image_coe_union_infty.2 (Or.inl rfl), Set.notMem_empty _,
      planarAt_crossCircles_zero⟩

/-- An irreducible diagram is a curve diagram, and a subset that is not a curve diagram is not
irreducible. -/
theorem IsIrreducible.isCurveDiagram {S : Type*} [TopologicalSpace S] {M K : Set S}
    (h : IsIrreducible M K) : IsCurveDiagram M K :=
  h.1

/-- An irreducible diagram is a finite union of simple closed curves that avoid the marked
points and of simple arcs between marked points, any two of which meet at most in marked points:
the diagrams that remain after the reductions are the collections of simple loops and simple
arcs.  A simple closed curve is the image of an embedding of the circle; a simple arc is the
image of a path that starts and ends at marked points, avoids the marked points in between, and
is injective except that its two end points may agree. -/
theorem IsIrreducible.exists_finite_simple_curves {S : Type*} [TopologicalSpace S] [T2Space S]
    {M K : Set S} (h : IsIrreducible M K) :
    ∃ 𝒞 : Set (Set S), 𝒞.Finite ∧ ⋃₀ 𝒞 = K ∧
      (∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, C ≠ C' → C ∩ C' ⊆ M) ∧
      ∀ C ∈ 𝒞, (C ∩ M = ∅ ∧ ∃ γ : Circle → S, Topology.IsEmbedding γ ∧ Set.range γ = C) ∨
        ∃ γ : unitInterval → S, Continuous γ ∧ Set.range γ = C ∧ γ 0 ∈ M ∧ γ 1 ∈ M ∧
          (∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M) ∧
          ∀ s t, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) :=
  exists_simple_curves_of_forall_not_isCrossing h.isCurveDiagram h.not_isCrossing

/-- If an irreducible diagram is the boundary circle of a closed disc, then the disc contains
at least two marked points: with none relation (U) would apply, and with one relation (P) or,
if the marked point lies on the circle, relation (M). -/
theorem IsIrreducible.nontrivial_of_isDisk {S : Type*} [TopologicalSpace S] {M K B : Set S}
    (h : IsIrreducible M K) (hB : IsDisk B K) : (B ∩ M).Nontrivial := by
  by_contra hnt
  rcases (Set.not_nontrivial_iff.1 hnt).eq_empty_or_singleton with h0 | ⟨p, hp⟩
  · exact h.2.2.1 ∅ ⟨B, K, hB, (Set.empty_union K).symm, Set.inter_empty B, h0,
      Set.empty_inter K⟩
  · by_cases hpK : p ∈ K
    · exact h.2.2.2.2 ⟨B, K, ∅, p, hB, isClosed_empty, (Set.empty_union K).symm, by simp, hp,
        hpK⟩
    · exact h.2.2.2.1 ∅ p ⟨B, K, hB, (Set.empty_union K).symm, Set.inter_empty B, hp,
        Set.singleton_inter_eq_empty.2 hpK⟩

/-- On a surface without marked points an irreducible diagram does not bound a disc, in the
sense used for curves on surfaces. -/
theorem IsIrreducible.not_boundsDisk {S : Type*} [TopologicalSpace S] {K : Set S}
    (h : IsIrreducible (∅ : Set S) K) : ¬ Surface.BoundsDisk K := fun hK => by
  obtain ⟨B, hB⟩ := (boundsDisk_iff_exists_isDisk K).1 hK
  obtain ⟨a, ha, -⟩ := h.nontrivial_of_isDisk hB
  exact ha.2

/-! ### The unit circle of the plane -/

/-- The discs bounded by the unit circle of the plane: when no marked point lies on it, the unit
circle is a loop bounding a disc that misses the rest `K'` of a diagram and contains the marked
points `P` exactly if `K'` is empty and `P` is the set of the marked points in the closed unit
disc. -/
theorem isLoopRemoval_plane_circle_iff {M K' P : Set ℂ}
    (hM : M ∩ Metric.sphere (0 : ℂ) 1 = ∅) :
    IsLoopRemoval M (Metric.sphere (0 : ℂ) 1) K' P ↔
      K' = ∅ ∧ P = Metric.closedBall (0 : ℂ) 1 ∩ M :=
  isLoopRemoval_unit_circle_iff hM

/-- In the plane with the two punctures `1/2` and `-1/2`, the unit circle is an irreducible
diagram, a simple loop that is not removable: the only disc that it bounds contains both
punctures. -/
theorem isIrreducible_plane_circle :
    IsIrreducible ({1 / 2, -1 / 2} : Set ℂ) (Metric.sphere (0 : ℂ) 1) := by
  have hM : ({1 / 2, -1 / 2} : Set ℂ) ∩ Metric.sphere (0 : ℂ) 1 = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨rfl | rfl, hz⟩
    · norm_num at hz
    · norm_num at hz
  refine isIrreducible_unit_circle hM (a := 1 / 2) (b := -1 / 2) (by norm_num) ⟨?_, Or.inl rfl⟩
    ⟨?_, Or.inr rfl⟩
  · norm_num
  · norm_num

/-- The unit circle of the plane, with no marked point on it, is irreducible exactly when the
closed unit disc contains at least two marked points: the closed unit disc is the only disc
that the circle bounds. -/
theorem isIrreducible_plane_circle_iff {M : Set ℂ} (hM : M ∩ Metric.sphere (0 : ℂ) 1 = ∅) :
    IsIrreducible M (Metric.sphere (0 : ℂ) 1) ↔
      (Metric.closedBall (0 : ℂ) 1 ∩ M).Nontrivial := by
  constructor
  · intro h
    by_contra hnt
    rcases (Set.not_nontrivial_iff.1 hnt).eq_empty_or_singleton with h0 | ⟨p, hp⟩
    · exact h.2.2.1 ∅ ((isLoopRemoval_unit_circle_iff hM).2 ⟨rfl, h0.symm⟩)
    · exact h.2.2.2.1 ∅ p ((isLoopRemoval_unit_circle_iff hM).2 ⟨rfl, hp.symm⟩)
  · rintro ⟨a, ha, b, hb, hab⟩
    exact isIrreducible_unit_circle hM hab ha hb

/-- In the plane without marked points the unit circle is not irreducible: relation (U)
applies, and its class is `-2`. -/
theorem not_isIrreducible_plane_circle :
    ¬ IsIrreducible (∅ : Set ℂ) (Metric.sphere (0 : ℂ) 1) ∧
      SkeinAlgebra.mk (∅ : Set ℂ) (Metric.sphere (0 : ℂ) 1) = -2 := by
  have hloop : IsLoopRemoval (∅ : Set ℂ) (Metric.sphere (0 : ℂ) 1) ∅ ∅ :=
    (isLoopRemoval_unit_circle_iff (Set.empty_inter _)).2 ⟨rfl, by simp⟩
  refine ⟨fun h => h.2.2.1 ∅ hloop, ?_⟩
  rw [SkeinAlgebra.mk_eq_neg_two_mul_of_isLoopRemoval
    (isCurveDiagram_unit_circle (Set.empty_inter _)) (isCurveDiagram_empty _) hloop,
    SkeinAlgebra.mk_empty, mul_one]

/-- In the plane with the puncture `0` the unit circle, a loop around the puncture, is not
irreducible: relation (P) applies, and its class is `2`. -/
theorem not_isIrreducible_plane_circle_punctured :
    ¬ IsIrreducible ({0} : Set ℂ) (Metric.sphere (0 : ℂ) 1) ∧
      SkeinAlgebra.mk ({0} : Set ℂ) (Metric.sphere (0 : ℂ) 1) = 2 := by
  have hM : ({0} : Set ℂ) ∩ Metric.sphere (0 : ℂ) 1 = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨rfl, hz⟩
    simp at hz
  have hloop : IsLoopRemoval ({0} : Set ℂ) (Metric.sphere (0 : ℂ) 1) ∅ {0} := by
    refine (isLoopRemoval_unit_circle_iff hM).2 ⟨rfl, ?_⟩
    ext z
    constructor
    · rintro rfl
      exact ⟨by simp, rfl⟩
    · rintro ⟨-, hz⟩
      exact hz
  refine ⟨fun h => h.2.2.2.1 ∅ 0 hloop, ?_⟩
  rw [SkeinAlgebra.mk_eq_two_mul_of_isLoopRemoval (isCurveDiagram_unit_circle hM)
    (isCurveDiagram_empty _) hloop, SkeinAlgebra.mk_empty, mul_one]

/-! ### Loops based at a marked point -/

/-- The unit circle of the plane is a curve diagram also when marked points lie on it, as long
as they are finitely many: at each of its points the circle is a line, which at a marked point
is the union of the two opposite rays in the directions `1` and `-1`. -/
theorem isCurveDiagram_plane_circle_marked {M : Set ℂ}
    (hM : (Metric.sphere (0 : ℂ) 1 ∩ M).Finite) : IsCurveDiagram M (Metric.sphere (0 : ℂ) 1) := by
  refine ⟨isCompact_sphere 0 1, fun p hp _ => Or.inl (planarAt_unit_circle hp),
    fun p hp _ => ⟨{1, -1}, by simp, ?_, Or.inl ?_⟩, hM⟩
  · intro u hu
    rcases Finset.mem_insert.1 hu with rfl | hu
    · simp
    · rw [Finset.mem_singleton.1 hu]
      simp
  · rw [star_pair]
    exact planarAt_unit_circle hp

/-- The monogons of the unit circle of the plane: the closed unit disc is the only disc that the
circle bounds, so the circle is a monogon exactly if the closed unit disc contains exactly one
marked point and this point lies on the circle. -/
theorem hasMonogon_plane_circle_iff {M : Set ℂ} :
    HasMonogon M (Metric.sphere (0 : ℂ) 1) ↔
      ∃ p ∈ Metric.sphere (0 : ℂ) 1, Metric.closedBall (0 : ℂ) 1 ∩ M = {p} := by
  constructor
  · rintro ⟨B, C, K', p, ⟨f, hf, rfl, rfl⟩, -, hK, -, hBM, hpC⟩
    have hsub : f '' {w | ‖(w : ℂ)‖ = 1} ⊆ {z : ℂ | ‖z‖ = 1} := by
      rw [setOf_norm_eq_one, hK]
      exact Set.subset_union_right
    have hrange := range_eq_of_image_unit_circle_subset hf.continuous hf.injective hsub
    refine ⟨p, ?_, ?_⟩
    · rw [← setOf_norm_eq_one]
      exact hsub hpC
    · rw [← hBM, hrange]
      congr 1
      ext z
      simp
  · rintro ⟨p, hp, hpM⟩
    exact ⟨_, _, ∅, p, isDisk_closedBall, isClosed_empty, (Set.empty_union _).symm, by simp,
      hpM, hp⟩

/-- A loop based at a marked point that goes around a second marked point is irreducible: in the
plane with the marked points `1` and `0` the unit circle, a loop from `1` to `1`, is an
irreducible diagram.  It is not a monogon, because the only disc that it bounds contains the
marked point `0` besides `1`. -/
theorem isIrreducible_plane_circle_based :
    IsIrreducible ({1, 0} : Set ℂ) (Metric.sphere (0 : ℂ) 1) ∧
      ¬ HasMonogon ({1, 0} : Set ℂ) (Metric.sphere (0 : ℂ) 1) := by
  have h1 : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 ∩ ({1, 0} : Set ℂ) :=
    ⟨by simp, Or.inl rfl⟩
  have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 ∩ ({1, 0} : Set ℂ) :=
    ⟨by simp, Or.inr rfl⟩
  have hmono : ¬ HasMonogon ({1, 0} : Set ℂ) (Metric.sphere (0 : ℂ) 1) := by
    rw [hasMonogon_plane_circle_iff]
    rintro ⟨p, -, hp⟩
    rw [hp] at h1 h0
    exact one_ne_zero (h1.trans h0.symm)
  have hloop : ∀ K' P : Set ℂ, IsLoopRemoval ({1, 0} : Set ℂ) (Metric.sphere (0 : ℂ) 1) K' P →
      P = {z : ℂ | ‖z‖ ≤ 1} ∩ ({1, 0} : Set ℂ) := by
    intro K' P h
    rw [← setOf_norm_eq_one] at h
    exact (eq_of_loopRemoval_unit_circle (j := id) continuous_id Function.injective_id h).2
  have hball : {z : ℂ | ‖z‖ ≤ 1} = Metric.closedBall (0 : ℂ) 1 := by
    ext z
    simp
  refine ⟨⟨isCurveDiagram_plane_circle_marked ((Set.toFinite _).subset Set.inter_subset_right),
    fun p hp _ => planarAt_unit_circle hp, fun K' h => ?_, fun K' p h => ?_, hmono⟩, hmono⟩
  · have h2 := hloop K' ∅ h
    rw [hball] at h2
    rw [← h2] at h0
    exact h0
  · have h2 := hloop K' {p} h
    rw [hball] at h2
    rw [← h2] at h1 h0
    exact one_ne_zero (h1.trans h0.symm)

/-- Without the second marked point the same loop is a monogon: in the plane with the single
marked point `1` the unit circle has a monogon at `1`, and its class is `0`. -/
theorem mk_plane_circle_based :
    HasMonogon ({1} : Set ℂ) (Metric.sphere (0 : ℂ) 1) ∧
      SkeinAlgebra.mk ({1} : Set ℂ) (Metric.sphere (0 : ℂ) 1) = 0 := by
  have hmono : HasMonogon ({1} : Set ℂ) (Metric.sphere (0 : ℂ) 1) := by
    rw [hasMonogon_plane_circle_iff]
    refine ⟨1, by simp, ?_⟩
    ext z
    constructor
    · rintro ⟨-, hz⟩
      exact hz
    · rintro rfl
      exact ⟨by simp, rfl⟩
  exact ⟨hmono, SkeinAlgebra.mk_eq_zero_of_hasMonogon
    (isCurveDiagram_plane_circle_marked ((Set.toFinite _).subset Set.inter_subset_right)) hmono⟩

/-! ### The crossing relation on Hausdorff surfaces -/

/-- Relation (C) on a Hausdorff surface needs no hypothesis on the resolutions: the class of a
curve diagram is the sum of the classes of its two resolutions at a crossing. -/
theorem mk_eq_add_of_isResolution_of_isCurveDiagram {S : Type*} [TopologicalSpace S] [T2Space S]
    {M K K₁ K₂ : Set S} {p : S} (hK : IsCurveDiagram M K) (h : IsResolution M K p K₁ K₂) :
    SkeinAlgebra.mk M K = SkeinAlgebra.mk M K₁ + SkeinAlgebra.mk M K₂ :=
  SkeinAlgebra.mk_eq_add_of_isResolution_of_t2 hK h

/-- Removing a kink changes the sign (Proposition 3.3 of the source, for the first Reidemeister
move): if one resolution `K₁` of the diagram `K` at a crossing is the other resolution `K₂`
together with a loop that bounds a disc without marked points and disjoint from `K₂`, then
`⟨K⟩ = -⟨K₂⟩`. -/
theorem mk_eq_neg_of_isResolution_of_isLoopRemoval {S : Type*} [TopologicalSpace S] [T2Space S]
    {M K K₁ K₂ : Set S} {p : S} (hK : IsCurveDiagram M K) (h : IsResolution M K p K₁ K₂)
    (hl : IsLoopRemoval M K₁ K₂ ∅) : SkeinAlgebra.mk M K = -SkeinAlgebra.mk M K₂ :=
  SkeinAlgebra.mk_eq_neg_of_kink hK h hl

/-- Removing a bigon does not change the class (Proposition 3.3 of the source, for the second
Reidemeister move).  Let `K` have crossings at `p` and `q`, the two corners of a bigon, and
resolve it at `p` and then at `q`.  Of the four results, two are ambient isotopic to one
diagram `D`, with two turnbacks, a third is `D` together with a loop that bounds a disc without
marked points and disjoint from `D`, and the fourth, `K₁₁`, has the two strands apart.  Then
`⟨K⟩ = ⟨K₁₁⟩`: the other three classes cancel, as `1 + 1 - 2 = 0`. -/
theorem mk_eq_of_bigon {S : Type*} [TopologicalSpace S] [T2Space S]
    {M K K₁ K₂ K₁₁ K₁₂ K₂₁ K₂₂ D : Set S} {p q : S} (hK : IsCurveDiagram M K)
    (hp : IsResolution M K p K₁ K₂) (hq₁ : IsResolution M K₁ q K₁₁ K₁₂)
    (hq₂ : IsResolution M K₂ q K₂₁ K₂₂) (h₁₂ : AmbientIsotopic M K₁₂ D)
    (h₂₁ : AmbientIsotopic M K₂₁ D) (h₂₂ : IsLoopRemoval M K₂₂ D ∅) :
    SkeinAlgebra.mk M K = SkeinAlgebra.mk M K₁₁ := by
  have hK₁ := (isCurveDiagram_of_isResolution hp hK).1
  have hK₂ := (isCurveDiagram_of_isResolution hp hK).2
  have hK₁₂ := (isCurveDiagram_of_isResolution hq₁ hK₁).2
  have hK₂₁ := (isCurveDiagram_of_isResolution hq₂ hK₂).1
  have hK₂₂ := (isCurveDiagram_of_isResolution hq₂ hK₂).2
  have hD : IsCurveDiagram M D := h₁₂.isCurveDiagram_iff.1 hK₁₂
  rw [mk_eq_add_of_isResolution_of_isCurveDiagram hK hp,
    mk_eq_add_of_isResolution_of_isCurveDiagram hK₁ hq₁,
    mk_eq_add_of_isResolution_of_isCurveDiagram hK₂ hq₂,
    SkeinAlgebra.mk_eq_of_ambientIsotopic hK₁₂ hD h₁₂,
    SkeinAlgebra.mk_eq_of_ambientIsotopic hK₂₁ hD h₂₁,
    SkeinAlgebra.mk_eq_neg_two_mul_of_isLoopRemoval hK₂₂ hD h₂₂]
  ring

/-- Moving a strand across a crossing does not change the class (Proposition 3.3 of the source,
for the third Reidemeister move).  Let `K` have a crossing at `p` and `K'` a crossing at `p'`;
in the source two strands cross there, and a third strand of `K` passes on one side of the
crossing, of `K'` on the other side.  Resolve `K` at `p` and `K'` at `p'`.  The first
resolutions `K₁`, `K₁'`, in which the third strand meets each of the two new strands once, are
ambient isotopic.  In the second resolutions `K₂`, `K₂'` the third strand and one of the new
strands form a bigon, with corners `q`, `r` and `q'`, `r'`; removing the two bigons as in
`mk_eq_of_bigon` leaves the diagrams `E`, `E'`, which are ambient isotopic.  Then
`⟨K⟩ = ⟨K'⟩`. -/
theorem mk_eq_of_triangle {S : Type*} [TopologicalSpace S] [T2Space S]
    {M K K₁ K₂ L₁ L₂ E L₁₂ L₂₁ L₂₂ D K' K₁' K₂' L₁' L₂' E' L₁₂' L₂₁' L₂₂' D' : Set S}
    {p q r p' q' r' : S} (hK : IsCurveDiagram M K) (hK' : IsCurveDiagram M K')
    (hp : IsResolution M K p K₁ K₂) (hp' : IsResolution M K' p' K₁' K₂')
    (h₁ : AmbientIsotopic M K₁ K₁')
    (hq : IsResolution M K₂ q L₁ L₂) (hr₁ : IsResolution M L₁ r E L₁₂)
    (hr₂ : IsResolution M L₂ r L₂₁ L₂₂) (h₁₂ : AmbientIsotopic M L₁₂ D)
    (h₂₁ : AmbientIsotopic M L₂₁ D) (h₂₂ : IsLoopRemoval M L₂₂ D ∅)
    (hq' : IsResolution M K₂' q' L₁' L₂') (hr₁' : IsResolution M L₁' r' E' L₁₂')
    (hr₂' : IsResolution M L₂' r' L₂₁' L₂₂') (h₁₂' : AmbientIsotopic M L₁₂' D')
    (h₂₁' : AmbientIsotopic M L₂₁' D') (h₂₂' : IsLoopRemoval M L₂₂' D' ∅)
    (hE : AmbientIsotopic M E E') :
    SkeinAlgebra.mk M K = SkeinAlgebra.mk M K' := by
  have hK₁ := (isCurveDiagram_of_isResolution hp hK).1
  have hK₂ := (isCurveDiagram_of_isResolution hp hK).2
  have hK₁' := (isCurveDiagram_of_isResolution hp' hK').1
  have hK₂' := (isCurveDiagram_of_isResolution hp' hK').2
  have hE₁ := (isCurveDiagram_of_isResolution hr₁ (isCurveDiagram_of_isResolution hq hK₂).1).1
  have hE₁' :=
    (isCurveDiagram_of_isResolution hr₁' (isCurveDiagram_of_isResolution hq' hK₂').1).1
  rw [mk_eq_add_of_isResolution_of_isCurveDiagram hK hp,
    mk_eq_add_of_isResolution_of_isCurveDiagram hK' hp',
    SkeinAlgebra.mk_eq_of_ambientIsotopic hK₁ hK₁' h₁,
    mk_eq_of_bigon hK₂ hq hr₁ hr₂ h₁₂ h₂₁ h₂₂, mk_eq_of_bigon hK₂' hq' hr₁' hr₂' h₁₂' h₂₁' h₂₂',
    SkeinAlgebra.mk_eq_of_ambientIsotopic hE₁ hE₁' hE]

/-- Relation (C) evaluated on the sphere without marked points: the classes of the two
resolutions at `0` of the two great circles through `0` and `∞` add up to the class `4` of the
two circles. -/
theorem mk_sphere_smoothing_add :
    SkeinAlgebra.mk (∅ : Set (OnePoint ℂ)) ((↑) '' smoothing 1 ∪ {∞}) +
      SkeinAlgebra.mk (∅ : Set (OnePoint ℂ)) ((↑) '' smoothing (-1) ∪ {∞}) = 4 := by
  rw [← SkeinAlgebra.mk_eq_add_of_isResolution_of_t2 isCurveDiagram_sphere_cross
    isResolution_sphere_cross, mk_sphere_cross.2.2]

/-- The classes of the two resolutions of a crossing do not depend on the chart: on a Hausdorff
space with a closed set of marked points, two pairs of resolutions of a curve diagram at the
same crossing have the same two classes in the skein algebra, in the same or in the opposite
order. -/
theorem mk_resolution_chart_independent {S : Type*} [TopologicalSpace S] [T2Space S]
    {M K K₁ K₂ K₁' K₂' : Set S} {p : S} (hM : IsClosed M) (hK : IsCurveDiagram M K)
    (h : IsResolution M K p K₁ K₂) (h' : IsResolution M K p K₁' K₂') :
    (SkeinAlgebra.mk M K₁ = SkeinAlgebra.mk M K₁' ∧
        SkeinAlgebra.mk M K₂ = SkeinAlgebra.mk M K₂') ∨
      (SkeinAlgebra.mk M K₁ = SkeinAlgebra.mk M K₂' ∧
        SkeinAlgebra.mk M K₂ = SkeinAlgebra.mk M K₁') := by
  have h1 := h.isCurveDiagram_left hK
  have h2 := h.isCurveDiagram_right hK
  have h1' := h'.isCurveDiagram_left hK
  have h2' := h'.isCurveDiagram_right hK
  rcases h.ambientIsotopic_or hM h' with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨SkeinAlgebra.mk_eq_of_ambientIsotopic h1 h1' a,
      SkeinAlgebra.mk_eq_of_ambientIsotopic h2 h2' b⟩
  · exact Or.inr ⟨SkeinAlgebra.mk_eq_of_ambientIsotopic h1 h2' a,
      SkeinAlgebra.mk_eq_of_ambientIsotopic h2 h1' b⟩

/-! ### The relations in general form, and the product -/

/-- Relation (U): a loop that bounds a disc without marked points, away from the rest of the
diagram, is removed at the cost of the factor `-2`. -/
theorem mk_eq_neg_two_mul_of_isLoopRemoval_test {S : Type*} [TopologicalSpace S]
    {M K K' : Set S} (hK : IsCurveDiagram M K) (hK' : IsCurveDiagram M K')
    (h : IsLoopRemoval M K K' ∅) : SkeinAlgebra.mk M K = -2 * SkeinAlgebra.mk M K' :=
  SkeinAlgebra.mk_eq_neg_two_mul_of_isLoopRemoval hK hK' h

/-- Relation (P): a loop that bounds a disc with exactly one marked point, inside the disc and
away from the rest of the diagram, is removed at the cost of the factor `2`. -/
theorem mk_eq_two_mul_of_isLoopRemoval_test {S : Type*} [TopologicalSpace S]
    {M K K' : Set S} {p : S} (hK : IsCurveDiagram M K) (hK' : IsCurveDiagram M K')
    (h : IsLoopRemoval M K K' {p}) : SkeinAlgebra.mk M K = 2 * SkeinAlgebra.mk M K' :=
  SkeinAlgebra.mk_eq_two_mul_of_isLoopRemoval hK hK' h

/-- Relation (M): a diagram with an embedded monogon at a marked point has class `0`. -/
theorem mk_eq_zero_of_hasMonogon_test {S : Type*} [TopologicalSpace S] {M K : Set S}
    (hK : IsCurveDiagram M K) (h : HasMonogon M K) : SkeinAlgebra.mk M K = 0 :=
  SkeinAlgebra.mk_eq_zero_of_hasMonogon hK h

/-- The product is the union of diagrams in transverse position. -/
theorem mk_union_of_transverse_test {S : Type*} [TopologicalSpace S] {M K₁ K₂ : Set S}
    (hK₁ : IsCurveDiagram M K₁) (hK₂ : IsCurveDiagram M K₂) (hK : IsCurveDiagram M (K₁ ∪ K₂))
    (h : Transverse M K₁ K₂) :
    SkeinAlgebra.mk M (K₁ ∪ K₂) = SkeinAlgebra.mk M K₁ * SkeinAlgebra.mk M K₂ :=
  SkeinAlgebra.mk_union_of_transverse hK₁ hK₂ hK h

/-- Disjoint subsets are in transverse position. -/
theorem transverse_of_disjoint {S : Type*} [TopologicalSpace S] {M K₁ K₂ : Set S}
    (hd : Disjoint K₁ K₂) : Transverse M K₁ K₂ :=
  ⟨fun _ hp => (Set.disjoint_left.1 hd hp.1 hp.2).elim,
    fun _ hp => (Set.disjoint_left.1 hd hp.1 hp.2).elim⟩

/-- On a Hausdorff space the class of the union of two disjoint curve diagrams is the product
of their classes. -/
theorem mk_union_of_disjoint {S : Type*} [TopologicalSpace S] [T2Space S] {M K₁ K₂ : Set S}
    (hK₁ : IsCurveDiagram M K₁) (hK₂ : IsCurveDiagram M K₂) (hd : Disjoint K₁ K₂) :
    SkeinAlgebra.mk M (K₁ ∪ K₂) = SkeinAlgebra.mk M K₁ * SkeinAlgebra.mk M K₂ :=
  SkeinAlgebra.mk_union_of_transverse hK₁ hK₂ (hK₁.union_of_disjoint hK₂ hd)
    (transverse_of_disjoint hd)

/-- The product of the classes of two curve diagrams in general position is the class of their
union: on a Hausdorff space, for two curve diagrams in transverse position without a common
marked point, the union is a curve diagram and `⟨K₁⟩ ⟨K₂⟩ = ⟨K₁ ∪ K₂⟩`. -/
theorem mk_mul_mk_of_transverse {S : Type*} [TopologicalSpace S] [T2Space S] {M K₁ K₂ : Set S}
    (hK₁ : IsCurveDiagram M K₁) (hK₂ : IsCurveDiagram M K₂) (ht : Transverse M K₁ K₂)
    (hM : ∀ p ∈ K₁ ∩ K₂, p ∉ M) :
    IsCurveDiagram M (K₁ ∪ K₂) ∧
      SkeinAlgebra.mk M K₁ * SkeinAlgebra.mk M K₂ = SkeinAlgebra.mk M (K₁ ∪ K₂) := by
  have hK := (hK₁.union_of_transverse hK₂ fun p hp => ⟨hM p hp, ht.1 p hp (hM p hp)⟩).1
  exact ⟨hK, (SkeinAlgebra.mk_union_of_transverse hK₁ hK₂ hK ht).symm⟩

/-- In the plane without marked points the unit circle and its translate by `3` are disjoint
loops, each of class `-2`, and their union has class `4`. -/
theorem mk_plane_two_circles :
    SkeinAlgebra.mk (∅ : Set ℂ) (Metric.sphere (0 : ℂ) 1 ∪ Metric.sphere (3 : ℂ) 1) = 4 := by
  have h0 : IsCurveDiagram (∅ : Set ℂ) (Metric.sphere (0 : ℂ) 1) :=
    isCurveDiagram_unit_circle (Set.empty_inter _)
  have hiso : AmbientIsotopic (∅ : Set ℂ) (Metric.sphere (0 : ℂ) 1) (Metric.sphere (3 : ℂ) 1) := by
    refine ⟨fun t => Homeomorph.addRight (((3 * (t : ℝ) : ℝ)) : ℂ), ?_, ?_,
      fun _ _ hx => hx.elim, ?_⟩
    · exact continuous_snd.add (Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_subtype_val.comp continuous_fst)))
    · ext z
      simp
    · ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [mem_sphere_iff_norm] at hw ⊢
        simpa using hw
      · intro hz
        rw [mem_sphere_iff_norm] at hz
        refine ⟨z - 3, ?_, by simp⟩
        rw [mem_sphere_iff_norm]
        simpa using hz
  have h3 : IsCurveDiagram (∅ : Set ℂ) (Metric.sphere (3 : ℂ) 1) := hiso.isCurveDiagram_iff.1 h0
  have hd : Disjoint (Metric.sphere (0 : ℂ) 1) (Metric.sphere (3 : ℂ) 1) := by
    rw [Set.disjoint_left]
    intro z hz hz'
    rw [mem_sphere_iff_norm] at hz hz'
    have h1 : ‖(3 : ℂ)‖ ≤ ‖z - 0‖ + ‖z - 3‖ := by
      have := norm_sub_le (z - 0) (z - 3)
      simpa using this
    rw [hz, hz'] at h1
    norm_num at h1
  rw [mk_union_of_disjoint h0 h3 hd, ← SkeinAlgebra.mk_eq_of_ambientIsotopic h0 h3 hiso,
    not_isIrreducible_plane_circle.2]
  norm_num

/-- The product of the classes of two diagrams is the class of their union, once one of them
has been moved by an ambient isotopy into transverse position to the other. -/
theorem mk_mul_mk_of_ambientIsotopic {S : Type*} [TopologicalSpace S] {M K₁ K₂ K₂' : Set S}
    (hK₁ : IsCurveDiagram M K₁) (hK₂ : IsCurveDiagram M K₂) (hiso : AmbientIsotopic M K₂ K₂')
    (ht : Transverse M K₁ K₂') (hK : IsCurveDiagram M (K₁ ∪ K₂')) :
    SkeinAlgebra.mk M K₁ * SkeinAlgebra.mk M K₂ = SkeinAlgebra.mk M (K₁ ∪ K₂') := by
  have hK₂' : IsCurveDiagram M K₂' := hiso.isCurveDiagram_iff.1 hK₂
  rw [SkeinAlgebra.mk_eq_of_ambientIsotopic hK₂ hK₂' hiso,
    SkeinAlgebra.mk_union_of_transverse hK₁ hK₂' hK ht]

/-- General position gives the quotient of the free module back: if any two diagrams can be
brought into transverse position by an ambient isotopy of one of them, then the classes of the
diagrams span the skein algebra over `ℤ`, so that it is a quotient of the free `ℤ`-module on
the diagrams.  On a surface with finitely many marked points this is always possible,
`SkeinAlgebra.exists_linearEquiv_isotopyClasses`. -/
theorem span_range_mk_eq_top {S : Type*} [TopologicalSpace S] {M : Set S}
    (h : ∀ K₁ K₂ : Set S, IsCurveDiagram M K₁ → IsCurveDiagram M K₂ →
      ∃ K₂' : Set S, AmbientIsotopic M K₂ K₂' ∧ Transverse M K₁ K₂' ∧
        IsCurveDiagram M (K₁ ∪ K₂')) :
    Submodule.span ℤ (Set.range (SkeinAlgebra.mk M)) = ⊤ := by
  have hmul : ∀ x ∈ Submodule.span ℤ (Set.range (SkeinAlgebra.mk M)),
      ∀ y ∈ Submodule.span ℤ (Set.range (SkeinAlgebra.mk M)),
      x * y ∈ Submodule.span ℤ (Set.range (SkeinAlgebra.mk M)) := by
    intro x hx y hy
    have hxy := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at hxy
    refine Submodule.span_le.2 ?_ hxy
    rintro _ ⟨_, ⟨K₁, rfl⟩, _, ⟨K₂, rfl⟩, rfl⟩
    by_cases h₁ : IsCurveDiagram M K₁
    · by_cases h₂ : IsCurveDiagram M K₂
      · obtain ⟨K₂', hiso, ht, hK⟩ := h K₁ K₂ h₁ h₂
        exact Submodule.subset_span ⟨_, (mk_mul_mk_of_ambientIsotopic h₁ h₂ hiso ht hK).symm⟩
      · simp only [SkeinAlgebra.mk_of_not_isCurveDiagram h₂, mul_zero]
        exact zero_mem _
    · simp only [SkeinAlgebra.mk_of_not_isCurveDiagram h₁, zero_mul]
      exact zero_mem _
  rw [eq_top_iff]
  rintro x -
  have hx : x ∈ Subring.closure (Set.range (SkeinAlgebra.mk M)) := by
    rw [closure_range_mk]
    trivial
  induction hx using Subring.closure_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | one => exact Submodule.subset_span ⟨∅, SkeinAlgebra.mk_empty M⟩
  | add x y _ _ hx hy => exact add_mem hx hy
  | neg x _ hx => exact Submodule.neg_mem _ hx
  | mul x y _ _ hx hy => exact hmul x hx y hy

/-! ### Parallel copies and the doubled loop -/

/-- Two parallel copies of a diagram (Example 4.2 of the source, `Bang₂(L) = z²`): the class of
the union of a diagram `L` and a disjoint ambient isotopic copy `L'` is `⟨L⟩²`. -/
theorem mk_union_parallel_eq_sq {S : Type*} [TopologicalSpace S] [T2Space S] {M L L' : Set S}
    (hL : IsCurveDiagram M L) (hiso : AmbientIsotopic M L L') (hd : Disjoint L L') :
    SkeinAlgebra.mk M (L ∪ L') = SkeinAlgebra.mk M L ^ 2 := by
  have hL' : IsCurveDiagram M L' := hiso.isCurveDiagram_iff.1 hL
  rw [mk_union_of_disjoint hL hL' hd, ← SkeinAlgebra.mk_eq_of_ambientIsotopic hL hL' hiso, sq]

/-- The loop that runs twice around a loop (Example 4.2 and Proposition 4.4 of the source for
`n = 2`, `Brac₂(L) = z² - 2`): if the two resolutions of a diagram `K` at a crossing are two
parallel copies of `L` and a single loop that bounds a disc without marked points, then
`⟨K⟩ = ⟨L⟩² - 2`. -/
theorem mk_eq_sq_sub_two_of_isResolution {S : Type*} [TopologicalSpace S] [T2Space S]
    {M K L L' K₂ : Set S} {p : S} (hK : IsCurveDiagram M K)
    (hp : IsResolution M K p (L ∪ L') K₂) (hL : IsCurveDiagram M L)
    (hiso : AmbientIsotopic M L L') (hd : Disjoint L L') (h₂ : IsLoopRemoval M K₂ ∅ ∅) :
    SkeinAlgebra.mk M K = SkeinAlgebra.mk M L ^ 2 - 2 := by
  rw [mk_eq_add_of_isResolution_of_isCurveDiagram hK hp, mk_union_parallel_eq_sq hL hiso hd,
    SkeinAlgebra.mk_eq_neg_two_mul_of_isLoopRemoval (isCurveDiagram_of_isResolution hp hK).2
      (isCurveDiagram_empty M) h₂, SkeinAlgebra.mk_empty]
  ring

/-- The band of weight two (Example 4.2 of the source, `Band₂(L) = z² - 1`): the band is the
average of the two ways of joining two parallel strands along `L`.  One gives the two parallel
copies `L ∪ L'`, the other the loop `K` that runs twice around `L`, and the sum of their classes
is `2 (⟨L⟩² - 1)`. -/
theorem mk_union_parallel_add_mk_eq_two_mul {S : Type*} [TopologicalSpace S] [T2Space S]
    {M K L L' K₂ : Set S} {p : S} (hK : IsCurveDiagram M K)
    (hp : IsResolution M K p (L ∪ L') K₂) (hL : IsCurveDiagram M L)
    (hiso : AmbientIsotopic M L L') (hd : Disjoint L L') (h₂ : IsLoopRemoval M K₂ ∅ ∅) :
    SkeinAlgebra.mk M (L ∪ L') + SkeinAlgebra.mk M K = 2 * (SkeinAlgebra.mk M L ^ 2 - 1) := by
  rw [mk_union_parallel_eq_sq hL hiso hd, mk_eq_sq_sub_two_of_isResolution hK hp hL hiso hd h₂]
  ring

/-- The recursion of the bracelets (the step in the proof of Proposition 4.4 of the source):
resolve a diagram `B` at a crossing `p`.  If one resolution is the transverse union of a loop
`L` and a diagram `B'`, and the other resolution `K₂` has a kink, so that its resolutions at a
crossing `q` are a diagram `K₂₂` together with a loop that bounds a disc without marked points
and `K₂₂` itself, then `⟨B⟩ = ⟨L⟩ ⟨B'⟩ - ⟨K₂₂⟩`.  For the loops that run `n`, `n - 1` and `n - 2`
times around `L` this is the recursion `Tₙ(z) = z Tₙ₋₁(z) - Tₙ₋₂(z)` of the Chebyshev
polynomials. -/
theorem mk_eq_mul_sub_of_isResolution {S : Type*} [TopologicalSpace S] [T2Space S]
    {M B L B' K₂ K₂₁ K₂₂ : Set S} {p q : S} (hB : IsCurveDiagram M B)
    (hp : IsResolution M B p (L ∪ B') K₂) (hL : IsCurveDiagram M L) (hB' : IsCurveDiagram M B')
    (ht : Transverse M L B') (hq : IsResolution M K₂ q K₂₁ K₂₂)
    (hl : IsLoopRemoval M K₂₁ K₂₂ ∅) :
    SkeinAlgebra.mk M B =
      SkeinAlgebra.mk M L * SkeinAlgebra.mk M B' - SkeinAlgebra.mk M K₂₂ := by
  have hLB := (isCurveDiagram_of_isResolution hp hB).1
  have hK₂ := (isCurveDiagram_of_isResolution hp hB).2
  rw [mk_eq_add_of_isResolution_of_isCurveDiagram hB hp,
    SkeinAlgebra.mk_union_of_transverse hL hB' hLB ht,
    mk_eq_neg_of_isResolution_of_isLoopRemoval hK₂ hq hl]
  ring

/-! ### The loop that runs twice around the torus -/

/-- The loop that runs twice around the torus is a curve diagram of the torus without marked
points, and it has exactly one crossing, the point `(1, 1)`. -/
theorem isCurveDiagram_torusDouble :
    IsCurveDiagram (∅ : Set (Circle × Circle)) torusDouble ∧
      ∀ p, IsCrossing (∅ : Set (Circle × Circle)) torusDouble p ↔ p = (1, 1) := by
  have hc : Continuous fun a => -cutAngle a := continuous_cutAngle.neg
  have hcr : IsCrossing (∅ : Set (Circle × Circle)) torusDouble (1, 1) :=
    isResolution_torusDouble.isCrossing
  have hline : ∀ p ∈ torusDouble, p ≠ (1, 1) → PlanarAt torusDouble p {z : ℂ | z.im = 0} := by
    intro p hp hne
    rw [torusDouble_eq] at hp ⊢
    have hnot : ¬ (p ∈ torusGraph cutAngle ∧ p ∈ torusGraph fun a => -cutAngle a) := by
      intro h
      have h1 : p ∈ torusGraph cutAngle ∩ torusGraph fun a => -cutAngle a := h
      rw [torusGraph_cutAngle_inter] at h1
      exact hne h1
    rcases hp with hp | hp
    · refine planarAt_of_inter_eq (isClosed_torusGraph hc).isOpen_compl
        (fun h => hnot ⟨hp, h⟩) ?_ (planarAt_torusGraph continuous_cutAngle hp)
      ext q
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
      tauto
    · refine planarAt_of_inter_eq (isClosed_torusGraph continuous_cutAngle).isOpen_compl
        (fun h => hnot ⟨h, hp⟩) ?_ (planarAt_torusGraph hc hp)
      ext q
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
      tauto
  have hK : IsCurveDiagram (∅ : Set (Circle × Circle)) torusDouble := by
    refine ⟨?_, fun p hp _ => ?_, fun p _ hp => absurd hp (Set.notMem_empty p), by simp⟩
    · rw [torusDouble_eq]
      exact ((isClosed_torusGraph continuous_cutAngle).union (isClosed_torusGraph hc)).isCompact
    · by_cases h : p = (1, 1)
      · exact Or.inr (h ▸ hcr.2.2)
      · exact Or.inl (hline p hp h)
  refine ⟨hK, fun p => ⟨fun h => ?_, fun h => h ▸ hcr⟩⟩
  by_contra hne
  exact (hK.planarAt_line_iff_not_isCrossing h.1 h.2.1).1 (hline p h.1 hne) h

/-- The loop that runs twice around the torus is connected, and it meets the circle
`{a} × Circle` in the two points with angles `min |x| 2` and `-min |x| 2`, where `x` is the
angle of `a`; these are different unless `a = 1`. -/
theorem isConnected_torusDouble :
    IsConnected torusDouble ∧
      (∀ a : Circle, torusDouble ∩ {q : Circle × Circle | q.1 = a} =
        {(a, Circle.exp (cutAngle a)), (a, Circle.exp (-cutAngle a))}) ∧
      ∀ a : Circle, a ≠ 1 → Circle.exp (cutAngle a) ≠ Circle.exp (-cutAngle a) := by
  have hc : Continuous fun a => -cutAngle a := continuous_cutAngle.neg
  have hconn : ∀ c : Circle → ℝ, Continuous c → IsConnected (torusGraph c) := by
    intro c hc
    obtain ⟨h, -, -, -, h1⟩ := ambientIsotopic_torusGraph (c := fun _ => 0) continuous_const hc
    rw [torusGraph_zero] at h1
    have h0 := isConnected_torus_loop
    rw [Set.sdiff_empty] at h0
    rw [← h1]
    exact h0.image _ (h 1).continuous.continuousOn
  have h11 : ((1 : Circle), (1 : Circle)) ∈
      torusGraph cutAngle ∩ torusGraph fun a => -cutAngle a := by
    rw [torusGraph_cutAngle_inter]
    rfl
  refine ⟨?_, fun a => ?_, fun a ha h => ?_⟩
  · rw [torusDouble_eq]
    exact (hconn _ continuous_cutAngle).union ⟨_, h11⟩ (hconn _ hc)
  · rw [torusDouble_eq]
    ext q
    simp only [Set.mem_inter_iff, Set.mem_union, torusGraph, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.ext_iff]
    constructor
    · rintro ⟨h | h, rfl⟩
      · exact Or.inl ⟨rfl, h⟩
      · exact Or.inr ⟨rfl, h⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨Or.inl (h1 ▸ h2), h1⟩
      · exact ⟨Or.inr (h1 ▸ h2), h1⟩
  · have h1 : (a, Circle.exp (cutAngle a)) ∈
        torusGraph cutAngle ∩ torusGraph fun a => -cutAngle a := ⟨rfl, h⟩
    rw [torusGraph_cutAngle_inter] at h1
    exact ha (Prod.ext_iff.1 h1).1

/-- On the torus without marked points the class of the two parallel loops is `z²`, where `z` is
the class of the loop `Circle × {1}`: each of the two loops is ambient isotopic to
`Circle × {1}` (`Bang₂(L) = z²` in Example 4.2 of the source). -/
theorem mk_torusDoubleParallel :
    SkeinAlgebra.mk (∅ : Set (Circle × Circle)) torusDoubleParallel =
      SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} ^ 2 := by
  have hG : Continuous clampAngle := continuous_clampAngle
  have hG' : Continuous fun a => -clampAngle a := hG.neg
  have hL := isCurveDiagram_torusGraph hG
  have hiso : AmbientIsotopic (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1}
      (torusGraph clampAngle) := by
    rw [← torusGraph_zero]
    exact ambientIsotopic_torusGraph continuous_const hG
  rw [torusDoubleParallel_eq, mk_union_parallel_eq_sq hL (ambientIsotopic_torusGraph hG hG')
    disjoint_torusGraph_clampAngle,
    SkeinAlgebra.mk_eq_of_ambientIsotopic isIrreducible_torus_loop.1 hL hiso]

/-- **Example 4.2 of the source on the torus.**  On the torus without marked points the class of
the loop that runs twice around the first factor is `z² - 2`, where `z` is the class of the
loop `Circle × {1}` that runs once around: resolving the crossing gives the two parallel loops,
of class `z²`, and a loop that bounds a disc, of class `-2`.  This is `Brac₂(L) = T₂(⟨L⟩)`, and
the multiplication rule [22] of Proposition 4.15 for `(a, b) = (c, d) = (1, 0)`:
`⟨C₁,₀⟩ ⟨C₁,₀⟩ = ⟨C₂,₀⟩ + ⟨C₀,₀⟩` with `⟨C₀,₀⟩ = 2`. -/
theorem mk_torusDouble :
    SkeinAlgebra.mk (∅ : Set (Circle × Circle)) torusDouble =
      SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} ^ 2 - 2 := by
  have hE := isCurveDiagram_empty (∅ : Set (Circle × Circle))
  obtain ⟨-, hK₂⟩ := isCurveDiagram_of_isResolution isResolution_torusDouble
    isCurveDiagram_torusDouble.1
  rw [mk_eq_add_of_isResolution_of_isCurveDiagram isCurveDiagram_torusDouble.1
    isResolution_torusDouble, mk_torusDoubleParallel,
    SkeinAlgebra.mk_eq_neg_two_mul_of_isLoopRemoval hK₂ hE
      ⟨torusDoubleDisc, torusDoubleKink, isDisk_torusDoubleDisc, (Set.empty_union _).symm,
        Set.inter_empty _, Set.inter_empty _, Set.empty_inter _⟩,
    SkeinAlgebra.mk_empty]
  ring

/-! ### Naturality -/

/-- **Naturality of the skein algebra** (the last clause of Theorem 1 of the source, for the
classes of the diagrams).  A homeomorphism `f` of the surface that maps the set of marked points
onto itself induces an algebra automorphism of the skein algebra that sends the class of each
subset `K` to the class of `f '' K`. -/
theorem exists_algEquiv_image {S : Type*} [TopologicalSpace S] {M : Set S} (f : S ≃ₜ S)
    (hf : f '' M = M) :
    ∃ φ : SkeinAlgebra M ≃ₐ[ℤ] SkeinAlgebra M,
      ∀ K : Set S, φ (SkeinAlgebra.mk M K) = SkeinAlgebra.mk M (f '' K) := by
  have key : ∀ M' : Set S, M' = M →
      (∃ φ : SkeinAlgebra M ≃+* SkeinAlgebra M',
        ∀ K : Set S, φ (SkeinAlgebra.mk M K) = SkeinAlgebra.mk M' (f '' K)) →
      ∃ φ : SkeinAlgebra M ≃ₐ[ℤ] SkeinAlgebra M,
        ∀ K : Set S, φ (SkeinAlgebra.mk M K) = SkeinAlgebra.mk M (f '' K) := by
    rintro _ rfl ⟨φ, hφ⟩
    exact ⟨φ.toIntAlgEquiv, hφ⟩
  exact key _ hf (SkeinAlgebra.exists_ringEquiv_image f M)

/-- Example 4.2 of the source for the other factor of the torus: exchanging the two factors
carries the loop `Circle × {1}` to `{1} × Circle` and the loop that runs twice around the first
factor to one that runs twice around the second, and the class of the latter is `w² - 2`, where
`w` is the class of `{1} × Circle`. -/
theorem mk_torusDouble_swap :
    SkeinAlgebra.mk (∅ : Set (Circle × Circle))
        (Homeomorph.prodComm Circle Circle '' torusDouble) =
      SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.1 = 1} ^ 2 - 2 := by
  obtain ⟨φ, hφ⟩ := exists_algEquiv_image (M := (∅ : Set (Circle × Circle)))
    (Homeomorph.prodComm Circle Circle) (Set.image_empty _)
  have himg : Homeomorph.prodComm Circle Circle '' {q : Circle × Circle | q.2 = 1} =
      {q : Circle × Circle | q.1 = 1} := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hq
      exact ⟨(q.2, q.1), hq, rfl⟩
  rw [← hφ, mk_torusDouble, map_sub, map_pow, hφ, himg, map_ofNat]

/-! ### The diagonal and the antidiagonal of the torus -/

/-- The union of the diagonal and the antidiagonal of the torus is a curve diagram of the torus
without marked points, and it has exactly two crossings, the points `(1, 1)` and `(-1, -1)`. -/
theorem isCurveDiagram_torusDiagonals :
    IsCurveDiagram (∅ : Set (Circle × Circle))
        ({q : Circle × Circle | q.2 = q.1} ∪ {q : Circle × Circle | q.2 = q.1⁻¹}) ∧
      ∀ p, IsCrossing (∅ : Set (Circle × Circle))
          ({q : Circle × Circle | q.2 = q.1} ∪ {q : Circle × Circle | q.2 = q.1⁻¹}) p ↔
        p = (1, 1) ∨ p = (Circle.exp Real.pi, Circle.exp Real.pi) := by
  have hD : IsClosed {q : Circle × Circle | q.2 = q.1} :=
    isClosed_eq continuous_snd continuous_fst
  have hA : IsClosed {q : Circle × Circle | q.2 = q.1⁻¹} :=
    isClosed_eq continuous_snd continuous_fst.inv
  have hcr₁ : IsCrossing (∅ : Set (Circle × Circle))
      ({q : Circle × Circle | q.2 = q.1} ∪ {q : Circle × Circle | q.2 = q.1⁻¹}) (1, 1) := by
    rw [torusDiagonals_eq]
    exact isResolution_torusCross.isCrossing
  have hcr₂ := isResolution_torusDiagonals.isCrossing
  have hline : ∀ p ∈ {q : Circle × Circle | q.2 = q.1} ∪ {q : Circle × Circle | q.2 = q.1⁻¹},
      p ≠ (1, 1) → p ≠ (Circle.exp Real.pi, Circle.exp Real.pi) →
      PlanarAt ({q : Circle × Circle | q.2 = q.1} ∪ {q : Circle × Circle | q.2 = q.1⁻¹}) p
        {z : ℂ | z.im = 0} := by
    intro p hp hne₁ hne₂
    have hnot : ¬ (p ∈ {q : Circle × Circle | q.2 = q.1} ∧
        p ∈ {q : Circle × Circle | q.2 = q.1⁻¹}) := by
      intro h
      have h1 : p ∈ {q : Circle × Circle | q.2 = q.1} ∩ {q : Circle × Circle | q.2 = q.1⁻¹} := h
      rw [torusDiagonal_inter_antidiagonal] at h1
      rcases h1 with h1 | h1
      · exact hne₁ h1
      · exact hne₂ h1
    rcases hp with hp | hp
    · refine planarAt_of_inter_eq hA.isOpen_compl (fun h => hnot ⟨hp, h⟩) ?_
        (planarAt_torusDiagonal hp)
      ext q
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
      tauto
    · refine planarAt_of_inter_eq hD.isOpen_compl (fun h => hnot ⟨h, hp⟩) ?_
        (planarAt_torusAntidiagonal hp)
      ext q
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
      tauto
  have hK : IsCurveDiagram (∅ : Set (Circle × Circle))
      ({q : Circle × Circle | q.2 = q.1} ∪ {q : Circle × Circle | q.2 = q.1⁻¹}) := by
    refine ⟨(hD.union hA).isCompact, fun p hp _ => ?_,
      fun p _ hp => absurd hp (Set.notMem_empty p), by simp⟩
    by_cases h₁ : p = (1, 1)
    · exact Or.inr (h₁ ▸ hcr₁.2.2)
    · by_cases h₂ : p = (Circle.exp Real.pi, Circle.exp Real.pi)
      · exact Or.inr (h₂ ▸ hcr₂.2.2)
      · exact Or.inl (hline p hp h₁ h₂)
  refine ⟨hK, fun p => ⟨fun h => ?_, ?_⟩⟩
  · by_contra hne
    rw [not_or] at hne
    exact (hK.planarAt_line_iff_not_isCrossing h.1 h.2.1).1 (hline p h.1 hne.1 hne.2) h
  · rintro (rfl | rfl)
    · exact hcr₁
    · exact hcr₂

/-- **The multiplication rule [22] of Proposition 4.15 of the source for two different slopes.**
On the torus without marked points the diagonal `C₁,₁` and the antidiagonal `C₁,₋₁` cross twice.
Resolving their union at the crossing `(-1, -1)` gives the loop `C₂,₀` that runs twice around
the first factor and the loop `C₀,₂` that runs twice around the second factor, so that
`⟨C₁,₁⟩ ⟨C₁,₋₁⟩ = ⟨C₂,₀⟩ + ⟨C₀,₂⟩`; by Example 4.2 this is `(z² - 2) + (w² - 2)`, where `z` and
`w` are the classes of the loops `Circle × {1}` and `{1} × Circle`. -/
theorem mk_torusDiagonal_mul_mk_torusAntidiagonal :
    SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = q.1} *
          SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = q.1⁻¹} =
        SkeinAlgebra.mk (∅ : Set (Circle × Circle)) torusDouble +
          SkeinAlgebra.mk (∅ : Set (Circle × Circle))
            (Homeomorph.prodComm Circle Circle '' torusDouble) ∧
      SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = q.1} *
          SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = q.1⁻¹} =
        (SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} ^ 2 - 2) +
          (SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.1 = 1} ^ 2 -
            2) := by
  have h : SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = q.1} *
        SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = q.1⁻¹} =
      SkeinAlgebra.mk (∅ : Set (Circle × Circle)) torusDouble +
        SkeinAlgebra.mk (∅ : Set (Circle × Circle))
          (Homeomorph.prodComm Circle Circle '' torusDouble) := by
    rw [← SkeinAlgebra.mk_union_of_transverse isCurveDiagram_torusDiagonal
      isCurveDiagram_torusAntidiagonal isCurveDiagram_torusDiagonals.1 transverse_torusDiagonals,
      mk_eq_add_of_isResolution_of_isCurveDiagram isCurveDiagram_torusDiagonals.1
        isResolution_torusDiagonals]
  refine ⟨h, ?_⟩
  rw [h, mk_torusDouble, mk_torusDouble_swap]

/-! ### The two factor loops of the torus -/

/-- The union of the loops `Circle × {1}` and `{1} × Circle` is a curve diagram of the torus
without marked points, and it has exactly one crossing, the point `(1, 1)`. -/
theorem isCurveDiagram_torusAxes :
    IsCurveDiagram (∅ : Set (Circle × Circle))
        ({q : Circle × Circle | q.2 = 1} ∪ {q : Circle × Circle | q.1 = 1}) ∧
      ∀ p, IsCrossing (∅ : Set (Circle × Circle))
          ({q : Circle × Circle | q.2 = 1} ∪ {q : Circle × Circle | q.1 = 1}) p ↔
        p = (1, 1) := by
  have hL : IsClosed {q : Circle × Circle | q.2 = 1} :=
    isClosed_eq continuous_snd continuous_const
  have hL' : IsClosed {q : Circle × Circle | q.1 = 1} :=
    isClosed_eq continuous_fst continuous_const
  have hcr := isResolution_torusAxes.isCrossing
  have hline : ∀ p ∈ {q : Circle × Circle | q.2 = 1} ∪ {q : Circle × Circle | q.1 = 1},
      p ≠ (1, 1) →
      PlanarAt ({q : Circle × Circle | q.2 = 1} ∪ {q : Circle × Circle | q.1 = 1}) p
        {z : ℂ | z.im = 0} := by
    intro p hp hne
    have hnot : ¬ (p ∈ {q : Circle × Circle | q.2 = 1} ∧
        p ∈ {q : Circle × Circle | q.1 = 1}) := by
      intro h
      have h1 : p ∈ {q : Circle × Circle | q.2 = 1} ∩ {q : Circle × Circle | q.1 = 1} := h
      rw [torus_loop_inter_torus_loop_swap] at h1
      exact hne h1
    rcases hp with hp | hp
    · refine planarAt_of_inter_eq hL'.isOpen_compl (fun h => hnot ⟨hp, h⟩) ?_
        (planarAt_torus_loop hp)
      ext q
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
      tauto
    · refine planarAt_of_inter_eq hL.isOpen_compl (fun h => hnot ⟨h, hp⟩) ?_
        (planarAt_torus_loop_swap hp)
      ext q
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
      tauto
  have hK : IsCurveDiagram (∅ : Set (Circle × Circle))
      ({q : Circle × Circle | q.2 = 1} ∪ {q : Circle × Circle | q.1 = 1}) := by
    refine ⟨(hL.union hL').isCompact, fun p hp _ => ?_,
      fun p _ hp => absurd hp (Set.notMem_empty p), by simp⟩
    by_cases h : p = (1, 1)
    · exact Or.inr (h ▸ hcr.2.2)
    · exact Or.inl (hline p hp h)
  refine ⟨hK, fun p => ⟨fun h => ?_, fun h => h ▸ hcr⟩⟩
  by_contra hne
  exact (hK.planarAt_line_iff_not_isCrossing h.1 h.2.1).1 (hline p h.1 hne) h

/-- **The multiplication rule [22] of Proposition 4.15 of the source for the slopes `(1, 0)`
and `(0, 1)`.**  On the torus without marked points the loops `Circle × {1}` and `{1} × Circle`
cross once; the two resolutions of their union at the crossing are ambient isotopic to the
diagonal `C₁,₁` and to the antidiagonal `C₁,₋₁`, so that
`⟨C₁,₀⟩ ⟨C₀,₁⟩ = ⟨C₁,₁⟩ + ⟨C₁,₋₁⟩`. -/
theorem mk_torus_loop_mul_mk_torus_loop_swap :
    SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} *
        SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.1 = 1} =
      SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = q.1} +
        SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = q.1⁻¹} := by
  have hK := isCurveDiagram_torusAxes.1
  obtain ⟨h₁, h₂⟩ := isCurveDiagram_of_isResolution isResolution_torusAxes hK
  rw [← SkeinAlgebra.mk_union_of_transverse isIrreducible_torus_loop.1
      isCurveDiagram_torus_loop_swap hK transverse_torusAxes,
    mk_eq_add_of_isResolution_of_isCurveDiagram hK isResolution_torusAxes,
    SkeinAlgebra.mk_eq_of_ambientIsotopic h₁ isCurveDiagram_torusAntidiagonal
      ambientIsotopic_torusAxesSmoothing_one,
    SkeinAlgebra.mk_eq_of_ambientIsotopic h₂ isCurveDiagram_torusDiagonal
      ambientIsotopic_torusAxesSmoothing_neg_one, add_comm]

/-- **The relation of the three loops of the torus.**  On the torus without marked points let
`z`, `w` and `u` be the classes of the loops `Circle × {1}`, `{1} × Circle` and of the diagonal.
The multiplication rules `z w = u + ⟨C₁,₋₁⟩` and `u ⟨C₁,₋₁⟩ = (z² - 2) + (w² - 2)` give
`u² + z² + w² = z w u + 4`, the relation between the traces of two commuting matrices of
determinant `1` and of their product. -/
theorem mk_torusDiagonal_sq_add :
    SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = q.1} ^ 2 +
          SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} ^ 2 +
        SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.1 = 1} ^ 2 =
      SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} *
            SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.1 = 1} *
          SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = q.1} + 4 := by
  have h₁ := mk_torus_loop_mul_mk_torus_loop_swap
  have h₂ := mk_torusDiagonal_mul_mk_torusAntidiagonal.2
  linear_combination
    -SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = q.1} * h₁ - h₂

/-! ### The curves of slope `(1, n)` of the torus -/

/-- For every integer `n` the curve `b = a ^ n` of the torus without marked points, of slope
`(1, n)`, is a curve diagram: the image of the loop `Circle × {1}` under the `n`-th power of
the shear `(a, b) ↦ (a, a b)`.  It meets the loop `{1} × Circle` in the single point
`(1, 1)`. -/
theorem isCurveDiagram_torus_slope (n : ℤ) :
    IsCurveDiagram (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = q.1 ^ n} ∧
      {q : Circle × Circle | q.2 = q.1 ^ n} ∩ {q : Circle × Circle | q.1 = 1} = {(1, 1)} := by
  constructor
  · induction n using Int.induction_on with
    | zero =>
      have h := isIrreducible_torus_loop.1
      simpa using h
    | succ n ih =>
      have h := ih.image (Homeomorph.shearMulRight Circle)
      rwa [image_shearMulRight_torus_slope, Set.image_empty] at h
    | pred n ih =>
      have h := ih.image (Homeomorph.shearMulRight Circle).symm
      rwa [image_shearMulRight_symm_torus_slope, Set.image_empty] at h
  · ext q
    constructor
    · rintro ⟨h2, h1⟩
      have h1' : q.1 = 1 := h1
      have h2' : q.2 = q.1 ^ n := h2
      rw [h1', one_zpow] at h2'
      exact Prod.ext h1' h2'
    · rintro rfl
      exact ⟨(one_zpow n).symm, rfl⟩

/-- **The multiplication rule [22] of Proposition 4.15 of the source for the slopes `(1, n)`
and `(0, 1)`, for every integer `n`.**  On the torus without marked points the curve `C₁,ₙ`,
`b = a ^ n`, meets the loop `{1} × Circle` in one point (`isCurveDiagram_torus_slope`), and
`⟨C₁,ₙ⟩ ⟨C₀,₁⟩ = ⟨C₁,ₙ₊₁⟩ + ⟨C₁,ₙ₋₁⟩`: the images of the rule for the two factor loops under
the powers of the shear `(a, b) ↦ (a, a b)`, which acts on the skein algebra. -/
theorem mk_torus_slope_mul_mk_torus_loop_swap (n : ℤ) :
    SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = q.1 ^ n} *
        SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.1 = 1} =
      SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = q.1 ^ (n + 1)} +
        SkeinAlgebra.mk (∅ : Set (Circle × Circle))
          {q : Circle × Circle | q.2 = q.1 ^ (n - 1)} := by
  have key : ∀ (h : Circle × Circle ≃ₜ Circle × Circle) (A B C D : Set (Circle × Circle)),
      SkeinAlgebra.mk (∅ : Set (Circle × Circle)) A * SkeinAlgebra.mk ∅ B =
        SkeinAlgebra.mk ∅ C + SkeinAlgebra.mk ∅ D →
      SkeinAlgebra.mk (∅ : Set (Circle × Circle)) (h '' A) * SkeinAlgebra.mk ∅ (h '' B) =
        SkeinAlgebra.mk ∅ (h '' C) + SkeinAlgebra.mk ∅ (h '' D) := by
    intro h A B C D hP
    obtain ⟨φ, hφ⟩ := SkeinAlgebra.exists_ringEquiv_image h (∅ : Set (Circle × Circle))
    have h1 := congrArg φ hP
    rw [map_mul, map_add, hφ, hφ, hφ, hφ] at h1
    rwa [Set.image_empty] at h1
  induction n using Int.induction_on with
  | zero =>
    have h := mk_torus_loop_mul_mk_torus_loop_swap
    simpa using h
  | succ n ih =>
    have h := key (Homeomorph.shearMulRight Circle) _ _ _ _ ih
    rw [image_shearMulRight_torus_slope, image_shearMulRight_torus_slope,
      image_shearMulRight_torus_slope, image_shearMulRight_torus_loop_swap.1,
      show (n : ℤ) - 1 + 1 = n + 1 - 1 by ring] at h
    exact h
  | pred n ih =>
    have h := key (Homeomorph.shearMulRight Circle).symm _ _ _ _ ih
    rw [image_shearMulRight_symm_torus_slope, image_shearMulRight_symm_torus_slope,
      image_shearMulRight_symm_torus_slope, image_shearMulRight_torus_loop_swap.2,
      show -(n : ℤ) + 1 - 1 = -n - 1 + 1 by ring] at h
    exact h

/-! ### A loop around a puncture and an arc that ends there -/

/-- The value `2` of relation (P) agrees with the product (Remark 3.9 of the source, and the
computation in the proof of its Proposition 3.4).  Let the loop `C` meet the diagram `A`
transversally in a single crossing `p`, as a loop around a puncture meets an arc that ends at
the puncture.  If both resolutions of `C ∪ A` at `p` are ambient isotopic to `A`, the arc being
turned once around the puncture, then `⟨C⟩ ⟨A⟩ = 2 ⟨A⟩`, by relation (C) and the product
alone. -/
theorem mk_mul_mk_eq_two_mul_of_isResolution {S : Type*} [TopologicalSpace S] [T2Space S]
    {M C A K₁ K₂ : Set S} {p : S} (hC : IsCurveDiagram M C) (hA : IsCurveDiagram M A)
    (hCA : IsCurveDiagram M (C ∪ A)) (ht : Transverse M C A)
    (hp : IsResolution M (C ∪ A) p K₁ K₂) (h₁ : AmbientIsotopic M K₁ A)
    (h₂ : AmbientIsotopic M K₂ A) :
    SkeinAlgebra.mk M C * SkeinAlgebra.mk M A = 2 * SkeinAlgebra.mk M A := by
  have hK₁ := (isCurveDiagram_of_isResolution hp hCA).1
  have hK₂ := (isCurveDiagram_of_isResolution hp hCA).2
  rw [← SkeinAlgebra.mk_union_of_transverse hC hA hCA ht,
    mk_eq_add_of_isResolution_of_isCurveDiagram hCA hp,
    SkeinAlgebra.mk_eq_of_ambientIsotopic hK₁ hA h₁,
    SkeinAlgebra.mk_eq_of_ambientIsotopic hK₂ hA h₂]
  ring

/-! ### The isotopy relation, evaluated -/

/-- The ambient isotopy relation evaluated: on the sphere marked at `0` and `∞` the arc along
the positive real half-line and the arc along the positive imaginary half-line, two different
subsets, have the same class, since rotation by a quarter turn is the end of an isotopy fixing
the two marked points. -/
theorem mk_sphere_ray_rotate :
    ((↑) '' {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} ∪ {∞} : Set (OnePoint ℂ)) ≠
        (↑) '' {z : ℂ | z.re = 0 ∧ 0 ≤ z.im} ∪ {∞} ∧
      SkeinAlgebra.mk ({((0 : ℂ) : OnePoint ℂ), ∞} : Set (OnePoint ℂ))
          ((↑) '' {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} ∪ {∞}) =
        SkeinAlgebra.mk ({((0 : ℂ) : OnePoint ℂ), ∞} : Set (OnePoint ℂ))
          ((↑) '' {z : ℂ | z.re = 0 ∧ 0 ≤ z.im} ∪ {∞}) := by
  have himg : (fun z : ℂ => Complex.I * z) '' {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} =
      {z : ℂ | z.re = 0 ∧ 0 ≤ z.im} := by
    ext w
    constructor
    · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
      simpa [hz] using hz'
    · rintro ⟨hw, hw'⟩
      refine ⟨-Complex.I * w, ⟨by simpa using hw, by simpa using hw'⟩, ?_⟩
      change Complex.I * (-Complex.I * w) = w
      rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  have hiso := ambientIsotopic_sphere_mul Complex.I_ne_zero {z : ℂ | z.im = 0 ∧ 0 ≤ z.re}
  rw [himg] at hiso
  refine ⟨fun h => ?_, SkeinAlgebra.mk_eq_of_ambientIsotopic isCurveDiagram_sphere_ray
    (hiso.isCurveDiagram_iff.1 isCurveDiagram_sphere_ray) hiso⟩
  have h1 : ((1 : ℂ) : OnePoint ℂ) ∈
      ((↑) '' {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} ∪ {∞} : Set (OnePoint ℂ)) :=
    coe_mem_image_coe_union_infty.2 ⟨by simp, by simp⟩
  rw [h] at h1
  have := (coe_mem_image_coe_union_infty.1 h1).1
  simp at this

/-! ### A loop with one kink: the bow-tie -/

/-- The class of a closed curve with one kink, computed.  In the skein algebra of the plane
without marked points, relation (C) at the crossing of the bow-tie gives the sum of the classes
of the joined and of the split bow-tie.  The joined bow-tie is one loop that bounds a disc, of
class `-2` by (U); the split bow-tie is two such loops, of class `(-2) * (-2) = 4`.  So the
bow-tie has the class `2`, the opposite of the class `-2` of a loop without crossings: a kink
changes the sign. -/
theorem mk_bowTie :
    SkeinAlgebra.mk (∅ : Set ℂ) bowTie =
        SkeinAlgebra.mk (∅ : Set ℂ) bowTieJoined + SkeinAlgebra.mk (∅ : Set ℂ) bowTieSplit ∧
      SkeinAlgebra.mk (∅ : Set ℂ) bowTieJoined = -2 ∧
      SkeinAlgebra.mk (∅ : Set ℂ) bowTieSplit = 4 ∧ SkeinAlgebra.mk (∅ : Set ℂ) bowTie = 2 := by
  have hm : Continuous fun x : ℝ => max |x| 1 := continuous_abs.max continuous_const
  have hpos : ∀ x : ℝ, 0 < max |x| 1 := fun x => lt_max_of_lt_right one_pos
  obtain ⟨⟨hK, -⟩, ⟨hK₁, -⟩, hK₂, -⟩ := isCurveDiagram_bowTie
  have hE := isCurveDiagram_empty (∅ : Set ℂ)
  have hC := SkeinAlgebra.mk_eq_add_of_isResolution hK hK₁ hK₂ isResolution_bowTie.1
  have h1 : SkeinAlgebra.mk (∅ : Set ℂ) bowTieJoined = -2 := by
    rw [SkeinAlgebra.mk_eq_neg_two_mul_of_isLoopRemoval hK₁ hE, SkeinAlgebra.mk_empty, mul_one]
    refine ⟨graphRegion (-2) 2 fun x => max |x| 1, _, ?_, (Set.empty_union _).symm,
      Set.inter_empty _, Set.inter_empty _, Set.empty_inter _⟩
    rw [bowTieJoined_eq_graphCurve]
    exact isDisk_graphRegion hm hpos (by norm_num)
  have hB : IsCurveDiagram (∅ : Set ℂ) (bowTieSplit ∩ {z : ℂ | z.re < 0}) := by
    refine hK₂.inter_of_isOpen (isOpen_lt Complex.continuous_re continuous_const) ?_
    rw [bowTieSplit_inter_left]
    exact isCompact_graphCurve hm (fun x => (hpos x).le) (by norm_num)
  have hBc : SkeinAlgebra.mk (∅ : Set ℂ) (bowTieSplit ∩ {z : ℂ | z.re < 0}) = -2 := by
    rw [SkeinAlgebra.mk_eq_neg_two_mul_of_isLoopRemoval hB hE, SkeinAlgebra.mk_empty, mul_one]
    refine ⟨graphRegion (-2) (-1) fun x => max |x| 1, _, ?_, (Set.empty_union _).symm,
      Set.inter_empty _, Set.inter_empty _, Set.empty_inter _⟩
    rw [bowTieSplit_inter_left]
    exact isDisk_graphRegion hm hpos (by norm_num)
  have h2 : SkeinAlgebra.mk (∅ : Set ℂ) bowTieSplit = 4 := by
    have hl : IsLoopRemoval (∅ : Set ℂ) bowTieSplit (bowTieSplit ∩ {z : ℂ | z.re < 0}) ∅ := by
      refine ⟨graphRegion 1 2 fun x => max |x| 1, bowTieSplit ∩ {z : ℂ | 0 < z.re}, ?_, ?_, ?_,
        Set.inter_empty _, Set.empty_inter _⟩
      · rw [bowTieSplit_inter_right]
        exact isDisk_graphRegion hm hpos (by norm_num)
      · ext z
        simp only [bowTieSplit, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
        generalize z.re = x
        generalize |z.im| = b
        rcases le_total 0 x with hx | hx
        · rw [abs_of_nonneg hx]
          grind
        · rw [abs_of_nonpos hx]
          grind
      · rw [bowTieSplit_inter_left]
        ext z
        simp only [graphRegion, graphCurve, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
          Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
        generalize z.re = x
        generalize |z.im| = b
        grind
    rw [SkeinAlgebra.mk_eq_neg_two_mul_of_isLoopRemoval hK₂ hB hl, hBc]
    norm_num
  refine ⟨hC, h1, h2, ?_⟩
  rw [hC, h1, h2]
  norm_num

/-! ### The number of crossings of unions and of loops -/

/-- At an unmarked common point of transverse subsets each is a line and the union a cross. -/
theorem Transverse.planarAt {S : Type*} [TopologicalSpace S] {M K₁ K₂ : Set S}
    (h : Transverse M K₁ K₂) {p : S} (hp : p ∈ K₁ ∩ K₂) (hpM : p ∉ M) :
    PlanarAt K₁ p {z | z.im = 0} ∧ PlanarAt K₂ p {z | z.im = 0} ∧
      PlanarAt (K₁ ∪ K₂) p cross := by
  obtain ⟨e, hpe, hp0, h₁, h₂⟩ := h.1 p hp hpM
  refine ⟨⟨e, hpe, hp0, h₁⟩, ?_, e, hpe, hp0, ?_⟩
  · rw [image_inter_source_eq_iff] at h₂
    obtain ⟨e', h1, h2, h3⟩ := exists_chart_of_forall e hpe isOpen_univ (Set.mem_univ _)
      (Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero) (K := K₂) (A := {z : ℂ | z.im = 0})
      fun y hy _ => by
        rw [h₂ y hy]
        change (e y).re = 0 ↔ (Complex.I * e y).im = 0
        simp
    refine ⟨e', h1, ?_, h3⟩
    rw [h2, hp0]
    exact mul_zero _
  · rw [image_inter_source_eq_iff] at h₁ h₂ ⊢
    intro x hx
    rw [Set.mem_union, h₁ x hx, h₂ x hx]
    exact or_comm

/-- The crossings of the union of two closed subsets in transverse position: the crossings of
either one and the common points that are not marked, three disjoint sets. -/
theorem Transverse.setOf_isCrossing_union {S : Type*} [TopologicalSpace S] {M K₁ K₂ : Set S}
    (h₁ : IsClosed K₁) (h₂ : IsClosed K₂) (h : Transverse M K₁ K₂) :
    {p : S | IsCrossing M (K₁ ∪ K₂) p} =
        {p : S | IsCrossing M K₁ p} ∪ {p : S | IsCrossing M K₂ p} ∪ (K₁ ∩ K₂) \ M ∧
      Disjoint {p : S | IsCrossing M K₁ p} {p : S | IsCrossing M K₂ p} ∧
      Disjoint ({p : S | IsCrossing M K₁ p} ∪ {p : S | IsCrossing M K₂ p}) ((K₁ ∩ K₂) \ M) := by
  have hcommon : ∀ p ∈ K₁ ∩ K₂, p ∉ M →
      ¬ IsCrossing M K₁ p ∧ ¬ IsCrossing M K₂ p ∧ IsCrossing M (K₁ ∪ K₂) p := by
    intro p hp hpM
    obtain ⟨l₁, l₂, c⟩ := h.planarAt hp hpM
    exact ⟨fun hc => not_planarAt_line_and_cross l₁ hc.2.2,
      fun hc => not_planarAt_line_and_cross l₂ hc.2.2, Or.inl hp.1, hpM, c⟩
  have hleft : ∀ p, p ∉ K₂ → (IsCrossing M (K₁ ∪ K₂) p ↔ IsCrossing M K₁ p) := by
    intro p hp
    have heq : (K₁ ∪ K₂) ∩ K₂ᶜ = K₁ ∩ K₂ᶜ := by
      rw [Set.union_inter_distrib_right, Set.inter_compl_self, Set.union_empty]
    constructor
    · rintro ⟨hpK, hpM, hc⟩
      exact ⟨hpK.resolve_right hp, hpM, hc.of_inter_eq h₂.isOpen_compl hp heq⟩
    · rintro ⟨hpK, hpM, hc⟩
      exact ⟨Or.inl hpK, hpM, hc.of_inter_eq h₂.isOpen_compl hp heq.symm⟩
  have hright : ∀ p, p ∉ K₁ → (IsCrossing M (K₁ ∪ K₂) p ↔ IsCrossing M K₂ p) := by
    intro p hp
    have heq : (K₁ ∪ K₂) ∩ K₁ᶜ = K₂ ∩ K₁ᶜ := by
      rw [Set.union_inter_distrib_right, Set.inter_compl_self, Set.empty_union]
    constructor
    · rintro ⟨hpK, hpM, hc⟩
      exact ⟨hpK.resolve_left hp, hpM, hc.of_inter_eq h₁.isOpen_compl hp heq⟩
    · rintro ⟨hpK, hpM, hc⟩
      exact ⟨Or.inr hpK, hpM, hc.of_inter_eq h₁.isOpen_compl hp heq.symm⟩
  refine ⟨?_, ?_, ?_⟩
  · ext p
    constructor
    · intro hc
      by_cases hp₁ : p ∈ K₁
      · by_cases hp₂ : p ∈ K₂
        · exact Or.inr ⟨⟨hp₁, hp₂⟩, hc.2.1⟩
        · exact Or.inl (Or.inl ((hleft p hp₂).1 hc))
      · exact Or.inl (Or.inr ((hright p hp₁).1 hc))
    · rintro ((hc | hc) | ⟨hp, hpM⟩)
      · by_cases hp₂ : p ∈ K₂
        · exact absurd hc (hcommon p ⟨hc.1, hp₂⟩ hc.2.1).1
        · exact (hleft p hp₂).2 hc
      · by_cases hp₁ : p ∈ K₁
        · exact absurd hc (hcommon p ⟨hp₁, hc.1⟩ hc.2.1).2.1
        · exact (hright p hp₁).2 hc
      · exact (hcommon p hp hpM).2.2
  · rw [Set.disjoint_left]
    intro p hc₁ hc₂
    exact (hcommon p ⟨hc₁.1, hc₂.1⟩ hc₁.2.1).1 hc₁
  · rw [Set.disjoint_left]
    rintro p (hc | hc) ⟨hp, hpM⟩
    · exact (hcommon p hp hpM).1 hc
    · exact (hcommon p hp hpM).2.1 hc

/-- The boundary circle of a closed disc is compact. -/
theorem IsDisk.isCompact_boundary {S : Type*} [TopologicalSpace S] {B C : Set S}
    (h : IsDisk B C) : IsCompact C := by
  obtain ⟨f, hf, -, rfl⟩ := h
  have hcompact : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hcl : IsClosed {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} :=
    isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const
  exact hcl.isCompact.image hf.continuous

/-- Removing a loop that bounds a disc does not change the crossings, in a Hausdorff space: the
boundary circle of a disc has no crossing. -/
theorem IsLoopRemoval.setOf_isCrossing {S : Type*} [TopologicalSpace S] [T2Space S]
    {M K K' P : Set S} (hK' : IsClosed K') (h : IsLoopRemoval M K K' P) :
    {p : S | IsCrossing M K p} = {p : S | IsCrossing M K' p} := by
  obtain ⟨B, C, hD, rfl, hBK, -, -⟩ := h
  have hCB : C ⊆ B := hD.ssubset_and_isCompact.1.subset
  have hC : IsClosed C := hD.isCompact_boundary.isClosed
  have hdisj : ∀ p ∈ C, p ∉ K' := fun p hpC hpK => by
    have hmem : p ∈ B ∩ K' := ⟨hCB hpC, hpK⟩
    rw [hBK] at hmem
    exact hmem
  have heq₁ : (K' ∪ C) ∩ Cᶜ = K' ∩ Cᶜ := by
    rw [Set.union_inter_distrib_right, Set.inter_compl_self, Set.union_empty]
  have heq₂ : (K' ∪ C) ∩ K'ᶜ = C ∩ K'ᶜ := by
    rw [Set.union_inter_distrib_right, Set.inter_compl_self, Set.empty_union]
  ext p
  constructor
  · rintro ⟨hpK, hpM, hc⟩
    by_cases hpC : p ∈ C
    · exact (hD.not_planarAt_cross p (hc.of_inter_eq hK'.isOpen_compl (hdisj p hpC) heq₂)).elim
    · exact ⟨hpK.resolve_right hpC, hpM, hc.of_inter_eq hC.isOpen_compl hpC heq₁⟩
  · rintro ⟨hpK, hpM, hc⟩
    have hpC : p ∉ C := fun hpC => hdisj p hpC hpK
    exact ⟨Or.inl hpK, hpM, hc.of_inter_eq hC.isOpen_compl hpC heq₁.symm⟩

/-! ### The sign of the number of crossings -/

/-- Let `S` be a Hausdorff space in which two curve diagrams without marked points in transverse
position always meet in an even number of points.  Then the sign `(-1) ^ c`, with `c` the number
of crossings, is a ring homomorphism from the skein algebra of `S` without marked points to the
integers modulo `3`.  There `-2 = 1`, the value of a loop that bounds a disc, and `1 + 1 = -1`,
the change of the sign when a crossing is resolved. -/
theorem exists_ringHom_zmod_three_of_even {S : Type*} [TopologicalSpace S] [T2Space S]
    (hpar : ∀ K₁ K₂ : Set S, IsCurveDiagram (∅ : Set S) K₁ → IsCurveDiagram (∅ : Set S) K₂ →
      Transverse (∅ : Set S) K₁ K₂ → Even (K₁ ∩ K₂).ncard) :
    ∃ F : SkeinAlgebra (∅ : Set S) →+* ZMod 3, ∀ K : Set S, IsCurveDiagram (∅ : Set S) K →
      F (SkeinAlgebra.mk (∅ : Set S) K) = (-1) ^ {p : S | IsCrossing (∅ : Set S) K p}.ncard := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  refine SkeinAlgebra.exists_lift (M := (∅ : Set S))
    (fun K => (-1 : ZMod 3) ^ {p : S | IsCrossing (∅ : Set S) K p}.ncard) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro K K' _ _ h
    rw [h.ncard_setOf_isCrossing]
  · intro K K₁ K₂ p hK _ _ h
    obtain ⟨e₁, e₂⟩ := h.ncard_setOf_isCrossing hK
    have e₃ : {q : S | IsCrossing (∅ : Set S) K₂ q}.ncard =
        {q : S | IsCrossing (∅ : Set S) K₁ q}.ncard := by omega
    change (-1 : ZMod 3) ^ _ = (-1 : ZMod 3) ^ _ + (-1 : ZMod 3) ^ _
    rw [e₁, e₃, pow_succ]
    linear_combination (-((-1 : ZMod 3) ^ {q : S | IsCrossing (∅ : Set S) K₁ q}.ncard)) * h3
  · intro K K' _ hK' h
    rw [h.setOf_isCrossing hK'.isCompact.isClosed]
    linear_combination ((-1 : ZMod 3) ^ {q : S | IsCrossing (∅ : Set S) K' q}.ncard) * h3
  · intro K K' p _ _ h
    obtain ⟨B, C, -, -, -, hBM, -⟩ := h
    rw [Set.inter_empty] at hBM
    exact absurd hBM.symm (Set.singleton_ne_empty p)
  · intro K _ h
    obtain ⟨B, C, K', p, -, -, -, -, hBM, -⟩ := h
    rw [Set.inter_empty] at hBM
    exact absurd hBM.symm (Set.singleton_ne_empty p)
  · intro K₁ K₂ hK₁ hK₂ hK h
    obtain ⟨heq, hd₁, hd₂⟩ :=
      h.setOf_isCrossing_union hK₁.isCompact.isClosed hK₂.isCompact.isClosed
    have hf₁ := hK₁.finite_setOf_isCrossing
    have hf₂ := hK₂.finite_setOf_isCrossing
    have hfin : ((K₁ ∩ K₂) \ (∅ : Set S)).Finite :=
      hK.finite_setOf_isCrossing.subset (heq ▸ Set.subset_union_right)
    change (-1 : ZMod 3) ^ _ = (-1 : ZMod 3) ^ _ * (-1 : ZMod 3) ^ _
    rw [heq, Set.ncard_union_eq hd₂ (hf₁.union hf₂) hfin, Set.ncard_union_eq hd₁ hf₁ hf₂,
      Set.sdiff_empty, pow_add, (hpar K₁ K₂ hK₁ hK₂ h).neg_one_pow, mul_one, pow_add]
  · have hempty : {p : S | IsCrossing (∅ : Set S) (∅ : Set S) p} = ∅ :=
      Set.eq_empty_of_forall_notMem fun p hp => hp.1
    change (-1 : ZMod 3) ^ _ = 1
    rw [hempty, Set.ncard_empty, pow_zero]

/-- Under the same hypotheses the skein algebra does not collapse: `2 ≠ 0` and `4 ≠ 0` in it,
and the class of a curve diagram is never zero. -/
theorem mk_ne_zero_of_even {S : Type*} [TopologicalSpace S] [T2Space S]
    (hpar : ∀ K₁ K₂ : Set S, IsCurveDiagram (∅ : Set S) K₁ → IsCurveDiagram (∅ : Set S) K₂ →
      Transverse (∅ : Set S) K₁ K₂ → Even (K₁ ∩ K₂).ncard) :
    (2 : SkeinAlgebra (∅ : Set S)) ≠ 0 ∧ (4 : SkeinAlgebra (∅ : Set S)) ≠ 0 ∧
      ∀ K : Set S, IsCurveDiagram (∅ : Set S) K → SkeinAlgebra.mk (∅ : Set S) K ≠ 0 := by
  obtain ⟨F, hF⟩ := exists_ringHom_zmod_three_of_even hpar
  refine ⟨fun h => ?_, fun h => ?_, fun K hK h => ?_⟩
  · have h2 := congrArg F h
    rw [map_ofNat, map_zero] at h2
    exact absurd h2 (by decide)
  · have h4 := congrArg F h
    rw [map_ofNat, map_zero] at h4
    exact absurd h4 (by decide)
  · have h0 := hF K hK
    rw [h, map_zero] at h0
    rcases neg_one_pow_eq_or (ZMod 3) {p : S | IsCrossing (∅ : Set S) K p}.ncard with h1 | h1
    · rw [h1] at h0
      exact absurd h0 (by decide)
    · rw [h1] at h0
      exact absurd h0 (by decide)

/-- Two curve diagrams of the plane without marked points in transverse position meet in an even
number of points. -/
theorem Transverse.even_ncard_inter_plane {K₁ K₂ : Set ℂ} (h₁ : IsCurveDiagram (∅ : Set ℂ) K₁)
    (h₂ : IsCurveDiagram (∅ : Set ℂ) K₂) (h : Transverse (∅ : Set ℂ) K₁ K₂) :
    (K₁ ∩ K₂).Finite ∧ Even (K₁ ∩ K₂).ncard :=
  even_ncard_inter_of_transverse h₁ h₂ h

/-- On the skein algebra of the plane without marked points there is a ring homomorphism to the
integers modulo `3` whose value on the class of each curve diagram is the sign `(-1) ^ c`, with
`c` the number of crossings of the diagram. -/
theorem exists_ringHom_zmod_three_plane :
    ∃ F : SkeinAlgebra (∅ : Set ℂ) →+* ZMod 3, ∀ K : Set ℂ, IsCurveDiagram (∅ : Set ℂ) K →
      F (SkeinAlgebra.mk (∅ : Set ℂ) K) = (-1) ^ {p : ℂ | IsCrossing (∅ : Set ℂ) K p}.ncard :=
  exists_ringHom_zmod_three_of_even fun _ _ h₁ h₂ h => (h.even_ncard_inter_plane h₁ h₂).2

/-- The skein algebra of the plane without marked points does not collapse: `2 ≠ 0` and `4 ≠ 0`
in it, whereas `4 = 0` on the sphere with one marked point
(`SkeinAlgebra.four_eq_zero_sphere_once_punctured`). -/
theorem two_ne_zero_plane :
    (2 : SkeinAlgebra (∅ : Set ℂ)) ≠ 0 ∧ (4 : SkeinAlgebra (∅ : Set ℂ)) ≠ 0 :=
  have h := mk_ne_zero_of_even fun _ _ h₁ h₂ h => (h.even_ncard_inter_plane h₁ h₂).2
  ⟨h.1, h.2.1⟩

/-- The class of a curve diagram of the plane without marked points is never zero, whereas a
diagram with a monogon at a marked point has class zero (`mk_plane_circle_based`). -/
theorem mk_ne_zero_plane {K : Set ℂ} (hK : IsCurveDiagram (∅ : Set ℂ) K) :
    SkeinAlgebra.mk (∅ : Set ℂ) K ≠ 0 :=
  (mk_ne_zero_of_even fun _ _ h₁ h₂ h => (h.even_ncard_inter_plane h₁ h₂).2).2.2 K hK

/-- Two curve diagrams of the sphere without marked points in transverse position meet in an
even number of points. -/
theorem Transverse.even_ncard_inter_sphere {K₁ K₂ : Set (OnePoint ℂ)}
    (h₁ : IsCurveDiagram (∅ : Set (OnePoint ℂ)) K₁)
    (h₂ : IsCurveDiagram (∅ : Set (OnePoint ℂ)) K₂)
    (h : Transverse (∅ : Set (OnePoint ℂ)) K₁ K₂) :
    (K₁ ∩ K₂).Finite ∧ Even (K₁ ∩ K₂).ncard :=
  even_ncard_inter_of_transverse_sphere h₁ h₂ h

/-- On the skein algebra of the sphere without marked points there is a ring homomorphism to
the integers modulo `3` whose value on the class of each curve diagram is the sign `(-1) ^ c`,
with `c` the number of crossings of the diagram. -/
theorem exists_ringHom_zmod_three_sphere :
    ∃ F : SkeinAlgebra (∅ : Set (OnePoint ℂ)) →+* ZMod 3,
      ∀ K : Set (OnePoint ℂ), IsCurveDiagram (∅ : Set (OnePoint ℂ)) K →
        F (SkeinAlgebra.mk (∅ : Set (OnePoint ℂ)) K) =
          (-1) ^ {p : OnePoint ℂ | IsCrossing (∅ : Set (OnePoint ℂ)) K p}.ncard :=
  exists_ringHom_zmod_three_of_even fun _ _ h₁ h₂ h => (h.even_ncard_inter_sphere h₁ h₂).2

/-- The skein algebra of the sphere without marked points does not collapse: `2 ≠ 0` and `4 ≠ 0`
in it, whereas `4 = 0` on the same sphere with one marked point
(`SkeinAlgebra.four_eq_zero_sphere_once_punctured`), where a loop is removed on either side. -/
theorem two_ne_zero_sphere :
    (2 : SkeinAlgebra (∅ : Set (OnePoint ℂ))) ≠ 0 ∧
      (4 : SkeinAlgebra (∅ : Set (OnePoint ℂ))) ≠ 0 :=
  have h := mk_ne_zero_of_even fun _ _ h₁ h₂ h => (h.even_ncard_inter_sphere h₁ h₂).2
  ⟨h.1, h.2.1⟩

/-- On the sphere with the single marked point `i` the real great circle bounds a disc with one
marked point on one side and a disc without marked points on the other, so that relations (P)
and (U) give `2 = -2`: in the skein algebra of the once-punctured sphere `4 = 0`, and that
algebra has no basis over `ℤ`. -/
theorem four_eq_zero_sphere_once_punctured :
    (4 : SkeinAlgebra ({((Complex.I : ℂ) : OnePoint ℂ)} : Set (OnePoint ℂ))) = 0 :=
  SkeinAlgebra.four_eq_zero_sphere_once_punctured

/-- The class of a curve diagram of the sphere without marked points is never zero. -/
theorem mk_ne_zero_sphere {K : Set (OnePoint ℂ)}
    (hK : IsCurveDiagram (∅ : Set (OnePoint ℂ)) K) :
    SkeinAlgebra.mk (∅ : Set (OnePoint ℂ)) K ≠ 0 :=
  (mk_ne_zero_of_even fun _ _ h₁ h₂ h => (h.even_ncard_inter_sphere h₁ h₂).2).2.2 K hK

/-! ### The marked points enclosed by a diagram of the plane -/

/-- On the skein algebra of the plane with a finite set `M` of marked points there is a ring
homomorphism to the integers modulo `3` that vanishes on the class of every curve diagram
through a marked point and sends the class of the boundary circle `C` of a closed disc `B`, with
no marked point on `C`, to `(-1) ^ n`, where `n` is the number of the marked points in `B`.  For
`n = 0` this is the value `-2 = 1` of relation (U) and for `n = 1` the value `2 = -1` of
relation (P); for larger `n` no relation applies to `C`.  On a diagram `K` off the marked points
the homomorphism is the sign `(-1) ^ (c + w)`, where `c` is the number of crossings of `K` and
`w` the number of marked points in the odd regions of the complement of `K`. -/
theorem exists_ringHom_zmod_three_plane_marked {M : Set ℂ} (hM : M.Finite) :
    ∃ F : SkeinAlgebra M →+* ZMod 3,
      (∀ K : Set ℂ, IsCurveDiagram M K → (K ∩ M).Nonempty → F (SkeinAlgebra.mk M K) = 0) ∧
      ∀ B C : Set ℂ, IsDisk B C → IsCurveDiagram M C → C ∩ M = ∅ →
        F (SkeinAlgebra.mk M C) = (-1) ^ (B ∩ M).ncard := by
  classical
  have h3 : (3 : ZMod 3) = 0 := by decide
  have hcoe : (hM.toFinset : Set ℂ) = M := hM.coe_toFinset
  -- a diagram off the marked points is a line or a cross near each of its points
  have heven : ∀ K : Set ℂ, IsCurveDiagram M K → K ∩ M = ∅ →
      ∀ a ∈ K, PlanarAt K a {z | z.im = 0} ∨ PlanarAt K a cross :=
    fun K hK h a ha => hK.unmarked a ha fun haM =>
      Set.eq_empty_iff_forall_notMem.1 h a ⟨ha, haM⟩
  have hoff : ∀ K : Set ℂ, K ∩ M = ∅ → ∀ m ∈ hM.toFinset, m ∉ K :=
    fun K h m hm hmK => Set.eq_empty_iff_forall_notMem.1 h m ⟨hmK, hM.mem_toFinset.1 hm⟩
  let φ : Set ℂ → ZMod 3 := fun K =>
    if K ∩ M = ∅ then (-1) ^ {p : ℂ | IsCrossing M K p}.ncard * markedSign hM.toFinset K else 0
  have hφ : ∀ K : Set ℂ, K ∩ M = ∅ →
      φ K = (-1) ^ {p : ℂ | IsCrossing M K p}.ncard * markedSign hM.toFinset K :=
    fun K h => if_pos h
  have hφ0 : ∀ K : Set ℂ, K ∩ M ≠ ∅ → φ K = 0 := fun K h => if_neg h
  have key : ∃ F : SkeinAlgebra M →+* ZMod 3, ∀ K : Set ℂ, IsCurveDiagram M K →
      F (SkeinAlgebra.mk M K) = φ K := by
    refine SkeinAlgebra.exists_lift (M := M) φ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · -- isotopy
      intro K K' hK hK' h
      have hint := h.inter_marked_eq
      by_cases hKM : K ∩ M = ∅
      · have hKM' : K' ∩ M = ∅ := hint ▸ hKM
        rw [hφ K hKM, hφ K' hKM', h.ncard_setOf_isCrossing]
        obtain ⟨H, -, -, hfix, rfl⟩ := h
        rw [markedSign_image hK.isCompact (heven K hK hKM) (H 1) (heven _ hK' hKM')
          (fun m hm => hfix 1 m (hM.mem_toFinset.1 hm)) (hoff K hKM)]
      · rw [hφ0 K hKM, hφ0 K' (hint ▸ hKM)]
    · -- crossing
      intro K K₁ K₂ p hK hK₁ hK₂ h
      obtain ⟨hi₁, hi₂⟩ := h.inter_marked
      by_cases hKM : K ∩ M = ∅
      · have hKM₁ : K₁ ∩ M = ∅ := hi₁.trans hKM
        have hKM₂ : K₂ ∩ M = ∅ := hi₂.trans hKM
        obtain ⟨e₁, e₂⟩ := h.ncard_setOf_isCrossing hK
        have e₃ : {q : ℂ | IsCrossing M K₂ q}.ncard = {q : ℂ | IsCrossing M K₁ q}.ncard := by
          omega
        have hres : IsResolution (hM.toFinset : Set ℂ) K p K₁ K₂ := by rwa [hcoe]
        have s₁ := markedSign_of_isResolution hK.isCompact (heven K hK hKM) hK₁.isCompact
          (heven K₁ hK₁ hKM₁) hres (hoff K hKM) (hoff K₁ hKM₁)
        have s₂ := markedSign_of_isResolution hK.isCompact (heven K hK hKM) hK₂.isCompact
          (heven K₂ hK₂ hKM₂) hres.swap (hoff K hKM) (hoff K₂ hKM₂)
        rw [hφ K hKM, hφ K₁ hKM₁, hφ K₂ hKM₂, s₁, s₂, e₁, e₃, pow_succ]
        linear_combination (-((-1 : ZMod 3) ^ {q : ℂ | IsCrossing M K₁ q}.ncard *
          markedSign hM.toFinset K)) * h3
      · rw [hφ0 K hKM, hφ0 K₁ (hi₁ ▸ hKM), hφ0 K₂ (hi₂ ▸ hKM), add_zero]
    · -- a loop that bounds a disc without marked points
      intro K K' hK hK' h
      have hcr := h.setOf_isCrossing hK'.isCompact.isClosed
      obtain ⟨B, C, hD, rfl, hBK, hBM, -⟩ := h
      have hCB : C ⊆ B := hD.ssubset_and_isCompact.1.subset
      have hCM : C ∩ M = ∅ := Set.subset_empty_iff.1 (hBM ▸ Set.inter_subset_inter_left M hCB)
      have hunion : (K' ∪ C) ∩ M = K' ∩ M := by
        rw [Set.union_inter_distrib_right, hCM, Set.union_empty]
      by_cases hKM : K' ∩ M = ∅
      · have hKM' : (K' ∪ C) ∩ M = ∅ := hunion.trans hKM
        have hu := markedSign_union_circle (M := hM.toFinset) hD hK'.isCompact
          (heven K' hK' hKM) hD.isCompact_boundary (heven _ hK hKM') hBK (hoff _ hKM')
        rw [hcoe, hBM, Set.ncard_empty, pow_zero, mul_one] at hu
        rw [hφ _ hKM', hφ K' hKM, hcr, hu]
        linear_combination ((-1 : ZMod 3) ^ {q : ℂ | IsCrossing M K' q}.ncard *
          markedSign hM.toFinset K') * h3
      · rw [hφ0 _ (hunion ▸ hKM), hφ0 K' hKM, mul_zero]
    · -- a loop that bounds a disc with one marked point
      intro K K' p hK hK' h
      have hcr := h.setOf_isCrossing hK'.isCompact.isClosed
      obtain ⟨B, C, hD, rfl, hBK, hBM, hpC⟩ := h
      have hCB : C ⊆ B := hD.ssubset_and_isCompact.1.subset
      have hCM : C ∩ M = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro x ⟨hxC, hxM⟩
        have hx : x ∈ B ∩ M := ⟨hCB hxC, hxM⟩
        rw [hBM] at hx
        exact Set.eq_empty_iff_forall_notMem.1 hpC x ⟨hx, hxC⟩
      have hunion : (K' ∪ C) ∩ M = K' ∩ M := by
        rw [Set.union_inter_distrib_right, hCM, Set.union_empty]
      by_cases hKM : K' ∩ M = ∅
      · have hKM' : (K' ∪ C) ∩ M = ∅ := hunion.trans hKM
        have hu := markedSign_union_circle (M := hM.toFinset) hD hK'.isCompact
          (heven K' hK' hKM) hD.isCompact_boundary (heven _ hK hKM') hBK (hoff _ hKM')
        rw [hcoe, hBM, Set.ncard_singleton, pow_one] at hu
        rw [hφ _ hKM', hφ K' hKM, hcr, hu]
        linear_combination (-((-1 : ZMod 3) ^ {q : ℂ | IsCrossing M K' q}.ncard *
          markedSign hM.toFinset K')) * h3
      · rw [hφ0 _ (hunion ▸ hKM), hφ0 K' hKM, mul_zero]
    · -- a monogon
      intro K _ h
      obtain ⟨B, C, K', p, -, -, rfl, -, hBM, hpC⟩ := h
      have hpM : p ∈ B ∩ M := hBM ▸ rfl
      exact hφ0 _ (Set.nonempty_iff_ne_empty.1 ⟨p, Or.inr hpC, hpM.2⟩)
    · -- transverse unions
      intro K₁ K₂ hK₁ hK₂ hK h
      have hunion : (K₁ ∪ K₂) ∩ M = K₁ ∩ M ∪ K₂ ∩ M := Set.union_inter_distrib_right _ _ _
      by_cases hKM₁ : K₁ ∩ M = ∅
      · by_cases hKM₂ : K₂ ∩ M = ∅
        · have hKM : (K₁ ∪ K₂) ∩ M = ∅ := by rw [hunion, hKM₁, hKM₂, Set.union_empty]
          have hd₁ : IsCurveDiagram (∅ : Set ℂ) K₁ :=
            ⟨hK₁.isCompact, fun a ha _ => heven K₁ hK₁ hKM₁ a ha,
              fun a _ haM => (Set.notMem_empty a haM).elim, by simp⟩
          have hd₂ : IsCurveDiagram (∅ : Set ℂ) K₂ :=
            ⟨hK₂.isCompact, fun a ha _ => heven K₂ hK₂ hKM₂ a ha,
              fun a _ haM => (Set.notMem_empty a haM).elim, by simp⟩
          have hoffM : ∀ a ∈ K₁ ∩ K₂, a ∉ M := fun a ha haM =>
            Set.eq_empty_iff_forall_notMem.1 hKM₁ a ⟨ha.1, haM⟩
          have htr : Transverse (∅ : Set ℂ) K₁ K₂ :=
            ⟨fun a ha _ => h.1 a ha (hoffM a ha), fun a _ haM => (Set.notMem_empty a haM).elim⟩
          have hpar := (htr.even_ncard_inter_plane hd₁ hd₂).2
          obtain ⟨heq, hdj₁, hdj₂⟩ :=
            h.setOf_isCrossing_union hK₁.isCompact.isClosed hK₂.isCompact.isClosed
          have hf₁ := hK₁.finite_setOf_isCrossing
          have hf₂ := hK₂.finite_setOf_isCrossing
          have hdiff : (K₁ ∩ K₂) \ M = K₁ ∩ K₂ :=
            (Set.disjoint_left.2 hoffM).sdiff_eq_left
          have hfin : ((K₁ ∩ K₂) \ M).Finite :=
            hK.finite_setOf_isCrossing.subset (heq ▸ Set.subset_union_right)
          have hs := markedSign_union (M := hM.toFinset) hK₁.isCompact (heven K₁ hK₁ hKM₁)
            hK₂.isCompact (heven K₂ hK₂ hKM₂) (heven _ hK hKM)
            (fun a ha => h.1 a ha (hoffM a ha)) (hoff _ hKM)
          rw [hφ _ hKM, hφ K₁ hKM₁, hφ K₂ hKM₂, hs, heq,
            Set.ncard_union_eq hdj₂ (hf₁.union hf₂) hfin, Set.ncard_union_eq hdj₁ hf₁ hf₂,
            hdiff, pow_add, hpar.neg_one_pow, mul_one, pow_add]
          ring
        · have hKM : (K₁ ∪ K₂) ∩ M ≠ ∅ := by
            rw [hunion, hKM₁, Set.empty_union]
            exact hKM₂
          rw [hφ0 _ hKM, hφ0 K₂ hKM₂, mul_zero]
      · have hKM : (K₁ ∪ K₂) ∩ M ≠ ∅ := by
          rw [hunion]
          exact fun h0 => hKM₁ (Set.union_empty_iff.1 h0).1
        rw [hφ0 _ hKM, hφ0 K₁ hKM₁, zero_mul]
    · have hempty : {p : ℂ | IsCrossing M (∅ : Set ℂ) p} = ∅ :=
        Set.eq_empty_of_forall_notMem fun p hp => hp.1
      rw [hφ ∅ (Set.empty_inter M), hempty, Set.ncard_empty, pow_zero, markedSign_empty, one_mul]
  obtain ⟨F, hF⟩ := key
  refine ⟨F, fun K hK hne => ?_, fun B C hD hC hCM => ?_⟩
  · rw [hF K hK, hφ0 K hne.ne_empty]
  · have hcr : {p : ℂ | IsCrossing M C p} = ∅ :=
      Set.eq_empty_of_forall_notMem fun p hp => hD.not_planarAt_cross p hp.2.2
    have hu := markedSign_union_circle (M := hM.toFinset) (K' := ∅) hD isCompact_empty
      (fun a ha => (Set.notMem_empty a ha).elim) hD.isCompact_boundary
      (by rw [Set.empty_union]; exact heven C hC hCM) (Set.inter_empty B)
      (by rw [Set.empty_union]; exact hoff C hCM)
    rw [Set.empty_union, markedSign_empty, one_mul, hcoe] at hu
    rw [hF C hC, hφ C hCM, hcr, Set.ncard_empty, pow_zero, one_mul, hu]

/-- In the plane with the two punctures `1/2` and `-1/2`, the class of the unit circle, a loop
around both punctures, is not `2`, the value that relation (P) gives to a loop around a single
puncture, and none of its powers vanishes: no relation of the skein algebra removes a loop
around two punctures. -/
theorem mk_plane_circle_two_punctures_ne :
    SkeinAlgebra.mk ({1 / 2, -1 / 2} : Set ℂ) (Metric.sphere (0 : ℂ) 1) ≠ 2 ∧
      ∀ n : ℕ, SkeinAlgebra.mk ({1 / 2, -1 / 2} : Set ℂ) (Metric.sphere (0 : ℂ) 1) ^ n ≠ 0 := by
  have hM : ({1 / 2, -1 / 2} : Set ℂ) ∩ Metric.sphere (0 : ℂ) 1 = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨rfl | rfl, hz⟩
    · norm_num at hz
    · norm_num at hz
  obtain ⟨F, -, hF⟩ := exists_ringHom_zmod_three_plane_marked
    (Set.toFinite ({1 / 2, -1 / 2} : Set ℂ))
  have hB : Metric.closedBall (0 : ℂ) 1 ∩ ({1 / 2, -1 / 2} : Set ℂ) = {1 / 2, -1 / 2} := by
    refine Set.inter_eq_right.2 ?_
    rintro z (rfl | rfl)
    · norm_num
    · norm_num
  have hval := hF _ _ isDisk_closedBall (isCurveDiagram_unit_circle hM)
    (by rw [Set.inter_comm]; exact hM)
  rw [hB, Set.ncard_pair (by norm_num)] at hval
  refine ⟨fun h => ?_, fun n h => ?_⟩
  · rw [h, map_ofNat] at hval
    exact absurd hval (by decide)
  · have h0 := congrArg F h
    rw [map_pow, hval, map_zero] at h0
    simp at h0

/-- Two irreducible loops with different classes.  In the plane with the three punctures `1/2`,
`-1/2` and `3/2`, the unit circle, around two of the punctures, and the circle of radius `2`,
around all three, are irreducible diagrams, and their classes in the skein algebra differ; the
class of the larger circle is neither the class `1` of the empty diagram nor `-2`. -/
theorem mk_plane_circles_three_punctures_ne :
    IsIrreducible ({1 / 2, -1 / 2, 3 / 2} : Set ℂ) (Metric.sphere (0 : ℂ) 1) ∧
      IsIrreducible ({1 / 2, -1 / 2, 3 / 2} : Set ℂ) (Metric.sphere (0 : ℂ) 2) ∧
      SkeinAlgebra.mk ({1 / 2, -1 / 2, 3 / 2} : Set ℂ) (Metric.sphere (0 : ℂ) 1) ≠
        SkeinAlgebra.mk ({1 / 2, -1 / 2, 3 / 2} : Set ℂ) (Metric.sphere (0 : ℂ) 2) ∧
      SkeinAlgebra.mk ({1 / 2, -1 / 2, 3 / 2} : Set ℂ) (Metric.sphere (0 : ℂ) 2) ≠ 1 ∧
      SkeinAlgebra.mk ({1 / 2, -1 / 2, 3 / 2} : Set ℂ) (Metric.sphere (0 : ℂ) 2) ≠ -2 := by
  set M : Set ℂ := {1 / 2, -1 / 2, 3 / 2} with hMdef
  have hM₁ : M ∩ Metric.sphere (0 : ℂ) 1 = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨rfl | rfl | rfl, hz⟩
    · norm_num at hz
    · norm_num at hz
    · norm_num at hz
  -- the circle of radius `2` is the image of the unit circle under the doubling map
  let d : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero
  have hd : ∀ z : ℂ, d z = 2 * z := fun z => rfl
  have hsph : d '' Metric.sphere (0 : ℂ) 1 = Metric.sphere (0 : ℂ) 2 := by
    ext z
    simp only [Set.mem_image, mem_sphere_zero_iff_norm, hd]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [norm_mul, hw]
      norm_num
    · intro hz
      refine ⟨z / 2, ?_, by ring⟩
      rw [norm_div, hz]
      norm_num
  have hball : d '' Metric.closedBall (0 : ℂ) 1 = Metric.closedBall (0 : ℂ) 2 := by
    ext z
    simp only [Set.mem_image, mem_closedBall_zero_iff, hd]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [norm_mul]
      norm_num
      linarith
    · intro hz
      refine ⟨z / 2, ?_, by ring⟩
      rw [norm_div]
      norm_num
      linarith
  have hMd : d '' ({1 / 4, -1 / 4, 3 / 4} : Set ℂ) = M := by
    rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, hd, hd, hd, hMdef]
    norm_num
  have hM' : ({1 / 4, -1 / 4, 3 / 4} : Set ℂ) ∩ Metric.sphere (0 : ℂ) 1 = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨rfl | rfl | rfl, hz⟩
    · norm_num at hz
    · norm_num at hz
    · norm_num at hz
  have hirr₁ : IsIrreducible M (Metric.sphere (0 : ℂ) 1) :=
    isIrreducible_unit_circle hM₁ (a := 1 / 2) (b := -1 / 2) (by norm_num)
      ⟨by norm_num, Or.inl rfl⟩ ⟨by norm_num, Or.inr (Or.inl rfl)⟩
  have hirr₂ : IsIrreducible M (Metric.sphere (0 : ℂ) 2) := by
    have h := (isIrreducible_unit_circle hM' (a := 1 / 4) (b := -1 / 4) (by norm_num)
      ⟨by norm_num, Or.inl rfl⟩ ⟨by norm_num, Or.inr (Or.inl rfl)⟩).image d
    rwa [hMd, hsph] at h
  have hM₂ : Metric.sphere (0 : ℂ) 2 ∩ M = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hz, rfl | rfl | rfl⟩
    · norm_num at hz
    · norm_num at hz
    · norm_num at hz
  have hdisk₂ : IsDisk (Metric.closedBall (0 : ℂ) 2) (Metric.sphere (0 : ℂ) 2) := by
    have h := isDisk_closedBall.image d
    rwa [hball, hsph] at h
  obtain ⟨F, -, hF⟩ := exists_ringHom_zmod_three_plane_marked (Set.toFinite M)
  have hB₁ : Metric.closedBall (0 : ℂ) 1 ∩ M = {1 / 2, -1 / 2} := by
    ext z
    simp only [Set.mem_inter_iff, mem_closedBall_zero_iff, hMdef, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · norm_num at hz
    · rintro (rfl | rfl)
      · exact ⟨by norm_num, Or.inl rfl⟩
      · exact ⟨by norm_num, Or.inr (Or.inl rfl)⟩
  have hB₂ : Metric.closedBall (0 : ℂ) 2 ∩ M = M := by
    refine Set.inter_eq_right.2 ?_
    rintro z (rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
  have hcard : M.ncard = 3 := by
    rw [hMdef, Set.ncard_insert_of_notMem (by norm_num), Set.ncard_pair (by norm_num)]
  have hval₁ := hF _ _ isDisk_closedBall hirr₁.1 (by rw [Set.inter_comm]; exact hM₁)
  have hval₂ := hF _ _ hdisk₂ hirr₂.1 hM₂
  rw [hB₁, Set.ncard_pair (by norm_num)] at hval₁
  rw [hB₂, hcard] at hval₂
  refine ⟨hirr₁, hirr₂, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h, hval₂] at hval₁
    exact absurd hval₁ (by decide)
  · rw [h, map_one] at hval₂
    exact absurd hval₂ (by decide)
  · rw [h, map_neg, map_ofNat] at hval₂
    exact absurd hval₂ (by decide)

/-- An irreducible arc and the empty diagram have different classes.  In the plane with the
marked points `1` and `0` the unit circle, a loop from `1` to `1` around `0`, is irreducible
(`isIrreducible_plane_circle_based`); its class is not the class `1` of the empty diagram, and
not `2` or `-2`, the values of the loops that bound discs. -/
theorem mk_plane_circle_based_ne :
    SkeinAlgebra.mk ({1, 0} : Set ℂ) (Metric.sphere (0 : ℂ) 1) ≠ 1 ∧
      SkeinAlgebra.mk ({1, 0} : Set ℂ) (Metric.sphere (0 : ℂ) 1) ≠ 2 ∧
      SkeinAlgebra.mk ({1, 0} : Set ℂ) (Metric.sphere (0 : ℂ) 1) ≠ -2 := by
  obtain ⟨F, hF, -⟩ := exists_ringHom_zmod_three_plane_marked (Set.toFinite ({1, 0} : Set ℂ))
  have hval := hF _ (isCurveDiagram_plane_circle_marked
    ((Set.toFinite ({1, 0} : Set ℂ)).subset Set.inter_subset_right))
    ⟨1, by simp, Or.inl rfl⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h, map_one] at hval
    exact absurd hval (by decide)
  · rw [h, map_ofNat] at hval
    exact absurd hval (by decide)
  · rw [h, map_neg, map_ofNat] at hval
    exact absurd hval (by decide)

/-- A curve diagram that avoids the marked points is a curve diagram of the surface without
marked points, and conversely. -/
theorem isCurveDiagram_iff_of_inter_eq_empty {S : Type*} [TopologicalSpace S] {M K : Set S}
    (h : K ∩ M = ∅) : IsCurveDiagram M K ↔ IsCurveDiagram (∅ : Set S) K := by
  have hM : ∀ p ∈ K, p ∉ M := fun p hp hpM => Set.eq_empty_iff_forall_notMem.1 h p ⟨hp, hpM⟩
  exact ⟨fun hK => ⟨hK.isCompact, fun p hp _ => hK.unmarked p hp (hM p hp),
      fun p _ hp => absurd hp (Set.notMem_empty p), by simp⟩,
    fun hK => ⟨hK.isCompact, fun p hp _ => hK.unmarked p hp (Set.notMem_empty p),
      fun p hp hpM => absurd hpM (hM p hp), by simp [h]⟩⟩

/-- A figure-eight around two punctures.  In the plane with the punctures `3/2` and `-3/2`, one
in each triangle of the bow-tie, the class of the bow-tie is the class of the joined bow-tie
plus `4`: the split bow-tie consists of two loops around one puncture each, and has the class
`2 * 2 = 4` by relation (P).  The joined bow-tie is a loop around both punctures, which no
relation removes: its class is not `2`, and none of its powers vanishes.  Without the punctures
the joined bow-tie has the class `-2` and the bow-tie the class `2` (`mk_bowTie`). -/
theorem mk_bowTie_two_punctures :
    SkeinAlgebra.mk ({3 / 2, -3 / 2} : Set ℂ) bowTie =
        SkeinAlgebra.mk ({3 / 2, -3 / 2} : Set ℂ) bowTieJoined + 4 ∧
      SkeinAlgebra.mk ({3 / 2, -3 / 2} : Set ℂ) bowTieSplit = 4 ∧
      SkeinAlgebra.mk ({3 / 2, -3 / 2} : Set ℂ) bowTieJoined ≠ 2 ∧
      ∀ n : ℕ, SkeinAlgebra.mk ({3 / 2, -3 / 2} : Set ℂ) bowTieJoined ^ n ≠ 0 := by
  set M : Set ℂ := {3 / 2, -3 / 2} with hMdef
  have hm : Continuous fun x : ℝ => max |x| 1 := continuous_abs.max continuous_const
  have hpos : ∀ x : ℝ, 0 < max |x| 1 := fun x => lt_max_of_lt_right one_pos
  have hre : ∀ m ∈ M, |m.re| = 3 / 2 ∧ m.im = 0 := by
    rintro m (rfl | rfl)
    · norm_num
    · norm_num [abs_of_pos]
  -- the three diagrams avoid the punctures
  have hd : bowTie ∩ M = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hz, hzM⟩
    obtain ⟨h1, h2⟩ := hre z hzM
    simp only [bowTie, Set.mem_union, Set.mem_ofPred_eq, h1, h2, abs_zero] at hz
    norm_num at hz
  have hd₁ : bowTieJoined ∩ M = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hz, hzM⟩
    obtain ⟨h1, h2⟩ := hre z hzM
    simp only [bowTieJoined, Set.mem_union, Set.mem_ofPred_eq, h1, h2, abs_zero] at hz
    norm_num at hz
  have hd₂ : bowTieSplit ∩ M = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hz, hzM⟩
    obtain ⟨h1, h2⟩ := hre z hzM
    simp only [bowTieSplit, Set.mem_union, Set.mem_ofPred_eq, h1, h2, abs_zero] at hz
    norm_num at hz
  obtain ⟨⟨hK, -⟩, ⟨hK₁, -⟩, hK₂, -⟩ := isCurveDiagram_bowTie
  have hKM := (isCurveDiagram_iff_of_inter_eq_empty hd).2 hK
  have hKM₁ := (isCurveDiagram_iff_of_inter_eq_empty hd₁).2 hK₁
  have hKM₂ := (isCurveDiagram_iff_of_inter_eq_empty hd₂).2 hK₂
  have hE := isCurveDiagram_empty M
  have hres : IsResolution M bowTie 0 bowTieJoined bowTieSplit :=
    isResolution_bowTie_marked fun m hm => by
      rw [(hre m hm).1]
      exact lt_max_of_lt_left (by norm_num)
  have hC := SkeinAlgebra.mk_eq_add_of_isResolution hKM hKM₁ hKM₂ hres
  -- the left trapezium
  have hB : IsCurveDiagram M (bowTieSplit ∩ {z : ℂ | z.re < 0}) := by
    refine hKM₂.inter_of_isOpen (isOpen_lt Complex.continuous_re continuous_const) ?_
    rw [bowTieSplit_inter_left]
    exact isCompact_graphCurve hm (fun x => (hpos x).le) (by norm_num)
  have hmem : ∀ (a b : ℝ) (z : ℂ), z ∈ M → (z ∈ graphRegion a b (fun x => max |x| 1) ↔
      a ≤ z.re ∧ z.re ≤ b) := by
    intro a b z hz
    obtain ⟨-, h2⟩ := hre z hz
    simp only [graphRegion, Set.mem_ofPred_eq, Set.mem_Icc, h2, abs_zero]
    exact ⟨fun h => h.1, fun h => ⟨h, (hpos z.re).le⟩⟩
  have hBc : SkeinAlgebra.mk M (bowTieSplit ∩ {z : ℂ | z.re < 0}) = 2 := by
    rw [SkeinAlgebra.mk_eq_two_mul_of_isLoopRemoval (p := -3 / 2) hB hE, SkeinAlgebra.mk_empty,
      mul_one]
    refine ⟨graphRegion (-2) (-1) fun x => max |x| 1, _, ?_, (Set.empty_union _).symm,
      Set.inter_empty _, ?_, ?_⟩
    · rw [bowTieSplit_inter_left]
      exact isDisk_graphRegion hm hpos (by norm_num)
    · ext z
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hz, rfl | rfl⟩
        · rw [hmem _ _ _ (Or.inl rfl)] at hz
          norm_num at hz
        · rfl
      · rintro rfl
        exact ⟨(hmem _ _ _ (Or.inr rfl)).2 (by norm_num), Or.inr rfl⟩
    · rw [Set.eq_empty_iff_forall_notMem]
      rintro z ⟨rfl, hz⟩
      exact Set.eq_empty_iff_forall_notMem.1 hd₂ _ ⟨hz.1, Or.inr rfl⟩
  have h2 : SkeinAlgebra.mk M bowTieSplit = 4 := by
    have hl : IsLoopRemoval M bowTieSplit (bowTieSplit ∩ {z : ℂ | z.re < 0}) {3 / 2} := by
      refine ⟨graphRegion 1 2 fun x => max |x| 1, bowTieSplit ∩ {z : ℂ | 0 < z.re}, ?_, ?_, ?_,
        ?_, ?_⟩
      · rw [bowTieSplit_inter_right]
        exact isDisk_graphRegion hm hpos (by norm_num)
      · ext z
        simp only [bowTieSplit, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
        generalize z.re = x
        generalize |z.im| = b
        rcases le_total 0 x with hx | hx
        · rw [abs_of_nonneg hx]
          grind
        · rw [abs_of_nonpos hx]
          grind
      · rw [bowTieSplit_inter_left]
        ext z
        simp only [graphRegion, graphCurve, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
          Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
        generalize z.re = x
        generalize |z.im| = b
        grind
      · ext z
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hz, rfl | rfl⟩
          · rfl
          · rw [hmem _ _ _ (Or.inr rfl)] at hz
            norm_num at hz
        · rintro rfl
          exact ⟨(hmem _ _ _ (Or.inl rfl)).2 (by norm_num), Or.inl rfl⟩
      · rw [Set.eq_empty_iff_forall_notMem]
        rintro z ⟨rfl, hz⟩
        exact Set.eq_empty_iff_forall_notMem.1 hd₂ _ ⟨hz.1, Or.inl rfl⟩
    rw [SkeinAlgebra.mk_eq_two_mul_of_isLoopRemoval hKM₂ hB hl, hBc]
    norm_num
  -- the joined bow-tie encloses both punctures
  obtain ⟨F, -, hF⟩ := exists_ringHom_zmod_three_plane_marked (Set.toFinite M)
  have hdisk : IsDisk (graphRegion (-2) 2 fun x => max |x| 1) bowTieJoined := by
    rw [bowTieJoined_eq_graphCurve]
    exact isDisk_graphRegion hm hpos (by norm_num)
  have hBM : graphRegion (-2) 2 (fun x => max |x| 1) ∩ M = M := by
    refine Set.inter_eq_right.2 ?_
    rintro z (rfl | rfl)
    · exact (hmem _ _ _ (Or.inl rfl)).2 (by norm_num)
    · exact (hmem _ _ _ (Or.inr rfl)).2 (by norm_num)
  have hcard : M.ncard = 2 := Set.ncard_pair (by norm_num)
  have hval := hF _ _ hdisk hKM₁ hd₁
  rw [hBM, hcard] at hval
  refine ⟨by rw [hC, h2], h2, fun h => ?_, fun n h => ?_⟩
  · rw [h, map_ofNat] at hval
    exact absurd hval (by decide)
  · have h0 := congrArg F h
    rw [map_pow, hval, map_zero] at h0
    simp at h0

/-! ### Every diagram reduces to irreducible diagrams -/

/-- In a diagram without crossings, a loop that bounds a disc which misses the rest of the
diagram and has no marked point on it is open in the diagram: the rest of the diagram is a
closed set, and so is the loop. -/
theorem IsLoopRemoval.isClosed_of_forall_not_isCrossing {S : Type*} [TopologicalSpace S]
    [T2Space S] {M K K' P : Set S} (hK : IsCurveDiagram M K) (hc : ∀ p, ¬ IsCrossing M K p)
    (h : IsLoopRemoval M K K' P) : IsClosed K' ∧ IsClosed (K \ K') := by
  obtain ⟨B, C, hD, rfl, hBK, hBM, hPC⟩ := h
  have hCB : C ⊆ B := hD.ssubset_and_isCompact.1.subset
  have hCcl : IsClosed C := hD.isCompact_boundary.isClosed
  have hdisj : ∀ p ∈ C, p ∉ K' := fun p hpC hpK => by
    have hmem : p ∈ B ∩ K' := ⟨hCB hpC, hpK⟩
    rw [hBK] at hmem
    exact hmem
  have hCM : ∀ c ∈ C, c ∉ M := fun c hcC hcM => by
    have hmem : c ∈ P ∩ C := ⟨hBM ▸ ⟨hCB hcC, hcM⟩, hcC⟩
    rw [hPC] at hmem
    exact hmem
  have hopen : ∀ c ∈ C, ∃ U : Set S, IsOpen U ∧ c ∈ U ∧ (K' ∪ C) ∩ U ⊆ C := fun c hcC => by
    refine hD.exists_isOpen_inter_subset Set.subset_union_right hcC ?_
    rcases hK.unmarked c (Or.inr hcC) (hCM c hcC) with h | h
    · exact h
    · exact (hc c ⟨Or.inr hcC, hCM c hcC, h⟩).elim
  choose! U hU hcU hKU using hopen
  have hdiff : (K' ∪ C) \ K' = C := by
    ext x
    exact ⟨fun hx => hx.1.resolve_left hx.2, fun hx => ⟨Or.inr hx, hdisj x hx⟩⟩
  have heq : K' = (K' ∪ C) ∩ (⋃ c ∈ C, U c)ᶜ := by
    ext x
    constructor
    · refine fun hx => ⟨Or.inl hx, fun hxU => ?_⟩
      obtain ⟨c, hcC, hxc⟩ := Set.mem_iUnion₂.1 hxU
      exact hdisj x (hKU c hcC ⟨Or.inl hx, hxc⟩) hx
    · rintro ⟨hx, hxU⟩
      exact hx.resolve_right fun hxC => hxU (Set.mem_iUnion₂.2 ⟨x, hxC, hcU x hxC⟩)
  refine ⟨?_, by rw [hdiff]; exact hCcl⟩
  rw [heq]
  exact hK.isCompact.isClosed.inter (isOpen_biUnion fun c hc => hU c hc).isClosed_compl

/-- A diagram without crossings reduces to irreducible diagrams: its class is an integer
combination of classes of irreducible diagrams.  Each loop to which (U) or (P) applies is
removed in turn, which ends because the diagram has finitely many closed-and-open parts. -/
theorem IsCurveDiagram.mk_mem_span_of_forall_not_isCrossing {S : Type*} [TopologicalSpace S]
    [T2Space S] {M K : Set S} (hK : IsCurveDiagram M K) (hc : ∀ p, ¬ IsCrossing M K p) :
    SkeinAlgebra.mk M K ∈
      Submodule.span ℤ (SkeinAlgebra.mk M '' {K | IsIrreducible M K}) := by
  induction hn : {A : Set S | A ⊆ K ∧ IsClosed A ∧ IsClosed (K \ A)}.ncard
    using Nat.strong_induction_on generalizing K with
  | _ n ih =>
  by_cases hirr : IsIrreducible M K
  · exact Submodule.subset_span ⟨K, hirr, rfl⟩
  by_cases hmono : HasMonogon M K
  · rw [SkeinAlgebra.mk_eq_zero_of_hasMonogon hK hmono]
    exact zero_mem _
  obtain ⟨K', P, hP, hl⟩ : ∃ K' P : Set S, P.Subsingleton ∧ IsLoopRemoval M K K' P := by
    by_contra hcon
    exact hirr (isIrreducible_iff_forall_not_isCrossing.2
      ⟨hK, hc, fun K' P hP hl => hcon ⟨K', P, hP, hl⟩, hmono⟩)
  obtain ⟨hK'cl, hdiff⟩ := hl.isClosed_of_forall_not_isCrossing hK hc
  have hsub : K' ⊂ K := hl.ssubset.1
  have hK' : IsCurveDiagram M K' := hK.of_isClosed_diff hsub.subset hK'cl hdiff
  have hc' : ∀ p, ¬ IsCrossing M K' p := fun p hp => by
    have hpK : p ∉ K \ K' := fun h => h.2 hp.1
    have heq : K' ∩ (K \ K')ᶜ = K ∩ (K \ K')ᶜ := by
      ext x
      constructor
      · exact fun hx => ⟨hsub.subset hx.1, hx.2⟩
      · exact fun hx => ⟨by_contra fun hxK' => hx.2 ⟨hx.1, hxK'⟩, hx.2⟩
    exact hc p ⟨hsub.subset hp.1, hp.2.1, hp.2.2.of_inter_eq hdiff.isOpen_compl hpK heq⟩
  have hlt : {A : Set S | A ⊆ K' ∧ IsClosed A ∧ IsClosed (K' \ A)}.ncard < n := by
    rw [← hn]
    refine Set.ncard_lt_ncard ⟨fun A hA => ⟨hA.1.trans hsub.subset, hA.2.1, ?_⟩, fun hle => ?_⟩
      hK.finite_setOf_isClosed_diff
    · have hu : K \ A = K' \ A ∪ K \ K' := by
        ext x
        constructor
        · intro hx
          by_cases hxK' : x ∈ K'
          · exact Or.inl ⟨hxK', hx.2⟩
          · exact Or.inr ⟨hx.1, hxK'⟩
        · rintro (hx | hx)
          · exact ⟨hsub.subset hx.1, hx.2⟩
          · exact ⟨hx.1, fun hxA => hx.2 (hA.1 hxA)⟩
      rw [hu]
      exact hA.2.2.union hdiff
    · have hKmem : K ∈ {A : Set S | A ⊆ K ∧ IsClosed A ∧ IsClosed (K \ A)} :=
        ⟨subset_rfl, hK.isCompact.isClosed, by rw [Set.sdiff_self]; exact isClosed_empty⟩
      exact hsub.2 (hle hKmem).1
  have hmem := ih _ hlt hK' hc' rfl
  rcases hP.eq_empty_or_singleton with rfl | ⟨p, rfl⟩
  · rw [SkeinAlgebra.mk_eq_neg_two_mul_of_isLoopRemoval hK hK' hl]
    have h2 : (-2 : SkeinAlgebra M) * SkeinAlgebra.mk M K' = (-2 : ℤ) • SkeinAlgebra.mk M K' := by
      simp
    rw [h2]
    exact Submodule.smul_mem _ _ hmem
  · rw [SkeinAlgebra.mk_eq_two_mul_of_isLoopRemoval hK hK' hl]
    have h2 : (2 : SkeinAlgebra M) * SkeinAlgebra.mk M K' = (2 : ℤ) • SkeinAlgebra.mk M K' := by
      simp
    rw [h2]
    exact Submodule.smul_mem _ _ hmem

/-- Every diagram reduces to irreducible diagrams (the spanning half of the basis of irreducible
diagrams): on a Hausdorff space with a closed set of marked points, the class of a curve diagram
is an integer combination of classes of irreducible diagrams.  The crossings are resolved one by
one, and then the loops to which (U) or (P) applies are removed. -/
theorem IsCurveDiagram.mk_mem_span_isIrreducible {S : Type*} [TopologicalSpace S] [T2Space S]
    {M K : Set S} (hM : IsClosed M) (hK : IsCurveDiagram M K) :
    SkeinAlgebra.mk M K ∈
      Submodule.span ℤ (SkeinAlgebra.mk M '' {K | IsIrreducible M K}) := by
  induction hn : {p : S | IsCrossing M K p}.ncard generalizing K with
  | zero =>
    refine hK.mk_mem_span_of_forall_not_isCrossing fun p hp => ?_
    have hempty := (Set.ncard_eq_zero hK.finite_setOf_isCrossing).1 hn
    exact (Set.eq_empty_iff_forall_notMem.1 hempty) p hp
  | succ n ih =>
    obtain ⟨p, hp⟩ : {p : S | IsCrossing M K p}.Nonempty := by
      rw [← Set.ncard_pos hK.finite_setOf_isCrossing]
      omega
    obtain ⟨K₁, K₂, hres, hK₁, hK₂, h₁, h₂⟩ := hK.exists_isResolution hM hp
    have hcount : ∀ K' : Set S, (∀ q, IsCrossing M K' q ↔ IsCrossing M K q ∧ q ≠ p) →
        {q : S | IsCrossing M K' q}.ncard = n := fun K' h' => by
      have heq : {q : S | IsCrossing M K' q} = {q : S | IsCrossing M K q} \ {p} := by
        ext q
        exact h' q
      rw [heq, Set.ncard_sdiff_singleton_of_mem hp, hn]
      rfl
    rw [SkeinAlgebra.mk_eq_add_of_isResolution hK hK₁ hK₂ hres]
    exact add_mem (ih hK₁ (hcount K₁ h₁)) (ih hK₂ (hcount K₂ h₂))

/-- The classes of the irreducible diagrams generate the skein algebra as a ring, on a Hausdorff
space with a closed set of marked points. -/
theorem closure_image_mk_isIrreducible {S : Type*} [TopologicalSpace S] [T2Space S] {M : Set S}
    (hM : IsClosed M) :
    Subring.closure (SkeinAlgebra.mk M '' {K | IsIrreducible M K}) = ⊤ := by
  rw [eq_top_iff, ← closure_range_mk M, Subring.closure_le]
  rintro _ ⟨K, rfl⟩
  by_cases hK : IsCurveDiagram M K
  · have hle : Submodule.span ℤ (SkeinAlgebra.mk M '' {K | IsIrreducible M K}) ≤
        (Subring.closure
          (SkeinAlgebra.mk M '' {K | IsIrreducible M K})).toAddSubgroup.toIntSubmodule :=
      Submodule.span_le.2 Subring.subset_closure
    exact hle (hK.mk_mem_span_isIrreducible hM)
  · rw [SkeinAlgebra.mk_of_not_isCurveDiagram hK]
    exact zero_mem _

/-- Irreducible diagrams span the skein algebra: on a Hausdorff space with a closed set of
marked points on which any two diagrams can be brought into transverse position by an ambient
isotopy of one of them, as on every surface with finitely many marked points, the classes of the
irreducible diagrams span the skein algebra over `ℤ`. -/
theorem span_image_mk_isIrreducible_eq_top {S : Type*} [TopologicalSpace S] [T2Space S]
    {M : Set S} (hM : IsClosed M)
    (h : ∀ K₁ K₂ : Set S, IsCurveDiagram M K₁ → IsCurveDiagram M K₂ →
      ∃ K₂' : Set S, AmbientIsotopic M K₂ K₂' ∧ Transverse M K₁ K₂' ∧
        IsCurveDiagram M (K₁ ∪ K₂')) :
    Submodule.span ℤ (SkeinAlgebra.mk M '' {K | IsIrreducible M K}) = ⊤ := by
  rw [eq_top_iff, ← span_range_mk_eq_top h, Submodule.span_le]
  rintro _ ⟨K, rfl⟩
  by_cases hK : IsCurveDiagram M K
  · exact hK.mk_mem_span_isIrreducible hM
  · rw [SkeinAlgebra.mk_of_not_isCurveDiagram hK]
    exact zero_mem _

/-! ### Surfaces with marked points on the boundary -/

/-- Transversality is symmetric: a rotation of the chart by a quarter turn exchanges the two
axes. -/
theorem Transverse.symm {S : Type*} [TopologicalSpace S] {M K₁ K₂ : Set S}
    (h : Transverse M K₁ K₂) : Transverse M K₂ K₁ := by
  refine ⟨fun p hp hpM => ?_, fun p hp hpM => ?_⟩
  · obtain ⟨e, hpe, hp0, h₁, h₂⟩ := h.1 p ⟨hp.2, hp.1⟩ hpM
    rw [image_inter_source_eq_iff] at h₁ h₂
    refine ⟨e.transHomeomorph (Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero), hpe, ?_, ?_, ?_⟩
    · change Complex.I * e p = 0
      rw [hp0, mul_zero]
    · rw [image_inter_source_eq_iff]
      intro x hx
      rw [h₂ x hx]
      change (e x).re = 0 ↔ (Complex.I * e x).im = 0
      simp
    · rw [image_inter_source_eq_iff]
      intro x hx
      rw [h₁ x hx]
      change (e x).im = 0 ↔ (Complex.I * e x).re = 0
      simp
  · obtain ⟨U, hU, hUp⟩ := h.2 p ⟨hp.2, hp.1⟩ hpM
    exact ⟨U, hU, by rwa [Set.inter_comm K₂ K₁]⟩

/-- In the dual numbers over the integers modulo `3`, `3 = 0`. -/
theorem dualNumber_zmod_three : (3 : DualNumber (ZMod 3)) = 0 := by
  have h : ((3 : ℕ) : DualNumber (ZMod 3)) = 0 := by
    apply TrivSqZeroExt.ext
    · rw [TrivSqZeroExt.fst_natCast]
      decide
    · rw [TrivSqZeroExt.snd_natCast]
      rfl
  exact_mod_cast h

open Classical in
/-- Arcs between two marked points of the boundary survive in the skein algebra.  Let `S` be a
Hausdorff space in which every disc meets the marked points only in its boundary circle (the
marked points lie on the boundary of the surface), a diagram without marked points meets every
diagram transverse to it in an even number of points, and no diagram has a single end.  For
marked points `a ≠ b` there is a ring homomorphism `F` from the skein algebra to the dual numbers
`(ZMod 3)[ε]`, where `ε ^ 2 = 0`: with `c` the number of crossings of the diagram `K`, the value
of `F` on the class of `K` is `(-1) ^ c` if `K` has no marked point, `(-1) ^ c * ε` if the marked
points of `K` are `a` and `b` and a single strand of `K` ends at each of them, and `0` if `K` has
a marked point and its marked points are not `a` and `b`. -/
theorem exists_ringHom_dualNumber_of_even {S : Type*} [TopologicalSpace S] [T2Space S]
    {M : Set S} {a b : S} (ha : a ∈ M) (hb : b ∈ M) (hab : a ≠ b)
    (hbdry : ∀ B C : Set S, IsDisk B C → B ∩ M ⊆ C)
    (hpar : ∀ K₁ K₂ : Set S, IsCurveDiagram M K₁ → IsCurveDiagram M K₂ → Transverse M K₁ K₂ →
      K₁ ∩ M = ∅ → Even (K₁ ∩ K₂).ncard)
    (hend : ∀ (K : Set S) (p : S), IsCurveDiagram M K → K ∩ M = {p} →
      ∀ u : ℂ, 0 < u.im → ¬ HalfPlanarAt K p (star {u})) :
    ∃ F : SkeinAlgebra M →+* DualNumber (ZMod 3),
      (∀ K : Set S, IsCurveDiagram M K → K ∩ M = ∅ →
        F (SkeinAlgebra.mk M K) = (-1) ^ {p : S | IsCrossing M K p}.ncard) ∧
      (∀ K : Set S, IsCurveDiagram M K → K ∩ M = {a, b} →
        (∃ u : ℂ, 0 < u.im ∧ HalfPlanarAt K a (star {u})) →
        (∃ u : ℂ, 0 < u.im ∧ HalfPlanarAt K b (star {u})) →
        F (SkeinAlgebra.mk M K) = (-1) ^ {p : S | IsCrossing M K p}.ncard * DualNumber.eps) ∧
      ∀ K : Set S, IsCurveDiagram M K → (K ∩ M).Nonempty → K ∩ M ≠ {a, b} →
        F (SkeinAlgebra.mk M K) = 0 := by
  have h3 := dualNumber_zmod_three
  -- a single strand of `K` ends at the marked point `p`
  let E : Set S → S → Prop := fun K p => ∃ u : ℂ, 0 < u.im ∧ HalfPlanarAt K p (star {u})
  -- the diagram `K` consists of loops and of one arc from `a` to `b`
  let T : Set S → Prop := fun K => K ∩ M = {a, b} ∧ E K a ∧ E K b
  let φ : Set S → DualNumber (ZMod 3) := fun K =>
    if K ∩ M = ∅ then (-1) ^ {p : S | IsCrossing M K p}.ncard
    else if T K then (-1) ^ {p : S | IsCrossing M K p}.ncard * DualNumber.eps else 0
  have hφ₀ : ∀ K : Set S, K ∩ M = ∅ → φ K = (-1) ^ {p : S | IsCrossing M K p}.ncard :=
    fun K h => if_pos h
  have hφ₁ : ∀ K : Set S, K ∩ M ≠ ∅ → T K →
      φ K = (-1) ^ {p : S | IsCrossing M K p}.ncard * DualNumber.eps :=
    fun K h hT => (if_neg h).trans (if_pos hT)
  have hφ₂ : ∀ K : Set S, K ∩ M ≠ ∅ → ¬ T K → φ K = 0 :=
    fun K h hT => (if_neg h).trans (if_neg hT)
  have hTne : ∀ K : Set S, T K → K ∩ M ≠ ∅ := fun K hT h => by
    have ha' : a ∈ K ∩ M := hT.1 ▸ Set.mem_insert a {b}
    rw [h] at ha'
    exact ha'
  -- the value depends on the marked points, the ends at `a` and `b`, and the sign
  have hcongr : ∀ (K K' : Set S) (x : DualNumber (ZMod 3)), K ∩ M = K' ∩ M →
      (∀ p ∈ M, E K p ↔ E K' p) →
      (-1 : DualNumber (ZMod 3)) ^ {p : S | IsCrossing M K p}.ncard =
        x * (-1) ^ {p : S | IsCrossing M K' p}.ncard → φ K = x * φ K' := by
    intro K K' x hM hE hs
    have hT : T K ↔ T K' := by
      change (K ∩ M = {a, b} ∧ E K a ∧ E K b) ↔ (K' ∩ M = {a, b} ∧ E K' a ∧ E K' b)
      rw [hM, hE a ha, hE b hb]
    by_cases h0 : K ∩ M = ∅
    · rw [hφ₀ K h0, hφ₀ K' (hM ▸ h0), hs]
    · by_cases hTK : T K
      · rw [hφ₁ K h0 hTK, hφ₁ K' (hM ▸ h0) (hT.1 hTK), hs, mul_assoc]
      · rw [hφ₂ K h0 hTK, hφ₂ K' (hM ▸ h0) (fun h => hTK (hT.2 h)), mul_zero]
  have key : ∃ F : SkeinAlgebra M →+* DualNumber (ZMod 3), ∀ K : Set S, IsCurveDiagram M K →
      F (SkeinAlgebra.mk M K) = φ K := by
    refine SkeinAlgebra.exists_lift (M := M) φ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · -- isotopy
      intro K K' hK hK' h
      have hcr := h.ncard_setOf_isCrossing
      have hint := h.inter_marked_eq
      have himg : ∀ K K' : Set S, AmbientIsotopic M K K' → ∀ p ∈ M, E K p → E K' p := by
        rintro K K' ⟨H, -, -, hfix, rfl⟩ p hp ⟨u, hu, hKu⟩
        have h1 := hKu.image (H 1)
        rw [hfix 1 p hp] at h1
        exact ⟨u, hu, h1⟩
      have := hcongr K K' 1 hint (fun p hp => ⟨himg K K' h p hp, himg K' K h.symm p hp⟩)
        (by rw [hcr, one_mul])
      rwa [one_mul] at this
    · -- crossing
      intro K K₁ K₂ p hK hK₁ hK₂ h
      obtain ⟨hi₁, hi₂⟩ := h.inter_marked
      obtain ⟨e₁, e₂⟩ := h.ncard_setOf_isCrossing hK
      have s₁ := hcongr K K₁ (-1) hi₁.symm
        (fun p hp => exists_congr fun u => and_congr_right fun _ =>
          (h.halfPlanarAt_iff hp (star {u})).1.symm) (by rw [e₁, pow_succ]; ring)
      have s₂ := hcongr K K₂ (-1) hi₂.symm
        (fun p hp => exists_congr fun u => and_congr_right fun _ =>
          (h.halfPlanarAt_iff hp (star {u})).2.symm) (by rw [e₂, pow_succ]; ring)
      linear_combination (-1 : DualNumber (ZMod 3)) * s₁ + (-1 : DualNumber (ZMod 3)) * s₂ +
        φ K * h3
    · -- a loop that bounds a disc without marked points
      intro K K' hK hK' h
      have hcr := h.setOf_isCrossing hK'.isCompact.isClosed
      obtain ⟨B, C, hD, rfl, hBK, hBM, -⟩ := h
      have hCB : C ⊆ B := hD.ssubset_and_isCompact.1.subset
      have hCM : C ∩ M = ∅ := Set.subset_empty_iff.1 (hBM ▸ Set.inter_subset_inter_left M hCB)
      have hunion : (K' ∪ C) ∩ M = K' ∩ M := by
        rw [Set.union_inter_distrib_right, hCM, Set.union_empty]
      have s := hcongr (K' ∪ C) K' 1 hunion
        (fun p hp => exists_congr fun u => and_congr_right fun _ =>
          halfPlanarAt_union_iff hD.isCompact_boundary.isClosed
            (fun hpC => Set.eq_empty_iff_forall_notMem.1 hCM p ⟨hpC, hp⟩) (star {u}))
        (by rw [hcr, one_mul])
      linear_combination s + φ K' * h3
    · -- a loop that bounds a disc with one marked point: the disc has none off its boundary
      intro K K' p _ _ h
      obtain ⟨B, C, hD, -, -, hBM, hpC⟩ := h
      have hp : p ∈ B ∩ M := hBM ▸ Set.mem_singleton p
      exact absurd (⟨Set.mem_singleton p, hbdry B C hD hp⟩ : p ∈ {p} ∩ C)
        (Set.eq_empty_iff_forall_notMem.1 hpC p)
    · -- a monogon: two strands end at its marked point
      intro K _ h
      obtain ⟨B, C, K', p, hD, hK'cl, rfl, hBK, hBM, hpC⟩ := h
      have hpM : p ∈ B ∩ M := hBM ▸ Set.mem_singleton p
      have hpK : p ∈ (K' ∪ C) ∩ M := ⟨Or.inr hpC, hpM.2⟩
      refine hφ₂ _ (Set.nonempty_iff_ne_empty.1 ⟨p, hpK⟩) fun hT => ?_
      have hpab : p = a ∨ p = b := by
        have := hpK
        rw [hT.1] at this
        exact this
      rcases hpab with rfl | rfl
      · obtain ⟨u, -, hu⟩ := hT.2.1
        exact hD.not_halfPlanarAt_ray hK'cl hBK hpC u hu
      · obtain ⟨u, -, hu⟩ := hT.2.2
        exact hD.not_halfPlanarAt_ray hK'cl hBK hpC u hu
    · -- transverse unions
      intro K₁ K₂ hK₁ hK₂ hK h
      have hunion : (K₁ ∪ K₂) ∩ M = K₁ ∩ M ∪ K₂ ∩ M := Set.union_inter_distrib_right _ _ _
      have hc₁ := hK₁.isCompact.isClosed
      have hc₂ := hK₂.isCompact.isClosed
      obtain ⟨heq, hdj₁, hdj₂⟩ := h.setOf_isCrossing_union hc₁ hc₂
      have hf₁ := hK₁.finite_setOf_isCrossing
      have hf₂ := hK₂.finite_setOf_isCrossing
      have hfin : ((K₁ ∩ K₂) \ M).Finite :=
        hK.finite_setOf_isCrossing.subset (heq ▸ Set.subset_union_right)
      have hsign : Even ((K₁ ∩ K₂) \ M).ncard →
          (-1 : DualNumber (ZMod 3)) ^ {p : S | IsCrossing M (K₁ ∪ K₂) p}.ncard =
            (-1) ^ {p : S | IsCrossing M K₁ p}.ncard *
              (-1) ^ {p : S | IsCrossing M K₂ p}.ncard := fun hev => by
        rw [heq, Set.ncard_union_eq hdj₂ (hf₁.union hf₂) hfin, Set.ncard_union_eq hdj₁ hf₁ hf₂,
          pow_add, hev.neg_one_pow, mul_one, pow_add]
      have heps : ∀ K : Set S, K ∩ M ≠ ∅ → ∃ x : DualNumber (ZMod 3), φ K = x * DualNumber.eps :=
        fun K h0 => by
          by_cases hT : T K
          · exact ⟨_, hφ₁ K h0 hT⟩
          · exact ⟨0, by rw [hφ₂ K h0 hT, zero_mul]⟩
      by_cases hKM₁ : K₁ ∩ M = ∅
      · have hdiff : (K₁ ∩ K₂) \ M = K₁ ∩ K₂ :=
          (Set.disjoint_left.2 fun p hp hpM =>
            Set.eq_empty_iff_forall_notMem.1 hKM₁ p ⟨hp.1, hpM⟩).sdiff_eq_left
        have s := hcongr (K₁ ∪ K₂) K₂ ((-1) ^ {p : S | IsCrossing M K₁ p}.ncard)
          (by rw [hunion, hKM₁, Set.empty_union])
          (fun p hp => exists_congr fun u => and_congr_right fun _ => by
            rw [Set.union_comm]
            exact halfPlanarAt_union_iff hc₁
              (fun hpK => Set.eq_empty_iff_forall_notMem.1 hKM₁ p ⟨hpK, hp⟩) (star {u}))
          (hsign (by rw [hdiff]; exact hpar K₁ K₂ hK₁ hK₂ h hKM₁))
        rw [s, hφ₀ K₁ hKM₁]
      · by_cases hKM₂ : K₂ ∩ M = ∅
        · have hdiff : (K₁ ∩ K₂) \ M = K₂ ∩ K₁ := by
            rw [Set.inter_comm]
            exact (Set.disjoint_left.2 fun p hp hpM =>
              Set.eq_empty_iff_forall_notMem.1 hKM₂ p ⟨hp.1, hpM⟩).sdiff_eq_left
          have s := hcongr (K₁ ∪ K₂) K₁ ((-1) ^ {p : S | IsCrossing M K₂ p}.ncard)
            (by rw [hunion, hKM₂, Set.union_empty])
            (fun p hp => exists_congr fun u => and_congr_right fun _ =>
              halfPlanarAt_union_iff hc₂
                (fun hpK => Set.eq_empty_iff_forall_notMem.1 hKM₂ p ⟨hpK, hp⟩) (star {u}))
            (by rw [hsign (by rw [hdiff]; exact hpar K₂ K₁ hK₂ hK₁ h.symm hKM₂), mul_comm])
          rw [s, hφ₀ K₂ hKM₂, mul_comm]
        · obtain ⟨x₁, hx₁⟩ := heps K₁ hKM₁
          obtain ⟨x₂, hx₂⟩ := heps K₂ hKM₂
          have hzero : φ K₁ * φ K₂ = 0 := by
            rw [hx₁, hx₂, mul_mul_mul_comm, DualNumber.eps_mul_eps, mul_zero]
          have hne : (K₁ ∪ K₂) ∩ M ≠ ∅ := by
            rw [hunion]
            exact fun h0 => hKM₁ (Set.union_empty_iff.1 h0).1
          rw [hzero]
          refine hφ₂ _ hne fun hT => ?_
          have hE : ∀ p ∈ (K₁ ∪ K₂) ∩ M, E (K₁ ∪ K₂) p := by
            intro p hp
            rw [hT.1] at hp
            rcases hp with rfl | rfl
            · exact hT.2.1
            · exact hT.2.2
          -- no marked point lies on both diagrams
          have hsep : ∀ p ∈ M, p ∈ K₁ → p ∈ K₂ → False := by
            intro p hpM hp₁ hp₂
            obtain ⟨u, -, hu⟩ := hE p ⟨Or.inl hp₁, hpM⟩
            exact h.not_halfPlanarAt_ray hK₁ hK₂ ⟨hp₁, hp₂⟩ hpM u hu
          obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hKM₁
          obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.2 hKM₂
          have hxy : ∀ z ∈ (K₁ ∪ K₂) ∩ M, z = x ∨ z = y := by
            have hxm : x ∈ ({a, b} : Set S) := hT.1 ▸ ⟨Or.inl hx.1, hx.2⟩
            have hym : y ∈ ({a, b} : Set S) := hT.1 ▸ ⟨Or.inr hy.1, hy.2⟩
            have hne : x ≠ y := fun hxy => hsep x hx.2 hx.1 (hxy ▸ hy.1)
            intro z hz
            rw [hT.1] at hz
            rcases hz with rfl | rfl
            · rcases hxm with rfl | rfl
              · exact Or.inl rfl
              · rcases hym with rfl | rfl
                · exact Or.inr rfl
                · exact absurd rfl hne
            · rcases hxm with rfl | rfl
              · rcases hym with rfl | rfl
                · exact absurd rfl hne
                · exact Or.inr rfl
              · exact Or.inl rfl
          have hK₁x : K₁ ∩ M = {x} := by
            refine Set.eq_singleton_iff_unique_mem.2 ⟨hx, fun z hz => ?_⟩
            rcases hxy z ⟨Or.inl hz.1, hz.2⟩ with rfl | rfl
            · rfl
            · exact (hsep z hz.2 hz.1 hy.1).elim
          obtain ⟨u, hu, hKu⟩ := hE x ⟨Or.inl hx.1, hx.2⟩
          exact hend K₁ x hK₁ hK₁x u hu
            ((halfPlanarAt_union_iff hc₂ (fun hx₂ => hsep x hx.2 hx.1 hx₂) (star {u})).1 hKu)
    · -- the empty diagram
      have hempty : {p : S | IsCrossing M (∅ : Set S) p} = ∅ :=
        Set.eq_empty_of_forall_notMem fun p hp => hp.1
      rw [hφ₀ ∅ (Set.empty_inter M), hempty, Set.ncard_empty, pow_zero]
  obtain ⟨F, hF⟩ := key
  exact ⟨F, fun K hK h0 => (hF K hK).trans (hφ₀ K h0),
    fun K hK hKM hEa hEb => (hF K hK).trans (hφ₁ K (hTne K ⟨hKM, hEa, hEb⟩) ⟨hKM, hEa, hEb⟩),
    fun K hK hne hne' => (hF K hK).trans (hφ₂ K hne.ne_empty fun hT => hne' hT.1)⟩

/-- On the closed unit disc with marked points on the unit circle, two of them `a ≠ b`, there is
a ring homomorphism `F` from the skein algebra to the dual numbers `(ZMod 3)[ε]`: with `c` the
number of crossings of the diagram `K`, the value of `F` on the class of `K` is `(-1) ^ c` if
`K` has no marked point, `(-1) ^ c * ε` if the marked points of `K` are `a` and `b` and a single
strand of `K` ends at each of them, and `0` if `K` has a marked point and its marked points are
not `a` and `b`. -/
theorem exists_ringHom_dualNumber_disc {M : Set (Metric.closedBall (0 : ℂ) 1)}
    (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1) {a b : Metric.closedBall (0 : ℂ) 1} (ha : a ∈ M) (hb : b ∈ M)
    (hab : a ≠ b) :
    ∃ F : SkeinAlgebra M →+* DualNumber (ZMod 3),
      (∀ K : Set (Metric.closedBall (0 : ℂ) 1), IsCurveDiagram M K → K ∩ M = ∅ →
        F (SkeinAlgebra.mk M K) =
          (-1) ^ {p : Metric.closedBall (0 : ℂ) 1 | IsCrossing M K p}.ncard) ∧
      (∀ K : Set (Metric.closedBall (0 : ℂ) 1), IsCurveDiagram M K → K ∩ M = {a, b} →
        (∃ u : ℂ, 0 < u.im ∧ HalfPlanarAt K a (star {u})) →
        (∃ u : ℂ, 0 < u.im ∧ HalfPlanarAt K b (star {u})) →
        F (SkeinAlgebra.mk M K) =
          (-1) ^ {p : Metric.closedBall (0 : ℂ) 1 | IsCrossing M K p}.ncard * DualNumber.eps) ∧
      ∀ K : Set (Metric.closedBall (0 : ℂ) 1), IsCurveDiagram M K → (K ∩ M).Nonempty →
        K ∩ M ≠ {a, b} → F (SkeinAlgebra.mk M K) = 0 :=
  exists_ringHom_dualNumber_of_even ha hb hab
    (fun _ _ hD x hx => by_contra fun hxC =>
      (hD.norm_lt_one_of_mem_diff ⟨hx.1, hxC⟩).ne (hM x hx.2))
    (fun _ _ h₁ h₂ h h₁M => even_ncard_inter_disc hM h₁ h₂ h h₁M)
    (fun _ _ hK hp _ hu => not_halfPlanarAt_ray_of_inter_eq_singleton hK hp hu)

/-- Arcs between marked points of the boundary are not in the span of the other diagrams.  On
the closed unit disc with marked points on the unit circle, let `K` be a diagram whose marked
points are `a ≠ b`, with a single strand of `K` ending at each of them.  Then the class of `K` in
the skein algebra is not an integer combination of classes of diagrams whose set of marked
points is not `{a, b}`; in particular it is not `0`, not an integer, and not the class of an arc
between two other marked points. -/
theorem mk_disc_arc_notMem_span {M : Set (Metric.closedBall (0 : ℂ) 1)}
    (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1) {a b : Metric.closedBall (0 : ℂ) 1} (ha : a ∈ M) (hb : b ∈ M)
    (hab : a ≠ b) {K : Set (Metric.closedBall (0 : ℂ) 1)} (hK : IsCurveDiagram M K)
    (hKM : K ∩ M = {a, b}) (hKa : ∃ u : ℂ, 0 < u.im ∧ HalfPlanarAt K a (star {u}))
    (hKb : ∃ u : ℂ, 0 < u.im ∧ HalfPlanarAt K b (star {u})) :
    SkeinAlgebra.mk M K ∉ Submodule.span ℤ
      (SkeinAlgebra.mk M '' {K' : Set (Metric.closedBall (0 : ℂ) 1) | K' ∩ M ≠ {a, b}}) := by
  obtain ⟨F, hF₀, hF₁, hF₂⟩ := exists_ringHom_dualNumber_disc hM ha hb hab
  have hspan : ∀ x ∈ Submodule.span ℤ
      (SkeinAlgebra.mk M '' {K' : Set (Metric.closedBall (0 : ℂ) 1) | K' ∩ M ≠ {a, b}}),
      (F x).snd = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨K', hK', rfl⟩ := hx
      by_cases hd : IsCurveDiagram M K'
      · by_cases h0 : K' ∩ M = ∅
        · rw [hF₀ K' hd h0]
          rcases neg_one_pow_eq_or (DualNumber (ZMod 3))
            {p : Metric.closedBall (0 : ℂ) 1 | IsCrossing M K' p}.ncard with h | h
          · rw [h]
            rfl
          · rw [h]
            rfl
        · rw [hF₂ K' hd (Set.nonempty_iff_ne_empty.2 h0) hK']
          rfl
      · rw [SkeinAlgebra.mk_of_not_isCurveDiagram hd, map_zero]
        rfl
    | zero => rw [map_zero]; rfl
    | add x y _ _ hx hy => rw [map_add, TrivSqZeroExt.snd_add, hx, hy, add_zero]
    | smul n x _ hx => rw [map_zsmul, TrivSqZeroExt.snd_smul, hx, smul_zero]
  intro hmem
  have h1 := hspan _ hmem
  rw [hF₁ K hK hKM hKa hKb] at h1
  rcases neg_one_pow_eq_or (DualNumber (ZMod 3))
    {p : Metric.closedBall (0 : ℂ) 1 | IsCrossing M K p}.ncard with h | h
  · rw [h, one_mul, DualNumber.snd_eps] at h1
    exact one_ne_zero h1
  · rw [h, neg_one_mul, TrivSqZeroExt.snd_neg, DualNumber.snd_eps] at h1
    exact absurd h1 (by decide)

/-- The square of an arc between two marked points of the boundary.  On the closed unit disc
with marked points on the unit circle, let `K` be a diagram whose marked points are `a ≠ b`,
with a single strand of `K` ending at each of them.  Then the square of the class of `K` in the
skein algebra is not the class of `K`. -/
theorem mk_disc_arc_sq_ne {M : Set (Metric.closedBall (0 : ℂ) 1)}
    (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1) {a b : Metric.closedBall (0 : ℂ) 1} (ha : a ∈ M) (hb : b ∈ M)
    (hab : a ≠ b) {K : Set (Metric.closedBall (0 : ℂ) 1)} (hK : IsCurveDiagram M K)
    (hKM : K ∩ M = {a, b}) (hKa : ∃ u : ℂ, 0 < u.im ∧ HalfPlanarAt K a (star {u}))
    (hKb : ∃ u : ℂ, 0 < u.im ∧ HalfPlanarAt K b (star {u})) :
    SkeinAlgebra.mk M K ^ 2 ≠ SkeinAlgebra.mk M K := by
  obtain ⟨F, -, hF₁, -⟩ := exists_ringHom_dualNumber_disc hM ha hb hab
  intro h
  have h1 := congrArg (fun x => (F x).snd) h
  simp only [map_pow] at h1
  rw [hF₁ K hK hKM hKa hKb, mul_pow, sq DualNumber.eps, DualNumber.eps_mul_eps, mul_zero] at h1
  rcases neg_one_pow_eq_or (DualNumber (ZMod 3))
    {p : Metric.closedBall (0 : ℂ) 1 | IsCrossing M K p}.ncard with h2 | h2
  · rw [h2, one_mul, DualNumber.snd_eps] at h1
    exact zero_ne_one h1
  · rw [h2, neg_one_mul, TrivSqZeroExt.snd_neg, DualNumber.snd_eps] at h1
    exact absurd h1 (by decide)

section disc

open Complex

variable {M : Set (Metric.closedBall (0 : ℂ) 1)}

/-- The diameter of the closed unit disc on the real axis, an arc from `1` to `-1`. -/
def discDiameter : Set (Metric.closedBall (0 : ℂ) 1) := {x | (x : ℂ).im = 0}

/-- The diameter of the closed unit disc on the imaginary axis, an arc from `i` to `-i`. -/
def discDiameterI : Set (Metric.closedBall (0 : ℂ) 1) := {x | (x : ℂ).re = 0}

/-- The circular arc through `1`, `i / 3` and `-1` in the closed unit disc: the part in the disc
of the circle with centre `-4 i / 3` and radius `5 / 3`. -/
def discArc : Set (Metric.closedBall (0 : ℂ) 1) :=
  {x | 3 * ((x : ℂ).re ^ 2 + (x : ℂ).im ^ 2) + 8 * (x : ℂ).im = 3}

/-- The broken line of the closed unit disc from the real sign `σ` through `σ / 2` and `τ i / 2`
to `τ i`. -/
def discBrokenLine (σ τ : ℝ) : Set (Metric.closedBall (0 : ℂ) 1) :=
  {x | (x : ℂ) ∈ segment ℝ (σ : ℂ) ((σ : ℂ) / 2) ∪ segment ℝ ((σ : ℂ) / 2) ((τ : ℂ) * I / 2) ∪
    segment ℝ ((τ : ℂ) * I / 2) ((τ : ℂ) * I)}

/-- A diameter of the closed unit disc between two marked points: if the marked points lie on the
unit circle and the two ends `p` and `-p` of the diameter are marked, the class of the diameter
in the skein algebra is not an integer combination of classes of diagrams whose set of marked
points is not `{p, -p}`. -/
theorem mk_disc_diameter_notMem_span (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1) {p : ℂ} (hp : ‖p‖ = 1)
    (hpM : ∀ x : Metric.closedBall (0 : ℂ) 1, (x : ℂ) = p ∨ (x : ℂ) = -p → x ∈ M) :
    SkeinAlgebra.mk M {x : Metric.closedBall (0 : ℂ) 1 | ∃ s : ℝ, (x : ℂ) = s * p} ∉
      Submodule.span ℤ (SkeinAlgebra.mk M '' {K' : Set (Metric.closedBall (0 : ℂ) 1) |
        K' ∩ M ≠ {x : Metric.closedBall (0 : ℂ) 1 | (x : ℂ) = p ∨ (x : ℂ) = -p}}) := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp
  have hdiam : ∀ x : Metric.closedBall (0 : ℂ) 1, (∃ s : ℝ, (x : ℂ) = s * p) →
      (x ∈ M ↔ (x : ℂ) = p ∨ (x : ℂ) = -p) := by
    rintro x ⟨s, hs⟩
    refine ⟨fun hxM => ?_, hpM x⟩
    have h1 : |s| = 1 := by rw [← norm_eq_abs_of_eq_mul hp hs, hM x hxM]
    rcases (abs_eq (zero_le_one' ℝ)).1 h1 with h | h
    · left
      rw [hs, h, Complex.ofReal_one, one_mul]
    · right
      rw [hs, h]
      push_cast
      ring
  have hmem : p ∈ Metric.closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hp.le
  have hmem' : -p ∈ Metric.closedBall (0 : ℂ) 1 :=
    mem_closedBall_zero_iff.2 (by rw [norm_neg]; exact hp.le)
  have hset : {x : Metric.closedBall (0 : ℂ) 1 | (x : ℂ) = p ∨ (x : ℂ) = -p} =
      {⟨p, hmem⟩, ⟨-p, hmem'⟩} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]
  have hKM : {x : Metric.closedBall (0 : ℂ) 1 | ∃ s : ℝ, (x : ℂ) = s * p} ∩ M =
      {⟨p, hmem⟩, ⟨-p, hmem'⟩} := by
    rw [← hset]
    ext x
    constructor
    · rintro ⟨hx, hxM⟩
      exact (hdiam x hx).1 hxM
    · intro hx
      refine ⟨?_, hpM x hx⟩
      rcases hx with h | h
      · exact ⟨1, by rw [h, Complex.ofReal_one, one_mul]⟩
      · exact ⟨-1, by rw [h]; push_cast; ring⟩
  rw [hset]
  refine mk_disc_arc_notMem_span hM (hpM _ (Or.inl rfl)) (hpM _ (Or.inr rfl)) (fun h => ?_)
    (isCurveDiagram_diameter hp hdiam) hKM ⟨I, by simp, halfPlanarAt_diameter hp rfl⟩
    ⟨I, by simp, ?_⟩
  · have h1 : p = -p := congrArg Subtype.val h
    have h2 : (2 : ℂ) * p = 0 := by linear_combination h1
    simp [hp0] at h2
  · rw [← diameter_neg]
    exact halfPlanarAt_diameter (by rw [norm_neg, hp]) rfl

/-- The two diameters of the closed unit disc on the axes, with marked points on the unit circle,
among them `1`, `i`, `-1` and `-i`: the class of the real diameter is not zero, and it is not an
integer combination of `1` and the class of the imaginary diameter; in particular the two
classes differ. -/
theorem mk_disc_diameters_ne (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1)
    (h4 : ∀ x : Metric.closedBall (0 : ℂ) 1,
      (x : ℂ) = 1 ∨ (x : ℂ) = I ∨ (x : ℂ) = -1 ∨ (x : ℂ) = -I → x ∈ M) :
    SkeinAlgebra.mk M discDiameter ≠ 0 ∧
      ∀ m n : ℤ, SkeinAlgebra.mk M discDiameter ≠ m + n * SkeinAlgebra.mk M discDiameterI := by
  unfold discDiameter discDiameterI
  have h1 : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  have hspan := mk_disc_diameter_notMem_span hM (p := 1) (by simp) fun x hx => h4 x (by tauto)
  rw [diameter_one] at hspan
  have hone : (⟨1, h1⟩ : Metric.closedBall (0 : ℂ) 1) ∈
      {x : Metric.closedBall (0 : ℂ) 1 | (x : ℂ) = 1 ∨ (x : ℂ) = -1} := Or.inl rfl
  have key : ∀ m n : ℤ, SkeinAlgebra.mk M {x : Metric.closedBall (0 : ℂ) 1 | (x : ℂ).im = 0} ≠
      m + n * SkeinAlgebra.mk M {x : Metric.closedBall (0 : ℂ) 1 | (x : ℂ).re = 0} := by
    intro m n h
    refine hspan ?_
    rw [h, ← zsmul_one m, ← mk_empty_eq_one M, ← zsmul_eq_mul]
    refine Submodule.add_mem _
      (Submodule.smul_mem _ m (Submodule.subset_span ⟨∅, fun h0 => ?_, rfl⟩))
      (Submodule.smul_mem _ n (Submodule.subset_span ⟨_, fun h0 => ?_, rfl⟩))
    · rw [Set.empty_inter] at h0
      exact Set.notMem_empty _ (h0 ▸ hone)
    · have h2 : (⟨1, h1⟩ : Metric.closedBall (0 : ℂ) 1) ∈
          {x : Metric.closedBall (0 : ℂ) 1 | (x : ℂ).re = 0} ∩ M := h0 ▸ hone
      exact one_ne_zero (α := ℝ) h2.1
  refine ⟨fun h => key 0 0 ?_, key⟩
  rw [h]
  simp

/-- The broken line of the closed unit disc from the real sign `σ` through `σ / 2` and `τ i / 2`
to `τ i`, an arc between two neighbouring ones of the marked points `1`, `i`, `-1`, `-i`: if all
marked points lie on the unit circle, its class in the skein algebra is not an integer
combination of classes of diagrams whose set of marked points is not `{σ, τ i}`. -/
theorem mk_disc_brokenLine_notMem_span (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1)
    (h4 : ∀ x : Metric.closedBall (0 : ℂ) 1,
      (x : ℂ) = 1 ∨ (x : ℂ) = I ∨ (x : ℂ) = -1 ∨ (x : ℂ) = -I → x ∈ M)
    {σ τ : ℝ} (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1) :
    SkeinAlgebra.mk M (discBrokenLine σ τ) ∉
      Submodule.span ℤ (SkeinAlgebra.mk M '' {K' : Set (Metric.closedBall (0 : ℂ) 1) |
        K' ∩ M ≠ {x : Metric.closedBall (0 : ℂ) 1 | (x : ℂ) = σ ∨ (x : ℂ) = τ * I}}) := by
  unfold discBrokenLine
  have hσ' : σ = 1 ∨ σ = -1 := sq_eq_one_iff.1 hσ
  have hτ' : τ = 1 ∨ τ = -1 := sq_eq_one_iff.1 hτ
  have hnσ : ‖(σ : ℂ)‖ = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    rcases hσ' with rfl | rfl <;> simp
  have hnτ : ‖(τ : ℂ) * I‖ = 1 := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    rcases hτ' with rfl | rfl <;> simp
  have hmσ : (σ : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hnσ.le
  have hmτ : (τ : ℂ) * I ∈ Metric.closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hnτ.le
  have haM : (⟨σ, hmσ⟩ : Metric.closedBall (0 : ℂ) 1) ∈ M := by
    refine h4 _ ?_
    rcases hσ' with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inr (Or.inl (by simp)))
  have hbM : (⟨(τ : ℂ) * I, hmτ⟩ : Metric.closedBall (0 : ℂ) 1) ∈ M := by
    refine h4 _ ?_
    rcases hτ' with rfl | rfl
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inr (Or.inr (Or.inr (by simp)))
  have hset : {x : Metric.closedBall (0 : ℂ) 1 | (x : ℂ) = σ ∨ (x : ℂ) = τ * I} =
      {⟨σ, hmσ⟩, ⟨(τ : ℂ) * I, hmτ⟩} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]
  have hsq : ∀ x : Metric.closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ = 1 →
      (x : ℂ).re ^ 2 + (x : ℂ).im ^ 2 = 1 := fun x hx => by
    have h := Complex.sq_norm (x : ℂ)
    rw [hx, Complex.normSq_apply] at h
    linarith
  have hle : ∀ x : Metric.closedBall (0 : ℂ) 1, (x : ℂ).re ^ 2 + (x : ℂ).im ^ 2 ≤ 1 := fun x => by
    have h := Complex.sq_norm (x : ℂ)
    rw [Complex.normSq_apply] at h
    have h1 : ‖(x : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
    nlinarith [norm_nonneg (x : ℂ)]
  have hσre : ∀ z : ℂ, (σ * z.re) ^ 2 = z.re ^ 2 := fun z => by rw [mul_pow, hσ, one_mul]
  have hτim : ∀ z : ℂ, (τ * z.im) ^ 2 = z.im ^ 2 := fun z => by rw [mul_pow, hτ, one_mul]
  have hKM : {x : Metric.closedBall (0 : ℂ) 1 | (x : ℂ) ∈
      segment ℝ (σ : ℂ) ((σ : ℂ) / 2) ∪ segment ℝ ((σ : ℂ) / 2) ((τ : ℂ) * I / 2) ∪
        segment ℝ ((τ : ℂ) * I / 2) ((τ : ℂ) * I)} ∩ M =
      {⟨σ, hmσ⟩, ⟨(τ : ℂ) * I, hmτ⟩} := by
    rw [← hset]
    ext x
    constructor
    · rintro ⟨hx, hxM⟩
      have hx' := (mem_brokenLine_iff hσ hτ).1 hx
      have h1 := hsq x (hM x hxM)
      have h2 := hσre (x : ℂ)
      have h3 := hτim (x : ℂ)
      rcases hx' with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
      · left
        have h5 : σ * (x : ℂ).re = 1 := by nlinarith
        have h6 : (x : ℂ).im = 0 := by
          rcases hτ' with rfl | rfl <;> linarith
        refine Complex.ext ?_ (by simpa using h6)
        rw [Complex.ofReal_re]
        linear_combination σ * h5 - (x : ℂ).re * hσ
      · nlinarith
      · right
        have h5 : τ * (x : ℂ).im = 1 := by nlinarith
        have h6 : (x : ℂ).re = 0 := by
          rcases hσ' with rfl | rfl <;> linarith
        refine Complex.ext (by simpa using h6) ?_
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
          Complex.I_re, mul_zero, add_zero]
        linear_combination τ * h5 - (x : ℂ).im * hτ
    · intro hx
      rw [hset] at hx
      rcases hx with rfl | rfl
      · refine ⟨(mem_brokenLine_iff hσ hτ).2 (Or.inl ?_), haM⟩
        simp only [Complex.ofReal_im, mul_zero, Complex.ofReal_re, true_and]
        rw [← sq, hσ]
        norm_num
      · refine ⟨(mem_brokenLine_iff hσ hτ).2 (Or.inr (Or.inr ?_)), hbM⟩
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
          Complex.I_im, mul_one, sub_self, Complex.mul_im, add_zero, true_and]
        rw [← sq, hτ]
        norm_num
  -- near its two ends the broken line is a diameter
  have hend₁ : HalfPlanarAt {x : Metric.closedBall (0 : ℂ) 1 | (x : ℂ) ∈
      segment ℝ (σ : ℂ) ((σ : ℂ) / 2) ∪ segment ℝ ((σ : ℂ) / 2) ((τ : ℂ) * I / 2) ∪
        segment ℝ ((τ : ℂ) * I / 2) ((τ : ℂ) * I)} ⟨σ, hmσ⟩ (star {I}) := by
    refine (halfPlanarAt_diameter hnσ (x := ⟨σ, hmσ⟩) rfl).of_inter_eq
      (U := {x : Metric.closedBall (0 : ℂ) 1 | 1 / 2 < σ * (x : ℂ).re})
      (isOpen_lt continuous_const (by fun_prop)) ?_ ?_
    · change 1 / 2 < σ * ((σ : ℂ)).re
      rw [Complex.ofReal_re, ← sq, hσ]
      norm_num
    · ext x
      constructor
      · rintro ⟨⟨t, ht⟩, hxU⟩
        have hxU' : 1 / 2 < σ * (x : ℂ).re := hxU
        have hre : (x : ℂ).re = t * σ := by rw [ht]; simp
        have him : (x : ℂ).im = 0 := by rw [ht]; simp
        refine ⟨(mem_brokenLine_iff hσ hτ).2 (Or.inl ⟨by rw [him, mul_zero], hxU'.le, ?_⟩), hxU⟩
        have h1 := hle x
        have h2 := hσre (x : ℂ)
        nlinarith
      · rintro ⟨hx, hxU⟩
        have hxU' : 1 / 2 < σ * (x : ℂ).re := hxU
        refine ⟨?_, hxU⟩
        rcases (mem_brokenLine_iff hσ hτ).1 hx with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
        · have h6 : (x : ℂ).im = 0 := by
            rcases hτ' with rfl | rfl <;> linarith
          refine ⟨σ * (x : ℂ).re, Complex.ext ?_ ?_⟩
          · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
            linear_combination (-(x : ℂ).re) * hσ
          · simp [h6]
        · linarith
        · linarith
  have hend₂ : HalfPlanarAt {x : Metric.closedBall (0 : ℂ) 1 | (x : ℂ) ∈
      segment ℝ (σ : ℂ) ((σ : ℂ) / 2) ∪ segment ℝ ((σ : ℂ) / 2) ((τ : ℂ) * I / 2) ∪
        segment ℝ ((τ : ℂ) * I / 2) ((τ : ℂ) * I)} ⟨(τ : ℂ) * I, hmτ⟩ (star {I}) := by
    refine (halfPlanarAt_diameter hnτ (x := ⟨(τ : ℂ) * I, hmτ⟩) rfl).of_inter_eq
      (U := {x : Metric.closedBall (0 : ℂ) 1 | 1 / 2 < τ * (x : ℂ).im})
      (isOpen_lt continuous_const (by fun_prop)) ?_ ?_
    · change 1 / 2 < τ * ((τ : ℂ) * I).im
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero]
      rw [← sq, hτ]
      norm_num
    · ext x
      constructor
      · rintro ⟨⟨t, ht⟩, hxU⟩
        have hxU' : 1 / 2 < τ * (x : ℂ).im := hxU
        have hre : (x : ℂ).re = 0 := by rw [ht]; simp
        refine ⟨(mem_brokenLine_iff hσ hτ).2 (Or.inr (Or.inr ⟨by rw [hre, mul_zero], hxU'.le, ?_⟩)),
          hxU⟩
        have h1 := hle x
        have h2 := hτim (x : ℂ)
        nlinarith
      · rintro ⟨hx, hxU⟩
        have hxU' : 1 / 2 < τ * (x : ℂ).im := hxU
        refine ⟨?_, hxU⟩
        rcases (mem_brokenLine_iff hσ hτ).1 hx with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
        · linarith
        · linarith
        · have h6 : (x : ℂ).re = 0 := by
            rcases hσ' with rfl | rfl <;> linarith
          refine ⟨τ * (x : ℂ).im, Complex.ext ?_ ?_⟩
          · simp [h6]
          · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
              Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, sub_zero]
            linear_combination (-(x : ℂ).im) * hτ
  rw [hset]
  refine mk_disc_arc_notMem_span hM haM hbM (fun h => ?_)
    (isIrreducible_disc_brokenLine hM h4 hσ hτ).1 hKM ⟨I, by simp, hend₁⟩ ⟨I, by simp, hend₂⟩
  have h1 : (σ : ℂ) = (τ : ℂ) * I := congrArg Subtype.val h
  have h2 := congrArg Complex.re h1
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im,
    Complex.I_im, mul_one, sub_self] at h2
  rw [h2] at hσ
  norm_num at hσ

/-- **The Ptolemy relation** in the closed unit disc with marked points on the unit circle,
among them `1`, `i`, `-1` and `-i`: the product of the classes of the two diameters on the axes
is the sum of two products of classes of broken lines that join neighbouring marked points,
`1` to `i` and `-1` to `-i` in the first product, `1` to `-i` and `-1` to `i` in the second. -/
theorem mk_disc_ptolemy (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1)
    (h4 : ∀ x : Metric.closedBall (0 : ℂ) 1,
      (x : ℂ) = 1 ∨ (x : ℂ) = I ∨ (x : ℂ) = -1 ∨ (x : ℂ) = -I → x ∈ M) :
    SkeinAlgebra.mk M discDiameter * SkeinAlgebra.mk M discDiameterI =
      SkeinAlgebra.mk M (discBrokenLine 1 1) * SkeinAlgebra.mk M (discBrokenLine (-1) (-1)) +
        SkeinAlgebra.mk M (discBrokenLine 1 (-1)) * SkeinAlgebra.mk M (discBrokenLine (-1) 1) := by
  have h := SkeinAlgebra.mk_disc_diameters_mul_eq hM h4
  simp only [discDiameter, discDiameterI, discBrokenLine, ofReal_one, ofReal_neg, one_mul,
    neg_mul]
  exact h

/-- The arcs of the Ptolemy relation are irreducible diagrams: in the closed unit disc with
marked points on the unit circle, among them `1`, `i`, `-1` and `-i`, the two diameters on the
axes and the four broken lines between neighbouring ones of these four points are
irreducible. -/
theorem isIrreducible_disc_arcs (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1)
    (h4 : ∀ x : Metric.closedBall (0 : ℂ) 1,
      (x : ℂ) = 1 ∨ (x : ℂ) = I ∨ (x : ℂ) = -1 ∨ (x : ℂ) = -I → x ∈ M) :
    IsIrreducible M discDiameter ∧ IsIrreducible M discDiameterI ∧
      ∀ σ τ : ℝ, σ ^ 2 = 1 → τ ^ 2 = 1 → IsIrreducible M (discBrokenLine σ τ) := by
  unfold discDiameter discDiameterI discBrokenLine
  have h4' : ∀ x : Metric.closedBall (0 : ℂ) 1, (x : ℂ) ∈ cross → ‖(x : ℂ)‖ = 1 → x ∈ M :=
    fun x hx hn => h4 x (eq_of_mem_cross_of_norm_eq_one hx hn)
  refine ⟨?_, ?_, fun σ τ hσ hτ => isIrreducible_disc_brokenLine hM h4 hσ hτ⟩
  · rw [← diameter_one]
    exact isIrreducible_diameter (by simp)
      (mem_marked_iff_of_mem_diameter hM h4' (by simp) (Or.inr (by simp)))
  · rw [← diameter_I]
    exact isIrreducible_diameter (by simp)
      (mem_marked_iff_of_mem_diameter hM h4' (by simp) (Or.inl (by simp)))

/-- Relation (P) never applies to a marked point of the boundary: in the closed unit disc with
marked points on the unit circle no loop bounds a disc that contains a marked point off the
loop. -/
theorem not_isLoopRemoval_disc_singleton (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1)
    (K K' : Set (Metric.closedBall (0 : ℂ) 1)) (p : Metric.closedBall (0 : ℂ) 1) :
    ¬ IsLoopRemoval M K K' {p} := by
  rintro ⟨B, C, hD, -, -, hBM, hpC⟩
  have hp : p ∈ B ∩ M := hBM ▸ Set.mem_singleton p
  have hpC' : p ∉ C := fun h => Set.eq_empty_iff_forall_notMem.1 hpC p ⟨Set.mem_singleton p, h⟩
  exact (hD.norm_lt_one_of_mem_diff ⟨hp.1, hpC'⟩).ne (hM p hp.2)

/-- A product at common marked points of the boundary.  In the closed unit disc with marked
points on the unit circle, among them `1` and `-1`, the circular arc through `1`, `i / 3` and
`-1` is an irreducible diagram that meets the real diameter only in the two marked points; their
union, a lens with two strands at each of the two marked points, is a curve diagram, and its
class is the product of the classes of the two arcs. -/
theorem mk_disc_lens (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1)
    (h1 : ∀ x : Metric.closedBall (0 : ℂ) 1, (x : ℂ) = 1 ∨ (x : ℂ) = -1 → x ∈ M) :
    IsIrreducible M discArc ∧ IsCurveDiagram M (discDiameter ∪ discArc) ∧
      discDiameter ∩ discArc =
        {x : Metric.closedBall (0 : ℂ) 1 | (x : ℂ) = 1 ∨ (x : ℂ) = -1} ∧
      SkeinAlgebra.mk M (discDiameter ∪ discArc) =
        SkeinAlgebra.mk M discDiameter * SkeinAlgebra.mk M discArc := by
  unfold discDiameter discArc
  have hd : IsCurveDiagram M {x : Metric.closedBall (0 : ℂ) 1 | (x : ℂ).im = 0} := by
    rw [← diameter_one]
    refine isCurveDiagram_diameter (by simp) fun x hx => ⟨fun hxM => ?_, h1 x⟩
    exact eq_one_or_eq_neg_one_of_im_eq_zero_of_norm_eq_one ((Set.ext_iff.1 diameter_one x).1 hx)
      (hM x hxM)
  refine ⟨isIrreducible_disc_circleArc hM h1, isCurveDiagram_disc_lens hM h1, ?_,
    SkeinAlgebra.mk_union_of_transverse hd
    (isCurveDiagram_disc_circleArc hM h1) (isCurveDiagram_disc_lens hM h1)
    (transverse_disc_lens h1)⟩
  ext x
  constructor
  · rintro ⟨h, h'⟩
    have h0 : (x : ℂ).im = 0 := h
    have h2 : 3 * ((x : ℂ).re ^ 2 + (x : ℂ).im ^ 2) + 8 * (x : ℂ).im = 3 := h'
    refine eq_one_or_eq_neg_one_of_mem_circleArc h2 ?_
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm,
      Complex.normSq_apply]
    rw [h0] at h2 ⊢
    linarith
  · rintro (h | h)
    · refine ⟨?_, ?_⟩
      · change (x : ℂ).im = 0
        rw [h, Complex.one_im]
      · change 3 * ((x : ℂ).re ^ 2 + (x : ℂ).im ^ 2) + 8 * (x : ℂ).im = 3
        rw [h]
        norm_num
    · refine ⟨?_, ?_⟩
      · change (x : ℂ).im = 0
        rw [h]
        simp
      · change 3 * ((x : ℂ).re ^ 2 + (x : ℂ).im ^ 2) + 8 * (x : ℂ).im = 3
        rw [h]
        norm_num

/-- Isotopy on a surface with boundary.  On the closed unit disc with marked points on the unit
circle, a homeomorphism of the disc that fixes every point of the unit circle does not change
the class of a subset: by the Alexander trick it is isotopic to the identity through
homeomorphisms that fix the unit circle. -/
theorem mk_disc_image_homeomorph (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1)
    (h : Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1)
    (hfix : ∀ x : Metric.closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ = 1 → h x = x)
    (K : Set (Metric.closedBall (0 : ℂ) 1)) :
    SkeinAlgebra.mk M (h '' K) = SkeinAlgebra.mk M K := by
  have hiso := ambientIsotopic_image_of_forall_norm_eq_one hM h hfix K
  by_cases hK : IsCurveDiagram M K
  · exact (SkeinAlgebra.mk_eq_of_ambientIsotopic hK (hiso.isCurveDiagram_iff.1 hK) hiso).symm
  · rw [SkeinAlgebra.mk_of_not_isCurveDiagram hK,
      SkeinAlgebra.mk_of_not_isCurveDiagram fun h' => hK (hiso.isCurveDiagram_iff.2 h')]

/-- Parallel arcs and the square of an arc.  In the closed unit disc with marked points on the
unit circle, among them `1` and `-1`, a shear of the disc that fixes the unit circle carries the
circular arc through `1`, `i / 3` and `-1` onto the real diameter, so that the two arcs have the
same class.  The lens between them is an irreducible diagram; its class is the square of the
class of the diameter, as the second bangle of an arc in the source, and it is not the class of
the diameter. -/
theorem mk_disc_lens_eq_sq (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1)
    (h1 : ∀ x : Metric.closedBall (0 : ℂ) 1, (x : ℂ) = 1 ∨ (x : ℂ) = -1 → x ∈ M) :
    SkeinAlgebra.mk M discArc = SkeinAlgebra.mk M discDiameter ∧
      IsIrreducible M (discDiameter ∪ discArc) ∧
      SkeinAlgebra.mk M (discDiameter ∪ discArc) = SkeinAlgebra.mk M discDiameter ^ 2 ∧
      SkeinAlgebra.mk M (discDiameter ∪ discArc) ≠ SkeinAlgebra.mk M discDiameter := by
  have hlens := (mk_disc_lens hM h1).2.2.2
  unfold discDiameter discArc at hlens ⊢
  have hone : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  have hneg : (-1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  -- the shear carries the circular arc onto the diameter
  have hA : SkeinAlgebra.mk M {x : Metric.closedBall (0 : ℂ) 1 |
      3 * ((x : ℂ).re ^ 2 + (x : ℂ).im ^ 2) + 8 * (x : ℂ).im = 3} =
      SkeinAlgebra.mk M {x : Metric.closedBall (0 : ℂ) 1 | (x : ℂ).im = 0} := by
    have h := mk_disc_image_homeomorph hM (discShear (-3 / 4))
      (fun x hx => discShear_apply_of_norm_eq_one _ hx) {x : Metric.closedBall (0 : ℂ) 1 |
        3 * ((x : ℂ).re ^ 2 + (x : ℂ).im ^ 2) + 8 * (x : ℂ).im = 3}
    rw [discShear_image_circleArc] at h
    exact h.symm
  have hsq : SkeinAlgebra.mk M ({x : Metric.closedBall (0 : ℂ) 1 | (x : ℂ).im = 0} ∪
      {x : Metric.closedBall (0 : ℂ) 1 |
        3 * ((x : ℂ).re ^ 2 + (x : ℂ).im ^ 2) + 8 * (x : ℂ).im = 3}) =
      SkeinAlgebra.mk M {x : Metric.closedBall (0 : ℂ) 1 | (x : ℂ).im = 0} ^ 2 := by
    rw [hlens, hA, sq]
  -- the marked points of the circular arc
  have hAM : {x : Metric.closedBall (0 : ℂ) 1 |
      3 * ((x : ℂ).re ^ 2 + (x : ℂ).im ^ 2) + 8 * (x : ℂ).im = 3} ∩ M =
      {⟨1, hone⟩, ⟨-1, hneg⟩} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]
    constructor
    · rintro ⟨hx, hxM⟩
      exact eq_one_or_eq_neg_one_of_mem_circleArc hx (hM x hxM)
    · intro hx
      refine ⟨?_, h1 x hx⟩
      change 3 * ((x : ℂ).re ^ 2 + (x : ℂ).im ^ 2) + 8 * (x : ℂ).im = 3
      rcases hx with h | h <;> rw [h] <;> norm_num
  refine ⟨hA, isIrreducible_disc_lens hM h1, hsq, ?_⟩
  rw [hsq, ← hA]
  refine mk_disc_arc_sq_ne hM (h1 _ (Or.inl rfl)) (h1 _ (Or.inr rfl)) (fun h => ?_)
    (isCurveDiagram_disc_circleArc hM h1) hAM
    ⟨((1 : ℝ) : ℂ) * 3 / 5 + 4 / 5 * I, by norm_num,
      halfPlanarAt_disc_circleArc (σ := 1) (by norm_num) (by rw [ofReal_one])⟩
    ⟨((-1 : ℝ) : ℂ) * 3 / 5 + 4 / 5 * I, by norm_num,
      halfPlanarAt_disc_circleArc (σ := -1) (by norm_num) (by rw [ofReal_neg, ofReal_one])⟩
  have h2 : (1 : ℂ) = -1 := congrArg Subtype.val h
  norm_num at h2

/-- In the group algebra of `ZMod 3` over `ZMod 2`, written on the functions on a one-point type,
the element `t + t²` is not an integer. -/
theorem single_one_add_single_two_ne_intCast (n : ℤ) :
    AddMonoidAlgebra.single (fun _ : Unit => (1 : ZMod 3)) (1 : ZMod 2) +
      AddMonoidAlgebra.single (fun _ : Unit => (2 : ZMod 3)) 1 ≠
      (n : AddMonoidAlgebra (ZMod 2) (Unit → ZMod 3)) := by
  have hg : (fun _ : Unit => (1 : ZMod 3)) ≠ 0 := fun h => absurd (congrFun h ()) (by decide)
  have hg2 : (fun _ : Unit => (2 : ZMod 3)) ≠ fun _ => 1 :=
    fun h => absurd (congrFun h ()) (by decide)
  have hcoeff : (AddMonoidAlgebra.single (fun _ : Unit => (1 : ZMod 3)) (1 : ZMod 2) +
      AddMonoidAlgebra.single (fun _ : Unit => (2 : ZMod 3)) 1).coeff (fun _ => 1) = 1 := by
    rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne' hg2, add_zero]
  have htwo : (2 : AddMonoidAlgebra (ZMod 2) (Unit → ZMod 3)) = 0 := by
    have h : ((2 : ℕ) : AddMonoidAlgebra (ZMod 2) (Unit → ZMod 3)) = 0 := by
      rw [AddMonoidAlgebra.natCast_def]
      have : ((2 : ℕ) : ZMod 2) = 0 := by decide
      rw [this]
      simp
    exact_mod_cast h
  intro h
  rw [h] at hcoeff
  rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [Int.cast_mul, Int.cast_ofNat, htwo, zero_mul] at hcoeff
    simp at hcoeff
  · rw [Int.cast_add, Int.cast_mul, Int.cast_ofNat, htwo, zero_mul, zero_add, Int.cast_one,
      AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne' hg.symm]
      at hcoeff
    exact zero_ne_one hcoeff

/-- A ring homomorphism that sees the strands at marked points of the boundary.  In the closed
unit disc with finitely many marked points on the unit circle, among them `1` and `-1`, counting
modulo `2` the numberings of the complement of a diagram, read at a point of the upper
half-circle, gives a ring homomorphism from the skein algebra to the group algebra of `ZMod 3`
over `ZMod 2` that maps the class of the real diameter, the class of the circular arc through
`1`, `i / 3` and `-1`, and the class of the lens between them to `t + t²`. -/
theorem exists_ringHom_numbering_disc_lens (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1) (hMf : M.Finite)
    (h1 : ∀ x : Metric.closedBall (0 : ℂ) 1, (x : ℂ) = 1 ∨ (x : ℂ) = -1 → x ∈ M) :
    ∃ Φ : SkeinAlgebra M →+* AddMonoidAlgebra (ZMod 2) (Unit → ZMod 3),
      Φ (SkeinAlgebra.mk M discDiameter) =
          AddMonoidAlgebra.single (fun _ => 1) 1 + AddMonoidAlgebra.single (fun _ => 2) 1 ∧
        Φ (SkeinAlgebra.mk M discArc) =
          AddMonoidAlgebra.single (fun _ => 1) 1 + AddMonoidAlgebra.single (fun _ => 2) 1 ∧
        Φ (SkeinAlgebra.mk M (discDiameter ∪ discArc)) =
          AddMonoidAlgebra.single (fun _ => 1) 1 + AddMonoidAlgebra.single (fun _ => 2) 1 := by
  obtain ⟨b, x, ⟨hb, hbM, hbi⟩, hx, hxM, hxi⟩ := exists_unmarked_disc_half_circles hMf
  exact SkeinAlgebra.exists_ringHom_disc_lens hM h1 hb hbM hbi hx hxM hxi

/-- Bangles of an arc between marked points of the boundary.  In the closed unit disc with
finitely many marked points on the unit circle, among them `1` and `-1`, no positive power of the
class of the real diameter is an integer of the skein algebra; in particular no power of it is
`0`. -/
theorem mk_disc_diameter_pow_ne_intCast (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1) (hMf : M.Finite)
    (h1 : ∀ x : Metric.closedBall (0 : ℂ) 1, (x : ℂ) = 1 ∨ (x : ℂ) = -1 → x ∈ M)
    {k : ℕ} (hk : k ≠ 0) (n : ℤ) : SkeinAlgebra.mk M discDiameter ^ k ≠ n := by
  obtain ⟨Φ, hΦ, -, -⟩ := exists_ringHom_numbering_disc_lens hM hMf h1
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  intro h
  have h' := congrArg Φ h
  rw [map_pow, hΦ, IsIdempotentElem.pow_succ_eq j single_one_add_single_two_mul_self,
    map_intCast] at h'
  exact single_one_add_single_two_ne_intCast n h'

/-- The product at common marked points of the boundary does not kill the lens.  In the closed
unit disc with finitely many marked points on the unit circle, among them `1` and `-1`, the
class of the lens between the real diameter and the circular arc through `1`, `i / 3` and `-1`,
an irreducible diagram with two strands at each of its two marked points, is not an integer of
the skein algebra; in particular it is not `0`. -/
theorem mk_disc_lens_ne_intCast (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1) (hMf : M.Finite)
    (h1 : ∀ x : Metric.closedBall (0 : ℂ) 1, (x : ℂ) = 1 ∨ (x : ℂ) = -1 → x ∈ M) (n : ℤ) :
    SkeinAlgebra.mk M (discDiameter ∪ discArc) ≠ n := by
  rw [(mk_disc_lens_eq_sq hM h1).2.2.1]
  exact mk_disc_diameter_pow_ne_intCast hM hMf h1 two_ne_zero n

/-- Parallel arcs between marked points of the boundary stay independent.  In the closed unit
disc with finitely many marked points on the unit circle, among them `1` and `-1`, no power of
the class of the real diameter is an integer combination of its other powers: the product at
the common marked points `1` and `-1` makes the class of `n` parallel arcs from `1` to `-1`
neither `0` nor a combination of the classes of other numbers of such arcs. -/
theorem mk_disc_diameter_pow_notMem_span (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1) (hMf : M.Finite)
    (h1 : ∀ x : Metric.closedBall (0 : ℂ) 1, (x : ℂ) = 1 ∨ (x : ℂ) = -1 → x ∈ M) (n : ℕ) :
    SkeinAlgebra.mk M discDiameter ^ n ∉
      Submodule.span ℤ ((fun m : ℕ => SkeinAlgebra.mk M discDiameter ^ m) '' {m | m ≠ n}) :=
  SkeinAlgebra.mk_disc_diameter_pow_notMem_span hMf hM h1 n

/-- The lens is not a combination of fewer arcs.  In the closed unit disc with finitely many
marked points on the unit circle, among them `1` and `-1`, the class of the lens between the
real diameter and the circular arc through `1`, `i / 3` and `-1` is not an integer combination
of `1` and the class of the real diameter. -/
theorem mk_disc_lens_notMem_span (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1) (hMf : M.Finite)
    (h1 : ∀ x : Metric.closedBall (0 : ℂ) 1, (x : ℂ) = 1 ∨ (x : ℂ) = -1 → x ∈ M) :
    SkeinAlgebra.mk M (discDiameter ∪ discArc) ∉
      Submodule.span ℤ {1, SkeinAlgebra.mk M discDiameter} := by
  rw [(mk_disc_lens_eq_sq hM h1).2.2.1]
  refine fun h => mk_disc_diameter_pow_notMem_span hM hMf h1 2 (Submodule.span_mono ?_ h)
  rintro _ (rfl | rfl)
  · exact ⟨0, by simp, pow_zero _⟩
  · exact ⟨1, by simp, pow_one _⟩

end disc

end MarkedSurface

namespace MarkedSurface

section basis

open scoped Manifold ContDiff

/-- The irreducible diagrams form a basis of the skein algebra (Proposition 3.8 of the source),
in particular when marked points lie on the boundary.  Let `S` be a compact surface, possibly
with boundary, and `M` a finite set of marked points, in the interior or on the boundary, such
that no connected component of `S` is a sphere with exactly one marked point.  Then the classes
of the irreducible diagrams are linearly independent over `ℤ`, they span the skein algebra, and
two irreducible diagrams have the same class exactly when they are ambient isotopic: the
relations, the product of transverse diagrams at common marked points of the boundary included,
identify no two irreducible diagrams that are not isotopic. -/
theorem irreducible_basis_test
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}
    (hE : Module.finrank ℝ E = 2) (hM : M.Finite)
    (hS : ∀ x : S,
      Nonempty (connectedComponent x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        (connectedComponent x ∩ M).ncard ≠ 1) :
    LinearIndepOn ℤ id (SkeinAlgebra.mk M '' {K | IsIrreducible M K}) ∧
      Submodule.span ℤ (SkeinAlgebra.mk M '' {K | IsIrreducible M K}) = ⊤ ∧
      ∀ K K' : Set S, IsIrreducible M K → IsIrreducible M K' →
        (SkeinAlgebra.mk M K = SkeinAlgebra.mk M K' ↔ AmbientIsotopic M K K') :=
  irreducible_basis (I := I) ⟨hE, hM⟩ hS

/-- The basis of irreducible diagrams on a disc whose marked points all lie on the boundary:
on the closed square `[0, 1] × [0, 1]` with its four corners marked, the classes of the
irreducible diagrams are linearly independent over `ℤ` and span the skein algebra, and two
irreducible diagrams have the same class exactly when they are ambient isotopic. -/
theorem irreducible_basis_square_corners {M : Set (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)}
    (hM : M = ({⊥, ⊤} : Set (Set.Icc (0 : ℝ) 1)) ×ˢ ({⊥, ⊤} : Set (Set.Icc (0 : ℝ) 1))) :
    LinearIndepOn ℤ id (SkeinAlgebra.mk M '' {K | IsIrreducible M K}) ∧
      Submodule.span ℤ (SkeinAlgebra.mk M '' {K | IsIrreducible M K}) = ⊤ ∧
      ∀ K K' : Set (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1),
        IsIrreducible M K → IsIrreducible M K' →
        (SkeinAlgebra.mk M K = SkeinAlgebra.mk M K' ↔ AmbientIsotopic M K K') := by
  subst hM
  refine irreducible_basis_test (I := (𝓡∂ 1).prod (𝓡∂ 1))
    (by rw [Module.finrank_prod, finrank_euclideanSpace_fin])
    ((Set.toFinite _).prod (Set.toFinite _)) fun x _ h => ?_
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 h
  rw [PreconnectedSpace.connectedComponent_eq_univ, Set.univ_inter] at ha
  have h0 : ((⊥, ⊥) : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) ∈
      ({⊥, ⊤} : Set (Set.Icc (0 : ℝ) 1)) ×ˢ ({⊥, ⊤} : Set (Set.Icc (0 : ℝ) 1)) := by simp
  have h1 : ((⊤, ⊤) : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) ∈
      ({⊥, ⊤} : Set (Set.Icc (0 : ℝ) 1)) ×ˢ ({⊥, ⊤} : Set (Set.Icc (0 : ℝ) 1)) := by simp
  rw [ha, Set.mem_singleton_iff] at h0 h1
  have h2 := congrArg (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 => (p.1 : ℝ))
    (h0.trans h1.symm)
  norm_num [Set.Icc.coe_bot, Set.Icc.coe_top] at h2

end basis

/-! ### The product adds no relation -/

section product

open Finsupp
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [T2Space S]
  [SecondCountableTopology S] [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}

include I

/-- **The product adds no relation.**  On a surface with finitely many marked points an integer
combination of curve diagrams is zero in the skein algebra exactly when it is a combination of the
relations between diagrams alone: the differences of ambient isotopic diagrams, and the differences
of the two sides of the reductions (C), (U), (P), (M). -/
theorem linearCombination_mk_eq_zero_iff (hE : Module.finrank ℝ E = 2) (hM : M.Finite)
    (z : Diagram M →₀ ℤ) :
    linearCombination ℤ (fun K : Diagram M => SkeinAlgebra.mk M K) z = 0 ↔
      z ∈ Submodule.span ℤ
        ({f | ∃ K K' : Diagram M, AmbientIsotopic M K K' ∧ f = single K 1 - single K' 1} ∪
          {f | ∃ (K K₁ K₂ : Diagram M) (p : S), IsResolution M K p K₁ K₂ ∧
            f = single K 1 - single K₁ 1 - single K₂ 1} ∪
          {f | ∃ K K' : Diagram M, IsLoopRemoval M K K' ∅ ∧ f = single K 1 + single K' 2} ∪
          {f | ∃ (K K' : Diagram M) (p : S), IsLoopRemoval M K K' {p} ∧
            f = single K 1 - single K' 2} ∪
          {f | ∃ K : Diagram M, HasMonogon M K ∧ f = single K 1}) :=
  SkeinAlgebra.linearCombination_eq_zero_iff (I := I) ⟨hE, hM⟩ z

/-- **Union of curves induces a product** (Proposition 3.4 of the source).  On a surface with
finitely many marked points let `DiagramModule M` be the quotient of the free abelian group on the
curve diagrams by ambient isotopy and the reductions (C), (U), (P), (M).  There is exactly one
bilinear product on it for which the product of two transverse diagrams is their union.  It is
commutative and associative, with the empty diagram as its unit, and the skein algebra is this
ring. -/
theorem exists_product_diagrams (hE : Module.finrank ℝ E = 2) (hM : M.Finite) :
    ∃ μ : DiagramModule M →ₗ[ℤ] DiagramModule M →ₗ[ℤ] DiagramModule M,
      (∀ ν : DiagramModule M →ₗ[ℤ] DiagramModule M →ₗ[ℤ] DiagramModule M,
        (∀ K L J : Diagram M, Transverse M K L → (J : Set S) = (K : Set S) ∪ L →
          ν (DiagramModule.mk K) (DiagramModule.mk L) = DiagramModule.mk J) ↔ ν = μ) ∧
      (∀ x y, μ x y = μ y x) ∧ (∀ x y z, μ (μ x y) z = μ x (μ y z)) ∧
      (∀ x, μ (DiagramModule.mk ⟨∅, isCurveDiagram_empty M⟩) x = x) ∧
      ∃ e : DiagramModule M ≃ₗ[ℤ] SkeinAlgebra M,
        (∀ K, e (DiagramModule.mk K) = SkeinAlgebra.mk M K) ∧ ∀ x y, e (μ x y) = e x * e y :=
  DiagramModule.exists_mul (I := I) ⟨hE, hM⟩

end product

end MarkedSurface
