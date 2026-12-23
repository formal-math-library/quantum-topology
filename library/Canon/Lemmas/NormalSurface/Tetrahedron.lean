/-
Flat discs in a simplex: parametrised discs, flat sections, the tetrahedron as a triangulation.
-/
import Canon.Lemmas.Topology.DiscCone
import Canon.Lemmas.Topology.BallGluing
import Canon.Lemmas.Topology.SimplexBall
import Canon.Lemmas.TopManifold.Boundary
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Canon.Triangulation.Basic
import Canon.Lemmas.Triangulation.Realization
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Canon.Lemmas.NormalSurface.FacetComplex
import Mathlib.Tactic
import Mathlib.Topology.Connected.Clopen

/-!
# Flat discs in a tetrahedron

Support for the tests of normal surface theory.

* Discs parametrised by the standard triangle or the unit square
  (`NormalSurface.isProperDiscRel_range_of_stdSimplex`,
  `NormalSurface.isProperDiscRel_range_of_square`).
* Flat sections `NormalSurface.flatSection s c` of a simplex by a hyperplane through the origin,
  the edges and vertices that they meet, and their transport to a triangulated space.
* `TriangulationB.ofComplex K`: the realisation of a simplicial complex, triangulated by itself;
  the boundary of the standard simplex as a topological manifold
  (`TopManifold.boundary_stdSimplex`, `NormalSurface.boundary_realization_top`); level sets of
  the barycentric coordinates in the full simplex on four vertices, as properly embedded discs.
* A curved disc: `NormalSurface.sqNormalize`, a homeomorphism of the simplex onto itself that
  preserves the faces, and the image `√(y 0) = √(y 1) + √(y 2) + √(y 3)` of a flat triangle of the
  tetrahedron (`NormalSurface.image_sqNormalize_flatSection`), which lies in no plane
  (`NormalSurface.eq_zero_of_forall_sqrt`).
* Two tetrahedra with a common face: the boundary of their union
  (`NormalSurface.boundary_realization_twoTetrahedra`) and the link of a vertex of the common face
  as a properly embedded disc (`NormalSurface.isProperDiscRel_vertexLink`).
* `NormalSurface.setOf_connectedComponentIn_eq_singleton`,
  `NormalSurface.connectedComponentIn_sUnion_eq`: the connected components of a connected set,
  and of a finite disjoint union of closed connected sets.
-/

section DiscParam

/-!
## Discs parametrised by a triangle or a square

The standard triangle `stdSimplex ℝ (Fin 3)` and the unit square of the plane are closed discs;
their boundary circles are the points with a vanishing coordinate, respectively the points with a
real or imaginary part in `{0, 1}`.  So the image of an injective continuous map from one of them
into a Hausdorff space with a marked subset `B` is a properly embedded disc as soon as the points
sent into `B` are exactly those boundary points.
-/

open Set Metric Topology

namespace NormalSurface

/-- The image of an injective continuous map defined on a space that is identified with the closed
unit disc is a properly embedded disc, when the points sent into the marked set are exactly those
corresponding to the unit circle. -/
theorem isProperDiscRel_range {D Y : Type*} [TopologicalSpace D] [TopologicalSpace Y] [T2Space Y]
    (e : D ≃ₜ closedBall (0 : ℂ) 1) {g : D → Y} (hg : Continuous g) (hinj : Function.Injective g)
    {B : Set Y} (hB : ∀ d, g d ∈ B ↔ ‖(e d : ℂ)‖ = 1) : Manifold3.IsProperDiscRel B (range g) := by
  have hc : Continuous (g ∘ e.symm) := hg.comp e.symm.continuous
  have hi : Function.Injective (g ∘ e.symm) := hinj.comp e.symm.injective
  refine ⟨g ∘ e.symm, (hc.isClosedEmbedding hi).isEmbedding, ?_, ?_⟩
  · rw [range_comp, e.symm.surjective.range_eq, image_univ]
  · ext z
    have h := hB (e.symm z)
    rw [e.apply_symm_apply] at h
    exact h

/-- The standard triangle is a closed disc whose boundary circle is the set of the points with a
vanishing coordinate. -/
theorem exists_homeomorph_stdSimplex_closedBall :
    ∃ e : stdSimplex ℝ (Fin 3) ≃ₜ closedBall (0 : ℂ) 1,
      ∀ y : stdSimplex ℝ (Fin 3), ‖(e y : ℂ)‖ = 1 ↔ ∃ j, y.1 j = 0 := by
  obtain ⟨φ, hc, hi, hr, hb⟩ := SimplexBall.exists_map_closedBall 2
  have hcpt : CompactSpace (stdSimplex ℝ (Fin 3)) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ _)
  set L := Complex.orthonormalBasisOneI.repr.symm with hL
  have hc' : Continuous (fun x => L (φ x)) := L.continuous.comp hc
  have hi' : Function.Injective (fun x => L (φ x)) := L.injective.comp hi
  have hr' : range (fun x => L (φ x)) = closedBall (0 : ℂ) 1 := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      have hx : φ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := hr ▸ mem_range_self x
      rw [mem_closedBall_zero_iff] at hx ⊢
      rwa [L.norm_map]
    · intro hz
      have hz' : L.symm z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        rw [mem_closedBall_zero_iff] at hz ⊢
        rwa [L.symm.norm_map]
      rw [← hr] at hz'
      obtain ⟨x, hx⟩ := hz'
      exact ⟨x, by simp only [hx, LinearIsometryEquiv.apply_symm_apply]⟩
  have he : IsEmbedding (fun x => L (φ x)) := (hc'.isClosedEmbedding hi').isEmbedding
  refine ⟨he.toHomeomorph.trans (Homeomorph.setCongr hr'), fun y => ?_⟩
  rw [← hb y, ← L.norm_map (φ y)]
  rfl

/-- The image of an injective continuous map from the standard triangle is a properly embedded
disc, when the points sent into the marked set are exactly those with a vanishing coordinate. -/
theorem isProperDiscRel_range_of_stdSimplex {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {g : stdSimplex ℝ (Fin 3) → Y} (hg : Continuous g) (hinj : Function.Injective g)
    {B : Set Y} (hB : ∀ y : stdSimplex ℝ (Fin 3), g y ∈ B ↔ ∃ j, y.1 j = 0) :
    Manifold3.IsProperDiscRel B (range g) := by
  obtain ⟨e, he⟩ := exists_homeomorph_stdSimplex_closedBall
  exact isProperDiscRel_range e hg hinj fun d => (hB d).trans (he d).symm

/-- The unit square of the plane is a closed disc whose boundary circle is the set of the points
with real or imaginary part `0` or `1`. -/
theorem exists_homeomorph_square_closedBall :
    ∃ e : ↥(Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) ≃ₜ closedBall (0 : ℂ) 1,
      ∀ z : ↥(Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1), ‖(e z : ℂ)‖ = 1 ↔
        ((z : ℂ).re = 0 ∨ (z : ℂ).re = 1 ∨ (z : ℂ).im = 0 ∨ (z : ℂ).im = 1) := by
  have hconv : Convex ℝ (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) := by
    intro z hz w hw a b ha hb hab
    have h1 := convex_Icc (0 : ℝ) 1 hz.1 hw.1 ha hb hab
    have h2 := convex_Icc (0 : ℝ) 1 hz.2 hw.2 ha hb hab
    refine ⟨?_, ?_⟩
    · simpa using h1
    · simpa using h2
  have hint : (interior (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1)).Nonempty := by
    rw [Complex.interior_reProdIm, interior_Icc]
    exact ⟨⟨1 / 2, 1 / 2⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨e, he⟩ := Convex.exists_homeomorph_of_finrank_eq rfl hconv
    (isCompact_Icc.reProdIm isCompact_Icc) hint
    (convex_closedBall (0 : ℂ) 1) (isCompact_closedBall 0 1)
    (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)
  refine ⟨e, fun z => ?_⟩
  have hz := z.2
  rw [← mem_sphere_zero_iff_norm, ← frontier_closedBall (0 : ℂ) one_ne_zero, ← he,
    Complex.frontier_reProdIm, closure_Icc, frontier_Icc zero_le_one]
  constructor
  · rintro (h | h)
    · rcases h.2 with h0 | h1
      · exact Or.inr (Or.inr (Or.inl h0))
      · exact Or.inr (Or.inr (Or.inr h1))
    · rcases h.1 with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
  · rintro (h | h | h | h)
    · exact Or.inr ⟨Or.inl h, hz.2⟩
    · exact Or.inr ⟨Or.inr h, hz.2⟩
    · exact Or.inl ⟨hz.1, Or.inl h⟩
    · exact Or.inl ⟨hz.1, Or.inr h⟩

/-- The image of an injective continuous map from the unit square is a properly embedded disc,
when the points sent into the marked set are exactly those on the four sides of the square. -/
theorem isProperDiscRel_range_of_square {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {g : ↥(Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) → Y} (hg : Continuous g)
    (hinj : Function.Injective g) {B : Set Y}
    (hB : ∀ z : ↥(Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1), g z ∈ B ↔
      ((z : ℂ).re = 0 ∨ (z : ℂ).re = 1 ∨ (z : ℂ).im = 0 ∨ (z : ℂ).im = 1)) :
    Manifold3.IsProperDiscRel B (range g) := by
  obtain ⟨e, he⟩ := exists_homeomorph_square_closedBall
  exact isProperDiscRel_range e hg hinj fun d => (hB d).trans (he d).symm

/-- A properly embedded disc is connected. -/
theorem isConnected_of_isProperDiscRel {X : Type*} [TopologicalSpace X] {B D : Set X}
    (h : Manifold3.IsProperDiscRel B D) : IsConnected D := by
  obtain ⟨f, hf, rfl, -⟩ := h
  have : ConnectedSpace ↥(Metric.closedBall (0 : ℂ) 1) :=
    Subtype.connectedSpace ((convex_closedBall (0 : ℂ) 1).isConnected
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
  exact isConnected_range hf.continuous

end NormalSurface

end DiscParam

section Section

/-!
## Flat sections of a simplex

For a vertex set `s` and coefficients `c`, the flat section `NormalSurface.flatSection s c` is the
set of the points `x` of the closed face spanned by `s` with `∑ c i * x i = 0`.  If `c` does not
vanish on `s`, this is a flat polygon that separates the vertices of `s` where `c` is negative
from those where `c` is positive: it avoids the vertices, and it meets the edge spanned by two
vertices exactly when `c` changes sign between them.

The same holds for the image of a flat section under a map `φ` that is injective on the closed
face spanned by `s` and maps the closed face spanned by every subset of `s` onto itself.  These
images are the elementary discs of normal surface theory.  Such an image separates the faces on
which `c` is negative from those on which it is positive
(`NormalSurface.inter_image_flatSection_nonempty`).
-/

open AbstractSimplicialComplex

namespace NormalSurface

variable {ι : Type*} [Fintype ι]

/-- The flat section of the closed face spanned by `s` by the hyperplane `∑ c i * x i = 0`. -/
def flatSection (s : Finset ι) (c : ι → ℝ) : Set (ι → ℝ) :=
  {x | x ∈ closedFace s ∧ ∑ i, c i * x i = 0}

/-- A flat section is convex. -/
theorem convex_flatSection (s : Finset ι) (c : ι → ℝ) : Convex ℝ (flatSection s c) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_closedFace s hx.1 hy.1 ha hb hab, ?_⟩
  have h : ∑ i, c i * (a • x + b • y) i = a * ∑ i, c i * x i + b * ∑ i, c i * y i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h, hx.2, hy.2]
  ring

/-- A flat section is compact. -/
theorem isCompact_flatSection (s : Finset ι) (c : ι → ℝ) : IsCompact (flatSection s c) := by
  have h : flatSection s c = closedFace s ∩ {x | ∑ i, c i * x i = 0} := rfl
  rw [h]
  exact (isCompact_closedFace s).inter_right (isClosed_eq
    (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)) continuous_const)

/-- On the closed face spanned by two vertices the linear form has only two terms. -/
theorem sum_mul_eq_of_mem_closedFace_pair [DecidableEq ι] {u v : ι} (huv : u ≠ v) (c : ι → ℝ)
    {x : ι → ℝ} (hx : x ∈ closedFace ({u, v} : Finset ι)) :
    ∑ i, c i * x i = c u * x u + c v * x v ∧ x u + x v = 1 := by
  have h0 : ∀ i, i ∉ ({u, v} : Finset ι) → x i = 0 := hx.2
  have hsub : ∀ f : ι → ℝ, (∀ i, i ∉ ({u, v} : Finset ι) → f i = 0) →
      ∑ i, f i = f u + f v := by
    intro f hf
    rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset ι)) fun i _ hi => hf i hi,
      Finset.sum_pair huv]
  refine ⟨hsub (fun i => c i * x i) fun i hi => by simp [h0 i hi], ?_⟩
  rw [← hsub x h0]
  exact hx.1.2

/-- A flat section meets the edge spanned by two vertices at which the coefficients do not vanish
exactly when the coefficients have opposite signs there. -/
theorem flatSection_pair_nonempty_iff [DecidableEq ι] {u v : ι} (huv : u ≠ v) {c : ι → ℝ}
    (hu : c u ≠ 0) (hv : c v ≠ 0) :
    (flatSection ({u, v} : Finset ι) c).Nonempty ↔ c u * c v < 0 := by
  constructor
  · rintro ⟨x, hx, hsum⟩
    obtain ⟨h1, h2⟩ := sum_mul_eq_of_mem_closedFace_pair huv c hx
    rw [h1] at hsum
    have hxu := hx.1.1 u
    have hxv := hx.1.1 v
    by_contra hcon
    push Not at hcon
    -- both terms of the vanishing sum have the same sign, so both vanish
    have key : c u * x u = 0 ∧ c v * x v = 0 := by
      rcases lt_or_gt_of_ne hu with hu' | hu'
      · have hv' : c v < 0 := by
          rcases lt_or_gt_of_ne hv with h | h
          · exact h
          · nlinarith
        have h3 := mul_nonpos_of_nonpos_of_nonneg hu'.le hxu
        have h4 := mul_nonpos_of_nonpos_of_nonneg hv'.le hxv
        exact ⟨by linarith, by linarith⟩
      · have hv' : 0 < c v := by
          rcases lt_or_gt_of_ne hv with h | h
          · nlinarith
          · exact h
        have h3 := mul_nonneg hu'.le hxu
        have h4 := mul_nonneg hv'.le hxv
        exact ⟨by linarith, by linarith⟩
    have h5 : x u = 0 := (mul_eq_zero.mp key.1).resolve_left hu
    have h6 : x v = 0 := (mul_eq_zero.mp key.2).resolve_left hv
    rw [h5, h6] at h2
    norm_num at h2
  · intro h
    have hne : c v - c u ≠ 0 := by
      intro h0
      have : c v = c u := by linarith
      rw [this] at h
      nlinarith
    -- the point of the edge where the form vanishes
    have ha : 0 ≤ c v / (c v - c u) ∧ 0 ≤ -c u / (c v - c u) := by
      rcases lt_or_gt_of_ne hu with hu' | hu'
      · have hv' : 0 < c v := by nlinarith
        exact ⟨div_nonneg hv'.le (by linarith), div_nonneg (by linarith) (by linarith)⟩
      · have hv' : c v < 0 := by nlinarith
        exact ⟨div_nonneg_of_nonpos hv'.le (by linarith),
          div_nonneg_of_nonpos (by linarith) (by linarith)⟩
    refine ⟨fun i => if i = u then c v / (c v - c u) else if i = v then -c u / (c v - c u)
      else 0, ⟨⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩, ?_⟩
    · dsimp only
      split_ifs
      · exact ha.1
      · exact ha.2
      · exact le_rfl
    · rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset ι)) fun i _ hi => by
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [hi.1, hi.2], Finset.sum_pair huv]
      simp only [if_true, if_neg huv.symm]
      field_simp
      ring
    · rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [hi.1, hi.2]
    · rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset ι)) fun i _ hi => by
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [hi.1, hi.2], Finset.sum_pair huv]
      simp only [if_true, if_neg huv.symm]
      field_simp
      ring

/-- A flat section meets the edge spanned by two vertices, at one of which the coefficient does
not vanish, in at most one point. -/
theorem flatSection_pair_subsingleton [DecidableEq ι] {u v : ι} (huv : u ≠ v) {c : ι → ℝ}
    (hu : c u ≠ 0) : (flatSection ({u, v} : Finset ι) c).Subsingleton := by
  rintro x ⟨hx, hxs⟩ y ⟨hy, hys⟩
  obtain ⟨h1, h2⟩ := sum_mul_eq_of_mem_closedFace_pair huv c hx
  obtain ⟨h3, h4⟩ := sum_mul_eq_of_mem_closedFace_pair huv c hy
  rw [h1] at hxs
  rw [h3] at hys
  have hne : c u - c v ≠ 0 := by
    intro h0
    have hcv : c v = c u := by linarith
    rw [hcv] at hxs
    have h5 : c u * (x u + x v) = 0 := by linarith
    rw [h2, mul_one] at h5
    exact hu h5
  have hxu : x u = y u := by
    have e1 : (c u - c v) * x u = -c v := by
      have : x v = 1 - x u := by linarith
      rw [this] at hxs
      linarith
    have e2 : (c u - c v) * y u = -c v := by
      have : y v = 1 - y u := by linarith
      rw [this] at hys
      linarith
    exact mul_left_cancel₀ hne (e1.trans e2.symm)
  have hxv : x v = y v := by linarith
  funext i
  by_cases hi : i ∈ ({u, v} : Finset ι)
  · rcases Finset.mem_insert.mp hi with rfl | h
    · exact hxu
    · rw [Finset.mem_singleton.mp h]
      exact hxv
  · rw [hx.2 i hi, hy.2 i hi]

/-- A point of the closed face spanned by `s` that a face-preserving injective map sends into a
smaller closed face lies in that face. -/
theorem mem_closedFace_of_map_mem {s t : Finset ι} (h : t ⊆ s) {φ : (ι → ℝ) → ι → ℝ}
    (hinj : Set.InjOn φ (closedFace s)) (hφ : φ '' closedFace t = closedFace t) {x : ι → ℝ}
    (hx : x ∈ closedFace s) (hφx : φ x ∈ closedFace t) : x ∈ closedFace t := by
  rw [← hφ] at hφx
  obtain ⟨y, hy, hyx⟩ := hφx
  rw [← hinj (closedFace_mono h hy) hx hyx]
  exact hy

/-- The part of the image of a flat section in a smaller closed face is the image of the flat
section of that face. -/
theorem image_flatSection_inter_closedFace {s t : Finset ι} (h : t ⊆ s) {φ : (ι → ℝ) → ι → ℝ}
    (hinj : Set.InjOn φ (closedFace s)) (hφ : φ '' closedFace t = closedFace t) (c : ι → ℝ) :
    φ '' flatSection s c ∩ closedFace t = φ '' flatSection t c := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    have hxt := mem_closedFace_of_map_mem h hinj hφ hx.1 hy
    exact ⟨x, ⟨hxt, hx.2⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, ⟨closedFace_mono h hx.1, hx.2⟩, rfl⟩, ?_⟩
    rw [← hφ]
    exact ⟨x, hx.1, rfl⟩

/-- The image of a flat section under a face-preserving injective map meets the edge spanned by
two vertices, at which the coefficients do not vanish, exactly when the coefficients have opposite
signs there. -/
theorem image_flatSection_inter_pair_nonempty_iff [DecidableEq ι] {s : Finset ι} {u v : ι}
    (hu : u ∈ s) (hv : v ∈ s) (huv : u ≠ v) {φ : (ι → ℝ) → ι → ℝ}
    (hinj : Set.InjOn φ (closedFace s))
    (hφ : φ '' closedFace ({u, v} : Finset ι) = closedFace ({u, v} : Finset ι)) {c : ι → ℝ}
    (hcu : c u ≠ 0) (hcv : c v ≠ 0) :
    (φ '' flatSection s c ∩ closedFace ({u, v} : Finset ι)).Nonempty ↔ c u * c v < 0 := by
  have hsub : ({u, v} : Finset ι) ⊆ s := by
    intro i hi
    rw [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hu
    · exact hv
  rw [image_flatSection_inter_closedFace hsub hinj hφ, Set.image_nonempty,
    flatSection_pair_nonempty_iff huv hcu hcv]

/-- The image of a flat section under a face-preserving injective map meets the edge spanned by
two vertices, at one of which the coefficient does not vanish, in at most one point. -/
theorem image_flatSection_inter_pair_subsingleton [DecidableEq ι] {s : Finset ι} {u v : ι}
    (hu : u ∈ s) (hv : v ∈ s) (huv : u ≠ v) {φ : (ι → ℝ) → ι → ℝ}
    (hinj : Set.InjOn φ (closedFace s))
    (hφ : φ '' closedFace ({u, v} : Finset ι) = closedFace ({u, v} : Finset ι)) {c : ι → ℝ}
    (hcu : c u ≠ 0) :
    (φ '' flatSection s c ∩ closedFace ({u, v} : Finset ι)).Subsingleton := by
  have hsub : ({u, v} : Finset ι) ⊆ s := by
    intro i hi
    rw [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hu
    · exact hv
  rw [image_flatSection_inter_closedFace hsub hinj hφ]
  exact (flatSection_pair_subsingleton huv hcu).image φ

/-- The closed face spanned by one vertex is that vertex. -/
theorem closedFace_singleton [DecidableEq ι] (v : ι) :
    closedFace ({v} : Finset ι) = {Pi.single v (1 : ℝ)} := by
  ext x
  simp only [closedFace, Finset.mem_singleton, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, h0⟩
    funext j
    by_cases hj : j = v
    · subst hj
      have h1 := hx.2
      rw [Finset.sum_eq_single j (fun b _ hb => h0 b hb)
        (fun h => absurd (Finset.mem_univ j) h)] at h1
      simp [h1]
    · simp [hj, h0 j hj]
  · rintro rfl
    exact ⟨single_mem_stdSimplex ℝ v, fun j hj => by simp [hj]⟩

/-- The image of a flat section under a face-preserving injective map does not contain a vertex
at which the coefficient does not vanish. -/
theorem single_notMem_image_flatSection [DecidableEq ι] {s : Finset ι} {v : ι} (hv : v ∈ s)
    {φ : (ι → ℝ) → ι → ℝ} (hinj : Set.InjOn φ (closedFace s))
    (hφ : φ '' closedFace ({v} : Finset ι) = closedFace ({v} : Finset ι)) {c : ι → ℝ}
    (hcv : c v ≠ 0) : Pi.single v (1 : ℝ) ∉ φ '' flatSection s c := by
  rintro ⟨x, hx, hxv⟩
  have hsub : ({v} : Finset ι) ⊆ s := Finset.singleton_subset_iff.mpr hv
  have h1 : x ∈ closedFace ({v} : Finset ι) :=
    mem_closedFace_of_map_mem hsub hinj hφ hx.1 (by rw [hxv, closedFace_singleton]; rfl)
  rw [closedFace_singleton, Set.mem_singleton_iff] at h1
  have h2 := hx.2
  rw [h1, Finset.sum_eq_single v (fun b _ hb => by simp [hb])
    (fun h => absurd (Finset.mem_univ v) h)] at h2
  simp only [Pi.single_eq_same, mul_one] at h2
  exact hcv h2

/-! ### Two linear forms on the standard simplex -/

/-- The sum of the coordinates of a point weighted by `-(1 - t)` at `v` and by `t` elsewhere. -/
theorem sum_ite_mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι) (t : ℝ) {x : ι → ℝ}
    (hx : ∑ i, x i = 1) : ∑ i, (if i = v then -(1 - t) else t) * x i = t - x v := by
  have h1 : ∀ i, (if i = v then -(1 - t) else t) * x i = t * x i - if i = v then x i else 0 := by
    intro i
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib, ← Finset.mul_sum, hx,
    Finset.sum_ite_eq' Finset.univ v x]
  simp

/-- The sum of the coordinates of a point weighted by `-1` at `a` and `b` and by `1` elsewhere. -/
theorem sum_ite_or_mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ι} (hab : a ≠ b)
    {x : ι → ℝ} (hx : ∑ i, x i = 1) :
    ∑ i, (if i = a ∨ i = b then (-1 : ℝ) else 1) * x i = 1 - 2 * (x a + x b) := by
  have h1 : ∀ i, (if i = a ∨ i = b then (-1 : ℝ) else 1) * x i =
      x i - 2 * ((if i = a then x i else 0) + if i = b then x i else 0) := by
    intro i
    by_cases ha : i = a
    · have hb : i ≠ b := fun h => hab (ha ▸ h)
      simp [ha, hab]
      ring
    · by_cases hb : i = b
      · simp [hb, hab.symm]
        ring
      · simp [ha, hb]
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib, hx, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ a x, Finset.sum_ite_eq' Finset.univ b x]
  simp

/-- A linear form with negative coefficients on `t` is negative on the closed face spanned by
`t`. -/
theorem sum_mul_neg_of_mem_closedFace {t : Finset ι} {c : ι → ℝ} (hc : ∀ v ∈ t, c v < 0)
    {x : ι → ℝ} (hx : x ∈ closedFace t) : ∑ i, c i * x i < 0 := by
  classical
  have h1 : ∀ i, c i * x i ≤ 0 := by
    intro i
    by_cases hi : i ∈ t
    · exact mul_nonpos_of_nonpos_of_nonneg (hc i hi).le (hx.1.1 i)
    · rw [hx.2 i hi, mul_zero]
  obtain ⟨j, hj⟩ : ∃ j, 0 < x j := by
    by_contra hcon
    push Not at hcon
    have h0 : ∑ i, x i ≤ 0 := Finset.sum_nonpos fun i _ => hcon i
    rw [hx.1.2] at h0
    linarith
  have hjt : j ∈ t := by
    by_contra hjt
    rw [hx.2 j hjt] at hj
    exact lt_irrefl 0 hj
  have hlt : c j * x j < 0 := mul_neg_of_neg_of_pos (hc j hjt) hj
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  have h2 : ∑ i ∈ Finset.univ.erase j, c i * x i ≤ 0 := Finset.sum_nonpos fun i _ => h1 i
  linarith

/-- A linear form with positive coefficients on `t` is positive on the closed face spanned by
`t`. -/
theorem sum_mul_pos_of_mem_closedFace {t : Finset ι} {c : ι → ℝ} (hc : ∀ v ∈ t, 0 < c v)
    {x : ι → ℝ} (hx : x ∈ closedFace t) : 0 < ∑ i, c i * x i := by
  have h := sum_mul_neg_of_mem_closedFace (c := fun i => -c i)
    (fun v hv => neg_lt_zero.mpr (hc v hv)) hx
  simp only [neg_mul, Finset.sum_neg_distrib, neg_lt_zero] at h
  exact h

/-- The image of a flat section separates the faces on which the linear form is negative from
those on which it is positive: a connected subset of the closed face spanned by `s` that meets
a face of each kind meets the section. -/
theorem inter_image_flatSection_nonempty {s : Finset ι} {φ : (ι → ℝ) → ι → ℝ} {c : ι → ℝ}
    (hφ : ContinuousOn φ (closedFace s)) (hinj : Set.InjOn φ (closedFace s))
    (hface : ∀ t : Finset ι, t ⊆ s → φ '' closedFace t = closedFace t)
    {t₁ t₂ : Finset ι} (ht₁ : t₁ ⊆ s) (ht₂ : t₂ ⊆ s)
    (h₁ : ∀ v ∈ t₁, c v < 0) (h₂ : ∀ v ∈ t₂, 0 < c v)
    {G : Set (ι → ℝ)} (hG : IsPreconnected G) (hGs : G ⊆ closedFace s)
    (hG₁ : (G ∩ closedFace t₁).Nonempty) (hG₂ : (G ∩ closedFace t₂).Nonempty) :
    (G ∩ φ '' flatSection s c).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hlin : Continuous fun y : ι → ℝ => ∑ i, c i * y i :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  have hNc : IsClosed (φ '' {y | y ∈ closedFace s ∧ ∑ i, c i * y i ≤ 0}) := by
    refine (IsCompact.image_of_continuousOn ?_ (hφ.mono fun y hy => hy.1)).isClosed
    exact (isCompact_closedFace s).inter_right (isClosed_le hlin continuous_const)
  have hPc : IsClosed (φ '' {y | y ∈ closedFace s ∧ 0 ≤ ∑ i, c i * y i}) := by
    refine (IsCompact.image_of_continuousOn ?_ (hφ.mono fun y hy => hy.1)).isClosed
    exact (isCompact_closedFace s).inter_right (isClosed_le continuous_const hlin)
  have hcover : G ⊆ φ '' {y | y ∈ closedFace s ∧ ∑ i, c i * y i ≤ 0} ∪
      φ '' {y | y ∈ closedFace s ∧ 0 ≤ ∑ i, c i * y i} := by
    intro x hx
    have hxs := hGs hx
    rw [← hface s subset_rfl] at hxs
    obtain ⟨y, hy, rfl⟩ := hxs
    rcases le_total (∑ i, c i * y i) 0 with h | h
    · exact Or.inl ⟨y, ⟨hy, h⟩, rfl⟩
    · exact Or.inr ⟨y, ⟨hy, h⟩, rfl⟩
  have hNP : φ '' {y | y ∈ closedFace s ∧ ∑ i, c i * y i ≤ 0} ∩
      φ '' {y | y ∈ closedFace s ∧ 0 ≤ ∑ i, c i * y i} ⊆ φ '' flatSection s c := by
    rintro _ ⟨⟨y, hy, rfl⟩, ⟨y', hy', hyy'⟩⟩
    have hyy := hinj hy'.1 hy.1 hyy'
    subst hyy
    exact ⟨y', ⟨hy.1, le_antisymm hy.2 hy'.2⟩, rfl⟩
  have hdisj : G ∩ (φ '' {y | y ∈ closedFace s ∧ ∑ i, c i * y i ≤ 0} ∩
      φ '' {y | y ∈ closedFace s ∧ 0 ≤ ∑ i, c i * y i}) = ∅ := by
    rw [← Set.subset_empty_iff, ← hempty]
    exact Set.inter_subset_inter_right G hNP
  rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hG) _ _ hNc hPc hcover hdisj with h | h
  · obtain ⟨x, hxG, hxt⟩ := hG₂
    obtain ⟨y, hy, hyx⟩ := h hxG
    have hyt : y ∈ closedFace t₂ :=
      mem_closedFace_of_map_mem ht₂ hinj (hface t₂ ht₂) hy.1 (hyx ▸ hxt)
    have := sum_mul_pos_of_mem_closedFace h₂ hyt
    linarith [hy.2]
  · obtain ⟨x, hxG, hxt⟩ := hG₁
    obtain ⟨y, hy, hyx⟩ := h hxG
    have hyt : y ∈ closedFace t₁ :=
      mem_closedFace_of_map_mem ht₁ hinj (hface t₁ ht₁) hy.1 (hyx ▸ hxt)
    have := sum_mul_neg_of_mem_closedFace h₁ hyt
    linarith [hy.2]

/-! ### Transport to the triangulated space -/

section Transport

variable {X : Type*} [TopologicalSpace X]

/-- The part in a simplex of the subset of a triangulated space that corresponds to a set `Z` of
barycentric points. -/
theorem image_preimage_inter_simplex (T : TriangulationB X) (Z : Set (Fin T.numVertices → ℝ))
    (t : Finset (Fin T.numVertices)) :
    T.toHomeomorph '' (Subtype.val ⁻¹' Z) ∩ T.simplex t =
      T.toHomeomorph '' (Subtype.val ⁻¹' (Z ∩ closedFace t)) := by
  unfold TriangulationB.simplex
  rw [← Set.image_inter T.toHomeomorph.injective, ← Set.preimage_inter]

/-- The subset of a triangulated space that corresponds to a set of points of the realisation is
nonempty exactly when that set is. -/
theorem image_preimage_nonempty_iff (T : TriangulationB X) {Z : Set (Fin T.numVertices → ℝ)}
    (hZ : Z ⊆ T.complex.stdRealization) :
    (T.toHomeomorph '' (Subtype.val ⁻¹' Z)).Nonempty ↔ Z.Nonempty := by
  rw [Set.image_nonempty]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x.1, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨⟨x, hZ hx⟩, hx⟩

/-- The subset of a triangulated space that corresponds to a compact set of points of the
realisation is compact. -/
theorem isCompact_image_preimage (T : TriangulationB X) {Z : Set (Fin T.numVertices → ℝ)}
    (hZ : Z ⊆ T.complex.stdRealization) (hc : IsCompact Z) :
    IsCompact (T.toHomeomorph '' (Subtype.val ⁻¹' Z)) := by
  refine IsCompact.image ?_ T.toHomeomorph.continuous
  rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, Set.inter_eq_right.mpr hZ]
  exact hc

/-- The subset of a triangulated space that corresponds to a connected set of points of the
realisation is connected. -/
theorem isPreconnected_image_preimage (T : TriangulationB X) {Z : Set (Fin T.numVertices → ℝ)}
    (hZ : Z ⊆ T.complex.stdRealization) (hc : IsPreconnected Z) :
    IsPreconnected (T.toHomeomorph '' (Subtype.val ⁻¹' Z)) := by
  refine IsPreconnected.image ?_ _ T.toHomeomorph.continuous.continuousOn
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
    Set.inter_eq_right.mpr hZ]
  exact hc

end Transport

end NormalSurface

end Section

section Tetrahedron

/-!
## Flat discs in a tetrahedron

* `TriangulationB.ofComplex K`: the realisation of a simplicial complex, triangulated by itself.
* In the full simplex on four vertices, the level sets `x v = t` of a barycentric coordinate, for
  `0 < t < 1`, the sets `x (σ 0) + x (σ 1) = 1 / 2` and the set `x 0 = x 1` are discs properly
  embedded in the tetrahedron, relative to the set of the points with a vanishing coordinate,
  which is the boundary of the tetrahedron as a topological manifold.
-/

open Set AbstractSimplicialComplex

/-- The tautological triangulation of the realisation of a simplicial complex: the homeomorphism
is the identity. -/
abbrev TriangulationB.ofComplex {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) :
    TriangulationB ↥K.stdRealization :=
  TriangulationB.ofHomeomorph K (Homeomorph.refl _)

namespace NormalSurface

/-- The simplices of the tautological triangulation are the closed faces. -/
theorem simplex_ofComplex {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (s : Finset (Fin n)) :
    (TriangulationB.ofComplex K).simplex s = Subtype.val ⁻¹' closedFace s := by
  unfold TriangulationB.simplex
  simp

/-- The realisation of the full simplex is the standard simplex. -/
theorem realization_top {n : ℕ} :
    (⊤ : AbstractSimplicialComplex (Fin (n + 1))).stdRealization = stdSimplex ℝ (Fin (n + 1)) := by
  apply Subset.antisymm
  · intro x hx
    simp only [stdRealization, mem_iUnion] at hx
    obtain ⟨s, -, hx⟩ := hx
    exact hx.1
  · intro x hx
    simp only [stdRealization, mem_iUnion]
    exact ⟨Finset.univ, Finset.univ_nonempty, hx, fun i hi => absurd (Finset.mem_univ i) hi⟩

/-- A point of the realisation of the full simplex lies in the standard simplex. -/
theorem coe_mem_stdSimplex {n : ℕ}
    (x : ↥(⊤ : AbstractSimplicialComplex (Fin (n + 1))).stdRealization) :
    x.1 ∈ stdSimplex ℝ (Fin (n + 1)) :=
  (Set.ext_iff.mp realization_top x.1).mp x.2

/-- The boundary of the standard `n`-simplex, as a topological `n`-manifold, consists of the points
with a vanishing barycentric coordinate. -/
theorem _root_.TopManifold.boundary_stdSimplex (n : ℕ) [NeZero n] :
    TopManifold.boundary n ↥(stdSimplex ℝ (Fin (n + 1))) = {x | ∃ a, x.1 a = 0} := by
  obtain ⟨φ, hφ, hinj, hrange, hb⟩ := SimplexBall.exists_map_closedBall n
  have hmem : ∀ x, φ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := fun x =>
    hrange ▸ mem_range_self x
  have hbij : Function.Bijective fun x => (⟨φ x, hmem x⟩ :
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    refine ⟨fun x y h => hinj (congrArg Subtype.val h), fun y => ?_⟩
    obtain ⟨x, hx⟩ : (y : EuclideanSpace ℝ (Fin n)) ∈ range φ := by
      rw [hrange]
      exact y.2
    exact ⟨x, Subtype.ext hx⟩
  have : CompactSpace (stdSimplex ℝ (Fin (n + 1))) :=
    isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ (Fin (n + 1)))
  rw [← TopManifold.preimage_boundary
    ((hφ.subtype_mk hmem).homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)),
    TopManifold.boundary_closedBall]
  ext x
  exact hb x

/-- The boundary of the tetrahedron, as a topological `3`-manifold, consists of the points with a
vanishing barycentric coordinate. -/
theorem boundary_realization_top :
    TopManifold.boundary 3 ↥(⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization =
      {x | ∃ i, x.1 i = 0} := by
  rw [← TopManifold.preimage_boundary (Homeomorph.setCongr realization_top),
    TopManifold.boundary_stdSimplex 3]
  rfl

/-- The level set of a barycentric coordinate in a tetrahedron, strictly between the opposite face
and the vertex, is a disc properly embedded in the tetrahedron. -/
theorem isProperDiscRel_level (v : Fin 4) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Manifold3.IsProperDiscRel
      {x : ↥(⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization | ∃ i, x.1 i = 0}
      {x | x.1 v = t} := by
  have hmem : ∀ y : stdSimplex ℝ (Fin 3),
      Fin.insertNth v t (fun j => (1 - t) * y.1 j) ∈
        (⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization := by
    intro y
    rw [realization_top]
    refine ⟨fun i => ?_, ?_⟩
    · refine Fin.succAboveCases v ?_ (fun j => ?_) i
      · simp only [Fin.insertNth_apply_same]
        exact ht0.le
      · simp only [Fin.insertNth_apply_succAbove]
        exact mul_nonneg (by linarith) (y.2.1 j)
    · rw [Fin.sum_univ_succAbove _ v]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      rw [← Finset.mul_sum, y.2.2]
      ring
  have hcont : Continuous fun y : stdSimplex ℝ (Fin 3) =>
      (⟨Fin.insertNth v t (fun j => (1 - t) * y.1 j), hmem y⟩ :
        ↥(⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization) := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    refine Fin.succAboveCases v ?_ (fun j => ?_) i
    · simp only [Fin.insertNth_apply_same]
      exact continuous_const
    · simp only [Fin.insertNth_apply_succAbove]
      exact continuous_const.mul ((continuous_apply j).comp continuous_subtype_val)
  have hinj : Function.Injective fun y : stdSimplex ℝ (Fin 3) =>
      (⟨Fin.insertNth v t (fun j => (1 - t) * y.1 j), hmem y⟩ :
        ↥(⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization) := by
    intro y y' h
    apply Subtype.ext
    funext j
    have h1 := congrFun (congrArg Subtype.val h) (v.succAbove j)
    simp only [Fin.insertNth_apply_succAbove] at h1
    have h2 : (1 - t) ≠ 0 := by linarith
    exact mul_left_cancel₀ h2 h1
  have hrange : range (fun y : stdSimplex ℝ (Fin 3) =>
      (⟨Fin.insertNth v t (fun j => (1 - t) * y.1 j), hmem y⟩ :
        ↥(⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization)) = {x | x.1 v = t} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      simp
    · intro hx
      have hx' : x.1 v = t := hx
      have hxs : x.1 ∈ stdSimplex ℝ (Fin 4) := coe_mem_stdSimplex x
      have h2 : (1 - t) ≠ 0 := by linarith
      have hsum : ∑ j, x.1 (v.succAbove j) = 1 - t := by
        have := hxs.2
        rw [Fin.sum_univ_succAbove _ v, hx'] at this
        linarith
      refine ⟨⟨fun j => x.1 (v.succAbove j) / (1 - t), fun j => div_nonneg (hxs.1 _) (by linarith),
        ?_⟩, ?_⟩
      · rw [← Finset.sum_div, hsum, div_self h2]
      · apply Subtype.ext
        funext i
        refine Fin.succAboveCases v ?_ (fun j => ?_) i
        · simp only [Fin.insertNth_apply_same]
          exact hx'.symm
        · simp only [Fin.insertNth_apply_succAbove]
          field_simp
  rw [← hrange]
  refine isProperDiscRel_range_of_stdSimplex hcont hinj fun y => ?_
  have h2 : (1 - t) ≠ 0 := by linarith
  constructor
  · rintro ⟨i, hi⟩
    revert hi
    refine Fin.succAboveCases v ?_ (fun j => ?_) i
    · simp only [Fin.insertNth_apply_same]
      intro h
      exact absurd h ht0.ne'
    · simp only [Fin.insertNth_apply_succAbove]
      intro h
      exact ⟨j, (mul_eq_zero.mp h).resolve_left h2⟩
  · rintro ⟨j, hj⟩
    refine ⟨v.succAbove j, ?_⟩
    simp only [Fin.insertNth_apply_succAbove, hj, mul_zero]

/-- The set where two barycentric coordinates of a tetrahedron add up to `1 / 2` is a disc
properly embedded in the tetrahedron. -/
theorem isProperDiscRel_level_pair (σ : Equiv.Perm (Fin 4)) :
    Manifold3.IsProperDiscRel
      {x : ↥(⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization | ∃ i, x.1 i = 0}
      {x | x.1 (σ 0) + x.1 (σ 1) = 1 / 2} := by
  -- the parametrisation over the unit square, before the permutation of the coordinates
  have hbase : ∀ z : ↥(Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1), ∀ k : Fin 4,
      0 ≤ (![(z : ℂ).re / 2, (1 - (z : ℂ).re) / 2, (z : ℂ).im / 2, (1 - (z : ℂ).im) / 2] :
        Fin 4 → ℝ) k := by
    intro z k
    have h1 := z.2.1
    have h2 := z.2.2
    simp only [mem_preimage, mem_Icc] at h1 h2
    fin_cases k <;> simp <;> linarith
  have hmem : ∀ z : ↥(Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1),
      (fun i => (![(z : ℂ).re / 2, (1 - (z : ℂ).re) / 2, (z : ℂ).im / 2,
        (1 - (z : ℂ).im) / 2] : Fin 4 → ℝ) (σ.symm i)) ∈
        (⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization := by
    intro z
    rw [realization_top]
    refine ⟨fun i => hbase z _, ?_⟩
    rw [Equiv.sum_comp σ.symm (![(z : ℂ).re / 2, (1 - (z : ℂ).re) / 2, (z : ℂ).im / 2,
      (1 - (z : ℂ).im) / 2] : Fin 4 → ℝ), Fin.sum_univ_four]
    simp
    ring
  have hcont : Continuous fun z : ↥(Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) =>
      (⟨fun i => (![(z : ℂ).re / 2, (1 - (z : ℂ).re) / 2, (z : ℂ).im / 2,
        (1 - (z : ℂ).im) / 2] : Fin 4 → ℝ) (σ.symm i), hmem z⟩ :
        ↥(⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization) := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have hre : Continuous fun z : ↥(Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) => (z : ℂ).re :=
      Complex.continuous_re.comp continuous_subtype_val
    have him : Continuous fun z : ↥(Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) => (z : ℂ).im :=
      Complex.continuous_im.comp continuous_subtype_val
    have hk : ∀ k : Fin 4, Continuous fun z : ↥(Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) =>
        (![(z : ℂ).re / 2, (1 - (z : ℂ).re) / 2, (z : ℂ).im / 2, (1 - (z : ℂ).im) / 2] :
          Fin 4 → ℝ) k := by
      intro k
      fin_cases k
      · exact hre.div_const 2
      · exact (continuous_const.sub hre).div_const 2
      · exact him.div_const 2
      · exact (continuous_const.sub him).div_const 2
    exact hk _
  have hinj : Function.Injective fun z : ↥(Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) =>
      (⟨fun i => (![(z : ℂ).re / 2, (1 - (z : ℂ).re) / 2, (z : ℂ).im / 2,
        (1 - (z : ℂ).im) / 2] : Fin 4 → ℝ) (σ.symm i), hmem z⟩ :
        ↥(⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization) := by
    intro z z' h
    have h0 := congrFun (congrArg Subtype.val h) (σ 0)
    have h2 := congrFun (congrArg Subtype.val h) (σ 2)
    simp only [Equiv.symm_apply_apply] at h0 h2
    apply Subtype.ext
    apply Complex.ext
    · have : (z : ℂ).re / 2 = (z' : ℂ).re / 2 := h0
      linarith
    · have : (z : ℂ).im / 2 = (z' : ℂ).im / 2 := h2
      linarith
  have hrange : range (fun z : ↥(Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) =>
      (⟨fun i => (![(z : ℂ).re / 2, (1 - (z : ℂ).re) / 2, (z : ℂ).im / 2,
        (1 - (z : ℂ).im) / 2] : Fin 4 → ℝ) (σ.symm i), hmem z⟩ :
        ↥(⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization)) =
      {x | x.1 (σ 0) + x.1 (σ 1) = 1 / 2} := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      simp only [mem_ofPred_eq, Equiv.symm_apply_apply]
      simp
      ring
    · intro hx
      have hx' : x.1 (σ 0) + x.1 (σ 1) = 1 / 2 := hx
      have hxs : x.1 ∈ stdSimplex ℝ (Fin 4) := coe_mem_stdSimplex x
      have hsum : x.1 (σ 0) + x.1 (σ 1) + x.1 (σ 2) + x.1 (σ 3) = 1 := by
        have := hxs.2
        rw [← Equiv.sum_comp σ x.1, Fin.sum_univ_four] at this
        exact this
      have p0 := hxs.1 (σ 0)
      have p1 := hxs.1 (σ 1)
      have p2 := hxs.1 (σ 2)
      have p3 := hxs.1 (σ 3)
      refine ⟨⟨⟨2 * x.1 (σ 0), 2 * x.1 (σ 2)⟩, ⟨?_, ?_⟩⟩, ?_⟩
      · simp only [mem_preimage, mem_Icc]
        constructor <;> linarith
      · simp only [mem_preimage, mem_Icc]
        constructor <;> linarith
      · apply Subtype.ext
        funext i
        obtain ⟨k, rfl⟩ := σ.surjective i
        simp only [Equiv.symm_apply_apply]
        fin_cases k <;> simp <;> linarith
  rw [← hrange]
  refine isProperDiscRel_range_of_square hcont hinj fun z => ?_
  have h1 := z.2.1
  have h2 := z.2.2
  simp only [mem_preimage, mem_Icc] at h1 h2
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨k, rfl⟩ := σ.surjective i
    simp only [Equiv.symm_apply_apply] at hi
    fin_cases k
    · left
      have : (z : ℂ).re / 2 = 0 := hi
      linarith
    · right; left
      have : (1 - (z : ℂ).re) / 2 = 0 := hi
      linarith
    · right; right; left
      have : (z : ℂ).im / 2 = 0 := hi
      linarith
    · right; right; right
      have : (1 - (z : ℂ).im) / 2 = 0 := hi
      linarith
  · rintro (h | h | h | h)
    · exact ⟨σ 0, by simp [h]⟩
    · exact ⟨σ 1, by simp [h]⟩
    · exact ⟨σ 2, by simp [h]⟩
    · exact ⟨σ 3, by simp [h]⟩

/-- The set where the barycentric coordinates at `0` and `1` agree is a disc properly embedded in
the tetrahedron; it passes through the vertices `2` and `3`. -/
theorem isProperDiscRel_diagonal :
    Manifold3.IsProperDiscRel
      {x : ↥(⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization | ∃ i, x.1 i = 0}
      {x | x.1 0 = x.1 1} := by
  have hmem : ∀ y : stdSimplex ℝ (Fin 3),
      (![y.1 0 / 2, y.1 0 / 2, y.1 1, y.1 2] : Fin 4 → ℝ) ∈
        (⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization := by
    intro y
    rw [realization_top]
    have h0 := y.2.1 0
    have h1 := y.2.1 1
    have h2 := y.2.1 2
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp <;> linarith
    · have hs := y.2.2
      rw [Fin.sum_univ_three] at hs
      rw [Fin.sum_univ_four]
      simp
      linarith
  have hcont : Continuous fun y : stdSimplex ℝ (Fin 3) =>
      (⟨![y.1 0 / 2, y.1 0 / 2, y.1 1, y.1 2], hmem y⟩ :
        ↥(⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization) := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have hj : ∀ j : Fin 3, Continuous fun y : stdSimplex ℝ (Fin 3) => y.1 j :=
      fun j => (continuous_apply j).comp continuous_subtype_val
    fin_cases i
    · exact (hj 0).div_const 2
    · exact (hj 0).div_const 2
    · exact hj 1
    · exact hj 2
  have hinj : Function.Injective fun y : stdSimplex ℝ (Fin 3) =>
      (⟨![y.1 0 / 2, y.1 0 / 2, y.1 1, y.1 2], hmem y⟩ :
        ↥(⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization) := by
    intro y y' h
    have h0 := congrFun (congrArg Subtype.val h) 0
    have h2 := congrFun (congrArg Subtype.val h) 2
    have h3 := congrFun (congrArg Subtype.val h) 3
    apply Subtype.ext
    funext j
    fin_cases j
    · have : y.1 0 / 2 = y'.1 0 / 2 := h0
      show y.1 0 = y'.1 0
      linarith
    · exact h2
    · exact h3
  have hrange : range (fun y : stdSimplex ℝ (Fin 3) =>
      (⟨![y.1 0 / 2, y.1 0 / 2, y.1 1, y.1 2], hmem y⟩ :
        ↥(⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization)) = {x | x.1 0 = x.1 1} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      simp
    · intro hx
      have hx' : x.1 0 = x.1 1 := hx
      have hxs : x.1 ∈ stdSimplex ℝ (Fin 4) := coe_mem_stdSimplex x
      have hsum := hxs.2
      rw [Fin.sum_univ_four] at hsum
      refine ⟨⟨![2 * x.1 0, x.1 2, x.1 3], fun j => ?_, ?_⟩, ?_⟩
      · have p0 := hxs.1 0
        have p2 := hxs.1 2
        have p3 := hxs.1 3
        fin_cases j <;> simp <;> linarith
      · rw [Fin.sum_univ_three]
        simp
        linarith
      · apply Subtype.ext
        funext i
        fin_cases i <;> simp
        linarith
  rw [← hrange]
  refine isProperDiscRel_range_of_stdSimplex hcont hinj fun y => ?_
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact ⟨0, by have : y.1 0 / 2 = 0 := hi; linarith⟩
    · exact ⟨0, by have : y.1 0 / 2 = 0 := hi; linarith⟩
    · exact ⟨1, hi⟩
    · exact ⟨2, hi⟩
  · rintro ⟨j, hj⟩
    fin_cases j
    · exact ⟨0, by simp at hj ⊢; exact hj⟩
    · exact ⟨2, by simpa using hj⟩
    · exact ⟨3, by simpa using hj⟩

end NormalSurface

end Tetrahedron

section CurvedDisc

/-!
## A curved disc in a tetrahedron

Squaring the barycentric coordinates and rescaling them to the sum `1` is a homeomorphism of the
standard simplex onto itself that maps every closed face onto itself.  It maps the flat triangle
`x 0 = x 1 + x 2 + x 3` of the tetrahedron onto the triangle `√(y 0) = √(y 1) + √(y 2) + √(y 3)`,
which lies in no plane.
-/

open Set AbstractSimplicialComplex

namespace NormalSurface

variable {ι : Type*} [Fintype ι]

/-- The map that squares the barycentric coordinates and rescales them to the sum `1`. -/
noncomputable def sqNormalize (x : ι → ℝ) : ι → ℝ := fun i => x i ^ 2 / ∑ j, x j ^ 2

/-- The map that takes the square roots of the barycentric coordinates and rescales them to the
sum `1`. -/
noncomputable def sqrtNormalize (y : ι → ℝ) : ι → ℝ := fun i => √(y i) / ∑ j, √(y j)

/-- The squares of the barycentric coordinates of a point have a positive sum. -/
theorem sum_sq_pos {x : ι → ℝ} (hx : x ∈ stdSimplex ℝ ι) : 0 < ∑ j, x j ^ 2 := by
  obtain ⟨i, hi⟩ : ∃ i, 0 < x i := by
    by_contra hcon
    push Not at hcon
    have h2 : ∑ i, x i ≤ 0 := Finset.sum_nonpos fun i _ => hcon i
    have h1 := hx.2
    linarith
  exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, pow_pos hi 2⟩

/-- The square roots of the barycentric coordinates of a point have a positive sum. -/
theorem sum_sqrt_pos {y : ι → ℝ} (hy : y ∈ stdSimplex ℝ ι) : 0 < ∑ j, √(y j) := by
  obtain ⟨i, hi⟩ : ∃ i, 0 < y i := by
    by_contra hcon
    push Not at hcon
    have h2 : ∑ i, y i ≤ 0 := Finset.sum_nonpos fun i _ => hcon i
    have h1 := hy.2
    linarith
  exact Finset.sum_pos' (fun j _ => Real.sqrt_nonneg _)
    ⟨i, Finset.mem_univ i, Real.sqrt_pos.mpr hi⟩

/-- `sqNormalize` maps the standard simplex into itself. -/
theorem sqNormalize_mem_stdSimplex {x : ι → ℝ} (hx : x ∈ stdSimplex ℝ ι) :
    sqNormalize x ∈ stdSimplex ℝ ι := by
  refine ⟨fun i => div_nonneg (sq_nonneg _) (sum_sq_pos hx).le, ?_⟩
  unfold sqNormalize
  rw [← Finset.sum_div, div_self (sum_sq_pos hx).ne']

/-- `sqrtNormalize` maps the standard simplex into itself. -/
theorem sqrtNormalize_mem_stdSimplex {y : ι → ℝ} (hy : y ∈ stdSimplex ℝ ι) :
    sqrtNormalize y ∈ stdSimplex ℝ ι := by
  refine ⟨fun i => div_nonneg (Real.sqrt_nonneg _) (sum_sqrt_pos hy).le, ?_⟩
  unfold sqrtNormalize
  rw [← Finset.sum_div, div_self (sum_sqrt_pos hy).ne']

/-- The square root of a coordinate of `sqNormalize x` is the coordinate of `x`, rescaled. -/
theorem sqrt_sqNormalize {x : ι → ℝ} (hx : x ∈ stdSimplex ℝ ι) (i : ι) :
    √(sqNormalize x i) = x i / √(∑ j, x j ^ 2) := by
  unfold sqNormalize
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (hx.1 i)]

/-- On the standard simplex, `sqrtNormalize` is a right inverse of `sqNormalize`. -/
theorem sqNormalize_sqrtNormalize {y : ι → ℝ} (hy : y ∈ stdSimplex ℝ ι) :
    sqNormalize (sqrtNormalize y) = y := by
  have hS := (sum_sqrt_pos hy).ne'
  funext i
  unfold sqNormalize sqrtNormalize
  simp only [div_pow]
  rw [← Finset.sum_div]
  have h1 : ∑ j, √(y j) ^ 2 = 1 := by
    rw [← hy.2]
    exact Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hy.1 j)
  rw [h1, Real.sq_sqrt (hy.1 i)]
  field_simp

/-- On the standard simplex, `sqrtNormalize` is a left inverse of `sqNormalize`. -/
theorem sqrtNormalize_sqNormalize {x : ι → ℝ} (hx : x ∈ stdSimplex ℝ ι) :
    sqrtNormalize (sqNormalize x) = x := by
  have hN : 0 < √(∑ j, x j ^ 2) := Real.sqrt_pos.mpr (sum_sq_pos hx)
  funext i
  unfold sqrtNormalize
  simp only [sqrt_sqNormalize hx]
  rw [← Finset.sum_div, hx.2]
  field_simp

/-- `sqNormalize` is continuous on the standard simplex. -/
theorem continuousOn_sqNormalize : ContinuousOn (sqNormalize (ι := ι)) (stdSimplex ℝ ι) := by
  refine continuousOn_pi.mpr fun i => ContinuousOn.div ?_ ?_ fun x hx => (sum_sq_pos hx).ne'
  · fun_prop
  · fun_prop

/-- `sqNormalize` is injective on the standard simplex. -/
theorem injOn_sqNormalize : InjOn (sqNormalize (ι := ι)) (stdSimplex ℝ ι) := by
  intro x hx y hy h
  rw [← sqrtNormalize_sqNormalize hx, h, sqrtNormalize_sqNormalize hy]

/-- Squaring and rescaling the barycentric coordinates maps every closed face onto itself. -/
theorem image_sqNormalize_closedFace (t : Finset ι) :
    sqNormalize '' closedFace t = closedFace t := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨sqNormalize_mem_stdSimplex hx.1, fun i hi => ?_⟩
    unfold sqNormalize
    rw [hx.2 i hi]
    simp
  · intro y hy
    refine ⟨sqrtNormalize y, ⟨sqrtNormalize_mem_stdSimplex hy.1, fun i hi => ?_⟩,
      sqNormalize_sqrtNormalize hy.1⟩
    unfold sqrtNormalize
    rw [hy.2 i hi]
    simp

/-- The image of the flat triangle `x 0 = x 1 + x 2 + x 3` of the tetrahedron under
`sqNormalize` is the curved triangle `√(y 0) = √(y 1) + √(y 2) + √(y 3)`. -/
theorem image_sqNormalize_flatSection :
    sqNormalize '' flatSection (Finset.univ : Finset (Fin 4)) (fun i => if i = 0 then -1 else 1) =
      {y | y ∈ stdSimplex ℝ (Fin 4) ∧ √(y 0) = √(y 1) + √(y 2) + √(y 3)} := by
  apply Subset.antisymm
  · rintro _ ⟨x, ⟨hx, hsum⟩, rfl⟩
    refine ⟨sqNormalize_mem_stdSimplex hx.1, ?_⟩
    simp only [sqrt_sqNormalize hx.1]
    have h0 : x 0 = x 1 + x 2 + x 3 := by
      simp [Fin.sum_univ_four] at hsum
      linarith
    rw [h0]
    ring
  · rintro y ⟨hy, h⟩
    refine ⟨sqrtNormalize y, ⟨⟨sqrtNormalize_mem_stdSimplex hy,
      fun i hi => absurd (Finset.mem_univ i) hi⟩, ?_⟩, sqNormalize_sqrtNormalize hy⟩
    unfold sqrtNormalize
    simp [Fin.sum_univ_four]
    rw [h]
    ring

/-- The curved triangle `√(x 0) = √(x 1) + √(x 2) + √(x 3)` of the tetrahedron lies in no plane:
a linear form that vanishes on it is zero. -/
theorem eq_zero_of_forall_sqrt {c : Fin 4 → ℝ}
    (h : ∀ x ∈ stdSimplex ℝ (Fin 4), √(x 0) = √(x 1) + √(x 2) + √(x 3) → ∑ i, c i * x i = 0) :
    c = 0 := by
  have hmem : ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → a + b + c + d = 1 →
      (![a, b, c, d] : Fin 4 → ℝ) ∈ stdSimplex ℝ (Fin 4) := by
    intro a b c d ha hb hc hd hsum
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> assumption
    · simpa [Fin.sum_univ_four] using hsum
  have h34 : √(3 / 4 : ℝ) = √(1 / 12) + √(1 / 12) + √(1 / 12) := by
    rw [show (3 / 4 : ℝ) = 3 ^ 2 * (1 / 12) by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
    ring
  have h1 := h ![1 / 2, 1 / 2, 0, 0] (hmem _ _ _ _ (by norm_num) (by norm_num) le_rfl le_rfl
    (by norm_num)) (by simp)
  have h2 := h ![1 / 2, 0, 1 / 2, 0] (hmem _ _ _ _ (by norm_num) le_rfl (by norm_num) le_rfl
    (by norm_num)) (by simp)
  have h3 := h ![1 / 2, 0, 0, 1 / 2] (hmem _ _ _ _ (by norm_num) le_rfl le_rfl (by norm_num)
    (by norm_num)) (by simp)
  have h4 := h ![3 / 4, 1 / 12, 1 / 12, 1 / 12] (hmem _ _ _ _ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)) h34
  simp [Fin.sum_univ_four] at h1 h2 h3 h4
  funext i
  fin_cases i <;> simp <;> linarith

end NormalSurface

end CurvedDisc

section TwoTetrahedra

/-!
## Two tetrahedra with a common face

The realisation of `NormalSurface.twoTetrahedra` is a bipyramid: a closed `3`-ball whose boundary
consists of the six triangles other than the common one.  The link `x 1 = 1 / 2` of the vertex `1`
of the common triangle is a disc properly embedded in it, made of one triangle in each
tetrahedron.
-/

open Set Topology Metric AbstractSimplicialComplex

namespace NormalSurface

/-- The realisation of `twoTetrahedra`: the points of the standard simplex whose coordinate at the
vertex `0` or at the vertex `4` vanishes. -/
theorem mem_realization_twoTetrahedra {x : Fin 5 → ℝ} :
    x ∈ twoTetrahedra.stdRealization ↔ x ∈ stdSimplex ℝ (Fin 5) ∧ (x 0 = 0 ∨ x 4 = 0) := by
  simp only [stdRealization, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨s, hs, hx, h0⟩
    refine ⟨hx, ?_⟩
    rcases hs with ⟨-, ⟨t, ht, hst⟩ | ⟨v, rfl⟩⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact Or.inr (h0 4 fun h => absurd (hst h) (by decide))
      · exact Or.inl (h0 0 fun h => absurd (hst h) (by decide))
    · by_cases hv : v = 0
      · subst hv
        exact Or.inr (h0 4 (by decide))
      · exact Or.inl (h0 0 (by simpa using Ne.symm hv))
  · rintro ⟨hx, h | h⟩
    · refine ⟨{1, 2, 3, 4}, (mem_twoTetrahedra_card_four.mpr (Or.inr rfl)).1, hx, fun i hi => ?_⟩
      fin_cases i <;> first | exact h | exact absurd (by decide) hi
    · refine ⟨{0, 1, 2, 3}, (mem_twoTetrahedra_card_four.mpr (Or.inl rfl)).1, hx, fun i hi => ?_⟩
      fin_cases i <;> first | exact h | exact absurd (by decide) hi

/-- The bipyramid of `ℝ³`: the points with `p₀ ≥ 0`, `p₁ ≥ 0` and `p₀ + p₁ + |p₂| ≤ 1`. -/
def bipyramid : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 + |p 2| ≤ 1}

theorem convex_bipyramid : Convex ℝ bipyramid := by
  intro p hp q hq a b ha hb hab
  have h1 : |a * p 2 + b * q 2| ≤ a * |p 2| + b * |q 2| := by
    calc |a * p 2 + b * q 2| ≤ |a * p 2| + |b * q 2| := abs_add_le _ _
      _ = a * |p 2| + b * |q 2| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  obtain ⟨hp0, hp1, hp2⟩ := hp
  obtain ⟨hq0, hq1, hq2⟩ := hq
  refine ⟨?_, ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    positivity
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    positivity
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith

theorem isClosed_bipyramid : IsClosed bipyramid := by
  have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 0 := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 1 := PiLp.continuous_apply 2 _ 1
  have h2 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 2 := PiLp.continuous_apply 2 _ 2
  exact (isClosed_le continuous_const h0).inter ((isClosed_le continuous_const h1).inter
    (isClosed_le ((h0.add h1).add h2.abs) continuous_const))

theorem isBounded_bipyramid : Bornology.IsBounded bipyramid := by
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨2, fun p hp => ?_⟩
  rw [mem_closedBall_zero_iff]
  obtain ⟨h0, h1, h2⟩ := hp
  have habs := abs_nonneg (p 2)
  have h3 : ‖p‖ ^ 2 ≤ 3 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have : p 2 ^ 2 = |p 2| ^ 2 := (sq_abs _).symm
    nlinarith
  nlinarith [norm_nonneg p]

/-- The interior of the bipyramid. -/
theorem interior_bipyramid :
    interior bipyramid = {p | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 + |p 2| < 1} := by
  have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 0 := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 1 := PiLp.continuous_apply 2 _ 1
  have h2 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 2 := PiLp.continuous_apply 2 _ 2
  refine Subset.antisymm (fun p hp => ?_) (interior_maximal
    (fun p hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩)
    ((isOpen_lt continuous_const h0).inter ((isOpen_lt continuous_const h1).inter
      (isOpen_lt ((h0.add h1).add h2.abs) continuous_const))))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hp)
  have hmem : ∀ (i : Fin 3) (c : ℝ), |c| < ε → p + EuclideanSpace.single i c ∈ bipyramid := by
    intro i c hc
    refine hball ?_
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, EuclideanSpace.single, PiLp.norm_single]
    simpa using hc
  have hneg : |(-(ε / 2))| < ε := by rw [abs_neg, abs_of_pos (by positivity)]; linarith
  have hpos : |ε / 2| < ε := by rw [abs_of_pos (by positivity)]; linarith
  refine ⟨?_, ?_, ?_⟩
  · have h := (hmem 0 (-(ε / 2)) hneg).1
    simp [EuclideanSpace.single] at h
    linarith
  · have h := (hmem 1 (-(ε / 2)) hneg).2.1
    simp [EuclideanSpace.single] at h
    linarith
  · have h := (hmem 0 (ε / 2) hpos).2.2
    simp [EuclideanSpace.single] at h
    linarith

theorem interior_bipyramid_nonempty : (interior bipyramid).Nonempty := by
  rw [interior_bipyramid]
  refine ⟨!₂[1 / 4, 1 / 4, 0], ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · change (1 / 4 : ℝ) + 1 / 4 + |(0 : ℝ)| < 1
    norm_num

/-- The two glued tetrahedra as the bipyramid: the coordinates `x₂`, `x₃` and `x₀ - x₄`. -/
theorem exists_homeomorph_bipyramid :
    ∃ e : ↥twoTetrahedra.stdRealization ≃ₜ ↥bipyramid,
      ∀ x, (e x : EuclideanSpace ℝ (Fin 3)) = !₂[x.1 2, x.1 3, x.1 0 - x.1 4] := by
  have hmem : ∀ x : ↥twoTetrahedra.stdRealization,
      (!₂[x.1 2, x.1 3, x.1 0 - x.1 4] : EuclideanSpace ℝ (Fin 3)) ∈ bipyramid := by
    intro x
    obtain ⟨⟨hnn, hsum⟩, h04⟩ := mem_realization_twoTetrahedra.mp x.2
    rw [Fin.sum_univ_five] at hsum
    have h0 := hnn 0; have h1 := hnn 1; have h4 := hnn 4
    refine ⟨hnn 2, hnn 3, ?_⟩
    change x.1 2 + x.1 3 + |x.1 0 - x.1 4| ≤ 1
    rcases h04 with h | h
    · rw [h, zero_sub, abs_neg, abs_of_nonneg h4]
      linarith
    · rw [h, sub_zero, abs_of_nonneg h0]
      linarith
  have hcont : Continuous fun x : ↥twoTetrahedra.stdRealization =>
      (⟨!₂[x.1 2, x.1 3, x.1 0 - x.1 4], hmem x⟩ : ↥bipyramid) := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    have hc : ∀ j : Fin 5, Continuous fun x : ↥twoTetrahedra.stdRealization => x.1 j := fun j =>
      (continuous_apply j).comp continuous_subtype_val
    fin_cases i
    · exact hc 2
    · exact hc 3
    · exact (hc 0).sub (hc 4)
  have hbij : Function.Bijective fun x : ↥twoTetrahedra.stdRealization =>
      (⟨!₂[x.1 2, x.1 3, x.1 0 - x.1 4], hmem x⟩ : ↥bipyramid) := by
    constructor
    · intro x y h
      have h' := congrArg Subtype.val h
      have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h'
      have e3 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h'
      have ew := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h'
      simp at e2 e3 ew
      obtain ⟨⟨hxn, hxs⟩, hx04⟩ := mem_realization_twoTetrahedra.mp x.2
      obtain ⟨⟨hyn, hys⟩, hy04⟩ := mem_realization_twoTetrahedra.mp y.2
      rw [Fin.sum_univ_five] at hxs hys
      have hx0 := hxn 0; have hx4 := hxn 4; have hy0 := hyn 0; have hy4 := hyn 4
      have e0 : x.1 0 = y.1 0 := by
        rcases hx04 with h1 | h1 <;> rcases hy04 with h2 | h2 <;> linarith
      have e4 : x.1 4 = y.1 4 := by linarith
      have e1 : x.1 1 = y.1 1 := by linarith
      apply Subtype.ext
      funext i
      fin_cases i
      · exact e0
      · exact e1
      · exact e2
      · exact e3
      · exact e4
    · rintro ⟨p, hp0, hp1, hp2⟩
      have hx : (![max (p 2) 0, 1 - p 0 - p 1 - |p 2|, p 0, p 1, max (-p 2) 0] : Fin 5 → ℝ) ∈
          twoTetrahedra.stdRealization := by
        rw [mem_realization_twoTetrahedra]
        refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
        · fin_cases i
          · exact le_max_right _ _
          · change 0 ≤ 1 - p 0 - p 1 - |p 2|
            linarith
          · exact hp0
          · exact hp1
          · exact le_max_right _ _
        · rw [Fin.sum_univ_five]
          change max (p 2) 0 + (1 - p 0 - p 1 - |p 2|) + p 0 + p 1 + max (-p 2) 0 = 1
          rcases le_total 0 (p 2) with h | h
          · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]
            ring
          · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]
            ring
        · rcases le_total 0 (p 2) with h | h
          · right
            change max (-p 2) 0 = 0
            exact max_eq_right (by linarith)
          · left
            change max (p 2) 0 = 0
            exact max_eq_right h
      refine ⟨⟨_, hx⟩, Subtype.ext ?_⟩
      ext i
      fin_cases i
      · rfl
      · rfl
      · change max (p 2) 0 - max (-p 2) 0 = p 2
        rcases le_total 0 (p 2) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith)]
          ring
        · rw [max_eq_right h, max_eq_left (by linarith)]
          ring
  have hclosed : IsClosed (twoTetrahedra.stdRealization) := by
    have h : twoTetrahedra.stdRealization =
        stdSimplex ℝ (Fin 5) ∩ ({x | x 0 = 0} ∪ {x | x 4 = 0}) := by
      ext x
      exact mem_realization_twoTetrahedra
    rw [h]
    exact (isClosed_stdSimplex ℝ (Fin 5)).inter
      ((isClosed_eq (continuous_apply 0) continuous_const).union
        (isClosed_eq (continuous_apply 4) continuous_const))
  have : CompactSpace ↥twoTetrahedra.stdRealization :=
    isCompact_iff_compactSpace.mp ((isCompact_stdSimplex ℝ (Fin 5)).of_isClosed_subset hclosed
      fun x hx => (mem_realization_twoTetrahedra.mp hx).1)
  exact ⟨hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij), fun x => rfl⟩

/-- The boundary of the two glued tetrahedra, as a topological `3`-manifold: the points with a
vanishing coordinate at one of the vertices `1`, `2`, `3` of the common triangle, that is, the
six triangles other than the common one. -/
theorem boundary_realization_twoTetrahedra :
    TopManifold.boundary 3 ↥twoTetrahedra.stdRealization =
      {x | x.1 1 = 0 ∨ x.1 2 = 0 ∨ x.1 3 = 0} := by
  obtain ⟨e, he⟩ := exists_homeomorph_bipyramid
  rw [← TopManifold.preimage_boundary e, TopManifold.boundary_of_convex convex_bipyramid
    interior_bipyramid_nonempty isBounded_bipyramid isClosed_bipyramid]
  ext x
  obtain ⟨⟨hnn, hsum⟩, h04⟩ := mem_realization_twoTetrahedra.mp x.2
  rw [Fin.sum_univ_five] at hsum
  have h0 := hnn 0; have h1 := hnn 1; have h2 := hnn 2; have h3 := hnn 3; have h4 := hnn 4
  have habs : |x.1 0 - x.1 4| = x.1 0 + x.1 4 := by
    rcases h04 with h | h
    · rw [h, zero_sub, abs_neg, abs_of_nonneg h4, zero_add]
    · rw [h, sub_zero, abs_of_nonneg h0, add_zero]
  simp only [mem_preimage, mem_ofPred_eq, frontier, isClosed_bipyramid.closure_eq, mem_sdiff,
    interior_bipyramid, he]
  constructor
  · rintro ⟨-, hni⟩
    by_contra hcon
    push Not at hcon
    apply hni
    refine ⟨lt_of_le_of_ne h2 (Ne.symm hcon.2.1), lt_of_le_of_ne h3 (Ne.symm hcon.2.2), ?_⟩
    change x.1 2 + x.1 3 + |x.1 0 - x.1 4| < 1
    rw [habs]
    have := lt_of_le_of_ne h1 (Ne.symm hcon.1)
    linarith
  · intro h
    refine ⟨he x ▸ (e x).2, ?_⟩
    rintro ⟨i2, i3, i1⟩
    change 0 < x.1 2 at i2
    change 0 < x.1 3 at i3
    change x.1 2 + x.1 3 + |x.1 0 - x.1 4| < 1 at i1
    rw [habs] at i1
    rcases h with h | h | h <;> linarith

/-- The link of the vertex `1` in the two glued tetrahedra, the set `x₁ = 1 / 2`, is a disc that
meets the set of the points with a vanishing coordinate at `1`, `2` or `3` in its boundary
circle. -/
theorem isProperDiscRel_vertexLink :
    Manifold3.IsProperDiscRel
      {x : ↥twoTetrahedra.stdRealization | x.1 1 = 0 ∨ x.1 2 = 0 ∨ x.1 3 = 0}
      {x | x.1 1 = 1 / 2} := by
  have hmem : ∀ y : stdSimplex ℝ (Fin 3),
      (![max ((y.1 0 - y.1 1) / 2) 0, 1 / 2, y.1 2 / 2, min (y.1 0) (y.1 1),
        max ((y.1 1 - y.1 0) / 2) 0] : Fin 5 → ℝ) ∈ twoTetrahedra.stdRealization := by
    intro y
    have h0 := y.2.1 0; have h1 := y.2.1 1; have h2 := y.2.1 2
    have hs := y.2.2
    rw [Fin.sum_univ_three] at hs
    rw [mem_realization_twoTetrahedra]
    refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
    · fin_cases i
      · exact le_max_right _ _
      · change (0 : ℝ) ≤ 1 / 2
        norm_num
      · change 0 ≤ y.1 2 / 2
        linarith
      · exact le_min h0 h1
      · exact le_max_right _ _
    · rw [Fin.sum_univ_five]
      change max ((y.1 0 - y.1 1) / 2) 0 + 1 / 2 + y.1 2 / 2 + min (y.1 0) (y.1 1) +
        max ((y.1 1 - y.1 0) / 2) 0 = 1
      rcases le_total (y.1 0) (y.1 1) with h | h
      · rw [max_eq_right (by linarith), max_eq_left (by linarith), min_eq_left h]
        linarith
      · rw [max_eq_left (by linarith), max_eq_right (by linarith), min_eq_right h]
        linarith
    · rcases le_total (y.1 0) (y.1 1) with h | h
      · left
        change max ((y.1 0 - y.1 1) / 2) 0 = 0
        exact max_eq_right (by linarith)
      · right
        change max ((y.1 1 - y.1 0) / 2) 0 = 0
        exact max_eq_right (by linarith)
  have hcont : Continuous fun y : stdSimplex ℝ (Fin 3) =>
      (⟨![max ((y.1 0 - y.1 1) / 2) 0, 1 / 2, y.1 2 / 2, min (y.1 0) (y.1 1),
        max ((y.1 1 - y.1 0) / 2) 0], hmem y⟩ : ↥twoTetrahedra.stdRealization) := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have hc : ∀ j : Fin 3, Continuous fun y : stdSimplex ℝ (Fin 3) => y.1 j := fun j =>
      (continuous_apply j).comp continuous_subtype_val
    fin_cases i
    · exact (((hc 0).sub (hc 1)).div_const 2).max continuous_const
    · exact continuous_const
    · exact (hc 2).div_const 2
    · exact (hc 0).min (hc 1)
    · exact (((hc 1).sub (hc 0)).div_const 2).max continuous_const
  have hinj : Function.Injective fun y : stdSimplex ℝ (Fin 3) =>
      (⟨![max ((y.1 0 - y.1 1) / 2) 0, 1 / 2, y.1 2 / 2, min (y.1 0) (y.1 1),
        max ((y.1 1 - y.1 0) / 2) 0], hmem y⟩ : ↥twoTetrahedra.stdRealization) := by
    intro y z h
    have h' := congrArg Subtype.val h
    have e0 : max ((y.1 0 - y.1 1) / 2) 0 = max ((z.1 0 - z.1 1) / 2) 0 := congrFun h' 0
    have e2 : y.1 2 / 2 = z.1 2 / 2 := congrFun h' 2
    have e3 : min (y.1 0) (y.1 1) = min (z.1 0) (z.1 1) := congrFun h' 3
    have e4 : max ((y.1 1 - y.1 0) / 2) 0 = max ((z.1 1 - z.1 0) / 2) 0 := congrFun h' 4
    have hys := y.2.2
    have hzs := z.2.2
    rw [Fin.sum_univ_three] at hys hzs
    have key : y.1 0 = z.1 0 ∧ y.1 1 = z.1 1 := by
      rcases le_total (y.1 0) (y.1 1) with hy | hy <;>
        rcases le_total (z.1 0) (z.1 1) with hz | hz
      · rw [min_eq_left hy, min_eq_left hz] at e3
        exact ⟨e3, by linarith⟩
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)] at e0
        rw [max_eq_left (by linarith), max_eq_right (by linarith)] at e4
        rw [min_eq_left hy, min_eq_right hz] at e3
        exact ⟨by linarith, by linarith⟩
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)] at e0
        rw [max_eq_right (by linarith), max_eq_left (by linarith)] at e4
        rw [min_eq_right hy, min_eq_left hz] at e3
        exact ⟨by linarith, by linarith⟩
      · rw [min_eq_right hy, min_eq_right hz] at e3
        exact ⟨by linarith, e3⟩
    apply Subtype.ext
    funext i
    fin_cases i
    · exact key.1
    · exact key.2
    · change y.1 2 = z.1 2
      linarith
  have hrange : range (fun y : stdSimplex ℝ (Fin 3) =>
      (⟨![max ((y.1 0 - y.1 1) / 2) 0, 1 / 2, y.1 2 / 2, min (y.1 0) (y.1 1),
        max ((y.1 1 - y.1 0) / 2) 0], hmem y⟩ : ↥twoTetrahedra.stdRealization)) =
      {x | x.1 1 = 1 / 2} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      rfl
    · intro hx
      change x.1 1 = 1 / 2 at hx
      obtain ⟨⟨hnn, hsum⟩, h04⟩ := mem_realization_twoTetrahedra.mp x.2
      rw [Fin.sum_univ_five] at hsum
      have h0 := hnn 0; have h2 := hnn 2; have h3 := hnn 3; have h4 := hnn 4
      refine ⟨⟨![x.1 3 + 2 * x.1 0, x.1 3 + 2 * x.1 4, 2 * x.1 2], fun i => ?_, ?_⟩, ?_⟩
      · fin_cases i
        · change 0 ≤ x.1 3 + 2 * x.1 0
          linarith
        · change 0 ≤ x.1 3 + 2 * x.1 4
          linarith
        · change 0 ≤ 2 * x.1 2
          linarith
      · rw [Fin.sum_univ_three]
        change x.1 3 + 2 * x.1 0 + (x.1 3 + 2 * x.1 4) + 2 * x.1 2 = 1
        linarith
      · apply Subtype.ext
        funext i
        fin_cases i
        · change max ((x.1 3 + 2 * x.1 0 - (x.1 3 + 2 * x.1 4)) / 2) 0 = x.1 0
          rcases h04 with h | h
          · rw [h, max_eq_right (by linarith)]
          · rw [h, max_eq_left (by linarith)]
            ring
        · exact hx.symm
        · change 2 * x.1 2 / 2 = x.1 2
          ring
        · change min (x.1 3 + 2 * x.1 0) (x.1 3 + 2 * x.1 4) = x.1 3
          rcases h04 with h | h
          · rw [h, min_eq_left (by linarith)]
            ring
          · rw [h, min_eq_right (by linarith)]
            ring
        · change max ((x.1 3 + 2 * x.1 4 - (x.1 3 + 2 * x.1 0)) / 2) 0 = x.1 4
          rcases h04 with h | h
          · rw [h, max_eq_left (by linarith)]
            ring
          · rw [h, max_eq_right (by linarith)]
  rw [← hrange]
  refine isProperDiscRel_range_of_stdSimplex hcont hinj fun y => ?_
  have h0 := y.2.1 0; have h1 := y.2.1 1; have h2 := y.2.1 2
  change ((1 : ℝ) / 2 = 0 ∨ y.1 2 / 2 = 0 ∨ min (y.1 0) (y.1 1) = 0) ↔ _
  constructor
  · rintro (h | h | h)
    · norm_num at h
    · exact ⟨2, by linarith⟩
    · rcases le_total (y.1 0) (y.1 1) with hle | hle
      · rw [min_eq_left hle] at h
        exact ⟨0, h⟩
      · rw [min_eq_right hle] at h
        exact ⟨1, h⟩
  · rintro ⟨i, hi⟩
    fin_cases i
    · right; right
      exact le_antisymm (by rw [← hi]; exact min_le_left _ _) (le_min h0 h1)
    · right; right
      exact le_antisymm (by rw [← hi]; exact min_le_right _ _) (le_min h0 h1)
    · right; left
      change y.1 2 = 0 at hi
      rw [hi]
      norm_num

end NormalSurface

end TwoTetrahedra

section ConnectedPieces

/-!
## Connected components of a subset, as a family of sets

The connected components of a subset `A` of a space, taken as subsets of the space, form the
family `{δ | ∃ x ∈ A, δ = connectedComponentIn A x}`.
-/

open Set

namespace NormalSurface

/-- The connected components of a nonempty connected set: the set itself. -/
theorem setOf_connectedComponentIn_eq_singleton {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : IsPreconnected A) (hne : A.Nonempty) :
    {δ : Set X | ∃ x ∈ A, δ = connectedComponentIn A x} = {A} := by
  ext δ
  simp only [mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hA.connectedComponentIn hx
  · rintro rfl
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hx, (hA.connectedComponentIn hx).symm⟩

/-- In a finite union of closed connected sets of which any two that meet are equal, the
connected component of a point is the member that contains it. -/
theorem connectedComponentIn_sUnion_eq {X : Type*} [TopologicalSpace X] {P : Set (Set X)}
    (hP : P.Finite) (hclosed : ∀ C ∈ P, IsClosed C) (hconn : ∀ C ∈ P, IsPreconnected C)
    (hdisj : ∀ C ∈ P, ∀ C' ∈ P, (C ∩ C').Nonempty → C = C') {C : Set X} (hC : C ∈ P) {x : X}
    (hx : x ∈ C) : connectedComponentIn (⋃₀ P) x = C := by
  have hxP : x ∈ ⋃₀ P := mem_sUnion.mpr ⟨C, hC, hx⟩
  refine Subset.antisymm ?_ ((hconn C hC).subset_connectedComponentIn hx (subset_sUnion_of_mem hC))
  have hD : IsClosed (⋃₀ (P \ {C})) := by
    rw [sUnion_eq_biUnion]
    exact (hP.subset sdiff_subset).isClosed_biUnion fun D hD => hclosed D hD.1
  have hcover : connectedComponentIn (⋃₀ P) x ⊆ C ∪ ⋃₀ (P \ {C}) := by
    intro y hy
    obtain ⟨D, hDP, hyD⟩ := mem_sUnion.mp (connectedComponentIn_subset _ _ hy)
    by_cases hDC : D = C
    · exact Or.inl (hDC ▸ hyD)
    · exact Or.inr (mem_sUnion.mpr ⟨D, ⟨hDP, hDC⟩, hyD⟩)
  have hempty : C ∩ ⋃₀ (P \ {C}) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro y ⟨hyC, hyD⟩
    obtain ⟨D, ⟨hDP, hDC⟩, hyD⟩ := mem_sUnion.mp hyD
    exact hDC (hdisj D hDP C hC ⟨y, hyD, hyC⟩)
  rcases (isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_connectedComponentIn) C _
    (hclosed C hC) hD hcover (by rw [hempty, inter_empty]) with h | h
  · exact h
  · exact absurd (show x ∈ C ∩ ⋃₀ (P \ {C}) from ⟨hx, h (mem_connectedComponentIn hxP)⟩)
      (by rw [hempty]; exact notMem_empty x)

end NormalSurface

end ConnectedPieces
