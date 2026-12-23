/-
Tori in products: level sets and their product neighbourhoods, the vertical torus over a
meridian of a one-holed torus, and a level set of codimension two.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.Manifold3.SliceSurface
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.Surface.Circle
import Canon.Lemmas.Topology.CircleMissesPoint
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.UnitInterval

/-!
# Tori in products

Six groups of lemmas on tori in products and in tube exteriors, used to test notions about tori
in 3-manifolds.

## Product neighbourhoods of level sets

The standard examples of tori in 3-manifolds are level sets `F × {y₀}` of a product `F × Y`, with
`F = Circle × Circle`.  All statements are in the namespace `Manifold3.TorusSlice`.

* A level set has a product neighbourhood: if `φ : ℝ → Y` is an open embedding, then
  `(x, t) ↦ (x, φ t)` is an open embedding of `F × ℝ` into `F × Y`, and it carries `F × {0}` onto
  the level set of `φ 0` (`isOpenEmbedding_prodMap_id`, `image_prodMap_id_zero`).
* The image of the level `F × {0}` under any map `c` is the range of `x ↦ c (x, 0)`
  (`image_level_zero`).
* The map `t ↦ Circle.exp (arctan t)` is such an open embedding of the line into the circle
  (`isOpenEmbedding_circle_exp_arctan`).

## The boundary of the ambient manifold

The boundary of a space is `TopManifold.boundary 3`.  All statements are in the namespace
`Manifold3.TorusBoundary`.

* `mem_boundary_iff_of_isEmbedding`: an embedding preserves and reflects boundary points at the
  points that it sends into the interior of its range.
* `boundary_torus_prod_real`, `boundary_complex_prod_circle`: the open thickened torus `T² × ℝ`
  and the open solid torus `ℂ × Circle` have empty boundary.
* `disjoint_range_boundary`, `disjoint_boundary_of_collar`: the image of an open embedding of
  `T² × ℝ` misses the boundary; so a torus with a product neighbourhood lies in the interior.
* `not_isBoundaryParallel_standardTorus`: the standard torus of `ℂ × Circle` is not parallel to
  the boundary, which is empty.
* `range_eq_of_range_subset`, `range_end_eq`: a torus embedded in a torus is the whole torus; so
  a product region that starts at a torus with a product neighbourhood and ends in an embedded
  torus ends on all of it.

## The exterior of a tube

Let `ν` be an embedding of the solid torus `S¹ × {‖z‖ ≤ 2}` into a Hausdorff 3-manifold `M`
without boundary.  The exterior of the tube `ν (S¹ × {‖z‖ ≤ 1})` is the complement of
`ν (S¹ × {‖z‖ < 1})`, with the subspace topology.  All statements are in the namespace
`Manifold3.TubeExterior`.

* `collar`: the map `((u, v), t) ↦ (u, (1 + t) v)` of `T² × [0, 1]` onto the part
  `1 ≤ ‖z‖ ≤ 2` of the solid torus, continuous and injective.
* `isOpen_image_norm_lt_two`: by invariance of domain, `ν (S¹ × {‖z‖ < 2})` is open in `M`.
* `boundary_exterior`: the boundary of the exterior is the torus `ν (S¹ × {‖z‖ = 1})`.
* `exists_isEmbedding_range_eq`: this torus is the range of an embedding of `Circle × Circle`
  into the exterior.

## Level sets of `F × Circle` and of `F × [0, 1]`

For a space `F` (in the applications the torus `Circle × Circle`) this part treats, in the
namespace `Manifold3.LevelTorus`,

* the level set `F × {1}` of `F × Circle`: it has a product neighbourhood and is a retract, hence
  incompressible (`exists_collar_level_circle`, `isLoopContractible_level`);
* the middle level `F × {1 / 2}` of `F × [0, 1]`: it has a product neighbourhood, is
  incompressible, misses the two ends `F × {0, 1}`, and is parallel to them through the product
  region `(x, t) ↦ (x, (1 + t) / 2)` (`exists_collar_level_half`, `isLoopIncompressible_level_half`,
  `disjoint_level_half_ends`, `isBoundaryParallelRel_level_half`);
* for the torus `F = Circle × Circle`, where the boundary of `F × Circle` is empty and that of
  `F × [0, 1]` consists of the two ends: the level torus of the 3-torus is not boundary parallel
  and the middle torus of the thickened torus is
  (`not_isBoundaryParallel_level_circle`, `isBoundaryParallel_level_half`).

## A torus that is not boundary parallel in a manifold with boundary

Let `Σ` be the torus `Circle × Circle` with the open square `{(u, v) | Re u < 0, Re v < 0}`
removed, a compact surface of genus one with one boundary circle, the boundary of the square.
The 3-manifold `Σ × Circle` has boundary torus `∂Σ × Circle`, the set of points with `Re u ≤ 0`
and `Re v ≤ 0`.  The curve `u = 1` of `Σ` is a meridian circle of the torus that misses the hole,
and `T = {u = 1}` is the vertical torus over it.  All statements are in the namespace
`Manifold3.HoledTorus`.

* `arc`, `isOpenEmbedding_arc`: the product neighbourhood `(v, t) ↦ (exp (i arctan t), v)` of the
  meridian in `Σ`.
* `exists_collar`: `T` is the middle level of a product neighbourhood.
* `disjoint_torus_boundary`: `T` misses the boundary.
* `isLoopContractible_torus`: `T` is a retract of `Σ × Circle`, hence incompressible.
* `not_isBoundaryParallelRel_torus`: `T` is not parallel to the boundary.  A product region from `T`
  into the boundary would deform the circle `v ↦ (1, v)` of `Σ`, which goes once around the
  second factor of the torus, into the boundary of the hole, where the second coordinate misses
  the point `1`; such a loop is null-homotopic in the circle.
* `boundary_subset`, `not_isBoundaryParallel_torus`: the boundary of `Σ × Circle` lies in
  `∂Σ × Circle`, so `T` is not boundary parallel.

## Level sets of codimension two

A subset with a product neighbourhood `F × ℝ` cuts that neighbourhood into two sides.  The level
set `F × {0}` of `F × ℂ` has codimension two and does not: removing the origin from a disc of `ℂ`
leaves it connected.  So `F × {0}` is the image of `F × {0}` under the embedding `(x, t) ↦ (x, t)`
of `F × ℝ`, but under no open embedding.  All statements are in the namespace
`Manifold3.CodimensionTwo`.

* `isPreconnected_ball_diff_zero`: a punctured disc of `ℂ` is connected.
* `not_exists_isOpenEmbedding_level_zero`: no open embedding of `F × ℝ` into `F × ℂ` carries
  `F × {0}` onto `F × {0}`, for `F` locally connected and not empty.
* `locallyConnectedSpace_torus`: the torus `Circle × Circle` is locally connected.
-/

open Topology unitInterval

namespace Manifold3

namespace TorusSlice

/-- The arc tangent is an open embedding of the real line into itself. -/
theorem isOpenEmbedding_arctan : IsOpenEmbedding Real.arctan := by
  have h : Real.arctan = Subtype.val ∘ Real.tanOrderIso.symm := by
    funext x
    have h1 : (Real.tanOrderIso (Real.tanOrderIso.symm x) : ℝ) = x := by simp
    have h2 : Real.tan (Real.tanOrderIso.symm x : ℝ) = x := h1
    have h3 := (Real.tanOrderIso.symm x).2
    change Real.arctan x = (Real.tanOrderIso.symm x : ℝ)
    rw [← h2, Real.arctan_tan h3.1 h3.2, h2]
  rw [h]
  exact (isOpen_Ioo.isOpenEmbedding_subtypeVal).comp
    Real.tanOrderIso.symm.toHomeomorph.isOpenEmbedding

/-- The map `t ↦ exp (i arctan t)` is an open embedding of the real line into the circle; its
image is the open half circle of points with positive real part, and `0` goes to `1`. -/
theorem isOpenEmbedding_circle_exp_arctan :
    IsOpenEmbedding fun t : ℝ => Circle.exp (Real.arctan t) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (Circle.exp.continuous.comp Real.continuous_arctan) ?_
    (Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.comp isOpenEmbedding_arctan.isOpenMap)
  intro s t hst
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hst
  have hs := Real.arctan_mem_Ioo s
  have ht := Real.arctan_mem_Ioo t
  have hpi := Real.pi_pos
  have hm0 : m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [hs.1, hs.2, ht.1, ht.2]
    · have h1 : (1 : ℝ) ≤ m := by exact_mod_cast Int.add_one_le_of_lt hgt
      nlinarith [hs.1, hs.2, ht.1, ht.2]
  rw [hm0] at hm
  simp only [Int.cast_zero, zero_mul, add_zero] at hm
  exact Real.arctan_injective hm

/-- The real part of `exp (i arctan t)` is positive. -/
theorem re_circle_exp_arctan_pos (t : ℝ) : 0 < (Circle.exp (Real.arctan t) : ℂ).re := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  exact Real.cos_arctan_pos t

variable {F Y : Type*} [TopologicalSpace F] [TopologicalSpace Y]

/-- If `φ` is an open embedding of the line into `Y`, then `(x, t) ↦ (x, φ t)` is an open
embedding of `F × ℝ` into `F × Y`. -/
theorem isOpenEmbedding_prodMap_id {φ : ℝ → Y} (hφ : IsOpenEmbedding φ) :
    IsOpenEmbedding (Prod.map id φ : F × ℝ → F × Y) :=
  IsOpenEmbedding.id.prodMap hφ

omit [TopologicalSpace F] [TopologicalSpace Y] in
/-- The map `(x, t) ↦ (x, φ t)` carries the level `t = 0` onto the level set of `φ 0`. -/
theorem image_prodMap_id_zero (φ : ℝ → Y) :
    (Prod.map id φ : F × ℝ → F × Y) '' {p | p.2 = 0} = {p | p.2 = φ 0} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hq' : q.2 = 0 := hq
    change φ q.2 = φ 0
    rw [hq']
  · intro hp
    have hp' : p.2 = φ 0 := hp
    exact ⟨(p.1, 0), rfl, Prod.ext rfl hp'.symm⟩

omit [TopologicalSpace F] in
/-- The image of the level `t = 0` of `F × ℝ` under a map `c` is the range of `x ↦ c (x, 0)`. -/
theorem image_level_zero {Z : Type*} (c : F × ℝ → Z) :
    c '' {p | p.2 = 0} = Set.range fun x => c (x, 0) := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp' : p.2 = 0 := hp
    exact ⟨p.1, by rw [← hp']⟩
  · rintro ⟨x, rfl⟩
    exact ⟨(x, 0), rfl, rfl⟩

end TorusSlice

namespace TorusBoundary

variable {n : ℕ} [NeZero n] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- An embedding preserves and reflects boundary points at the points that it sends into the
interior of its range. -/
theorem mem_boundary_iff_of_isEmbedding {f : X → Y} (hf : IsEmbedding f) {x : X}
    (hx : f x ∈ interior (Set.range f)) :
    f x ∈ TopManifold.boundary n Y ↔ x ∈ TopManifold.boundary n X := by
  have hW : IsOpen (f ⁻¹' interior (Set.range f)) := isOpen_interior.preimage hf.continuous
  have hg : IsOpenEmbedding (f ∘ (Subtype.val : f ⁻¹' interior (Set.range f) → X)) := by
    refine ⟨hf.comp IsEmbedding.subtypeVal, ?_⟩
    have hr : Set.range (f ∘ (Subtype.val : f ⁻¹' interior (Set.range f) → X)) =
        interior (Set.range f) := by
      rw [Set.range_comp, Subtype.range_coe, Set.image_preimage_eq_of_subset interior_subset]
    rw [hr]
    exact isOpen_interior
  have h1 := TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := n) hg ⟨x, hx⟩
  have h2 := TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := n)
    hW.isOpenEmbedding_subtypeVal ⟨x, hx⟩
  exact h1.trans h2.symm

/-- The open thickened torus `T² × ℝ` has empty boundary. -/
theorem boundary_torus_prod_real : TopManifold.boundary 3 ((Circle × Circle) × ℝ) = ∅ := by
  ext p
  have h := TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3)
    (TorusSlice.isOpenEmbedding_prodMap_id (F := Circle × Circle)
      TorusSlice.isOpenEmbedding_circle_exp_arctan) p
  rw [TopManifold.boundary_torus_prod_circle] at h
  simpa using h.symm

/-- The image of an open embedding of `T² × ℝ` misses the boundary: its points have charts into
`ℝ³`. -/
theorem disjoint_range_boundary {c : (Circle × Circle) × ℝ → X} (hc : IsOpenEmbedding c) :
    Disjoint (Set.range c) (TopManifold.boundary 3 X) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ hp
  have h := (TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3) hc p).1 hp
  rw [boundary_torus_prod_real] at h
  exact h

/-- A torus that is the middle level of a product neighbourhood misses the boundary. -/
theorem disjoint_boundary_of_collar {T : Set X}
    (h : ∃ c : (Circle × Circle) × ℝ → X, IsOpenEmbedding c ∧ c '' {p | p.2 = 0} = T) :
    Disjoint T (TopManifold.boundary 3 X) := by
  obtain ⟨c, hc, hT⟩ := h
  exact (disjoint_range_boundary hc).mono_left (hT ▸ Set.image_subset_range c _)

/-- The open solid torus `ℂ × S¹` has empty boundary. -/
theorem boundary_complex_prod_circle : TopManifold.boundary 3 (ℂ × Circle) = ∅ :=
  TopManifold.boundary_eq_empty_of_forall_exists_chart fun p =>
    TopManifold.exists_chart_prod (k := 2) (m := 1)
      ⟨Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph, Set.mem_univ _⟩
      (TopManifold.exists_chart_circle p.2)

/-- The standard torus of the open solid torus `ℂ × S¹` is not boundary parallel: there is no
boundary. -/
theorem not_isBoundaryParallel_standardTorus :
    ¬ IsBoundaryParallel {p : ℂ × Circle | ‖p.1‖ = 1} := by
  intro h
  have h' : IsBoundaryParallelRel (TopManifold.boundary 3 (ℂ × Circle))
      {p : ℂ × Circle | ‖p.1‖ = 1} := h
  rw [boundary_complex_prod_circle] at h'
  exact absurd h' (Slice.not_isBoundaryParallelRel_empty ⟨(1, 1), by simp⟩)

/-- A torus embedded in a torus is the whole torus: a continuous injective map of the torus into
the Set.range of an embedding of the torus is onto that range. -/
theorem range_eq_of_range_subset {e f : Circle × Circle → X} (he : IsEmbedding e)
    (hf : Continuous f) (hinj : Function.Injective f) (hsub : Set.range f ⊆ Set.range e) :
    Set.range f = Set.range e := by
  have hφ : ∀ x, ∃ y, e y = f x := fun x => hsub ⟨x, rfl⟩
  choose φ hφ using hφ
  have hφc : Continuous φ := by
    rw [he.continuous_iff]
    have : e ∘ φ = f := funext hφ
    rw [this]
    exact hf
  have hφi : Function.Injective φ := fun a b h => hinj (by rw [← hφ a, ← hφ b, h])
  have hopen : IsOpenMap φ :=
    Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin 2))
      (F := EuclideanSpace ℝ (Fin 2)) rfl (ι := id) continuous_id Function.injective_id
      TopManifold.exists_chart_circle_prod_circle
      TopManifold.exists_chart_circle_prod_circle hφc hφi
  have hr : Set.range φ = Set.univ :=
    IsClopen.eq_univ ⟨(isCompact_range hφc).isClosed, hopen.isOpen_range⟩
      ⟨φ (1, 1), Set.mem_range_self _⟩
  refine Set.Subset.antisymm hsub ?_
  rintro _ ⟨y, rfl⟩
  obtain ⟨x, rfl⟩ : y ∈ Set.range φ := hr ▸ Set.mem_univ y
  exact ⟨x, (hφ x).symm⟩

/-- A product region that starts at a torus with a product neighbourhood and ends in an embedded
torus ends on all of it. -/
theorem range_end_eq {e : Circle × Circle → X} (he : IsEmbedding e) {T : Set X}
    {c : (Circle × Circle) × ℝ → X} (hc : IsEmbedding c) (hT : c '' {p | p.2 = 0} = T)
    {h : T × I → X} (hh : IsEmbedding h) (h1 : ∀ s : T, h (s, 1) ∈ Set.range e) :
    Set.range (fun s : T => h (s, 1)) = Set.range e := by
  have hmem : ∀ x : Circle × Circle, c (x, 0) ∈ T := fun x => hT ▸ ⟨(x, 0), rfl, rfl⟩
  have hf : Continuous fun x : Circle × Circle => h (⟨c (x, 0), hmem x⟩, 1) :=
    hh.continuous.comp (Continuous.prodMk
      (Continuous.subtype_mk (hc.continuous.comp (by fun_prop)) _) continuous_const)
  have hinj : Function.Injective fun x : Circle × Circle => h (⟨c (x, 0), hmem x⟩, 1) := by
    intro x x' hxx
    have h2 := congrArg Prod.fst (hh.injective hxx)
    have h3 : c (x, 0) = c (x', 0) := congrArg Subtype.val h2
    exact congrArg Prod.fst (hc.injective h3)
  have hrange : Set.range (fun s : T => h (s, 1)) =
      Set.range fun x : Circle × Circle => h (⟨c (x, 0), hmem x⟩, 1) := by
    ext y
    constructor
    · rintro ⟨⟨s, hs⟩, rfl⟩
      rw [← hT] at hs
      obtain ⟨⟨x, t⟩, ht, rfl⟩ := hs
      have ht' : t = 0 := ht
      subst ht'
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨⟨c (x, 0), hmem x⟩, rfl⟩
  rw [hrange]
  refine range_eq_of_range_subset he hf hinj ?_
  rintro _ ⟨x, rfl⟩
  exact h1 _

end TorusBoundary

namespace TubeExterior

/-- The collar of the unit torus in the solid torus of radius `2`: the map
`((u, v), t) ↦ (u, (1 + t) v)` of the thickened torus `T² × [0, 1]`. -/
noncomputable def collar (p : (Circle × Circle) × I) : Circle × Metric.closedBall (0 : ℂ) 2 :=
  (p.1.1, ⟨((1 + (p.2 : ℝ) : ℝ) : ℂ) * (p.1.2 : ℂ), by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by linarith [p.2.2.1])]
    linarith [p.2.2.2]⟩)

/-- The collar at height `t` has second coordinate of norm `1 + t`. -/
theorem norm_collar (p : (Circle × Circle) × I) : ‖((collar p).2 : ℂ)‖ = 1 + (p.2 : ℝ) := by
  change ‖((1 + (p.2 : ℝ) : ℝ) : ℂ) * (p.1.2 : ℂ)‖ = _
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [p.2.2.1])]

/-- The collar is continuous. -/
theorem continuous_collar : Continuous collar := by
  refine Continuous.prodMk (by fun_prop) (Continuous.subtype_mk ?_ _)
  fun_prop

/-- The collar is injective. -/
theorem injective_collar : Function.Injective collar := by
  intro p q h
  have h1 : p.1.1 = q.1.1 := congrArg (fun x : Circle × Metric.closedBall (0 : ℂ) 2 => x.1) h
  have h2 : ((1 + (p.2 : ℝ) : ℝ) : ℂ) * (p.1.2 : ℂ) = ((1 + (q.2 : ℝ) : ℝ) : ℂ) * (q.1.2 : ℂ) :=
    congrArg (fun x : Circle × Metric.closedBall (0 : ℂ) 2 => (x.2 : ℂ)) h
  have h3 : (p.2 : ℝ) = q.2 := by
    have := norm_collar p
    rw [h] at this
    rw [norm_collar q] at this
    linarith
  have h4 : (p.1.2 : ℂ) = q.1.2 := by
    rw [h3] at h2
    have hne : ((1 + (q.2 : ℝ) : ℝ) : ℂ) ≠ 0 := by
      have : (0 : ℝ) < 1 + (q.2 : ℝ) := by linarith [q.2.2.1]
      exact_mod_cast this.ne'
    exact mul_left_cancel₀ hne h2
  exact Prod.ext (Prod.ext h1 (Circle.ext h4)) (Subtype.ext h3)

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {ν : Circle × Metric.closedBall (0 : ℂ) 2 → M}

/-- Every point of the open solid torus `S¹ × {‖z‖ < 2}` has a chart into `ℝ³`. -/
theorem exists_chart_openSolidTorus (p : Circle × Metric.ball (0 : ℂ) 2) :
    ∃ φ : OpenPartialHomeomorph (Circle × Metric.ball (0 : ℂ) 2) (EuclideanSpace ℝ (Fin 3)),
      p ∈ φ.source := by
  have : Nonempty (Metric.ball (0 : ℂ) 2) := ⟨p.2⟩
  exact TopManifold.exists_chart_prod (k := 1) (m := 2) (TopManifold.exists_chart_circle p.1)
    ⟨(IsOpenEmbedding.toOpenPartialHomeomorph _ Metric.isOpen_ball.isOpenEmbedding_subtypeVal).trans
      Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph, by simp⟩

omit [T2Space M] in
/-- Invariance of domain for a tube: an injective continuous map of the solid torus of radius `2`
into a 3-manifold sends the open solid torus onto an open set. -/
theorem isOpen_image_norm_lt_two (hν : Continuous ν) (hinj : Function.Injective ν) :
    IsOpen (ν '' {p | ‖(p.2 : ℂ)‖ < 2}) := by
  have hg : Continuous fun q : Circle × Metric.ball (0 : ℂ) 2 =>
      ν (q.1, ⟨q.2, Metric.ball_subset_closedBall q.2.2⟩) := hν.comp (by fun_prop)
  have hgi : Function.Injective fun q : Circle × Metric.ball (0 : ℂ) 2 =>
      ν (q.1, ⟨q.2, Metric.ball_subset_closedBall q.2.2⟩) := by
    intro a b h
    have h' := hinj h
    exact Prod.ext (congrArg (fun x : Circle × Metric.closedBall (0 : ℂ) 2 => x.1) h')
      (Subtype.ext (congrArg (fun x : Circle × Metric.closedBall (0 : ℂ) 2 => (x.2 : ℂ)) h'))
  have h := (Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin 3))
    (F := EuclideanSpace ℝ (Fin 3)) rfl (ι := id) continuous_id Function.injective_id
    exists_chart_openSolidTorus
    (fun q : M => ⟨chartAt (EuclideanSpace ℝ (Fin 3)) q, mem_chart_source _ q⟩) hg hgi).isOpen_range
  convert h using 1
  ext y
  constructor
  · rintro ⟨⟨u, z⟩, hz, rfl⟩
    exact ⟨(u, ⟨z, mem_ball_zero_iff.2 hz⟩), rfl⟩
  · rintro ⟨⟨u, z⟩, rfl⟩
    exact ⟨(u, ⟨z, Metric.ball_subset_closedBall z.2⟩), mem_ball_zero_iff.1 z.2, rfl⟩

/-- **The boundary of a tube exterior.**  Let `ν` be an embedding of the solid torus
`S¹ × {‖z‖ ≤ 2}` into a Hausdorff 3-manifold without boundary.  The boundary of the complement
of the open tube `ν (S¹ × {‖z‖ < 1})`, a space with the subspace topology, is the torus
`ν (S¹ × {‖z‖ = 1})`. -/
theorem boundary_exterior (hν : IsEmbedding ν) :
    TopManifold.boundary 3 ↥(ν '' {p | ‖(p.2 : ℂ)‖ < 1})ᶜ =
      Subtype.val ⁻¹' (ν '' {p | ‖(p.2 : ℂ)‖ = 1}) := by
  ext y
  constructor
  · intro hy
    by_contra hne
    have hclosed : IsClosed (ν '' {p | ‖(p.2 : ℂ)‖ ≤ 1}) := by
      have hc : IsClosed {p : Circle × Metric.closedBall (0 : ℂ) 2 | ‖(p.2 : ℂ)‖ ≤ 1} :=
        isClosed_le (by fun_prop) continuous_const
      exact (hc.isCompact.image hν.continuous).isClosed
    have hy' : (y : M) ∈ (ν '' {p | ‖(p.2 : ℂ)‖ ≤ 1})ᶜ := by
      rintro ⟨p, hp, hpy⟩
      have hp' : ‖(p.2 : ℂ)‖ ≤ 1 := hp
      rcases lt_or_eq_of_le hp' with h | h
      · exact y.2 ⟨p, h, hpy⟩
      · exact hne ⟨p, h, hpy⟩
    have hint : (Subtype.val : ↥(ν '' {p | ‖(p.2 : ℂ)‖ < 1})ᶜ → M) y ∈
        interior (Set.range (Subtype.val : ↥(ν '' {p | ‖(p.2 : ℂ)‖ < 1})ᶜ → M)) := by
      rw [Subtype.range_coe]
      refine mem_interior.2 ⟨_, ?_, hclosed.isOpen_compl, hy'⟩
      rintro x hx ⟨p, hp, rfl⟩
      have hp' : ‖(p.2 : ℂ)‖ < 1 := hp
      exact hx ⟨p, hp'.le, rfl⟩
    have h := (TorusBoundary.mem_boundary_iff_of_isEmbedding (n := 3) IsEmbedding.subtypeVal
      hint).2 hy
    rw [TopManifold.boundary_eq_empty_of_chartedSpace] at h
    exact h
  · rintro ⟨⟨u, z⟩, hz, hzy⟩
    have hz' : ‖(z : ℂ)‖ = 1 := hz
    have hmem : ∀ p : (Circle × Circle) × I,
        ν (collar p) ∈ (ν '' {p | ‖(p.2 : ℂ)‖ < 1})ᶜ := by
      rintro p ⟨q, hq, hqp⟩
      have h1 : q = collar p := hν.injective hqp
      have hq' : ‖(q.2 : ℂ)‖ < 1 := hq
      rw [h1, norm_collar] at hq'
      linarith [p.2.2.1]
    have hopen : IsOpen {p : (Circle × Circle) × I | p.2 ≠ 1} :=
      isOpen_compl_singleton.preimage continuous_snd
    let Γ : ↥{p : (Circle × Circle) × I | p.2 ≠ 1} → ↥(ν '' {p | ‖(p.2 : ℂ)‖ < 1})ᶜ :=
      fun p => ⟨ν (collar p), hmem p⟩
    have hΓemb : IsEmbedding Γ := by
      have h1 : IsEmbedding fun p : ↥{p : (Circle × Circle) × I | p.2 ≠ 1} => ν (collar p) :=
        hν.comp ((continuous_collar.isClosedEmbedding injective_collar).isEmbedding.comp
          IsEmbedding.subtypeVal)
      exact h1.codRestrict _ _
    have hΓrange : Set.range Γ = Subtype.val ⁻¹' (ν '' {p | ‖(p.2 : ℂ)‖ < 2}) := by
      ext x
      constructor
      · rintro ⟨p, rfl⟩
        refine ⟨collar p, ?_, rfl⟩
        change ‖((collar (p : (Circle × Circle) × I)).2 : ℂ)‖ < 2
        rw [norm_collar]
        have h1 : ((p : (Circle × Circle) × I).2 : ℝ) ≠ 1 := fun h => p.2 (Subtype.ext h)
        have h2 := (p : (Circle × Circle) × I).2.2.2
        have h3 : ((p : (Circle × Circle) × I).2 : ℝ) < 1 := lt_of_le_of_ne h2 h1
        linarith
      · rintro ⟨⟨a, w⟩, hw, hx⟩
        have hw' : ‖(w : ℂ)‖ < 2 := hw
        have hw1 : 1 ≤ ‖(w : ℂ)‖ := by
          by_contra hlt
          exact x.2 ⟨(a, w), not_le.1 hlt, hx⟩
        have hw0 : (w : ℂ) ≠ 0 := by
          intro h0
          rw [h0, norm_zero] at hw1
          linarith
        have hne : (‖(w : ℂ)‖ : ℂ) ≠ 0 := by
          have : (0 : ℝ) < ‖(w : ℂ)‖ := by linarith
          exact_mod_cast this.ne'
        let t : I := ⟨‖(w : ℂ)‖ - 1, by linarith, by linarith⟩
        have ht : t ≠ 1 := by
          intro h
          have : (t : ℝ) = 1 := congrArg Subtype.val h
          change ‖(w : ℂ)‖ - 1 = 1 at this
          linarith
        refine ⟨⟨((a, Circle.ofNonzero ⟨(w : ℂ), hw0⟩), t), ht⟩, Subtype.ext ?_⟩
        change ν (collar ((a, Circle.ofNonzero ⟨(w : ℂ), hw0⟩), t)) = x
        rw [← hx]
        congr 1
        refine Prod.ext rfl (Subtype.ext ?_)
        change ((1 + (‖(w : ℂ)‖ - 1) : ℝ) : ℂ) * ((w : ℂ) / (‖(w : ℂ)‖ : ℂ)) = w
        rw [show (1 + (‖(w : ℂ)‖ - 1) : ℝ) = ‖(w : ℂ)‖ by ring]
        field_simp
    have hΓ : IsOpenEmbedding Γ :=
      ⟨hΓemb, by
        rw [hΓrange]
        exact (isOpen_image_norm_lt_two hν.continuous hν.injective).preimage
          continuous_subtype_val⟩
    have hz0 : (z : ℂ) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hz'
      exact zero_ne_one hz'
    have hp₀ : Γ ⟨((u, Circle.ofNonzero ⟨(z : ℂ), hz0⟩), 0), zero_ne_one⟩ = y := by
      refine Subtype.ext ?_
      change ν (collar ((u, Circle.ofNonzero ⟨(z : ℂ), hz0⟩), 0)) = y
      rw [← hzy]
      congr 1
      refine Prod.ext rfl (Subtype.ext ?_)
      change ((1 + ((0 : I) : ℝ) : ℝ) : ℂ) * ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) = z
      rw [hz']
      simp
    rw [← hp₀, TopManifold.mem_boundary_iff_of_isOpenEmbedding hΓ,
      TopManifold.boundary_subtype_of_isOpen hopen, Set.mem_preimage,
      TopManifold.boundary_torus_prod_unitInterval]
    exact Or.inl rfl

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The boundary torus `ν (S¹ × {‖z‖ = 1})` of a tube exterior is an embedded torus: it is the
Set.range of the embedding `(u, v) ↦ ν (u, v)` of `Circle × Circle` into the exterior. -/
theorem exists_isEmbedding_range_eq (hν : IsEmbedding ν) :
    ∃ e : Circle × Circle → ↥(ν '' {p | ‖(p.2 : ℂ)‖ < 1})ᶜ, IsEmbedding e ∧
      Set.range e = Subtype.val ⁻¹' (ν '' {p | ‖(p.2 : ℂ)‖ = 1}) := by
  have hmem : ∀ x : Circle × Circle, ν (collar (x, 0)) ∈ (ν '' {p | ‖(p.2 : ℂ)‖ < 1})ᶜ := by
    rintro x ⟨q, hq, hqp⟩
    have h1 : q = collar (x, 0) := hν.injective hqp
    have hq' : ‖(q.2 : ℂ)‖ < 1 := hq
    rw [h1, norm_collar] at hq'
    simp at hq'
  refine ⟨fun x => ⟨ν (collar (x, 0)), hmem x⟩, ?_, ?_⟩
  · have h1 : IsEmbedding fun x : Circle × Circle => ν (collar (x, 0)) :=
      hν.comp ((continuous_collar.isClosedEmbedding injective_collar).isEmbedding.comp
        (isEmbedding_prodMkLeft (0 : I)))
    exact h1.codRestrict _ _
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨collar (x, 0), ?_, rfl⟩
      change ‖((collar (x, 0)).2 : ℂ)‖ = 1
      rw [norm_collar]
      simp
    · rintro ⟨⟨u, z⟩, hz, hzy⟩
      have hz' : ‖(z : ℂ)‖ = 1 := hz
      have hz0 : (z : ℂ) ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hz'
        exact zero_ne_one hz'
      refine ⟨(u, Circle.ofNonzero ⟨(z : ℂ), hz0⟩), Subtype.ext ?_⟩
      change ν (collar ((u, Circle.ofNonzero ⟨(z : ℂ), hz0⟩), 0)) = y
      rw [← hzy]
      congr 1
      refine Prod.ext rfl (Subtype.ext ?_)
      change ((1 + ((0 : I) : ℝ) : ℝ) : ℂ) * ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) = z
      rw [hz']
      simp

end TubeExterior

namespace LevelTorus

open TorusSlice

variable {F Y : Type*} [TopologicalSpace F] [TopologicalSpace Y]

/-- A level set `F × {y₀}` of a product `F × Y` is incompressible: it is a retract of the
product. -/
theorem isLoopContractible_level (y₀ : Y) : IsLoopContractible {p : F × Y | p.2 = y₀} :=
  Slice.isLoopContractible_of_retract (fun p => ⟨(p.1, y₀), rfl⟩)
    (Continuous.subtype_mk (by fun_prop) _) fun s => Subtype.ext (Prod.ext rfl s.2.symm)

/-- The level set `F × {y₀}` of `F × Y` is homeomorphic to `F`. -/
def levelHomeomorph (y₀ : Y) : {p : F × Y | p.2 = y₀} ≃ₜ F where
  toFun p := p.1.1
  invFun x := ⟨(x, y₀), rfl⟩
  left_inv p := Subtype.ext (Prod.ext rfl (Eq.symm p.2))
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := Continuous.subtype_mk (by fun_prop) _

/-- A level torus `T² × {y₀}` of a product `T² × Y` satisfies the loop condition: the boundary
circle of a compressing disc is null-homotopic in the torus, so it bounds a disc there. -/
theorem isLoopIncompressible_level (y₀ : Y) :
    IsLoopIncompressible {p : (Circle × Circle) × Y | p.2 = y₀} :=
  (isLoopContractible_level y₀).isLoopIncompressible_of_torus ⟨levelHomeomorph y₀⟩

/-- The level set `F × {1}` of `F × Circle` is the middle level of a product neighbourhood. -/
theorem exists_collar_level_circle :
    ∃ c : F × ℝ → F × Circle, IsOpenEmbedding c ∧ c '' {p | p.2 = 0} = {p | p.2 = 1} := by
  refine ⟨Prod.map id fun t : ℝ => Circle.exp (Real.arctan t),
    isOpenEmbedding_prodMap_id isOpenEmbedding_circle_exp_arctan, ?_⟩
  rw [image_prodMap_id_zero, Real.arctan_zero, Circle.exp_zero]

/-- The map `t ↦ 1 / 2 + arctan t / π` of the real line into the unit interval. -/
noncomputable def arctanUnitInterval (t : ℝ) : I :=
  ⟨1 / 2 + Real.arctan t / Real.pi, by
    have hpi := Real.pi_pos
    have h1 := Real.neg_pi_div_two_lt_arctan t
    have h2 := Real.arctan_lt_pi_div_two t
    have h3 : -(1 / 2) < Real.arctan t / Real.pi := by
      rw [lt_div_iff₀ hpi]
      linarith
    have h4 : Real.arctan t / Real.pi < 1 / 2 := by
      rw [div_lt_iff₀ hpi]
      linarith
    exact ⟨by linarith, by linarith⟩⟩

/-- The value of `arctanUnitInterval` as a real number. -/
theorem coe_arctanUnitInterval (t : ℝ) :
    (arctanUnitInterval t : ℝ) = 1 / 2 + Real.arctan t / Real.pi := rfl

/-- The map `arctanUnitInterval` sends `0` to the middle `1 / 2` of the unit interval. -/
theorem coe_arctanUnitInterval_zero : (arctanUnitInterval 0 : ℝ) = 1 / 2 := by
  rw [coe_arctanUnitInterval, Real.arctan_zero, zero_div, add_zero]

/-- The map `t ↦ 1 / 2 + arctan t / π` is an open embedding of the real line into the unit
interval, onto the open interval. -/
theorem isOpenEmbedding_arctanUnitInterval : IsOpenEmbedding arctanUnitInterval := by
  have hpi := Real.pi_pos
  have hc : Continuous arctanUnitInterval :=
    Continuous.subtype_mk (by have := Real.continuous_arctan; fun_prop) _
  have hinj : Function.Injective arctanUnitInterval := by
    intro s t hst
    have h := congrArg (Subtype.val : I → ℝ) hst
    rw [coe_arctanUnitInterval, coe_arctanUnitInterval] at h
    have h' : Real.arctan s / Real.pi = Real.arctan t / Real.pi := by linarith
    rw [div_left_inj' hpi.ne'] at h'
    exact Real.arctan_injective h'
  rw [isOpenEmbedding_iff]
  constructor
  · -- the tangent gives a continuous left inverse
    let g : I → ℝ := fun y => Real.tan (Real.pi * ((y : ℝ) - 1 / 2))
    have hrange : Set.range arctanUnitInterval ⊆ {y : I | 0 < (y : ℝ) ∧ (y : ℝ) < 1} := by
      rintro _ ⟨t, rfl⟩
      have h1 := Real.neg_pi_div_two_lt_arctan t
      have h2 := Real.arctan_lt_pi_div_two t
      have h3 : -(1 / 2) < Real.arctan t / Real.pi := by
        rw [lt_div_iff₀ hpi]
        linarith
      have h4 : Real.arctan t / Real.pi < 1 / 2 := by
        rw [div_lt_iff₀ hpi]
        linarith
      exact ⟨by rw [coe_arctanUnitInterval]; linarith, by rw [coe_arctanUnitInterval]; linarith⟩
    have hleft : ∀ t, g (arctanUnitInterval t) = t := by
      intro t
      change Real.tan (Real.pi * ((arctanUnitInterval t : ℝ) - 1 / 2)) = t
      rw [coe_arctanUnitInterval]
      have : Real.pi * (1 / 2 + Real.arctan t / Real.pi - 1 / 2) = Real.arctan t := by
        field_simp
        ring
      rw [this, Real.tan_arctan]
    refine ⟨⟨?_⟩, hinj⟩
    refine le_antisymm hc.le_induced ?_
    -- the topology of the line is induced, since `g` restricted to the range is continuous
    intro U hU
    rw [isOpen_induced_iff]
    refine ⟨{y : I | 0 < (y : ℝ) ∧ (y : ℝ) < 1} ∩ g ⁻¹' U, ?_, ?_⟩
    · have hopen : IsOpen {y : I | 0 < (y : ℝ) ∧ (y : ℝ) < 1} :=
        (isOpen_lt continuous_const continuous_subtype_val).inter
          (isOpen_lt continuous_subtype_val continuous_const)
      have hg : ContinuousOn g {y : I | 0 < (y : ℝ) ∧ (y : ℝ) < 1} := by
        intro y hy
        have hcos : Real.cos (Real.pi * ((y : ℝ) - 1 / 2)) ≠ 0 := by
          apply ne_of_gt
          apply Real.cos_pos_of_mem_Ioo
          constructor
          · nlinarith [hy.1, hy.2]
          · nlinarith [hy.1, hy.2]
        have h1 : ContinuousAt (fun y : I => Real.pi * ((y : ℝ) - 1 / 2)) y := by fun_prop
        have h2 : ContinuousAt Real.tan (Real.pi * ((y : ℝ) - 1 / 2)) :=
          Real.continuousAt_tan.2 hcos
        exact (ContinuousAt.comp (f := fun y : I => Real.pi * ((y : ℝ) - 1 / 2))
          h2 h1).continuousWithinAt
      exact hg.isOpen_inter_preimage hopen hU
    · ext t
      simp only [Set.mem_preimage, Set.mem_inter_iff, hleft]
      exact ⟨fun h => h.2, fun h => ⟨hrange ⟨t, rfl⟩, h⟩⟩
  · have hrange : Set.range arctanUnitInterval = {y : I | 0 < (y : ℝ) ∧ (y : ℝ) < 1} := by
      ext y
      constructor
      · rintro ⟨t, rfl⟩
        have h1 := Real.neg_pi_div_two_lt_arctan t
        have h2 := Real.arctan_lt_pi_div_two t
        have h3 : -(1 / 2) < Real.arctan t / Real.pi := by
          rw [lt_div_iff₀ hpi]
          linarith
        have h4 : Real.arctan t / Real.pi < 1 / 2 := by
          rw [div_lt_iff₀ hpi]
          linarith
        exact ⟨by rw [coe_arctanUnitInterval]; linarith, by rw [coe_arctanUnitInterval]; linarith⟩
      · intro hy
        refine ⟨Real.tan (Real.pi * ((y : ℝ) - 1 / 2)), Subtype.ext ?_⟩
        rw [coe_arctanUnitInterval, Real.arctan_tan (by nlinarith [hy.1, hy.2])
          (by nlinarith [hy.1, hy.2])]
        field_simp
        ring
    rw [hrange]
    exact (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)

/-- The middle level `F × {1 / 2}` of `F × [0, 1]` is the middle level of a product
neighbourhood. -/
theorem exists_collar_level_half :
    ∃ c : F × ℝ → F × I, IsOpenEmbedding c ∧
      c '' {p | p.2 = 0} = {p : F × I | (p.2 : ℝ) = 1 / 2} := by
  refine ⟨Prod.map id arctanUnitInterval,
    isOpenEmbedding_prodMap_id isOpenEmbedding_arctanUnitInterval, ?_⟩
  rw [image_prodMap_id_zero]
  ext p
  constructor
  · intro hp
    have hp' : p.2 = arctanUnitInterval 0 := hp
    change (p.2 : ℝ) = 1 / 2
    rw [hp', coe_arctanUnitInterval_zero]
  · intro hp
    have hp' : (p.2 : ℝ) = 1 / 2 := hp
    change p.2 = arctanUnitInterval 0
    exact Subtype.ext (by rw [hp', coe_arctanUnitInterval_zero])

/-- The middle torus of `T² × [0, 1]` satisfies the loop condition. -/
theorem isLoopIncompressible_level_half :
    IsLoopIncompressible {p : (Circle × Circle) × I | (p.2 : ℝ) = 1 / 2} := by
  have h : {p : (Circle × Circle) × I | (p.2 : ℝ) = 1 / 2} =
      {p : (Circle × Circle) × I | p.2 = ⟨1 / 2, by norm_num, by norm_num⟩} := by
    ext p
    exact ⟨fun hp => Subtype.ext hp, fun hp => congrArg Subtype.val hp⟩
  rw [h]
  exact isLoopIncompressible_level _

omit [TopologicalSpace F] in
/-- The middle level of `F × [0, 1]` misses the two ends. -/
theorem disjoint_level_half_ends :
    Disjoint {p : F × I | (p.2 : ℝ) = 1 / 2} {p : F × I | p.2 = 0 ∨ p.2 = 1} := by
  rw [Set.disjoint_left]
  intro p hp hq
  have hp' : (p.2 : ℝ) = 1 / 2 := hp
  rcases hq with h | h
  · rw [h] at hp'
    norm_num at hp'
  · rw [h] at hp'
    norm_num at hp'

/-- The middle level `F × {1 / 2}` of `F × [0, 1]` is parallel to the ends `F × {0, 1}`: the
product region `(x, t) ↦ (x, (1 + t) / 2)` runs from it to the end `F × {1}`. -/
theorem isBoundaryParallelRel_level_half :
    IsBoundaryParallelRel {p : F × I | p.2 = 0 ∨ p.2 = 1} {p : F × I | (p.2 : ℝ) = 1 / 2} := by
  have hmem : ∀ t : I, (1 + (t : ℝ)) / 2 ∈ Set.Icc (0 : ℝ) 1 := fun t =>
    ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  let h : {p : F × I | (p.2 : ℝ) = 1 / 2} × I → F × I := fun q =>
    (q.1.1.1, ⟨(1 + (q.2 : ℝ)) / 2, hmem q.2⟩)
  let g : F × I → {p : F × I | (p.2 : ℝ) = 1 / 2} × I := fun p =>
    (⟨(p.1, ⟨1 / 2, by norm_num, by norm_num⟩), rfl⟩,
      Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (p.2 : ℝ) - 1))
  have hh : Continuous h := by
    refine Continuous.prodMk (by fun_prop) (Continuous.subtype_mk (by fun_prop) _)
  have hg : Continuous g := by
    refine Continuous.prodMk (Continuous.subtype_mk (by fun_prop) _) ?_
    exact continuous_projIcc.comp (by fun_prop)
  have hgh : Function.LeftInverse g h := by
    rintro ⟨⟨p, hp⟩, t⟩
    have hp' : (p.2 : ℝ) = 1 / 2 := hp
    refine Prod.ext (Subtype.ext (Prod.ext rfl (Subtype.ext hp'.symm))) ?_
    change Set.projIcc (0 : ℝ) 1 zero_le_one (2 * ((1 + (t : ℝ)) / 2) - 1) = t
    have : 2 * ((1 + (t : ℝ)) / 2) - 1 = t := by ring
    rw [this, Set.projIcc_val]
  refine ⟨h, hgh.isEmbedding hg hh, ?_, ?_, ?_⟩
  · rintro ⟨p, hp⟩
    have hp' : (p.2 : ℝ) = 1 / 2 := hp
    refine Prod.ext rfl (Subtype.ext ?_)
    change (1 + ((0 : I) : ℝ)) / 2 = (p.2 : ℝ)
    rw [hp']
    norm_num
  · rintro ⟨p, hp⟩
    right
    refine Subtype.ext ?_
    change (1 + ((1 : I) : ℝ)) / 2 = ((1 : I) : ℝ)
    norm_num
  · rintro ⟨p, hp⟩ hpB
    exact ((Set.disjoint_left.1 disjoint_level_half_ends) hp hpB).elim

/-- The middle torus `T² × {1 / 2}` of the thickened torus `T² × [0, 1]` is boundary parallel:
the boundary consists of the two ends. -/
theorem isBoundaryParallel_level_half :
    IsBoundaryParallel {p : (Circle × Circle) × I | (p.2 : ℝ) = 1 / 2} := by
  have h : IsBoundaryParallelRel {p : (Circle × Circle) × I | p.2 = 0 ∨ p.2 = 1}
      {p : (Circle × Circle) × I | (p.2 : ℝ) = 1 / 2} := isBoundaryParallelRel_level_half
  rw [← TopManifold.boundary_torus_prod_unitInterval] at h
  exact h

/-- The torus `T² × {1}` of the 3-torus `T² × S¹` is not boundary parallel: there is no
boundary. -/
theorem not_isBoundaryParallel_level_circle :
    ¬ IsBoundaryParallel {p : (Circle × Circle) × Circle | p.2 = 1} := by
  intro h
  have h' : IsBoundaryParallelRel (TopManifold.boundary 3 ((Circle × Circle) × Circle))
      {p : (Circle × Circle) × Circle | p.2 = 1} := h
  rw [TopManifold.boundary_torus_prod_circle] at h'
  exact absurd h' (Slice.not_isBoundaryParallelRel_empty ⟨((1, 1), 1), rfl⟩)

end LevelTorus

namespace HoledTorus

/-- The one-holed torus: the torus `Circle × Circle` without the open square of the points
`(u, v)` with `Re u < 0` and `Re v < 0`. -/
abbrev Surface : Type := {q : Circle × Circle // 0 ≤ (q.1 : ℂ).re ∨ 0 ≤ (q.2 : ℂ).re}

/-- The map `(v, t) ↦ (exp (i arctan t), v)` of `Circle × ℝ` into the one-holed torus, a
product neighbourhood of the meridian circle `u = 1`. -/
noncomputable def arc (p : Circle × ℝ) : Surface :=
  ⟨(Circle.exp (Real.arctan p.2), p.1), Or.inl (TorusSlice.re_circle_exp_arctan_pos p.2).le⟩

/-- The map `arc` is an open embedding of `Circle × ℝ` into the one-holed torus. -/
theorem isOpenEmbedding_arc : IsOpenEmbedding arc := by
  have hφ : IsOpenEmbedding fun t : ℝ => Circle.exp (Real.arctan t) :=
    TorusSlice.isOpenEmbedding_circle_exp_arctan
  have hopen : IsOpenMap fun p : Circle × ℝ => (Circle.exp (Real.arctan p.2), p.1) := by
    have h := (hφ.isOpenMap.prodMap (IsOpenMap.id (X := Circle))).comp
      (Homeomorph.prodComm Circle ℝ).isOpenMap
    have he : (fun p : Circle × ℝ => (Circle.exp (Real.arctan p.2), p.1)) =
        Prod.map (fun t : ℝ => Circle.exp (Real.arctan t)) id ∘ ⇑(Homeomorph.prodComm Circle ℝ) :=
      funext fun p => rfl
    rw [he]
    exact h
  have hcont : Continuous fun p : Circle × ℝ => (Circle.exp (Real.arctan p.2), p.1) := by
    have := hφ.continuous
    fun_prop
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (hcont.subtype_mk _) ?_
    (hopen.subtype_mk _)
  intro p q hpq
  have h := congrArg Subtype.val hpq
  have h1 : Circle.exp (Real.arctan p.2) = Circle.exp (Real.arctan q.2) := congrArg Prod.fst h
  have h2 : p.1 = q.1 := congrArg Prod.snd h
  exact Prod.ext h2 (hφ.injective h1)

/-- The vertical torus `{u = 1}` of `Σ × Circle` is the middle level of a product neighbourhood:
the map `((v, w), t) ↦ ((exp (i arctan t), v), w)` is an open embedding. -/
theorem exists_collar :
    ∃ c : (Circle × Circle) × ℝ → Surface × Circle, IsOpenEmbedding c ∧
      c '' {p | p.2 = 0} = {p : Surface × Circle | p.1.1.1 = 1} := by
  let e : (Circle × Circle) × ℝ ≃ₜ (Circle × ℝ) × Circle :=
    { toFun := fun q => ((q.1.1, q.2), q.1.2)
      invFun := fun q => ((q.1.1, q.2), q.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨Prod.map arc id ∘ e, (isOpenEmbedding_arc.prodMap IsOpenEmbedding.id).comp
    e.isOpenEmbedding, ?_⟩
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hq' : q.2 = 0 := hq
    change Circle.exp (Real.arctan q.2) = 1
    rw [hq', Real.arctan_zero, Circle.exp_zero]
  · intro hp
    have hp' : p.1.1.1 = 1 := hp
    refine ⟨((p.1.1.2, p.2), 0), rfl, Prod.ext (Subtype.ext (Prod.ext ?_ rfl)) rfl⟩
    change Circle.exp (Real.arctan 0) = p.1.1.1
    rw [hp', Real.arctan_zero, Circle.exp_zero]

/-- The vertical torus `{u = 1}` misses the boundary `{Re u ≤ 0, Re v ≤ 0}`. -/
theorem disjoint_torus_boundary :
    Disjoint {p : Surface × Circle | p.1.1.1 = 1}
      {p : Surface × Circle | (p.1.1.1 : ℂ).re ≤ 0 ∧ (p.1.1.2 : ℂ).re ≤ 0} := by
  rw [Set.disjoint_left]
  intro p hp hB
  have hp' : p.1.1.1 = 1 := hp
  have h1 : (p.1.1.1 : ℂ).re ≤ 0 := hB.1
  rw [hp'] at h1
  norm_num at h1

/-- The vertical torus `{u = 1}` is incompressible in `Σ × Circle`: the map
`((u, v), w) ↦ ((1, v), w)` retracts the manifold onto it. -/
theorem isLoopContractible_torus : IsLoopContractible {p : Surface × Circle | p.1.1.1 = 1} :=
  Slice.isLoopContractible_of_retract
    (fun p => ⟨(⟨(1, p.1.1.2), Or.inl (by simp)⟩, p.2), rfl⟩)
    (Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk (by fun_prop) _)
      (by fun_prop)) _)
    fun s => Subtype.ext (Prod.ext (Subtype.ext (Prod.ext s.2.symm rfl)) rfl)

/-- The vertical torus `{u = 1}` of `Σ × Circle` is a torus, with coordinates `(v, w)`. -/
noncomputable def torusHomeomorph : {p : Surface × Circle | p.1.1.1 = 1} ≃ₜ Circle × Circle where
  toFun p := (p.1.1.1.2, p.1.2)
  invFun q := ⟨(⟨(1, q.1), Or.inl (by simp)⟩, q.2), rfl⟩
  left_inv p := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext p.2.symm rfl)) rfl)
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun :=
    Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk (by fun_prop) _)
      (by fun_prop)) _

/-- The vertical torus `{u = 1}` satisfies the loop condition in `Σ × Circle`. -/
theorem isLoopIncompressible_torus : IsLoopIncompressible {p : Surface × Circle | p.1.1.1 = 1} :=
  isLoopContractible_torus.isLoopIncompressible_of_torus ⟨torusHomeomorph⟩

/-- The vertical torus `{u = 1}` of `Σ × Circle` is not parallel to the boundary
`{Re u ≤ 0, Re v ≤ 0}`. -/
theorem not_isBoundaryParallelRel_torus :
    ¬ IsBoundaryParallelRel {p : Surface × Circle | (p.1.1.1 : ℂ).re ≤ 0 ∧ (p.1.1.2 : ℂ).re ≤ 0}
      {p : Surface × Circle | p.1.1.1 = 1} := by
  rintro ⟨h, hh, h0, h1, -⟩
  have hc : Continuous h := hh.continuous
  -- the circle `v ↦ ((1, v), 1)` on the torus
  let s : C(Circle, {p : Surface × Circle | p.1.1.1 = 1}) :=
    ⟨fun v => ⟨(⟨(1, v), Or.inl (by simp)⟩, 1), rfl⟩,
      Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk (by fun_prop) _)
        (by fun_prop)) _⟩
  -- the second coordinate of the torus factor
  let π : C(Surface × Circle, Circle) := ⟨fun p => p.1.1.2, by fun_prop⟩
  -- the far end of the product region, seen in the second coordinate
  let γ : C(Circle, Circle) := ⟨fun v => π (h (s v, 1)), π.continuous.comp (hc.comp (by fun_prop))⟩
  have hγ : ∀ v, γ v ≠ 1 := by
    intro v hv
    have h2 : ((h (s v, 1)).1.1.2 : ℂ).re ≤ 0 := (h1 (s v)).2
    have h3 : (h (s v, 1)).1.1.2 = 1 := hv
    rw [h3] at h2
    norm_num at h2
  -- the product region gives a homotopy from the identity of the circle to `γ`
  let F : ContinuousMap.Homotopy (ContinuousMap.id Circle) γ :=
    { toFun := fun p => π (h (s p.2, p.1))
      continuous_toFun := π.continuous.comp (hc.comp (by fun_prop))
      map_zero_left := fun v => by
        change (h (s v, 0)).1.1.2 = v
        rw [h0 (s v)]
        rfl
      map_one_left := fun v => rfl }
  obtain ⟨y, hy⟩ := Circle.nullhomotopic_of_forall_ne γ 1 hγ
  exact Circle.not_nullhomotopic_id ⟨y, (ContinuousMap.Homotopic.trans ⟨F⟩ hy)⟩

/-- The boundary of `Σ × Circle` lies over the edge of the square: a point with `0 < Re u` or
`0 < Re v` has a neighbourhood that is open in the 3-torus. -/
theorem boundary_subset :
    TopManifold.boundary 3 (Surface × Circle) ⊆
      {p | (p.1.1.1 : ℂ).re ≤ 0 ∧ (p.1.1.2 : ℂ).re ≤ 0} := by
  intro p hp
  by_contra hne
  have hf : IsEmbedding
      (Prod.map Subtype.val id : Surface × Circle → (Circle × Circle) × Circle) :=
    IsEmbedding.subtypeVal.prodMap IsEmbedding.id
  have hx : Prod.map Subtype.val id p ∈ interior
      (Set.range (Prod.map Subtype.val id : Surface × Circle → (Circle × Circle) × Circle)) := by
    refine mem_interior.2
      ⟨{q : (Circle × Circle) × Circle | 0 < (q.1.1 : ℂ).re ∨ 0 < (q.1.2 : ℂ).re}, ?_, ?_, ?_⟩
    · intro q hq
      exact ⟨(⟨q.1, hq.imp le_of_lt le_of_lt⟩, q.2), rfl⟩
    · have h1 : Continuous fun q : (Circle × Circle) × Circle => (q.1.1 : ℂ).re := by fun_prop
      have h2 : Continuous fun q : (Circle × Circle) × Circle => (q.1.2 : ℂ).re := by fun_prop
      exact (isOpen_lt continuous_const h1).union (isOpen_lt continuous_const h2)
    · by_contra h
      exact hne (by
        simp only [Set.mem_ofPred_eq, not_or, not_lt] at h
        exact h)
  have h := (TorusBoundary.mem_boundary_iff_of_isEmbedding (n := 3) hf hx).2 hp
  rw [TopManifold.boundary_torus_prod_circle] at h
  exact h

/-- The vertical torus `{u = 1}` of `Σ × Circle` is not boundary parallel. -/
theorem not_isBoundaryParallel_torus :
    ¬ IsBoundaryParallel {p : Surface × Circle | p.1.1.1 = 1} := by
  rintro ⟨h, hh, h0, h1, -⟩
  exact not_isBoundaryParallelRel_torus ⟨h, hh, h0, fun s => boundary_subset (h1 s),
    fun s hs => ((Set.disjoint_left.1 disjoint_torus_boundary) s.2 hs).elim⟩

end HoledTorus

namespace CodimensionTwo

/-- A punctured disc of `ℂ` is connected: it is the image of the punctured plane under the map
`z ↦ r z / (1 + ‖z‖)`. -/
theorem isPreconnected_ball_diff_zero {r : ℝ} (hr : 0 < r) :
    IsPreconnected (Metric.ball (0 : ℂ) r \ {0}) := by
  have hconn : IsPreconnected ({0}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (0 : ℂ)).isPreconnected
  let f : ℂ → ℂ := fun z => ((r / (1 + ‖z‖) : ℝ) : ℂ) * z
  have hpos : ∀ z : ℂ, 0 < 1 + ‖z‖ := fun z => by positivity
  have hf : Continuous f := by
    refine Continuous.mul (Complex.continuous_ofReal.comp ?_) continuous_id
    exact continuous_const.div (by fun_prop) fun z => (hpos z).ne'
  have himage : f '' ({0}ᶜ : Set ℂ) = Metric.ball (0 : ℂ) r \ {0} := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : z ≠ 0 := hz
      have hnorm : ‖f z‖ = r / (1 + ‖z‖) * ‖z‖ := by
        change ‖((r / (1 + ‖z‖) : ℝ) : ℂ) * z‖ = _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (div_pos hr (hpos z))]
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, hnorm, div_mul_eq_mul_div, div_lt_iff₀ (hpos z)]
        nlinarith [norm_nonneg z]
      · change f z ≠ 0
        exact mul_ne_zero (by exact_mod_cast (div_pos hr (hpos z)).ne') hz'
    · rintro ⟨hw, hw0⟩
      have hw0' : w ≠ 0 := hw0
      have hwr : ‖w‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hw
      have hd : 0 < r - ‖w‖ := by linarith
      refine ⟨((1 / (r - ‖w‖) : ℝ) : ℂ) * w, ?_, ?_⟩
      · exact mul_ne_zero (by exact_mod_cast (one_div_pos.2 hd).ne') hw0'
      · have hn : ‖((1 / (r - ‖w‖) : ℝ) : ℂ) * w‖ = ‖w‖ / (r - ‖w‖) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hd)]
          field_simp
        change ((r / (1 + ‖((1 / (r - ‖w‖) : ℝ) : ℂ) * w‖) : ℝ) : ℂ) *
          (((1 / (r - ‖w‖) : ℝ) : ℂ) * w) = w
        rw [hn, ← mul_assoc, ← Complex.ofReal_mul]
        have h1 : r / (1 + ‖w‖ / (r - ‖w‖)) * (1 / (r - ‖w‖)) = 1 := by
          have h2 : 1 + ‖w‖ / (r - ‖w‖) = r / (r - ‖w‖) := by
            field_simp
            ring
          rw [h2]
          field_simp
        rw [h1, Complex.ofReal_one, one_mul]
  rw [← himage]
  exact hconn.image f hf.continuousOn

variable {F : Type*} [TopologicalSpace F]

/-- The level set `F × {0}` of `F × ℂ` has no product neighbourhood: no open embedding of `F × ℝ`
into `F × ℂ` carries `F × {0}` onto it.  Such a neighbourhood would be cut by the level set into
two sides, while a small product of a connected open set with a punctured disc stays connected
and meets both. -/
theorem not_exists_isOpenEmbedding_level_zero [LocallyConnectedSpace F] [Nonempty F] :
    ¬ ∃ c : F × ℝ → F × ℂ, IsOpenEmbedding c ∧ c '' {p | p.2 = 0} = {p : F × ℂ | p.2 = 0} := by
  rintro ⟨c, hc, hT⟩
  obtain ⟨y₀⟩ := ‹Nonempty F›
  -- the point `c (y₀, 0)` lies on the level set
  have hp : (c (y₀, 0)).2 = 0 := by
    have : c (y₀, 0) ∈ {p : F × ℂ | p.2 = 0} := hT ▸ ⟨(y₀, 0), rfl, rfl⟩
    exact this
  -- a point of the range off the level set comes from a level `t ≠ 0`
  have hoff : ∀ q : F × ℝ, (c q).2 = 0 → q.2 = 0 := by
    intro q hq
    have : c q ∈ c '' {p : F × ℝ | p.2 = 0} := by
      rw [hT]
      exact hq
    obtain ⟨q', hq', hqq⟩ := this
    rw [← hc.injective hqq]
    exact hq'
  -- a product neighbourhood `W × D` of the point inside the range
  obtain ⟨u, v, hu, hv, hxu, h0v, huv⟩ :=
    isOpen_prod_iff.1 hc.isOpen_range (c (y₀, 0)).1 (c (y₀, 0)).2 ⟨(y₀, 0), rfl⟩
  rw [hp] at h0v
  obtain ⟨r, hr, hrv⟩ := Metric.isOpen_iff.1 hv 0 h0v
  set W : Set F := connectedComponentIn u (c (y₀, 0)).1 with hW
  have hWopen : IsOpen W := hu.connectedComponentIn
  have hWu : W ⊆ u := connectedComponentIn_subset _ _
  have hxW : (c (y₀, 0)).1 ∈ W := mem_connectedComponentIn hxu
  have hWconn : IsPreconnected W := isPreconnected_connectedComponentIn
  -- the two sides
  have hpos : IsOpen (c '' {q : F × ℝ | 0 < q.2}) :=
    hc.isOpenMap _ (isOpen_lt continuous_const continuous_snd)
  have hneg : IsOpen (c '' {q : F × ℝ | q.2 < 0}) :=
    hc.isOpenMap _ (isOpen_lt continuous_snd continuous_const)
  have hdisj : Disjoint (c '' {q : F × ℝ | 0 < q.2}) (c '' {q : F × ℝ | q.2 < 0}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', hqq⟩
    have hq1 : 0 < q.2 := hq
    have hq2 : q'.2 < 0 := hq'
    rw [hc.injective hqq] at hq2
    linarith
  -- the punctured product neighbourhood is connected and covered by the two sides
  have hS : IsPreconnected (W ×ˢ (Metric.ball (0 : ℂ) r \ {0})) :=
    hWconn.prod (isPreconnected_ball_diff_zero hr)
  have hcover : W ×ˢ (Metric.ball (0 : ℂ) r \ {0}) ⊆
      c '' {q : F × ℝ | 0 < q.2} ∪ c '' {q : F × ℝ | q.2 < 0} := by
    rintro ⟨x, z⟩ ⟨hx, hz, hz0⟩
    have hz0' : z ≠ 0 := hz0
    obtain ⟨q, hq⟩ := huv (Set.mk_mem_prod (hWu hx) (hrv hz))
    have hq2 : q.2 ≠ 0 := by
      intro h0
      have : (c q).2 = 0 := by
        have : c q ∈ {p : F × ℂ | p.2 = 0} := hT ▸ ⟨q, h0, rfl⟩
        exact this
      rw [hq] at this
      exact hz0' this
    rcases lt_or_gt_of_ne hq2 with h | h
    · exact Or.inr ⟨q, h, hq⟩
    · exact Or.inl ⟨q, h, hq⟩
  -- the curve `t ↦ c (y₀, t)` enters the neighbourhood on both sides
  have hcont : Continuous fun t : ℝ => c (y₀, t) := hc.continuous.comp (by fun_prop)
  have hopen : IsOpen ((fun t : ℝ => c (y₀, t)) ⁻¹' (W ×ˢ Metric.ball (0 : ℂ) r)) :=
    (hWopen.prod Metric.isOpen_ball).preimage hcont
  have h0 : (0 : ℝ) ∈ (fun t : ℝ => c (y₀, t)) ⁻¹' (W ×ˢ Metric.ball (0 : ℂ) r) := by
    refine Set.mk_mem_prod hxW ?_
    rw [hp]
    exact Metric.mem_ball_self hr
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen 0 h0
  have hmem : ∀ t : ℝ, |t| < ε → t ≠ 0 →
      c (y₀, t) ∈ W ×ˢ (Metric.ball (0 : ℂ) r \ {0}) := by
    intro t ht ht0
    have h1 : c (y₀, t) ∈ W ×ˢ Metric.ball (0 : ℂ) r :=
      hball (by rwa [Metric.mem_ball, Real.dist_eq, sub_zero])
    refine ⟨h1.1, h1.2, fun h => ht0 (hoff (y₀, t) h)⟩
  have hmpos : c (y₀, ε / 2) ∈ W ×ˢ (Metric.ball (0 : ℂ) r \ {0}) :=
    hmem _ (by rw [abs_of_pos (by linarith)]; linarith) (by linarith)
  have hmneg : c (y₀, -(ε / 2)) ∈ W ×ˢ (Metric.ball (0 : ℂ) r \ {0}) :=
    hmem _ (by rw [abs_neg, abs_of_pos (by linarith)]; linarith) (by linarith)
  have hinpos : c (y₀, ε / 2) ∈ c '' {q : F × ℝ | 0 < q.2} :=
    ⟨(y₀, ε / 2), by change (0 : ℝ) < ε / 2; linarith, rfl⟩
  have hinneg : c (y₀, -(ε / 2)) ∈ c '' {q : F × ℝ | q.2 < 0} :=
    ⟨(y₀, -(ε / 2)), by change -(ε / 2) < (0 : ℝ); linarith, rfl⟩
  rcases hS.subset_or_subset hpos hneg hdisj hcover with h | h
  · exact Set.disjoint_left.1 hdisj (h hmneg) hinneg
  · exact Set.disjoint_left.1 hdisj hinpos (h hmpos)

/-- The torus `Circle × Circle` is locally connected. -/
theorem locallyConnectedSpace_torus : LocallyConnectedSpace (Circle × Circle) := by
  have : LocallyConnectedSpace Circle :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  infer_instance

end CodimensionTwo

end Manifold3
