/-
The middle disc of the cylinder `D² × [0, 1]`: a properly embedded disc parallel to the boundary.
-/
import Canon.Lemmas.Manifold3.BoundaryIncompressible
import Canon.Manifold3.Irreducible
import Canon.Manifold3.Incompressible
import Canon.Lemmas.Manifold3.LoopContractible
import Canon.Manifold3.BoundaryIncompressible
import Canon.Manifold3.BoundaryParallel
import Canon.TopManifold.Submanifold
import Canon.Lemmas.Manifold3.BicollarNhd
import Canon.Lemmas.Manifold3.SolidTorusChart
import Canon.Lemmas.Manifold3.BoundaryParallel
import Canon.Lemmas.Manifold3.Compressible
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.Manifold3.LevelTorus
import Canon.Lemmas.Manifold3.TwoSidedBasic
import Canon.Lemmas.Topology.BicollarSlice
import Canon.Lemmas.Topology.NotHomeomorph
import Canon.Lemmas.Surface.Circle
import Canon.Lemmas.TopManifold.Corner

/-!
# The boundary-parallel disc of the cylinder

The cylinder is `Metric.closedBall (0 : ℂ) 1 × unitInterval`, a 3-ball, with boundary the side
`∂D² × [0, 1]` together with the two ends.  Its middle disc `D² × {1/2}` has every property asked
of an essential surface except one: it is compact, connected, properly embedded, two-sided, bounds
no ball, satisfies the loop condition of incompressibility and is boundary-incompressible, but it
is a disc parallel to the boundary (push it up to the top end, its rim sliding along the side).
Such a disc is excluded from the incompressible surfaces.

All statements are in the namespace `Manifold3.BoundaryParallelDisc`, one for each property.

* `boundary`, `disc`: the boundary of the cylinder and its middle disc.
* `isCompact`, `isConnected`, `isProperSubmanifold`, `isBicollared`, `not_boundsBall`,
  `isLoopContractible`, `isBoundaryIncompressibleRel`: the properties shared with essential
  surfaces.
* `nonempty_homeomorph_closedBall`, `isBoundaryParallelRel`: it is a disc and is parallel to the
  boundary.
* `boundary_eq`: the set `boundary` is the boundary `TopManifold.boundary 3 _` of the cylinder as
  a topological manifold, the corner circles included.
* `isBoundaryParallel`, `isBoundaryIncompressible`: the two properties with respect to that
  boundary.
* `Manifold3.isTwoSidedRel_slice_unitInterval`: the middle slice `X × {1/2}` of any product
  `X × [0, 1]` is two-sided with respect to a boundary made of a side `B₀ × [0, 1]` and the two
  ends; `isTwoSided`: the middle disc is two-sided in the cylinder.
-/

open Metric Set Topology unitInterval

namespace Manifold3

namespace BoundaryParallelDisc

/-- The boundary of the cylinder `D² × [0, 1]`: the side `∂D² × [0, 1]` and the two ends
`D² × {0}` and `D² × {1}`. -/
def boundary : Set (closedBall (0 : ℂ) 1 × I) := {p | ‖(p.1 : ℂ)‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1}

/-- The middle disc `D² × {1/2}` of the cylinder `D² × [0, 1]`. -/
def disc : Set (closedBall (0 : ℂ) 1 × I) := {p | p.2 = midLevel}

/-- The middle level is not the bottom of the interval. -/
theorem midLevel_ne_zero : midLevel ≠ 0 := by
  intro h
  have h' : (1 / 2 : ℝ) = 0 := congrArg Subtype.val h
  norm_num at h'

/-- The middle level is not the top of the interval. -/
theorem midLevel_ne_one : midLevel ≠ 1 := by
  intro h
  have h' : (1 / 2 : ℝ) = 1 := congrArg Subtype.val h
  norm_num at h'

/-- A point of the middle disc lies on the boundary of the cylinder exactly when it lies on the
side: its first coordinate has norm one. -/
theorem mem_boundary_iff_of_mem_disc {p : closedBall (0 : ℂ) 1 × I} (hp : p ∈ disc) :
    p ∈ boundary ↔ ‖(p.1 : ℂ)‖ = 1 := by
  have hp' : p.2 = midLevel := hp
  constructor
  · rintro (h | h | h)
    · exact h
    · exact absurd (hp'.symm.trans h) midLevel_ne_zero
    · exact absurd (hp'.symm.trans h) midLevel_ne_one
  · exact fun h => Or.inl h

/-- The middle disc is compact. -/
theorem isCompact : IsCompact disc :=
  (isClosed_eq continuous_snd continuous_const).isCompact

/-- The middle disc is homeomorphic to the closed unit disc. -/
theorem nonempty_homeomorph_closedBall : Nonempty (disc ≃ₜ closedBall (0 : ℂ) 1) :=
  ⟨sliceUnitIntervalHomeomorph (closedBall (0 : ℂ) 1)⟩

/-- The middle disc is contractible. -/
theorem contractibleSpace : ContractibleSpace disc :=
  have := Circle.contractibleSpace_closedBall
  (sliceUnitIntervalHomeomorph (closedBall (0 : ℂ) 1)).contractibleSpace

/-- The middle disc is connected. -/
theorem isConnected : IsConnected disc := by
  have := contractibleSpace
  exact isConnected_iff_connectedSpace.2 inferInstance

/-- The unit interval has a chart into the real line at its middle point. -/
theorem exists_chart_midLevel :
    ∃ φ : OpenPartialHomeomorph I (EuclideanSpace ℝ (Fin 1)), midLevel ∈ φ.source := by
  have h := LevelTorus.isOpenEmbedding_arctanUnitInterval
  refine ⟨(h.toOpenPartialHomeomorph LevelTorus.arctanUnitInterval).symm.transHomeomorph
    TopManifold.realEuclidean, ?_⟩
  change midLevel ∈ (h.toOpenPartialHomeomorph LevelTorus.arctanUnitInterval).target
  rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]
  exact ⟨0, Subtype.ext LevelTorus.coe_arctanUnitInterval_zero⟩

/-- The middle disc is a proper `2`-dimensional submanifold of the cylinder, with charts into the
half-space along its rim. -/
theorem isProperSubmanifold : TopManifold.IsProperSubmanifold 3 2 disc := by
  have h : disc = univ ×ˢ {midLevel} := by
    ext p
    simp [disc]
  rw [h]
  exact isProperSubmanifold_closedBall_prod_singleton (m := 1) exists_chart_midLevel

/-- The middle disc is two-sided: it has a product neighbourhood `D² × [-1, 1]`. -/
theorem isBicollared :
    Topology.IsBicollared (Subtype.val : disc → closedBall (0 : ℂ) 1 × I) :=
  isBicollared_slice_unitInterval (closedBall (0 : ℂ) 1)

/-- The middle disc bounds no ball: a set that bounds a ball is a 2-sphere, and a disc is not. -/
theorem not_boundsBall : ¬ BoundsBall disc := by
  rintro ⟨f, hf, -, himg⟩
  have e1 : {x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} ≃ₜ disc :=
    (hf.comp IsEmbedding.subtypeVal).toHomeomorph.trans
      (Homeomorph.setCongr (by rw [range_comp, Subtype.range_coe, himg]))
  have e2 : {x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    { toFun := fun x => ⟨(x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1),
        mem_sphere_zero_iff_norm.2 x.2⟩
      invFun := fun y => ⟨⟨y, mem_closedBall_zero_iff.2 (mem_sphere_zero_iff_norm.1 y.2).le⟩,
        mem_sphere_zero_iff_norm.1 y.2⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact isEmpty_homeomorph_closedBall_sphere.false
    (((sliceUnitIntervalHomeomorph (closedBall (0 : ℂ) 1)).symm.trans e1.symm).trans e2)

/-- The boundary loop of every compressing disc of the middle disc is null-homotopic in it, as in
every disc. -/
theorem isLoopContractible : IsLoopContractible disc :=
  have := contractibleSpace
  isLoopContractible_of_contractibleSpace

/-- The middle disc satisfies the loop condition: every simple closed curve of a disc bounds a
disc in it. -/
theorem isLoopIncompressible : IsLoopIncompressible disc :=
  isLoopContractible.isLoopIncompressible_of_disc nonempty_homeomorph_closedBall

/-- The middle disc is parallel to the boundary: the upper half of the cylinder is a product
region from the disc to the top end, and over the rim it stays in the side. -/
theorem isBoundaryParallelRel : IsBoundaryParallelRel boundary disc := by
  have h : disc = {p : closedBall (0 : ℂ) 1 × I | (p.2 : ℝ) = 1 / 2} := by
    ext p
    exact ⟨fun hp => congrArg Subtype.val hp, fun hp => Subtype.ext hp⟩
  rw [h]
  refine isBoundaryParallelRel_slice boundary (1 / 2) (by norm_num) (by norm_num)
    (fun x => Or.inr (Or.inr rfl)) fun x t _ hx => ?_
  have hx' : ‖(x : ℂ)‖ = 1 := (mem_boundary_iff_of_mem_disc (p := (x, midLevel)) rfl).1 hx
  exact Or.inl hx'

/-- The rim `∂D² × {1/2}` of the middle disc, as a loop in the disc. -/
noncomputable def rim : C(Circle, disc) where
  toFun u := ⟨(Circle.toClosedBall u, midLevel), rfl⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _

/-- The part of the middle disc on the boundary of the cylinder, its rim, is path connected. -/
theorem isPathConnected_disc_inter_boundary :
    IsPathConnected {p : disc | (p : closedBall (0 : ℂ) 1 × I) ∈ boundary} := by
  have h : {p : disc | (p : closedBall (0 : ℂ) 1 × I) ∈ boundary} = range rim := by
    ext p
    constructor
    · intro hp
      have hp' : ‖(p.1.1 : ℂ)‖ = 1 := (mem_boundary_iff_of_mem_disc p.2).1 hp
      refine ⟨Circle.ofNormOne (p.1.1 : ℂ) hp', Subtype.ext (Prod.ext ?_ (Eq.symm p.2))⟩
      exact Circle.toClosedBall_ofNormOne p.1.1 hp'
    · rintro ⟨u, rfl⟩
      exact Or.inl (Circle.norm_coe u)
  rw [h]
  exact isPathConnected_range rim.continuous

/-- The middle disc is boundary-incompressible: every arc of the disc with end points on the rim
is homotopic, with fixed end points, to an arc of the rim. -/
theorem isBoundaryIncompressibleRel : IsBoundaryIncompressibleRel boundary disc := by
  intro x y α hx hy _
  have := contractibleSpace
  have hj : JoinedIn {p : disc | (p : closedBall (0 : ℂ) 1 × I) ∈ boundary} x y :=
    isPathConnected_disc_inter_boundary.joinedIn x hx y hy
  exact ⟨hj.somePath, hj.somePath_mem, SimplyConnectedSpace.paths_homotopic _ _⟩

/-- The boundary of the cylinder `D² × [0, 1]` as a topological 3-manifold is its side together
with its two ends; the points of the two corner circles are boundary points. -/
theorem boundary_eq : TopManifold.boundary 3 (closedBall (0 : ℂ) 1 × I) = boundary :=
  TopManifold.boundary_closedBall_prod_unitInterval

/-- The middle disc of the cylinder is parallel to the boundary of the cylinder. -/
theorem isBoundaryParallel : IsBoundaryParallel disc :=
  (isBoundaryParallel_iff_of_boundary_eq boundary_eq).2 isBoundaryParallelRel

/-- The middle disc of the cylinder is boundary-incompressible. -/
theorem isBoundaryIncompressible : IsBoundaryIncompressible disc :=
  isBoundaryIncompressibleRel.isBoundaryIncompressible_of_isProperSubmanifold isProperSubmanifold
    boundary_eq

end BoundaryParallelDisc

/-! ### Two-sidedness of the middle slice -/

/-- The middle slice `X × {1/2}` of `X × [0, 1]` is two-sided with respect to a boundary made of a
side `B₀ × [0, 1]` and the two ends: the bicollar `((x, 1/2), t) ↦ (x, 1/2 + t/4)` covers the
neighbourhood `X × (1/4, 3/4)` of the slice, it keeps the first coordinate, and it stays away from
the two ends. -/
theorem isTwoSidedRel_slice_unitInterval (X : Type*) [TopologicalSpace X] (B₀ : Set X) :
    IsTwoSidedRel {p : X × I | p.1 ∈ B₀ ∨ p.2 = 0 ∨ p.2 = 1} {p : X × I | p.2 = midLevel} := by
  have hmid : ∀ t : Icc (-1 : ℝ) 1, midSegment t ≠ 0 ∧ midSegment t ≠ 1 := by
    intro t
    have ht := t.2
    constructor
    · intro h
      have h' : 1 / 2 + (t : ℝ) / 4 = 0 := congrArg Subtype.val h
      linarith [ht.1]
    · intro h
      have h' : 1 / 2 + (t : ℝ) / 4 = 1 := congrArg Subtype.val h
      linarith [ht.2]
  refine isTwoSidedRel_of_isEmbedding
    (h := fun q : {p : X × I | p.2 = midLevel} × Icc (-1 : ℝ) 1 => (q.1.1.1, midSegment q.2))
    ?_ ?_ ?_ ?_
  · exact (IsEmbedding.id.prodMap isEmbedding_midSegment).comp
      ((sliceUnitIntervalHomeomorph X).isEmbedding.prodMap IsEmbedding.id)
  · intro x t ht
    refine Prod.ext rfl ?_
    have h1 : midSegment t = midLevel := Subtype.ext (by simp [midSegment, midLevel, ht])
    change midSegment t = x.1.2
    rw [h1]
    exact Eq.symm x.2
  · refine mem_nhdsSet_iff_exists.2
      ⟨{p : X × I | 1 / 4 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 3 / 4}, ?_, ?_, ?_⟩
    · exact (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).inter
        (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
    · intro p hp
      have hp' : p.2 = midLevel := hp
      have h2 : (p.2 : ℝ) = 1 / 2 := by rw [hp']; rfl
      constructor <;> rw [h2] <;> norm_num
    · rintro p ⟨h1, h2⟩
      refine ⟨(⟨(p.1, midLevel), rfl⟩, ⟨4 * ((p.2 : ℝ) - 1 / 2), by constructor <;> linarith⟩), ?_⟩
      refine Prod.ext rfl (Subtype.ext ?_)
      change 1 / 2 + 4 * ((p.2 : ℝ) - 1 / 2) / 4 = (p.2 : ℝ)
      ring
  · intro x t
    have hx : x.1.2 = midLevel := x.2
    have h0 : midLevel ≠ (0 : I) := BoundaryParallelDisc.midLevel_ne_zero
    have h1 : midLevel ≠ (1 : I) := BoundaryParallelDisc.midLevel_ne_one
    change (x.1.1 ∈ B₀ ∨ midSegment t = 0 ∨ midSegment t = 1) ↔
      (x.1.1 ∈ B₀ ∨ x.1.2 = 0 ∨ x.1.2 = 1)
    rw [hx]
    simp [hmid t, h0, h1]

/-- The middle disc is two-sided: it has the bicollar neighbourhood `D² × [1/4, 3/4]`, which meets
the boundary of the cylinder in the part of the side over the rim of the disc. -/
theorem BoundaryParallelDisc.isTwoSided : IsTwoSided BoundaryParallelDisc.disc :=
  (isTwoSidedRel_slice_unitInterval (closedBall (0 : ℂ) 1) {z | ‖(z : ℂ)‖ = 1}).isTwoSided
    BoundaryParallelDisc.boundary_eq

end Manifold3
