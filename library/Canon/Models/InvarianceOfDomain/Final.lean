import Canon.Models.InvarianceOfDomain.Shapes
import Canon.Models.InvarianceOfDomain.Theorem
import Canon.Models.InvarianceOfDomain.Dimension
import Canon.Models.InvarianceOfDomain.Manifold
import Canon.Models.InvarianceOfDomain.Box
import Canon.Models.InvarianceOfDomain.HalfSpace
import Canon.Models.InvarianceOfDomain.LocalDegree

/-!
# Unconditional invariance of domain

Earlier files prove invariance of domain and its corollaries assuming that the homology of spheres
is known. That homology is computed in `shapes`, so the assumption can now be dropped. This file
records the resulting theorems for charted spaces, normed spaces, embedded boxes, and manifolds
with boundary.
-/

open Set
open scoped unitInterval Manifold

namespace InvarianceOfDomain

/-- Invariance of domain in dimension `d`, due to Brouwer. -/
theorem invarianceOfDomain (d : ℕ) :
    InvarianceOfDomainIn d := by
  apply invarianceOfDomain_of_shapes <;> exact shapes

/-- Spheres have the homology that `SphereLH` requires. -/
theorem sphereLH : SphereLH := by
  apply sphereLH_of_shapes <;> exact shapes

/-- The statement `LocalDegree` holds in every dimension. -/
theorem localDegree (d : ℕ) :
    LocalDegree d := by
  apply localDegree_of_invarianceOfDomainIn <;> apply invarianceOfDomain

/-- Between manifolds of equal dimension, injective maps are open. -/
theorem openMapManifold (d : ℕ) :
    OpenMapManifold d := by
  apply openMapManifold_of_invarianceOfDomainIn <;> apply invarianceOfDomain

section Charted

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F]

variable {X Y : Type}
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace Y] [ChartedSpace F Y]

/-- Let `X` and `Y` be charted on vector spaces of equal dimension. A map that is continuous and
injective on an open set of `X` has open image there. -/
theorem isOpen_image_of_charted
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {S : Set X} {g : X → Y} (hS : IsOpen S)
    (hcont : ContinuousOn g S) (hinj : S.InjOn g) :
    IsOpen (g '' S) := by
  have hdom := invarianceOfDomain (Module.finrank ℝ E)
  apply isOpen_image_of_charted_of_invarianceOfDomainIn hdom rfl hdim.symm <;>
    first
    | exact hS
    | exact hcont
    | exact hinj

/-- In the same setting, a map that is continuous and injective everywhere is open. -/
theorem isOpenMap_of_charted
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {g : X → Y} (hcont : Continuous g)
    (hinj : Function.Injective g) :
    IsOpenMap g := by
  intro S hS
  exact isOpen_image_of_charted hdim hS hcont.continuousOn hinj.injOn

end Charted

section Normed

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Invariance of domain for two vector spaces of equal dimension, each charted on itself. -/
theorem isOpen_image_of_injOn
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {S : Set E} {g : E → F} (hS : IsOpen S)
    (hcont : ContinuousOn g S) (hinj : S.InjOn g) :
    IsOpen (g '' S) :=
  isOpen_image_of_charted hdim hS hcont hinj

/-- Continuous injections between vector spaces of equal dimension are open maps. -/
theorem isOpenMap_of_injective
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {g : E → F} (hcont : Continuous g)
    (hinj : Function.Injective g) :
    IsOpenMap g := by
  intro S hS
  exact isOpen_image_of_injOn hdim hS hcont.continuousOn hinj.injOn

/-- Continuous injections between vector spaces of equal dimension are open embeddings. -/
theorem isOpenEmbedding_of_injective
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {f : E → F} (hcont : Continuous f)
    (hinj : Function.Injective f) :
    Topology.IsOpenEmbedding f := by
  apply isOpenEmbedding_of_injective_of_shapes shapes hdim <;>
    first
    | exact hcont
    | exact hinj

/-- If the map is only continuous and injective on an open set, its restriction to that set is an
open embedding. -/
theorem isOpenEmbedding_domRestrict
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {S : Set E} {g : E → F} (hS : IsOpen S)
    (hcont : ContinuousOn g S) (hinj : S.InjOn g) :
    Topology.IsOpenEmbedding
      (S.domRestrict g) := by
  apply isOpenEmbedding_domRestrict_of_shapes shapes hdim <;>
    first
    | exact hS
    | exact hcont
    | exact hinj

end Normed

/-- The interior of the half space is preserved, as stated in `HalfSpaceInterior`. -/
theorem halfSpaceInterior (d : ℕ) :
    HalfSpaceInterior d := by
  apply halfSpaceInterior_of_invarianceOfDomainIn <;> apply invarianceOfDomain

/-- The middle slice of an embedded box cuts it into two sides. -/
theorem boxSeparates (d : ℕ) :
    BoxSeparates d := by
  apply boxSeparates_of_invarianceOfDomainIn <;> apply invarianceOfDomain

/-- Separation by the middle slice, for a box of dimension three embedded in the product of an
open square and an interval. -/
theorem boxSeparates_square
    (β : C(Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1 × I,
      (Ioo (0 : ℝ) 1 × Ioo (0 : ℝ) 1) × I))
    (hβ : Function.Injective β) :
    let whole := β '' openBox
    let upper := β '' (openBox ∩ {p | 0 < (p.1 : ℝ)})
    let lower := β '' (openBox ∩ {p | (p.1 : ℝ) < 0})
    IsOpen whole ∧ IsOpen upper ∧ IsOpen lower ∧
      IsPathConnected upper ∧ IsPathConnected lower ∧
      Disjoint upper lower ∧
      whole \ β '' (openBox ∩ {p | (p.1 : ℝ) = 0}) = upper ∪ lower :=
  boxSeparates_square_of_invarianceOfDomainIn (invarianceOfDomain 3) β hβ

section HalfSpaceManifold

variable {n : ℕ} [NeZero n]
variable {X : Type*} [TopologicalSpace X]

/-- A point sent off the boundary hyperplane by one chart is sent off it by every other chart
around the point. -/
theorem halfSpace_pos_chart_of_pos_chart
    (φ ψ : OpenPartialHomeomorph X (EuclideanHalfSpace n))
    {p : X} (hφ : p ∈ φ.source) (hψ : p ∈ ψ.source)
    (hpos : 0 < (φ p).val 0) :
    0 < (ψ p).val 0 := by
  have hdom := invarianceOfDomain n
  apply halfSpace_pos_chart_of_pos_chart_of_invarianceOfDomainIn hdom φ ψ <;>
    first
    | exact hφ
    | exact hψ
    | exact hpos

variable
  [ChartedSpace (EuclideanHalfSpace n) X]

/-- Any chart around a point detects whether it is interior: its first coordinate is positive. -/
theorem isInteriorPoint_iff_of_mem_source
    (φ : OpenPartialHomeomorph X (EuclideanHalfSpace n))
    {p : X} (hφ : p ∈ φ.source) :
    (𝓡∂ n).IsInteriorPoint p ↔
      0 < (φ p).val 0 := by
  have hdom := invarianceOfDomain n
  apply isInteriorPoint_iff_of_mem_source_of_invarianceOfDomainIn hdom
  exact hφ

/-- Any chart around a point detects whether it is on the boundary: its first coordinate
vanishes. -/
theorem isBoundaryPoint_iff_of_mem_source
    (φ : OpenPartialHomeomorph X (EuclideanHalfSpace n))
    {p : X} (hφ : p ∈ φ.source) :
    (𝓡∂ n).IsBoundaryPoint p ↔
      (φ p).val 0 = 0 := by
  have hdom := invarianceOfDomain n
  apply isBoundaryPoint_iff_of_mem_source_of_invarianceOfDomainIn hdom
  exact hφ

/-- The interior points of a manifold with boundary form an open set. -/
theorem isOpen_interior_halfSpace :
    IsOpen ((𝓡∂ n).interior X) := by
  apply isOpen_interior_halfSpace_of_invarianceOfDomainIn <;> apply invarianceOfDomain

/-- The boundary points of a manifold with boundary form a closed set. -/
theorem isClosed_boundary_halfSpace :
    IsClosed ((𝓡∂ n).boundary X) := by
  apply isClosed_boundary_halfSpace_of_invarianceOfDomainIn <;> apply invarianceOfDomain

end HalfSpaceManifold

end InvarianceOfDomain
