/-
Smooth families of Riemann surfaces with open boundary over extended simplices.
-/
import Canon.StatementNotions.OpenModuli.OpenClosedFamily

/-!
# Families of Riemann surfaces with open boundary

A singular simplex of the moduli space of Riemann surfaces with open boundary is a smooth family
of such surfaces over an extended simplex.  The family is given by one smooth surface with
complex structures on it that vary with the parameter.

An open boundary interval comes with a holomorphic collar, a strip that runs out of the surface at
the interval.  The model of the collar is the half-annulus `1 < |z| < 8` in the upper half-plane,
which the logarithm makes a flat strip.  Incoming and outgoing collars may overlap: the thinnest
strip is a single collar, incoming and outgoing at once, and gluing along collars leaves every
surface glued to it unchanged.

## Main definitions

* `StatementNotions.OpenModuli.SurfaceFamily α β n`: families of surfaces from `α` to `β`.
* `StatementNotions.OpenModuli.SurfaceFamily.IsIso`: their isomorphisms.
* `StatementNotions.OpenModuli.SurfaceFamily.IsComposite`: the surfaces glued from two others.
* `StatementNotions.OpenModuli.SurfaceFamily.IsUnion`: disjoint unions.
* `StatementNotions.OpenModuli.SurfaceFamily.IsStrip`: the thinnest strips.
-/

open ChainFactorization Set Filter Topology Function TopologicalSpace
open scoped Manifold ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

/-- The absolute value of a point of the half-annulus. -/
def radius (z : halfAnnulus) : ℝ := ‖z.1.1‖

variable {L : Type u}

/-- A smooth family, over the extended simplex of dimension `n`, of Riemann surfaces with incoming
open boundaries `α`, outgoing open boundaries `β` and no closed boundaries, whose free boundaries
are labelled by D-branes.  The surfaces may be disconnected; every component has free boundary. -/
structure SurfaceFamily (α β : OpenClosedBoundary L) (n : ℕ) where
  numClosed_in : α.numClosed = 0
  numClosed_out : β.numClosed = 0
  /-- The smooth surface under all members of the family. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [chartedSpace : ChartedSpace (EuclideanHalfSpace 2) carrier]
  [isManifold : IsManifold (𝓡∂ 2) ∞ carrier]
  [t2Space : T2Space carrier]
  /-- The complex structures. -/
  J : ExtendedSimplex n → ∀ x : carrier, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x
  isComplexFamily : IsComplexFamily J
  /-- The collars of the incoming boundaries; they run out of the surface as `|z|` tends to `1`. -/
  incoming : Fin α.numOpen → ExtendedSimplex n → halfAnnulus → carrier
  isCollar_incoming : ∀ i, IsCollar J (incoming i) {z | radius z < 2}
  tendsto_incoming : ∀ i b, Tendsto (incoming i b) (comap radius (𝓝[>] 1)) (cocompact carrier)
  incoming_ne : ∀ i i', i ≠ i' → ∀ b z z', incoming i b z ≠ incoming i' b z'
  /-- The collars of the outgoing boundaries; they run out of the surface as `|z|` tends to `8`. -/
  outgoing : Fin β.numOpen → ExtendedSimplex n → halfAnnulus → carrier
  isCollar_outgoing : ∀ j, IsCollar J (outgoing j) {z | 4 < radius z}
  tendsto_outgoing : ∀ j b, Tendsto (outgoing j b) (comap radius (𝓝[<] 8)) (cocompact carrier)
  outgoing_ne : ∀ j j', j ≠ j' → ∀ b z z', outgoing j b z ≠ outgoing j' b z'
  /-- A strip does not have negative length. -/
  radius_le_radius : ∀ i j b z w, incoming i b z = outgoing j b w → radius w ≤ radius z
  isCompact_core : ∀ b, IsCompact ((⋃ i, incoming i b '' {z | radius z < 2}) ∪
    ⋃ j, outgoing j b '' {z | 4 < radius z})ᶜ
  nonempty_freeBoundary : ∀ x : carrier,
    (connectedComponent x ∩ (𝓡∂ 2).boundary carrier).Nonempty
  /-- The D-branes of the free boundaries. -/
  label : (𝓡∂ 2).boundary carrier → L
  isLocallyConstant_label : IsLocallyConstant label
  label_incoming : ∀ i b z (x : (𝓡∂ 2).boundary carrier),
    x.1 = incoming i b z → label x = if z.1.1 1 < 0 then α.src i else α.tgt i
  label_outgoing : ∀ j b z (x : (𝓡∂ 2).boundary carrier),
    x.1 = outgoing j b z → label x = if z.1.1 1 < 0 then β.src j else β.tgt j

namespace SurfaceFamily

variable {α α' β β' γ : OpenClosedBoundary L} {n : ℕ}

instance (X : SurfaceFamily α β n) : TopologicalSpace X.carrier := X.topologicalSpace

instance (X : SurfaceFamily α β n) : ChartedSpace (EuclideanHalfSpace 2) X.carrier := X.chartedSpace

instance (X : SurfaceFamily α β n) : IsManifold (𝓡∂ 2) ∞ X.carrier := X.isManifold

instance (X : SurfaceFamily α β n) : T2Space X.carrier := X.t2Space

/-- A smooth family of open embeddings of the members of `X` in those of `Y` that respects the
orientations given by the complex structures and the labels. -/
def IsSmoothEmbedding (X : SurfaceFamily α β n) (Y : SurfaceFamily α' β' n)
    (φ : ExtendedSimplex n → X.carrier → Y.carrier) : Prop :=
  IsEmbeddingFamily φ ∧
    (∀ b x v, ∃ s t : ℝ, 0 < t ∧ mfderiv (𝓡∂ 2) (𝓡∂ 2) (φ b) x (X.J b x v) =
      s • mfderiv (𝓡∂ 2) (𝓡∂ 2) (φ b) x v +
        t • Y.J b (φ b x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (φ b) x v)) ∧
    ∀ b (x : (𝓡∂ 2).boundary X.carrier) (y : (𝓡∂ 2).boundary Y.carrier),
      φ b x = y → Y.label y = X.label x

/-- The map `φ b` of members of `X` and `Y` is holomorphic at `x`. -/
def IsHolomorphicAt (X : SurfaceFamily α β n) (Y : SurfaceFamily α' β' n)
    (φ : ExtendedSimplex n → X.carrier → Y.carrier) (b : ExtendedSimplex n) (x : X.carrier) :
    Prop :=
  ∀ v, mfderiv (𝓡∂ 2) (𝓡∂ 2) (φ b) x (X.J b x v) =
    Y.J b (φ b x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (φ b) x v)

/-- A smooth family of holomorphic open embeddings of the members of `X` in those of `Y`. -/
def IsEmbedding (X : SurfaceFamily α β n) (Y : SurfaceFamily α' β' n)
    (φ : ExtendedSimplex n → X.carrier → Y.carrier) : Prop :=
  IsSmoothEmbedding X Y φ ∧ ∀ b x, IsHolomorphicAt X Y φ b x

/-- An isomorphism of families of surfaces: a smooth family of diffeomorphisms that respects
orientations, labels and collars and is holomorphic, except on discs and annuli without open
boundaries. -/
structure IsIso (X Y : SurfaceFamily α β n) (φ : ExtendedSimplex n → X.carrier → Y.carrier) :
    Prop where
  isSmoothEmbedding : IsSmoothEmbedding X Y φ
  surjective : ∀ b, Surjective (φ b)
  holomorphic : ∀ b x, ¬ IsExceptional x → IsHolomorphicAt X Y φ b x
  incoming : ∀ i b z, φ b (X.incoming i b z) = Y.incoming i b z
  outgoing : ∀ j b z, φ b (X.outgoing j b z) = Y.outgoing j b z

/-- `Z` is glued from `X` and `Y` along the outgoing collars of `X` and the incoming collars of
`Y`: the holomorphic embeddings `i` and `j` cover `Z` and overlap exactly in these collars. -/
structure IsComposite (X : SurfaceFamily α β n) (Y : SurfaceFamily β γ n)
    (Z : SurfaceFamily α γ n) (i : ExtendedSimplex n → X.carrier → Z.carrier)
    (j : ExtendedSimplex n → Y.carrier → Z.carrier) : Prop where
  left : IsEmbedding X Z i
  right : IsEmbedding Y Z j
  mem_range : ∀ b z, z ∈ range (i b) ∨ z ∈ range (j b)
  eq_iff : ∀ b x y, i b x = j b y ↔ ∃ k z, X.outgoing k b z = x ∧ Y.incoming k b z = y
  incoming : ∀ k b z, Z.incoming k b z = i b (X.incoming k b z)
  outgoing : ∀ k b z, Z.outgoing k b z = j b (Y.outgoing k b z)

/-- `Z` is the disjoint union of `X` and `Y`, whose boundaries are numbered in this order. -/
def IsUnion (X : SurfaceFamily α α' n) (Y : SurfaceFamily β β' n)
    (Z : SurfaceFamily (α.union β) (α'.union β') n)
    (i : ExtendedSimplex n → X.carrier → Z.carrier)
    (j : ExtendedSimplex n → Y.carrier → Z.carrier) : Prop :=
  IsEmbedding X Z i ∧ IsEmbedding Y Z j ∧ (∀ b z, z ∈ range (i b) ∨ z ∈ range (j b)) ∧
    (∀ b x y, i b x ≠ j b y) ∧
    (∀ b z, (fun k => Z.incoming k b z) =
      Fin.append (fun k => i b (X.incoming k b z)) fun k => j b (Y.incoming k b z)) ∧
    ∀ b z, (fun k => Z.outgoing k b z) =
      Fin.append (fun k => i b (X.outgoing k b z)) fun k => j b (Y.outgoing k b z)

/-- The members of `X` are unions of the thinnest strips: every component is a single collar,
incoming and outgoing at once, of the boundaries that `e` identifies. -/
def IsStrip (e : BoundaryIso α β) (X : SurfaceFamily α β n) : Prop :=
  (∀ k b z, X.outgoing (e.intervals k) b z = X.incoming k b z) ∧
    ∀ b x, ∃ k, x ∈ range (X.incoming k b)

end SurfaceFamily

end StatementNotions.OpenModuli

end
