/-
The twisted `I`-bundle over a manifold, built from its orientation double cover.
-/
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.UnitInterval

/-!
# The twisted `I`-bundle over a manifold

For a manifold `S` the orientation double cover `S'` is the space of the pairs of a point of `S`
and an orientation of the tangent space there; it maps to `S` by forgetting the orientation, and
reversing the orientation is an involution `τ` of `S'` over `S`.  The twisted `I`-bundle over `S`
is the quotient of `S' × [0, 1]` by the involution `(ξ, t) ↦ (τ ξ, 1 - t)`, which maps to `S`
with fibres copies of the interval.

Both are given as topological spaces, objects of `TopCat`, for a `C¹` manifold with corners `S`
modelled on `I : ModelWithCorners ℝ E H`, in the setting of `Manifold.Orientation`.

## Main definitions

* `Manifold.TwistedIBundle I S`: the twisted `I`-bundle over `S`.
* `Manifold.TwistedIBundle.mk`, `Manifold.TwistedIBundle.proj`: the quotient map from
  `S' × [0, 1]` and the bundle projection to `S`.
* `Manifold.TwistedIBundle.Cover I S`: the orientation double cover `S'` of `S`, with
  `Manifold.TwistedIBundle.Cover.mk`, `Manifold.TwistedIBundle.Cover.proj` and
  `Manifold.TwistedIBundle.Cover.deck`: its points, its projection to `S` and its deck
  involution.
-/

open scoped Manifold Topology
open Module

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (S : Type*) [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]

variable {I S} in
/-- The sheet through the pair `ξ = (x, o)` over a set `V` of points of `S`: the pairs `(y, o')`
with `y` in `V` for which the derivative at `y` of the change of coordinates from the preferred
chart at `y` to the preferred chart at `x` (Mathlib's `tangentCoordChange I y x y`) is a linear
isomorphism that carries the orientation `o'` to `o`. -/
def TwistedIBundle.Cover.sheet
    (ξ : Σ x : S, _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))) (V : Set S) :
    Set (Σ x : S, _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))) :=
  {η | η.1 ∈ V ∧ ∃ A : TangentSpace I η.1 ≃ₗ[ℝ] TangentSpace I ξ.1,
    (∀ v, A v = tangentCoordChange I η.1 ξ.1 η.1 v) ∧
      _root_.Orientation.map (Fin (finrank ℝ E)) A η.2 = ξ.2}

/-- The topology of the orientation double cover: a set `W` of pairs `(x, o)` is open when for
each of its members `ξ = (x, o)` it contains the sheet through `ξ` over some neighbourhood of
`x`. -/
@[instance_reducible]
def TwistedIBundle.Cover.topology :
    TopologicalSpace (Σ x : S, _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))) where
  IsOpen W := ∀ ξ ∈ W, ∃ V ∈ 𝓝 ξ.1, TwistedIBundle.Cover.sheet ξ V ⊆ W
  isOpen_univ _ _ := ⟨Set.univ, Filter.univ_mem, Set.subset_univ _⟩
  isOpen_inter W₁ W₂ h₁ h₂ ξ hξ := by
    obtain ⟨V₁, hV₁, hs₁⟩ := h₁ ξ hξ.1
    obtain ⟨V₂, hV₂, hs₂⟩ := h₂ ξ hξ.2
    exact ⟨V₁ ∩ V₂, Filter.inter_mem hV₁ hV₂, fun η hη =>
      ⟨hs₁ ⟨hη.1.1, hη.2⟩, hs₂ ⟨hη.1.2, hη.2⟩⟩⟩
  isOpen_sUnion 𝒲 h ξ hξ := by
    obtain ⟨W, hW, hξW⟩ := hξ
    obtain ⟨V, hV, hs⟩ := h W hW ξ hξW
    exact ⟨V, hV, fun η hη => ⟨W, hW, hs hη⟩⟩

/-- The orientation double cover `S'` of the manifold `S`: the topological space whose points are
the pairs `(x, o)` of a point `x` of `S` and an orientation `o` of the tangent space of `S` at
`x`, a local orientation of `S` at `x`.  A set of such pairs is open when with each `(x, o)` it
contains all the pairs `(y, o')` with `y` in some neighbourhood of `x` and `o'` the orientation
that agrees with `o` when both are read in the preferred chart at `x`.  When the model vector
space `E` is not finite-dimensional, the orientations are indexed by the empty type, and a local
orientation is a sign. -/
def TwistedIBundle.Cover : TopCat :=
  @TopCat.of (Σ x : S, _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E)))
    (TwistedIBundle.Cover.topology I S)

variable {I S}

/-- The point of the orientation double cover given by a point `x` of the manifold and a local
orientation `o` at `x`. -/
def TwistedIBundle.Cover.mk (x : S)
    (o : _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))) : TwistedIBundle.Cover I S :=
  (⟨x, o⟩ : Σ x : S, _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E)))

/-- The projection `p : S' → S` of the orientation double cover to the manifold: it forgets the
local orientation. -/
def TwistedIBundle.Cover.proj (ξ : TwistedIBundle.Cover I S) : S := ξ.1

/-- The deck involution `τ` of the orientation double cover: it keeps the point and reverses the
local orientation. -/
def TwistedIBundle.Cover.deck (ξ : TwistedIBundle.Cover I S) : TwistedIBundle.Cover I S :=
  TwistedIBundle.Cover.mk ξ.1 (-ξ.2)

variable (I S)

/-- The **twisted `I`-bundle** `S ×~ I` over the manifold `S`: the quotient of the product
`S' × [0, 1]`, where `S'` is the orientation double cover of `S`, whose points are the points of
`S` equipped with a local orientation, by the equivalence relation generated by
`(ξ, t) ∼ (τ ξ, 1 - t)`, where `τ` is the deck involution of `S'`, which reverses the local
orientation; it carries the quotient topology.

The bundle projection `TwistedIBundle.proj` sends the class of `(ξ, t)` to the point of `S`
under `ξ`; its fibres are copies of the interval.

See more: purcell-hyperbolic-knot-theory p.265
Convention: a local orientation at `x` is an orientation of the tangent space at `x`; the result is a topological space, without charts; `S` is any `C¹` manifold with corners, orientable or not, where the source takes a nonorientable surface; for orientable `S` it is homeomorphic over `S` to `S × I`. -/
def TwistedIBundle : TopCat :=
  @TopCat.of (Quot fun a b : TwistedIBundle.Cover I S × unitInterval =>
      b = (TwistedIBundle.Cover.deck a.1, unitInterval.symm a.2))
    (TopologicalSpace.coinduced (Quot.mk _) inferInstance)

variable {I S}

/-- The quotient map from `S' × [0, 1]` onto the twisted `I`-bundle. -/
def TwistedIBundle.mk (a : TwistedIBundle.Cover I S × unitInterval) : TwistedIBundle I S :=
  Quot.mk _ a

/-- The projection of the twisted `I`-bundle to the manifold: the class of `(ξ, t)` goes to the
point of `S` under `ξ`. -/
def TwistedIBundle.proj : TwistedIBundle I S → S :=
  Quot.lift (fun a : TwistedIBundle.Cover I S × unitInterval => TwistedIBundle.Cover.proj a.1) (by
    rintro a b rfl
    rfl)

end Manifold
