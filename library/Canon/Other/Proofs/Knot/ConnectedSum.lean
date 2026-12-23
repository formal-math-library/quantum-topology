import Canon.Other.Proofs.Knot.KnotType

/-!
# Connected sums of knots and links

A link is cut by the plane `x = 0` at two points, and each of the two parts is closed up by an
arc lying in the plane `z = 0` on the other side. The link is then a connected sum of the two
links so obtained, and so is every link isotopic to it; a knot is so made of two knots. Nothing
here says that the sum exists or is determined by its summands: it is a relation between three
links.
-/

noncomputable section

open Set

namespace Canon

namespace Link

/-- The link `L₁` is the part of `L` in the open half-space `0 < σ x`, traversed in the same
directions, closed up in `σ x ≤ 0` inside the plane `z = 0`. Each component of `L₁` enters the
open half-space, so that nothing else is added. -/
def IsPlanarClosure (σ : ℝ) (L₁ L : Link) : Prop :=
  L₁.image ∩ {p | 0 < σ * p 0} = L.image ∩ {p | 0 < σ * p 0} ∧
  (∀ i j s t, L₁.curve i s = L.curve j t → 0 < σ * L.curve j t 0 →
    ∃ c : ℝ, 0 < c ∧ deriv (L.curve j) t = c • deriv (L₁.curve i) s) ∧
  (∀ i s, σ * L₁.curve i s 0 ≤ 0 → L₁.curve i s 2 = 0) ∧
  ∀ i, ∃ s, 0 < σ * L₁.curve i s 0

/-- `L` is cut and joined from `L₁` and `L₂` along the plane `x = 0`: it crosses this plane
transversally at exactly two points, its part in `x < 0` is that of `L₁` and its part in `x > 0`
is that of `L₂`, with the same directions, while the joining arc of each summand lies in the
plane `z = 0`. -/
def IsPlaneSum (L₁ L₂ L : Link) : Prop :=
  {p : Fin L.numComponents × ℝ | p.2 ∈ Ico (0 : ℝ) 1 ∧ L.curve p.1 p.2 0 = 0}.ncard = 2 ∧
  (∀ i s, L.curve i s 0 = 0 → deriv (fun u => L.curve i u 0) s ≠ 0) ∧
  IsPlanarClosure (-1) L₁ L ∧ IsPlanarClosure 1 L₂ L

/-- `L` is a connected sum of the oriented links `L₁` and `L₂`, along one component of each:
after isotopies of the three, `L` is cut and joined from the other two along a plane.

-/
def IsConnectedSum (L₁ L₂ L : Link) : Prop :=
  ∃ M₁ M₂ M : Link, L₁.IsIsotopic M₁ ∧ L₂.IsIsotopic M₂ ∧ L.IsIsotopic M ∧ IsPlaneSum M₁ M₂ M

/-- A prime link: it has a component, it is neither the trivial knot nor the trivial link of two components, and in
every decomposition as a connected sum of two links one summand is the trivial knot.

-/
def IsPrime (L : Link) : Prop :=
  L.numComponents ≠ 0 ∧ ¬ (L.IsUnlink ∧ (L.numComponents = 1 ∨ L.numComponents = 2)) ∧
    ∀ L₁ L₂ : Link, IsConnectedSum L₁ L₂ L → L₁.IsUnknot ∨ L₂.IsUnknot

end Link

namespace Knot

/-- `K` is a connected sum of the oriented knots `K₁` and `K₂`: it is one of the links that they
form by cutting and joining along a plane, up to isotopy.

-/
def IsConnectedSum (K₁ K₂ K : Knot) : Prop :=
  Link.IsConnectedSum K₁.1 K₂.1 K.1

/-- `K` is a connected sum of the knots in a list, formed from the right: the empty sum is the
unknot, and a sum of `P :: Ps` is a sum of `P` and a sum of `Ps`.

-/
inductive IsConnectedSumList : List Knot → Knot → Prop
  | nil {K : Knot} : K.1.IsUnknot → IsConnectedSumList [] K
  | cons {P K' K : Knot} {Ps : List Knot} :
      IsConnectedSumList Ps K' → IsConnectedSum P K' K → IsConnectedSumList (P :: Ps) K

/-- A prime knot: whenever it is a connected sum of two knots, one of them is trivial.

-/
def IsPrime (K : Knot) : Prop :=
  ∀ K₁ K₂ : Knot, IsConnectedSum K₁ K₂ K → K₁.1.IsUnknot ∨ K₂.1.IsUnknot

end Knot

end Canon
