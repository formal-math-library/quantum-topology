import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.Carving

/-!
# What least carvings satisfy

In a least carving each piece of a colour reaches each face along one arc of its rim, and a path
in the boundary between points of the seam is homotopic in the body to one in the band sides only
if the latter runs along the seam.

## Main definitions

* `Canon.Carving.IsFaceUniqueIn`
* `Canon.Carving.IsBoundaryIncompressible`
-/

noncomputable section

open Set Metric Function Topology

namespace Canon.Carving

variable {W : Type} [TopologicalSpace W] (K : Carving W)

/-- Two points of a rim in one piece of `X` off the middle rims, seen from the same side, are on
one arc of the rim between crossings. -/
def IsFaceUniqueIn (X : Set W) : Prop :=
  ∀ (i : Fin K.numSlabs) (t : Icc (-1 : ℝ) 1), (t : ℝ) ≠ 0 →
    ∀ u v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖(u : EuclideanSpace ℝ (Fin 2))‖ = 1 → ‖(v : EuclideanSpace ℝ (Fin 2))‖ = 1 →
      u ∉ K.crossings i → v ∉ K.crossings i →
      K.slab i (v, t) ∈ connectedComponentIn (X \ ⋃ j, K.rim j ⟨0, by norm_num⟩)
        (K.slab i (u, t)) →
      v ∈ connectedComponentIn
        ({w : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          ‖(w : EuclideanSpace ℝ (Fin 2))‖ = 1} \ K.crossings i) u

/-- A path in the band sides between points of the seam that is homotopic in the body to one in
the boundary of the manifold is homotopic in the band sides to one in the seam. -/
def IsBoundaryIncompressible : Prop :=
  ∀ (x y : W) (hx : x ∈ K.bandSides) (hy : y ∈ K.bandSides) (hx' : x ∈ K.body) (hy' : y ∈ K.body),
    x ∈ K.seam → y ∈ K.seam →
    ∀ (γ : Path (⟨x, hx⟩ : K.bandSides) ⟨y, hy⟩) (α γ' : Path (⟨x, hx'⟩ : K.body) ⟨y, hy'⟩),
      (∀ t, (α t : W) ∈ K.outer) → (∀ t, (γ' t : W) = γ t) → α.Homotopic γ' →
      ∃ η : Path (⟨x, hx⟩ : K.bandSides) ⟨y, hy⟩, (∀ t, (η t : W) ∈ K.seam) ∧ η.Homotopic γ

end Canon.Carving

end
