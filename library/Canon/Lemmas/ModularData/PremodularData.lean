import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.SimpleRing.Basic

/-!
# The numerical data of a pre-modular category

The numbers attached to the classes of simple objects of a pre-modular category, a ribbon fusion
category, are its fusion rule `N`, the `S`-matrix, the dimensions `d` and the twists `θ`.  The
arithmetic of these numbers uses only a list of identities between them.  This file bundles the
identities in one proposition `ModularData.IsPremodularData` and moves such data along
homomorphisms of fields:

* `IsPremodularData.map`: the image of pre-modular data under a homomorphism of fields;
* `IsPremodularData.of_map`: data whose image under a homomorphism of fields is pre-modular
  data are pre-modular data.
-/

namespace ModularData

/-- Numerical data of a pre-modular category over a field `F`: the fusion rule `N`, duality
`dual` and unit `one` of the classes of simple objects, the `S`-matrix, the dimensions `d` and
the twists `θ`. -/
structure IsPremodularData {I F : Type*} [Fintype I] [Field F] (N : I → I → I → ℕ)
    (dual : I → I) (one : I) (S : Matrix I I F) (d θ : I → F) : Prop where
  /-- The duality is an involution. -/
  hdual : Function.Involutive dual
  /-- The unit occurs once in the product of a label with its dual. -/
  hN1 : ∀ y, N y (dual y) one = 1
  /-- Frobenius reciprocity. -/
  hfrob : ∀ x y z, N x y z = N z (dual y) x
  /-- The fusion rule is commutative. -/
  hcomm : ∀ x y z, N x y z = N y x z
  /-- The fusion rule is associative. -/
  hassoc : ∀ x y z u, ∑ w, N x y w * N w z u = ∑ w, N y z w * N x w u
  /-- The rows of the `S`-matrix are multiplicative, up to the dimension. -/
  hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : F) * S x w
  /-- The `S`-matrix is symmetric. -/
  hsymm : ∀ x y, S x y = S y x
  /-- The column of the unit is the dimension function. -/
  hone : ∀ x, S x one = d x
  /-- The `S`-matrix is invariant under the duality. -/
  hSdual : ∀ x y, S (dual x) (dual y) = S x y
  /-- The dimensions are not zero. -/
  hd : ∀ x, d x ≠ 0
  /-- Dual labels have the same dimension. -/
  hddual : ∀ x, d (dual x) = d x
  /-- The unit has dimension one. -/
  hd1 : d one = 1
  /-- The balancing equation. -/
  hθ : ∀ x y, θ x * θ y * S x y = ∑ z, (N x y z : F) * (θ z * d z)
  /-- Dual labels have the same twist. -/
  hθdual : ∀ x, θ (dual x) = θ x
  /-- The unit has twist one. -/
  hθ1 : θ one = 1
  /-- The twists are not zero. -/
  hθ0 : ∀ x, θ x ≠ 0

namespace IsPremodularData

variable {I F : Type*} [Fintype I] [Field F] {N : I → I → I → ℕ} {dual : I → I} {one : I}
  {S : Matrix I I F} {d θ : I → F}

/-- The image of pre-modular data under a homomorphism of fields. -/
theorem map {F' : Type*} [Field F'] (f : F →+* F') (h : IsPremodularData N dual one S d θ) :
    IsPremodularData N dual one (S.map f) (fun x => f (d x)) (fun x => f (θ x)) where
  hdual := h.hdual
  hN1 := h.hN1
  hfrob := h.hfrob
  hcomm := h.hcomm
  hassoc := h.hassoc
  hS x y z := by
    have := congrArg f (h.hS x y z)
    simpa [map_sum, map_mul] using this
  hsymm x y := by simp [h.hsymm x y]
  hone x := by simp [h.hone]
  hSdual x y := by simp [h.hSdual]
  hd x := by simpa using h.hd x
  hddual x := by simp [h.hddual]
  hd1 := by simp [h.hd1]
  hθ x y := by
    have := congrArg f (h.hθ x y)
    simpa [map_sum, map_mul] using this
  hθdual x := by simp [h.hθdual]
  hθ1 := by simp [h.hθ1]
  hθ0 x := by simpa using h.hθ0 x

/-- Data whose image under a homomorphism of fields is pre-modular data are pre-modular data. -/
theorem of_map {F₀ : Type*} [Field F₀] (f : F₀ →+* F) {S₀ : Matrix I I F₀} {d₀ θ₀ : I → F₀}
    (h : IsPremodularData N dual one (S₀.map f) (fun x => f (d₀ x)) (fun x => f (θ₀ x))) :
    IsPremodularData N dual one S₀ d₀ θ₀ where
  hdual := h.hdual
  hN1 := h.hN1
  hfrob := h.hfrob
  hcomm := h.hcomm
  hassoc := h.hassoc
  hS x y z := by
    apply f.injective
    have := h.hS x y z
    simpa [map_sum, map_mul] using this
  hsymm x y := by
    apply f.injective
    simpa using h.hsymm x y
  hone x := by
    apply f.injective
    simpa using h.hone x
  hSdual x y := by
    apply f.injective
    simpa using h.hSdual x y
  hd x := by
    have := h.hd x
    intro h0
    exact this (by simp [h0])
  hddual x := by
    apply f.injective
    simpa using h.hddual x
  hd1 := by
    apply f.injective
    simpa using h.hd1
  hθ x y := by
    apply f.injective
    have := h.hθ x y
    simpa [map_sum, map_mul] using this
  hθdual x := by
    apply f.injective
    simpa using h.hθdual x
  hθ1 := by
    apply f.injective
    simpa using h.hθ1
  hθ0 x := by
    have := h.hθ0 x
    intro h0
    exact this (by simp [h0])

end IsPremodularData

end ModularData
