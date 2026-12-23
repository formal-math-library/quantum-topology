/-
Relative cocycles and coboundaries over an open subset, and Thom classes over it.
-/
import Canon.Lemmas.Duality.Support

/-!
# Relative cocycles over a subset

Let `D` be a subset of a space `X`.  The relative cohomology of the pair `(E, E ∩ D)`, for varying
subsets `E` of `X`, is described on the singular cochains of the one space `X`: a cochain is a
relative cocycle over `E` when it vanishes on the simplices in `E ∩ D` and its coboundary vanishes
on the simplices in `E`.  For `D = ∅` this is the cohomology of `E`.

Let `p : X → B` be a map and `u` a relative cocycle of `(X, D)` of degree `n`.  The products with
`u` map the cohomology of an open subset `U` of `B` to the relative cohomology over `p ⁻¹' U`.

## Main definitions

* `AlgebraicTopology.IsRelCocycleOn R E D φ`, `AlgebraicTopology.IsRelCoboundaryOn R E D φ`: the
  cochain `φ` is a relative cocycle, respectively a relative coboundary, over `E`.
* `AlgebraicTopology.thomCochain R p u N φ`: the product of the pull-back of `φ` with `u`.
* `AlgebraicTopology.IsThomOn R p D u U`: the products with `u` are isomorphisms over `U`.
-/

open CategoryTheory Simplicial Opposite

universe u v w

noncomputable section

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] {X : Type u} [TopologicalSpace X]

section Pair

variable {A : Type v} [AddCommGroup A] [Module R A]

/-- The cochain `φ` is a **relative cocycle over** `E`, relative to `D`: it vanishes on the
simplices in `E ∩ D`, and its coboundary vanishes on the simplices in `E`. -/
def IsRelCocycleOn (E D : Set X) {k : ℕ} (φ : singularCochain X A k) : Prop :=
  IsVanishingOn φ (E ∩ D) ∧ IsVanishingOn (singularCoboundary R X A k φ) E

/-- The cochain `φ` is a **relative coboundary over** `E`, relative to `D`: it agrees on the
simplices in `E` with the coboundary of a cochain that vanishes on the simplices in `E ∩ D`; in
degree zero it vanishes on the simplices in `E`. -/
def IsRelCoboundaryOn (E D : Set X) {k : ℕ} (φ : singularCochain X A k) : Prop :=
  match k, φ with
  | 0, φ => IsVanishingOn φ E
  | k + 1, φ => ∃ ψ : singularCochain X A k,
      IsVanishingOn ψ (E ∩ D) ∧ IsVanishingOn (φ - singularCoboundary R X A k ψ) E

end Pair

variable {B : Type u} [TopologicalSpace B]

/-- The product of the pull-back of a cochain `φ` of the base with the cochain `u`, in the degree
`N`, which is the sum of the degrees of `φ` and `u` in all uses. -/
def thomCochain (p : C(X, B)) {n : ℕ} (u : singularCochain X R n) {k : ℕ} (N : ℕ)
    (φ : singularCochain B R k) : singularCochain X R N :=
  cochainCupAux (LinearMap.mul R R) k n N (singularCochainMap R R k p φ) u

/-- The cochain `u` of degree `n` is a **Thom class over** the subset `U` of the base: the relative
cohomology over `p ⁻¹' U` vanishes below the degree `n`, and the products with `u` identify with it
the cohomology of `U`, shifted by `n`. -/
structure IsThomOn (p : C(X, B)) (D : Set X) {n : ℕ} (u : singularCochain X R n) (U : Set B) :
    Prop where
  /-- The relative cohomology vanishes below the degree `n`. -/
  eq_zero : ∀ m < n, ∀ v : singularCochain X R m, IsRelCocycleOn R (p ⁻¹' U) D v →
    IsRelCoboundaryOn R (p ⁻¹' U) D v
  /-- Every relative class is a product with `u`. -/
  surjective : ∀ k N, N = k + n → ∀ v : singularCochain X R N, IsRelCocycleOn R (p ⁻¹' U) D v →
    ∃ φ : singularCochain B R k, IsRelCocycleOn R U ∅ φ ∧
      IsRelCoboundaryOn R (p ⁻¹' U) D (v - thomCochain R p u N φ)
  /-- A class of the base is zero if its product with `u` is. -/
  injective : ∀ k N, N = k + n → ∀ φ : singularCochain B R k, IsRelCocycleOn R U ∅ φ →
    IsRelCoboundaryOn R (p ⁻¹' U) D (thomCochain R p u N φ) → IsRelCoboundaryOn R U ∅ φ

end AlgebraicTopology
