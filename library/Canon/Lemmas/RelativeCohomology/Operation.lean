/-
Stable cohomology operations on relative singular cohomology.
-/
import Canon.Lemmas.RelativeCohomology.Homotopy
import Canon.Lemmas.RelativeCohomology.Triple

/-!
# Stable cohomology operations

A cohomology operation of degree `k` is a family of functions
`H^n(Y, S; A) → H^(n + k)(Y, S; A)`, one for each pair `(Y, S)` and each degree `n`.  It is
*stable* when it commutes with the homomorphisms induced by the maps of pairs and with the
connecting homomorphisms `H^n(S, T) → H^(n + 1)(Y, S)`.  The Steenrod squares are stable
operations.

An isomorphism of cohomology groups which is built from homomorphisms induced by maps of pairs,
connecting homomorphisms and their inverses commutes with every stable operation.  The lemmas
here are the steps of such arguments.

## Main definitions

* `AlgebraicTopology.relativeCohomology.IsStableOperation R A k θ`: the family `θ` of functions
  `H^n(Y, S; A) → H^m(Y, S; A)`, for `n + k = m`, is a stable operation.

## Main results

* `LinearEquiv.symm_apply_comm`: the inverse of an isomorphism commutes with what the
  isomorphism commutes with.
* `AlgebraicTopology.relativeCohomology.exists_linearEquiv_of_basedHomotopyEquiv`: the
  isomorphisms given by a homotopy equivalence of pointed spaces commute with the stable
  operations.
-/

universe u v w

/-- Let `e : M ≃ N` and `e' : M' ≃ N'` be linear isomorphisms and let `θ : M → M'` and
`θ' : N → N'` be functions with `e' ∘ θ = θ' ∘ e`.  Then the inverses of `e` and `e'` commute
with `θ` and `θ'` as well. -/
theorem LinearEquiv.symm_apply_comm {R M N M' N' : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [AddCommMonoid M'] [AddCommMonoid N'] [Module R M] [Module R N]
    [Module R M'] [Module R N'] (e : M ≃ₗ[R] N) (e' : M' ≃ₗ[R] N') (θ : M → M') (θ' : N → N')
    (h : ∀ x, e' (θ x) = θ' (e x)) (y : N) : e'.symm (θ' y) = θ (e.symm y) := by
  apply e'.injective
  rw [LinearEquiv.apply_symm_apply, h, LinearEquiv.apply_symm_apply]

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]

/-- A family `θ` of functions `H^n(Y, S; A) → H^m(Y, S; A)`, given for all pairs `(Y, S)` of a
space and a subset and all degrees with `n + k = m`, is a *stable cohomology operation of
degree `k`*: it commutes with the homomorphisms induced by the continuous maps of pairs, and
with the connecting homomorphisms `H^n(S, T; A) → H^(n + 1)(Y, S; A)` of a subspace `S` of `Y`
and a subset `T` of `S`. -/
def relativeCohomology.IsStableOperation (k : ℕ)
    (θ : ∀ (Y : Type u) [TopologicalSpace Y] (S : Set Y) (n m : ℕ), n + k = m →
      relativeCohomology R Y A S n → relativeCohomology R Y A S m) : Prop :=
  (∀ (Y Z : Type u) [TopologicalSpace Y] [TopologicalSpace Z] (f : C(Y, Z)) (S : Set Y)
      (T : Set Z) (hf : Set.MapsTo f S T) (n m : ℕ) (h : n + k = m)
      (c : relativeCohomology R Z A T n),
      relativeCohomology.map R A m f hf (θ Z T n m h c) =
        θ Y S n m h (relativeCohomology.map R A n f hf c)) ∧
    ∀ (Y : Type u) [TopologicalSpace Y] (S : Set Y) (T : Set ↥S) (n m : ℕ) (h : n + k = m)
      (h' : n + 1 + k = m + 1) (c : relativeCohomology R ↥S A T n),
      θ Y S (n + 1) (m + 1) h' (relativeCohomology.connecting R A S T n c) =
        relativeCohomology.connecting R A S T m (θ ↥S T n m h c)

variable {R A}

/-- A stable operation commutes with the homomorphisms induced by the maps of pairs. -/
theorem relativeCohomology.IsStableOperation.map_comm {k : ℕ}
    {θ : ∀ (Y : Type u) [TopologicalSpace Y] (S : Set Y) (n m : ℕ), n + k = m →
      relativeCohomology R Y A S n → relativeCohomology R Y A S m}
    (hθ : relativeCohomology.IsStableOperation R A k θ) {Y Z : Type u} [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(Y, Z)) {S : Set Y} {T : Set Z} (hf : Set.MapsTo f S T)
    {n m : ℕ} (h : n + k = m) (c : relativeCohomology R Z A T n) :
    relativeCohomology.map R A m f hf (θ Z T n m h c) =
      θ Y S n m h (relativeCohomology.map R A n f hf c) :=
  hθ.1 Y Z f S T hf n m h c

/-- A stable operation commutes with the connecting homomorphisms. -/
theorem relativeCohomology.IsStableOperation.connecting_comm {k : ℕ}
    {θ : ∀ (Y : Type u) [TopologicalSpace Y] (S : Set Y) (n m : ℕ), n + k = m →
      relativeCohomology R Y A S n → relativeCohomology R Y A S m}
    (hθ : relativeCohomology.IsStableOperation R A k θ) {Y : Type u} [TopologicalSpace Y]
    (S : Set Y) (T : Set ↥S) {n m : ℕ} (h : n + k = m) (h' : n + 1 + k = m + 1)
    (c : relativeCohomology R ↥S A T n) :
    relativeCohomology.connecting R A S T m (θ ↥S T n m h c) =
      θ Y S (n + 1) (m + 1) h' (relativeCohomology.connecting R A S T n c) :=
  (hθ.2 Y S T n m h h' c).symm

variable (R A)

/-- **Homotopy equivalent pointed spaces have the same cohomology with its stable
operations.**  A homotopy equivalence of pointed spaces gives isomorphisms of the cohomology
groups relative to the base points, in all degrees, which commute with every stable cohomology
operation. -/
theorem relativeCohomology.exists_linearEquiv_of_basedHomotopyEquiv {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (h : Nonempty (ContinuousMap.BasedHomotopyEquiv x₀ y₀)) :
    ∃ e : ∀ n : ℕ, relativeCohomology R Y A {y₀} n ≃ₗ[R] relativeCohomology R X A {x₀} n,
      ∀ (k : ℕ) (θ : ∀ (Z : Type u) [TopologicalSpace Z] (S : Set Z) (n m : ℕ), n + k = m →
          relativeCohomology R Z A S n → relativeCohomology R Z A S m),
        relativeCohomology.IsStableOperation R A k θ →
        ∀ (n m : ℕ) (hnm : n + k = m) (c : relativeCohomology R Y A {y₀} n),
          e m (θ Y {y₀} n m hnm c) = θ X {x₀} n m hnm (e n c) := by
  obtain ⟨e⟩ := h
  have hf : Set.MapsTo e.toFun.1 {x₀} {y₀} := fun x hx => by
    rw [Set.mem_singleton_iff] at hx ⊢
    rw [hx, e.toFun.2]
  have hg : Set.MapsTo e.invFun.1 {y₀} {x₀} := fun y hy => by
    rw [Set.mem_singleton_iff] at hy ⊢
    rw [hy, e.invFun.2]
  refine ⟨fun n => LinearEquiv.ofBijective (relativeCohomology.map R A n e.toFun.1 hf)
    (relativeCohomology.bijective_map_of_homotopyEquiv R A n e.toFun.1 e.invFun.1 hf hg
      e.left_inv e.right_inv), fun k θ hθ n m hnm c => ?_⟩
  rw [LinearEquiv.ofBijective_apply, LinearEquiv.ofBijective_apply]
  exact hθ.map_comm e.toFun.1 hf hnm c

end AlgebraicTopology
