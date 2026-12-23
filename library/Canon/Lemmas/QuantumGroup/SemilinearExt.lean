/-
Ring homomorphisms out of a quantum group that are semilinear over a homomorphism of fields.
-/
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.QuantumGroup.RootLattice
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Semilinear ring homomorphisms out of `U_q(𝔤)`

Let `σ : K₀ → K` be a ring homomorphism from the ground field of `U_q(𝔤)` to a semiring `K`,
and `B` a semiring that is a module over `K`.  A ring homomorphism `f : U_q(𝔤) → B` is
`σ`-semilinear when `f (c • x) = σ c • f x`.

* `QuantumGroup.Uq.ringHom_ext_of_semilinear`: two `σ`-semilinear ring homomorphisms that agree
  on the generators `E i`, `F i` and `K μ` are equal.
* `QuantumGroup.Uq.ringHom_ext_rootLattice_of_semilinear`: for the root lattice it suffices
  that they agree on the `E i`, the `F i` and the `K_i`.
* `QuantumGroup.Uq.subsingleton_ringHom_rootLattice_of_semilinear`: at most one `σ`-semilinear
  ring homomorphism has given values on the `E i`, the `F i` and the `K_i`.
* `Algebra.TensorProduct.exists_ringHom_of_semilinear`: two `σ`-semilinear ring homomorphisms
  with commuting images induce a `σ`-semilinear ring homomorphism on the tensor product.
-/

namespace Algebra.TensorProduct

open _root_.TensorProduct

variable {K₀ K U V T : Type*} [CommRing K₀] [CommSemiring K] [Ring U] [Algebra K₀ U] [Ring V]
  [Algebra K₀ V] [Semiring T] [Algebra K T]

/-- The tensor product of two semilinear ring homomorphisms with commuting images: for ring
homomorphisms `A : V → T` and `B : U → T` that are semilinear over a ring homomorphism
`σ : K₀ → K` of the rings of scalars and whose images commute, there is a ring homomorphism
`U ⊗ V → T`, semilinear over `σ`, that sends `y ⊗ z` to `A z * B y`. -/
theorem exists_ringHom_of_semilinear (σ : K₀ →+* K) (A : V →+* T) (B : U →+* T)
    (hA : ∀ (c : K₀) (x : V), A (c • x) = σ c • A x)
    (hB : ∀ (c : K₀) (x : U), B (c • x) = σ c • B x)
    (hAB : ∀ x y, Commute (A x) (B y)) :
    ∃ ψ : U ⊗[K₀] V →+* T, (∀ y z, ψ (y ⊗ₜ[K₀] z) = A z * B y) ∧
      ∀ (c : K₀) (t : U ⊗[K₀] V), ψ (c • t) = σ c • ψ t := by
  have hbal : ∀ (c : K₀) (y : U) (z : V),
      ((AddMonoidHom.mul.comp A.toAddMonoidHom).flip.comp B.toAddMonoidHom) (c • y) z =
        ((AddMonoidHom.mul.comp A.toAddMonoidHom).flip.comp B.toAddMonoidHom) y (c • z) := by
    intro c y z
    change A z * B (c • y) = A (c • z) * B y
    rw [hA, hB, mul_smul_comm, smul_mul_assoc]
  let ψ₀ : U ⊗[K₀] V →+ T :=
    TensorProduct.liftAddHom ((AddMonoidHom.mul.comp A.toAddMonoidHom).flip.comp
      B.toAddMonoidHom) hbal
  have hψ : ∀ y z, ψ₀ (y ⊗ₜ[K₀] z) = A z * B y := fun y z => rfl
  have hmul : ∀ t u : U ⊗[K₀] V, ψ₀ (t * u) = ψ₀ t * ψ₀ u := by
    intro t u
    induction t using TensorProduct.induction_on with
    | zero => rw [zero_mul, map_zero, zero_mul]
    | add t₁ t₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, map_add, add_mul]
    | tmul a b =>
      induction u using TensorProduct.induction_on with
      | zero => rw [mul_zero, map_zero, mul_zero]
      | add u₁ u₂ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, map_add, mul_add]
      | tmul a' b' =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, hψ, hψ, hψ, map_mul, map_mul, mul_assoc,
          mul_assoc, ← mul_assoc (A b'), (hAB b' a).eq, mul_assoc]
  refine ⟨{ ψ₀ with
      map_one' := by
        change ψ₀ 1 = 1
        rw [Algebra.TensorProduct.one_def, hψ, map_one, map_one, one_mul]
      map_mul' := hmul }, hψ, fun c t => ?_⟩
  change ψ₀ (c • t) = σ c • ψ₀ t
  induction t using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | add t₁ t₂ h₁ h₂ => rw [smul_add, map_add, h₁, h₂, map_add, smul_add]
  | tmul a b => rw [TensorProduct.smul_tmul', hψ, hψ, hB, mul_smul_comm]

/-- A ring homomorphism `ψ` on a tensor product with `ψ (y ⊗ z) = A z * B y`, on a sum of two
pure tensors whose images are values `m a₁`, `m a₂` of a ring homomorphism `m`. -/
theorem map_tmul_add_tmul_of_eq {W : Type*} [Semiring W] (m : W →+* T) (A : V →+* T)
    (B : U →+* T) (ψ : U ⊗[K₀] V →+* T) (hψ : ∀ y z, ψ (y ⊗ₜ[K₀] z) = A z * B y) {y₁ y₂ : U}
    {z₁ z₂ : V} {a₁ a₂ : W} (h₁ : A z₁ * B y₁ = m a₁) (h₂ : A z₂ * B y₂ = m a₂) :
    ψ (y₁ ⊗ₜ[K₀] z₁ + y₂ ⊗ₜ[K₀] z₂) = m (a₂ + a₁) := by
  rw [map_add, hψ, hψ, h₁, h₂, map_add, add_comm]

/-- A ring homomorphism `ψ` on a tensor product with `ψ (y ⊗ z) = A z * B y`, on a pure tensor
whose image is a value `m a` of a ring homomorphism `m`. -/
theorem map_tmul_of_eq {W : Type*} [Semiring W] (m : W →+* T) (A : V →+* T) (B : U →+* T)
    (ψ : U ⊗[K₀] V →+* T) (hψ : ∀ y z, ψ (y ⊗ₜ[K₀] z) = A z * B y) {y : U} {z : V} {a : W}
    (h : A z * B y = m a) : ψ (y ⊗ₜ[K₀] z) = m a := by
  rw [hψ, h]

/-- A ring homomorphism `ψ` on a tensor product with `ψ (y ⊗ z) = A z * B y`, on a finite sum
of pure tensors. -/
theorem map_sum_tmul_of_eq (A : V →+* T) (B : U →+* T) (ψ : U ⊗[K₀] V →+* T)
    (hψ : ∀ y z, ψ (y ⊗ₜ[K₀] z) = A z * B y) {ι : Type*} (s : Finset ι) (y : ι → U)
    (z : ι → V) : ψ (∑ j ∈ s, y j ⊗ₜ[K₀] z j) = ∑ j ∈ s, A (z j) * B (y j) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => hψ _ _

end Algebra.TensorProduct

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {K₀ : Type*} [Field K₀] {q₀ : K₀ˣ}
  {C : CartanDatum I} {K : Type*} [Semiring K] (σ : K₀ →+* K) {B : Type*} [Semiring B]
  [Module K B]

/-- Two ring homomorphisms out of `U_q(𝔤)` that are semilinear over the same homomorphism of
scalars and agree on the generators are equal. -/
theorem ringHom_ext_of_semilinear {R : LatticeDatum C Λ} {f g : Uq K₀ q₀ R →+* B}
    (hf : ∀ (c : K₀) (x : Uq K₀ q₀ R), f (c • x) = σ c • f x)
    (hg : ∀ (c : K₀) (x : Uq K₀ q₀ R), g (c • x) = σ c • g x)
    (hE : ∀ i, f (E K₀ q₀ R i) = g (E K₀ q₀ R i)) (hF : ∀ i, f (F K₀ q₀ R i) = g (F K₀ q₀ R i))
    (hK : ∀ μ, f (Uq.K K₀ q₀ R μ) = g (Uq.K K₀ q₀ R μ)) : f = g := by
  refine RingHom.ext fun x => ?_
  refine induction_on (P := fun x => f x = g x) x (fun c => ?_) hE hF hK
    (fun x y hx hy => ?_) (fun x y hx hy => ?_)
  · rw [Algebra.algebraMap_eq_smul_one, hf, hg, map_one, map_one]
  · rw [map_add, map_add, hx, hy]
  · rw [map_mul, map_mul, hx, hy]

/-- Two ring homomorphisms out of the quantum group with torus the root lattice that are
semilinear over the same homomorphism of scalars and agree on the `E i`, the `F i` and the
`K_i` are equal. -/
theorem ringHom_ext_rootLattice_of_semilinear
    {f g : Uq K₀ q₀ (RootDatum.rootLattice C) →+* B}
    (hf : ∀ (c : K₀) (x : Uq K₀ q₀ (RootDatum.rootLattice C)), f (c • x) = σ c • f x)
    (hg : ∀ (c : K₀) (x : Uq K₀ q₀ (RootDatum.rootLattice C)), g (c • x) = σ c • g x)
    (hE : ∀ i, f (E K₀ q₀ _ i) = g (E K₀ q₀ _ i)) (hF : ∀ i, f (F K₀ q₀ _ i) = g (F K₀ q₀ _ i))
    (hK : ∀ i, f (Uq.K K₀ q₀ _ (Finsupp.single i 1)) = g (Uq.K K₀ q₀ _ (Finsupp.single i 1))) :
    f = g := by
  refine ringHom_ext_of_semilinear σ hf hg hE hF fun μ => ?_
  let toHom (χ : Uq K₀ q₀ (RootDatum.rootLattice C) →+* B) : (I →₀ ℤ) →+ Additive B :=
    { toFun := fun ν => Additive.ofMul (χ (Uq.K K₀ q₀ _ ν))
      map_zero' := by rw [K_zero, map_one]; rfl
      map_add' := fun ν ν' => by rw [← K_mul_K, map_mul]; rfl }
  have h : toHom f = toHom g := by
    refine Finsupp.addHom_ext' fun i => AddMonoidHom.ext_int ?_
    exact congrArg Additive.ofMul (hK i)
  exact congrArg Additive.toMul (DFunLike.congr_fun h μ)

/-- There is at most one ring homomorphism out of the quantum group with torus the root lattice
that is semilinear over a given homomorphism of scalars and has given values on the `E i`, the
`F i` and the `K_i`. -/
theorem subsingleton_ringHom_rootLattice_of_semilinear (e f g : I → B) :
    Subsingleton { φ : Uq K₀ q₀ (RootDatum.rootLattice C) →+* B //
      (∀ (c : K₀) (x : Uq K₀ q₀ (RootDatum.rootLattice C)), φ (c • x) = σ c • φ x) ∧
      ∀ i : I, φ (E K₀ q₀ _ i) = e i ∧ φ (F K₀ q₀ _ i) = f i ∧
        φ (Uq.K K₀ q₀ _ (Finsupp.single i 1)) = g i } :=
  ⟨fun φ ψ => Subtype.ext (ringHom_ext_rootLattice_of_semilinear σ φ.2.1 ψ.2.1
    (fun i => (φ.2.2 i).1.trans (ψ.2.2 i).1.symm)
    (fun i => (φ.2.2 i).2.1.trans (ψ.2.2 i).2.1.symm)
    (fun i => (φ.2.2 i).2.2.trans (ψ.2.2 i).2.2.symm))⟩

end Uq

end QuantumGroup
