/-
Quotients of the restricted quantum group by left ideals.
-/
import Canon.QuantumGroup.Restricted
import Canon.QuantumGroup.RestrictedWeight
import Canon.QuantumGroup.WeightModule
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Quotients of the restricted quantum group by left ideals

Let `U` be the restricted quantum group at a unit of a commutative ring and `J` a left ideal of
`U`.

* `RestrictedUq.smul_mk_one_eq_zero_iff`: an element `u` of `U` kills the class of `1` in
  `U / J` exactly when it lies in `J`.
* `RestrictedUq.smul_eq_zero_of_mem_span`: a vector of a `U`-module killed by a set of elements
  is killed by the left ideal they generate.
* `RestrictedUq.mem_weightSpace_of_smul_eq`: a vector on which the `K_μ` and the binomial
  elements `[K_i; 0 choose t]` act by the scalars of the weight `x` is a vector of weight `x`.
-/

namespace QuantumGroup

namespace RestrictedUq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {R : LatticeDatum C Λ}
  {B : Type*} [CommRing B] {ζ : Bˣ}

/-- An element `u` kills the class of `1` in the quotient of the restricted quantum group by a
left ideal `J` exactly when it lies in `J`. -/
theorem smul_mk_one_eq_zero_iff (J : Submodule (RestrictedUq R B ζ) (RestrictedUq R B ζ))
    (u : RestrictedUq R B ζ) :
    @HSMul.hSMul (RestrictedUq R B ζ) (RestrictedUq R B ζ ⧸ J) (RestrictedUq R B ζ ⧸ J)
        (@instHSMul _ _ (@Submodule.Quotient.module (RestrictedUq R B ζ) (RestrictedUq R B ζ) _ _
          Semiring.toModule J).toSMul) u
        (@Submodule.Quotient.mk (RestrictedUq R B ζ) (RestrictedUq R B ζ) _ _ Semiring.toModule
          J 1) =
      @Submodule.Quotient.mk (RestrictedUq R B ζ) (RestrictedUq R B ζ) _ _ Semiring.toModule J 0 ↔
        u ∈ J := by
  have h1 : @HSMul.hSMul (RestrictedUq R B ζ) (RestrictedUq R B ζ ⧸ J) (RestrictedUq R B ζ ⧸ J)
        (@instHSMul _ _ (@Submodule.Quotient.module (RestrictedUq R B ζ) (RestrictedUq R B ζ) _ _
          Semiring.toModule J).toSMul) u
        (@Submodule.Quotient.mk (RestrictedUq R B ζ) (RestrictedUq R B ζ) _ _ Semiring.toModule
          J 1) =
      @Submodule.Quotient.mk (RestrictedUq R B ζ) (RestrictedUq R B ζ) _ _ Semiring.toModule J
        (u * 1) := rfl
  rw [h1, mul_one]
  exact @Submodule.Quotient.mk_eq_zero (RestrictedUq R B ζ) (RestrictedUq R B ζ) u _ _
    Semiring.toModule J

/-- A vector of a module over the restricted quantum group that a set of elements kills is
killed by the left ideal they generate. -/
theorem smul_eq_zero_of_mem_span {S : Set (RestrictedUq R B ζ)} {V : Type*} [AddCommGroup V]
    [Module (RestrictedUq R B ζ) V] {v : V} (h : ∀ g ∈ S, g • v = 0) {u : RestrictedUq R B ζ}
    (hu : u ∈ Submodule.span (RestrictedUq R B ζ) S) : u • v = 0 := by
  have hle : Submodule.span (RestrictedUq R B ζ) S ≤
      LinearMap.ker (LinearMap.toSpanSingleton (RestrictedUq R B ζ) V v) :=
    Submodule.span_le.2 fun g hg => h g hg
  exact hle hu

/-- A vector `v` of a module over the restricted quantum group of the root lattice datum on
which every `K_μ` acts by `ζ ^ (μ, x)` and every binomial element `[K_i; 0 choose t]` by the
Gaussian binomial coefficient `[x i choose t]` is a vector of weight `x`. -/
theorem mem_weightSpace_of_smul_eq {I : Type*} {C : CartanDatum I} {B : Type*} [CommRing B]
    {ζ : Bˣ} {V : Type*} [AddCommGroup V] [Module B V]
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V]
    [IsScalarTower B (RestrictedUq (RootDatum.rootLattice C) B ζ) V] {x : I → ℤ} {v : V}
    (hK : ∀ μ : I →₀ ℤ, K (RootDatum.rootLattice C) B ζ μ • v = ((ζ ^ C.weight x μ : Bˣ) : B) • v)
    (hb : ∀ (i : I) (t : ℕ), kBinomial (RootDatum.rootLattice C) B ζ i 0 t • v =
      qBinomialInt (ζ ^ C.d i) (x i) t • v) :
    v ∈ weightSpace (Algebra.lsmul B B V :
      RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V) x := by
  intro i
  refine ⟨?_, fun t => hb i t⟩
  change K (RootDatum.rootLattice C) B ζ ((RootDatum.rootLattice C).root i) • v = _
  rw [hK]
  congr 2
  rw [← zpow_natCast ζ (C.d i), ← zpow_mul]
  congr 1
  simp [CartanDatum.weight, RootDatum.rootLattice]

end RestrictedUq

end QuantumGroup
