/-
The integrability relation of the Weyl modules of the restricted quantum group.
-/
import Canon.Lemmas.Tilting.TrivialModule

/-!
# The integrability relation of the Weyl modules

Let `W` be the Weyl module of highest weight `x` of the restricted quantum group of a Cartan
datum of any rank, at a unit `ζ` of a commutative ring, and `v` its generator.

* `Tilting.F_smul_highestWeightVector_eq_zero_of_lt`: if the coordinate `x i` is a natural
  number `n`, the divided powers `F_i^(r)`, `r > n`, kill `v`.  In the generic simple module
  `F_i ^ (n + 1)` kills the highest weight vector, so the divided powers `F_i ^ r / [r]!`,
  `r > n`, kill it in the lattice and in every base change.
-/

namespace Tilting

open QuantumGroup TensorProduct

section Line

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {q : kˣ}
  {C : CartanDatum I} {R : LatticeDatum C Λ}
variable {A : Type*} [CommRing A] [Algebra A k]
variable {L : Type*} [AddCommGroup L] [Module k L] [Module (Uq k q R) L]
  [IsScalarTower k (Uq k q R) L] {v : L}

/-- If `F_i ^ (n + 1)` kills `v`, so do the divided powers `F_i ^ r / [r]!` with `r > n`, seen
in the integral form and acting on the lattice spanned by `v`. -/
theorem dividedPower_F_smul_generator_of_lt {i : I} {n : ℕ}
    (hF : Uq.F k q R i ^ (n + 1) • v = 0) {r : ℕ} (hr : n < r) :
    (⟨dividedPowerB (q ^ C.d i) (Uq.F k q R i) r, Uq.dividedPower_F_mem_lusztigForm i r⟩ :
        Uq.lusztigFormOver A q R) •
      (⟨v, Submodule.subset_span rfl⟩ : ↥(Submodule.span (Uq.lusztigFormOver A q R) {v})) = 0 := by
  apply Subtype.ext
  change dividedPowerB (q ^ C.d i) (Uq.F k q R i) r • v = 0
  obtain ⟨m, rfl⟩ : ∃ m, r = m + (n + 1) := ⟨r - (n + 1), by omega⟩
  rw [dividedPowerB, smul_assoc, pow_add, mul_smul, hF, smul_zero, smul_zero]

variable [Module A ↥(Submodule.span (Uq.lusztigFormOver A q R) {v})]
  [IsScalarTower A (Uq.lusztigFormOver A q R) ↥(Submodule.span (Uq.lusztigFormOver A q R) {v})]

variable (B : Type*) [CommRing B] [Algebra A B]

/-- If `F_i ^ (n + 1)` kills `v`, then `1 ⊗ F_i ^ r / [r]!`, `r > n`, kills the generator
`1 ⊗ v` of the base change of the lattice spanned by `v`. -/
theorem baseChangeAction_dividedPower_F_generator_of_lt {i : I} {n : ℕ}
    (hF : Uq.F k q R i ^ (n + 1) • v = 0) {r : ℕ} (hr : n < r) :
    baseChangeAction A B (Uq.lusztigFormOver A q R) _
        ((1 : B) ⊗ₜ[A] (⟨dividedPowerB (q ^ C.d i) (Uq.F k q R i) r,
          Uq.dividedPower_F_mem_lusztigForm i r⟩ : Uq.lusztigFormOver A q R))
        ((1 : B) ⊗ₜ[A]
          (⟨v, Submodule.subset_span rfl⟩ : ↥(Submodule.span (Uq.lusztigFormOver A q R) {v}))) =
      0 := by
  rw [baseChangeAction_tmul, dividedPower_F_smul_generator_of_lt hF hr, tmul_zero]

end Line

attribute [local instance] instModuleSpan instIsScalarTowerSpan

section Weyl

variable {I : Type*} (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ) (x : I → ℤ)

/-- In every rank, at every unit `ζ` of every commutative ring: if the coordinate `x i` of the
highest weight is a natural number `n`, the divided powers `F_i^(r)`, `r > n`, kill the
generator of the Weyl module of highest weight `x`. -/
theorem F_smul_highestWeightVector_eq_zero_of_lt (i : I) {n : ℕ} (hn : x i = n) {r : ℕ}
    (hr : n < r) :
    RestrictedUq.F (RootDatum.rootLattice C) B ζ i r • WeylModule.highestWeightVector C B ζ x =
      0 :=
  letI := specializationAlgebra B ζ
  baseChangeAction_dividedPower_F_generator_of_lt (v := WeylModule.genericVector C x) B
    (F_pow_smul_simpleVac (q := genericParameter ℚ) (R := RootDatum.rootLattice C)
      (wt := C.weight x) (i := i) (n := n) (by rw [WeylModule.weight_root, hn])) hr

end Weyl

end Tilting
