/-
Tests of the Weyl vector of a root pairing with a base.
-/
import Canon.LinearAlgebra.RootSystem.WeylVector
import Canon.Lemmas.RootSystem.RationalExamples
import Canon.RepresentationTheory.QuantumGroup.HabiroLe.RootDatum
import Canon.RootSystem.Highest
import Mathlib.Algebra.Lie.Weights.RootSystem

/-!
# Tests of the Weyl vector

* Values: `ρ = α / 2` for `A₁`, `ρ = α₁ + α₂` for `A₂`, `ρ = (3 α₁ + 4 α₂) / 2` for `B₂`; the
  opposite base of `A₁` gives `-ρ`; for `A₁` the vector `ρ` is neither a root nor in the root
  lattice.
* Properties: `2ρ` is the sum of the positive roots, an integral combination of the simple
  roots; a simple reflection sends `ρ` to `ρ - α_j`; `ρ` pairs to `1` with every simple coroot,
  it is the only such vector of a root system, and it is the sum of the fundamental weights.
* For the root system of a semisimple Lie algebra, `ρ` is the linear form `½ ∑_{α > 0} α` on
  the Cartan subalgebra.
* Links: the half-sum `RootPairing.Base.weylVector` with an invertible `2`, and the Weyl vector
  `QuantumGroup.CartanDatum.rho` of a Cartan datum, given by its coordinates in the fundamental
  weights.
-/

namespace WeylVectorSanity

open RootPairing RationalRootPairing

section Values

/-- For `A₁`, with `α = 2` in `ℚ`, the Weyl vector is `1 = α / 2`. -/
theorem weylVector_a1 : a1.weylVector a1Base = ![1] := by
  rw [weylVector, sum_filter_isPos_a1]
  ext k
  fin_cases k
  simp [a1]

/-- For `A₁` the Weyl vector is half the positive root. -/
theorem two_smul_weylVector_a1 : (2 : ℚ) • a1.weylVector a1Base = a1.root 0 := by
  rw [weylVector_a1]
  ext k
  fin_cases k
  simp [a1]

/-- The Weyl vector depends on the base: for the opposite base `{-α}` of `A₁` it is `-1`. -/
theorem weylVector_a1NegBase : a1.weylVector a1NegBase = ![-1] := by
  rw [weylVector, sum_filter_isPos_a1Neg]
  ext k
  fin_cases k
  simp [a1]

/-- For `A₁` the Weyl vector is not a root. -/
theorem weylVector_a1_ne_root (i : Fin 2) : a1.weylVector a1Base ≠ a1.root i := by
  rw [weylVector_a1]
  intro h
  have h0 := congrFun h 0
  fin_cases i
  · simp [a1] at h0
  · simp [a1] at h0
    norm_num at h0

/-- For `A₁` the Weyl vector is not in the root lattice, the `ℤ`-span of the roots. -/
theorem weylVector_a1_notMem_rootSpan : a1.weylVector a1Base ∉ a1.rootSpan ℤ := by
  rw [weylVector_a1]
  intro h
  have key : ∀ x ∈ a1.rootSpan ℤ, ∃ m : ℤ, x 0 = 2 * m := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      fin_cases i
      · exact ⟨1, by simp [a1]⟩
      · exact ⟨-1, by simp [a1]⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨m, hm⟩ := hx
      obtain ⟨k, hk⟩ := hy
      exact ⟨m + k, by rw [Pi.add_apply, hm, hk]; push_cast; ring⟩
    | smul a x _ hx =>
      obtain ⟨m, hm⟩ := hx
      exact ⟨a * m, by rw [Pi.smul_apply, hm, zsmul_eq_mul]; push_cast; ring⟩
  obtain ⟨m, hm⟩ := key _ h
  have h1 : (1 : ℚ) = 2 * m := by simpa using hm
  have h2 : (1 : ℤ) = 2 * m := by exact_mod_cast h1
  omega

/-- For `A₂`, in the coordinates of the simple roots, the Weyl vector is `α₁ + α₂`. -/
theorem weylVector_a2 : a2.weylVector a2Base = ![1, 1] := by
  rw [weylVector, sum_filter_isPos_a2]
  ext k
  fin_cases k <;> simp [a2] <;> norm_num

/-- For `B₂`, in the coordinates of the simple roots `α₁` (long) and `α₂` (short), the Weyl vector
is `(3 α₁ + 4 α₂) / 2`. -/
theorem weylVector_b2 : b2.weylVector b2Base = ![3 / 2, 2] := by
  rw [weylVector, sum_filter_isPos_b2]
  ext k
  fin_cases k <;> simp [b2] <;> norm_num

end Values

section Properties

variable {ι R M N : Type*} [Fintype ι] [Field R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base)

/-- Twice the Weyl vector is the sum of the positive roots. -/
theorem two_smul_weylVector [DecidablePred b.IsPos] :
    (2 : R) • P.weylVector b = ∑ i with b.IsPos i, P.root i := by
  rw [weylVector, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
  congr

/-- Twice the Weyl vector lies in the root lattice: it is a combination of the simple roots with
integer coefficients. -/
theorem two_zsmul_weylVector_mem_span_simpleRoots :
    (2 : ℤ) • P.weylVector b ∈ Submodule.span ℤ (P.root '' b.support) := by
  classical
  have h : (2 : ℤ) • P.weylVector b = ∑ i with b.IsPos i, P.root i := by
    rw [← two_smul_weylVector, two_zsmul, two_smul]
  rw [h, b.span_int_root_support]
  exact sum_mem fun i _ => Submodule.subset_span (Set.mem_range_self i)

/-- The Weyl vector is the half-sum `RootPairing.Base.weylVector`, which is defined over a
commutative ring in which `2` is invertible. -/
theorem weylVector_eq_base_weylVector [Invertible (2 : R)] : P.weylVector b = b.weylVector := by
  rw [weylVector, Base.weylVector, invOf_eq_inv]

variable [P.IsCrystallographic] [P.IsReduced]

/-- The reflection in a simple root `α_j` sends `ρ` to `ρ - α_j`: it permutes the other positive
roots and sends `α_j` to `-α_j`. -/
theorem reflection_weylVector {j : ι} (hj : j ∈ b.support) :
    P.reflection j (P.weylVector b) = P.weylVector b - P.root j := by
  classical
  set S := Finset.univ.filter b.IsPos with hS
  have hjS : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, Base.isPos_of_mem_support hj⟩
  have hσ : ∀ i ∈ S.erase j, P.reflectionPerm j i ∈ S.erase j := by
    intro i hi
    obtain ⟨hij, hiS⟩ := Finset.mem_erase.1 hi
    have hpos : b.IsPos i := (Finset.mem_filter.1 hiS).2
    refine Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      hpos.reflectionPerm hj hij⟩⟩
    have h1 : P.reflectionPerm j j = i := by rw [← P.reflectionPerm_self j i, h]
    have h2 : b.height (P.reflectionPerm j j) = -b.height j := b.height_reflectionPerm_self j
    have h3 := Base.isPos_of_mem_support hj
    rw [h1] at h2
    rw [Base.isPos_iff] at hpos h3
    omega
  have hperm : ∑ i ∈ S.erase j, P.reflection j (P.root i) = ∑ i ∈ S.erase j, P.root i := by
    simp only [← root_reflectionPerm]
    exact Finset.sum_nbij' (P.reflectionPerm j) (P.reflectionPerm j) hσ hσ
      (fun i _ => P.reflectionPerm_self j i) (fun i _ => P.reflectionPerm_self j i)
      (fun i _ => rfl)
  have h2 : (2 : R) • P.reflection j (P.weylVector b) = (2 : R) • (P.weylVector b - P.root j) := by
    rw [← map_smul, smul_sub, two_smul_weylVector, ← hS, ← Finset.add_sum_erase S _ hjS, map_add,
      map_sum, hperm, reflection_apply_self, two_smul]
    abel
  exact smul_right_injective M (two_ne_zero (α := R)) h2

/-- The Weyl vector pairs to `1` with every simple coroot: `⟨ρ, α_j^∨⟩ = 1`. -/
theorem weylVector_coroot {j : ι} (hj : j ∈ b.support) :
    P.toLinearMap (P.weylVector b) (P.coroot j) = 1 := by
  have h := reflection_weylVector b hj
  rw [reflection_apply] at h
  have h' : (P.toLinearMap (P.weylVector b) (P.coroot j) - 1) • P.root j = 0 := by
    rw [sub_smul, one_smul]
    exact sub_eq_zero.2 (sub_right_injective h)
  rcases smul_eq_zero.1 h' with h0 | h0
  · exact sub_eq_zero.1 h0
  · exact absurd h0 (P.ne_zero j)

/-- In a root system the Weyl vector is the only vector that pairs to `1` with every simple
coroot. -/
theorem eq_weylVector_of_coroot [P.IsRootSystem] {x : M}
    (hx : ∀ j ∈ b.support, P.toLinearMap x (P.coroot j) = 1) : x = P.weylVector b := by
  have hker : ∀ y ∈ Submodule.span R (P.coroot '' b.support),
      P.toLinearMap (x - P.weylVector b) y = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, hj, rfl⟩ := hy
      rw [map_sub, LinearMap.sub_apply, hx j hj, weylVector_coroot b hj, sub_self]
    | zero => rw [map_zero]
    | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
    | smul a y _ hy => rw [map_smul, hy, smul_zero]
  have hzero : P.toLinearMap (x - P.weylVector b) = 0 := by
    ext y
    refine hker y ?_
    have htop : P.corootSpan R = ⊤ := IsRootSystem.span_coroot_eq_top
    rw [b.span_coroot_support, htop]
    exact Submodule.mem_top
  exact sub_eq_zero.1 (P.toPerfPair.injective (by simpa using hzero))

/-- The Weyl vector of a root system is the sum of the fundamental weights, the vectors `ϖ_i`
with `⟨ϖ_i, α_j^∨⟩ = δ_ij`. -/
theorem weylVector_eq_sum_fundamentalWeight [P.IsRootSystem] :
    P.weylVector b = ∑ i, b.fundamentalWeight i := by
  classical
  refine (eq_weylVector_of_coroot b fun j hj => ?_).symm
  have key : ∀ i : b.support, P.toLinearMap (b.fundamentalWeight i) (P.coroot j) =
      if i = ⟨j, hj⟩ then 1 else 0 := by
    intro i
    have h : P.toLinearMap (b.fundamentalWeight i) (P.coroot j) =
        b.toCoweightBasis.coord i (b.toCoweightBasis ⟨j, hj⟩) := by
      rw [Base.toCoweightBasis_apply]
      change P.toPerfPair (P.toPerfPair.symm _) _ = _
      rw [LinearEquiv.apply_symm_apply]
    rw [h, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  rw [map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun i _ => key i,
    Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]

/-- The Weyl vector `QuantumGroup.CartanDatum.rho` of a Cartan datum is given by its coordinates
`⟨ρ, α_j^∨⟩ = 1` in the fundamental weights; the Weyl vector of a root pairing has these
coordinates, for every Cartan datum indexed by the simple roots. -/
theorem weylVector_coroot_eq_cartanDatum_rho (C : QuantumGroup.CartanDatum b.support)
    (j : b.support) : P.toLinearMap (P.weylVector b) (P.coroot j) = ((C.rho j : ℤ) : R) := by
  rw [weylVector_coroot b j.2, QuantumGroup.CartanDatum.rho, Int.cast_one]

end Properties

section Lie

open LieAlgebra LieModule

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [IsKilling K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-- For a semisimple Lie algebra with a Cartan subalgebra `H` and a base `b` of its root system,
the Weyl vector is the linear form on `H` that is half the sum of the positive roots. -/
theorem weylVector_rootSystem_apply (b : (IsKilling.rootSystem H).Base) [DecidablePred b.IsPos]
    (x : H) : (IsKilling.rootSystem H).weylVector b x =
      (2 : K)⁻¹ * ∑ α with b.IsPos α, (α : H → K) x := by
  rw [weylVector, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  congr

/-- For a semisimple Lie algebra the Weyl vector takes the value `1` on the coroot of every simple
root. -/
theorem weylVector_rootSystem_coroot (b : (IsKilling.rootSystem H).Base) {α : H.root}
    (hα : α ∈ b.support) : (IsKilling.rootSystem H).weylVector b (IsKilling.coroot α.1) = 1 :=
  weylVector_coroot b hα

end Lie

end WeylVectorSanity
