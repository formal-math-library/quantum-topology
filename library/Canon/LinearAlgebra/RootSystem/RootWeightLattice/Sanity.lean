import Canon.LinearAlgebra.RootSystem.RootWeightLattice
import Canon.Lemmas.RootSystem.RankOneRat
import Mathlib.Algebra.Lie.Weights.RootSystem

/-!
# Tests for the root lattice and the weight lattice
-/

namespace RootWeightLatticeSanity

open Module Submodule Set RootPairing

section General

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} (b : P.Base) [P.IsRootSystem]

/-- The pairings with the simple coroots determine an element of the space of roots. -/
lemma eq_of_toLinearMap_coroot_eq {x y : M}
    (h : ∀ j : b.support, P.toLinearMap x (P.coroot j) = P.toLinearMap y (P.coroot j)) : x = y := by
  apply P.toLinearMap.toPerfPair.injective
  apply b.toCoweightBasis.ext
  intro j
  simpa using h j

/-- The generators of the weight lattice are a family of fundamental weights. -/
lemma toLinearMap_symm_coord_coroot (i j : b.support) :
    P.toLinearMap (P.toLinearMap.toPerfPair.symm (b.toCoweightBasis.coord i)) (P.coroot j) =
      Finsupp.single j (1 : R) i := by
  rw [← LinearMap.toPerfPair_apply, LinearEquiv.apply_symm_apply, ← b.toCoweightBasis_apply j,
    Basis.coord_apply, Basis.repr_self]

/-- The fundamental weights exist: there are elements `λᵢ` of the space of roots such that `λᵢ`
pairs to `1` with the `i`-th simple coroot and to `0` with the other simple coroots. -/
theorem exists_fundamentalWeights :
    ∃ w : b.support → M, (∀ i, P.toLinearMap (w i) (P.coroot i) = 1) ∧
      ∀ i j, j ≠ i → P.toLinearMap (w i) (P.coroot j) = 0 :=
  ⟨fun i => P.toLinearMap.toPerfPair.symm (b.toCoweightBasis.coord i),
    fun i => by rw [toLinearMap_symm_coord_coroot, Finsupp.single_eq_same],
    fun i j hj => by rw [toLinearMap_symm_coord_coroot, Finsupp.single_eq_of_ne (Ne.symm hj)]⟩

/-- The weight lattice is the set of integer combinations of the fundamental weights, whichever
way these are given: if `λᵢ` pairs to `1` with the `i`-th simple coroot and to `0` with the others,
then the weight lattice is the integer span of the `λᵢ`. -/
theorem weightLattice_eq_span_range (w : b.support → M)
    (h₁ : ∀ i, P.toLinearMap (w i) (P.coroot i) = 1)
    (h₀ : ∀ i j, j ≠ i → P.toLinearMap (w i) (P.coroot j) = 0) :
    b.rootWeightLattice.2 = span ℤ (range w) := by
  have hw : w = fun i : b.support => P.toLinearMap.toPerfPair.symm (b.toCoweightBasis.coord i) := by
    funext i
    apply eq_of_toLinearMap_coroot_eq b
    intro j
    rw [toLinearMap_symm_coord_coroot]
    by_cases hj : j = i
    · rw [hj, h₁, Finsupp.single_eq_same]
    · rw [h₀ i j hj, Finsupp.single_eq_of_ne (Ne.symm hj)]
  rw [hw, Base.rootWeightLattice]

/-- The root lattice is the set of integer combinations of the simple roots. -/
theorem mem_rootLattice_iff (x : M) :
    x ∈ b.rootWeightLattice.1 ↔ ∃ c : b.support → ℤ, ∑ i, c i • P.root i = x := by
  rw [← mem_span_range_iff_exists_fun, Base.rootWeightLattice]
  have : P.root '' b.support = range fun i : b.support => P.root i := by
    ext; simp
  rw [this]

/-- The weight lattice is the set of elements whose pairings with the simple coroots are
integers. -/
theorem mem_weightLattice_iff (x : M) :
    x ∈ b.rootWeightLattice.2 ↔
      ∀ i ∈ b.support, ∃ n : ℤ, P.toLinearMap x (P.coroot i) = n := by
  classical
  rw [Base.rootWeightLattice, mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩ i hi
    refine ⟨c ⟨i, hi⟩, ?_⟩
    rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single ⟨i, hi⟩]
    · rw [map_zsmul, LinearMap.smul_apply, toLinearMap_symm_coord_coroot b _ ⟨i, hi⟩,
        Finsupp.single_eq_same, zsmul_eq_mul, mul_one]
    · intro j _ hj
      rw [map_zsmul, LinearMap.smul_apply, toLinearMap_symm_coord_coroot b _ ⟨i, hi⟩,
        Finsupp.single_eq_of_ne hj, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro h
    choose c hc using fun i : b.support => h i i.2
    refine ⟨c, ?_⟩
    apply eq_of_toLinearMap_coroot_eq b
    intro j
    rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single j]
    · rw [map_zsmul, LinearMap.smul_apply, toLinearMap_symm_coord_coroot, Finsupp.single_eq_same,
        zsmul_eq_mul, mul_one, hc j]
    · intro i _ hi
      rw [map_zsmul, LinearMap.smul_apply, toLinearMap_symm_coord_coroot,
        Finsupp.single_eq_of_ne hi, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- Every root lies in the root lattice, which is the integer span of all the roots. -/
theorem root_mem_rootLattice (i : ι) : P.root i ∈ b.rootWeightLattice.1 :=
  b.root_mem_span_int i

/-- The root lattice is the integer span of all the roots, so it does not depend on the base. -/
theorem rootLattice_eq_span_range_root : b.rootWeightLattice.1 = span ℤ (range P.root) :=
  b.span_int_root_support

/-- In a crystallographic root system the root lattice lies in the weight lattice. -/
theorem rootLattice_le_weightLattice [P.IsCrystallographic] :
    b.rootWeightLattice.1 ≤ b.rootWeightLattice.2 := by
  rw [rootLattice_eq_span_range_root, span_le]
  rintro - ⟨i, rfl⟩
  rw [SetLike.mem_coe, mem_weightLattice_iff]
  intro j _
  obtain ⟨n, hn⟩ := P.exists_value (S := ℤ) i j
  exact ⟨n, by rw [root_coroot_eq_pairing, ← hn]; rfl⟩

end General

section A1

open RootSystemA1Rat

/-- In type `A₁` with simple root `2`, the root lattice is the set of even integers. -/
theorem a1_mem_rootLattice_iff (x : ℚ) :
    x ∈ a1Base.rootWeightLattice.1 ↔ ∃ n : ℤ, x = 2 * n := by
  have h : a1.root '' (a1Base.support : Set ℤˣ) = {2} := by
    change a1.root '' ((({1} : Finset ℤˣ)) : Set ℤˣ) = {2}
    rw [Finset.coe_singleton, Set.image_singleton, a1_root]; norm_num
  rw [Base.rootWeightLattice, h, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, by rw [zsmul_eq_mul, mul_comm]⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, by rw [zsmul_eq_mul, mul_comm]⟩

/-- In type `A₁` with simple root `2`, the weight lattice is the set of all integers. -/
theorem a1_mem_weightLattice_iff (x : ℚ) :
    x ∈ a1Base.rootWeightLattice.2 ↔ ∃ n : ℤ, x = n := by
  rw [mem_weightLattice_iff]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h 1 (Finset.mem_singleton_self 1)
    rw [a1_toLinearMap, a1_coroot] at hn
    exact ⟨n, by rw [← hn]; norm_num⟩
  · rintro ⟨n, rfl⟩ i hi
    obtain rfl : i = 1 := Finset.mem_singleton.mp hi
    exact ⟨n, by rw [a1_toLinearMap, a1_coroot]; norm_num⟩

/-- In type `A₁` the fundamental weight `1` lies in the weight lattice and not in the root
lattice, and `1 / 2` lies in neither: the two lattices differ, with index `2`. -/
theorem a1_one_mem_weightLattice_notMem_rootLattice :
    (1 : ℚ) ∈ a1Base.rootWeightLattice.2 ∧ (1 : ℚ) ∉ a1Base.rootWeightLattice.1 ∧
      (1 / 2 : ℚ) ∉ a1Base.rootWeightLattice.2 ∧
      ∀ x ∈ a1Base.rootWeightLattice.2, 2 * x ∈ a1Base.rootWeightLattice.1 := by
  refine ⟨(a1_mem_weightLattice_iff 1).mpr ⟨1, by norm_num⟩, ?_, ?_, ?_⟩
  · rw [a1_mem_rootLattice_iff]
    rintro ⟨n, hn⟩
    have h : (2 * n : ℤ) = 1 := by exact_mod_cast hn.symm
    omega
  · rw [a1_mem_weightLattice_iff]
    rintro ⟨n, hn⟩
    have h : (2 * n : ℤ) = 1 := by
      have : (2 * (n : ℚ)) = 1 := by rw [← hn]; norm_num
      exact_mod_cast this
    omega
  · intro x hx
    obtain ⟨n, rfl⟩ := (a1_mem_weightLattice_iff x).mp hx
    exact (a1_mem_rootLattice_iff _).mpr ⟨n, rfl⟩

end A1

section Lie

open LieAlgebra.IsKilling LieModule

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [LieAlgebra.IsKilling K L] [FiniteDimensional K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (rootSystem H).Base)

/-- The source's setting: a finite-dimensional Lie algebra with nondegenerate Killing form, such
as a simple complex one, with a splitting Cartan subalgebra `H` and a base of simple roots in the
dual of `H`. The root lattice is the integer span of the roots, as linear forms on `H`. -/
theorem lie_rootLattice_eq :
    b.rootWeightLattice.1 = span ℤ (range fun α : H.root => (α.1 : Module.Dual K H)) :=
  rootLattice_eq_span_range_root b

/-- In the source's setting the weight lattice is the set of linear forms on the Cartan
subalgebra that take integer values at the simple coroots. -/
theorem lie_mem_weightLattice_iff (x : Module.Dual K H) :
    x ∈ b.rootWeightLattice.2 ↔ ∀ α ∈ b.support, ∃ n : ℤ, x (coroot α.1) = n :=
  mem_weightLattice_iff b x

/-- In the source's setting the root lattice lies in the weight lattice. -/
theorem lie_rootLattice_le_weightLattice : b.rootWeightLattice.1 ≤ b.rootWeightLattice.2 :=
  rootLattice_le_weightLattice b

end Lie

end RootWeightLatticeSanity
