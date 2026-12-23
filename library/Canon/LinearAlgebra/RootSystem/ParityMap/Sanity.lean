/-
Tests of the parity map of a based root datum.
-/
import Canon.LinearAlgebra.RootSystem.ParityMap
import Canon.Lemmas.RootSystem.ReductiveExamples
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Data.ZMod.Basic

/-!
# Tests of the parity map

* General properties: the first map vanishes on `μ` exactly when `(2ρ, μ)` is even; two
  cocharacters have the same value exactly when the signs `(−1)^(2ρ, μ)` agree; every coroot is
  sent to `0`, so the first map is constant on the classes modulo the coroot lattice; the second
  map composed with the quotient map is the first map, and it is the only map with this property.
* Independence of the base: two bases give the same pair of maps, as their sums `2ρ` differ by
  twice an element of the root lattice.
* Links: the first map is `RootPairing.Base.parity`, and the second map composed with
  the quotient map by the coroot lattice is that map.
* Examples, on the root data of `Canon.Lemmas.RootSystem.ReductiveExamples`: for `SL₂` the map on
  cocharacters is zero; for `PGL₂` it is reduction modulo `2`, and the map on `π₁(PGL₂)`, a group
  with two elements, is bijective; for `GL₂` the cocharacter `t ↦ diag (t, 1)`, whose class
  generates `π₁(GL₂) = ℤ`, is sent to `1`, and the cocharacter `t ↦ diag (t, t)` to `0`; for a
  torus both maps vanish; for `PGL₃`, where `2ρ = 2α₁ + 2α₂`, both maps vanish, although the
  first fundamental coweight pairs with the sum of the simple roots to `1`.
-/

noncomputable section

namespace ParityMapSanity

open RootPairing IntegralRootDatum

section General

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [AddCommGroup N]
  {P : RootDatum ι M N} [P.IsReduced] (b : P.Base)

open Classical in
/-- The first map sends `μ` to the class of the integer `(2ρ, μ)`. -/
theorem parityMap_fst_apply (μ : N) :
    b.parityMap.1 μ = ((P.toLinearMap (∑ i with b.IsPos i, P.root i) μ : ℤ) : ZMod 2) := rfl

open Classical in
/-- The first map vanishes on `μ` exactly when the integer `(2ρ, μ)` is even. -/
theorem parityMap_fst_eq_zero_iff (μ : N) :
    b.parityMap.1 μ = 0 ↔ Even (P.toLinearMap (∑ i with b.IsPos i, P.root i) μ) := by
  rw [parityMap_fst_apply, ZMod.intCast_zmod_eq_zero_iff_dvd, even_iff_two_dvd]
  rfl

/-- Two integers have the same class modulo `2` exactly when the signs `(−1)^a` and `(−1)^b`
agree. -/
theorem intCast_zmod_two_eq_iff (a c : ℤ) :
    (a : ZMod 2) = (c : ZMod 2) ↔ (-1 : ℤˣ) ^ a = (-1 : ℤˣ) ^ c := by
  have key : ∀ n : ℤ, ((n : ZMod 2) = 0 ∧ (-1 : ℤˣ) ^ n = 1) ∨
      ((n : ZMod 2) = 1 ∧ (-1 : ℤˣ) ^ n = -1) := fun n => by
    rcases Int.even_or_odd n with h | h
    · exact Or.inl ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd n 2).2 (even_iff_two_dvd.1 h),
        h.neg_one_zpow⟩
    · refine Or.inr ⟨?_, h.neg_one_zpow⟩
      obtain ⟨k, rfl⟩ := h
      push_cast
      rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]
  rcases key a with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases key c with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rw [h1, h2, h3, h4] <;> decide

open Classical in
/-- Two cocharacters have the same value under the first map exactly when the signs
`(−1)^(2ρ, μ)` and `(−1)^(2ρ, ν)` agree: the first map is `μ ↦ (−1)^(2ρ, μ)`, with the group of
signs written additively. -/
theorem parityMap_fst_eq_iff_neg_one_zpow (μ ν : N) :
    b.parityMap.1 μ = b.parityMap.1 ν ↔
      (-1 : ℤˣ) ^ (P.toLinearMap (∑ i with b.IsPos i, P.root i) μ) =
        (-1 : ℤˣ) ^ (P.toLinearMap (∑ i with b.IsPos i, P.root i) ν) := by
  rw [parityMap_fst_apply, parityMap_fst_apply, intCast_zmod_two_eq_iff]

/-- The first map is `RootPairing.Base.parity`. -/
theorem parityMap_fst_eq_parity : b.parityMap.1 = b.parity := rfl

/-- The first map vanishes on the coroot lattice. -/
theorem parityMap_fst_eq_zero_of_mem {μ : N} (hμ : μ ∈ P.corootSpan ℤ) : b.parityMap.1 μ = 0 :=
  b.corootSpan_le_ker_parity hμ

/-- The first map sends every coroot to `0`: the integer `(2ρ, α^∨)` is even for every root
`α`. -/
theorem parityMap_fst_coroot (i : ι) : b.parityMap.1 (P.coroot i) = 0 :=
  parityMap_fst_eq_zero_of_mem b (Submodule.subset_span (Set.mem_range_self i))

/-- The first map takes the same value on two cocharacters that differ by an element of the
coroot lattice. -/
theorem parityMap_fst_eq_of_sub_mem {μ ν : N} (h : μ - ν ∈ P.corootSpan ℤ) :
    b.parityMap.1 μ = b.parityMap.1 ν := by
  have := parityMap_fst_eq_zero_of_mem b h
  rwa [map_sub, sub_eq_zero] at this

/-- The second map sends the class of a cocharacter `μ` to the value of the first map on `μ`. -/
theorem parityMap_snd_mk (μ : N) :
    b.parityMap.2 (Submodule.Quotient.mk μ) = b.parityMap.1 μ := rfl

/-- The second map is the only map on the quotient by the coroot lattice whose composite with
the quotient map is the first map. -/
theorem parityMap_snd_unique (f : N ⧸ P.corootSpan ℤ →ₗ[ℤ] ZMod 2)
    (hf : ∀ μ : N, f (Submodule.Quotient.mk μ) = b.parityMap.1 μ) : f = b.parityMap.2 :=
  Submodule.linearMap_qext _ (LinearMap.ext hf)

/-- The second map is `RootPairing.Base.componentParity`. -/
theorem parityMap_snd_eq_componentParity : b.parityMap.2 = b.componentParity := rfl

/-- The second map sends the label of the component of `μ` to the parity of `μ`. -/
theorem parityMap_snd_mkQ (μ : N) :
    b.parityMap.2 ((P.corootSpan ℤ).mkQ μ) = b.parity μ := rfl

end General

section Independence

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [AddCommGroup N]
  {P : RootDatum ι M N}

open Classical in
/-- The sums of the positive roots for two bases differ by twice a sum of roots: a root that is
positive for `b` and not for `b'` has a negative that is positive for `b'` and not for `b`. -/
theorem sum_isPos_sub_sum_isPos (b b' : P.Base) :
    ∑ i with b.IsPos i, P.root i - ∑ i with b'.IsPos i, P.root i =
      2 • ∑ i with b.IsPos i ∧ ¬ b'.IsPos i, P.root i := by
  let := P.indexNeg
  have h1 : ∑ i with b.IsPos i, P.root i =
      ∑ i with b.IsPos i ∧ b'.IsPos i, P.root i + ∑ i with b.IsPos i ∧ ¬ b'.IsPos i, P.root i := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter b.IsPos) b'.IsPos,
      Finset.filter_filter, Finset.filter_filter]
  have h2 : ∑ i with b'.IsPos i, P.root i =
      ∑ i with b.IsPos i ∧ b'.IsPos i, P.root i + ∑ i with b'.IsPos i ∧ ¬ b.IsPos i, P.root i := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter b'.IsPos) b.IsPos,
      Finset.filter_filter, Finset.filter_filter]
    congr 2
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
  have h3 : ∑ i with b'.IsPos i ∧ ¬ b.IsPos i, P.root i =
      -∑ i with b.IsPos i ∧ ¬ b'.IsPos i, P.root i := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun i => -i) (fun i => -i) ?_ ?_ (fun i _ => neg_neg i)
      (fun i _ => neg_neg i) (fun i _ => ?_)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨(RootPairing.Base.IsPos.neg_iff_not b i).2 hi.2,
        fun h => (RootPairing.Base.IsPos.neg_iff_not b' i).1 h hi.1⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨(RootPairing.Base.IsPos.neg_iff_not b' i).2 hi.2,
        fun h => (RootPairing.Base.IsPos.neg_iff_not b i).1 h hi.1⟩
    · change P.root i = -P.root (P.reflectionPerm i i)
      rw [root_reflectionPerm, reflection_apply_self, neg_neg]
  rw [h1, h2, h3, two_nsmul]
  abel

/-- The parity map does not depend on the base: for two systems of positive roots the integers
`(2ρ, μ)` differ by an even number, so the two maps on cocharacters agree, and so do the maps
that they induce on `π₁(G)`. -/
theorem parityMap_eq_of_base [P.IsReduced] (b b' : P.Base) : b.parityMap = b'.parityMap := by
  classical
  have h1 : b.parityMap.1 = b'.parityMap.1 := by
    refine LinearMap.ext fun μ => ?_
    rw [parityMap_fst_apply, parityMap_fst_apply, ← sub_eq_zero, ← Int.cast_sub,
      ← LinearMap.sub_apply, ← map_sub, sum_isPos_sub_sum_isPos, map_nsmul, LinearMap.smul_apply,
      nsmul_eq_mul, Int.cast_mul]
    exact mul_eq_zero_of_left (by decide) _
  refine Prod.ext h1 (Submodule.linearMap_qext _ (LinearMap.ext fun μ => ?_))
  exact congrArg (fun f : N →ₗ[ℤ] ZMod 2 => f μ) h1

end Independence

section RankOne

/-- The first parity map of `rankOne a c h` sends the cocharacter `μ` to the class of `a μ`. -/
theorem parityMap_fst_rankOne (a c : ℤ) (h : a * c = 2) (μ : ℤ) :
    (rankOneBase a c h).parityMap.1 μ = ((a * μ : ℤ) : ZMod 2) := by
  classical
  obtain ⟨hT, hF⟩ := rankOneBase_isPos a c h
  rw [parityMap_fst_apply, Finset.sum_filter, Fintype.sum_bool, if_pos hT, if_neg hF, add_zero]
  rfl

/-- For `SL₂`, where `2ρ = 2`, the parity map on cocharacters is zero. -/
theorem parityMap_fst_sl2 (μ : ℤ) : sl2Base.parityMap.1 μ = 0 := by
  rw [parityMap_fst_rankOne, Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 from rfl, zero_mul]

/-- For `SL₂`, which is simply connected, the parity map on `π₁` is zero. -/
theorem parityMap_snd_sl2 : sl2Base.parityMap.2 = 0 := by
  refine (parityMap_snd_unique sl2Base 0 fun μ => ?_).symm
  rw [parityMap_fst_sl2, LinearMap.zero_apply]

/-- For `PGL₂`, where `2ρ = 1`, the parity map on cocharacters is the reduction modulo `2`. -/
theorem parityMap_fst_pgl2 (μ : ℤ) : pgl2Base.parityMap.1 μ = (μ : ZMod 2) := by
  rw [parityMap_fst_rankOne, one_mul]

/-- For `PGL₂`, the cocharacter `1` is odd. -/
theorem parityMap_fst_pgl2_one : pgl2Base.parityMap.1 1 = 1 := by
  rw [parityMap_fst_pgl2, Int.cast_one]

/-- For `PGL₂`, the parity map on `π₁` sends the class of the cocharacter `1` to `1`. -/
theorem parityMap_snd_pgl2_mk_one : pgl2Base.parityMap.2 (Submodule.Quotient.mk 1) = 1 := by
  rw [parityMap_snd_mk, parityMap_fst_pgl2_one]

/-- For `PGL₂`, the parity map on `π₁(PGL₂)`, a group with two elements, is bijective: the two
components of the affine Grassmannian have different parities. -/
theorem parityMap_snd_pgl2_bijective : Function.Bijective pgl2Base.parityMap.2 := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨μ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [parityMap_snd_mk, parityMap_fst_pgl2, ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
    obtain ⟨k, rfl⟩ := hx
    rw [Submodule.Quotient.mk_eq_zero]
    have h2 : (2 : ℤ) ∈ pgl2.corootSpan ℤ := Submodule.subset_span ⟨true, rfl⟩
    have := (pgl2.corootSpan ℤ).smul_mem k h2
    rwa [smul_eq_mul, mul_comm] at this
  · intro y
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective y
    exact ⟨Submodule.Quotient.mk n, by rw [parityMap_snd_mk, parityMap_fst_pgl2]⟩

end RankOne

section Torus

/-- For a torus, which has no roots, the parity map on cocharacters is zero. -/
theorem parityMap_fst_torus : torusBase.parityMap.1 = 0 := by
  classical
  apply LinearMap.ext
  intro μ
  rw [parityMap_fst_apply, Finset.univ_eq_empty, Finset.filter_empty, Finset.sum_empty, map_zero,
    LinearMap.zero_apply, Int.cast_zero, LinearMap.zero_apply]

/-- For a torus the parity map on `π₁` is zero. -/
theorem parityMap_snd_torus : torusBase.parityMap.2 = 0 := by
  refine (parityMap_snd_unique torusBase 0 fun μ => ?_).symm
  rw [parityMap_fst_torus, LinearMap.zero_apply, LinearMap.zero_apply]

end Torus

section GL2

/-- For `GL₂`, the parity map sends the cocharacter `t ↦ diag (t ^ a, t ^ c)` to the class of
`a - c`. -/
theorem parityMap_fst_gl2 (a c : ℤ) :
    gl2Base.parityMap.1 (dual ![a, c]) = ((a - c : ℤ) : ZMod 2) := by
  classical
  obtain ⟨hT, hF⟩ := gl2Base_isPos
  rw [parityMap_fst_apply, Finset.sum_filter, Fintype.sum_bool, if_pos hT, if_neg hF, add_zero]
  change ((dual ![a, c] (vecGL2 true) : ℤ) : ZMod 2) = _
  congr 1
  simp [dual_apply, vecGL2]
  ring

/-- For `GL₂`, the cocharacter `t ↦ diag (t, 1)`, whose class generates `π₁(GL₂) = ℤ`, is odd. -/
theorem parityMap_fst_gl2_first : gl2Base.parityMap.1 (dual ![1, 0]) = 1 := by
  rw [parityMap_fst_gl2]
  decide

/-- For `GL₂`, the central cocharacter `t ↦ diag (t, t)` is even. -/
theorem parityMap_fst_gl2_central : gl2Base.parityMap.1 (dual ![1, 1]) = 0 := by
  rw [parityMap_fst_gl2]
  decide

/-- For `GL₂`, the parity map on `π₁` sends the class of `t ↦ diag (t, 1)` to `1`: the
components of the affine Grassmannian of `GL₂` of odd index are the odd ones. -/
theorem parityMap_snd_gl2_first :
    gl2Base.parityMap.2 (Submodule.Quotient.mk (dual ![1, 0])) = 1 := by
  rw [parityMap_snd_mk, parityMap_fst_gl2_first]

end GL2

section PGL3

/-- For `PGL₃`, where `2ρ = 2α₁ + 2α₂`, the parity map on cocharacters is zero, although
`π₁(PGL₃)` has three elements. -/
theorem parityMap_fst_pgl3 : pgl3Base.parityMap.1 = 0 := by
  classical
  apply LinearMap.ext
  intro μ
  rw [parityMap_fst_apply, sum_isPos_pgl3, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 from rfl, zero_mul, LinearMap.zero_apply]

/-- For `PGL₃`, the first fundamental coweight is even, although it pairs with the sum
`α₁ + α₂` of the simple roots to `1`: the positive root `α₁ + α₂` that is not simple counts. -/
theorem parityMap_fst_pgl3_fundamental :
    pgl3Base.parityMap.1 (dual ![1, 0]) = 0 ∧
      pgl3.toLinearMap (∑ i ∈ pgl3Base.support, pgl3.root i) (dual ![1, 0]) = 1 := by
  refine ⟨by rw [parityMap_fst_pgl3, LinearMap.zero_apply], ?_⟩
  decide

/-- For `PGL₃` the parity map on `π₁` is zero. -/
theorem parityMap_snd_pgl3 : pgl3Base.parityMap.2 = 0 := by
  refine (parityMap_snd_unique pgl3Base 0 fun μ => ?_).symm
  rw [parityMap_fst_pgl3, LinearMap.zero_apply, LinearMap.zero_apply]

end PGL3

end ParityMapSanity

end
