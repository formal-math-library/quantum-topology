/-
Properties of the rational derived series.
-/
import Canon.TopologicalFour.InfiniteRank.RationalDerivedSeries
import Canon.GroupTheory.PolyTorsionFreeAbelian
import Mathlib.GroupTheory.Solvable
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Properties of the rational derived series

The terms are mapped into one another by every homomorphism, so they are normal; the quotient by
a term is poly-torsion-free-abelian and solvable of at most that length; and a quotient of
successive terms embeds in the rational abelianisation of the larger one.

## Main results

* `TopologicalFour.InfiniteRank.isPolyTorsionFreeAbelian_quotient_rationalDerivedSeries`: the
  quotient by a term is PTFA.
* `TopologicalFour.InfiniteRank.mem_rationalDerivedSeries_succ_iff_tmul_eq_zero`: the kernel of
  the map of a term to its rational abelianisation is the next term.
-/

open scoped commutatorElement TensorProduct nonZeroDivisors

namespace TopologicalFour.InfiniteRank

variable {G H : Type*} [Group G] [Group H]

/-- An element lies in the next term exactly when it lies in the one before and a power of it is
a product of commutators there. -/
theorem mem_rationalDerivedSeries_succ {n : ℕ} {x : G} :
    x ∈ rationalDerivedSeries G (n + 1) ↔ x ∈ rationalDerivedSeries G n ∧
      ∃ k : ℕ, 0 < k ∧ x ^ k ∈ ⁅rationalDerivedSeries G n, rationalDerivedSeries G n⁆ := by
  rw [← Subgroup.map_subtype_commutator]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨k, hk, h⟩ := isOfFinOrder_iff_pow_eq_one.1 (hy : IsOfFinOrder _)
    rw [← map_pow, ← MonoidHom.mem_ker, Abelianization.ker_of] at h
    exact ⟨y.2, k, hk, y ^ k, h, map_pow _ _ _⟩
  · rintro ⟨hx, k, hk, y, hy, hyx⟩
    obtain rfl : y = ⟨x, hx⟩ ^ k := Subtype.ext (hyx.trans (SubgroupClass.coe_pow ⟨x, hx⟩ k).symm)
    refine ⟨⟨x, hx⟩, isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk, ?_⟩, rfl⟩
    rwa [← map_pow, ← MonoidHom.mem_ker, Abelianization.ker_of]

/-- The terms decrease. -/
theorem antitone_rationalDerivedSeries : Antitone (rationalDerivedSeries G) :=
  antitone_nat_of_succ_le fun _ _ hx => (mem_rationalDerivedSeries_succ.1 hx).1

/-- Commutators of a term lie in the next one. -/
theorem commutator_le_rationalDerivedSeries_succ (n : ℕ) :
    ⁅rationalDerivedSeries G n, rationalDerivedSeries G n⁆ ≤ rationalDerivedSeries G (n + 1) :=
  fun x hx => mem_rationalDerivedSeries_succ.2
    ⟨Subgroup.commutator_le_self _ hx, 1, one_pos, by rwa [pow_one]⟩

/-- An element of a term with a non-zero power in the next term lies there. -/
theorem mem_rationalDerivedSeries_succ_of_pow_mem {n k : ℕ} {x : G} (hk : 0 < k)
    (hx : x ∈ rationalDerivedSeries G n) (hxk : x ^ k ∈ rationalDerivedSeries G (n + 1)) :
    x ∈ rationalDerivedSeries G (n + 1) := by
  obtain ⟨-, l, hl, h⟩ := mem_rationalDerivedSeries_succ.1 hxk
  exact mem_rationalDerivedSeries_succ.2 ⟨hx, k * l, Nat.mul_pos hk hl, by rwa [pow_mul]⟩

/-- The terms contain those of the derived series. -/
theorem derivedSeries_le_rationalDerivedSeries' (n : ℕ) :
    derivedSeries G n ≤ rationalDerivedSeries G n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact (Subgroup.commutator_mono ih ih).trans (commutator_le_rationalDerivedSeries_succ n)

/-- Every homomorphism maps a term into the term of the same index. -/
theorem map_rationalDerivedSeries_le (f : G →* H) (n : ℕ) :
    (rationalDerivedSeries G n).map f ≤ rationalDerivedSeries H n := by
  induction n with
  | zero => exact le_top
  | succ n ih =>
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hxn, k, hk, h⟩ := mem_rationalDerivedSeries_succ.1 hx
    refine mem_rationalDerivedSeries_succ.2 ⟨ih ⟨x, hxn, rfl⟩, k, hk, ?_⟩
    have := Subgroup.mem_map_of_mem f h
    rw [Subgroup.map_commutator, map_pow] at this
    exact Subgroup.commutator_mono ih ih this

/-- The terms are normal. -/
instance normal_rationalDerivedSeries (n : ℕ) : (rationalDerivedSeries G n).Normal :=
  ⟨fun _ hx g =>
    map_rationalDerivedSeries_le (MulAut.conj g).toMonoidHom n (Subgroup.mem_map_of_mem _ hx)⟩

/-- **The quotient by a term is PTFA.** -/
theorem isPolyTorsionFreeAbelian_quotient_rationalDerivedSeries (n : ℕ) :
    Group.IsPolyTorsionFreeAbelian (G ⧸ rationalDerivedSeries G n) := by
  refine ⟨n, fun i => (rationalDerivedSeries G i).map (QuotientGroup.mk' _),
    Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _),
    (Subgroup.map_eq_bot_iff _).2 (QuotientGroup.ker_mk' _).ge, fun i hi => ?_⟩
  refine ⟨Subgroup.map_mono (antitone_rationalDerivedSeries (Nat.le_succ i)), ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨_, commutator_le_rationalDerivedSeries_succ i
      (Subgroup.commutator_mem_commutator ha hb), map_commutatorElement _ a b⟩
  · rintro _ ⟨a, ha, rfl⟩ k hk h
    rw [← map_pow] at h
    refine ⟨a, mem_rationalDerivedSeries_succ_of_pow_mem hk ha ?_, rfl⟩
    rwa [← Subgroup.mem_comap, Subgroup.comap_map_eq_self] at h
    rw [QuotientGroup.ker_mk']
    exact antitone_rationalDerivedSeries hi

/-- The derived series of the quotient by a term reaches the identity at that index. -/
theorem derivedSeries_quotient_rationalDerivedSeries (n : ℕ) :
    derivedSeries (G ⧸ rationalDerivedSeries G n) n = ⊥ := by
  rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective _), Subgroup.map_eq_bot_iff,
    QuotientGroup.ker_mk']
  exact derivedSeries_le_rationalDerivedSeries' n

/-- An element of a term lies in the next one exactly when its class in the rational
abelianisation of the term vanishes. -/
theorem mem_rationalDerivedSeries_succ_iff_tmul_eq_zero {n : ℕ}
    (x : rationalDerivedSeries G n) :
    (x : G) ∈ rationalDerivedSeries G (n + 1) ↔
      (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of x) = 0 := by
  set a := Abelianization.of x
  have key : (x : G) ∈ rationalDerivedSeries G (n + 1) ↔ IsOfFinOrder a :=
    ⟨fun ⟨y, hy, hyx⟩ => by rw [show a = _ from congrArg _ (Subtype.ext hyx).symm]; exact hy,
      fun h => ⟨x, h, rfl⟩⟩
  rw [key, isOfFinOrder_iff_zpow_eq_one]
  have : IsLocalizedModule ℤ⁰
      (TensorProduct.mk ℤ ℚ (Additive (Abelianization (rationalDerivedSeries G n))) 1) :=
    (isLocalizedModule_iff_isBaseChange ℤ⁰ ℚ _).2 (TensorProduct.isBaseChange ℤ _ ℚ)
  rw [← TensorProduct.mk_apply, IsLocalizedModule.eq_zero_iff ℤ⁰]
  constructor
  · rintro ⟨k, hk, h⟩
    exact ⟨⟨k, mem_nonZeroDivisors_of_ne_zero hk⟩,
      (ofMul_zpow k a).symm.trans (congrArg _ h)⟩
  · rintro ⟨k, h⟩
    exact ⟨k, nonZeroDivisors.coe_ne_zero k, congrArg Additive.toMul h⟩

end TopologicalFour.InfiniteRank
