import Canon.NumberTheory.ClassFieldTheory.HilbertClassField
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
import Mathlib.RingTheory.RamificationInertia.Basic

open scoped nonZeroDivisors

/-- Basic facts about the `p`-adic numbers: `ℤ_[p]` is a discrete valuation ring with maximal
ideal `(p)`, and `ℚ_[p]` is its field of fractions. -/
theorem PadicInt.isDiscreteValuationRing_maximalIdeal_isFractionRing (p : ℕ) [Fact p.Prime] :
    IsDiscreteValuationRing ℤ_[p] ∧ IsLocalRing.maximalIdeal ℤ_[p] = Ideal.span {(p : ℤ_[p])} ∧
      IsFractionRing ℤ_[p] ℚ_[p] :=
  ⟨inferInstance, PadicInt.maximalIdeal_eq_span_p (p := p), inferInstance⟩

namespace NumberField

namespace InfinitePlace

section Positive

variable {K : Type*} [Field K] {v : InfinitePlace K}

/-- `0` is positive at no real prime (fails if positivity is `σ(a) ≥ 0`). -/
theorem not_isPositiveAt_zero (hv : v.IsReal) : ¬IsPositiveAt hv 0 := by
  simp [IsPositiveAt]

/-- `-1` is positive at no real prime (fails if positivity is read off the absolute value `v(a)`,
or if the sign is flipped to `σ(a) < 0`). -/
theorem not_isPositiveAt_neg_one (hv : v.IsReal) : ¬IsPositiveAt hv (-1) := by
  simp only [IsPositiveAt, map_neg, map_one]
  norm_num

/-- At the real prime of `ℚ`, positivity is the usual order: `a` is positive iff `0 < a` (fails
under `≥`, under the absolute value, and under a sign flip). -/
theorem isPositiveAt_rat_iff (a : ℚ) : IsPositiveAt Rat.isReal_infinitePlace a ↔ 0 < a := by
  simp [IsPositiveAt]

end Positive

section Split

variable {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L]

/-- Every real prime of `K` splits in the trivial extension `K / K`. -/
theorem isSplitIn_self {v : InfinitePlace K} (hv : v.IsReal) : v.IsSplitIn K := by
  refine ⟨hv, fun w hw => ?_⟩
  have h : w = v := (comap_id w).symm.trans hw
  exact h ▸ hv

/-- For a real prime, splitting is Mathlib's `IsUnramifiedIn`: every place above is unramified. -/
theorem isSplitIn_iff_isUnramifiedIn {v : InfinitePlace K} (hv : v.IsReal) :
    v.IsSplitIn L ↔ v.IsUnramifiedIn L := by
  constructor
  · rintro ⟨-, h⟩ w hw
    exact isUnramified_iff.mpr (Or.inl (h w hw))
  · intro h
    refine ⟨hv, fun w hw => ?_⟩
    rcases isUnramified_iff.mp (h w hw) with hr | hc
    · exact hr
    · rw [hw] at hc
      exact absurd hv (not_isReal_iff_isComplex.mpr hc)

/-- For every infinite place `v` (real or complex), ramifying in `L` is the negation of Mathlib's
`IsUnramifiedIn`; in particular a complex place never ramifies. -/
theorem isRamifiedIn_iff_not_isUnramifiedIn (v : InfinitePlace K) :
    v.IsRamifiedIn L ↔ ¬v.IsUnramifiedIn L := by
  by_cases hv : v.IsReal
  · show v.IsReal ∧ ¬v.IsSplitIn L ↔ _
    rw [isSplitIn_iff_isUnramifiedIn hv]
    exact ⟨fun h => h.2, fun h => ⟨hv, h⟩⟩
  · refine ⟨fun h => absurd h.1 hv, fun h => (h fun w hw => ?_).elim⟩
    refine isUnramified_iff.mpr (Or.inr ?_)
    rw [hw]
    exact not_isReal_iff_isComplex.mp hv

/-- The real prime of `ℚ` ramifies in `ℚ(ζ₃)` (a totally complex field). -/
theorem isRamifiedIn_rat_cyclotomicField_three :
    Rat.infinitePlace.IsRamifiedIn (CyclotomicField 3 ℚ) := by
  have := @IsCyclotomicExtension.Rat.isTotallyComplex 3 _ (CyclotomicField 3 ℚ) _ _
    (CyclotomicField.isCyclotomicExtension 3 ℚ) (by norm_num)
  refine ⟨Rat.isReal_infinitePlace, fun h => ?_⟩
  obtain ⟨w, hw⟩ := comap_surjective (K := CyclotomicField 3 ℚ) Rat.infinitePlace
  exact not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w) (h.2 w hw)

end Split

end InfinitePlace

/-- Over an extension with `𝓞 K → 𝓞 L` bijective, every prime has `e = f = 1` (from the
fundamental identity `∑ e f = [𝓞 L : 𝓞 K] = 1`). -/
private theorem ramificationIdx_eq_one_and_inertiaDeg_eq_one {K L : Type*} [Field K]
    [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (h : Function.Bijective (algebraMap (𝓞 K) (𝓞 L))) (p : Ideal (𝓞 K)) [p.IsPrime]
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver p] :
    P.ramificationIdx (𝓞 K) = 1 ∧ P.inertiaDeg (𝓞 K) = 1 := by
  have : Fintype (p.primesOver (𝓞 L)) :=
    (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 L) p).fintype
  have hsum := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 L)
  rw [Module.finrank_of_bijective_algebraMap h] at hsum
  have hle : P.ramificationIdx (𝓞 K) * P.inertiaDeg (𝓞 K) ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun q : p.primesOver (𝓞 L) =>
      q.1.ramificationIdx (𝓞 K) * q.1.inertiaDeg (𝓞 K))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Ideal.primesOver.mk p P))
  have hpos := Nat.mul_pos (Ideal.ramificationIdx_pos P (𝓞 K)) (Ideal.inertiaDeg_pos P (𝓞 K))
  exact mul_eq_one.mp (le_antisymm hle hpos)

private theorem ramificationIdx_eq_one_of_bijective {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (h : Function.Bijective (algebraMap (𝓞 K) (𝓞 L)))
    (P : Ideal (𝓞 L)) [P.IsPrime] : P.ramificationIdx (𝓞 K) = 1 :=
  (ramificationIdx_eq_one_and_inertiaDeg_eq_one h (P.under (𝓞 K)) P).1

private theorem splits_of_bijective {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (h : Function.Bijective (algebraMap (𝓞 K) (𝓞 L)))
    (p : Ideal (𝓞 K)) (hp : p.IsPrime) : ∀ P : Ideal (𝓞 L), P.IsPrime → P.LiesOver p →
      P.ramificationIdx (𝓞 K) = 1 ∧ P.inertiaDeg (𝓞 K) = 1 := fun P hP hPp => by
  have := hp
  have := hP
  have := hPp
  exact ramificationIdx_eq_one_and_inertiaDeg_eq_one h p P

private theorem bijective_algebraMap_self (K : Type*) [Field K] :
    Function.Bijective (algebraMap (𝓞 K) (𝓞 K)) :=
  ⟨RingOfIntegers.algebraMap.injective K K, fun y => ⟨y, rfl⟩⟩

variable (K : Type*) [Field K] [NumberField K]

/-- The trivial extension `K / K` is unramified at every prime, finite and real (this would fail
under a different reading of the real-prime condition: `K` may have complex places). -/
theorem isUnramifiedEverywhere_self : IsUnramifiedEverywhere K K := by
  refine ⟨fun P hP _ => ?_, fun v hv => InfinitePlace.isSplitIn_self hv⟩
  have := hP
  exact ramificationIdx_eq_one_of_bijective (bijective_algebraMap_self K) P

omit [NumberField K] in
variable {K} in
/-- Unramified everywhere is `e = 1` at the nonzero primes together with Mathlib's
`IsUnramifiedAtInfinitePlaces` (fails if the real-prime condition is dropped or read differently,
and if `e = 1` is replaced by `f = 1`). -/
theorem isUnramifiedEverywhere_iff (L : Type*) [Field L] [Algebra K L] :
    IsUnramifiedEverywhere K L ↔
      (∀ P : Ideal (𝓞 L), P.IsPrime → P ≠ ⊥ → P.ramificationIdx (𝓞 K) = 1) ∧
        IsUnramifiedAtInfinitePlaces K L := by
  refine and_congr_right fun _ => ⟨fun h => ⟨fun w => ?_⟩, fun h v hv => ?_⟩
  · rcases (w.comap (algebraMap K L)).isReal_or_isComplex with hr | hc
    · exact InfinitePlace.isUnramified_iff.mpr (Or.inl ((h _ hr).2 w rfl))
    · exact InfinitePlace.isUnramified_iff.mpr (Or.inr hc)
  · exact (InfinitePlace.isSplitIn_iff_isUnramifiedIn hv).mpr fun w _ => h.isUnramified w

/-- `ℚ(ζ₃) / ℚ` is not unramified: the real prime of `ℚ` becomes complex. -/
theorem not_isUnramifiedEverywhere_rat_cyclotomicField_three :
    ¬IsUnramifiedEverywhere ℚ (CyclotomicField 3 ℚ) := fun h =>
  InfinitePlace.isRamifiedIn_rat_cyclotomicField_three.2 (h.2 _ Rat.isReal_infinitePlace)

/-- `K` itself is the class field of the whole class group `H = C`: every prime splits in `K / K`
and every prime lies in `H~ = I`. -/
theorem isClassFieldFor_top_self : IsClassFieldFor K (⊤ : Subgroup (ClassGroup (𝓞 K))) := by
  refine ⟨isUnramifiedEverywhere_self K, inferInstance, fun p hp hp0 => ?_⟩
  exact ⟨fun _ => Subgroup.mem_comap.mpr (Subgroup.mem_top _),
    fun _ => splits_of_bijective (bijective_algebraMap_self K) p hp⟩

/-- `K` is a class field of the trivial subgroup `H = 1` exactly when every nonzero prime of `𝓞 K`
is principal (`H~` is the group of principal ideals, and every prime splits in `K / K`). -/
theorem isClassFieldFor_bot_self_iff : IsClassFieldFor K (⊥ : Subgroup (ClassGroup (𝓞 K))) ↔
    ∀ p : Ideal (𝓞 K), p.IsPrime → p ≠ ⊥ → p.IsPrincipal := by
  constructor
  · rintro ⟨-, -, h⟩ p hp hp0
    have hmem := (h p hp hp0).mp (splits_of_bijective (bijective_algebraMap_self K) p hp)
    rwa [Subgroup.mem_comap, Subgroup.mem_bot, ClassGroup.mk_mk0,
      ClassGroup.mk0_eq_one_iff] at hmem
  · intro h
    refine ⟨isUnramifiedEverywhere_self K, inferInstance, fun p hp hp0 =>
      ⟨fun _ => ?_, fun _ => splits_of_bijective (bijective_algebraMap_self K) p hp⟩⟩
    rw [Subgroup.mem_comap, Subgroup.mem_bot, ClassGroup.mk_mk0, ClassGroup.mk0_eq_one_iff]
    exact h p hp hp0

end NumberField
