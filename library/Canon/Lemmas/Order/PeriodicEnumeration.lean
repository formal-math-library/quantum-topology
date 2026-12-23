/-
Enumeration of a periodic set of integers by the integers.
-/
import Mathlib.Order.SuccPred.LinearLocallyFinite
import Mathlib.Data.Set.Card
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Tactic

/-!
# Periodic sets of integers

A nonempty set `A` of integers which is invariant under a translation by `m > 0` is unbounded
in both directions and locally finite, so its elements can be listed in increasing order by the
integers.  The listing `e` is periodic too: `e (k + n) = e k + m`, where `n` is the number of
elements of `A` in a period.  This is used to pass from the cut times of a closed curve to
those of the cut times that have some periodic property.

## Main statements

* `Int.eq_add_of_strictMono_of_surjective`: a strictly monotone surjection of the integers is a
  translation.
* `Int.exists_strictMono_range_eq_of_periodic`: the enumeration of a periodic set.
* `Int.ncard_setOf_enumeration`: counting in a period through the enumeration.
-/

open Set

namespace Int

/-- A strictly monotone surjective map of the integers to themselves is a translation. -/
theorem eq_add_of_strictMono_of_surjective {ψ : ℤ → ℤ} (hψ : StrictMono ψ)
    (hs : Function.Surjective ψ) (k : ℤ) : ψ k = ψ 0 + k := by
  have hstep : ∀ k, ψ (k + 1) = ψ k + 1 := by
    intro k
    have h1 : ψ k < ψ (k + 1) := hψ (lt_add_one k)
    by_contra hne
    obtain ⟨l, hl⟩ := hs (ψ k + 1)
    have h2 : k < l := by
      rw [← hψ.lt_iff_lt, hl]
      exact lt_add_one _
    have h3 : l < k + 1 := by
      rw [← hψ.lt_iff_lt, hl]
      omega
    omega
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih => rw [hstep, ih]; ring
  | pred i ih =>
    have := hstep (-(i : ℤ) - 1)
    rw [sub_add_cancel] at this
    rw [ih] at this
    omega

/-- **Enumeration of a periodic set of integers.**  A nonempty set of integers which is
invariant under the translation by `m > 0` is the range of a strictly monotone sequence `e`
indexed by the integers, and `e (k + n) = e k + m` for a positive number `n`: the number of
elements of the set in a period. -/
theorem exists_strictMono_range_eq_of_periodic {A : Set ℤ} {m : ℕ} (hm : 0 < m)
    (hA : ∀ k, k ∈ A ↔ k + m ∈ A) (hne : A.Nonempty) :
    ∃ (n : ℕ) (e : ℤ → ℤ), 0 < n ∧ StrictMono e ∧ Set.range e = A ∧ ∀ k, e (k + n) = e k + m := by
  classical
  have hsub : ∀ k, k ∈ A → k - m ∈ A := fun k hk => by
    rw [hA (k - m), sub_add_cancel]
    exact hk
  have : Nonempty ↥A := hne.to_subtype
  have : NoMaxOrder ↥A := ⟨fun a => ⟨⟨a + m, (hA a).1 a.2⟩, by
    rw [← Subtype.coe_lt_coe]
    change (a : ℤ) < a + m
    omega⟩⟩
  have : NoMinOrder ↥A := ⟨fun a => ⟨⟨a - m, hsub a a.2⟩, by
    rw [← Subtype.coe_lt_coe]
    change (a : ℤ) - m < a
    omega⟩⟩
  let _ := LinearLocallyFiniteOrder.succOrder ↥A
  let _ := LinearLocallyFiniteOrder.predOrder ↥A
  let φ : ↥A ≃o ℤ := orderIsoIntOfLinearSuccPredArch
  let e : ℤ → ℤ := fun k => (φ.symm k : ℤ)
  have he : StrictMono e := fun a b hab => by
    change ((φ.symm a : ↥A) : ℤ) < (φ.symm b : ↥A)
    rw [Subtype.coe_lt_coe]
    exact φ.symm.strictMono hab
  have hmem : ∀ k, e k ∈ A := fun k => (φ.symm k).2
  have heφ : ∀ a : ↥A, e (φ a) = a := fun a => by
    change ((φ.symm (φ a) : ↥A) : ℤ) = a
    rw [OrderIso.symm_apply_apply]
  -- the translation by `m` read through the enumeration
  let ψ : ℤ → ℤ := fun k => φ ⟨e k + m, (hA _).1 (hmem k)⟩
  have hψe : ∀ k, e (ψ k) = e k + m := fun k => heφ _
  have hψ : StrictMono ψ := fun a b hab => by
    rw [← he.lt_iff_lt, hψe, hψe]
    have := he hab
    omega
  have hψs : Function.Surjective ψ := fun l => by
    refine ⟨φ ⟨e l - m, hsub _ (hmem l)⟩, ?_⟩
    apply he.injective
    rw [hψe, heφ]
    change e l - m + m = e l
    ring
  have hψk := eq_add_of_strictMono_of_surjective hψ hψs
  have hpos : 0 < ψ 0 := by
    rw [← he.lt_iff_lt, hψe]
    omega
  refine ⟨(ψ 0).toNat, e, by omega, he, ?_, fun k => ?_⟩
  · ext a
    constructor
    · rintro ⟨k, rfl⟩
      exact hmem k
    · intro ha
      exact ⟨φ ⟨a, ha⟩, heφ ⟨a, ha⟩⟩
  · rw [Int.toNat_of_nonneg hpos.le, add_comm, ← hψk, hψe]

/-- In an enumeration of a periodic set of integers, the indices of a period with a periodic
property are as many as the elements of the set with this property in a period. -/
theorem ncard_setOf_enumeration {A : Set ℤ} {m n : ℕ} (hm : 0 < m) {e : ℤ → ℤ}
    (he : StrictMono e) (hr : Set.range e = A) (hen : ∀ k, e (k + n) = e k + m) (p : ℤ → Prop)
    (hp : ∀ k, p (k + m) ↔ p k) :
    {k : ℤ | 0 ≤ k ∧ k < n ∧ p (e k)}.ncard = {k : ℤ | 0 ≤ k ∧ k < m ∧ k ∈ A ∧ p k}.ncard := by
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  have hAper : ∀ k, k ∈ A ↔ k + m ∈ A := fun k => by
    rw [← hr]
    constructor
    · rintro ⟨l, rfl⟩
      exact ⟨l + n, hen l⟩
    · rintro ⟨l, hl⟩
      refine ⟨l - n, ?_⟩
      have := hen (l - n)
      rw [sub_add_cancel] at this
      omega
  have hAz : ∀ (z : ℤ) (k : ℤ), k + z * m ∈ A ↔ k ∈ A := by
    intro z
    induction z using Int.induction_on with
    | zero => intro k; simp
    | succ i ih =>
      intro k
      rw [show k + ((i : ℤ) + 1) * m = (k + i * m) + m by ring, ← hAper, ih]
    | pred i ih =>
      intro k
      rw [hAper (k + (-(i : ℤ) - 1) * m),
        show k + (-(i : ℤ) - 1) * m + m = k + -(i : ℤ) * m by ring, ih]
  have hpz : ∀ (z : ℤ) (k : ℤ), p (k + z * m) ↔ p k := by
    intro z
    induction z using Int.induction_on with
    | zero => intro k; simp
    | succ i ih =>
      intro k
      rw [show k + ((i : ℤ) + 1) * m = (k + i * m) + m by ring, hp, ih]
    | pred i ih =>
      intro k
      rw [← hp (k + (-(i : ℤ) - 1) * m),
        show k + (-(i : ℤ) - 1) * m + m = k + -(i : ℤ) * m by ring, ih]
  have hmod : ∀ k : ℤ, k % m = k + (-(k / m)) * m := fun k => by
    have := Int.emod_add_mul_ediv k m
    linarith
  have hen0 : e n = e 0 + m := by
    have := hen 0
    rwa [zero_add] at this
  have hinj : Set.InjOn (fun k => e k % (m : ℤ)) {k : ℤ | 0 ≤ k ∧ k < n ∧ p (e k)} := by
    intro a ha b hb hab
    simp only [Set.mem_ofPred_eq] at ha hb
    have ha1 : e 0 ≤ e a := he.monotone ha.1
    have ha2 : e a < e 0 + m := by
      rw [← hen0]
      exact he ha.2.1
    have hb1 : e 0 ≤ e b := he.monotone hb.1
    have hb2 : e b < e 0 + m := by
      rw [← hen0]
      exact he hb.2.1
    have hab' : e a % (m : ℤ) = e b % (m : ℤ) := hab
    have hdvd : (m : ℤ) ∣ e a - e b := Int.ModEq.dvd hab'.symm
    obtain ⟨q, hq⟩ := hdvd
    have hq0 : q = 0 := by
      by_contra hq0
      rcases lt_or_gt_of_ne hq0 with h | h
      · have : (m : ℤ) * q ≤ -m := by nlinarith
        omega
      · have : (m : ℤ) ≤ m * q := by nlinarith
        omega
    rw [hq0, mul_zero, sub_eq_zero] at hq
    exact he.injective hq
  rw [← hinj.ncard_image]
  congr 1
  ext k
  simp only [mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨l, ⟨h0, h1, h2⟩, rfl⟩
    refine ⟨Int.emod_nonneg _ hmz.ne', Int.emod_lt_of_pos _ hmz, ?_, ?_⟩
    · rw [hmod, hAz, ← hr]
      exact ⟨l, rfl⟩
    · rw [hmod, hpz]
      exact h2
  · rintro ⟨h0, h1, hkA, hpk⟩
    -- the translate of `k` in the window from `e 0`
    set z : ℤ := -((k - e 0) / m) with hz
    have hw1 : e 0 ≤ k + z * m := by
      have := Int.emod_add_mul_ediv (k - e 0) m
      have h3 := Int.emod_nonneg (k - e 0) hmz.ne'
      rw [hz]
      linarith
    have hw2 : k + z * m < e 0 + m := by
      have := Int.emod_add_mul_ediv (k - e 0) m
      have h3 := Int.emod_lt_of_pos (k - e 0) hmz
      rw [hz]
      linarith
    obtain ⟨l, hl⟩ : k + z * m ∈ Set.range e := by
      rw [hr, hAz]
      exact hkA
    refine ⟨l, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [← he.le_iff_le, hl]
      exact hw1
    · rw [← he.lt_iff_lt, hl, hen0]
      exact hw2
    · rw [hl, hpz]
      exact hpk
    · rw [hl, Int.add_mul_emod_self_right, Int.emod_eq_of_lt h0 h1]

end Int
