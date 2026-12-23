import Canon.Lemmas.LowRank.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Modular data of rank five with a transitive Galois action: coordinates modulo eleven

Let the powers of one Galois permutation of modular data with Galois symmetry on five labels
carry the unit to every label.  This file brings such data into the coordinates in which the
fusion rule can be computed.  With `t x = θ x / γ`, the relation `σ² (t x) = t (π x)` shows
that the five numbers `t x` are pairwise distinct and that they are the images of `t one = γ⁻¹`
under the squares of the field automorphisms; so the squares of the units modulo the order `m`
of `γ⁻¹` form a group of order five, `m` divides `264` and `11` divides `m`.  Hence
`t x = η ζ ^ r x` for a sixth root of unity `η`, a primitive `11`-th root of unity `ζ` and a
bijection `r` from the labels to the nonzero squares modulo `11`, and the entry at the unit of
the relation `s t s = t⁻¹ s t⁻¹`, moved by the field automorphisms, becomes a finite Fourier
system for the squares `(S one y / D) ^ 2`.

* `ModularData.IsCongruenceData.exists_pos_eq_sq_div`: the numbers `(S one y / D) ^ 2` are
  positive and add up to one.
* `ModularData.IsCongruenceData.exists_eleven_coordinates`: the coordinates `ζ`, `r`, the twists
  `θ x = ζ ^ (r x - 1)`, the action of the Galois permutations on `r`, and the Fourier system.
-/

namespace ModularData.IsCongruenceData

open Finset
open scoped ComplexConjugate

variable {I : Type*} [Fintype I] [DecidableEq I] {N : I → I → I → ℕ} {dual : I → I} {one : I}
  {S : Matrix I I ℂ} {d θ : I → ℂ} {D γ : ℂ}


/-- A natural number prime to a divisor `o` of `24` has its square congruent to `1` modulo `o`. -/
private theorem sq_modEq_one_of_dvd_twentyFour {o q : ℕ} (ho : o ∣ 24) (hq : q.Coprime o) :
    q ^ 2 ≡ 1 [MOD o] := by
  have ho' : o ∈ Nat.divisors 24 := Nat.mem_divisors.2 ⟨ho, by norm_num⟩
  have key : ∀ o ∈ Nat.divisors 24, ∀ r < o, r.Coprime o → r ^ 2 % o = 1 % o := by decide
  have hpos : 0 < o := Nat.pos_of_mem_divisors ho'
  have h1 := key o ho' (q % o) (Nat.mod_lt _ hpos) (by
    rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]; exact hq)
  unfold Nat.ModEq
  rw [Nat.pow_mod, h1]

/-- A modulus `m` all of whose units have order dividing `10` divides `264`. -/
private theorem dvd_of_forall_units_pow_ten {m : ℕ} [NeZero m] (h : ∀ u : (ZMod m)ˣ, u ^ 10 = 1) :
    m ∣ 264 := by
  have hm : m ≠ 0 := NeZero.ne m
  -- the same holds for the divisors of `m`
  have hd : ∀ d, d ∣ m → ∀ v : (ZMod d)ˣ, v ^ 10 = 1 := fun d hdm v => by
    obtain ⟨u, rfl⟩ := ZMod.unitsMap_surjective hdm v
    rw [← map_pow, h u, map_one]
  -- the prime divisors of `m` are `2`, `3` and `11`
  have hp : ∀ p, p.Prime → p ∣ m → p = 2 ∨ p = 3 ∨ p = 11 := fun p pp hpm => by
    have := Fact.mk pp
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have h1 : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
    have h2 : p - 1 ∣ 10 := h1 ▸ orderOf_dvd_of_pow_eq_one (hd p hpm g)
    have h3 : p - 1 ≤ 10 := Nat.le_of_dvd (by norm_num) h2
    have h4 : p ≤ 11 := by omega
    have h5 := pp.two_le
    interval_cases p <;> first | omega | exact absurd pp (by decide)
  -- the exponents
  have h16 : ¬ 2 ^ 4 ∣ m := fun hdm => by
    have := hd _ hdm (ZMod.unitOfCoprime 3 (by decide))
    have h2 := congrArg Units.val this
    rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime] at h2
    revert h2
    decide
  have h9 : ¬ 3 ^ 2 ∣ m := fun hdm => by
    have := hd _ hdm (ZMod.unitOfCoprime 2 (by decide))
    have h2 := congrArg Units.val this
    rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime] at h2
    revert h2
    decide
  have h121 : ¬ 11 ^ 2 ∣ m := fun hdm => by
    have := hd _ hdm (ZMod.unitOfCoprime 2 (by decide))
    have h2 := congrArg Units.val this
    rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime] at h2
    revert h2
    decide
  rw [← Nat.factorization_le_iff_dvd hm (by norm_num)]
  intro p
  by_cases pp : p.Prime
  · by_cases hpm : p ∣ m
    · rcases hp p pp hpm with rfl | rfl | rfl
      · have h1 : ¬ 4 ≤ m.factorization 2 := fun h4 =>
          h16 ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hm).2 h4)
        have h2 : 3 ≤ (264).factorization 2 :=
          (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by norm_num)).1 (by norm_num)
        omega
      · have h1 : ¬ 2 ≤ m.factorization 3 := fun h4 =>
          h9 ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hm).2 h4)
        have h2 : 1 ≤ (264).factorization 3 :=
          (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by norm_num)).1 (by norm_num)
        omega
      · have h11 : Nat.Prime 11 := by norm_num
        have h1 : ¬ 2 ≤ m.factorization 11 := fun h4 =>
          h121 ((Nat.Prime.pow_dvd_iff_le_factorization h11 hm).2 h4)
        have h2 : 1 ≤ (264).factorization 11 :=
          (Nat.Prime.pow_dvd_iff_le_factorization h11 (by norm_num)).1 (by norm_num)
        omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hpm]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ pp]
    exact Nat.zero_le _


/-- If the powers of a permutation carry a point `o` to every point, a positive power that
fixes `o` has exponent at least the number of points. -/
private theorem card_le_of_pow_apply_eq {π : Equiv.Perm I} {o : I}
    (hπ : ∀ x, ∃ k : ℕ, (π ^ k) o = x) {k : ℕ} (hk : 0 < k) (hko : (π ^ k) o = o) :
    Fintype.card I ≤ k := by
  have hper : ∀ j, (π ^ (j % k)) o = (π ^ j) o := fun j => by
    have h1 : ∀ n : ℕ, ((π ^ k) ^ n) o = o := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, Equiv.Perm.mul_apply, hko, ih]
    conv_rhs => rw [← Nat.mod_add_div j k, pow_add, pow_mul, Equiv.Perm.mul_apply, h1]
  have hsub : (univ : Finset I) ⊆ (range k).image fun j => (π ^ j) o := fun x _ => by
    obtain ⟨j, rfl⟩ := hπ x
    exact mem_image.2 ⟨j % k, mem_range.2 (Nat.mod_lt _ hk), hper j⟩
  calc Fintype.card I = (univ : Finset I).card := rfl
    _ ≤ ((range k).image fun j => (π ^ j) o).card := card_le_card hsub
    _ ≤ (range k).card := card_image_le
    _ = k := card_range k

/-- If the powers of a permutation carry a point `o` to every point, the power whose exponent
is the number of points fixes `o`. -/
private theorem pow_card_apply_eq {π : Equiv.Perm I} {o : I}
    (hπ : ∀ x, ∃ k : ℕ, (π ^ k) o = x) : (π ^ Fintype.card I) o = o := by
  have key : ∀ i j : ℕ, i < j → j ≤ Fintype.card I → (π ^ i) o = (π ^ j) o →
      (π ^ Fintype.card I) o = o := fun i j hij hj he => by
    have h1 : (π ^ (j - i)) o = o := by
      apply (π ^ i).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hij.le, he]
    have h2 := card_le_of_pow_apply_eq hπ (Nat.sub_pos_of_lt hij) h1
    have h3 : j - i = Fintype.card I := by omega
    rw [← h3, h1]
  obtain ⟨i, hi, j, hj, hij, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range (Fintype.card I + 1)) (t := (univ : Finset I)) (f := fun j => (π ^ j) o)
    (by simp) (fun _ _ => mem_univ _)
  rw [mem_range] at hi hj
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · exact key i j hlt (by omega) he
  · exact key j i hlt (by omega) he.symm

/-- The normalised twist of the image of the unit under a Galois permutation. -/
private theorem theta_perm_one_div (h : IsCongruenceData N dual one S d θ D γ) (τ : ℂ ≃+* ℂ) :
    θ (h.perm τ one) / γ = τ (τ γ⁻¹) := by
  rw [← h.galois_perm_twist τ one, h.pre.hθ1, one_div]

/-- If the powers of one Galois permutation carry the unit to every one of five labels, the
normalised twists `θ x / γ` are pairwise distinct. -/
private theorem injective_theta_div (h : IsCongruenceData N dual one S d θ D γ)
    (hcard : Fintype.card I = 5) (σ : ℂ ≃+* ℂ) (hσ : ∀ x, ∃ k : ℕ, (h.perm σ ^ k) one = x) :
    Function.Injective fun x => θ x / γ := by
  set z : ℂ := γ⁻¹ with hz
  set ρ : RingAut ℂ := σ * σ with hρ
  have hT : ∀ k : ℕ, θ ((h.perm σ ^ k) one) / γ = (ρ ^ k) z := fun k => by
    rw [← map_pow, h.theta_perm_one_div, hρ, (Commute.refl σ).mul_pow, RingAut.mul_apply]
  have h5 : (ρ ^ 5) z = z := by
    rw [← hT, ← hcard, pow_card_apply_eq hσ, h.pre.hθ1, one_div]
  -- the automorphisms that fix `z`
  let H : Subgroup (RingAut ℂ) :=
    { carrier := {g | g z = z}
      mul_mem' := fun {a b} ha hb => by
        show (a * b) z = z
        rw [RingAut.mul_apply, show b z = z from hb, show a z = z from ha]
      one_mem' := rfl
      inv_mem' := fun {a} ha => by
        show a⁻¹ z = z
        rw [RingAut.inv_apply]
        exact (RingEquiv.symm_apply_eq a).2 (show a z = z from ha).symm }
  have hH : ∀ g : RingAut ℂ, g ∈ H ↔ g z = z := fun g => Iff.rfl
  intro x y hxy
  by_contra hne
  obtain ⟨i, rfl⟩ := hσ x
  obtain ⟨j, rfl⟩ := hσ y
  have hxy' : (ρ ^ i) z = (ρ ^ j) z := by rw [← hT, ← hT]; exact hxy
  -- `ρ` fixes `z`
  have hmod : ∀ k : ℕ, (h.perm σ ^ (k % 5)) one = (h.perm σ ^ k) one := fun k => by
    have h1 : ∀ n : ℕ, ((h.perm σ ^ 5) ^ n) one = one := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, Equiv.Perm.mul_apply, ← hcard, pow_card_apply_eq hσ, hcard, ih]
    conv_rhs => rw [← Nat.mod_add_div k 5, pow_add, pow_mul, Equiv.Perm.mul_apply, h1]
  have hij : i % 5 ≠ j % 5 := fun hm => hne (by rw [← hmod i, ← hmod j, hm])
  have he : ρ ^ (4 * i + j) ∈ H := by
    rw [hH, pow_add, RingAut.mul_apply, ← hxy', ← RingAut.mul_apply, ← pow_add,
      show 4 * i + i = 5 * i by ring, pow_mul]
    exact (hH _).1 (pow_mem ((hH _).2 h5) i)
  have hρH : ρ ∈ H := by
    obtain ⟨c, q, hc⟩ : ∃ c q : ℕ, (4 * i + j) * c = 1 + 5 * q := by
      have h4 : (4 * i + j) % 5 = 1 ∨ (4 * i + j) % 5 = 2 ∨ (4 * i + j) % 5 = 3 ∨
          (4 * i + j) % 5 = 4 := by omega
      rcases h4 with h4 | h4 | h4 | h4
      · exact ⟨1, ((4 * i + j) * 1 - 1) / 5, by omega⟩
      · exact ⟨3, ((4 * i + j) * 3 - 1) / 5, by omega⟩
      · exact ⟨2, ((4 * i + j) * 2 - 1) / 5, by omega⟩
      · exact ⟨4, ((4 * i + j) * 4 - 1) / 5, by omega⟩
    have h1 : ρ ^ (1 + 5 * q) ∈ H := by
      rw [← hc, pow_mul]
      exact pow_mem he c
    have h2 : (ρ ^ 5) ^ q ∈ H := pow_mem ((hH _).2 h5) q
    have h3 : ρ = ρ ^ (1 + 5 * q) * ((ρ ^ 5) ^ q)⁻¹ := by
      rw [pow_add, pow_one, pow_mul, mul_inv_cancel_right]
    rw [h3]
    exact H.mul_mem h1 (H.inv_mem h2)
  -- so all twists are one
  have hθ : ∀ x, θ x = 1 := fun x => by
    obtain ⟨k, rfl⟩ := hσ x
    have h1 := hT k
    rw [(hH _).1 (pow_mem hρH k), hz, div_eq_mul_inv] at h1
    exact mul_right_cancel₀ (inv_ne_zero h.gamma_ne_zero) (by rw [h1, one_mul])
  -- which contradicts the modular relation
  obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card I) one
  have h1 := h.sum_s_mul_t_mul_s one w
  have h2 : ∑ v, S one v / D * (θ v / γ) * (S v w / D)
      = γ⁻¹ * ∑ v, S one v / D * (S v w / D) := by
    rw [mul_sum]
    exact sum_congr rfl fun v _ => by rw [hθ v]; ring
  have h3 : one ≠ dual w := fun h0 => hw (by rw [← h.pre.hdual w, ← h0, h.dual_one])
  rw [h2, h.sum_s_mul_s, if_neg h3, mul_zero, hθ, hθ, h.pre.hsymm, h.pre.hone] at h1
  have hγ := h.gamma_ne_zero
  have hD := h.D_ne_zero
  have hd := h.pre.hd (dual w)
  have h4 : (1 / γ)⁻¹ * (1 / γ)⁻¹ * (d (dual w) / D) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (inv_ne_zero (one_div_ne_zero hγ)) (inv_ne_zero (one_div_ne_zero hγ)))
      (div_ne_zero hd hD)
  exact h4 h1.symm


/-- Two powers of a nonzero complex number agree exactly when the exponents are congruent
modulo its order. -/
private theorem pow_eq_pow_iff {z : ℂ} (hz : z ≠ 0) {a b : ℕ} :
    z ^ a = z ^ b ↔ a ≡ b [MOD orderOf z] := by
  have h1 : orderOf (Units.mk0 z hz) = orderOf z := by
    rw [← orderOf_units]
    rfl
  rw [← h1, ← pow_eq_pow_iff_modEq, Units.ext_iff, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, Units.val_mk0]

/-- A field automorphism raises a root of unity of order `m` to a power prime to `m`. -/
private theorem exists_coprime_apply_eq_pow {z : ℂ} {m : ℕ} (hz : IsPrimitiveRoot z m)
    (hm : 0 < m) (τ : ℂ ≃+* ℂ) : ∃ q : ℕ, q.Coprime m ∧ τ z = z ^ q := by
  have : NeZero m := ⟨hm.ne'⟩
  have h1 : IsPrimitiveRoot (τ z) m := hz.map_of_injective τ.injective
  obtain ⟨i, -, hi⟩ := hz.eq_pow_of_pow_eq_one h1.pow_eq_one
  exact ⟨i, (hz.pow_iff_coprime hm i).1 (hi ▸ h1), hi.symm⟩

/-- Every Galois permutation is a power of one whose powers carry the unit to every label. -/
private theorem exists_perm_eq_pow (h : IsCongruenceData N dual one S d θ D γ) (σ : ℂ ≃+* ℂ)
    (hσ : ∀ x, ∃ k : ℕ, (h.perm σ ^ k) one = x) (τ : ℂ ≃+* ℂ) :
    ∃ j : ℕ, h.perm τ = h.perm σ ^ j := by
  obtain ⟨j, hj⟩ := hσ (h.perm τ one)
  refine ⟨j, Equiv.ext fun x => ?_⟩
  obtain ⟨i, rfl⟩ := hσ x
  have h1 : h.perm τ * h.perm σ ^ i = h.perm σ ^ i * h.perm τ := by
    rw [← map_pow]
    exact h.perm_comm τ (σ ^ i)
  rw [← Equiv.Perm.mul_apply, h1, Equiv.Perm.mul_apply, ← hj, ← Equiv.Perm.mul_apply,
    ← Equiv.Perm.mul_apply, ← pow_add, ← pow_add, add_comm]

/-- The fifth power of a Galois permutation fixes the unit, when the powers of one of them
carry the unit to every one of five labels. -/
private theorem perm_pow_five_one (h : IsCongruenceData N dual one S d θ D γ)
    (hcard : Fintype.card I = 5) (σ : ℂ ≃+* ℂ) (hσ : ∀ x, ∃ k : ℕ, (h.perm σ ^ k) one = x)
    (τ : ℂ ≃+* ℂ) : (h.perm τ ^ 5) one = one := by
  obtain ⟨j, hj⟩ := h.exists_perm_eq_pow σ hσ τ
  have h1 : ∀ n : ℕ, ((h.perm σ ^ 5) ^ n) one = one := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Equiv.Perm.mul_apply, ← hcard, pow_card_apply_eq hσ, hcard, ih]
  rw [hj, ← pow_mul, mul_comm, pow_mul, h1]

/-- The inverse of `γ` is a root of unity of order dividing `264` and not dividing `24`. -/
private theorem inv_gamma_pow (h : IsCongruenceData N dual one S d θ D γ)
    (hcard : Fintype.card I = 5) (σ : ℂ ≃+* ℂ) (hσ : ∀ x, ∃ k : ℕ, (h.perm σ ^ k) one = x) :
    γ⁻¹ ^ 264 = 1 ∧ γ⁻¹ ^ 24 ≠ 1 := by
  set z : ℂ := γ⁻¹ with hz
  obtain ⟨M, hM, hγM⟩ := h.gamma_pow_eq_one
  have hzM : z ^ M = 1 := by rw [hz, inv_pow, hγM, inv_one]
  have hz0 : z ≠ 0 := inv_ne_zero h.gamma_ne_zero
  have hm : 0 < orderOf z := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨M, hM, hzM⟩)
  have hprim : IsPrimitiveRoot z (orderOf z) := IsPrimitiveRoot.orderOf z
  have : NeZero (orderOf z) := ⟨hm.ne'⟩
  have hpow : ∀ (τ : ℂ ≃+* ℂ) (u : ℕ), τ z = z ^ u → ∀ k : ℕ, (τ ^ k) z = z ^ u ^ k :=
    fun τ u hτ k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', RingAut.mul_apply, ih, map_pow, hτ, ← pow_mul, ← pow_succ']
  have key : ∀ u : ℕ, u.Coprime (orderOf z) → u ^ 10 ≡ 1 [MOD orderOf z] := fun u hu => by
    obtain ⟨τ, hτ⟩ := Complex.exists_ringEquiv_apply_eq_pow hprim hm hu
    have h1 := h.theta_perm_one_div (τ ^ 5)
    rw [map_pow, h.perm_pow_five_one hcard σ hσ τ, h.pre.hθ1, one_div, ← hz, hpow τ u hτ 5,
      map_pow, hpow τ u hτ 5, ← pow_mul, ← pow_add] at h1
    rw [← pow_eq_pow_iff hz0, pow_one]
    exact h1.symm
  have hunits : ∀ v : (ZMod (orderOf z))ˣ, v ^ 10 = 1 := fun v => by
    have h1 := key _ (ZMod.val_coe_unit_coprime v)
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, ZMod.natCast_zmod_val, Nat.cast_one] at h1
    exact Units.ext (by rw [Units.val_pow_eq_pow_val, h1, Units.val_one])
  have hdvd : orderOf z ∣ 264 := dvd_of_forall_units_pow_ten hunits
  refine ⟨orderOf_dvd_iff_pow_eq_one.1 hdvd, fun h24 => ?_⟩
  have hdvd24 : orderOf z ∣ 24 := orderOf_dvd_iff_pow_eq_one.2 h24
  obtain ⟨q, hq, hσz⟩ := exists_coprime_apply_eq_pow hprim hm σ
  have h1 := h.theta_perm_one_div σ
  rw [← hz, hσz, map_pow, hσz, ← pow_mul, ← pow_two,
    (pow_eq_pow_iff hz0).2 (sq_modEq_one_of_dvd_twentyFour hdvd24 hq), pow_one, hz,
    ← one_div, ← h.pre.hθ1] at h1
  have h2 := h.injective_theta_div hcard σ hσ h1
  have h3 := card_le_of_pow_apply_eq hσ (k := 1) one_pos (by rw [pow_one]; exact h2)
  omega

/-- The power of `ζ` whose exponent is the representative in `0, …, 10` of a residue modulo
`11`. -/
private noncomputable def ePow (ζ : ℂ) (a : ZMod 11) : ℂ :=
  ζ ^ a.val

/-- For `ζ ^ 11 = 1` the power of `ζ` at a sum of residues is the product of the powers. -/
private theorem ePow_add {ζ : ℂ} (hζ : ζ ^ 11 = 1) (a b : ZMod 11) :
    ePow ζ (a + b) = ePow ζ a * ePow ζ b := by
  unfold ePow
  rw [ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ hζ]

/-- For `ζ ^ 11 = 1` the power of `ζ` at a product `a * b` of residues is the power at `b` of the
power of `ζ` at `a`. -/
private theorem ePow_mul {ζ : ℂ} (hζ : ζ ^ 11 = 1) (a b : ZMod 11) :
    ePow ζ (a * b) = ePow (ePow ζ a) b := by
  unfold ePow
  rw [ZMod.val_mul, ← pow_mul, ← pow_eq_pow_mod _ hζ]

/-- The power of `ζ` at the residue `1` is `ζ`. -/
private theorem ePow_one (ζ : ℂ) : ePow ζ 1 = ζ := by
  unfold ePow
  rw [show (1 : ZMod 11).val = 1 from rfl, pow_one]

/-- For a primitive `11`-th root of unity `ζ` the powers of `ζ` at different residues are
different. -/
private theorem ePow_injective {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 11) :
    Function.Injective (ePow ζ) := fun a b hab =>
  ZMod.val_injective 11 (hζ.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) hab)

/-- A field automorphism takes the power of `ζ` at a residue to the power of the image of `ζ` at
that residue. -/
private theorem map_ePow (τ : ℂ ≃+* ℂ) (ζ : ℂ) (a : ZMod 11) : τ (ePow ζ a) = ePow (τ ζ) a :=
  map_pow τ ζ a.val

/-- The inverse of `γ` is the product of a `24`-th root of unity, fixed by the square of every
field automorphism, and a primitive `11`-th root of unity. -/
private theorem exists_eta_zeta (h : IsCongruenceData N dual one S d θ D γ)
    (hcard : Fintype.card I = 5) (σ : ℂ ≃+* ℂ) (hσ : ∀ x, ∃ k : ℕ, (h.perm σ ^ k) one = x) :
    ∃ η ζ : ℂ, IsPrimitiveRoot ζ 11 ∧ η ^ 24 = 1 ∧ γ⁻¹ = η * ζ ∧
      ∀ τ : ℂ ≃+* ℂ, τ (τ η) = η := by
  obtain ⟨h264, h24⟩ := h.inv_gamma_pow hcard σ hσ
  set z : ℂ := γ⁻¹ with hz
  have hz0 : z ≠ 0 := inv_ne_zero h.gamma_ne_zero
  have hη24 : (z ^ 121) ^ 24 = 1 := by
    rw [← pow_mul, show 121 * 24 = 264 * 11 by norm_num, pow_mul, h264, one_pow]
  refine ⟨z ^ 121, z ^ 144, ?_, hη24, ?_, fun τ => ?_⟩
  · have h11 : (z ^ 144) ^ 11 = 1 := by
      rw [← pow_mul, show 144 * 11 = 264 * 6 by norm_num, pow_mul, h264, one_pow]
    have hne : z ^ 144 ≠ 1 := fun h1 => h24 (by
      have h2 : z ^ 24 * z ^ 264 = (z ^ 144) ^ 2 := by rw [← pow_mul, ← pow_add]
      rw [h264, h1, mul_one, one_pow] at h2
      exact h2)
    have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    exact orderOf_eq_prime h11 hne ▸ IsPrimitiveRoot.orderOf (z ^ 144)
  · rw [← pow_add, show 121 + 144 = 264 + 1 by norm_num, pow_add, h264, one_mul, pow_one]
  · have hm : 0 < orderOf z :=
      orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨264, by norm_num, h264⟩)
    obtain ⟨q, hq, hτz⟩ := exists_coprime_apply_eq_pow (IsPrimitiveRoot.orderOf z) hm τ
    have h1 : τ (z ^ 121) = (z ^ 121) ^ q := by
      rw [map_pow, hτz, ← pow_mul, ← pow_mul, mul_comm]
    have hom : orderOf (z ^ 121) ∣ orderOf z := orderOf_dvd_of_pow_eq_one (by
      rw [← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow])
    rw [h1, map_pow, h1, ← pow_mul, ← pow_two,
      (pow_eq_pow_iff (pow_ne_zero 121 hz0)).2 (sq_modEq_one_of_dvd_twentyFour
        (orderOf_dvd_of_pow_eq_one hη24) (Nat.Coprime.coprime_dvd_right hom hq)), pow_one]

/-- The normalised twists in coordinates: `θ x / γ = η ζ ^ r x` for a `24`-th root of unity
`η`, a primitive `11`-th root of unity `ζ` and an injective function `r` from the labels to
the nonzero squares modulo `11`, on which the Galois permutation of an automorphism that
raises `ζ` to the power `u` acts as the multiplication by `u ^ 2`. -/
private theorem exists_coordinates (h : IsCongruenceData N dual one S d θ D γ)
    (hcard : Fintype.card I = 5) (σ : ℂ ≃+* ℂ) (hσ : ∀ x, ∃ k : ℕ, (h.perm σ ^ k) one = x) :
    ∃ (η ζ : ℂ) (r : I → ZMod 11), IsPrimitiveRoot ζ 11 ∧ η ^ 24 = 1 ∧
      (∀ x, θ x / γ = η * ePow ζ (r x)) ∧
      (∀ x, r x ∈ ({1, 3, 4, 5, 9} : Finset (ZMod 11))) ∧ r one = 1 ∧ Function.Injective r ∧
      ∀ (τ : ℂ ≃+* ℂ) (u : ZMod 11), τ ζ = ePow ζ u → ∀ x, r (h.perm τ x) = u * u * r x := by
  obtain ⟨η, ζ, hζ, hη24, hz, hη⟩ := h.exists_eta_zeta hcard σ hσ
  have hζ11 : ζ ^ 11 = 1 := hζ.pow_eq_one
  have hη0 : η ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hz
    exact inv_ne_zero h.gamma_ne_zero hz
  have hexp : ∀ τ : ℂ ≃+* ℂ, ∃ u : ZMod 11, u ≠ 0 ∧ τ ζ = ePow ζ u := fun τ => by
    have h1 : IsPrimitiveRoot (τ ζ) 11 := hζ.map_of_injective τ.injective
    obtain ⟨i, hi, hpow⟩ := hζ.eq_pow_of_pow_eq_one h1.pow_eq_one
    refine ⟨(i : ZMod 11), fun h0 => ?_, ?_⟩
    · have h2 : i = 0 := by
        have h3 := congrArg ZMod.val h0
        rwa [ZMod.val_natCast_of_lt hi, ZMod.val_zero] at h3
      rw [h2, pow_zero] at hpow
      exact h1.ne_one (by norm_num) hpow.symm
    · unfold ePow
      rw [ZMod.val_natCast_of_lt hi, hpow]
  have hsq : ∀ u : ZMod 11, u ≠ 0 → u * u ∈ ({1, 3, 4, 5, 9} : Finset (ZMod 11)) := by decide
  have htw : ∀ (τ : ℂ ≃+* ℂ) (u : ZMod 11), τ ζ = ePow ζ u → ∀ a : ZMod 11,
      τ (τ (η * ePow ζ a)) = η * ePow ζ (u * u * a) := fun τ u hu a => by
    rw [map_mul, map_mul, hη τ, map_ePow, hu, ← ePow_mul hζ11, map_ePow, hu, ← ePow_mul hζ11,
      mul_assoc]
  have hcoord : ∀ x, ∃ a : ZMod 11, a ∈ ({1, 3, 4, 5, 9} : Finset (ZMod 11)) ∧
      θ x / γ = η * ePow ζ a := fun x => by
    obtain ⟨k, rfl⟩ := hσ x
    obtain ⟨u, hu0, hu⟩ := hexp (σ ^ k)
    refine ⟨u * u, hsq u hu0, ?_⟩
    have h1 := htw (σ ^ k) u hu 1
    rw [ePow_one, mul_one] at h1
    rw [← map_pow, h.theta_perm_one_div, hz, h1]
  choose r hr1 hr2 using hcoord
  have hinj : Function.Injective r := fun x y hxy =>
    h.injective_theta_div hcard σ hσ (by
      show θ x / γ = θ y / γ
      rw [hr2, hr2, hxy])
  refine ⟨η, ζ, r, hζ, hη24, hr2, hr1, ?_, hinj, fun τ u hu x => ?_⟩
  · have h1 := hr2 one
    rw [h.pre.hθ1, one_div, hz] at h1
    have h2 : ePow ζ 1 = ePow ζ (r one) := by
      rw [ePow_one]
      exact mul_left_cancel₀ hη0 h1
    exact (ePow_injective hζ h2).symm
  · have h1 := h.galois_perm_twist τ x
    rw [hr2, hr2, htw τ u hu] at h1
    exact (ePow_injective hζ (mul_left_cancel₀ hη0 h1)).symm

/-- The squares `(S one y / D) ^ 2` are positive real numbers with sum one. -/
theorem exists_pos_eq_sq_div (h : IsCongruenceData N dual one S d θ D γ) :
    ∃ p : I → ℝ, (∀ y, 0 < p y) ∧ (∀ y, (S one y / D) ^ 2 = p y) ∧ ∑ y, p y = 1 := by
  have hD := h.D_ne_zero
  have hDre : ((D.re : ℝ) : ℂ) = D := Complex.conj_eq_iff_re.1 h.conj_D
  have hdre : ∀ y, ((d y).re : ℂ) = d y := fun y => Complex.conj_eq_iff_re.1 (h.conj_dim y)
  have hD0 : D.re ≠ 0 := fun h0 => hD (by rw [← hDre, h0, Complex.ofReal_zero])
  have hd0 : ∀ y, (d y).re ≠ 0 := fun y h0 =>
    h.pre.hd y (by rw [← hdre y, h0, Complex.ofReal_zero])
  have hp : ∀ y, (S one y / D) ^ 2 = (((d y).re / D.re) ^ 2 : ℝ) := fun y => by
    rw [h.pre.hsymm one y, h.pre.hone]
    push_cast
    rw [hdre, hDre]
  refine ⟨fun y => ((d y).re / D.re) ^ 2, fun y => ?_, hp, ?_⟩
  · have := div_ne_zero (hd0 y) hD0
    positivity
  · have h1 : ((∑ y, ((d y).re / D.re) ^ 2 : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_sum]
      have h2 : ∑ y, ((((d y).re / D.re) ^ 2 : ℝ) : ℂ) = (∑ y, d y ^ 2) / D ^ 2 := by
        rw [sum_div]
        exact sum_congr rfl fun y _ => by rw [← hp y, h.pre.hsymm one y, h.pre.hone, div_pow]
      rw [h2, ← h.sq, div_self (pow_ne_zero 2 hD)]
    exact_mod_cast h1

/-- **The transitive case in rank five, in coordinates.**  If the powers of one Galois
permutation carry the unit to every one of five labels, there are a primitive `11`-th root of
unity `ζ` and a bijection `r` from the labels to the nonzero squares modulo `11`, with
`r one = 1`, such that: the twist of `x` is `ζ ^ (r x - 1)`; for every `u ≠ 0` some field
automorphism raises `ζ` to the power `u` and its Galois permutation acts on the labels as the
multiplication by `u ^ 2`; and the squares `ψ y = (S one y / D) ^ 2` satisfy
`(∑ y, ψ y ζ ^ (r y / u)) ^ 2 = ζ ^ (-4 u) ψ x` for the label `x` with `r x = u ^ 2`. -/
theorem exists_eleven_coordinates (h : IsCongruenceData N dual one S d θ D γ)
    (hcard : Fintype.card I = 5) (σ : ℂ ≃+* ℂ) (hσ : ∀ x, ∃ k : ℕ, (h.perm σ ^ k) one = x) :
    ∃ (ζ : ℂ) (r : I → ZMod 11), IsPrimitiveRoot ζ 11 ∧ r one = 1 ∧ Function.Injective r ∧
      (∀ x, ∃ v : ZMod 11, v ≠ 0 ∧ r x = v ^ 2) ∧
      (∀ x, θ x = ζ ^ (r x - 1).val) ∧
      (∀ u : ZMod 11, u ≠ 0 → ∃ τ : ℂ ≃+* ℂ, τ ζ = ζ ^ u.val ∧
        ∀ x, r (h.perm τ x) = u ^ 2 * r x) ∧
      ∀ u : ZMod 11, u ≠ 0 → ∀ x, r x = u ^ 2 →
        (∑ y, (S one y / D) ^ 2 * ζ ^ (r y * u⁻¹).val) ^ 2
          = ζ ^ (-4 * u).val * (S one x / D) ^ 2 := by
  obtain ⟨η, ζ, r, hζ, hη24, hr, hmem, hr1, hinj, hG⟩ := h.exists_coordinates hcard σ hσ
  have hζ11 : ζ ^ 11 = 1 := hζ.pow_eq_one
  have hγ := h.gamma_ne_zero
  have hcop : ∀ u : ZMod 11, u ≠ 0 → Nat.Coprime u.val 11 := by decide
  -- all labels are self-dual
  have hsd : ∀ x, dual x = x := fun x => by
    obtain ⟨k, rfl⟩ := hσ x
    have h1 : h.perm starRingAut * h.perm σ ^ k = h.perm σ ^ k * h.perm starRingAut := by
      rw [← map_pow]
      exact h.perm_comm _ _
    have h2 := congrArg (fun p : Equiv.Perm I => p one) h1
    simp only [Equiv.Perm.mul_apply, h.perm_starRingAut, Function.Involutive.coe_toPerm,
      h.dual_one] at h2
    exact h2
  -- the determinant of the relation `s t s = t⁻¹ s t⁻¹`
  have hP : (∏ x, θ x / γ) ^ 6 = 1 := by
    have h1 : Matrix.of (fun x y => S x y / D) * Matrix.diagonal (fun x => θ x / γ)
          * Matrix.of (fun x y => S x y / D)
        = Matrix.diagonal (fun x => (θ x / γ)⁻¹) * Matrix.of (fun x y => S x y / D)
          * Matrix.diagonal (fun x => (θ x / γ)⁻¹) := by
      ext x y
      rw [Matrix.mul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [Matrix.mul_diagonal, Matrix.of_apply]
      rw [h.sum_s_mul_t_mul_s x y, hsd y]
      ring
    have h2 : Matrix.of (fun x y => S x y / D) * Matrix.of (fun x y => S x y / D)
        = (1 : Matrix I I ℂ) := by
      ext x y
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [Matrix.of_apply]
      rw [h.sum_s_mul_s, hsd y]
    have d2 := congrArg Matrix.det h2
    rw [Matrix.det_mul, Matrix.det_one] at d2
    have d1 := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      Matrix.det_diagonal, Finset.prod_inv_distrib] at d1
    have hP0 : ∏ x, θ x / γ ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun x _ => div_ne_zero (h.pre.hθ0 x) hγ
    set P := ∏ x, θ x / γ with hPdef
    set δ := (Matrix.of fun x y => S x y / D).det with hδ
    have h3 : δ * P * δ * P ^ 2 = δ := by
      rw [d1]
      field_simp
    have h4 : P ^ 3 = δ := by linear_combination h3 - P ^ 3 * d2
    rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, h4, pow_two, d2]
  have hprod : ∏ x, θ x / γ = η ^ 5 := by
    have h1 : ∏ x, θ x / γ = ∏ x, η * ePow ζ (r x) := Finset.prod_congr rfl fun x _ => hr x
    have himg : (univ : Finset I).image r = {1, 3, 4, 5, 9} :=
      Finset.eq_of_subset_of_card_le
        (fun a ha => by
          obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 ha
          exact hmem x)
        (by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hcard]
          decide)
    have h2 : ∏ x, ePow ζ (r x) = ∏ a ∈ ({1, 3, 4, 5, 9} : Finset (ZMod 11)), ePow ζ a := by
      rw [← himg, Finset.prod_image fun x _ y _ hxy => hinj hxy]
    have h3 : ∏ a ∈ ({1, 3, 4, 5, 9} : Finset (ZMod 11)), ePow ζ a = ζ ^ 22 := by
      unfold ePow
      rw [Finset.prod_pow_eq_pow_sum]
      rfl
    rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard, h2, h3,
      show 22 = 11 * 2 from rfl, pow_mul, hζ11, one_pow, mul_one]
  have hη6 : η ^ 6 = 1 := by
    rw [hprod, ← pow_mul] at hP
    have h1 : η ^ 24 * η ^ 6 = 1 := by
      rw [← pow_add]
      exact hP
    rwa [hη24, one_mul] at h1
  have hηζ : η * ζ * γ = 1 := by
    have h1 := hr one
    rw [h.pre.hθ1, hr1, ePow_one] at h1
    rw [← h1, one_div, inv_mul_cancel₀ hγ]
  refine ⟨ζ, r, hζ, hr1, hinj, fun x => ?_, fun x => ?_, fun u hu0 => ?_, fun u hu0 x hx => ?_⟩
  · have h1 : ∀ a ∈ ({1, 3, 4, 5, 9} : Finset (ZMod 11)), ∃ v : ZMod 11, v ≠ 0 ∧ a = v ^ 2 := by
      decide
    exact h1 _ (hmem x)
  · have h1 : θ x = η * ePow ζ (r x) * γ := by rw [← hr x, div_mul_cancel₀ _ hγ]
    have h3 : ePow ζ (r x - 1) * ζ = ePow ζ (r x) := by
      calc ePow ζ (r x - 1) * ζ = ePow ζ (r x - 1) * ePow ζ 1 := by rw [ePow_one]
        _ = ePow ζ (r x - 1 + 1) := (ePow_add hζ11 _ _).symm
        _ = ePow ζ (r x) := by rw [sub_add_cancel]
    show θ x = ePow ζ (r x - 1)
    linear_combination h1 - η * γ * h3 + ePow ζ (r x - 1) * hηζ
  · obtain ⟨τ, hτ⟩ := Complex.exists_ringEquiv_apply_eq_pow hζ (by norm_num) (hcop u hu0)
    exact ⟨τ, hτ, fun x => by rw [hG τ u hτ x, pow_two]⟩
  · have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    obtain ⟨τ, hτ⟩ := Complex.exists_ringEquiv_apply_eq_pow hζ (by norm_num) (hcop u hu0)
    have hτ' : τ ζ = ePow ζ u := hτ
    have hπ := hG τ u hτ'
    have hx' : h.perm τ one = x := hinj (by rw [hπ, hr1, mul_one, hx, pow_two])
    -- the entry `(one, one)` of `s t s = t⁻¹ s t⁻¹`
    have h00 : ∑ v, (S one v / D) ^ 2 * (θ v / γ) = (θ one / γ)⁻¹ ^ 2 * (S one one / D) := by
      have h1 := h.sum_s_mul_t_mul_s one one
      rw [h.dual_one, ← pow_two] at h1
      rw [← h1]
      exact sum_congr rfl fun v _ => by
        rw [h.pre.hsymm v one]
        ring
    -- its image under `τ`
    have hterm : ∀ v, τ ((S one v / D) ^ 2 * (θ v / γ))
        = (S one (h.perm τ v) / D) ^ 2 * (τ η * ePow ζ (r (h.perm τ v) * u⁻¹)) := fun v => by
      have hs : h.sign τ v ^ 2 = 1 := by
        rcases h.sign_eq_one_or τ v with e | e <;> rw [e] <;> norm_num
      have hu : u * r v = u * u * r v * u⁻¹ := by
        field_simp
      rw [map_mul, map_pow, h.galois_right (h.galois_perm τ) one v, hr v, map_mul, map_ePow,
        hτ', ← ePow_mul hζ11, mul_pow, hs, one_mul, hπ v, hu]
    have h1 := congrArg τ h00
    rw [map_sum, map_mul, map_pow, map_inv₀, h.galois_perm τ one one, hx', hr one, hr1, map_mul,
      map_ePow, hτ', ← ePow_mul hζ11, mul_one, h.pre.hsymm x one] at h1
    have h2 : ∑ v, τ ((S one v / D) ^ 2 * (θ v / γ))
        = τ η * ∑ y, (S one y / D) ^ 2 * ePow ζ (r y * u⁻¹) := by
      have e1 : ∑ v, τ ((S one v / D) ^ 2 * (θ v / γ))
          = ∑ v, (S one (h.perm τ v) / D) ^ 2 * (τ η * ePow ζ (r (h.perm τ v) * u⁻¹)) :=
        sum_congr rfl fun v _ => hterm v
      rw [e1, Equiv.sum_comp (h.perm τ)
        (fun y => (S one y / D) ^ 2 * (τ η * ePow ζ (r y * u⁻¹))), mul_sum]
      exact sum_congr rfl fun y _ => by ring
    rw [h2] at h1
    -- the algebra
    have hc6 : τ η ^ 6 = 1 := by rw [← map_pow, hη6, map_one]
    have hc0 : τ η ≠ 0 := fun h0 => by
      rw [h0, zero_pow (by norm_num)] at hc6
      exact zero_ne_one hc6
    have he0 : ePow ζ u ≠ 0 := pow_ne_zero _ (hζ.ne_zero (by norm_num))
    have hg : h.sign τ one ^ 2 = 1 := by
      rcases h.sign_eq_one_or τ one with e | e <;> rw [e] <;> norm_num
    have hE4 : ePow ζ (-4 * u) * ePow ζ u ^ 4 = 1 := by
      have h4 : ePow ζ u ^ 4 = ePow ζ (4 * u) := by
        rw [show (4 : ZMod 11) * u = u + u + u + u by ring, ePow_add hζ11, ePow_add hζ11,
          ePow_add hζ11]
        ring
      rw [h4, ← ePow_add hζ11, show -4 * u + 4 * u = 0 by ring]
      simp [ePow]
    set A := ∑ y, (S one y / D) ^ 2 * ePow ζ (r y * u⁻¹) with hA
    have k1 : τ η ^ 3 * ePow ζ u ^ 2 * A = h.sign τ one * (S one x / D) := by
      have h3 : τ η * A * (τ η * ePow ζ u) ^ 2 = h.sign τ one * (S one x / D) := by
        rw [h1]
        field_simp
      linear_combination h3
    have k1sq : τ η ^ 6 * ePow ζ u ^ 4 * A ^ 2 = h.sign τ one ^ 2 * (S one x / D) ^ 2 := by
      linear_combination (τ η ^ 3 * ePow ζ u ^ 2 * A + h.sign τ one * (S one x / D)) * k1
    show A ^ 2 = ePow ζ (-4 * u) * (S one x / D) ^ 2
    linear_combination (-A ^ 2) * hE4 + (-(ePow ζ (-4 * u) * ePow ζ u ^ 4 * A ^ 2)) * hc6
      + ePow ζ (-4 * u) * k1sq + (ePow ζ (-4 * u) * (S one x / D) ^ 2) * hg

end ModularData.IsCongruenceData
