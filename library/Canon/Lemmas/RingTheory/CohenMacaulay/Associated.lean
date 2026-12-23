/-
Associated primes of a Cohen-Macaulay local ring have full dimension.
-/
import Canon.Lemmas.RingTheory.CohenMacaulay.Defs
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Nakayama

/-!
# Associated primes of a Cohen-Macaulay local ring

In a Cohen-Macaulay local ring `R` every associated prime `p` satisfies `dim R/p = dim R`: a
Cohen-Macaulay local ring has no embedded primes and is equidimensional.

The proof is by induction on the length of a regular sequence of length `dim R`.  If `x` is its
first member, an associated prime `p` of `R` lies, together with `x`, in a prime `q` whose image
is associated to `R/(x)` (`IsAssociatedPrime.exists_isAssociatedPrime_quotient_span_singleton`);
the image of `q` has full dimension in `R/(x)` by induction, and `dim R/p ≥ dim R/q + 1`.

## Main results

* `IsAssociatedPrime.exists_isAssociatedPrime_quotient_span_singleton`: an associated prime of a
  Noetherian local ring, with a regular element of the maximal ideal, lies in the preimage of an
  associated prime of the quotient by that element.
* `IsCohenMacaulayLocalRing.ringKrullDim_quotient_eq`: `dim R/p = dim R` for an associated prime
  `p` of a Cohen-Macaulay local ring `R`.
-/

open IsLocalRing RingTheory.Sequence Submodule

open scoped Pointwise

universe u

/-- Cancelling `1` in the extended natural numbers with a bottom element. -/
private theorem natCast_eq_of_add_one_eq {a : WithBot ℕ∞} {n : ℕ}
    (h : a + 1 = ((n + 1 : ℕ) : WithBot ℕ∞)) : ((n : ℕ) : WithBot ℕ∞) = a := by
  induction a using WithBot.recBotCoe with
  | bot =>
    rw [WithBot.bot_add] at h
    exact absurd h.symm (WithBot.coe_ne_bot (a := ((n + 1 : ℕ) : ℕ∞)))
  | coe a =>
    have h' : a + 1 = ((n + 1 : ℕ) : ℕ∞) := by exact_mod_cast h
    induction a using ENat.recTopCoe with
    | top => exact absurd h' (by rw [top_add]; exact ENat.top_ne_natCast (n + 1))
    | coe m =>
      have h2 : m + 1 = n + 1 := by exact_mod_cast h'
      rw [Nat.add_right_cancel h2]
      rfl

/-- Let `x` be an element of the maximal ideal of a Noetherian local ring `R` which is regular
on `R`, and `p` an associated prime of `R`.  Then `x` is not in `p`, and `p` lies in the
preimage of an associated prime of `R/(x)`.  (The ideal of the elements killed by `p` is not
contained in `(x)`, by Nakayama's lemma; the class of one of its elements outside `(x)` is a
nonzero element of `R/(x)` killed by `p`.) -/
theorem IsAssociatedPrime.exists_isAssociatedPrime_quotient_span_singleton {R : Type*}
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {x : R} (hx : x ∈ maximalIdeal R)
    (hreg : IsSMulRegular R x) {p : Ideal R} (hp : IsAssociatedPrime p R) :
    x ∉ p ∧ ∃ q : Ideal (R ⧸ Ideal.span {x}), IsAssociatedPrime q (R ⧸ Ideal.span {x}) ∧
      p ≤ q.comap (Ideal.Quotient.mk (Ideal.span {x})) := by
  obtain ⟨hpp, a, rfl⟩ := isAssociatedPrime_iff.1 hp
  have ha : a ≠ 0 := by
    rintro rfl
    apply hpp.ne_top
    rw [Ideal.eq_top_iff_one, mem_colon_singleton]
    simp
  refine ⟨fun hxp => ha (hreg (by simpa [mem_colon_singleton] using hxp)), ?_⟩
  -- the ideal of the elements killed by `p`
  set N : Ideal R := (⊥ : Submodule R R).colon ((⊥ : Submodule R R).colon {a} : Set R) with hN
  have haN : a ∈ N := by
    rw [hN, mem_colon]
    intro s hs
    rw [SetLike.mem_coe, mem_colon_singleton, mem_bot] at hs
    rw [mem_bot, smul_eq_mul, mul_comm, ← smul_eq_mul, hs]
  have hNx : ¬ N ≤ Ideal.span {x} := by
    intro hle
    apply ha
    have hN0 : N = ⊥ := by
      refine eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {x}) N (IsNoetherian.noetherian N)
        (fun r hr => ?_)
        ((Ideal.span_singleton_le_iff_mem _).2 (maximalIdeal_le_jacobson _ hx))
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 (hle hr)
      have hs : s ∈ N := by
        rw [hN, mem_colon] at hr ⊢
        intro t ht
        have h1 := hr t ht
        rw [mem_bot, smul_eq_mul] at h1 ⊢
        apply hreg
        simp only [smul_eq_mul, mul_zero]
        rw [← h1]
        ring
      rw [mul_comm]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self x) hs
    have := hN0 ▸ haN
    simpa using this
  obtain ⟨b, hbN, hbx⟩ := Set.not_subset.1 hNx
  have hb : (Ideal.Quotient.mk (Ideal.span {x}) b) ≠ 0 := fun h =>
    hbx (Ideal.Quotient.eq_zero_iff_mem.1 h)
  obtain ⟨q, hq, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing
    (R ⧸ Ideal.span {x}) (Ideal.Quotient.mk (Ideal.span {x}) b) hb
  refine ⟨q, hq, fun s hs => hle ?_⟩
  rw [mem_colon_singleton, mem_bot, smul_eq_mul, ← map_mul]
  rw [SetLike.mem_coe, mem_colon] at hbN
  have h1 := hbN s hs
  rw [mem_bot, smul_eq_mul] at h1
  rw [mul_comm, h1, map_zero]

/-- The induction behind `IsCohenMacaulayLocalRing.ringKrullDim_quotient_eq`: in a Noetherian
local ring with a regular sequence of length `n = dim R`, every associated prime has
dimension `n`. -/
private theorem ringKrullDim_quotient_eq_of_isRegular (n : ℕ) :
    ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (rs : List R),
      rs.length = n → IsRegular R rs → ((n : ℕ) : WithBot ℕ∞) = ringKrullDim R →
      ∀ p : Ideal R, IsAssociatedPrime p R → ringKrullDim (R ⧸ p) = ringKrullDim R := by
  induction n with
  | zero =>
    intro R _ _ _ rs _ _ hdim p hp
    have := hp.isPrime
    refine le_antisymm (ringKrullDim_quotient_le p) ?_
    rw [← hdim]
    exact ringKrullDim_nonneg_of_nontrivial
  | succ n ih =>
    intro R _ _ _ rs hlen hreg hdim p hp
    obtain _ | ⟨x, rs'⟩ := rs
    · simp at hlen
    have hpp := hp.isPrime
    obtain ⟨hxreg, hreg'⟩ := (isRegular_cons_iff R x rs').1 hreg
    have hx : x ∈ maximalIdeal R := by
      simpa using fun isu => hreg.2 (by simp [Ideal.span_singleton_eq_top.mpr isu])
    have hne : Ideal.span {x} ≠ ⊤ := fun h =>
      hx (Ideal.span_singleton_eq_top.1 h)
    have : Nontrivial (R ⧸ Ideal.span {x}) := Ideal.Quotient.nontrivial_iff.2 hne
    have : IsLocalRing (R ⧸ Ideal.span {x}) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {x})) Ideal.Quotient.mk_surjective
    -- the tail is a regular sequence of the quotient ring
    have hreg'' : IsRegular (R ⧸ Ideal.span {x})
        (rs'.map (Ideal.Quotient.mk (Ideal.span {x}))) := by
      have hI : x • (⊤ : Ideal R) = Ideal.span {x} := by
        simp [← Submodule.ideal_span_singleton_smul]
      let e : QuotSMulTop x R ≃ₗ[R] (R ⧸ Ideal.span {x}) := Submodule.quotEquivOfEq _ _ hI
      refine (e.toAddEquiv.isRegular_congr ?_).1 hreg'
      refine List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun r _ y => ?_)
      change e (r • y) = _
      rw [map_smul]
      rfl
    -- its dimension
    have hdim' : ((n : ℕ) : WithBot ℕ∞) = ringKrullDim (R ⧸ Ideal.span {x}) := by
      have h1 := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim hxreg hx
      rw [← hdim] at h1
      exact natCast_eq_of_add_one_eq h1
    obtain ⟨hxp, q, hq, hpq⟩ := hp.exists_isAssociatedPrime_quotient_span_singleton hx hxreg
    have hqq := hq.isPrime
    have hq' := ih (R ⧸ Ideal.span {x}) _ (by simpa using hlen) hreg'' hdim' q hq
    -- a surjection from `R ⧸ p` onto the quotient by `q` which kills the class of `x`
    let g : R →+* (R ⧸ Ideal.span {x}) ⧸ q :=
      (Ideal.Quotient.mk q).comp (Ideal.Quotient.mk (Ideal.span {x}))
    have hg : Function.Surjective g :=
      Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
    have hgp : ∀ s ∈ p, g s = 0 := fun s hs => Ideal.Quotient.eq_zero_iff_mem.2 (hpq hs)
    have hgx : g x = 0 := by
      change Ideal.Quotient.mk q (Ideal.Quotient.mk (Ideal.span {x}) x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self x), map_zero]
    have hle : ringKrullDim ((R ⧸ Ideal.span {x}) ⧸ q) + 1 ≤ ringKrullDim (R ⧸ p) := by
      refine ringKrullDim_succ_le_of_surjective (Ideal.Quotient.lift p g hgp)
        (Ideal.Quotient.lift_surjective_of_surjective p hgp hg)
        (r := Ideal.Quotient.mk p x) ?_ (by rw [Ideal.Quotient.lift_mk, hgx])
      exact mem_nonZeroDivisors_of_ne_zero fun h => hxp (Ideal.Quotient.eq_zero_iff_mem.1 h)
    refine le_antisymm (ringKrullDim_quotient_le p) ?_
    rw [hq', ← hdim'] at hle
    rw [← hdim]
    exact_mod_cast hle

/-- **Associated primes of a Cohen-Macaulay local ring.**  If `p` is an associated prime of a
Cohen-Macaulay local ring `R`, then `dim R/p = dim R`. -/
theorem IsCohenMacaulayLocalRing.ringKrullDim_quotient_eq {R : Type*} [CommRing R]
    (h : IsCohenMacaulayLocalRing R) {p : Ideal R} (hp : p ∈ associatedPrimes R R) :
    ringKrullDim (R ⧸ p) = ringKrullDim R := by
  obtain ⟨hloc, hnoeth, rs, hreg, -, hlen⟩ := h
  exact ringKrullDim_quotient_eq_of_isRegular rs.length R rs rfl hreg hlen p hp
