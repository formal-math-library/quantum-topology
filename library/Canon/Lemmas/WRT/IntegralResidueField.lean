/-
The residue ring of the ground ring of the integral SO(3) theory at `1 - ζ`.
-/
import Canon.Lemmas.WRT.IntegralRing
import Mathlib.Algebra.Field.ZMod

/-!
# The ring `O_p` modulo `1 - ζ`

The prime `p` is a power of `h = 1 - ζ` up to a unit, so `h` is not a unit of `O_p`.  For
`p ≡ 3 (mod 4)` every element of `O_p = ℤ[ζ]` is an integer modulo `h`, so `O_p / h O_p` is the
field with `p` elements.

## Main results

* `WRT.not_isUnit_one_sub`: `1 - ζ` is not a unit.
* `WRT.isPrime_span_one_sub`: for `p ≡ 3 (mod 4)` it generates a prime ideal with residue field
  `𝔽_p`.
-/

noncomputable section

namespace WRT

variable {p : ℕ} {A : ℂˣ} [hp : Fact p.Prime]

/-- The element `h = 1 - ζ` of `O_p` is not a unit. -/
theorem not_isUnit_one_sub (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {h : integralRing p A}
    (hh : (h : ℂ) = 1 - (A : ℂ) ^ 2) : ¬ IsUnit h := by
  intro hu
  obtain rfl : h = 1 - ⟨(A : ℂ) ^ 2, sq_mem_integralRing hA⟩ := Subtype.ext hh
  have hq : IsPrimitiveRoot (⟨(A : ℂ) ^ 2, sq_mem_integralRing hA⟩ : integralRing p A) p :=
    IsPrimitiveRoot.of_map_of_injective (f := (integralRing p A).subtype)
      (hA.pow (by have := hp.out.pos; omega) rfl) Subtype.val_injective
  have hpu : IsUnit (p : integralRing p A) :=
    (KirbyColour.associated_natCast_one_sub_pow hp.out hq).isUnit_iff.1 (hu.pow (p - 1))
  have : Module.Finite ℤ (integralRing p A) := moduleFinite_integralRing hA
  have : Algebra.IsIntegral ℤ (integralRing p A) := Algebra.IsIntegral.of_finite _ _
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hp.out).irreducible
  obtain ⟨Q, hQ, hQp⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := integralRing p A)
    (Ideal.span {(p : ℤ)}) (by
      rw [(RingHom.injective_iff_ker_eq_bot _).1
        (algebraMap ℤ (integralRing p A)).injective_int]
      exact bot_le)
  have hpQ : algebraMap ℤ (integralRing p A) p ∈ Q := hQp.ge (Ideal.mem_span_singleton_self _)
  exact hQ.ne_top (Q.eq_top_of_isUnit_mem hpQ (by simpa using hpu))

/-- For `p ≡ 3 (mod 4)` the element `h = 1 - ζ` of `O_p` generates a prime ideal with the residue
field `𝔽_p`. -/
theorem isPrime_span_one_sub (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (h3 : p % 4 = 3)
    {h : integralRing p A} (hh : (h : ℂ) = 1 - (A : ℂ) ^ 2) :
    (Ideal.span {h}).IsPrime ∧ Nonempty (integralRing p A ⧸ Ideal.span {h} ≃+* ZMod p) := by
  have hR : integralRing p A = Subring.closure {(A : ℂ) ^ 2} := by
    rw [integralRing_eq hA, if_neg (by omega)]
  revert h
  rw [hR]
  intro h hh
  set q : Subring.closure {(A : ℂ) ^ 2} := ⟨(A : ℂ) ^ 2, Subring.subset_closure rfl⟩
  obtain rfl : h = 1 - q := Subtype.ext hh
  have hmax : (Ideal.span {1 - q}).IsMaximal := isMaximal_span_one_sub hA
  have hq : IsPrimitiveRoot q p :=
    IsPrimitiveRoot.of_map_of_injective (f := (Subring.closure {(A : ℂ) ^ 2}).subtype)
      (hA.pow (by have := hp.out.pos; omega) rfl) Subtype.val_injective
  let π := Ideal.Quotient.mk (Ideal.span {1 - q})
  have hp0 : (p : Subring.closure {(A : ℂ) ^ 2} ⧸ Ideal.span {1 - q}) = 0 := by
    rw [← map_natCast π, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact (dvd_pow_self _ (by have := hp.out.two_le; omega)).trans
      (KirbyColour.associated_natCast_one_sub_pow hp.out hq).dvd
  have : CharP (Subring.closure {(A : ℂ) ^ 2} ⧸ Ideal.span {1 - q}) p :=
    (CharP.charP_iff_prime_eq_zero hp.out).2 hp0
  -- every element is an integer modulo `1 - ζ`
  have hint : ∀ x : Subring.closure {(A : ℂ) ^ 2}, ∃ n : ℤ, π x = n := by
    rintro ⟨x, hx⟩
    induction hx using Subring.closure_induction with
    | mem x hx =>
      obtain rfl := Set.mem_singleton_iff.1 hx
      refine ⟨1, ?_⟩
      rw [Int.cast_one, ← map_one π]
      exact (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton_self _)).symm
    | zero => exact ⟨0, (map_zero π).trans Int.cast_zero.symm⟩
    | one => exact ⟨1, (map_one π).trans Int.cast_one.symm⟩
    | add x y hx hy ihx ihy =>
      obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro ihx ihy
      exact ⟨a + b, (map_add π ⟨x, hx⟩ ⟨y, hy⟩).trans (by rw [ha, hb, Int.cast_add])⟩
    | neg x hx ih =>
      obtain ⟨a, ha⟩ := ih
      exact ⟨-a, (map_neg π ⟨x, hx⟩).trans (by rw [ha, Int.cast_neg])⟩
    | mul x y hx hy ihx ihy =>
      obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro ihx ihy
      exact ⟨a * b, (map_mul π ⟨x, hx⟩ ⟨y, hy⟩).trans (by rw [ha, hb, Int.cast_mul])⟩
  refine ⟨hmax.isPrime, ⟨(RingEquiv.ofBijective (ZMod.castHom dvd_rfl _)
    ⟨(ZMod.castHom dvd_rfl _).injective, fun x => ?_⟩).symm⟩⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨n, hn⟩ := hint x
  exact ⟨n, (map_intCast _ n).trans hn.symm⟩

end WRT
