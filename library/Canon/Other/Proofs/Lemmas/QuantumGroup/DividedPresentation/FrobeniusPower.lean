import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.Dual
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.Enveloping
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.Frobenius
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Powers of functionals on the image of the Frobenius

Over `ZMod p`, with `q = p ^ r`, the `q`-th convolution power of a functional takes on the image
of `u` under the Frobenius endomorphism the `q`-th power of its value at `u`: the translations
by the powers of a generator form a ring homomorphism to power series, whose `q`-th powers are
supported on the exponents divisible by `q`.

## Main statements

* `Canon.DividedPresentation.pow_apply_frobeniusHom`: the formula.
-/

noncomputable section

namespace Canon

variable {I : Type*} {C : GeneralizedCartanMatrix I} {p : ℕ} [Fact p.Prime]

/-- Over `ZMod p` the coefficient at `q * n` of a `q`-th power, `q = p ^ r`, is the power of the
coefficient at `n`. -/
lemma coeff_mul_pow_prime_pow {B : Type*} [CommRing B] [Algebra (ZMod p) B] (r : ℕ)
    (F : PowerSeries B) (n : ℕ) :
    PowerSeries.coeff (p ^ r * n) (F ^ p ^ r) = PowerSeries.coeff n F ^ p ^ r := by
  rcases subsingleton_or_nontrivial B with hB | hB
  · exact Subsingleton.elim _ _
  have := charP_of_injective_algebraMap' (ZMod p) (A := B) p
  have h := MvPowerSeries.map_iterateFrobenius_expand (σ := Unit) p
    (Fact.out : p.Prime).ne_zero F r
  change PowerSeries.map (iterateFrobenius B p r)
    (PowerSeries.expand (p ^ r) (pow_ne_zero r (Fact.out : p.Prime).ne_zero) F) = F ^ p ^ r at h
  rw [← h, PowerSeries.coeff_map, PowerSeries.coeff_expand_mul, iterateFrobenius_def]

namespace DividedPresentation

variable {A : Type*} [CommRing A] [Algebra (ZMod p) A]

/-- The `q`-th power of a functional at a Frobenius image. -/
theorem pow_apply_frobeniusHom (r : ℕ)
    (f : WithConv (DividedPresentation C (ZMod p) →ₗ[ZMod p] A))
    (u : DividedPresentation C (ZMod p)) :
    (f ^ p ^ r) (frobeniusHom C (ZMod p) p r u) = f u ^ p ^ r := by
  have hu := (span_words (C := C) (ZMod p)).ge (Submodule.mem_top (x := u))
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨⟨w, hw⟩, rfl⟩ := hu
    dsimp only
    clear hw
    induction w generalizing f with
    | nil =>
      rw [List.map_nil, List.prod_nil, map_one]
      generalize p ^ r = k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, LinearMap.convMul_apply, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
          TensorProduct.map_tmul, LinearMap.mul'_apply, ih, pow_succ]
    | cons a w ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, frobeniusHom_x]
      have h := coeff_mul_pow_prime_pow (p := p) r (translate a.1 f) a.2
      rw [← map_pow, coeff_translate, coeff_translate] at h
      have h' := congrArg (fun g : WithConv (DividedPresentation C (ZMod p) →ₗ[ZMod p] A) =>
        g (frobeniusHom C (ZMod p) p r (w.map fun b => x b.1 b.2).prod)) h
      simpa [ih] using h'
  | zero => simp [zero_pow (pow_ne_zero r (Fact.out : p.Prime).ne_zero)]
  | add u v _ _ hu hv =>
    rw [map_add, map_add, map_add, hu, hv]
    rcases subsingleton_or_nontrivial A with hA | hA
    · exact Subsingleton.elim _ _
    have := charP_of_injective_algebraMap' (ZMod p) (A := A) p
    exact (add_pow_char_pow ..).symm
  | smul c u _ hu =>
    rw [map_smul, map_smul, map_smul, hu, smul_pow, ZMod.pow_card_pow]

end DividedPresentation

end Canon

end
