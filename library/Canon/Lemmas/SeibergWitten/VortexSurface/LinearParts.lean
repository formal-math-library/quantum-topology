/-
The part of the linearised Seiberg-Witten equations that is not complex linear.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeCoefficients
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedForms

/-!
# Terms that are nearly complex linear

Two unit fields `v` and `n` give a complex structure on variations of a connection and a spinor. The
terms of order zero of the linearised Seiberg-Witten equations are complex linear up to the part of
the spinor that anticommutes with these fields.

## Main results

* `SeibergWitten.VortexSurface.fieldTerm_add_turnPair`: the part that is not complex linear.
* `SeibergWitten.VortexSurface.betaPart_mul`: this part of a turned spinor.
* `SeibergWitten.VortexSurface.norm_add_comp_comp_le`: **terms that are nearly complex linear.**
-/

open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {v w n : Fin 3 → ℝ} {q a φ : ℍ[ℝ]}

/-- **The part of the terms of order zero that is not complex linear.** -/
theorem fieldTerm_add_turnPair (hn : n ⬝ᵥ n = 1) (s : ℝ) (V : SpinorPair) :
    fieldTerm s n a φ V + turnPair v n (fieldTerm s n a φ (turnPair v n V)) =
      massTerm ((2 : ℝ) • betaPart v n φ * imQ n) V := by
  have h1 (x : ℍ[ℝ]) : x * imQ n * imQ n = -x := by
    rw [mul_assoc, imQ_mul_self_of_dotProduct_self hn, mul_neg_one]
  have h2 : (2 : ℝ) • betaPart v n φ = φ + imQ v * φ * imQ n := by
    rw [betaPart, smul_smul, mul_one_div_cancel two_ne_zero, one_smul]
  rw [h2]
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
  · change V.snd * star (φ * imQ n) + 0 + (V.snd * imQ n * star (φ * imQ n) + 0) * imQ v =
      V.snd * star ((φ + imQ v * φ * imQ n) * imQ n)
    simp only [star_mul, star_add, star_imQ]
    noncomm_ring
  · change V.fst * (φ * imQ n) + (1 / 2 : ℝ) • ((a.im - (s * a.re : ℝ)) * V.snd * imQ n) +
      (V.fst * imQ v * (φ * imQ n) + (1 / 2 : ℝ) • ((a.im - (s * a.re : ℝ)) *
        (V.snd * imQ n) * imQ n)) * imQ n = V.fst * ((φ + imQ v * φ * imQ n) * imQ n)
    rw [← mul_assoc _ V.snd (imQ n), h1, smul_neg, add_mul, neg_mul, smul_mul_assoc]
    noncomm_ring

/-- The part of a turned spinor that anticommutes with the turned field. -/
theorem betaPart_mul (h : q * imQ v = imQ w * q) :
    betaPart w n (q * φ) = q * betaPart v n φ := by
  rw [betaPart, betaPart, mul_smul_comm, mul_add, ← mul_assoc (imQ w), ← h]
  noncomm_ring

/-- **Terms of order zero are nearly complex linear** if the spinor is nearly parallel to the field
`v`. The spinor is turned by `q`, and `C` bounds further terms. -/
theorem norm_add_comp_comp_le (hw : w ⬝ᵥ w = 1) (hn : n ⬝ᵥ n = 1) (hq : ‖q‖ = 1)
    (h : q * imQ v = imQ w * q) {T K : SpinorPair →L[ℝ] SpinorPair} {ε s C : ℝ} (hε : ε ^ 2 = 1)
    (hK : ∀ V, K V = ε • turnPair w n V)
    (hT : ∀ V, ‖T V - fieldTerm s n a (q * φ) V‖ ≤ C * ‖V‖) (V : SpinorPair) :
    ‖T V + K (T (K V))‖ ≤ 2 * (‖betaPart v n φ‖ + C) * ‖V‖ := by
  have h1 (V) : turnPair w n V = ε • K V := by rw [hK, smul_smul, ← sq, hε, one_smul]
  have h2 : ‖fieldTerm s n a (q * φ) V + turnPair w n (fieldTerm s n a (q * φ) (turnPair w n V))‖ =
      2 * ‖betaPart v n φ‖ * ‖V‖ := by
    rw [fieldTerm_add_turnPair hn, betaPart_mul h,
      ← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_massTerm_sq, norm_mul, norm_smul, norm_mul,
      hq, norm_imQ hn, Real.norm_ofNat]
    ring
  have h3 : T V + K (T (K V)) =
      (fieldTerm s n a (q * φ) V + turnPair w n (fieldTerm s n a (q * φ) (turnPair w n V))) +
        ((T V - fieldTerm s n a (q * φ) V) +
          turnPair w n (T (turnPair w n V) - fieldTerm s n a (q * φ) (turnPair w n V))) := by
    have h3 : K (T (K V)) = ε • K (T (turnPair w n V)) := by
      rw [h1, map_smul, map_smul, smul_smul, ← sq, hε, one_smul]
    rw [h1 (fieldTerm _ _ _ _ _), h1 (T _ - _), map_sub, smul_sub, h3]
    abel
  rw [h3]
  refine (norm_add_le_of_le h2.le (norm_add_le_of_le (hT V) ((norm_turnPair hw hn _).trans_le
    ((hT _).trans_eq (by rw [norm_turnPair hw hn]))))).trans_eq ?_
  ring

end SeibergWitten.VortexSurface
