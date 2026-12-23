import Canon.Other.Proofs.FiniteType.Kontsevich.MorseKnot
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Branches
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Invariance.Relation
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Reversal
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Reversal.ConnectSum

/-!
# The integral of the hump does not depend on its direction

The hump run backwards is the hump moved half a turn along itself and turned by a half turn about
the vertical axis, and neither changes the integral. So reversal fixes the integral of the hump
and the inverse series `ν`.

## Main results

* `Canon.Kontsevich.HasIntegral.of_horizontal_mul`: multiplying horizontal positions by a constant.
* `Canon.Kontsevich.isReversalInvariant_hump`: reversal fixes the integral of the hump.
-/

noncomputable section

open scoped ContDiff Real
open Set Function MeasureTheory

namespace Canon.Kontsevich

open FiniteType

variable {n : ℕ} {γ γ' : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- Multiplying all horizontal positions by a non-zero constant keeps the integral. -/
theorem HasIntegral.of_horizontal_mul {Z : ∀ m, ChordSpace ℂ (Skeleton.circles n) m}
    (hZ : HasIntegral γ Z) {c : ℂ} (hc : c ≠ 0) (hh : ∀ i, height ∘ γ' i = height ∘ γ i)
    (hz : ∀ i, horizontal ∘ γ' i = fun s => c * horizontal (γ i s)) : HasIntegral γ' Z := by
  have h1 : heightAt γ' = heightAt γ := funext fun a => congrFun (hh a.1) a.2
  have h2 : heightSpeed γ' = heightSpeed γ := funext fun a => by rw [heightSpeed, heightSpeed, hh]
  have h3 : chordsAt γ' = chordsAt γ := by unfold chordsAt; rw [h1]
  have h4 : ∀ a, chordRate γ' a = chordRate γ a := fun a => by
    have hb : ∀ e, branchDeriv γ' e = c * branchDeriv γ e := fun e => by
      rw [branchDeriv, branchDeriv, h2, hz, deriv_const_mul_field, mul_div_assoc]; rfl
    have hp : ∀ e, positionAt γ' e = c * positionAt γ e := fun e => congrFun (hz e.1) e.2
    rw [chordRate, chordRate, hb, hb, hp, hp, ← mul_sub, ← mul_sub, mul_div_mul_left _ _ hc]
  intro m ψ
  have hS : simplex γ' m = simplex γ m := by simp only [simplex, levels, h1, h2]
  have hI : integrand γ' m = integrand γ m := funext fun t => by
    simp only [integrand, pairings, pairingWeight, downSign, h2, h3, h4]
  rw [hS, hI]
  exact hZ m ψ

/-- Reversal fixes the integral of the hump. -/
theorem isReversalInvariant_hump {H : ∀ m, ChordSpace ℂ Skeleton.circle m}
    (hH : hump.IsKontsevichIntegral H) :
    (UnframedCircleSeries.mk H).IsReversalInvariant := by
  intro k
  rw [UnframedCircleSeries.component_mk]
  have hR : (reversedCircles fun _ : Fin 1 => true) = fun _ => true :=
    funext fun x => by rcases x with x | x; exacts [rfl, x.elim0]
  have hs : ∀ _i : Fin 1, ContDiff ℝ ∞ humpCurve := fun _ => contDiff_humpCurve
  have hp : ∀ _i : Fin 1, Periodic humpCurve 1 := fun _ => humpLink.periodic (0 : Fin 1)
  have h₀ : HasIntegral (fun _ : Fin 1 => humpCurve) H := hH.2
  have h₂ := h₀.reparamCurves
    (φ := fun _ => shiftReparam (1 / 2)) hs hp
  have h₁ : HasIntegral (fun (_ : Fin 1) s => humpCurve (-s)) H := by
    refine h₂.of_horizontal_mul (c := -1) (by norm_num) (fun i => funext fun s => ?_)
      fun i => funext fun s => ?_
    all_goals
      have e : 2 * π * (s + 1 / 2) = 2 * π * s + π := by ring
      simp only [reparamCurves, comp_apply, shiftReparam, humpCurve, height, horizontal, e,
        mul_neg, Real.sin_neg, Real.cos_neg, Real.sin_add_pi, Real.cos_add_pi]
    · simp
    · apply Complex.ext <;> simp
  have h := h₀.reverseCurves hs hp fun _ => true
  have e := congrFun (HasIntegral.unique (γ := fun (_ : Fin 1) s => humpCurve (-s))
    h h₁) k
  rw [← hR]
  exact e

end Canon.Kontsevich
