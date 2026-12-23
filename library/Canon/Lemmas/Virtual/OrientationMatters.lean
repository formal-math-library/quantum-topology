/-
Oriented virtual diagrams that differ in the direction of a curve only.
-/
import Canon.Lemmas.Virtual.Arrow.LinkInvariance
import Canon.Lemmas.Virtual.DiagramExamples
import Mathlib.Algebra.Order.Field.Power

/-!
# The direction of a curve matters

Diagrams of one virtual link have one normalised bracket.  Two orientations of one picture have
one bracket, so if their writhes differ and the bracket is not zero they are no diagrams of one
link: this is the case for the Hopf link and for the virtual torus link with one curve reversed.

## Main results

* `Virtual.normalizedBracket_eq_of_equivalent`: the invariance of the normalised bracket.
* `Virtual.eval_normalizedBracket`: its value at `A = 2`.
* `Virtual.not_equivalent_hopf_hopfReversed`, `Virtual.not_equivalent_virtualTorus_reversed`.
* `Virtual.writhe_of_toLinkDiagram_eq_hopf`: the writhes of all orientations of the Hopf link.
-/

open LaurentPolynomial

namespace Virtual

open Witnesses

/-- Setting every `K_n` to `1` turns the unnormalised arrow polynomial into the bracket. -/
theorem eval_arrowBracket (X : OrientedDiagram) :
    MvPolynomial.eval (fun _ : ℕ+ => (1 : ℤ[T;T⁻¹])) X.arrowBracket = X.bracket := by
  rw [OrientedDiagram.arrowBracket, LinkDiagram.bracket, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, MvPolynomial.eval_C, OrientedDiagram.stateValue, map_prod,
    Finset.prod_eq_one fun d _ => ?_, mul_one]
  unfold loopValue
  split_ifs
  · exact MvPolynomial.eval_X _
  · exact map_one _

/-- **Diagrams of one virtual link have one normalised bracket.** -/
theorem normalizedBracket_eq_of_equivalent {X Y : OrientedDiagram} (h : X.Equivalent Y)
    (hX : 0 < X.code.numComponentsB) : X.normalizedBracket = Y.normalizedBracket := by
  have := congrArg (MvPolynomial.eval fun _ : ℕ+ => (1 : ℤ[T;T⁻¹]))
    ((Arrow.invariant_of_equivalent h).2 hX)
  simpa [OrientedDiagram.arrowPolynomial, OrientedDiagram.normalizedBracket, eval_arrowBracket]
    using this

/-- The value of the normalised bracket at `A = 2`, where a circle counts `-17/4` and the unit
`-A³` is `-8`. -/
theorem eval_normalizedBracket (X : OrientedDiagram) :
    eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero) X.normalizedBracket =
      (-8) ^ (-X.writhe) * ∑ s : X.State, (-(17 / 4)) ^ (X.numCircles s - 1) *
        2 ^ X.stateExponent s := by
  set φ := eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero)
  have hT : ∀ n : ℤ, φ (T n) = 2 ^ n := fun n => by simp [φ]
  have hδ : φ delta = -(17 / 4) := by simp [delta, hT]; norm_num
  have hf : φ X.writheFactor = (-8 : ℚ) ^ (-X.writhe) := by
    have hu : Units.map (φ : ℤ[T;T⁻¹] →* ℚ) (-(isUnit_T (R := ℤ) 3).unit) =
        Units.mk0 (-8 : ℚ) (by norm_num) := Units.ext (by simp [hT]; norm_num)
    have h2 := congrArg Units.val
      (map_zpow (Units.map (φ : ℤ[T;T⁻¹] →* ℚ)) (-(isUnit_T (R := ℤ) 3).unit) (-X.writhe))
    rw [hu, Units.val_zpow_eq_zpow_val] at h2
    rw [OrientedDiagram.writheFactor]
    exact h2
  rw [OrientedDiagram.normalizedBracket, map_mul, hf, LinkDiagram.bracket, map_sum]
  simp [hT, hδ, mul_comm]

/-- Two orientations of one picture with different writhes are no diagrams of one link, if the
bracket is not zero at `A = 2`. -/
theorem not_equivalent_of_writhe_ne {X Y : OrientedDiagram}
    (hl : X.toLinkDiagram = Y.toLinkDiagram) (hw : X.writhe ≠ Y.writhe)
    (hX : 0 < X.code.numComponentsB)
    (hb : ∑ s : X.State, (-(17 / 4) : ℚ) ^ (X.numCircles s - 1) *
      2 ^ X.stateExponent s ≠ 0) : ¬ X.Equivalent Y := fun h => hw <| by
  obtain ⟨D, o⟩ := X
  obtain ⟨D', o'⟩ := Y
  subst hl
  have h1 := congrArg (eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero))
    (normalizedBracket_eq_of_equivalent h hX)
  rw [eval_normalizedBracket, eval_normalizedBracket] at h1
  have h2 := congrArg abs (mul_right_cancel₀ hb h1)
  simp only [abs_zpow, abs_neg, Nat.abs_ofNat] at h2
  linarith [zpow_right_injective₀ (show (0 : ℚ) < 8 by norm_num) (by norm_num) h2]

/-- **The Hopf link with one curve reversed is another link**: its writhe is `-2` in place of
`2`. -/
theorem not_equivalent_hopf_hopfReversed : ¬ hopf.Equivalent hopfReversed :=
  not_equivalent_of_writhe_ne rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **The virtual torus link with one curve reversed is another link**: its writhe is `-3` in
place of `3`. -/
theorem not_equivalent_virtualTorus_reversed :
    ¬ virtualTorus.Equivalent virtualTorusReversed :=
  not_equivalent_of_writhe_ne rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **However the curves of the Hopf link are directed, its two signs agree**: a strand goes
straight on at each crossing. -/
theorem writhe_of_toLinkDiagram_eq_hopf (X : OrientedDiagram)
    (h : X.toLinkDiagram = hopf.toLinkDiagram) : X.writhe = 2 ∨ X.writhe = -2 := by
  obtain ⟨D, o⟩ := X
  subst h
  have key : ∀ f : hopf.code.Dart → Bool, (∀ d, f (hopf.code.edge d) = !f d) →
      (∀ d, f (hopf.code.opp d) = !f d) →
        (∑ c : hopf.ClassicalCrossing,
          if (f (c.1, 0) == f (c.1, 1)) != hopf.code.oddOver c.1 then (1 : ℤ) else -1) ∈
          [2, -2] := by
    decide +kernel
  simpa using (show OrientedDiagram.writhe ⟨hopf.toLinkDiagram, o⟩ ∈ [2, -2] from
    key o.out o.out_edge o.out_opp)

end Virtual
