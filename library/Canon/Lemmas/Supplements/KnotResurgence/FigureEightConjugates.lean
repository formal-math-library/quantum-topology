/-
The two solutions of the gluing equations of the figure-eight knot.
-/
import Canon.Lemmas.FurtherNotions.FigureEightSeries

/-!
# The Galois conjugates of the figure-eight knot

The shapes `e^(π i / 3)` of the two regular ideal tetrahedra of the figure-eight knot complement and
their conjugates `e^(-π i / 3)` form a Galois orbit.  At the conjugates the leading exponent of the
state integral is `i Vol`, twice `i` times the one-loop invariant is `√3`, and the perturbative
series begins `1 + 11 ħ / (72 √-3)`, up to a multiple of `ħ / 24`; at the shapes themselves all
three have the opposite sign.

* `Supplements.exists_conjugates_regularPair`: these values.
* `Supplements.isLeadingValue_add`: leading exponents are free up to the multiple of `π² / 6`.
* `Supplements.constantCoeff_smul_expansion`: the leading coefficient of an expansion.
-/

noncomputable section

open Complex NeumannZagierDatum NeumannZagierDatum.ConjugateSeries
  NeumannZagierDatum.RegularPairCriticalPoints FurtherNotions.FigureEightSeries

open scoped Real

namespace Supplements

/-- A leading exponent moved by a multiple of `π² / 6` has its shift moved along. -/
theorem isLeadingValue_add {ι : Type*} [Fintype ι] [DecidableEq ι] {D : NeumannZagierDatum ι}
    {m : ℤ} {V : ℂ} (h : D.IsLeadingValue m V) (j : ℤ) :
    D.IsLeadingValue (m + j) (V + j * (π ^ 2 / 6 : ℝ)) := by
  obtain ⟨Z, Z'', hexp, heq, rfl⟩ := h
  exact ⟨Z, Z'', hexp, heq, by push_cast; ring⟩

/-- The leading coefficient of a multiple of the expansion at a solution is the factor. -/
theorem constantCoeff_smul_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : NeumannZagierDatum ι) (c x : ℂ) (n : ℤ) :
    PowerSeries.constantCoeff (c • PowerSeries.rescale x (D.normalisedSeries n)) = c := by
  have h := (coeff_normalisedSeries D n).1
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [PowerSeries.coeff_rescale, h]

/-- **The two conjugates of the figure-eight knot**: `p = e^(-π i / 3)` and `q = e^(π i / 3)`, with
the data `E` at them, their leading exponents `V`, their one-loop invariants and the first two
coefficients of their series. -/
theorem exists_conjugates_regularPair :
    ∃ (p q : regularPair.galoisOrbit) (E : regularPair.galoisOrbit → NeumannZagierDatum (Fin 2))
      (V : regularPair.galoisOrbit → ℂ), p ≠ q ∧ (∀ r, r = p ∨ r = q) ∧
      (∀ (r : regularPair.galoisOrbit) (σ : ℂ →+* ℂ),
        (∀ t, (r : Fin 2 → ℂ) t = σ (regularPair.z t)) → regularPair.conjugate σ = E r) ∧
      (∀ r, (E r).IsLeadingValue (-3) (V r) ∧ (E r).oneLoop ≠ 0) ∧
      ((p : Fin 2 → ℂ) = (fun _ => starRingEnd ℂ regularShape) ∧
        V p = I * (Hyperbolic.figureEightVolume 0 : ℂ) ∧ 2 * I * (E p).oneLoop = Real.sqrt 3 ∧
        ∀ n : ℤ, PowerSeries.coeff 0 ((E p).normalisedSeries n) = 1 ∧
          PowerSeries.coeff 1 ((E p).normalisedSeries n) =
            11 / (72 * (I * Real.sqrt 3)) + (n - 3) / 24) ∧
      (q : Fin 2 → ℂ) = (fun _ => regularShape) ∧
        V q = -(I * (Hyperbolic.figureEightVolume 0 : ℂ)) ∧ 2 * I * (E q).oneLoop = -Real.sqrt 3 ∧
        ∀ n : ℤ, PowerSeries.coeff 0 ((E q).normalisedSeries n) = 1 ∧
          PowerSeries.coeff 1 ((E q).normalisedSeries n) =
            -(11 / (72 * (I * Real.sqrt 3))) + (n - 3) / 24 := by
  classical
  let p : regularPair.galoisOrbit :=
    ⟨fun _ => starRingEnd ℂ regularShape, starRingEnd ℂ, fun _ => rfl⟩
  let q : regularPair.galoisOrbit := ⟨fun _ => regularShape, RingHom.id ℂ, fun _ => rfl⟩
  have hpq : p ≠ q := fun h => conj_regularShape_ne (congrArg Subtype.val h).symm
  have hall (r : regularPair.galoisOrbit) : r = p ∨ r = q := by
    have h := galoisOrbit_regularPair.le r.2
    rw [nondegenerateCriticalPoints_regularPair] at h
    exact h.symm.imp Subtype.ext Subtype.ext
  choose σ hσ using fun r : regularPair.galoisOrbit => r.2
  have hp : regularPair.conjugate (σ p) = regularPair.conjugate (starRingEnd ℂ) :=
    conjugate_congr _ fun t => (hσ p t).symm
  have hq : regularPair.conjugate (σ q) = regularPair := by
    rw [conjugate_congr regularPair (σ' := RingHom.id ℂ) fun t => (hσ q t).symm]
    rfl
  obtain ⟨hV₂, hV₁⟩ := isLeadingValue_regularPair_two
  obtain ⟨hA₂, hA₁⟩ := coeff_one_regularPair_two
  refine ⟨p, q, fun r => regularPair.conjugate (σ r), fun r => if r = p then
    I * (Hyperbolic.figureEightVolume 0 : ℂ) else -(I * (Hyperbolic.figureEightVolume 0 : ℂ)), hpq,
    hall, fun r ρ hρ => conjugate_congr _ fun t => (hρ t).symm.trans (hσ r t), fun r => ?_,
    ⟨rfl, if_pos rfl, ?_, fun n => ⟨(coeff_normalisedSeries _ n).1, ?_⟩⟩,
    rfl, if_neg hpq.symm, ?_, fun n => ⟨(coeff_normalisedSeries _ n).1, ?_⟩⟩
  · rcases hall r with rfl | rfl
    · simpa only [hp, if_true, oneLoop_regularPair_conj] using ⟨hV₁, by simp⟩
    · simpa only [hq, if_neg hpq.symm, oneLoop_regularPair] using ⟨hV₂, by simp⟩
  · simp only [hp, oneLoop_regularPair_conj]
    linear_combination -(Real.sqrt 3 : ℂ) * I_sq
  · simp only [hp, (coeff_normalisedSeries _ n).2, hA₁]
    ring
  · simp only [hq, oneLoop_regularPair]
    linear_combination (Real.sqrt 3 : ℂ) * I_sq
  · simp only [hq, (coeff_normalisedSeries _ n).2, hA₂]
    ring

end Supplements

end
