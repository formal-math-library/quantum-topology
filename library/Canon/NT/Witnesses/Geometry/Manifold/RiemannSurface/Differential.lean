import Canon.Geometry.Manifold.RiemannSurface.Differential
import Canon.Geometry.Manifold.RiemannSurface.Differential.Sanity
import Mathlib.Analysis.SpecialFunctions.Complex.Log

open Filter Set Projectivization
open scoped LinearAlgebra.Projectivization

namespace NT.Witnesses.Geometry.Manifold.RiemannSurface.Differential

/-- `P¹(ℂ)` (helper abbreviation). -/
abbrev P1 : Type := ℙ ℂ (Fin 2 → ℂ)

/-- The chart `z₀ = x₁/x₀`. -/
noncomputable abbrev chart0 : OpenPartialHomeomorph P1 ℂ := projectiveLineChart 0

/-- The chart `z₁ = x₀/x₁`. -/
noncomputable abbrev chart1 : OpenPartialHomeomorph P1 ℂ := projectiveLineChart 1

theorem chart0_mem : chart0 ∈ atlas ℂ P1 := Or.inl rfl

theorem chart1_mem : chart1 ∈ atlas ℂ P1 := Or.inr rfl

theorem trans_00 (z : ℂ) : (chart0.symm.trans chart0) z = z := by
  show (if (0 : Fin 2).rev = 0 then (1 : ℂ) else z) / (if (0 : Fin 2) = 0 then 1 else z) = z
  simp

theorem trans_11 (z : ℂ) : (chart1.symm.trans chart1) z = z := by
  show (if (1 : Fin 2).rev = 1 then (1 : ℂ) else z) / (if (1 : Fin 2) = 1 then 1 else z) = z
  simp

theorem trans_10 (z : ℂ) : (chart1.symm.trans chart0) z = z⁻¹ := by
  show (if (0 : Fin 2).rev = 1 then (1 : ℂ) else z) / (if (0 : Fin 2) = 1 then 1 else z) = z⁻¹
  simp

theorem trans_01 (z : ℂ) : (chart0.symm.trans chart1) z = z⁻¹ := by
  show (if (1 : Fin 2).rev = 0 then (1 : ℂ) else z) / (if (1 : Fin 2) = 0 then 1 else z) = z⁻¹
  simp

theorem chart0_ne_chart1 : chart0 ≠ chart1 := by
  intro h
  have h1 : chart0.symm.trans chart0 = chart0.symm.trans chart1 := by rw [← h]
  have h2 := congrArg (fun e : OpenPartialHomeomorph ℂ ℂ => e 2) h1
  simp only [trans_00, trans_01] at h2
  norm_num at h2

/-- The transition `z₁ ↦ z₀` has source `ℂ^×`. -/
theorem source_01 : (chart0.symm.trans chart1).source ⊆ {z | z ≠ 0} := by
  intro z hz
  have h : chart0.symm z ∈ chart1.source := hz.2
  change (if (1 : Fin 2) = 0 then (1 : ℂ) else z) ≠ 0 at h
  simpa using h

open Classical in
/-- The coefficient of `dz₀` in a chart: `1` in `z₀`, `-1/z₁²` in `z₁`. -/
noncomputable def dzCoeff (e : OpenPartialHomeomorph P1 ℂ) : ℂ → ℂ :=
  if e = chart0 then fun _ => 1 else fun z => -(z ^ 2)⁻¹

theorem dzCoeff_0 : dzCoeff chart0 = fun _ => 1 := if_pos rfl

theorem dzCoeff_1 : dzCoeff chart1 = fun z => -(z ^ 2)⁻¹ := if_neg chart0_ne_chart1.symm

theorem meromorphicOn_dzCoeff (e : OpenPartialHomeomorph P1 ℂ) (U : Set ℂ) :
    MeromorphicOn (dzCoeff e) U := by
  unfold dzCoeff
  split_ifs
  · exact MeromorphicOn.const 1
  · exact fun z _ => (((MeromorphicAt.id z).pow 2).inv).neg

theorem deriv_trans_00 (z : ℂ) : deriv (chart0.symm.trans chart0) z = 1 := by
  rw [show (chart0.symm.trans chart0 : ℂ → ℂ) = id from funext trans_00, deriv_id]

theorem deriv_trans_11 (z : ℂ) : deriv (chart1.symm.trans chart1) z = 1 := by
  rw [show (chart1.symm.trans chart1 : ℂ → ℂ) = id from funext trans_11, deriv_id]

theorem deriv_trans_10 (z : ℂ) : deriv (chart1.symm.trans chart0) z = -(z ^ 2)⁻¹ := by
  rw [show (chart1.symm.trans chart0 : ℂ → ℂ) = fun z => z⁻¹ from funext trans_10, deriv_inv]

theorem deriv_trans_01 (z : ℂ) : deriv (chart0.symm.trans chart1) z = -(z ^ 2)⁻¹ := by
  rw [show (chart0.symm.trans chart1 : ℂ → ℂ) = fun z => z⁻¹ from funext trans_01, deriv_inv]

/-- The meromorphic differential `dz₀` on the Riemann surface `P¹(ℂ)`: `dz₀` in the chart
`z₀ = x₁/x₀` and `-dz₁/z₁²` in the chart `z₁ = x₀/x₁ = 1/z₀`, glued along the transition
`z₀ = 1/z₁` (Milne, Modular Functions and Modular Forms, p. 18, with Example 1.11).
It has no pole on `U₀` and a double pole at `∞ = (0 : 1)`. -/
noncomputable def dzProjectiveLine : RiemannSurface.MeromorphicOneForm P1 where
  localForm e := ⟨dzCoeff e.1, meromorphicOn_dzCoeff _ _⟩
  pullback_eq := by
    rintro ⟨e, he⟩ ⟨e', he'⟩
    rcases he with rfl | rfl <;> rcases he' with rfl | rfl
    · exact Eventually.of_forall fun z => by
        simp only [dzCoeff_0, trans_00, deriv_trans_00, mul_one]
    · exact Eventually.of_forall fun z => by
        simp only [dzCoeff_0, dzCoeff_1, trans_10, deriv_trans_10, one_mul]
    · filter_upwards [self_mem_codiscreteWithin _] with z hz
      have hz0 : z ≠ 0 := source_01 hz
      simp only [dzCoeff_0, dzCoeff_1, trans_01, deriv_trans_01]
      field_simp
    · exact Eventually.of_forall fun z => by
        simp only [dzCoeff_1, trans_11, deriv_trans_11, mul_one]

/-- The point `∞ = (0 : 1)` of `P¹(ℂ)`. -/
noncomputable def infty : P1 := mk ℂ ![0, 1] (by simp)

open Classical in
theorem chartAt_infty : chartAt ℂ infty = chart1 := by
  show (if infty ∈ chart0.source then chart0 else chart1) = chart1
  rw [if_neg]
  show ¬ ((![0, 1] : Fin 2 → ℂ) 0 ≠ 0)
  simp

/-- `dz₀` has a double pole at `∞`: its order there is `-2`. -/
theorem order_dzProjectiveLine_infty :
    dzProjectiveLine.order infty = ((-2 : ℤ) : WithTop ℤ) := by
  show meromorphicOrderAt (dzCoeff (chartAt ℂ infty)) (chartAt ℂ infty infty) = _
  have h0 : chart1 infty = 0 := by
    show (![0, 1] : Fin 2 → ℂ) (Fin.rev 1) / (![0, 1] : Fin 2 → ℂ) 1 = 0
    simp
  have hf : (fun z : ℂ => -(z ^ 2)⁻¹) = -((· - (0 : ℂ)) ^ (-2 : ℤ)) := by
    funext z
    simp [zpow_neg]
  rw [chartAt_infty, h0, dzCoeff_1, hf, ← meromorphicOrderAt_neg]
  exact meromorphicOrderAt_zpow_id_sub_const

/-- The meromorphic 1-form `dz/z` on `ℂ^× = exp(ℂ)` (Milne, Modular Functions and Modular Forms,
p. 17: the source's example of a differential form on `ℂ^×`, simple pole at `0`, residue `1`).
The domain is written as `Set.range Complex.exp`, which is `ℂ ∖ {0}` (`range_exp_eq`). -/
noncomputable def invFormCStar : Complex.MeromorphicOneForm (Set.range Complex.exp) :=
  ⟨fun z => z⁻¹, fun z _ => (MeromorphicAt.id z).inv⟩

/-- The domain of `invFormCStar` is the punctured plane `ℂ^×`. -/
theorem range_exp_eq : Set.range Complex.exp = ({0}ᶜ : Set ℂ) := Complex.range_exp

/-- `invFormCStar` is `dz/z`: its coefficient is `z⁻¹`. -/
theorem invFormCStar_coeff : invFormCStar.coeff = fun z => z⁻¹ := rfl

/-- `dz/z` on `ℂ^×` has a simple pole at `0` with residue `1`. -/
theorem invFormCStar_test :
    invFormCStar.order 0 = ((-1 : ℤ) : WithTop ℤ) ∧ invFormCStar.residue 0 = 1 :=
  ⟨RiemannSurfaceDifferential.Sanity.order_inv_zero,
    RiemannSurfaceDifferential.Sanity.residue_inv _ rfl⟩

/-- `invFormCStar` is holomorphic (order `0`) at every point of `ℂ^×`. -/
theorem invFormCStar_order_of_ne {z : ℂ} (hz : z ≠ 0) : invFormCStar.order z = 0 := by
  show meromorphicOrderAt (fun z : ℂ => z⁻¹) z = 0
  have ha : AnalyticAt ℂ (fun z : ℂ => z⁻¹) z := analyticAt_inv hz
  rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.mpr (inv_ne_zero hz)]
  rfl

end NT.Witnesses.Geometry.Manifold.RiemannSurface.Differential

