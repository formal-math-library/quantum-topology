/-
The turning of a path about a point.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.Turning
import Canon.Lemmas.NormalSurfaces.SeifertClass.Winding
import Canon.Lemmas.Topology.CircleDegree
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

/-!
# The turning of paths

The turning of a path about a point off it adds up along concatenations, changes sign on reversal
and does not change under a homotopy with fixed ends off the point; on a loop it is the degree of
the direction seen from the point.

## Main results

* `NormalSurfaces.SeifertClass.turning_trans`, `NormalSurfaces.SeifertClass.turning_symm`.
* `NormalSurfaces.SeifertClass.turning_eq_of_homotopy`: invariance under homotopy.
* `NormalSurfaces.SeifertClass.turning_eq_degree`: on a loop.
-/

open Complex
open scoped unitInterval

noncomputable section

namespace NormalSurfaces.SeifertClass

variable {y : ℂ}

/-- A constant path does not turn. -/
theorem turning_const (c : ℂ) : turning y (fun _ => c) = 0 := by
  obtain rfl | hc := eq_or_ne c y
  · rw [turning, dif_neg]
    rintro ⟨L, hL⟩
    exact exp_ne_zero (L 0) (by simpa using (hL 0).symm)
  · rw [turning_eq (ContinuousMap.const I (log (c - y))) fun t => by
      simp [exp_log (sub_ne_zero.2 hc)]]
    simp

/-- The turning adds up along concatenations. -/
theorem turning_trans {a b c : ℂ} (γ : Path a b) (γ' : Path b c) (hγ : ∀ t, γ t ≠ y)
    (hγ' : ∀ t, γ' t ≠ y) :
    turning y (γ.trans γ') = turning y γ + turning y γ' := by
  obtain ⟨L, hL⟩ := exists_log_path γ.continuous hγ
  obtain ⟨L₀, hL₀⟩ := exists_log_path γ'.continuous hγ'
  obtain ⟨L', hL'0, hL'⟩ : ∃ L' : C(I, ℂ), L' 0 = L 1 ∧ ∀ t, γ' t - y = exp (L' t) := by
    refine ⟨⟨fun t => L₀ t + (L 1 - L₀ 0), by fun_prop⟩, by simp, fun t => ?_⟩
    have h : exp (L 1) = exp (L₀ 0) := by rw [← hL 1, ← hL₀ 0, γ.target, γ'.source]
    simp [exp_add, exp_sub, h, exp_ne_zero, ← hL₀ t]
  let p : Path (L 0) (L 1) := ⟨L, rfl, rfl⟩
  let p' : Path (L 1) (L' 1) := ⟨L', hL'0, rfl⟩
  rw [turning_eq L hL, turning_eq L' hL', turning_eq (p.trans p').toContinuousMap fun t => ?_]
  · show (((p.trans p') 1).im - ((p.trans p') 0).im) / _ = _
    simp only [Path.target, Path.source, hL'0]
    ring
  · show (γ.trans γ') t - y = exp ((p.trans p') t)
    simp only [Path.trans_apply]
    split_ifs
    · exact hL _
    · exact hL' _

/-- Reversal changes the sign. -/
theorem turning_symm {a b : ℂ} (γ : Path a b) (hγ : ∀ t, γ t ≠ y) :
    turning y γ.symm = -turning y γ := by
  obtain ⟨L, hL⟩ := exists_log_path γ.continuous hγ
  rw [turning_eq L hL, turning_eq (γ := ⇑γ.symm)
    (L.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩) fun t => hL _]
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, unitInterval.symm_one,
    unitInterval.symm_zero]
  ring

/-- A homotopy with fixed ends off the point keeps the turning. -/
theorem turning_eq_of_homotopy (H : C(I × I, ℂ)) (hne : ∀ x, H x ≠ y)
    (h0 : ∀ s, H (s, 0) = H (0, 0)) (h1 : ∀ s, H (s, 1) = H (0, 1)) :
    turning y (fun t => H (0, t)) = turning y (fun t => H (1, t)) := by
  obtain ⟨L₀, hL₀⟩ := exists_log_path (γ := fun t => H (0, t)) (by fun_prop) fun t => hne _
  let g : C(I × I, {z : ℂ // z ≠ 0}) :=
    ⟨fun x => ⟨H x - y, sub_ne_zero.2 (hne x)⟩, by fun_prop⟩
  have hg : ∀ t, g (0, t) = ⟨exp (L₀ t), exp_ne_zero _⟩ := fun t => Subtype.ext (hL₀ t)
  set Λ := isCoveringMap_exp.liftHomotopy g L₀ hg
  have hΛ0 : ∀ t, Λ (0, t) = L₀ t := fun t => isCoveringMap_exp.liftHomotopy_zero g L₀ hg t
  have hexp : ∀ x, H x - y = exp (Λ x) := fun x =>
    (congrArg Subtype.val (congrFun (isCoveringMap_exp.liftHomotopy_lifts g L₀ hg) x)).symm
  have hend : ∀ e : I, (∀ s, H (s, e) = H (0, e)) → Λ (1, e) = L₀ e := fun e he => by
    obtain ⟨m, hm⟩ := exists_int_sub_eq (X := I) (f := fun s => Λ (s, e))
      (g := fun _ => L₀ e) (by fun_prop) continuous_const fun s => by
      rw [← hexp, ← hL₀, he]
    have := hm 0
    rw [hΛ0, left_eq_add] at this
    rw [hm 1, this, add_zero]
  rw [turning_eq L₀ hL₀, turning_eq (γ := fun t => H (1, t))
    (Λ.comp ((ContinuousMap.const I (1 : I)).prodMk (ContinuousMap.id I))) fun t => hexp _]
  simp [hend 1 h1, hend 0 h0]

/-- A loop turns by the degree of its direction seen from the point. -/
theorem turning_eq_degree {γ : I → ℂ} (hc : Continuous γ) (hne : ∀ t, γ t ≠ y)
    {f : C(Circle, Circle)}
    (h : ∀ t : I, γ t - y = ‖γ t - y‖ * f (Circle.exp (2 * Real.pi * t))) :
    turning y γ = Circle.degree f := by
  obtain ⟨F, hF⟩ := Circle.exists_lift f
  let L : C(I, ℂ) := ⟨fun t => (Real.log ‖γ t - y‖ : ℝ) + (F (2 * Real.pi * t) : ℝ) * Complex.I,
    ((Complex.continuous_ofReal.comp ((hc.sub continuous_const).norm.log fun t =>
      norm_ne_zero_iff.2 (sub_ne_zero.2 (hne t)))).add (by fun_prop))⟩
  rw [turning_eq L fun t => ?_]
  · simp only [L, ContinuousMap.coe_mk, add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one,
      mul_zero, add_zero, zero_add, Set.Icc.coe_one, Set.Icc.coe_zero]
    have h2 := Circle.lift_add_two_pi F.continuous hF 0
    rw [zero_add] at h2
    rw [h2]
    field_simp
    ring
  · simp only [L, ContinuousMap.coe_mk, Complex.exp_add]
    rw [← Circle.coe_exp, hF, ← ofReal_exp,
      Real.exp_log (norm_pos_iff.2 (sub_ne_zero.2 (hne t)))]
    exact h t

end NormalSurfaces.SeifertClass
