/-
A half turn about the first coordinate axis supported in a box.
-/
import Canon.Lemmas.Diagram.PlaneTurnOver
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A half turn supported near a box

The rotation of space about the first coordinate axis by an angle that is `π` on a box round a
segment of the axis and `0` away from a larger box is a diffeomorphism, isotopic to the identity,
that fixes the axis.

* `StandardForms.TuraevGenusZero.InBox`, `StandardForms.TuraevGenusZero.OutBox`: the box and a
  region outside the support.
* `StandardForms.TuraevGenusZero.axisTurn`: the turn with a given amplitude.
* `StandardForms.TuraevGenusZero.exists_axisTurned_link`: a link and its image under the half
  turn are isotopic.
-/

open scoped Manifold ContDiff
open Diagram

noncomputable section

namespace StandardForms.TuraevGenusZero

/-- A point lies in the box of half lengths `K`, `R`, `R` centred at the origin. -/
def InBox (K R : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : Prop := |v 0| < K ∧ |v 1| < R ∧ |v 2| < R

/-- A point lies beyond the support of the half turn. -/
def OutBox (K R : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : Prop := K + 1 < |v 0| ∨ 2 * R < |v 1|

/-- The profile of the turn along the axis: `1` on `|x| ≤ K`, `0` for `|x| ≥ K + 1`. -/
def axialProfile (K x : ℝ) : ℝ := Real.smoothTransition (((K + 1) ^ 2 - x ^ 2) / (2 * K + 1))

/-- The profile of the turn across the axis: `1` for `r ≤ 2 R²`, `0` for `r ≥ 3 R²`. -/
def radialProfile (R r : ℝ) : ℝ := Real.smoothTransition ((3 * R ^ 2 - r) / R ^ 2)

/-- The angle of the turn of amplitude `a` at a point. -/
def turnAngle (K R a : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  a * axialProfile K (p 0) * radialProfile R (p 1 ^ 2 + p 2 ^ 2)

/-- The turn of amplitude `a`: each point is rotated about the first axis by its angle. -/
def axisTurn (K R a : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  Knot.rotX (turnAngle K R a p) p

variable {K R : ℝ}

/-- A turn keeps the first coordinate. -/
theorem axisTurn_apply_zero (a : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    axisTurn K R a p 0 = p 0 := rfl

/-- The turn with the opposite amplitude undoes a turn. -/
theorem axisTurn_neg_axisTurn (a : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    axisTurn K R (-a) (axisTurn K R a p) = p := by
  set θ := turnAngle K R a p with hθ
  have hr : (axisTurn K R a p 1) ^ 2 + (axisTurn K R a p 2) ^ 2 = p 1 ^ 2 + p 2 ^ 2 := by
    simp only [axisTurn, ← hθ, Knot.rotX_apply_one, Knot.rotX_apply_two]
    linear_combination (p 1 ^ 2 + p 2 ^ 2) * Real.cos_sq_add_sin_sq θ
  have hn : turnAngle K R (-a) (axisTurn K R a p) = -θ := by
    simp only [hθ, turnAngle, axisTurn_apply_zero, hr]
    ring
  have e : axisTurn K R (-a) (axisTurn K R a p) = Knot.rotX (-θ) (Knot.rotX θ p) := by
    show Knot.rotX (turnAngle K R (-a) (axisTurn K R a p)) (axisTurn K R a p) = _
    rw [hn]
    rfl
  rw [e]
  ext i
  fin_cases i
  · simp
  · simp
    linear_combination (p 1) * Real.cos_sq_add_sin_sq θ
  · simp
    linear_combination (p 2) * Real.cos_sq_add_sin_sq θ

/-- A turn is injective. -/
theorem axisTurn_injective (a : ℝ) : Function.Injective (axisTurn K R a) :=
  Function.LeftInverse.injective (axisTurn_neg_axisTurn a)

/-- The turn of amplitude zero is the identity. -/
theorem axisTurn_zero (p : EuclideanSpace ℝ (Fin 3)) : axisTurn K R 0 p = p := by
  simp [axisTurn, turnAngle, Knot.rotX_zero]

/-- The turn depends smoothly on the amplitude and the point. -/
theorem contDiff_axisTurn_uncurry :
    ContDiff ℝ ∞ fun x : ℝ × EuclideanSpace ℝ (Fin 3) => axisTurn K R x.1 x.2 := by
  have hp : ∀ j : Fin 3, ContDiff ℝ ∞ fun x : ℝ × EuclideanSpace ℝ (Fin 3) => x.2 j := fun j =>
    (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := j)).comp contDiff_snd
  refine Knot.contDiff_rotX_comp ?_ contDiff_snd
  refine (contDiff_fst.mul ?_).mul ?_
  · exact Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub ((hp 0).pow 2)).div_const _)
  · exact Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (((hp 1).pow 2).add ((hp 2).pow 2))).div_const _)

/-- A turn is a smooth map. -/
theorem contDiff_axisTurn (a : ℝ) : ContDiff ℝ ∞ (axisTurn K R a) := by
  have h : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => (a, p) :=
    (contDiff_const (c := a)).prodMk contDiff_id
  have h' := ContDiff.comp (contDiff_axisTurn_uncurry (K := K) (R := R)) h
  simpa only [Function.comp_def] using h'

/-- The differential of a turn is injective at every point. -/
theorem injective_fderiv_axisTurn (a : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (fderiv ℝ (axisTurn K R a) p) := by
  have h1 : DifferentiableAt ℝ (axisTurn K R a) p :=
    (contDiff_axisTurn a).differentiable (by simp) p
  have h2 : DifferentiableAt ℝ (axisTurn K R (-a)) (axisTurn K R a p) :=
    (contDiff_axisTurn (-a)).differentiable (by simp) _
  have h3 : axisTurn K R (-a) ∘ axisTurn K R a = id := funext (axisTurn_neg_axisTurn a)
  have h4 := fderiv_comp p h2 h1
  rw [h3, fderiv_id] at h4
  intro v w hvw
  have h5 := congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => T v) h4
  have h6 := congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => T w) h4
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] at h5 h6
  rw [h5, h6, hvw]

/-- In the box the turn of amplitude `π` is the half turn. -/
theorem axisTurn_pi_of_inBox (hR : 0 < R) {p : EuclideanSpace ℝ (Fin 3)}
    (h : InBox K R p) : axisTurn K R Real.pi p = Knot.rotX Real.pi p := by
  obtain ⟨h0, h1, h2⟩ := h
  have hK : 0 < K := (abs_nonneg (p 0)).trans_lt h0
  have e0 : axialProfile K (p 0) = 1 := by
    refine Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by linarith)).2 ?_)
    nlinarith [sq_lt_sq.2 (h0.trans_eq (abs_of_pos hK).symm)]
  have e1 : radialProfile R (p 1 ^ 2 + p 2 ^ 2) = 1 := by
    refine Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by positivity)).2 ?_)
    nlinarith [sq_lt_sq.2 (h1.trans_eq (abs_of_pos hR).symm),
      sq_lt_sq.2 (h2.trans_eq (abs_of_pos hR).symm)]
  simp [axisTurn, turnAngle, e0, e1]

/-- Beyond the support the turn does nothing. -/
theorem axisTurn_of_outBox (hK : 0 ≤ K) (hR : 0 < R) (a : ℝ) {p : EuclideanSpace ℝ (Fin 3)}
    (h : OutBox K R p) : axisTurn K R a p = p := by
  rcases h with h0 | h1
  · have e0 : axialProfile K (p 0) = 0 := by
      refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by linarith))
      nlinarith [sq_abs (p 0)]
    simp [axisTurn, turnAngle, e0, Knot.rotX_zero]
  · have e1 : radialProfile R (p 1 ^ 2 + p 2 ^ 2) = 0 := by
      refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _))
      nlinarith [sq_abs (p 1), sq_nonneg (p 2)]
    simp [axisTurn, turnAngle, e1, Knot.rotX_zero]

/-- The axis is fixed. -/
theorem axisTurn_of_axis (a : ℝ) {p : EuclideanSpace ℝ (Fin 3)} (h1 : p 1 = 0) (h2 : p 2 = 0) :
    axisTurn K R a p = p := by
  ext i
  fin_cases i <;> simp [axisTurn, h1, h2]

/-- A link is isotopic to its image under the supported half turn. -/
theorem exists_axisTurned_link {n : ℕ} (K R : ℝ)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      L.IsotopicB L' ∧ ∀ i t, L' i t = axisTurn K R Real.pi (L i t) := by
  refine ⟨L.map (axisTurn K R Real.pi) (contDiff_axisTurn _).contMDiff (axisTurn_injective _)
    (fun x => by rw [mfderiv_eq_fderiv]; exact injective_fderiv_axisTurn _ x), ?_, fun _ _ => rfl⟩
  refine Knot.Link.isotopic_of_curveFamily _ _
    (fun u i t => axisTurn K R (u * Real.pi) (L i t)) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    have h : ContDiff ℝ ∞ fun x : ℝ × ℝ => (x.1 * Real.pi, L i x.2) :=
      (contDiff_fst.mul contDiff_const).prodMk ((L.contDiff i).comp contDiff_snd)
    have h' := ContDiff.comp (contDiff_axisTurn_uncurry (K := K) (R := R)) h
    simpa only [Function.comp_def] using h'
  · intro u _ i t
    exact congrArg _ (L.periodic i t)
  · intro u _ i t
    have h : deriv (fun s => axisTurn K R (u * Real.pi) (L i s)) t =
        fderiv ℝ (axisTurn K R (u * Real.pi)) (L i t) (deriv (L i) t) :=
      fderiv_comp_deriv t ((contDiff_axisTurn _).differentiable (by simp) _)
        ((L.contDiff i).differentiable (by simp) t)
    rw [h]
    exact fun h0 => L.deriv_ne_zero i t
      (injective_fderiv_axisTurn _ _ (h0.trans (map_zero _).symm))
  · intro u _ i j s t h
    exact L.injective (axisTurn_injective _ h)
  · intro i t
    rw [zero_mul, axisTurn_zero]
  · intro i t
    rw [one_mul]
    rfl

end StandardForms.TuraevGenusZero

end
