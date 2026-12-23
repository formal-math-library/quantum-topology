/-
The remainders of the glued equations.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedFamily
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# The remainder of the glued equation

A field whose derivative in the point is Lipschitz in time and point leaves, after linearisation
along the spliced path, a remainder with a Lipschitz constant of the size of its arguments, which
is Lipschitz in the length with a constant of their size as well.

## Main results

* `FarTopology.InstantonClosed.norm_taylorTerm_sub_le`: the remainder is quadratic.
* `FarTopology.InstantonClosed.norm_taylorTerm_sub_taylorTerm_le`: it depends on the field through
  its derivative.
* `FarTopology.InstantonClosed.exists_gluedRemainder_family`: the remainders on bounded paths.
-/

open Set Filter Topology
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed

variable {Z Y : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {Φ Φ' : Z → Y} {z z' v w : Z} {K ρ κ : ℝ}

/-- The remainder of a field after linearisation has a Lipschitz constant of the size of its
arguments. -/
theorem norm_taylorTerm_sub_le (hΦ : Differentiable ℝ Φ) (hK0 : 0 ≤ K)
    (hK : ∀ x, ‖x - z‖ ≤ ρ → ‖fderiv ℝ Φ x - fderiv ℝ Φ z‖ ≤ K * ‖x - z‖) (hv : ‖v‖ ≤ ρ)
    (hw : ‖w‖ ≤ ρ) :
    ‖(Φ (z + v) - Φ z - fderiv ℝ Φ z v) - (Φ (z + w) - Φ z - fderiv ℝ Φ z w)‖ ≤
      K * max ‖v‖ ‖w‖ * ‖v - w‖ := by
  have h := (convex_closedBall z (max ‖v‖ ‖w‖)).norm_image_sub_le_of_norm_fderiv_le'
    (f := Φ) (φ := fderiv ℝ Φ z) (C := K * max ‖v‖ ‖w‖) (x := z + w) (y := z + v)
    (fun x _ => hΦ x) (fun x hx => ?_) (by simp)
    (by simp)
  · rw [add_sub_add_left_eq_sub] at h
    refine le_of_eq_of_le (congrArg norm ?_) h
    rw [map_sub]
    abel
  · rw [mem_closedBall_iff_norm] at hx
    exact (hK x (hx.trans (max_le hv hw))).trans (mul_le_mul_of_nonneg_left hx hK0)

/-- Two fields with near derivatives have near remainders. -/
theorem norm_taylorTerm_sub_taylorTerm_le (hΦ : Differentiable ℝ Φ) (hΦ' : Differentiable ℝ Φ')
    (hκ : ∀ x, ‖x‖ ≤ ρ → ‖fderiv ℝ Φ (z + x) - fderiv ℝ Φ' (z' + x)‖ ≤ κ) (hv : ‖v‖ ≤ ρ) :
    ‖(Φ (z + v) - Φ z - fderiv ℝ Φ z v) - (Φ' (z' + v) - Φ' z' - fderiv ℝ Φ' z' v)‖ ≤
      2 * κ * ‖v‖ := by
  have hd : ∀ x, HasFDerivAt (fun x => Φ (z + x) - Φ' (z' + x))
      (fderiv ℝ Φ (z + x) - fderiv ℝ Φ' (z' + x)) x := fun x =>
    ((hΦ (z + x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_add z)).sub
      ((hΦ' (z' + x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_add z'))
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hv
  have h0 : ‖fderiv ℝ Φ z - fderiv ℝ Φ' z'‖ ≤ κ := by simpa using hκ 0 (by simpa using hρ)
  have h := (convex_closedBall (0 : Z) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (φ := fderiv ℝ Φ z - fderiv ℝ Φ' z') (C := 2 * κ) (x := 0) (y := v)
    (fun x _ => (hd x).hasFDerivWithinAt) (fun x hx => (norm_sub_le _ _).trans
      ((add_le_add (hκ x (mem_closedBall_zero_iff.1 hx)) h0).trans_eq (two_mul κ).symm))
    (mem_closedBall_zero_iff.2 (by simpa using hρ)) (mem_closedBall_zero_iff.2 hv)
  simp only [sub_zero, add_zero, sub_apply] at h
  refine le_of_eq_of_le (congrArg norm ?_) h
  abel

variable {p d p' d' : ℝ → Z} {b : Z} {C δ : ℝ} {G G' : ℝ → Z → Y} {G₀ : Z → Y}

/-- The derivative of the glued field in the point is the glued derivative. -/
theorem fderiv_gluedField (G G' : ℝ → Z → Y) (T t : ℝ) :
    fderiv ℝ (gluedField G G' T t) =
      gluedField (fun s => fderiv ℝ (G s)) (fun s => fderiv ℝ (G' s)) T t := by
  unfold gluedField
  split <;> rfl

/-- **The remainders of the glued equations on bounded paths.**  Their Lipschitz constant has the
size of the arguments, and so has the one in the length. -/
theorem exists_gluedRemainder_family (hp : IsDecayingPiece p d b C δ)
    (hp' : IsDecayingPiece (fun s => p' (-s)) (fun s => -d' (-s)) b C δ)
    (hG : ∀ s, 1 ≤ s → G s = G₀) (hG' : ∀ s, s ≤ -1 → G' s = G₀)
    (hGd : ∀ s, Differentiable ℝ (G s)) (hG'd : ∀ s, Differentiable ℝ (G' s))
    (hGc : Continuous (Function.uncurry G)) (hG'c : Continuous (Function.uncurry G')) {K : ℝ≥0}
    (hK : LipschitzOnWith K (Function.uncurry fun s => fderiv ℝ (G s))
      (univ ×ˢ Metric.closedBall 0 (C + 1)))
    (hK' : LipschitzOnWith K (Function.uncurry fun s => fderiv ℝ (G' s))
      (univ ×ˢ Metric.closedBall 0 (C + 1))) :
    ∃ (N : ℝ → (ℝ →ᵇ Z) → (ℝ →ᵇ Y)) (C₁ : ℝ), 0 ≤ C₁ ∧ ∀ T, 2 ≤ T →
      N T 0 = 0 ∧ ∀ y : ℝ →ᵇ Z, ‖y‖ ≤ 1 →
        (∀ t, N T y t = gluedField G G' T t (preglue b p p' T t + y t) -
          gluedField G G' T t (preglue b p p' T t) -
          fderiv ℝ (gluedField G G' T t) (preglue b p p' T t) (y t)) ∧
        (∀ z : ℝ →ᵇ Z, ‖z‖ ≤ 1 → ‖N T y - N T z‖ ≤ C₁ * max ‖y‖ ‖z‖ * ‖y - z‖) ∧
        ∀ T', 2 ≤ T' → ‖N T y - N T' y‖ ≤ C₁ * |T - T'| * ‖y‖ := by
  obtain ⟨L, hL, hP⟩ := exists_norm_preglue_sub_le hp hp'
  have hK0 : 0 ≤ (K : ℝ) := K.2
  have hF : ∀ s, 1 ≤ s → fderiv ℝ (G s) = fderiv ℝ G₀ := fun s hs => by rw [hG s hs]
  have hF' : ∀ s, s ≤ -1 → fderiv ℝ (G' s) = fderiv ℝ G₀ := fun s hs => by rw [hG' s hs]
  have hball : ∀ {T t : ℝ} {x : Z}, ‖x‖ ≤ 1 → ‖preglue b p p' T t + x‖ ≤ C + 1 :=
    fun {T t x} hx => (norm_add_le _ _).trans (add_le_add (norm_preglue_le hp hp' T t) hx)
  have hD : ∀ {T T' t t' : ℝ} {x x' : Z}, 2 ≤ T → 2 ≤ T' → ‖x‖ ≤ C + 1 → ‖x'‖ ≤ C + 1 →
      ‖fderiv ℝ (gluedField G G' T t) x - fderiv ℝ (gluedField G G' T' t') x'‖ ≤
        2 * K * (|T - T'| + |t - t'| + ‖x - x'‖) := fun {T T' t t' x x'} hT hT' hx hx' => by
    rw [fderiv_gluedField, fderiv_gluedField]
    exact norm_gluedField_sub_le hF hF' hK hK' hT hT' hx hx'
  have hdiff : ∀ T t, Differentiable ℝ (gluedField G G' T t) := fun T t => by
    unfold gluedField
    split
    · exact hGd _
    · exact hG'd _
  let f : ℝ → (ℝ → Z) → ℝ → Y := fun T y t =>
    gluedField G G' T t (preglue b p p' T t + y t) - gluedField G G' T t (preglue b p p' T t) -
      fderiv ℝ (gluedField G G' T t) (preglue b p p' T t) (y t)
  have hquad : ∀ {T : ℝ} {y z : ℝ →ᵇ Z}, 2 ≤ T → ‖y‖ ≤ 1 → ‖z‖ ≤ 1 → ∀ t,
      ‖f T y t - f T z t‖ ≤ 2 * K * max ‖y‖ ‖z‖ * ‖y - z‖ := fun {T y z} hT hy hz t => by
    refine (norm_taylorTerm_sub_le (hdiff T t) (by positivity : 0 ≤ 2 * (K : ℝ)) (ρ := 1)
      (fun x hx => ?_) ((y.norm_coe_le_norm t).trans hy) ((z.norm_coe_le_norm t).trans hz)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left
        (max_le_max (y.norm_coe_le_norm t) (z.norm_coe_le_norm t)) (by positivity))
        ((y - z).norm_coe_le_norm t) (norm_nonneg _) (by positivity))
    have hx' := hball (T := T) (t := t) (x := x - preglue b p p' T t) hx
    rw [add_sub_cancel] at hx'
    simpa using hD hT hT hx'
      ((norm_preglue_le hp hp' T t).trans (le_add_of_nonneg_right zero_le_one)) (t := t) (t' := t)
  have hcont : ∀ {T : ℝ}, 2 ≤ T → ∀ y : ℝ →ᵇ Z, Continuous (f T y) := fun {T} hT y => by
    have hPc : Continuous (preglue b p p' T) :=
      (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun t t' => by
        simpa [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal L hL] using hP T T t t').continuous
    have hg : ∀ {x : ℝ → Z}, Continuous x → Continuous fun t => gluedField G G' T t (x t) := by
      intro x hx
      have e : (fun t => gluedField G G' T t (x t)) =
          fun t => if t ≤ 0 then G (t + T) (x t) else G' (t - T) (x t) :=
        funext fun t => apply_ite (fun φ : Z → Y => φ (x t)) (t ≤ 0) _ _
      rw [e]
      refine Continuous.if_le (hGc.comp ((continuous_id.add continuous_const).prodMk hx))
        (hG'c.comp ((continuous_id.sub continuous_const).prodMk hx)) continuous_id continuous_const
        fun t ht => ?_
      show G (t + T) (x t) = G' (t - T) (x t)
      rw [hG _ (by linarith), hG' _ (by linarith)]
    refine ((hg (hPc.add y.continuous)).sub (hg hPc)).sub (Continuous.clm_apply ?_ y.continuous)
    refine continuous_iff_continuousAt.2 fun t => (LipschitzWith.of_dist_le_mul
      (K := ⟨2 * K * (1 + L), by positivity⟩) fun t t' => ?_).continuous.continuousAt
    rw [dist_eq_norm, Real.dist_eq]
    refine (hD hT hT ((norm_preglue_le hp hp' T t).trans (le_add_of_nonneg_right zero_le_one))
      ((norm_preglue_le hp hp' T t').trans (le_add_of_nonneg_right zero_le_one))).trans ?_
    have h := hP T T t t'
    simp only [sub_self, abs_zero, zero_add] at h ⊢
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl h) (by positivity)).trans_eq
      (show 2 * (K : ℝ) * (|t - t'| + L * |t - t'|) = 2 * K * (1 + L) * |t - t'| by ring)
  have hzero : ∀ T, f T (⇑(0 : ℝ →ᵇ Z)) = 0 := fun T => funext fun t => by simp [f]
  have hex : ∀ T (y : ℝ →ᵇ Z), ∃ u : ℝ →ᵇ Y, 2 ≤ T → ‖y‖ ≤ 1 → ∀ t, u t = f T y t := fun T y => by
    by_cases h : 2 ≤ T ∧ ‖y‖ ≤ 1
    · refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ (hcont h.1 y)
        (2 * K * ‖y‖ * ‖y‖) fun t => ?_, fun _ _ t => rfl⟩
      have h' := hquad (z := 0) h.1 h.2 (by simp) t
      rw [hzero] at h'
      simpa using h'
    · exact ⟨0, fun hT hy => absurd ⟨hT, hy⟩ h⟩
  choose N hN using hex
  refine ⟨N, 2 * (2 * K * (1 + L)) + 2 * K, by positivity, fun T hT => ⟨?_, fun y hy =>
    ⟨hN T y hT hy, fun z hz => ?_, fun T' hT' => ?_⟩⟩⟩
  · refine BoundedContinuousFunction.ext fun t => ?_
    rw [hN T 0 hT (by simp) t, hzero]
    rfl
  · refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun t => ?_
    rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, hN T y hT hy, hN T z hT hz]
    refine (hquad hT hy hz t).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) (by positivity)) (norm_nonneg _))
  · refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun t => ?_
    rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, hN T y hT hy, hN T' y hT' hy]
    refine (norm_taylorTerm_sub_taylorTerm_le (hdiff T t) (hdiff T' t)
      (κ := 2 * K * (1 + L) * |T - T'|) (ρ := 1) (fun x hx => ?_)
      ((y.norm_coe_le_norm t).trans hy)).trans ?_
    · refine (hD hT hT' (hball hx) (hball hx)).trans ?_
      rw [add_sub_add_right_eq_sub, sub_self, abs_zero, add_zero]
      have h := hP T T' t t
      simp only [sub_self, abs_zero, add_zero] at h
      exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl h) (by positivity)).trans_eq (by ring)
    · refine (mul_le_mul_of_nonneg_left (y.norm_coe_le_norm t) (by positivity)).trans ?_
      rw [show 2 * (2 * (K : ℝ) * (1 + L) * |T - T'|) = 2 * (2 * K * (1 + L)) * |T - T'| by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity)) (abs_nonneg _)) (norm_nonneg _)

end FarTopology.InstantonClosed

end
