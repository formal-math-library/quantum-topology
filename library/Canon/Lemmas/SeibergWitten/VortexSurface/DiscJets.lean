/-
Normal fields of a holomorphic curve at a point of a normal disc and at its centre.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Conormal
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveEquation
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeEntries
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalField
import Canon.Lemmas.SeibergWitten.VortexSurface.VacuumBounds

/-!
# Normal fields on normal discs

Normal fields of a holomorphic curve are constant on the normal discs, up to the projection to the
line bundle and a cut-off. So they are bounded by the values and first derivatives at the centres,
and the linearised equation of the curve differs from its value at the centre by a multiple of the
distance.

## Main definition

* `SeibergWitten.VortexSurface.curveJet`: the square of the size of a function on the curve, with
  its first derivatives.

## Main results

* `SeibergWitten.VortexSurface.curveMeanOne_eq`: the norm of a function on the curve and its first
  derivatives.
* `SeibergWitten.VortexSurface.exists_norm_normalField_le`
-/

open Manifold Set
open SeibergWitten.LargeField
open scoped ContDiff Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The derivative of a nonnegative function with bounded second derivatives is bounded by the
square root of the function. -/
theorem sq_fderiv_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (h0 : ∀ x, 0 ≤ f x) {M : ℝ}
    (hM : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M) (x h : E) :
    fderiv ℝ f x h ^ 2 ≤ 4 * M * ‖h‖ ^ 2 * f x := by
  have hd : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hd' : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hM0 : 0 ≤ M := (ContinuousLinearMap.opNorm_nonneg _).trans (hM x)
  have h1 (s : ℝ) : 0 ≤ M * ‖h‖ ^ 2 * (s * s) + fderiv ℝ f x h * s + f x := by
    have h2 := (convex_segment x (x + s • h)).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
      (f := f) (φ := fderiv ℝ f x) (C := M * ‖s • h‖) (fun z _ => hd z) (fun z hz => by
        refine (convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hd' z)
          (fun z _ => hM z) (mem_univ x) (mem_univ z)).trans (mul_le_mul_of_nonneg_left ?_ hM0)
        simpa using norm_sub_le_of_mem_segment hz) (left_mem_segment ℝ _ _)
          (right_mem_segment ℝ _ _)
    rw [add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs] at h2
    have h3 := (le_abs_self _).trans h2
    have h4 : M * (|s| * ‖h‖) * (|s| * ‖h‖) = M * ‖h‖ ^ 2 * (s * s) := by
      rw [← abs_mul_abs_self s]
      ring
    linarith [h0 (x + s • h)]
  have h2 := discrim_le_zero h1
  rw [discrim] at h2
  linarith

/-- The projection to the line bundle does not increase the norm. -/
private theorem norm_alphaMap_apply_le {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    (w : ℍ[ℝ]) : ‖alphaMap v n w‖ ≤ ‖w‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg w)
  rw [LargeField.norm_sq_eq (φ := w) hv hn]
  exact le_add_of_nonneg_right (sq_nonneg _)

section Tube

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {σ : ℝ → Y → ℍ[ℝ]} {d : ℝ}

/-- The derivatives of the cut-off of a tube are bounded by its square root. -/
theorem exists_sq_pathDeriv_tubeCutoff_le
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2) {K : ℝ}
    (hK : ∀ t y h, ‖pathDeriv e σ t y h‖ ≤ K * ‖h‖) (hd : 0 < d) : ∃ C, 0 ≤ C ∧ ∀ t y h,
      pathDeriv e (tubeCutoff σ d) t y h ^ 2 ≤ C * ‖h‖ ^ 2 * tubeCutoff σ d t y := by
  let φ : ℍ[ℝ] → ℝ := fun w => Real.smoothTransition (2 - 3 * ‖w‖ / d)
  have hφ : ContDiff ℝ ∞ φ := contDiff_smoothTransition_norm hd
  have hφc : HasCompactSupport φ := .intro (isCompact_closedBall 0 d) fun w hw => by
    refine Real.smoothTransition.zero_of_nonpos ?_
    rw [sub_nonpos, le_div_iff₀ hd]
    linarith [not_le.1 (mt mem_closedBall_zero_iff.2 hw)]
  obtain ⟨M, hM⟩ := ((hφ.fderiv_right (m := ∞) (by simp)).continuous_fderiv
    (by simp)).bounded_above_of_compact_support ((hφc.fderiv ℝ).fderiv ℝ)
  have hM0 : 0 ≤ M := (ContinuousLinearMap.opNorm_nonneg _).trans (hM 0)
  refine ⟨4 * M * K ^ 2, by positivity, fun t y h => ?_⟩
  have h1 : pathDeriv e (tubeCutoff σ d) t y h = fderiv ℝ φ (σ t y) (pathDeriv e σ t y h) :=
    pathDeriv_comp (g := φ) (hσ.mdifferentiable (by simp) (t, y)) (hφ.differentiable (by simp) _) h
  rw [h1]
  refine (sq_fderiv_apply_le (hφ.of_le ENat.LEInfty.out)
    (fun _ => Real.smoothTransition.nonneg _) hM _ _).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.smoothTransition.nonneg _)
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hK t y h) 2)
    (by positivity : 0 ≤ 4 * M)
  linarith [mul_pow K ‖h‖ 2]

variable {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- The square of the size of a function on the curve, with its first derivatives. -/
def curveJet (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (σ : ℝ → Y → ℍ[ℝ]) (d : ℝ)
    (foot : ℝ × Y → ℝ × Y) (η : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) : ℝ :=
  ‖η t y‖ ^ 2 + ∑ k, ‖pathDeriv e (spread σ d foot η) t y (unit k)‖ ^ 2

/-- The derivatives of a function on a normal disc, in terms of those at the centre. -/
private theorem pathDeriv_spread (hd : IsRetraction e σ d foot R)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    {η : ℝ → Y → ℍ[ℝ]}
    (hη : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => η p.1 p.2) {p : ℝ × Y}
    (hp : ‖σ p.1 p.2‖ < d) (h : ℍ[ℝ]) : pathDeriv e (spread σ d foot η) p.1 p.2 h =
      pathDeriv e (tubeCutoff σ d) p.1 p.2 h • η (foot p).1 (foot p).2 + tubeCutoff σ d p.1 p.2 •
        pathDeriv e (spread σ d foot η) (foot p).1 (foot p).2 (R p.1 p.2 h) := by
  have hs := hσ.continuous
  have hU : IsOpen {p : ℝ × Y | ‖σ p.1 p.2‖ < d} := isOpen_lt hs.norm continuous_const
  have hH := contMDiff_spread (R := R) hσ hd hη
  have h1 : ∀ᶠ q : ℝ × Y in 𝓝 (p.1, p.2), η (foot q).1 (foot q).2 =
      spread σ d foot η (foot q).1 (foot q).2 := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact (spread_of_eq_zero hd (hd.eq_zero q hq)).symm
  have h2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ])
      (fun q : ℝ × Y => η (foot q).1 (foot q).2) p :=
    ((hη (foot p)).comp p (hd.contMDiffOn.contMDiffAt (hU.mem_nhds hp))).mdifferentiableAt (by simp)
  rw [← hd.pathDeriv_comp hs hp (hH.mdifferentiable (by simp) _), ← congrFun (pathDeriv_congr
    (f := fun s z => η (foot (s, z)).1 (foot (s, z)).2)
      (g := fun s z => spread σ d foot η (foot (s, z)).1 (foot (s, z)).2) h1) h]
  exact pathDeriv_smul (f := fun s z => η (foot (s, z)).1 (foot (s, z)).2)
    ((contMDiff_tubeCutoff hσ hd.pos).mdifferentiable (by simp) (p.1, p.2)) h2 h

/-- A function on a normal disc is bounded by its values and first derivatives at the centre. -/
theorem exists_norm_spread_le (hd : IsRetraction e σ d foot R)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2) {K : ℝ}
    (hK : ∀ t y h, ‖pathDeriv e σ t y h‖ ≤ K * ‖h‖) : ∃ C, 0 ≤ C ∧ ∀ η : ℝ → Y → ℍ[ℝ],
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => η p.1 p.2) → ∀ t y,
        ‖spread σ d foot η t y‖ ^ 2 + ∑ k, ‖pathDeriv e (spread σ d foot η) t y (unit k)‖ ^ 2 ≤
          C * spread σ d foot (curveJet e σ d foot η) t y := by
  obtain ⟨C, hC, h1⟩ := exists_sq_pathDeriv_tubeCutoff_le hσ hK hd.pos
  obtain ⟨D, hD⟩ := hd.exists_le []
  refine ⟨1 + 8 * C + 32 * D ^ 2, by positivity, fun η hη t y => ?_⟩
  have hχ := tubeCutoff_mem_Icc (σ := σ) (a := d) (t := t) (y := y)
  rcases le_or_gt d ‖σ t y‖ with hp | hp
  · have h2 : ∀ᶠ q : ℝ × Y in 𝓝 (t, y), spread σ d foot η q.1 q.2 = 0 := by
      filter_upwards [(isOpen_lt continuous_const hσ.continuous.norm).mem_nhds
        (by linarith [hd.pos] : 2 * d / 3 < ‖σ t y‖)] with q (hq : 2 * d / 3 < ‖σ q.1 q.2‖)
      rw [spread, tubeCutoff_eq_zero hd.pos hq.le, zero_smul]
    have h3 : spread σ d foot (curveJet e σ d foot η) t y = 0 := by
      rw [spread, tubeCutoff_eq_zero hd.pos (by linarith [hd.pos]), zero_smul]
    have h4 (k : Fin 4) : pathDeriv e (spread σ d foot η) t y (unit k) = 0 := pathDeriv_eq_zero h2 _
    simp [h3, h4, show spread σ d foot η t y = 0 from h2.self_of_nhds]
  set q := foot (t, y)
  set S := ∑ k, ‖pathDeriv e (spread σ d foot η) q.1 q.2 (unit k)‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ => sq_nonneg _
  have h2 : spread σ d foot (curveJet e σ d foot η) t y =
      tubeCutoff σ d t y * (‖η q.1 q.2‖ ^ 2 + S) := rfl
  have h3 (k : Fin 4) : ‖pathDeriv e (spread σ d foot η) q.1 q.2 (R t y (unit k))‖ ^ 2 ≤
      4 * D ^ 2 * S := by
    have h4 : ‖R t y (unit k)‖ ≤ D := by
      refine ((R t y).le_opNorm _).trans ?_
      rw [norm_unit, mul_one]
      exact hD t y hp
    have hD0 := (norm_nonneg _).trans h4
    have h5 : ‖pathDeriv e (spread σ d foot η) q.1 q.2 (R t y (unit k))‖ ≤
        D * ∑ j, ‖pathDeriv e (spread σ d foot η) q.1 q.2 (unit j)‖ := by
      rw [pathDeriv_eq_sum, Finset.mul_sum]
      refine norm_sum_le_of_le _ fun j _ => ?_
      rw [norm_smul]
      refine mul_le_mul_of_nonneg_right ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _)
      rwa [norm_unit, one_mul]
    have h6 := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun j => ‖pathDeriv e (spread σ d foot η) q.1 q.2 (unit j)‖)
    rw [Finset.card_univ, Fintype.card_fin] at h6
    refine (pow_le_pow_left₀ (norm_nonneg _) h5 2).trans ?_
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left h6 (sq_nonneg D)).trans_eq ?_
    push_cast
    ring
  have h4 (k : Fin 4) : ‖pathDeriv e (spread σ d foot η) t y (unit k)‖ ^ 2 ≤
      tubeCutoff σ d t y * (2 * C * ‖η q.1 q.2‖ ^ 2 + 8 * D ^ 2 * S) := by
    rw [show pathDeriv e (spread σ d foot η) t y (unit k) = _ from
      pathDeriv_spread hd hσ hη (p := (t, y)) hp (unit k)]
    have h5 := h1 t y (unit k)
    rw [norm_unit, one_pow, mul_one] at h5
    have h6 := norm_add_le (pathDeriv e (tubeCutoff σ d) t y (unit k) • η q.1 q.2)
      (tubeCutoff σ d t y • pathDeriv e (spread σ d foot η) q.1 q.2 (R t y (unit k)))
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hχ.1] at h6
    refine (pow_le_pow_left₀ (norm_nonneg _) h6 2).trans (_root_.add_sq_le.trans ?_)
    rw [mul_pow, mul_pow, sq_abs]
    have h7 := mul_le_mul_of_nonneg_right h5 (sq_nonneg ‖η q.1 q.2‖)
    have h8 : tubeCutoff σ d t y ^ 2 ≤ tubeCutoff σ d t y := pow_le_of_le_one hχ.1 hχ.2 two_ne_zero
    have h9 := mul_le_mul h8 (h3 k) (sq_nonneg _) hχ.1
    linarith
  have h5 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h4 k
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
  push_cast at h5
  have h6 : ‖spread σ d foot η t y‖ ^ 2 ≤ tubeCutoff σ d t y * ‖η q.1 q.2‖ ^ 2 := by
    rw [spread, norm_smul, Real.norm_of_nonneg hχ.1, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_of_le_one hχ.1 hχ.2 two_ne_zero) (sq_nonneg _)
  rw [h2]
  have h7 : 0 ≤ tubeCutoff σ d t y * ((1 + 8 * C) * S + 32 * D ^ 2 * ‖η q.1 q.2‖ ^ 2) :=
    mul_nonneg hχ.1 (by positivity)
  linarith

end Tube

section Operator

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {σ P B : ℝ → Y → ℍ[ℝ]}

/-- The norm of a function on the curve bounds that of its extension to the tube. -/
theorem pathMean_spread_le [MeasurableSpace Y] [BorelSpace Y] {d : ℝ} (hd : 0 < d)
    (foot : ℝ × Y → ℝ × Y) (η : ℝ → Y → ℍ[ℝ]) :
    pathMean e (spread σ d foot η) ≤ d * curveMeanOne e σ d foot η := by
  rw [curveMeanOne, mul_add, curveMean, mul_div_cancel₀ _ hd.ne']
  exact le_add_of_nonneg_right (mul_nonneg hd.le (Finset.sum_nonneg fun k _ =>
    div_nonneg (pathMean_nonneg _) hd.le))

/-- The norm of a function on the curve and its first derivatives is not negative. -/
theorem curveMeanOne_nonneg [MeasurableSpace Y] [BorelSpace Y] {d : ℝ} (hd : 0 < d)
    (foot : ℝ × Y → ℝ × Y) (η : ℝ → Y → ℍ[ℝ]) : 0 ≤ curveMeanOne e σ d foot η :=
  nonneg_of_mul_nonneg_right ((pathMean_nonneg _).trans (pathMean_spread_le hd foot η)) hd

/-- The norm of a function on the curve and its first derivatives. -/
theorem curveMeanOne_eq [MeasurableSpace Y] [BorelSpace Y] {d : ℝ} {foot : ℝ × Y → ℝ × Y}
    {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hd : IsRetraction e σ d foot R)
    (hσ : Continuous fun p : ℝ × Y => σ p.1 p.2) (η : ℝ → Y → ℍ[ℝ]) :
    curveMeanOne e σ d foot η = curveMean e σ d foot η +
      ∑ k, curveMean e σ d foot fun t y => pathDeriv e (spread σ d foot η) t y (unit k) := by
  have hd0 := hd.pos
  refine congrArg _ (Finset.sum_congr rfl fun k _ => congrArg (pathMean e · / d) ?_)
  funext t y
  rcases le_or_gt (2 * d / 3) ‖σ t y‖ with h1 | h1
  · rw [spread, spread, tubeCutoff_eq_zero hd0 h1, zero_smul, zero_smul]
  · have h2 : σ (foot (t, y)).1 (foot (t, y)).2 = 0 := hd.eq_zero (t, y) (by linarith)
    refine congrArg _ (congrFun (pathDeriv_congr ?_) _)
    filter_upwards [(isOpen_lt hσ.norm continuous_const).mem_nhds (x := foot (t, y))
      (show _ < d / 3 by rw [h2, norm_zero]; positivity)] with q hq
    rw [spread, tubeCutoff_eq_one hd0 (le_of_lt hq), one_smul]

/-- The linearised equation on the values of a family of linear maps. -/
theorem curveOperator_clm_apply {A : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {H : ℝ → Y → ℍ[ℝ]} {p : ℝ × Y}
    (hA : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (fun p : ℝ × Y => A p.1 p.2) p)
    (hH : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => H p.1 p.2) p) :
    curveOperator he u P B σ (fun s z => A s z (H s z)) p.1 p.2 =
      ∑ j, ⟪unit j, H p.1 p.2⟫ • curveOperator he u P B σ (fun s z => A s z (unit j)) p.1 p.2 +
        ∑ k, star (unit k) * A p.1 p.2 (pathDeriv e H p.1 p.2 (unit k)) := by
  let L : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] :=
    { toFun := fun w => curveOperator he u P B σ (fun s z => A s z w) p.1 p.2
      map_add' := fun a b => by
        have h1 := pathDirac_add (he := he) (u := u) (P := P) (t := p.1) (y := p.2)
          (φ := fun s z => A s z a) (χ := fun s z => A s z b)
          (hA.clm_apply mdifferentiableAt_const) (hA.clm_apply mdifferentiableAt_const)
        simp only [curveOperator, map_add, h1, normalVector_eq_adjoint, star_add, add_mul]
        abel
      map_smul' := fun c a => by
        have h1 := pathDirac_smul (he := he) (u := u) (P := P) (t := p.1) (y := p.2)
          (c := fun _ _ => c) (φ := fun s z => A s z a) mdifferentiableAt_const
          (hA.clm_apply mdifferentiableAt_const)
        have h2 : pathGradient e (fun _ _ => c) p.1 p.2 = 0 := by
          simp [pathGradient, pathDeriv_const]
        rw [h2, star_zero, zero_mul, zero_add] at h1
        simp only [curveOperator, map_smul, h1, normalVector_eq_adjoint, Quaternion.star_smul,
          smul_mul_assoc, smul_sub, RingHom.id_apply] }
  have h1 : L (H p.1 p.2) = _ := congrArg L (sum_inner_unit_smul (H p.1 p.2)).symm
  rw [map_sum] at h1
  simp only [map_smul] at h1
  refine Eq.trans ?_ (congrArg (· + _) h1)
  show _ = curveOperator he u P B σ (fun s z => A s z (H p.1 p.2)) p.1 p.2 + _
  simp only [curveOperator, pathDirac_eq_sum, VortexSurface.spinorDeriv, pathDeriv_clm_apply hA hH,
    pathDeriv_clm_apply (f := fun _ _ => H p.1 p.2) hA mdifferentiableAt_const, pathDeriv_const,
    map_zero, add_zero, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  abel

/-- The linearised equation on spinors with bounded derivatives. -/
theorem hasBoundedDerivs_curveOperator [CompactSpace Y]
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hσ : HasBoundedDerivs e σ)
    (hP : HasBoundedDerivs e P) (hB : HasBoundedDerivs e B) {φ : ℝ → Y → ℍ[ℝ]}
    (hφ : HasBoundedDerivs e φ) : HasBoundedDerivs e (curveOperator he u P B σ φ) := by
  have h1 := ((hφ.prodMk he (hasBoundedDerivs_dirac hn hφ)).prodMk he
    ((hP.prodMk he hB).prodMk he (hasBoundedDerivs_const he hn))).prodMk he
      ((HasBoundedDerivs.pi he fun k => hφ.pathDeriv he k).prodMk he
        (HasBoundedDerivs.pi he fun k => hσ.pathDeriv he k))
  let X := ((ℍ[ℝ] × ℍ[ℝ]) × ((ℍ[ℝ] × ℍ[ℝ]) × (Fin 3 → ℝ))) × ((Fin 4 → ℍ[ℝ]) × (Fin 4 → ℍ[ℝ]))
  have h2 : ContDiff ℝ ∞ fun x : X => x.1.1.1 := contDiff_fst.comp (contDiff_fst.comp contDiff_fst)
  have h3 : ContDiff ℝ ∞ fun x : X => x.1.1.2 := contDiff_snd.comp (contDiff_fst.comp contDiff_fst)
  have h4 : ContDiff ℝ ∞ fun x : X => x.1.2.1.1 :=
    contDiff_fst.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))
  have h5 : ContDiff ℝ ∞ fun x : X => x.1.2.1.2 :=
    contDiff_snd.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))
  have h6 : ContDiff ℝ ∞ fun x : X => imQ x.1.2.2 :=
    imQCLM.contDiff.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))
  have h7 (k : Fin 4) : ContDiff ℝ ∞ fun x : X => x.2.1 k :=
    (contDiff_apply ℝ ℍ[ℝ] k).comp (contDiff_fst.comp contDiff_snd)
  have h8 (k : Fin 4) : ContDiff ℝ ∞ fun x : X => x.2.2 k :=
    (contDiff_apply ℝ ℍ[ℝ] k).comp (contDiff_snd.comp contDiff_snd)
  have h9 : curveOperator he u P B σ φ = fun t y => ∑ k, star (unit k) *
      (pathDeriv e φ t y (unit k) - (1 / 2 * ⟪P t y, unit k⟫) • (φ t y * imQ (direction he u y))) -
        dirac he u y 0 (φ t y) 0 - star (∑ k, ⟪pathDeriv e σ t y (unit k), φ t y⟫ • unit k) *
          B t y := by
    funext t y
    rw [curveOperator, pathDirac_eq_sum]
    rfl
  rw [h9]
  exact h1.comp he (Φ := fun x : X => ∑ k, star (unit k) *
    (x.2.1 k - (1 / 2 * ⟪x.1.2.1.1, unit k⟫) • (x.1.1.1 * imQ x.1.2.2)) - x.1.1.2 -
      star (∑ k, ⟪x.2.2 k, x.1.1.1⟫ • unit k) * x.1.2.1.2)
    (((ContDiff.sum fun k _ => contDiff_const.mul ((h7 k).sub ((contDiff_const.mul
      (h4.inner ℝ contDiff_const)).smul (h2.mul h6)))).sub h3).sub
        ((starQuaternionCLM.contDiff.comp (ContDiff.sum fun k _ => ((h8 k).inner ℝ h2).smul
          contDiff_const)).mul h5))

end Operator

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {d : ℝ}
  {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
  (hd : IsRetraction e σ d foot R) (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h : ℍ[ℝ],
    ‖h‖ ≤ C * (‖R t y h‖ + ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))

omit [T2Space Y] in
include hn hn1 hv hvl hv1 in
/-- The derivatives of a normal field. -/
private theorem exists_norm_pathDeriv_normalField_le : ∃ C, 0 ≤ C ∧ ∀ η : ℝ → Y → ℍ[ℝ],
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => spread σ d foot η p.1 p.2) →
      ∀ p : ℝ × Y, ‖normalField he u v σ d foot η p.1 p.2‖ ^ 2 +
          ∑ k, ‖pathDeriv e (normalField he u v σ d foot η) p.1 p.2 (unit k)‖ ^ 2 ≤
        C * (‖spread σ d foot η p.1 p.2‖ ^ 2 +
          ∑ k, ‖pathDeriv e (spread σ d foot η) p.1 p.2 (unit k)‖ ^ 2) := by
  have hA : HasBoundedDerivs e fun t y => alphaMap (v t y) (direction he u y) :=
    ((⟨hv, hvl⟩ : HasBoundedDerivs e v).prodMk he (hasBoundedDerivs_const he hn)).comp he
      (Φ := fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) => alphaMap q.1 q.2) contDiff_alphaMap
  choose K hK using fun k => hA.exists_norm_le [k]
  refine ⟨3 + 2 * ∑ k, K k ^ 2, by positivity, fun η hH p => ?_⟩
  set H := spread σ d foot η
  have h1 (k : Fin 4) : ‖pathDeriv e (normalField he u v σ d foot η) p.1 p.2 (unit k)‖ ^ 2 ≤
      2 * K k ^ 2 * ‖H p.1 p.2‖ ^ 2 + 2 * ‖pathDeriv e H p.1 p.2 (unit k)‖ ^ 2 := by
    rw [show pathDeriv e (normalField he u v σ d foot η) p.1 p.2 (unit k) = _ from
      pathDeriv_clm_apply (A := fun s z => alphaMap (v s z) (direction he u z)) (f := H)
        (hA.contMDiff.mdifferentiable (by simp) p) (hH.mdifferentiable (by simp) p) (unit k)]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le_of_le (ContinuousLinearMap.le_of_opNorm_le
      _ (hK k p.1 p.2) _) (norm_alphaMap_apply_le (hv1 _ _) (hn1 _) _)) 2).trans
        (_root_.add_sq_le.trans_eq (by ring))
  have h2 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h1 k
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum] at h2
  have h3 : ‖normalField he u v σ d foot η p.1 p.2‖ ^ 2 ≤ ‖H p.1 p.2‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_alphaMap_apply_le (hv1 _ _) (hn1 _) _) 2
  have h4 : 0 ≤ ∑ k, ‖pathDeriv e H p.1 p.2 (unit k)‖ ^ 2 :=
    Finset.sum_nonneg fun k _ => sq_nonneg _
  have h5 : 0 ≤ ∑ k, K k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  generalize ∑ k, ‖pathDeriv e H p.1 p.2 (unit k)‖ ^ 2 = S at h2 h4 ⊢
  generalize ∑ k, K k ^ 2 = M at h2 h5 ⊢
  linarith [mul_nonneg h5 h4, sq_nonneg ‖H p.1 p.2‖]

include hn hn1 hv hv1 hσ hd hc in
/-- Combinations of spinors with bounded derivatives at a point of a disc and at its centre. -/
private theorem exists_norm_sum_sub_foot_le {X : Fin 4 → ℝ → Y → ℍ[ℝ]}
    (hX : ∀ j, HasBoundedDerivs e (X j)) : ∃ C, 0 ≤ C ∧ ∀ (p : ℝ × Y) (w : ℍ[ℝ]),
      ‖∑ j, ⟪unit j, w⟫ • X j p.1 p.2‖ ≤ C * ‖w‖ ∧ (‖σ p.1 p.2‖ < d → foot p ∈ Ω →
        ‖∑ j, ⟪unit j, w⟫ • X j p.1 p.2 - ∑ j, ⟪unit j, w⟫ • X j (foot p).1 (foot p).2‖ ≤
          C * ‖σ p.1 p.2‖ * ‖w‖) := by
  choose K hK using fun j => (hX j).exists_norm_le []
  choose D hD using fun j k => (hX j).exists_norm_le [k]
  choose C hC h using fun j => exists_norm_sub_foot_le hn hn1 hv hv1 hσ hd hc (∑ k, |D j k|)
  have hw (j : Fin 4) (w : ℍ[ℝ]) : |⟪unit j, w⟫| ≤ ‖w‖ :=
    (abs_real_inner_le_norm _ _).trans_eq (by rw [norm_unit, one_mul])
  refine ⟨∑ j, (|K j| + C j), Finset.sum_nonneg fun j _ => add_nonneg (abs_nonneg _) (hC j),
    fun p w => ⟨?_, fun hp hf => ?_⟩⟩
  · rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun j _ => ?_
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul (((hK j p.1 p.2).trans (le_abs_self _)).trans
      (le_add_of_nonneg_right (hC j))) (hw j w) (abs_nonneg _)
        (add_nonneg (abs_nonneg _) (hC j))
  · rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun j _ => ?_
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_comm]
    refine mul_le_mul ((h j _ (hX j).contMDiff (fun t y k => (hD j k t y).trans
      ((le_abs_self _).trans (Finset.single_le_sum (f := fun k => |D j k|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ k)))) p hp hf).trans ?_) (hw j w)
          (abs_nonneg _) (mul_nonneg (add_nonneg (abs_nonneg _) (hC j)) (norm_nonneg _))
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (norm_nonneg _)

include hn hn1 hv hvl hv1 hσ hd hc in
/-- The linearised equation on a normal field, at a point of a normal disc and at its centre. -/
theorem exists_norm_curveOperator_sub_le : ∃ C, 0 ≤ C ∧ ∀ η : ℝ → Y → ℍ[ℝ],
    IsTestField Ω (spread σ d foot η) → ∀ p : ℝ × Y,
      ‖curveOperator he u P B σ (normalField he u v σ d foot η) p.1 p.2‖ ≤
        C * (‖spread σ d foot η p.1 p.2‖ +
          ∑ k, ‖pathDeriv e (spread σ d foot η) p.1 p.2 (unit k)‖) ∧
      (‖σ p.1 p.2‖ < d / 3 → ‖curveOperator he u P B σ (normalField he u v σ d foot η) p.1 p.2 -
        curveOperator he u P B σ (normalField he u v σ d foot η) (foot p).1 (foot p).2‖ ≤
          C * ‖σ p.1 p.2‖ * (‖spread σ d foot η p.1 p.2‖ +
            ∑ k, ‖pathDeriv e (spread σ d foot η) (foot p).1 (foot p).2 (unit k)‖)) := by
  have hA (j : Fin 4) : HasBoundedDerivs e
      fun t y => alphaMap (v t y) (direction he u y) (unit j) :=
    ((⟨hv, hvl⟩ : HasBoundedDerivs e v).prodMk he (hasBoundedDerivs_const he hn)).comp he
      (Φ := fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) => alphaMap q.1 q.2 (unit j))
        (contDiff_alphaMap.clm_apply contDiff_const)
  have hT (j : Fin 4) := hasBoundedDerivs_curveOperator (σ := σ) (P := P) (B := B) hn
    ⟨hσ.contMDiff, fun l => (hσ.exists_norm_le l).imp fun C hC t y => (hC t y).1⟩
    ⟨hσ.contMDiff_form, fun l => (hσ.exists_norm_le l).imp fun C hC t y => (hC t y).2.1⟩
    ⟨hσ.contMDiff_spinor, fun l => (hσ.exists_norm_le l).imp fun C hC t y => (hC t y).2.2⟩ (hA j)
  obtain ⟨C₁, hC₁, h1⟩ := exists_norm_sum_sub_foot_le hn hn1 hv hv1 hσ hd hc hA
  obtain ⟨C₂, hC₂, h2⟩ := exists_norm_sum_sub_foot_le hn hn1 hv hv1 hσ hd hc hT
  obtain ⟨C₃, hC₃, h3⟩ := exists_norm_pathDeriv_spread_sub_le hn hn1 hv hv1 hσ hd hc
  have hα (t : ℝ) (y : Y) (w : ℍ[ℝ]) : ∑ j, ⟪unit j, w⟫ •
      alphaMap (v t y) (direction he u y) (unit j) = alphaMap (v t y) (direction he u y) w := by
    conv_rhs => rw [← sum_inner_unit_smul w, map_sum]
    simp only [map_smul]
  simp only [hα] at h1
  refine ⟨C₁ + C₂ + 4 * C₃ + 1, by positivity, fun η hH p => ?_⟩
  set H := spread σ d foot η
  have h4 (q : ℝ × Y) : curveOperator he u P B σ (normalField he u v σ d foot η) q.1 q.2 = _ :=
    curveOperator_clm_apply (A := fun s z => alphaMap (v s z) (direction he u z)) (H := H)
      ((contMDiff_alphaMap hn hv).mdifferentiable (by simp) q)
        (hH.1.mdifferentiable (by simp) q)
  have h5 (k : Fin 4) (w : ℍ[ℝ]) : ‖star (unit k) * w‖ = ‖w‖ := by
    rw [norm_mul, norm_star, norm_unit, one_mul]
  have h6 (q : ℝ × Y) (w : ℍ[ℝ]) : ‖alphaMap (v q.1 q.2) (direction he u q.2) w‖ ≤ ‖w‖ :=
    norm_alphaMap_apply_le (hv1 _ _) (hn1 _) w
  refine ⟨?_, fun hp => ?_⟩
  · rw [h4]
    have h7 := norm_sum_le_of_le Finset.univ fun k _ => (h5 k _).trans_le
      (h6 p (pathDeriv e H p.1 p.2 (unit k)))
    have h8 := (h2 p (H p.1 p.2)).1
    refine (norm_add_le _ _).trans ((add_le_add h8 h7).trans ?_)
    have h9 : 0 ≤ ∑ k, ‖pathDeriv e H p.1 p.2 (unit k)‖ :=
      Finset.sum_nonneg fun k _ => norm_nonneg _
    nlinarith [norm_nonneg (H p.1 p.2)]
  · have hpd : ‖σ p.1 p.2‖ < d := hp.trans (by linarith [hd.pos])
    have hq := hd.eq_zero p hpd
    have h7 : H p.1 p.2 = H (foot p).1 (foot p).2 := by
      refine Eq.trans ?_ (spread_of_eq_zero hd hq).symm
      show spread σ d foot η p.1 p.2 = _
      rw [spread, tubeCutoff_eq_one hd.pos hp.le, one_smul]
    have h8 : ‖∑ j, ⟪unit j, H p.1 p.2⟫ • curveOperator he u P B σ
        (fun s z => alphaMap (v s z) (direction he u z) (unit j)) p.1 p.2 -
          ∑ j, ⟪unit j, H p.1 p.2⟫ • curveOperator he u P B σ
            (fun s z => alphaMap (v s z) (direction he u z) (unit j)) (foot p).1 (foot p).2‖ ≤
              C₂ * ‖σ p.1 p.2‖ * ‖H p.1 p.2‖ := by
      rcases eq_or_ne (H p.1 p.2) 0 with h0 | h0
      · simp [h0]
      · exact (h2 p _).2 hpd (hH.foot_mem hd h0).2.2.2
    have h9 (k : Fin 4) : ‖star (unit k) * alphaMap (v p.1 p.2) (direction he u p.2)
        (pathDeriv e H p.1 p.2 (unit k)) - star (unit k) * alphaMap (v (foot p).1 (foot p).2)
          (direction he u (foot p).2) (pathDeriv e H (foot p).1 (foot p).2 (unit k))‖ ≤
            C₃ * ‖σ p.1 p.2‖ * (∑ j, ‖pathDeriv e H (foot p).1 (foot p).2 (unit j)‖) +
              C₁ * ‖σ p.1 p.2‖ * ‖pathDeriv e H (foot p).1 (foot p).2 (unit k)‖ := by
      rw [← mul_sub, h5, ← sub_add_sub_cancel _ (alphaMap (v p.1 p.2) (direction he u p.2)
        (pathDeriv e H (foot p).1 (foot p).2 (unit k))), ← map_sub]
      refine (norm_add_le _ _).trans (add_le_add ((h6 p _).trans (h3 η hH p hp k)) ?_)
      by_cases h0 : foot p ∈ tsupport fun p : ℝ × Y => H p.1 p.2
      · exact (h1 p _).2 hpd (hH.2.2 h0)
      · rw [pathDeriv_eq_zero (notMem_tsupport_iff_eventuallyEq.1 h0)]
        simp
    have h10 := norm_sum_le_of_le Finset.univ fun k _ => h9 k
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, Finset.sum_sub_distrib] at h10
    rw [h4, h4, ← h7, add_sub_add_comm]
    refine (norm_add_le _ _).trans ((add_le_add h8 h10).trans ?_)
    have h11 : 0 ≤ ∑ k, ‖pathDeriv e H (foot p).1 (foot p).2 (unit k)‖ :=
      Finset.sum_nonneg fun k _ => norm_nonneg _
    generalize ∑ k, ‖pathDeriv e H (foot p).1 (foot p).2 (unit k)‖ = M at h11 ⊢
    have h12 : 0 ≤ (C₂ + 1) * ‖σ p.1 p.2‖ * M := by positivity
    have h13 : 0 ≤ (C₁ + 4 * C₃ + 1) * ‖σ p.1 p.2‖ * ‖H p.1 p.2‖ := by positivity
    push_cast
    linarith

include hn hn1 hv hvl hv1 hσ hd hc

/-- **The normal field at a point of a normal disc** and at its centre. -/
theorem exists_norm_normalField_le : ∃ C, 0 ≤ C ∧ ∀ η w : ℝ → Y → ℍ[ℝ],
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => η p.1 p.2) →
    IsTestField Ω (spread σ d foot η) →
    (∀ t y, σ t y = 0 →
      w t y = curveOperator he u P B σ (normalField he u v σ d foot η) t y) → ∀ t y,
    ‖normalField he u v σ d foot η t y‖ ^ 2 +
        ∑ k, ‖pathDeriv e (normalField he u v σ d foot η) t y (unit k)‖ ^ 2 ≤
      C * spread σ d foot (curveJet e σ d foot η) t y ∧
    ‖curveOperator he u P B σ (normalField he u v σ d foot η) t y - spread σ d foot w t y‖ ^ 2 ≤
      C * ‖σ t y‖ ^ 2 * spread σ d foot (curveJet e σ d foot η) t y := by
  obtain ⟨K, hK⟩ := hσ.exists_fieldBounds hn hn1 hv hvl
  obtain ⟨C₁, hC₁, h1⟩ := exists_norm_spread_le hd hσ.contMDiff hK.norm_deriv_le
  obtain ⟨C₂, hC₂, h2⟩ := exists_norm_curveOperator_sub_le hn hn1 hv hvl hv1 hσ hd hc
  obtain ⟨C₃, hC₃, h3⟩ := exists_norm_pathDeriv_normalField_le (σ := σ) (d := d) (foot := foot) hn
    hn1 hv hvl hv1
  have hdp := hd.pos
  refine ⟨C₃ * C₁ + 16 * C₂ ^ 2 * (C₁ + 1) * (1 + 9 / d ^ 2), by positivity,
    fun η w hη hH hw t y => ?_⟩
  set N := normalField he u v σ d foot η
  set H := spread σ d foot η
  have hχ := tubeCutoff_mem_Icc (σ := σ) (a := d) (t := t) (y := y)
  -- the values of the linearised equation
  have h4 (x : ℝ) (f : Fin 4 → ℝ) : (x + ∑ k, f k) ^ 2 ≤ 8 * (x ^ 2 + ∑ k, f k ^ 2) := by
    have h5 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f)
    rw [Finset.card_univ, Fintype.card_fin] at h5
    push_cast at h5
    linarith [_root_.add_sq_le (a := x) (b := ∑ k, f k), sq_nonneg x]
  have h5 (p : ℝ × Y) : ‖curveOperator he u P B σ N p.1 p.2‖ ^ 2 ≤
      8 * C₂ ^ 2 * (‖H p.1 p.2‖ ^ 2 + ∑ k, ‖pathDeriv e H p.1 p.2 (unit k)‖ ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (h2 η hH p).1 2).trans ?_
    rw [mul_pow]
    linarith [mul_le_mul_of_nonneg_left (h4 ‖H p.1 p.2‖ fun k => ‖pathDeriv e H p.1 p.2 (unit k)‖)
      (sq_nonneg C₂)]
  have h6 := h1 η hη t y
  have hJ0 : 0 ≤ spread σ d foot (curveJet e σ d foot η) t y :=
    mul_nonneg hχ.1 (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun k _ => sq_nonneg _))
  set J := spread σ d foot (curveJet e σ d foot η) t y
  have hC : 0 ≤ 16 * C₂ ^ 2 * (C₁ + 1) := by positivity
  have hC' : 0 ≤ 9 / d ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · have h7 := (h3 η hH.1 (t, y)).trans (mul_le_mul_of_nonneg_left h6 hC₃)
    have h8 : 0 ≤ 16 * C₂ ^ 2 * (C₁ + 1) * (1 + 9 / d ^ 2) * J := by positivity
    linarith
  have hX : 0 ≤ C₃ * C₁ * ‖σ t y‖ ^ 2 * J := by positivity
  rcases lt_or_ge ‖σ t y‖ (d / 3) with hp | hp
  · have hq := hd.eq_zero (t, y) (hp.trans (by linarith))
    have h7 : spread σ d foot w t y =
        curveOperator he u P B σ N (foot (t, y)).1 (foot (t, y)).2 := by
      rw [spread, tubeCutoff_eq_one hdp hp.le, one_smul, hw _ _ hq]
    have h8 : J = ‖H t y‖ ^ 2 +
        ∑ k, ‖pathDeriv e H (foot (t, y)).1 (foot (t, y)).2 (unit k)‖ ^ 2 := by
      show spread σ d foot (curveJet e σ d foot η) t y = ‖spread σ d foot η t y‖ ^ 2 + _
      rw [spread, spread, tubeCutoff_eq_one hdp hp.le, one_smul, one_smul]
      rfl
    rw [h7]
    refine (pow_le_pow_left₀ (norm_nonneg _) ((h2 η hH (t, y)).2 hp) 2).trans ?_
    have h9 := mul_le_mul_of_nonneg_left (h4 ‖H t y‖ fun k =>
      ‖pathDeriv e H (foot (t, y)).1 (foot (t, y)).2 (unit k)‖) (sq_nonneg (C₂ * ‖σ t y‖))
    rw [← h8] at h9
    rw [mul_pow]
    refine h9.trans ?_
    have h10 : 0 ≤ C₂ ^ 2 * ‖σ t y‖ ^ 2 * J := by positivity
    have h11 : 0 ≤ C₂ ^ 2 * C₁ * ‖σ t y‖ ^ 2 * J := by positivity
    have h12 : 0 ≤ 16 * C₂ ^ 2 * (C₁ + 1) * (9 / d ^ 2) * ‖σ t y‖ ^ 2 * J := by positivity
    linarith [mul_pow C₂ ‖σ t y‖ 2]
  · have h7 : ‖spread σ d foot w t y‖ ^ 2 ≤ 8 * C₂ ^ 2 * J := by
      rcases lt_or_ge ‖σ t y‖ d with hpd | hpd
      · have hq := hd.eq_zero (t, y) hpd
        have h8 := h5 (foot (t, y))
        rw [← hw _ _ hq, show H (foot (t, y)).1 (foot (t, y)).2 = _ from
          spread_of_eq_zero hd hq] at h8
        rw [spread, norm_smul, mul_pow, Real.norm_of_nonneg hχ.1]
        refine (mul_le_mul (pow_le_of_le_one hχ.1 hχ.2 two_ne_zero) h8 (sq_nonneg _)
          hχ.1).trans_eq ?_
        show _ = 8 * C₂ ^ 2 * (tubeCutoff σ d t y • curveJet e σ d foot η (foot (t, y)).1
          (foot (t, y)).2)
        rw [smul_eq_mul, curveJet]
        ring
      · rw [spread, tubeCutoff_eq_zero hdp (by linarith), zero_smul, norm_zero,
          zero_pow two_ne_zero]
        positivity
    have h8 : 1 ≤ 9 / d ^ 2 * ‖σ t y‖ ^ 2 := by
      rw [div_mul_eq_mul_div, one_le_div (by positivity)]
      nlinarith
    have h9 := (h5 (t, y)).trans (mul_le_mul_of_nonneg_left h6 (by positivity))
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans (_root_.add_sq_le.trans ?_)
    have h10 : 0 ≤ 16 * C₂ ^ 2 * (C₁ + 1) * ‖σ t y‖ ^ 2 * J := by positivity
    have h11 := mul_le_mul_of_nonneg_left h8 (mul_nonneg hC hJ0)
    linarith

end SeibergWitten.VortexSurface
