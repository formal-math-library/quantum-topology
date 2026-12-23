/-
Gauge fixing in the supremum norm near fields with vortices.
-/
import Canon.Lemmas.Manifold.FrameHodge.Potential
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.SmallGauge
import Canon.Lemmas.SeibergWitten.VortexLine.CoreMaximum

/-!
# Gauge fixing in the supremum norm

Let the spinor of a field `w'` be of size `ρ` off the orbits.  A field `w` that is close to `w'` in
the supremum norm has gauge transforms `exp (i l) w` whose difference from `w'` is almost orthogonal
to the gauge orbit of `w'`, with small `l`.  They are the steps of Newton's method: the equation for
a step is a Laplacian with a potential, so the maximum principle bounds the step.

## Main results

* `SeibergWitten.VortexLine.exists_orbitAdjoint_gaugeField_le`: the gauge transformations.
-/

open Complex Manifold MonopoleFloer FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexLine

/-- The error of a step of Newton's method at a point. -/
theorem abs_newton_le {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) {s t : ℝ}
    (hs : |s| ≤ 1) (ht : |t| ≤ 1) (a b : ℍ[ℝ]) :
    |‖a‖ ^ 2 * s + ⟪spinorSMul n I a,
      spinorSMul n (exp ((t - s : ℝ) * I)) b - spinorSMul n (exp (t * I)) b⟫| ≤
        |s| * ‖a‖ * (‖b - a‖ + 2 * |t| * ‖b‖ + 2 * |s| * ‖b‖) := by
  set c := spinorSMul n (exp (t * I)) b
  have hc : ‖c‖ = ‖b‖ := norm_spinorSMul hn (norm_exp_ofReal_mul_I t) b
  have h1 : spinorSMul n (exp ((t - s : ℝ) * I)) b =
      Real.cos s • c - Real.sin s • spinorSMul n I c := by
    have h := spinorSMul_exp n (-s) c
    rw [Real.cos_neg, Real.sin_neg, neg_smul, ← sub_eq_add_neg, spinorSMul_spinorSMul hn,
      ← Complex.exp_add] at h
    rw [← h]
    congr 2
    push_cast
    ring
  have h2 : ‖c - b‖ ≤ 2 * |t| * ‖b‖ := by
    have h : c - b = (Real.cos t - 1) • b + Real.sin t • spinorSMul n I b := by
      rw [show c = _ from spinorSMul_exp n t b]
      module
    rw [h]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_spinorSMul hn norm_I, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg b)
    have h3 := abs_cos_sub_one_le t
    have h4 := Real.abs_sin_le_abs (x := t)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [abs_nonneg t]
  have h3 : ‖a‖ ^ 2 * s + ⟪spinorSMul n I a, spinorSMul n (exp ((t - s : ℝ) * I)) b - c⟫ =
      s * ⟪a, a - c⟫ - (Real.sin s - s) * ⟪a, c⟫ + (Real.cos s - 1) * ⟪spinorSMul n I a, c⟫ := by
    rw [h1]
    simp only [inner_sub_right, real_inner_smul_right, inner_spinorSMul hn norm_I,
      real_inner_self_eq_norm_sq]
    ring
  have h4 := abs_real_inner_le_norm a (a - c)
  have h5 := abs_real_inner_le_norm a c
  have h6 := abs_real_inner_le_norm (spinorSMul n I a) c
  rw [norm_spinorSMul hn norm_I] at h6
  have h7 : ‖a - c‖ ≤ ‖b - a‖ + 2 * |t| * ‖b‖ := by
    have h := norm_sub_le_norm_sub_add_norm_sub a b c
    rw [norm_sub_rev a b, norm_sub_rev b c] at h
    linarith
  rw [h3]
  calc _ ≤ |s| * (‖a‖ * ‖a - c‖) + |s| * |s| * (‖a‖ * ‖c‖) + |s| * |s| * (‖a‖ * ‖c‖) := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_) <;>
          rw [abs_mul]
        · gcongr
        · gcongr
          exact abs_sin_sub_le hs
        · gcongr
          exact abs_cos_sub_one_le s
    _ ≤ |s| * (‖a‖ * (‖b - a‖ + 2 * |t| * ‖b‖)) + |s| * |s| * (‖a‖ * ‖c‖) +
        |s| * |s| * (‖a‖ * ‖c‖) := by gcongr
    _ = _ := by
      rw [hc]
      ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {w w' : MonopoleFloer.Field Y} {l χ : Y → ℝ}

/-- The distance from the orthogonal complement of the gauge orbit after a step. -/
private theorem orbitAdjoint_orbitPath_sub (hw : IsSmoothField w) (hw' : IsSmoothField w')
    (hl : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ l) (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ) (y : Y) :
    orbitAdjoint he u w' (orbitPath he u w (fun y => l y - χ y) 1 - w') y =
      orbitAdjoint he u w' (orbitPath he u w l 1 - w') y -
        FrameHodge.codifferential he (fun k => frameDeriv e k χ) y +
          ⟪spinorSMul (direction he u y) I (w'.2 y),
            (orbitPath he u w (fun y => l y - χ y) 1).2 y - (orbitPath he u w l 1).2 y⟫ := by
  have hd {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (k : Fin 3) :=
    contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k) hf
  have h1 (k : Fin 3) (z : Y) : frameDeriv e k (fun y => l y - χ y) z =
      frameDeriv e k l z - frameDeriv e k χ z :=
    congrArg (fun L : TangentSpace (𝓡 3) z →L[ℝ] ℝ => L (e k z))
      ((hl.mdifferentiableAt (x := z) (by simp)).hasMFDerivAt.sub
        (hχ.mdifferentiableAt (x := z) (by simp)).hasMFDerivAt).mfderiv
  have h2 (k : Fin 3) (z : Y) : (orbitPath he u w (fun y => l y - χ y) 1 - w').1 z k =
      (orbitPath he u w l 1 - w').1 z k + 2 * frameDeriv e k χ z := by
    simp only [orbitPath, Prod.fst_sub, Pi.sub_apply, h1]
    ring
  have h3 (k : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z => (orbitPath he u w l 1 - w').1 z k :=
    ((contMDiff_pi_space.1 hw.1 k).sub (contMDiff_const.mul (contMDiff_const.mul (hd hl k)))).sub
      (contMDiff_pi_space.1 hw'.1 k)
  have h4 (k : Fin 3) : frameDeriv e k
      (fun z => (orbitPath he u w l 1 - w').1 z k + 2 * frameDeriv e k χ z) y =
        frameDeriv e k (fun z => (orbitPath he u w l 1 - w').1 z k) y +
          2 * frameDeriv e k (frameDeriv e k χ) y :=
    (frameDeriv_fun_add e k ((h3 k).mdifferentiableAt (by simp))
      ((contMDiff_const.mul (hd hχ k)).mdifferentiableAt (by simp))).trans (congrArg (_ + ·)
        (frameDeriv_clm_apply e k ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
          ((hd hχ k).mdifferentiableAt (by simp))))
  simp only [orbitAdjoint, h2, h4, FrameHodge.codifferential, Fin.sum_univ_three, Prod.snd_sub,
    Pi.sub_apply, inner_sub_right]
  ring

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] {ι : Type*} [Finite ι]
  {T : ι → LinearTube e}

/-- **Gauge fixing in the supremum norm.**  A field close to `w'` has gauge transforms whose
difference from `w'` is almost orthogonal to the gauge orbit of `w'`. -/
theorem exists_orbitAdjoint_gaugeField_le
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hu0 : ∀ y, u y ≠ 0)
    {R c K : ℝ} (hR : 0 < R) (hc : 0 < c) :
    ∃ C ε₀ ρ₀ : ℝ, 0 < ε₀ ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ w w' : MonopoleFloer.Field Y, IsSmoothField w →
      IsSmoothField w' → (∀ y, ‖w.2 y‖ ≤ K * ρ ∧ ‖w'.2 y‖ ≤ K * ρ) →
      (∀ y, (∀ i, y ∉ (T i).image (R / ρ)) → c * ρ ≤ ‖w'.2 y‖) → ∀ ε, ε ≤ ε₀ →
      (∀ y, ‖w.2 y - w'.2 y‖ ≤ ε * ρ ∧ |orbitAdjoint he u w' (w - w') y| ≤ ε * ρ ^ 2) →
      ∀ η, 0 < η → ∃ l : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ l ∧ ∀ y, |l y| ≤ C * ε ∧
        |orbitAdjoint he u w' (gaugeField he u (fun y => exp (I * l y)) w - w') y| ≤ η := by
  obtain ⟨C, ρ₀, hC, h⟩ := exists_abs_le_of_codifferential he hd hR (pow_pos hc 2)
  set A := 1 + |K| * (1 + 6 * C * |K|) with hA
  refine ⟨2 * C, 1 / (2 * C * A), max ρ₀ 1, by positivity,
    fun ρ hρ w w' hw hw' hK hcw ε hε hwε η hη => ?_⟩
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y₀⟩⟩
  · exact ⟨fun _ => 0, contMDiff_const, fun y => isEmptyElim y⟩
  have hρ0 : 0 < ρ := one_pos.trans_le ((le_max_right _ _).trans hρ)
  have hε0 : 0 ≤ ε := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hwε y₀).1) hρ0
  have hρ1 : ρ₀ ≤ ρ := (le_max_left _ _).trans hρ
  have hA1 : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  have hεA : 2 * C * ε * A ≤ 1 :=
    le_of_eq_of_le (by ring) ((le_div_iff₀ (by positivity)).1 hε)
  have hεC : 2 * C * ε ≤ 1 := (le_mul_of_one_le_right (by positivity) hA1).trans hεA
  have hP (f : Y → ℝ) (y) : (orbitPath he u w f 1).2 y =
      spinorSMul (direction he u y) (exp (f y * I)) (w.2 y) := by
    simp [spinorSMul_exp, orbitPath]
  have hm0 (y) : 0 ≤ ‖w'.2 y‖ ^ 2 := by positivity
  have hm (y) (hy : ∀ i, y ∉ (T i).image (R / ρ)) : c ^ 2 * ρ ^ 2 ≤ ‖w'.2 y‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (hcw y hy) 2
  have key (n : ℕ) : ∃ l : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ l ∧ ∀ y,
      |l y| ≤ 2 * C * ε * (1 - (1 / 2) ^ n) ∧
        |orbitAdjoint he u w' (orbitPath he u w l 1 - w') y| ≤ ε * (1 / 2) ^ n * ρ ^ 2 := by
    induction n with
    | zero =>
      have h0 : orbitPath he u w (fun _ => 0) 1 = w :=
        Prod.ext (funext fun y => funext fun k => by simp [orbitPath, frameDeriv_fun_const])
          (funext fun y => by simp [orbitPath])
      exact ⟨fun _ => 0, contMDiff_const, fun y => ⟨by simp, by simpa [h0] using (hwε y).2⟩⟩
    | succ n ih =>
      obtain ⟨l, hl, hlb⟩ := ih
      set q : ℝ := (1 / 2) ^ n with hq
      have hq0 : 0 ≤ q := by positivity
      have hq1 : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hV : IsSmoothField (orbitPath he u w l 1 - w') := by
        have h1 := isSmoothField_gaugeField hn (exp_mem_gaugeGroup hl 1) hw
        rw [gaugeField_exp hl] at h1
        exact ⟨h1.1.sub hw'.1, h1.2.sub hw'.2⟩
      obtain ⟨χ, hχ, hχe⟩ := FrameHodge.exists_codifferential_add_mul_eq he
        (m := fun y => ‖w'.2 y‖ ^ 2) ((contDiff_norm_sq ℝ).comp_contMDiff hw'.2)
        (isSmoothExtended_pairHessian (he := he) hn isSmoothMap_zero hw' (w := (0, _))
          ⟨contMDiff_const, hV⟩).1 fun f hf hf0 y => by
            have h1 := h ρ hρ1 _ f 0 hm0 hm hf (fun y => by simp [hf0]) y
            rw [mul_zero] at h1
            exact abs_nonpos_iff.1 (nonpos_of_mul_nonpos_left h1 (by positivity))
      have hχb (y) : |χ y| ≤ C * ε * q := by
        refine le_of_mul_le_mul_right ((h ρ hρ1 _ χ (ε * q * ρ ^ 2) hm0 hm hχ (fun y => ?_)
          y).trans_eq ?_) (by positivity : 0 < ρ ^ 2)
        · rw [hχe]
          exact (hlb y).2
        · ring
      refine ⟨fun y => l y - χ y, hl.sub hχ, fun y => ⟨?_, ?_⟩⟩
      · refine (abs_sub _ _).trans ((add_le_add (hlb y).1 (hχb y)).trans_eq ?_)
        rw [pow_succ]
        ring
      · have hCq : C * ε * q ≤ C * ε := mul_le_of_le_one_right (by positivity) hq1
        have hlC : |l y| ≤ 2 * C * ε := (hlb y).1.trans
          (mul_le_of_le_one_right (by positivity) (by linarith))
        have h1 := abs_newton_le (direction_sq_add_sq_add_sq he u (hu0 y))
          (((hχb y).trans hCq).trans (by linarith)) (hlC.trans (by linarith)) (w'.2 y) (w.2 y)
        have h2 : _ = orbitAdjoint he u w' (orbitPath he u w l 1 - w') y := hχe y
        rw [orbitAdjoint_orbitPath_sub hw hw' hl hχ, hP, hP, ← h2, add_sub_cancel_left]
        refine h1.trans ?_
        have hKρ : K * ρ ≤ |K| * ρ := by gcongr; exact le_abs_self K
        have h3 := (hK y).1.trans hKρ
        have h4 := (hK y).2.trans hKρ
        calc _ ≤ C * ε * q * (|K| * ρ) *
              (ε * ρ + 2 * (2 * C * ε) * (|K| * ρ) + 2 * (C * ε) * (|K| * ρ)) := by
              gcongr
              exacts [hχb y, (hwε y).1, (hχb y).trans hCq]
          _ = ε * q * ρ ^ 2 / 2 * (2 * C * ε * (A - 1)) := by
              rw [hA]
              ring
          _ ≤ ε * q * ρ ^ 2 / 2 * 1 := by
              gcongr
              linarith [show 0 ≤ C * ε by positivity]
          _ = _ := by
              rw [pow_succ]
              ring
  obtain ⟨n, hnη⟩ := exists_pow_lt_of_lt_one (show 0 < η / (ε * ρ ^ 2 + 1) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨l, hl, hlb⟩ := key n
  refine ⟨l, hl, fun y => ⟨(hlb y).1.trans (mul_le_of_le_one_right (by positivity)
    (sub_le_self _ (by positivity))), ?_⟩⟩
  have h1 : gaugeField he u (fun y => exp (I * l y)) w = orbitPath he u w l 1 := by
    rw [← gaugeField_exp hl]
    simp only [one_mul, mul_comm I]
  rw [h1]
  refine (hlb y).2.trans ?_
  rw [lt_div_iff₀ (by positivity)] at hnη
  nlinarith [show (0 : ℝ) < (1 / 2) ^ n by positivity]

end SeibergWitten.VortexLine
