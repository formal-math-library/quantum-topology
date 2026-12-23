/-
Bounds for orthonormal frames near a given frame.
-/
import Canon.Lemmas.Manifold.FrameComparison.Divergence
import Canon.Lemmas.Manifold.FrameComparison.StructureFunction
import Canon.Lemmas.Manifold.FrameHodge.SmallDivergence
import Canon.Lemmas.Manifold.FrameVolumeFinite
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac
import Canon.Lemmas.SeibergWitten.LargeField.FrameBounds

/-!
# Changed frames

The bounds that we need for an orthonormal frame and its unit field follow from bounds for their
components in a fixed frame, and for the derivatives of these.  The second derivatives need only
have a bounded square integral.

## Main results

* `SeibergWitten.LargeField.exists_hasFrameBounds`: the bounds.
-/

open Manifold MeasureTheory Set
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.LargeField

/-- The values, the first derivatives and the structure functions. -/
private abbrev Jet : Type :=
  ((Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)) × (Fin 3 → (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)) ×
    (Fin 3 → Fin 3 → Fin 3 → ℝ)

/-- Vectors that are given by their scalar products. -/
private theorem mul_cross_eq {P : Fin 3 → Fin 3 → ℝ} {c q : Fin 3 → ℝ}
    (h : ∀ n, ∑ m, c m * P m n = q n) (m : Fin 3) :
    (P 0 ⬝ᵥ (P 1 ⨯₃ P 2)) * c m = q ⬝ᵥ (P (m + 1) ⨯₃ P (m + 2)) := by
  rw [← funext h]
  simp only [Fin.sum_univ_three, cross_apply, Matrix.vec3_dotProduct, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd, zero_add] <;>
    ring

/-- The determinant of a matrix from its rows. -/
theorem triple_product_matrix (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (fun j => A 0 j) ⬝ᵥ ((fun j => A 1 j) ⨯₃ fun j => A 2 j) = A.det := by
  rw [triple_product_eq_det]
  congr 1
  ext i j
  fin_cases i <;> rfl

/-- The derivatives of first order of a unit field and of a changed frame: the structure functions
and the derivatives of the field. -/
private def firstOrder (q : Jet) :
    (Fin 3 → Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) :=
  (fun i j m => (q.1.2 0 ⬝ᵥ (q.1.2 1 ⨯₃ q.1.2 2))⁻¹ *
    ((fun n => (∑ k, ∑ l, q.1.2 i k * q.1.2 j l * q.2.2 k l n) +
      (∑ k, q.1.2 i k * (q.2.1 k).2 j n) - ∑ k, q.1.2 j k * (q.2.1 k).2 i n) ⬝ᵥ
        (q.1.2 (m + 1) ⨯₃ q.1.2 (m + 2))), fun i k => ∑ l, q.1.2 i l * (q.2.1 l).1 k)

private theorem contDiffAt_firstOrder {q : Jet}
    (hq : q.1.2 0 ⬝ᵥ (q.1.2 1 ⨯₃ q.1.2 2) ≠ 0) : ContDiffAt ℝ ∞ firstOrder q := by
  have h1 : ContDiffAt ℝ ∞ (fun q : Jet =>
        (q.1.2 0 ⬝ᵥ (q.1.2 1 ⨯₃ q.1.2 2))⁻¹) q := by
    refine ContDiffAt.inv ?_ hq
    simp only [cross_apply, Matrix.vec3_dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    fun_prop
  refine ContDiffAt.prodMk (contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j =>
    contDiffAt_pi.2 fun m => h1.mul ?_) ?_
  · simp only [cross_apply, Matrix.vec3_dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    fun_prop
  · fun_prop

/-- A smooth map and its derivative are bounded on a compact set. -/
theorem _root_.IsCompact.exists_bound_of_contDiffAt {W V : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Set W} (hS : IsCompact S)
    {G : W → V} (hG : ∀ q ∈ S, ContDiffAt ℝ ∞ G q) :
    ∃ C, 0 ≤ C ∧ ∀ q ∈ S, ‖G q‖ ≤ C ∧ ‖fderiv ℝ G q‖ ≤ C := by
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn (f := fun q => (G q, fderiv ℝ G q))
    fun q hq => ((hG q hq).continuousAt.prodMk
      ((hG q hq).fderiv_right (m := ∞) le_rfl).continuousAt).continuousWithinAt
  exact ⟨|C|, abs_nonneg C, fun q hq => norm_prod_le_iff.1 ((hC q hq).trans (le_abs_self C))⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e e' : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- The structure functions of another frame and the derivatives of a field along it. -/
private theorem firstOrder_eq (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ) {v : Y → Fin 3 → ℝ}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (y : Y)
    (h0 : (frameMatrix he e' y).det ≠ 0) :
    let f (y : Y) : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) := (v y, fun i j => frameMatrix he e' y i j)
    firstOrder (f y, fun k => frameDeriv e k f y, fun i j k => structureFunction he i j k y) =
      (fun i j k => structureFunction he' i j k y,
        fun i k => frameDeriv e' i (fun z => v z k) y) := by
  intro f
  have hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)) f y :=
    ((hv.prodMk_space (contMDiff_pi_space.2 fun i => contMDiff_pi_space.2 fun j =>
      contMDiff_frameMatrix he he' i j)) y).mdifferentiableAt (by simp)
  have h1 (k i j : Fin 3) : frameDeriv e k (fun y => frameMatrix he e' y i j) y =
      (frameDeriv e k f y).2 i j :=
    frameDeriv_clm_apply e k ((ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.proj
      (φ := fun _ => Fin 3 → ℝ) i).comp (ContinuousLinearMap.snd ℝ _ _))) hf
  have h2 (k i : Fin 3) : frameDeriv e k (fun y => v y i) y = (frameDeriv e k f y).1 i :=
    frameDeriv_clm_apply e k ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)) hf
  have hD : (f y).2 0 ⬝ᵥ ((f y).2 1 ⨯₃ (f y).2 2) ≠ 0 := by
    rwa [triple_product_matrix]
  refine Prod.ext (funext fun i => funext fun j => funext fun m => ?_)
    (funext fun i => funext fun k => ?_)
  · have h3 := mul_cross_eq (P := (f y).2) (c := fun m => structureFunction he' i j m y)
      (fun n => sum_structureFunction_mul_frameMatrix he he' i j n y) m
    refine (eq_inv_mul_iff_mul_eq₀ hD).2 (h3.trans ?_) |>.symm
    simp only [frameDeriv_eq_sum_frameMatrix_smul he e', h1, smul_eq_mul]
    rfl
  · simp only [frameDeriv_eq_sum_frameMatrix_smul he e', h2, smul_eq_mul]
    rfl

variable [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **Bounds for changed frames.** -/
theorem exists_hasFrameBounds
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {n : Y → Fin 3 → ℝ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn0 : ∀ y, n y ≠ 0) (K₀ : ℝ) :
    ∃ K, ∀ (e' : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)
      (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ) (v : Y → Fin 3 → ℝ)
      (ρ : Y → ℝ), IsStableField he' v → Integrable (fun y => ρ y ^ 2) (frameVolume e) →
      ∫ y, ρ y ^ 2 ∂frameVolume e ≤ K₀ →
      (let f (y : Y) : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) :=
          (v y, fun i j => frameMatrix he e' y i j)
        ∀ y, 1 ≤ ρ y ∧ 1 / 2 ≤ (frameMatrix he e' y).det ∧ ‖f y‖ ≤ K₀ ∧ ∀ k,
          ‖frameDeriv e k f y‖ ≤ K₀ ∧ ∀ l, ‖frameDeriv e l (frameDeriv e k f) y‖ ≤ K₀ * ρ y) →
      HasFrameBounds he' (fun y => ∑ k, n y k • e' k y) v K := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hes (k : Fin 3) : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    fun x => (⟨x, e k x⟩ : TangentBundle (𝓡 3) Y) := contMDiffOn_univ.1 (he.contMDiffOn k)
  let c (y : Y) (i j k : Fin 3) : ℝ := structureFunction he i j k y
  have hc : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → Fin 3 → Fin 3 → ℝ) ∞ c :=
    contMDiff_pi_space.2 fun i => contMDiff_pi_space.2 fun j => contMDiff_pi_space.2 fun k =>
      contMDiff_structureFunction he i j k
  let N (y : Y) : Fin 3 → ℝ := (√(n y ⬝ᵥ n y))⁻¹ • n y
  have hnn (y : Y) : 0 < n y ⬝ᵥ n y := by
    simpa using Matrix.dotProduct_star_self_pos_iff.2 (hn0 y)
  have hN : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ N := fun y => by
    have h1 : ContDiff ℝ ∞ fun w : Fin 3 → ℝ => w ⬝ᵥ w := by
      simp only [dotProduct]
      fun_prop
    exact (((h1.contDiffAt.sqrt (hnn y).ne').inv
      (Real.sqrt_pos.2 (hnn y)).ne').smul contDiffAt_id).contMDiffAt.comp y (hn y)
  obtain ⟨Kc, hKc⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := fun y => (c y, fun l => (frameDeriv e l c y, frameDeriv e l N y)))
    (hc.continuous.prodMk (continuous_pi fun l =>
      (contMDiff_frameDeriv (hes l) hc).continuous.prodMk
        (contMDiff_frameDeriv (hes l) hN).continuous)).continuousOn
  obtain ⟨R, hR1, hRK, hRc⟩ : ∃ R, 1 ≤ R ∧ K₀ ≤ R ∧ Kc ≤ R :=
    ⟨max 1 (max K₀ Kc), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  replace hKc (y : Y) : ‖c y‖ ≤ R ∧ ∀ l, ‖frameDeriv e l c y‖ ≤ R ∧ ‖frameDeriv e l N y‖ ≤ R := by
    have h1 := norm_prod_le_iff.1 ((hKc y (mem_univ y)).trans hRc)
    exact ⟨h1.1, fun l => norm_prod_le_iff.1 ((norm_le_pi_norm _ l).trans h1.2)⟩
  have hS : IsCompact (Metric.closedBall (0 : Jet) R ∩
        {q | 1 / 2 ≤ q.1.2 0 ⬝ᵥ (q.1.2 1 ⨯₃ q.1.2 2)}) := by
    refine (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const ?_)
    simp only [cross_apply, Matrix.vec3_dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    fun_prop
  obtain ⟨C, hC0, hC⟩ := hS.exists_bound_of_contDiffAt (G := firstOrder) fun q hq =>
    contDiffAt_firstOrder ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hq.2).ne'
  refine ⟨C + 3 * R ^ 2 + 2 * (frameVolume e).real univ + 2 * (3 * C * R ^ 2) ^ 2 * R,
    fun e' he' v ρ hv hρ hρK hf => ?_⟩
  let f (y : Y) : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) := (v y, fun i j => frameMatrix he e' y i j)
  replace hf (y : Y) : 1 ≤ ρ y ∧ 1 / 2 ≤ (frameMatrix he e' y).det ∧ ‖f y‖ ≤ K₀ ∧ ∀ k,
    ‖frameDeriv e k f y‖ ≤ K₀ ∧ ∀ l, ‖frameDeriv e l (frameDeriv e k f) y‖ ≤ K₀ * ρ y := hf y
  let J (y : Y) : Jet :=
    (f y, fun k => frameDeriv e k f y, c y)
  have hfs : ContMDiff (𝓡 3) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)) ∞ f :=
    hv.smooth.prodMk_space (contMDiff_pi_space.2 fun i => contMDiff_pi_space.2 fun j =>
      contMDiff_frameMatrix he he' i j)
  have hJ : ContMDiff (𝓡 3) 𝓘(ℝ, Jet) ∞ J :=
    hfs.prodMk_space ((contMDiff_pi_space.2 fun k => contMDiff_frameDeriv (hes k) hfs).prodMk_space
      hc)
  have hjS (y : Y) : ‖firstOrder (J y)‖ ≤ C ∧ ‖fderiv ℝ firstOrder (J y)‖ ≤ C := by
    refine hC (J y) ⟨mem_closedBall_zero_iff.2 ?_, (hf y).2.1.trans_eq
      (triple_product_matrix _).symm⟩
    refine norm_prod_le_iff.2 ⟨(hf y).2.2.1.trans hRK, norm_prod_le_iff.2 ⟨?_, (hKc y).1⟩⟩
    exact (pi_norm_le_iff_of_nonneg (by linarith)).2 fun k => ((hf y).2.2.2 k).1.trans hRK
  have hjd (y : Y) (l : Fin 3) : ‖frameDeriv e l J y‖ ≤ R * ρ y := by
    have h0 := (hJ y).mdifferentiableAt (by simp)
    have h1 : (frameDeriv e l J y).1 = frameDeriv e l f y :=
      (frameDeriv_clm_apply e l (ContinuousLinearMap.fst ℝ _ _) h0).symm
    have h2 (k : Fin 3) : (frameDeriv e l J y).2.1 k = frameDeriv e l (frameDeriv e k f) y :=
      (frameDeriv_clm_apply e l ((ContinuousLinearMap.proj k).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))) h0).symm
    have h3 : (frameDeriv e l J y).2.2 = frameDeriv e l c y :=
      (frameDeriv_clm_apply e l (W := Fin 3 → Fin 3 → Fin 3 → ℝ)
        ((ContinuousLinearMap.snd ℝ (Fin 3 → (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)) _).comp
          (ContinuousLinearMap.snd ℝ ((Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)) _)) h0).symm
    have hR : R ≤ R * ρ y := le_mul_of_one_le_right (by linarith) (hf y).1
    have hK : K₀ * ρ y ≤ R * ρ y :=
      mul_le_mul_of_nonneg_right hRK (zero_le_one.trans (hf y).1)
    refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg
      (by linarith)).2 fun k => ?_, ?_⟩⟩
    · rw [h1]
      exact (((hf y).2.2.2 l).1.trans hRK).trans hR
    · rw [h2]
      exact (((hf y).2.2.2 k).2 l).trans hK
    · rw [h3]
      exact ((hKc y).2 l).1.trans hR
  have hj0 (y : Y) : (J y).1.2 0 ⬝ᵥ ((J y).1.2 1 ⨯₃ (J y).1.2 2) ≠ 0 := by
    rw [triple_product_matrix]
    exact ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hf y).2.1).ne'
  have hQ (y : Y) : firstOrder (J y) = (fun i j k => structureFunction he' i j k y,
      fun i k => frameDeriv e' i (fun z => v z k) y) :=
    firstOrder_eq he he' hv.smooth y ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hf y).2.1).ne'
  have hQs : ContMDiff (𝓡 3) 𝓘(ℝ, (Fin 3 → Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)) ∞
      fun y => firstOrder (J y) := fun y =>
    (contDiffAt_firstOrder (hj0 y)).contMDiffAt.comp y (hJ y)
  have hQd (y : Y) (l : Fin 3) :
      ‖frameDeriv e l (fun y => firstOrder (J y)) y‖ ≤ C * (R * ρ y) := by
    rw [FrameHodge.frameDeriv_comp_fderiv ((hJ y).mdifferentiableAt (by simp))
      ((contDiffAt_firstOrder (hj0 y)).differentiableAt (by simp))]
    exact ((fderiv ℝ firstOrder (J y)).le_opNorm _).trans
      (mul_le_mul (hjS y).2 (hjd y l) (norm_nonneg _) hC0)
  have hP (y : Y) (i k : Fin 3) : |frameMatrix he e' y i k| ≤ R :=
    ((norm_le_pi_norm ((f y).2 i) k).trans ((norm_le_pi_norm (f y).2 i).trans
      (norm_snd_le (f y)))).trans ((hf y).2.2.1.trans hRK)
  have hd {F : Y → ℝ} {B : ℝ} {y : Y} (hB : ∀ l, |frameDeriv e l F y| ≤ B) (i : Fin 3) :
      |frameDeriv e' i F y| ≤ 3 * (R * B) := by
    rw [frameDeriv_eq_sum_frameMatrix_smul he e']
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (R * B)
      fun l _ => ?_).trans_eq (by simp))
    rw [smul_eq_mul, abs_mul]
    exact mul_le_mul (hP y i l) (hB l) (abs_nonneg _) (by linarith)
  have hr (y : Y) : 0 < frameRatio he e' y ∧ frameRatio he e' y ≤ 2 :=
    ⟨frameRatio_pos he he' y, inv_le_of_inv_le₀ two_pos
      ((hf y).2.1.trans' (by norm_num) |>.trans (le_abs_self _))⟩
  have hi {F : Y → ℝ} (hF : ∀ y l, |frameDeriv e l F y| ≤ C * (R * ρ y)) (i : Fin 3) :
      ∫ y, frameDeriv e' i F y ^ 2 ∂frameVolume e' ≤ 2 * (3 * C * R ^ 2) ^ 2 * R := by
    rw [integral_frameVolume_eq_integral_frameRatio_smul he he']
    calc _ ≤ ∫ y, 2 * (3 * C * R ^ 2) ^ 2 * ρ y ^ 2 ∂frameVolume e :=
          integral_mono_of_nonneg (.of_forall fun y => mul_nonneg (hr y).1.le (sq_nonneg _))
            (hρ.const_mul _) (.of_forall fun y => by
              change frameRatio he e' y * frameDeriv e' i F y ^ 2 ≤
                2 * (3 * C * R ^ 2) ^ 2 * ρ y ^ 2
              rw [mul_assoc (2 : ℝ), ← mul_pow, ← sq_abs (frameDeriv e' i F y)]
              exact mul_le_mul (hr y).2 (pow_le_pow_left₀ (abs_nonneg _)
                ((hd (hF y) i).trans_eq (by ring)) 2) (sq_nonneg _) two_pos.le)
      _ ≤ _ := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (hρK.trans hRK) (by positivity)
  have hdir : direction he' (fun y => ∑ k, n y k • e' k y) = N := by
    funext y
    have h1 (k : Fin 3) : he'.coeff k y (∑ k, n y k • e' k y) = n y k :=
      he'.coeff_sum_smul (mem_univ y) (n y) k
    simp only [direction, h1, N, dotProduct, ← sq]
  have hV : 0 ≤ (frameVolume e).real univ := measureReal_nonneg
  have hK1 : 0 ≤ 2 * (3 * C * R ^ 2) ^ 2 * R := by positivity
  have hK2 : 0 ≤ R ^ 2 := sq_nonneg R
  have hn1 (w : (Fin 3 → Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)) (i j k : Fin 3) :
      |w.1 i j k| ≤ ‖w‖ := (norm_le_pi_norm (w.1 i j) k).trans ((norm_le_pi_norm (w.1 i) j).trans
    ((norm_le_pi_norm w.1 i).trans (norm_fst_le w)))
  have hn2 (w : (Fin 3 → Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)) (i k : Fin 3) :
      |w.2 i k| ≤ ‖w‖ :=
    (norm_le_pi_norm (w.2 i) k).trans ((norm_le_pi_norm w.2 i).trans (norm_snd_le w))
  refine { hv with
    contMDiff_direction := hdir ▸ hN
    dotProduct_direction := fun y => ?_
    volume_le := ?_
    abs_structureFunction_le := fun i j k y => ?_
    abs_frameDeriv_le := fun i k y => ?_
    abs_frameDeriv_direction_le := fun i k y => ?_
    integral_structureFunction_le := fun i j k l => ?_
    integral_frameDeriv_le := fun i j k => ?_ }
  · rw [hdir, smul_dotProduct, dotProduct_smul, smul_smul, ← mul_inv,
      Real.mul_self_sqrt (hnn y).le, smul_eq_mul, inv_mul_cancel₀ (hnn y).ne']
  · have h1 : (frameVolume e').real univ ≤ 2 * (frameVolume e).real univ := by
      have h2 := integral_frameVolume_eq_integral_frameRatio_smul he he' fun _ => (1 : ℝ)
      rw [integral_const, smul_eq_mul, mul_one] at h2
      rw [h2, mul_comm, ← smul_eq_mul, ← integral_const]
      exact integral_mono_of_nonneg (.of_forall fun y => by simpa using (hr y).1.le)
        (integrable_const _) (.of_forall fun y => by simpa using (hr y).2)
    linarith
  · refine (congrArg (fun q => |q.1 i j k|) (hQ y)).symm.trans_le
      (((hn1 _ i j k).trans (hjS y).1).trans ?_)
    linarith
  · refine (congrArg (fun q => |q.2 i k|) (hQ y)).symm.trans_le
      (((hn2 _ i k).trans (hjS y).1).trans ?_)
    linarith
  · rw [hdir]
    have h1 (l : Fin 3) : |frameDeriv e l (fun z => N z k) y| ≤ R := by
      rw [show frameDeriv e l (fun z => N z k) y = frameDeriv e l N y k from
        frameDeriv_clm_apply e l (ContinuousLinearMap.proj k) ((hN y).mdifferentiableAt (by simp))]
      exact (norm_le_pi_norm _ k).trans ((hKc y).2 l).2
    exact (hd h1 i).trans (by linarith [sq R])
  · have h1 : structureFunction he' j k l = fun y => (firstOrder (J y)).1 j k l :=
      funext fun y => (congrArg (fun q => q.1 j k l) (hQ y)).symm
    refine (hi (fun y m => ?_) i).trans (by linarith)
    rw [h1, show frameDeriv e m (fun y => (firstOrder (J y)).1 j k l) y =
      (frameDeriv e m (fun y => firstOrder (J y)) y).1 j k l from frameDeriv_clm_apply e m
        ((ContinuousLinearMap.proj l).comp ((ContinuousLinearMap.proj (φ := fun _ => Fin 3 → ℝ)
          k).comp ((ContinuousLinearMap.proj (φ := fun _ => Fin 3 → Fin 3 → ℝ) j).comp
            (ContinuousLinearMap.fst ℝ _ _)))) ((hQs y).mdifferentiableAt (by simp))]
    exact (hn1 _ j k l).trans (hQd y m)
  · have h1 : (frameDeriv e' j fun z => v z k) = fun y => (firstOrder (J y)).2 j k :=
      funext fun y => (congrArg (fun q => q.2 j k) (hQ y)).symm
    refine (hi (fun y m => ?_) i).trans (by linarith)
    rw [h1, show frameDeriv e m (fun y => (firstOrder (J y)).2 j k) y =
      (frameDeriv e m (fun y => firstOrder (J y)) y).2 j k from frameDeriv_clm_apply e m
        ((ContinuousLinearMap.proj k).comp ((ContinuousLinearMap.proj (φ := fun _ => Fin 3 → ℝ)
          j).comp (ContinuousLinearMap.snd ℝ _ _))) ((hQs y).mdifferentiableAt (by simp))]
    exact (hn2 _ j k).trans (hQd y m)

end SeibergWitten.LargeField
