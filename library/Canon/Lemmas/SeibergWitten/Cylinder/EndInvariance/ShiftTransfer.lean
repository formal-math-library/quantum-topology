/-
Square integrable configurations read in a frame moved a little.
-/
import Canon.Lemmas.Manifold.FrameVolumeFinite
import Canon.Lemmas.SeibergWitten.Cylinder.EndInvariance.ShiftResidual
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Square means of configurations read in another frame

Let two frames be bounded in each other with their derivatives and let a reference be constant
with no one-form outside a compact set.  Then a configuration which differs from the reference by
a square integrable function with square integrable derivatives does so after it is read in the
other frame, and when the matrix of the frames is near the identity it moves little in square mean
on every set.

## Main results

* `SeibergWitten.Cylinder.memLp_read`: configurations near the reference stay so.
* `SeibergWitten.Cylinder.eLpNorm_read_sub_le`: how far they move.
* `SeibergWitten.Cylinder.abs_frameDeriv_frameMatrix_symm_le`: the inverse matrix.
-/

open scoped Manifold ContDiff Topology Matrix Quaternion ENNReal
open Set Quaternion Manifold MeasureTheory

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- A matrix near the identity moves a vector little. -/
theorem norm_mulVec_sub_le {A : Matrix (Fin 3) (Fin 3) ℝ} {δ : ℝ}
    (hA : ∀ i k, |A i k - (1 : Matrix (Fin 3) (Fin 3) ℝ) i k| ≤ δ) (v : Fin 3 → ℝ) :
    ‖A *ᵥ v - v‖ ≤ 3 * δ * ‖v‖ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hA 0 0)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have e : (A *ᵥ v - v) i = ∑ k, (A i k - (1 : Matrix (Fin 3) (Fin 3) ℝ) i k) * v k := by
    simp [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply]
  rw [e]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans
    (le_of_eq (by simp; ring : ∑ _k : Fin 3, δ * ‖v‖ = 3 * δ * ‖v‖)))
  rw [norm_mul]
  exact mul_le_mul (hA i k) (norm_le_pi_norm v k) (norm_nonneg _) hδ

/-- Square means for a volume at most twice the other. -/
theorem eLpNorm_le_two_mul {X W : Type*} [MeasurableSpace X] [NormedAddCommGroup W]
    {ν ν' : Measure X} (hν : ν ≤ ENNReal.ofReal 2 • ν') (q : X → W) :
    eLpNorm q 2 ν ≤ 2 * eLpNorm q 2 ν' := by
  refine (eLpNorm_mono_measure q hν).trans ?_
  rw [eLpNorm_smul_measure_of_ne_top (by norm_num), smul_eq_mul, ENNReal.ofReal_ofNat]
  exact mul_le_mul' ((ENNReal.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq
    (ENNReal.rpow_one 2)) le_rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}

/-- The derivatives of the inverse matrix are bounded by those of the matrix. -/
theorem abs_frameDeriv_frameMatrix_symm_le (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) {x : M} {C : ℝ}
    (hN : ∀ i k, |frameMatrix he' e x i k| ≤ 2)
    (hdA : ∀ i j k, |frameDeriv e' i (fun y => frameMatrix he e' y j k) x| ≤ C) (i j k : Fin 3) :
    |frameDeriv e i (fun y => frameMatrix he' e y j k) x| ≤ 216 * C := by
  set A := fun m l y => frameMatrix he e' y m l
  set B := fun m l y => frameMatrix he' e y m l
  have hC : 0 ≤ C := (abs_nonneg _).trans (hdA 0 0 0)
  have hA : ∀ m l, MDifferentiableAt I 𝓘(ℝ) (A m l) x := fun m l =>
    (contMDiff_frameMatrix he he' m l).mdifferentiableAt (by simp)
  have hB : ∀ m l, MDifferentiableAt I 𝓘(ℝ) (B m l) x := fun m l =>
    (contMDiff_frameMatrix he' he m l).mdifferentiableAt (by simp)
  have key : ∀ q, frameDeriv e' q (B j k) x =
      -∑ l, ∑ m, B j m x * frameDeriv e' q (A m l) x * B l k x := fun q => by
    have h0 : ∀ l, ∑ m, (B j m x * frameDeriv e' q (A m l) x +
        frameDeriv e' q (B j m) x * A m l x) = 0 := fun l => by
      have h := frameDeriv_finsetSum e' q Finset.univ (f := fun m y => B j m y * A m l y)
        fun m _ => (hB j m).mul (hA m l)
      rw [show (fun y => ∑ m, B j m y * A m l y) = fun _ => if j = l then (1 : ℝ) else 0 from
        funext fun y => frameMatrix_mul_frameMatrix he he' y j l, frameDeriv_fun_const] at h
      exact (Finset.sum_congr rfl fun m _ =>
        (frameDeriv_fun_mul e' q (hB j m) (hA m l)).symm).trans h.symm
    have h1 : ∀ m, ∑ l, A m l x * B l k x = if m = k then 1 else 0 := fun m =>
      frameMatrix_mul_frameMatrix he' he x m k
    have h2 : ∑ l, (∑ m, (B j m x * frameDeriv e' q (A m l) x +
        frameDeriv e' q (B j m) x * A m l x)) * B l k x = 0 := by
      simp [h0]
    have h3 : ∑ l, ∑ m, frameDeriv e' q (B j m) x * A m l x * B l k x =
        frameDeriv e' q (B j k) x := by
      rw [Finset.sum_comm]
      simp [mul_assoc, ← Finset.mul_sum, h1]
    simp only [Finset.sum_mul, add_mul, Finset.sum_add_distrib, h3] at h2
    linarith
  show |frameDeriv e i (B j k) x| ≤ _
  rw [frameDeriv_eq_sum_frameMatrix_smul he' e i]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun q _ => ?_).trans
    (le_of_eq (by simp; ring : ∑ _q : Fin 3, 2 * (3 * (3 * (2 * C * 2))) = 216 * C)))
  rw [smul_eq_mul, abs_mul, key, abs_neg]
  refine mul_le_mul (hN i q) ?_ (abs_nonneg _) zero_le_two
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ => ?_).trans
    (le_of_eq (by simp : ∑ _l : Fin 3, 3 * (2 * C * 2) = 3 * (3 * (2 * C * 2)))))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun m _ => ?_).trans
    (le_of_eq (by simp : ∑ _m : Fin 3, 2 * C * 2 = 3 * (2 * C * 2))))
  rw [abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul (hN j m) (hdA q m l) (abs_nonneg _) zero_le_two) (hN l k)
    (abs_nonneg _) (by positivity)

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [MeasurableSpace M]
  [BorelSpace M] [T2Space M]
  {R f' : M → C₇} {K : Set M}

/-- **Configurations near the reference stay so** when read in the other frame. -/
theorem memLp_read (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ) {C : ℝ}
    (hν : frameVolume e ≤ ENNReal.ofReal 2 • frameVolume e')
    (hN : ∀ x i k, |frameMatrix he' e x i k| ≤ 2)
    (hdN : ∀ x i j k, |frameDeriv e i (fun y => frameMatrix he' e y j k) x| ≤ C)
    (hR : ContMDiff I 𝓘(ℝ, C₇) ∞ R) (hK : IsCompact K) (hR2 : ∀ x ∉ K, (R x).2 = 0)
    (hdR : ∀ x ∉ K, ∀ i, frameDeriv e i R x = 0 ∧ frameDeriv e' i R x = 0)
    (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f') (h : MemLp (fun x => f' x - R x) 2 (frameVolume e'))
    (hd : ∀ i, MemLp (fun x => frameDeriv e' i f' x - frameDeriv e' i R x) 2 (frameVolume e')) :
    let f := fun y => ((f' y).1, frameMatrix he' e y *ᵥ (f' y).2)
    MemLp (fun x => f x - R x) 2 (frameVolume e) ∧
      ∀ i, MemLp (fun x => frameDeriv e i f x - frameDeriv e i R x) 2 (frameVolume e) := by
  intro f
  have := isLocallyFiniteMeasure_frameVolume he
  have hf0 : ContMDiff I 𝓘(ℝ, C₇) ∞ f := contMDiff_read he he' hf
  have hback : (fun y => ((f y).1, frameMatrix he e' y *ᵥ (f y).2)) = f' :=
    funext fun y => Prod.ext rfl (frameMatrix_mulVec_mulVec he he' y (f' y).2)
  -- a square integrable bound
  set g : M → ℝ := fun x => ‖f' x - R x‖ + ∑ k, ‖frameDeriv e' k f' x - frameDeriv e' k R x‖
  have hg0 : ∀ x, 0 ≤ g x := fun x => by positivity
  have hg : MemLp g 2 (frameVolume e) :=
    (h.norm.add (memLp_finsetSum Finset.univ fun k _ => (hd k).norm)).of_measure_le_smul
      ENNReal.ofReal_ne_top hν
  have hgen : ∀ {q : M → C₇}, Continuous q → (∀ x ∉ K, ‖q x‖ ≤ (3 * |C| + 36) * g x) →
      MemLp q 2 (frameVolume e) := fun {q} hq hle => by
    obtain ⟨c, hc⟩ := (hK.image hq.norm).bddAbove
    have hi : MemLp (K.indicator fun _ => max c 0) 2 (frameVolume e) :=
      memLp_indicator_const 2 hK.measurableSet _ (Or.inr hK.measure_lt_top.ne)
    refine ((hg.const_mul (3 * |C| + 36)).add hi).mono' hq.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Pi.add_apply]
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      have := (hc (mem_image_of_mem (fun y => ‖q y‖) hx)).trans (le_max_left _ 0)
      nlinarith [hg0 x, abs_nonneg C]
    · rw [indicator_of_notMem hx, add_zero]
      exact hle x hx
  have hsub : ∀ x, ‖f' x - R x‖ ≤ g x := fun x => le_add_of_nonneg_right (by positivity)
  refine ⟨hgen (hf0.continuous.sub hR.continuous) fun x hx => ?_, fun i => hgen ?_ fun x hx => ?_⟩
  · have h2 : ‖(f' x).2‖ ≤ g x := (le_of_eq (by rw [Prod.snd_sub, hR2 x hx, sub_zero])).trans
      ((norm_snd_le _).trans (hsub x))
    refine max_le ?_ ?_
    · exact ((norm_fst_le (f' x - R x)).trans (hsub x)).trans
        (le_mul_of_one_le_left (hg0 x) (by linarith [abs_nonneg C]))
    · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
      simp only [Prod.snd_sub, hR2 x hx, sub_zero, f, Matrix.mulVec, dotProduct]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ => ?_).trans
        ((le_of_eq (by simp; ring : ∑ _l : Fin 3, 2 * g x = 6 * g x)).trans
          (mul_le_mul_of_nonneg_right
          (show (6 : ℝ) ≤ 3 * |C| + 36 by linarith [abs_nonneg C]) (hg0 x))))
      rw [norm_mul]
      exact mul_le_mul (hN x j l) ((norm_le_pi_norm _ l).trans h2) (norm_nonneg _) zero_le_two
  · exact ((contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hf0).continuous).sub
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hR).continuous
  -- the derivatives are those of the transported jet
  have hJ := transportJet_frameDeriv he' he hf0 x
  rw [hback, show frameMatrix he e' x *ᵥ (f x).2 = (f' x).2 from
    frameMatrix_mulVec_mulVec he he' x _] at hJ
  have hJi : frameDeriv e i f x =
      (transportJet he' e x (f' x, fun k => frameDeriv e' k f' x)).2 i :=
    (congrFun (congrArg Prod.snd hJ) i).symm
  rw [(hdR x hx i).1, sub_zero, hJi]
  have hv : ∀ k, ‖frameDeriv e' k f' x‖ ≤ g x := fun k => by
    refine (le_of_eq (by rw [(hdR x hx k).2, sub_zero])).trans ((Finset.single_le_sum
      (f := fun k => ‖frameDeriv e' k f' x - frameDeriv e' k R x‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ k)).trans (le_add_of_nonneg_left (norm_nonneg _)))
  have h2 : ‖(f' x).2‖ ≤ g x := (le_of_eq (by rw [Prod.snd_sub, hR2 x hx, sub_zero])).trans
    ((norm_snd_le _).trans (hsub x))
  simp only [transportJet]
  refine max_le ?_ ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_) <;>
    dsimp only
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans
      ((le_of_eq (by simp; ring : ∑ _k : Fin 3, 2 * g x = 6 * g x)).trans
        (mul_le_mul_of_nonneg_right
          (show (6 : ℝ) ≤ 3 * |C| + 36 by linarith [abs_nonneg C]) (hg0 x))))
    rw [norm_smul]
    exact mul_le_mul (hN x i k) ((norm_fst_le _).trans (hv k)) (norm_nonneg _) zero_le_two
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ => ?_).trans
      (le_of_eq (by simp; ring : ∑ _l : Fin 3, (|C| * g x + 2 * (6 * g x)) =
        (3 * |C| + 36) * g x)))
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
    · exact mul_le_mul ((hdN x i j l).trans (le_abs_self C)) ((norm_le_pi_norm _ l).trans h2)
        (norm_nonneg _) (abs_nonneg C)
    · refine mul_le_mul (hN x j l) ?_ (norm_nonneg _) zero_le_two
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans
        (le_of_eq (by simp; ring : ∑ _k : Fin 3, 2 * g x = 6 * g x)))
      rw [norm_mul]
      exact mul_le_mul (hN x i k) (((norm_le_pi_norm _ l).trans (norm_snd_le _)).trans (hv k))
        (norm_nonneg _) zero_le_two

/-- **A configuration moves little** in square mean on every set. -/
theorem eLpNorm_read_sub_le (he' : IsLocalFrameOn I E ∞ e' univ) {δ : ℝ}
    (hν : frameVolume e ≤ ENNReal.ofReal 2 • frameVolume e')
    (hN : ∀ x i k, |frameMatrix he' e x i k - (1 : Matrix (Fin 3) (Fin 3) ℝ) i k| ≤ δ)
    (hR : Continuous R) (hK : IsCompact K) (hR2 : ∀ x ∉ K, (R x).2 = 0) (hf : Continuous f')
    (A : Set M) :
    eLpNorm (fun x => ((f' x).1, frameMatrix he' e x *ᵥ (f' x).2) - f' x) 2
        ((frameVolume e).restrict A) ≤
      ENNReal.ofReal (3 * δ) * (2 * eLpNorm (fun x => f' x - R x) 2
        ((frameVolume e').restrict A) + eLpNorm (K.indicator R) 2 (frameVolume e)) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · rw [Measure.eq_zero_of_isEmpty (frameVolume e)]
    simp
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hN x₀ 0 0)
  refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := (3 * δ).toNNReal)
    (g := fun x => ‖f' x - R x‖ + ‖K.indicator R x‖) (ae_of_all _ fun x => ?_) 2).trans ?_
  · rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnnorm, coe_nnnorm,
      Real.coe_toNNReal _ (by positivity),
      Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    refine max_le (by rw [Prod.fst_sub, sub_self, norm_zero]; positivity) ?_
    refine (norm_mulVec_sub_le (hN x) _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      exact (norm_snd_le _).trans (norm_le_norm_sub_add _ _)
    · refine le_add_of_le_of_nonneg ?_ (norm_nonneg _)
      exact (le_of_eq (by rw [Prod.snd_sub, hR2 x hx, sub_zero])).trans (norm_snd_le _)
  rw [ENNReal.smul_def, smul_eq_mul]
  refine mul_le_mul' le_rfl ((eLpNorm_add_le (hf.sub hR).norm.aestronglyMeasurable
    (hR.aestronglyMeasurable.indicator hK.measurableSet).norm one_le_two).trans ?_)
  rw [eLpNorm_norm, eLpNorm_norm]
  exact add_le_add (eLpNorm_le_two_mul
      ((Measure.restrict_mono subset_rfl hν).trans_eq (Measure.restrict_smul _ _ _)) _)
    (eLpNorm_mono_measure _ Measure.restrict_le_self)

end SeibergWitten.Cylinder

end
