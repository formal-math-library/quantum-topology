/-
The gradients of a pair for near frames.
-/
import Canon.Lemmas.Manifold.SmoothFamilyIntegral
import Canon.Lemmas.MonopoleFloer.Levels.Transfer
import Canon.Lemmas.FurtherProofs.MonopoleKnot.SliceEnergy
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.ChangeOfFrame
import Canon.Lemmas.SeibergWitten.FrameTransport.SpinorDerivative
import Canon.Lemmas.SeibergWitten.Generic.Piece

/-!
# Gradients at near times

The frames of a path of data change with the time, and so do the monopole equations.  The gradients
of a pair at near times differ by at most a multiple of the difference of the times, because the
energy of a pair is bounded by the gradient.  So a solution at one time nearly solves the equations
at near times.

## Main results

* `FurtherProofs.MonopoleKnot.norm_gradient_sub_sq_le`: the gradients for two frames at a point.
* `FurtherProofs.MonopoleKnot.exists_fieldNorm_gradient_frame_sub_le`: smooth paths of frames.
* `FurtherProofs.MonopoleKnot.DataPath.exists_fieldNorm_gradient_transfer_sub_le`: paths of data.
* `FurtherProofs.MonopoleKnot.DataPath.exists_fieldNorm_gradient_transfer_le`: stationary pairs.
-/

open scoped ContDiff Manifold Matrix Quaternion Topology
open Filter Set Manifold MeasureTheory MonopoleFloer SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e e' : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u u' : (x : Y) → TangentSpace (𝓡 3) x} {b b' : Y → Fin 3 → ℝ} {z : MonopoleFloer.Field Y}

/-- The curvature of a connection on two vectors of the frame. -/
private theorem abs_curvature_le (a : Y → Fin 3 → ℝ) (y : Y) (i j : Fin 3) :
    |curvature he u y (a y) (fun i j => frameDeriv e i (fun z => a z j) y) i j| ≤
      ∑ k, |starCurvature he u a y k| := by
  have h1 := curvature_swap he u y (a y) fun i j => frameDeriv e i (fun z => a z j) y
  have h2 (k : Fin 3) : |starCurvature he u a y k| ≤ ∑ k, |starCurvature he u a y k| :=
    Finset.single_le_sum (f := fun k => |starCurvature he u a y k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ k)
  have h3 : j = i ∨ j = i + 1 ∨ i = j + 1 := by
    revert i j
    decide
  have h4 (i : Fin 3) : starCurvature he u a y (i + 2) =
      curvature he u y (a y) (fun i j => frameDeriv e i (fun z => a z j) y) i (i + 1) := by
    fin_cases i <;> rfl
  obtain rfl | rfl | rfl := h3
  · have h4 := h1 j j
    rw [show curvature he u y (a y) (fun i j => frameDeriv e i (fun z => a z j) y) j j = 0 by
      linarith, abs_zero]
    positivity
  · exact h4 i ▸ h2 (i + 2)
  · rw [h1, abs_neg]
    exact h4 j ▸ h2 (j + 2)

/-- The gradients of a pair for near frames differ little. -/
theorem norm_gradient_sub_sq_le (h : direction he' u' = direction he u) (hz : IsSmoothField z)
    {y : Y} {δ : ℝ} (hA : ∀ i j, |frameMatrix he e' y i j - if i = j then 1 else 0| ≤ δ)
    (hF : ∀ k i j, |frameMatrix he e' y (k + 1) i * frameMatrix he e' y (k + 2) j -
      if i = k + 1 ∧ j = k + 2 then 1 else 0| ≤ δ)
    (hS : ∀ i, ‖spinCoeff he' i y - ∑ j, frameMatrix he e' y i j • spinCoeff he j y‖ ≤ δ)
    (hb : ∀ k, |b' y k - b y k| ≤ δ) :
    let w := gradient he u (fun _ => (b, 0)) z -
      gradient he' u' (fun _ => (b', 0)) (fun y => frameMatrix he e' y *ᵥ z.1 y, z.2)
    ‖w.2 y‖ ^ 2 + ∑ k, w.1 y k ^ 2 ≤ 1500 * δ ^ 2 * (sliceDensity he u z y + 1) := by
  intro w
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hb 0)
  set T := ∑ k, |starCurvature he u z.1 y k|
  set V := fun i => spinorDeriv he u y (z.1 y) (z.2 y) (fun j => frameDeriv e j z.2 y) i
  have h1 (k : Fin 3) : |w.1 y k| ≤ δ * (9 * T + 1) := by
    have h3 := FlowAsymptotics.starCurvature_mulVec he he' h hz.1 y k
    set F := curvature he u y (z.1 y) fun i j => frameDeriv e i (fun x => z.1 x j) y
    have h4 : starCurvature he u z.1 y k =
        ∑ i, ∑ j, (if i = k + 1 ∧ j = k + 2 then 1 else 0) * F i j := by
      simp only [ite_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rfl
    have h5 : w.1 y k = -(∑ i, ∑ j, (frameMatrix he e' y (k + 1) i *
        frameMatrix he e' y (k + 2) j - if i = k + 1 ∧ j = k + 2 then 1 else 0) * F i j +
          (b' y k - b y k)) := by
      simp only [w, MonopoleFloer.gradient, Prod.fst_sub, Pi.sub_apply, h, h3, h4, sub_mul,
        Finset.sum_sub_distrib]
      ring
    rw [h5, abs_neg]
    refine (abs_add_le _ _).trans ((add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
        fun j _ => (abs_mul _ _).trans_le (mul_le_mul (hF k i j) (abs_curvature_le z.1 y i j)
          (abs_nonneg _) hδ)))) (hb k)).trans_eq ?_)
    simp
    ring
  have h2 : ‖w.2 y‖ ≤ δ * (3 * ∑ i, ‖V i‖ + 3 / 2 * ‖z.2 y‖) := by
    have h4 (i : Fin 3) := spinorDeriv_mulVec he he' h y (z.1 y) z.2 i
    have h5 : w.2 y = ∑ i, imQ (Pi.single i 1) *
        (∑ j, (frameMatrix he e' y i j - if i = j then 1 else 0) • V j + (1 / 2 : ℝ) •
          ((spinCoeff he' i y - ∑ j, frameMatrix he e' y i j • spinCoeff he j y) * z.2 y)) := by
      have h6 (i : Fin 3) : ∑ j, (frameMatrix he e' y i j - if i = j then 1 else 0) • V j +
          (1 / 2 : ℝ) • ((spinCoeff he' i y - ∑ j, frameMatrix he e' y i j • spinCoeff he j y) *
            z.2 y) =
          ∑ j, frameMatrix he e' y i j • (V j - (1 / 2 : ℝ) • (spinCoeff he j y * z.2 y)) +
            (1 / 2 : ℝ) • (spinCoeff he' i y * z.2 y) - V i := by
        simp only [sub_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib,
          Finset.sum_ite_eq, Finset.mem_univ, if_true, smul_sub, sub_mul, Finset.sum_mul,
          smul_mul_assoc, Finset.smul_sum, smul_comm (1 / 2 : ℝ)]
        abel
      simp only [w, MonopoleFloer.gradient, Prod.snd_sub, Pi.sub_apply, diracOperator, dirac, h4,
        Pi.zero_apply, add_zero, h6, mul_sub, Finset.sum_sub_distrib]
      exact neg_sub_neg _ _
    rw [h5]
    have h6 (i : Fin 3) : ‖∑ j, (frameMatrix he e' y i j - if i = j then 1 else 0) • V j +
        (1 / 2 : ℝ) • ((spinCoeff he' i y - ∑ j, frameMatrix he e' y i j • spinCoeff he j y) *
          z.2 y)‖ ≤ δ * ∑ j, ‖V j‖ + 1 / 2 * (δ * ‖z.2 y‖) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [Finset.mul_sum]
        exact norm_sum_le_of_le _ fun j _ => (norm_smul_le _ _).trans
          (mul_le_mul_of_nonneg_right (hA i j) (norm_nonneg _))
      · rw [norm_smul, norm_mul, Real.norm_of_nonneg (by norm_num)]
        gcongr
        exact hS i
    refine (norm_sum_le_of_le _ fun i _ => (norm_mul_le _ _).trans
      ((congrArg (· * _) (norm_imQ_single i)).trans_le ((one_mul _).trans_le (h6 i)))).trans_eq ?_
    simp
    ring
  have h3 (k : Fin 3) : w.1 y k ^ 2 ≤
      δ ^ 2 * (486 * ∑ k, starCurvature he u z.1 y k ^ 2 + 2) := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (h1 k) 2).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg δ)
    have h4 : T ^ 2 ≤ 3 * ∑ k, starCurvature he u z.1 y k ^ 2 := by
      simpa [T] using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun k => |starCurvature he u z.1 y k|)
    nlinarith [sq_nonneg (9 * T - 1)]
  have h4 : ‖w.2 y‖ ^ 2 ≤ δ ^ 2 * (54 * ∑ i, ‖V i‖ ^ 2 + 9 / 4 * (1 + ‖z.2 y‖ ^ 4)) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg δ)
    have h5 : (∑ i, ‖V i‖) ^ 2 ≤ 3 * ∑ i, ‖V i‖ ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖V i‖)
    nlinarith [sq_nonneg (3 * ∑ i, ‖V i‖ - 3 / 2 * ‖z.2 y‖), sq_nonneg (‖z.2 y‖ ^ 2 - 1)]
  refine (add_le_add h4 (Finset.sum_le_sum fun k _ => h3 k)).trans ?_
  have h5 : 0 ≤ δ ^ 2 * ∑ i, ‖V i‖ ^ 2 := by positivity
  have h6 : 0 ≤ δ ^ 2 * ‖z.2 y‖ ^ 4 := by positivity
  have h7 : 0 ≤ δ ^ 2 * ∑ k, starCurvature he u z.1 y k ^ 2 := by positivity
  simp only [sliceDensity, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  nlinarith [sq_nonneg δ]

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]

/-- The gradients of a pair for the frames near one frame of a smooth path. -/
theorem exists_fieldNorm_gradient_frame_sub_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (hf : ∀ s, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (f s) univ)
    {w : V → (x : Y) → TangentSpace (𝓡 3) x} {t : V}
    (hA : ∀ i j, ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun p : V × Y => frameMatrix (hf t) (f p.1) p.2 i j)
    (hw : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun x => (⟨x, w t x⟩ : TangentBundle (𝓡 3) Y)) (hw0 : ∀ x, w t x ≠ 0)
    (hdir : ∀ s, direction (hf s) (w s) = direction (hf t) (w t)) {b : V → Y → Fin 3 → ℝ}
    (hb : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : V × Y => b p.1 p.2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝 t, ∀ z : MonopoleFloer.Field Y, IsSmoothField z →
      fieldNorm (f t) 0 (gradient (hf t) (w t) (fun _ => (b t, 0)) z - gradient (hf s) (w s)
          (fun _ => (b s, 0)) (fun y => frameMatrix (hf t) (f s) y *ᵥ z.1 y, z.2)) ≤
          C * ‖s - t‖ * (1 + fieldNorm (f t) 0 (gradient (hf t) (w t) (fun _ => (b t, 0)) z)) := by
  have h1 (y : Y) : frameMatrix (hf t) (f t) y = 1 := frameMatrix_self (hf t) y
  have hS := contMDiff_spinCoeff_family (hf t) hf hA
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_sub_le_of_contMDiff (F := fun s y i j =>
    frameMatrix (hf t) (f s) y i j) (contMDiff_pi_space.2 fun i => contMDiff_pi_space.2 (hA i)) t
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_norm_sub_le_of_contMDiff (F := fun s y (k i j : Fin 3) =>
    frameMatrix (hf t) (f s) y (k + 1) i * frameMatrix (hf t) (f s) y (k + 2) j)
    (contMDiff_pi_space.2 fun k => contMDiff_pi_space.2 fun i => contMDiff_pi_space.2 fun j =>
      (hA (k + 1) i).mul (hA (k + 2) j)) t
  obtain ⟨C₃, hC₃0, hC₃⟩ := exists_norm_sub_le_of_contMDiff (F := fun s y i =>
    spinCoeff (hf s) i y - ∑ j, frameMatrix (hf t) (f s) y i j • spinCoeff (hf t) j y)
    (contMDiff_pi_space.2 fun i => (hS i).sub (.sum fun j _ => (hA i j).smul
      (contMDiff_family_of_point (contMDiff_spinCoeff j)))) t
  obtain ⟨C₄, hC₄0, hC₄⟩ := exists_norm_sub_le_of_contMDiff hb t
  set C := C₁ + C₂ + C₃ + C₄
  have hv : IsSmoothField ((b t, 0) : MonopoleFloer.Field Y) :=
    ⟨hb.comp (contMDiff_const.prodMk contMDiff_id), contMDiff_const⟩
  obtain ⟨K, hK0, hK⟩ := exists_sliceEnergy_le_of_linear (hf t) (w t) hw hw0
    (fieldNorm (f t) 0 (b t, 0))
  have := isFiniteMeasure_frameVolume (hf t)
  set S := (frameVolume (f t)).real univ
  have hS0 : 0 ≤ S := measureReal_nonneg
  refine ⟨√(1500 * C ^ 2 * (K + S)), Real.sqrt_nonneg _, ?_⟩
  filter_upwards [hC₁, hC₂, hC₃, hC₄] with s h3 h4 h5 h6 z hz
  have hC {r : ℝ} (hr : r ≤ C) : r * ‖s - t‖ ≤ C * ‖s - t‖ :=
    mul_le_mul_of_nonneg_right hr (norm_nonneg _)
  have h8 (y : Y) (i j : Fin 3) :
      |frameMatrix (hf t) (f s) y i j - if i = j then 1 else 0| ≤ C * ‖s - t‖ := by
    have h9 := (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans (h3 y))
    simp only [Pi.sub_apply, h1, Matrix.one_apply] at h9
    exact h9.trans (hC (by linarith))
  have h9 (y : Y) (k i j : Fin 3) : |frameMatrix (hf t) (f s) y (k + 1) i *
      frameMatrix (hf t) (f s) y (k + 2) j - if i = k + 1 ∧ j = k + 2 then 1 else 0| ≤
        C * ‖s - t‖ := by
    have h10 := (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans
      ((norm_le_pi_norm _ k).trans (h4 y)))
    simp only [Pi.sub_apply, h1, Matrix.one_apply, ite_mul, one_mul, zero_mul, ← ite_and,
      eq_comm (a := k + 1), eq_comm (a := k + 2)] at h10
    exact h10.trans (hC (by linarith))
  have h10 (y : Y) (i : Fin 3) : ‖spinCoeff (hf s) i y -
      ∑ j, frameMatrix (hf t) (f s) y i j • spinCoeff (hf t) j y‖ ≤ C * ‖s - t‖ := by
    have h11 := (norm_le_pi_norm _ i).trans (h5 y)
    simp only [Pi.sub_apply, h1, Matrix.one_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, sub_self, sub_zero] at h11
    exact h11.trans (hC (by linarith))
  have h11 (y : Y) := norm_gradient_sub_sq_le (b := b t) (b' := b s) (hdir s) hz (h8 y) (h9 y)
    (h10 y) (fun k => (norm_le_pi_norm _ k).trans ((h6 y).trans (hC (by linarith))))
  have hdt := contMDiff_direction (hf t) (w t) hw hw0
  have hi := integrable_sliceDensity (hf t) hdt hz
  set N := fieldNorm (f t) 0 (gradient (hf t) (w t) (fun _ => (b t, 0)) z)
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [fieldNorm_zero_sq]
  refine (integral_mono_of_nonneg (.of_forall fun y => by positivity)
    ((hi.add (integrable_const 1)).const_mul (1500 * (C * ‖s - t‖) ^ 2))
      (.of_forall h11)).trans ?_
  rw [integral_const_mul]
  have h12 : ∫ y, sliceDensity (hf t) (w t) z y + 1 ∂frameVolume (f t) ≤ K * (1 + N ^ 2) + S :=
    ((integral_add hi (integrable_const 1)).trans (by simp [S, sliceEnergy])).trans_le
      (add_le_add_left (hK z (b t, 0) hz hv (le_mul_of_one_le_right (Real.sqrt_nonneg _)
        (le_add_of_nonneg_left (Real.sqrt_nonneg _)))) S)
  refine (mul_le_mul_of_nonneg_left h12 (by positivity)).trans ?_
  rw [mul_pow _ (1 + N), mul_pow √_, Real.sq_sqrt (by positivity)]
  have h13 : K * (1 + N ^ 2) + S ≤ (K + S) * (1 + N) ^ 2 := by
    nlinarith [mul_nonneg hK0 hN, mul_nonneg hS0 hN, mul_nonneg hS0 (sq_nonneg N)]
  refine (mul_le_mul_of_nonneg_left h13 (by positivity)).trans_eq ?_
  ring

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- The matrices of the frames in one of them depend smoothly on the time. -/
theorem contMDiff_frameMatrix (P : DataPath Y V) (t : V) (i j : Fin 3) :
    ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun p : V × Y => frameMatrix (P.isLocalFrameOn t) (P.frame p.1) p.2 i j := by
  refine ContMDiff.congr (.sum (t := Finset.univ) fun k _ => (P.contMDiff_frame i k).mul
    (contMDiff_family_of_point (Manifold.contMDiff_frameMatrix (P.isLocalFrameOn t)
      (P.isLocalFrameOn 0) k j))) fun p => ?_
  rw [← P.frameMatrix_mul t 0 p.1, Matrix.mul_apply]
  rfl

variable [ConnectedSpace Y] {P : DataPath Y V}

/-- The gradients of a pair at near times. -/
theorem exists_fieldNorm_gradient_transfer_sub_le (t : V) :
    letI : MeasurableSpace Y := borel Y
    haveI : BorelSpace Y := ⟨rfl⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝 t, ∀ x : MonopoleFloer.Field Y, IsSmoothField x →
      let g := gradient (P.isLocalFrameOn t) (P.datum t).field (fun _ => (P.form t, 0))
        (P.transfer s t x)
      fieldNorm (P.frame t) 0 (g - gradient (P.isLocalFrameOn s) (P.datum s).field
        (fun _ => (P.form s, 0)) x) ≤ C * ‖s - t‖ * (1 + fieldNorm (P.frame t) 0 g) := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨C, hC0, hC⟩ := exists_fieldNorm_gradient_frame_sub_le P.isLocalFrameOn
    (w := fun s => (P.datum s).field) (t := t) (P.contMDiff_frameMatrix t)
    (P.datum t).contMDiff_field (P.datum t).field_ne_zero
    (fun s => funext fun y => (direction_datum s y).trans (direction_datum t y).symm)
    P.contMDiff_form
  refine ⟨C, hC0, hC.mono fun s h x hx => ?_⟩
  have h1 : P.transfer t s (P.transfer s t x) = x := transfer_transfer.trans transfer_self
  have h2 := h _ (isSmoothField_transfer (P := P) (s := s) (t := t) hx)
  change fieldNorm _ 0 (_ - gradient _ _ _ (P.transfer t s (P.transfer s t x))) ≤ _ at h2
  rwa [h1] at h2

/-- **A stationary pair is nearly stationary at near times.** -/
theorem exists_fieldNorm_gradient_transfer_le (t : V) : ∃ C : ℝ, ∀ᶠ s in 𝓝 t, ∀ x,
    IsStationary (P.datum s).isLocalFrameOn (P.datum s).field (P.datum s).perturbation x →
      fieldNorm (P.datum t).frame 0 (gradient (P.datum t).isLocalFrameOn (P.datum t).field
        (P.datum t).perturbation (P.transfer s t x)) ≤ C * ‖s - t‖ := by
  obtain ⟨C, hC0, hC⟩ := P.exists_fieldNorm_gradient_transfer_sub_le t
  have h1 : ∀ᶠ s in 𝓝 t, C * ‖s - t‖ ≤ 1 / 2 :=
    ((by fun_prop : Continuous fun s => C * ‖s - t‖).tendsto' t 0 (by simp)).eventually_le_const
      (by norm_num)
  refine ⟨2 * C, ?_⟩
  filter_upwards [hC, h1] with s h h1 x hx
  have h2 := h x hx.smooth
  rw [show gradient (P.isLocalFrameOn s) (P.datum s).field (fun _ => (P.form s, 0)) x = 0 from
    hx.gradient_eq_zero] at h2
  dsimp only at h2
  rw [sub_zero] at h2
  have h3 {c n : ℝ} (hc : c ≤ 1 / 2) (hn : 0 ≤ n) (h : n ≤ c * (1 + n)) : n ≤ 2 * c := by
    linarith [mul_le_mul_of_nonneg_right hc hn]
  exact (h3 h1 (Real.sqrt_nonneg _) h2).trans_eq (mul_assoc _ _ _).symm

end DataPath

end FurtherProofs.MonopoleKnot
