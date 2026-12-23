/-
The gradients of perturbed functionals at near times.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.VelocityBound
import Canon.Lemmas.MonopoleFloer.Levels.LineSolution
import Canon.Lemmas.MonopoleFloer.Levels.TransferNorm

/-!
# Perturbed gradients at near times

Let the perturbation of the monopole equations at one time be near that of a path of data.  Then the
gradients at this time and at a near time of the path differ little, compared with the gradients
themselves.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.exists_sqrt_integral_le`: the spinor is bounded by the
  gradient.
* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_fieldNorm_sub_le`: gradients at near times.
-/

open scoped ContDiff Manifold Matrix Topology
open Filter Set Manifold MeasureTheory MonopoleFloer SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] {P : DataPath Y V} {s t : V} {x y : MonopoleFloer.Field Y}

theorem transfer_add : P.transfer s t (x + y) = P.transfer s t x + P.transfer s t y := by
  simp only [transfer, Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.mulVec_add]
  rfl

theorem transfer_sub : P.transfer s t (x - y) = P.transfer s t x - P.transfer s t y := by
  simp only [transfer, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Matrix.mulVec_sub]
  rfl

theorem isSmoothField_form (P : DataPath Y V) (t : V) :
    IsSmoothField ((P.form t, 0) : MonopoleFloer.Field Y) :=
  ⟨P.contMDiff_form.comp (contMDiff_const.prodMk contMDiff_id), contMDiff_const⟩

variable (P)

section

variable [MeasurableSpace Y] [BorelSpace Y]

/-- The components of a pair at near times. -/
theorem eventually_fieldNorm_transfer_sub_le (t : V) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ s in 𝓝 t, ∀ x, IsSmoothField x →
      fieldNorm (P.frame t) 0 (P.transfer t s x - x) ≤ δ * fieldNorm (P.frame t) 0 x := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_sub_le_of_contMDiff (F := fun s y i j =>
    frameMatrix (P.isLocalFrameOn t) (P.frame s) y i j)
    (contMDiff_pi_space.2 fun i => contMDiff_pi_space.2 (P.contMDiff_frameMatrix t i)) t
  have h1 : ∀ᶠ s in 𝓝 t, 3 * (C * ‖s - t‖) ≤ δ :=
    ((by fun_prop : Continuous fun s => 3 * (C * ‖s - t‖)).tendsto' t 0
      (by simp)).eventually_le_const hδ
  filter_upwards [hC, h1] with s h2 h3 x hx
  set d := C * ‖s - t‖
  have hd : 0 ≤ d := by positivity
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hδ.le (Real.sqrt_nonneg _)) ?_
  rw [mul_pow, fieldNorm_zero_sq, fieldNorm_zero_sq, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun y => by positivity)
    ((integrable_frameVolume (P.isLocalFrameOn t) ((hx.2.continuous.norm.pow 2).add
      (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp
        hx.1.continuous).pow 2))).const_mul _) (.of_forall fun y => ?_)
  have h4 (k : Fin 3) : (P.transfer t s x - x).1 y k ^ 2 ≤ d ^ 2 * (3 * ∑ j, x.1 y j ^ 2) := by
    have h5 : (P.transfer t s x - x).1 y k =
        ∑ j, (frameMatrix (P.isLocalFrameOn t) (P.frame s) y k j -
          frameMatrix (P.isLocalFrameOn t) (P.frame t) y k j) * x.1 y j := by
      simp only [frameMatrix_self, Matrix.one_apply, sub_mul, Finset.sum_sub_distrib, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rfl
    have h6 : |(P.transfer t s x - x).1 y k| ≤ d * ∑ j, |x.1 y j| := by
      rw [h5, Finset.mul_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
        (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right ((norm_le_pi_norm _ j).trans
          ((norm_le_pi_norm _ k).trans (h2 y))) (abs_nonneg _)))
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) h6 2).trans ((mul_pow _ _ _).trans_le
      (mul_le_mul_of_nonneg_left ?_ (sq_nonneg d)))
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k => |x.1 y k|)
  have h5 : (P.transfer t s x - x).2 y = 0 := sub_self (x.2 y)
  have h6 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h4 k
  have h7 := pow_le_pow_left₀ (by positivity) h3 2
  have h8 := mul_le_mul_of_nonneg_right h7 (by positivity : 0 ≤ ‖x.2 y‖ ^ 2 + ∑ j, x.1 y j ^ 2)
  have h9 := mul_nonneg (sq_nonneg d) (sq_nonneg ‖x.2 y‖)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h5] at h6 ⊢
  push_cast at h6
  simp only [norm_zero]
  linarith

variable [ConnectedSpace Y]

/-- The spinor of a pair is bounded by the gradient. -/
theorem exists_sqrt_integral_le (t : V) : ∃ L : ℝ, 0 ≤ L ∧ ∀ x : MonopoleFloer.Field Y,
    IsSmoothField x → √(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume (P.frame t)) ≤
      L * (1 + fieldNorm (P.frame t) 0 (P.slope t x (P.form t, 0))) := by
  have hw := (P.datum t).contMDiff_field
  have hw0 := (P.datum t).field_ne_zero
  obtain ⟨K, hK0, hK⟩ := exists_sliceEnergy_le_of_linear (P.isLocalFrameOn t) (P.datum t).field hw
    hw0 (fieldNorm (P.frame t) 0 (P.form t, 0))
  have := isFiniteMeasure_frameVolume (P.isLocalFrameOn t)
  set S := (frameVolume (P.frame t)).real univ
  have hS0 : 0 ≤ S := measureReal_nonneg
  refine ⟨√(K + S), Real.sqrt_nonneg _, fun x hx => ?_⟩
  set N := fieldNorm (P.frame t) 0 (P.slope t x (P.form t, 0))
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have h1 : sliceEnergy (P.isLocalFrameOn t) (P.datum t).field x ≤ K * (1 + N ^ 2) :=
    hK x (P.form t, 0) hx (P.isSmoothField_form t) (le_mul_of_one_le_right
      (Real.sqrt_nonneg _) (le_add_of_nonneg_left (Real.sqrt_nonneg _)))
  have h2 := integral_norm_pow_four_le (P.isLocalFrameOn t)
    (SeibergWitten.contMDiff_direction (P.isLocalFrameOn t) (P.datum t).field hw hw0) hx
  have h3 : ∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume (P.frame t) ≤
      ∫ y, ‖x.2 y‖ ^ 4 ∂frameVolume (P.frame t) + S := by
    have h4 := integrable_frameVolume (P.isLocalFrameOn t) (hx.2.continuous.norm.pow 4)
    refine (integral_mono_of_nonneg (.of_forall fun y => by positivity)
      (h4.add (integrable_const 1)) (.of_forall fun y => ?_)).trans_eq
        ((integral_add h4 (integrable_const 1)).trans (by simp [S]))
    simp only [Pi.add_apply, Pi.pow_apply]
    nlinarith [sq_nonneg (‖x.2 y‖ ^ 2 - 1)]
  have h4 : K * (1 + N ^ 2) + S ≤ (K + S) * (1 + N) ^ 2 := by
    nlinarith [mul_nonneg hK0 hN, mul_nonneg hS0 hN, mul_nonneg hS0 (sq_nonneg N)]
  linarith

end

variable [ConnectedSpace Y]

/-- Another value of the perturbation is added to the gradient. -/
theorem slope_add (t : V) (x w r : MonopoleFloer.Field Y) :
    P.slope t x (w + r) = P.slope t x w + r :=
  Prod.ext (funext fun _ => funext fun _ => (add_assoc _ _ _).symm)
    (funext fun _ => (add_assoc _ _ _).symm)

/-- The gradient is smooth. -/
theorem isSmoothField_slope (t : V) {x w : MonopoleFloer.Field Y} (hx : IsSmoothField x)
    (hw : IsSmoothField w) : IsSmoothField (P.slope t x w) := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have h : IsSmoothField (P.slope t x 0) := isSmoothField_gradient (P.isLocalFrameOn t)
    (SeibergWitten.contMDiff_direction (P.isLocalFrameOn t) (P.datum t).field
      (P.datum t).contMDiff_field (P.datum t).field_ne_zero) hx
  rw [← zero_add w, slope_add]
  exact ⟨h.1.add hw.1, h.2.add hw.2⟩

/-- **Gradients at near times.** -/
theorem exists_forall_fieldNorm_sub_le (t : V) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ s, ‖s - t‖ ≤ ρ → ∀ x w, IsSmoothField x → IsSmoothField w →
      P.IsNearForm s ρ x w → fieldNorm (P.datum t).frame 0
        (P.transfer s t (P.slope s x w) - P.slope t (P.transfer s t x) (P.form t, 0)) ≤
          ε * (1 + P.slopeNorm t (P.transfer s t x) (P.form t, 0)) := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨C, hC0, hC⟩ := P.exists_fieldNorm_gradient_transfer_sub_le t
  obtain ⟨L, hL0, hL⟩ := P.exists_sqrt_integral_le t
  obtain ⟨ρ₁, hρ₁, h₁⟩ := P.exists_fieldNorm_transfer_le t
  have h₂ : ∀ᶠ s in 𝓝 t, C * ‖s - t‖ ≤ ε / 8 :=
    ((by fun_prop : Continuous fun s => C * ‖s - t‖).tendsto' t 0 (by simp)).eventually_le_const
      (by positivity)
  obtain ⟨ρ₂, hρ₂, h₃⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (hC.and (h₂.and
    (P.eventually_fieldNorm_transfer_sub_le t (lt_min one_half_pos (by positivity : 0 < ε / 8)))))
  set ρ := min (min ρ₁ ρ₂) (ε / (4 * (2 * L + 1)))
  have hρ : 0 < ρ := by positivity
  refine ⟨ρ, hρ, fun s hs x w hx hw hn => ?_⟩
  obtain ⟨h₃, h₄, h₅⟩ := h₃ (x := s) (mem_closedBall_iff_norm.2
    (hs.trans ((min_le_left _ _).trans (min_le_right _ _))))
  replace h₁ := h₁ s (hs.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hx' : IsSmoothField (P.transfer s t x) := isSmoothField_transfer hx
  set G := P.slope t (P.transfer s t x) (P.form t, 0)
  set H := P.slope s x (P.form s, 0)
  have hG : IsSmoothField G := P.isSmoothField_slope t hx' (P.isSmoothField_form t)
  have hH : IsSmoothField H := P.isSmoothField_slope s hx (P.isSmoothField_form s)
  have hr : IsSmoothField (w - (P.form s, 0)) :=
    ⟨hw.1.sub (P.isSmoothField_form s).1, hw.2.sub (P.isSmoothField_form s).2⟩
  set N := fieldNorm (P.frame t) 0 G
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  replace h₃ : fieldNorm (P.frame t) 0 (G - H) ≤ C * ‖s - t‖ * (1 + N) := h₃ x hx
  -- the perturbation
  have h6 : fieldNorm (P.frame t) 0 (P.transfer s t (w - (P.form s, 0))) ≤ ε / 2 * (1 + N) := by
    have h7 : √(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume (P.frame s)) ≤ 2 * (L * (1 + N)) := by
      have h9 : P.transfer s t (0, x.2) = (0, x.2) :=
        Prod.ext (funext fun _ => by simp [transfer]) rfl
      have h10 := (h₁ (0, x.2) ⟨contMDiff_const, hx.2⟩).2
      rw [h9, fieldNorm_spinor, fieldNorm_spinor] at h10
      exact h10.trans (mul_le_mul_of_nonneg_left (hL _ hx') zero_le_two)
    have h8 : ρ * (4 * (2 * L + 1)) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h9 : fieldNorm (P.frame s) 0 (w - (P.form s, 0)) ≤
      ρ * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume (P.frame s)) + 1) := hn
    have h10 := (h₁ _ hr).1
    have h11 := mul_le_mul_of_nonneg_left h7 hρ.le
    have h12 := mul_le_mul_of_nonneg_right h8 (by positivity : 0 ≤ 1 + N)
    have h13 := mul_nonneg hρ.le hN
    linarith
  -- the frames
  have h7 : fieldNorm (P.frame t) 0 (P.transfer s t H - G) ≤ ε / 2 * (1 + N) := by
    have hE : IsSmoothField (P.transfer s t H - G) :=
      ⟨(isSmoothField_transfer hH).1.sub hG.1, (isSmoothField_transfer hH).2.sub hG.2⟩
    have hG' : IsSmoothField (P.transfer t s G) := isSmoothField_transfer hG
    have h8 := (h₅ _ hE).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _))
    have h9 := (h₅ _ hG).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _))
    have h10 := h₃.trans (mul_le_mul_of_nonneg_right h₄ (by positivity : 0 ≤ 1 + N))
    rw [transfer_sub, transfer_transfer, transfer_self] at h8
    have hF : IsSmoothField (H - P.transfer t s G) := ⟨hH.1.sub hG'.1, hH.2.sub hG'.2⟩
    have h11 := fieldNorm_sub_le (P.isLocalFrameOn t) hH hG hG' 0
    have h12 := fieldNorm_add_le (P.isLocalFrameOn t) 0 (x := P.transfer s t H - G -
      (H - P.transfer t s G)) ⟨hE.1.sub hF.1, hE.2.sub hF.2⟩ hF
    rw [sub_add_cancel, fieldNorm_sub_comm (P.isLocalFrameOn t) hE hF] at h12
    rw [fieldNorm_sub_comm (P.isLocalFrameOn t) hG hH] at h10
    rw [fieldNorm_sub_comm (P.isLocalFrameOn t) hG' hG] at h9
    change _ ≤ ε / 8 * N at h9
    linarith
  have h8 : P.transfer s t (P.slope s x w) - G =
      P.transfer s t (w - (P.form s, 0)) + (P.transfer s t H - G) := by
    conv_lhs => rw [← add_sub_cancel (P.form s, 0) w, slope_add, transfer_add]
    exact add_sub_right_comm _ _ _ |>.trans (add_comm _ _)
  rw [h8]
  refine (fieldNorm_add_le (P.isLocalFrameOn t) 0 (isSmoothField_transfer hr) ?_).trans
    ((add_le_add h6 h7).trans_eq ?_)
  · exact ⟨(isSmoothField_transfer hH).1.sub hG.1, (isSmoothField_transfer hH).2.sub hG.2⟩
  · change _ = ε * (1 + N)
    ring

end FurtherProofs.MonopoleKnot.DataPath
