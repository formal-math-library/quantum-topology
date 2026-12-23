/-
The flux of a solution for a moving field that follows a disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedFlux
import Canon.Lemmas.SeibergWitten.MovingPath.VacuumTails

/-!
# The flux of one solution for a guided field

The curvature of a solution for a large moving field has a flux through the velocity of the
one-forms. We compare it with that of the vacua of the field at the single times. The difference is
given by the flux of the limit current and by the energy of the motion.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.eventually_abs_flux_le`
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField (IsVacuumData)
open SeibergWitten.MovingPath SeibergWitten.VortexSurface
open scoped ContDiff ENNReal Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A property holds eventually for all data if it does so for each sequence of data. -/
private theorem eventually_forall_of_forall_seq {α β : Type*} {U : Filter ℕ}
    {D : ℕ → α → β → Prop} {Q : ℕ → α → Prop} (h0 : ∀ n, ∃ a b, D n a b)
    (h : ∀ (A : ℕ → α) (B : ℕ → β), (∀ n, D n (A n) (B n)) → ∀ᶠ n in U, Q n (A n)) :
    ∀ᶠ n in U, ∀ a b, D n a b → Q n a := by
  have h1 (n : ℕ) : ∃ a b, D n a b ∧ (Q n a → ∀ a' b', D n a' b' → Q n a') := by
    by_cases hb : ∃ a b, D n a b ∧ ¬ Q n a
    · obtain ⟨a, b, h2, h3⟩ := hb
      exact ⟨a, b, h2, fun h4 => absurd h4 h3⟩
    · obtain ⟨a, b, h2⟩ := h0 n
      exact ⟨a, b, h2, fun _ a' b' h3 => by_contra fun h4 => hb ⟨a', b', h3, h4⟩⟩
  choose A B h2 h3 using h1
  exact (h A B h2).mono h3

section

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

/-- The velocity of a field, divided by the length of the field, is smooth if the field does not
move near its zeros. -/
private theorem isSmoothFunctionFamily_velocity {w : ℝ → Y → Fin 3 → ℝ}
    (hw : IsSmoothFunctionFamily w) {s : Y → ℝ} (hs : Continuous s)
    (h0 : ∀ t y, s y < 1 → deriv (fun t => w t y) t = 0) (h1 : ∀ t y, 1 ≤ s y → w t y ≠ 0) :
    IsSmoothFunctionFamily fun t y i => deriv (fun s => w s y i) t / √(w t y ⬝ᵥ w t y) := by
  have hd (t : ℝ) (y : Y) (i : Fin 3) : deriv (fun s => w s y i) t = deriv (fun s => w s y) t i :=
    (hasDerivAt_pi.1 (hw.differentiableAt y t).hasDerivAt i).deriv
  refine contMDiff_pi_space.2 fun i p => ?_
  simp only [hd]
  by_cases hp : s p.2 < 1
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(hs.comp continuous_snd).continuousAt.eventually_lt_const hp] with q hq
    rw [h0 _ _ hq]
    simp
  · have h2 := h1 p.1 p.2 (not_lt.1 hp)
    have h3 : w p.1 p.2 ⬝ᵥ w p.1 p.2 ≠ 0 := dotProduct_self_eq_zero.not.2 h2
    have h4 : ContDiffAt ℝ ∞ (fun v : Fin 3 → ℝ => √(v ⬝ᵥ v)) (w p.1 p.2) := by
      refine ContDiffAt.sqrt ?_ h3
      simp only [dotProduct]
      fun_prop
    have h5 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y =>
      √(w p.1 p.2 ⬝ᵥ w p.1 p.2)) p :=
        ContMDiffAt.comp (g := fun v : Fin 3 → ℝ => √(v ⬝ᵥ v)) p h4.contMDiffAt hw.contMDiffAt
    refine ContMDiffAt.div₀ (contMDiff_pi_space.1 hw.deriv i p) h5 ?_
    exact (Real.sqrt_ne_zero (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)).2 h3

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The flux of the derivative of the velocity of a field, through the velocity of its one-form, is
bounded by the energy of the motion. -/
private theorem abs_integral_velocity_le {w α : ℝ → Y → Fin 3 → ℝ} (hw : IsSmoothFunctionFamily w)
    (hα : IsSmoothFunctionFamily α) (hαw : ∀ t y k, frameCurl he (fun i y => α t y i) k y = w t y k)
    {s : Y → ℝ} (hs : Continuous s) (h0 : ∀ t y, s y < 1 → deriv (fun t => w t y) t = 0)
    (h1 : ∀ t y, 1 ≤ s y → 1 / 4 ≤ w t y ⬝ᵥ w t y) {E : ℝ} (hE0 : 0 ≤ E)
    (hE : ∫⁻ p : ℝ × Y, ‖deriv (fun t => w t p.2) p.1‖ₑ ^ 2 ∂(volume.prod (frameVolume e)) ≤
      .ofReal E) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχ1 : ∀ t, χ t ∈ Icc 0 1) :
    |∫ p : ℝ × Y, ((χ p.1 • deriv (fun t => α t p.2) p.1) ⬝ᵥ fun k => frameCurl he
      (fun i z => deriv (fun s => w s z i) p.1 / √(w p.1 z ⬝ᵥ w p.1 z)) k p.2)
      ∂(volume.prod (frameVolume e))| ≤ 6 * E := by
  have := isFiniteMeasure_frameVolume he
  have hd {w : ℝ → Y → Fin 3 → ℝ} (hw : IsSmoothFunctionFamily w) (t : ℝ) (y : Y) (i : Fin 3) :
      deriv (fun s => w s y i) t = deriv (fun s => w s y) t i :=
    (hasDerivAt_pi.1 (hw.differentiableAt y t).hasDerivAt i).deriv
  have hg := isSmoothFunctionFamily_velocity hw hs h0 fun t y hy h => by
    have := h1 t y hy
    norm_num [h] at this
  set g : ℝ → Y → Fin 3 → ℝ := fun t y i => deriv (fun s => w s y i) t / √(w t y ⬝ᵥ w t y)
  have hI {q : ℝ × Y → ℝ} (hq : Continuous q) :
      Integrable (fun p => χ p.1 * q p) (volume.prod (frameVolume e)) := by
    refine ((hχ.continuous.comp continuous_fst).mul hq).integrable_of_hasCompactSupport
      (.intro (hχc.isCompact.prod isCompact_univ) fun p hp => ?_)
    have h2 : χ p.1 = 0 := image_eq_zero_of_notMem_tsupport fun h => hp ⟨h, trivial⟩
    simp [h2]
  have hcurl := (LargeField.isFrameFamily_const (W := ℝ) he).frameCurl (he := fun _ => he) hg
  have h2 : ∫ p : ℝ × Y, χ p.1 * (deriv (fun t => α t p.2) p.1 ⬝ᵥ
      fun k => frameCurl he (fun i y => g p.1 y i) k p.2) ∂(volume.prod (frameVolume e)) =
      ∫ p : ℝ × Y, χ p.1 * (g p.1 p.2 ⬝ᵥ deriv (fun t => w t p.2) p.1)
        ∂(volume.prod (frameVolume e)) := by
    rw [integral_prod _ (hI (hα.deriv.continuous.dotProduct hcurl.continuous)),
      integral_prod _ (hI (hg.continuous.dotProduct hw.deriv.continuous))]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [integral_const_mul]
    congr 1
    refine (FrameHodge.integral_sum_mul_frameCurl_comm he (hα.deriv.contMDiff t)
      (hg.contMDiff t)).trans (integral_congr_ae (.of_forall fun y => ?_))
    refine Finset.sum_congr rfl fun k _ => congrArg (g t y k * ·) ?_
    have h3 := LargeField.deriv_frameCurl (he := he) hα k t y
    simp only [hαw, hd hw, hd hα] at h3
    exact h3.symm
  simp only [smul_dotProduct, smul_eq_mul]
  refine (congrArg abs h2).trans_le ?_
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← Real.norm_eq_abs, ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num)]
  refine le_trans ?_ (mul_le_mul_right hE _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun p => ?_
  rw [← ofReal_norm (deriv _ _), ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul
    (by norm_num), ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hp : s p.2 < 1
  · simp [h0 _ _ hp]
  have h3 : 1 / 2 ≤ √(w p.1 p.2 ⬝ᵥ w p.1 p.2) :=
    Real.le_sqrt_of_sq_le (by linarith [h1 p.1 p.2 (not_lt.1 hp)])
  have h4 : g p.1 p.2 = (√(w p.1 p.2 ⬝ᵥ w p.1 p.2))⁻¹ • deriv (fun t => w t p.2) p.1 :=
    funext fun i => by simp [g, hd hw, div_eq_inv_mul]
  have h5 := LargeField.abs_dotProduct_le (deriv (fun t => w t p.2) p.1)
    (deriv (fun t => w t p.2) p.1)
  have h6 : (√(w p.1 p.2 ⬝ᵥ w p.1 p.2))⁻¹ ≤ 2 := inv_le_of_inv_le₀ two_pos (by linarith)
  rw [h4, smul_dotProduct, smul_eq_mul, norm_mul, norm_mul, Real.norm_of_nonneg (hχ1 _).1,
    Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (by positivity) (hχ1 _).2).trans
    ((mul_le_mul h6 h5 (abs_nonneg _) zero_le_two).trans_eq ?_)
  ring

/-- The curl of the velocity of the one-form, times the velocity of the field divided by its length,
is bounded by the energy of the motion. -/
private theorem setIntegral_curl_velocity_le {w α : ℝ → Y → Fin 3 → ℝ}
    (hw : IsSmoothFunctionFamily w) (hα : IsSmoothFunctionFamily α)
    (hαw : ∀ t y k, frameCurl he (fun i y => α t y i) k y = w t y k)
    {s : Y → ℝ} (h0 : ∀ t y, s y < 1 → deriv (fun t => w t y) t = 0)
    (h1 : ∀ t y, 1 ≤ s y → 3 / 4 ≤ w t y ⬝ᵥ w t y) {E : ℝ} (hE0 : 0 ≤ E)
    (hE : ∫⁻ p : ℝ × Y, ‖deriv (fun t => w t p.2) p.1‖ₑ ^ 2 ∂(volume.prod (frameVolume e)) ≤
      .ofReal E) (R : ℝ) :
    ∫ p in Icc (-R) R ×ˢ univ,
      ‖fun k : Fin 3 => frameCurl he (fun i z => deriv (fun s => α s z) p.1 i) k p.2‖ *
        (‖deriv (fun t => w t p.2) p.1‖ / √(w p.1 p.2 ⬝ᵥ w p.1 p.2))
      ∂(volume.prod (frameVolume e)) ≤ 7 / 6 * E := by
  have hd {w : ℝ → Y → Fin 3 → ℝ} (hw : IsSmoothFunctionFamily w) (t : ℝ) (y : Y) (i : Fin 3) :
      deriv (fun s => w s y i) t = deriv (fun s => w s y) t i :=
    (hasDerivAt_pi.1 (hw.differentiableAt y t).hasDerivAt i).deriv
  have hc (t : ℝ) (y : Y) :
      ‖fun k : Fin 3 => frameCurl he (fun i z => deriv (fun s => α s z) t i) k y‖ =
        ‖deriv (fun s => w s y) t‖ := by
    refine congrArg norm (funext fun k => ?_)
    have h3 := LargeField.deriv_frameCurl (he := he) hα k t y
    simp only [hαw, hd hw, hd hα] at h3
    exact h3.symm
  have hab {a b : ℝ} (ha : 0 ≤ a) (hb : 6 / 7 ≤ b) : a * (a / b) ≤ 7 / 6 * a ^ 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hb (mul_nonneg ha ha)]
  refine (le_abs_self _).trans ?_
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 7 / 6 * E), ← Real.norm_eq_abs,
    ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  refine (setLIntegral_le_lintegral _ _).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num)]
  refine le_trans ?_ (mul_le_mul_right hE _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun p => ?_
  rw [← ofReal_norm (deriv _ _), ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul
    (by norm_num), ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hc p.1 p.2]
  by_cases hp : s p.2 < 1
  · simp [h0 p.1 p.2 hp]
  have h3 : 6 / 7 ≤ √(w p.1 p.2 ⬝ᵥ w p.1 p.2) :=
    Real.le_sqrt_of_sq_le (by linarith [h1 p.1 p.2 (not_lt.1 hp)])
  rw [Real.norm_of_nonneg (by positivity)]
  exact hab (norm_nonneg _) h3

end

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {A : Set M} {G₁ G₂ : ExactField o} {G : ℝ → ExactField o}
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {K κ ℓ η : ℝ} {q : ℂ → SymmetricProductSpace S g} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
  {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}

omit [MeasurableSpace M] [BorelSpace M] in
/-- Stopped fields have no divergence. -/
private theorem codifferential_stoppedField (hG : IsMovingField G A G₁ G₂) (R t : ℝ) (x : M) :
    FrameHodge.codifferential G₁.isFrame (fun k x => stoppedField G G₁ G₂ R t x k) x = 0 := by
  have h1 {E : ExactField o} (hE : E.frame = G₁.frame) :
      FrameHodge.codifferential G₁.isFrame (fun k x => E.field x k) x = 0 := by
    have h1 := E.codifferential_eq_zero x
    simpa only [hE] using h1
  have h2 {E : ExactField o} (hE : E.frame = G₁.frame) {c : M → Fin 3 → ℝ}
      (hc : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ c)
      (h0 : FrameHodge.codifferential G₁.isFrame (fun k x => c x k) x = 0) (r : ℝ) :
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun x => c x + r • (E.field x - (G t).field x)) ∧
      FrameHodge.codifferential G₁.isFrame
        (fun k x => (c x + r • (E.field x - (G t).field x)) k) x = 0 := by
    have h3 : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun x => E.field x - (G t).field x :=
      E.contMDiff.sub (G t).contMDiff
    refine ⟨hc.add ((r • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp h3), ?_⟩
    have h4 := LargeField.codifferential_add_mul (he := G₁.isFrame) E.contMDiff (G t).contMDiff
      (-1) x
    simp only [neg_one_mul, ← sub_eq_add_neg, h1 hE, h1 (hG.frame_eq t), sub_zero] at h4
    exact (LargeField.codifferential_add_mul hc h3 r x).trans (by
      rw [h0, show FrameHodge.codifferential G₁.isFrame
        (fun k x => (E.field x - (G t).field x) k) x = 0 from h4, mul_zero, add_zero])
  have h3 := h2 rfl (G t).contMDiff (h1 (hG.frame_eq t)) (Real.smoothTransition (-t - R))
  exact (h2 hG.frame_end_eq h3.1 h3.2 (Real.smoothTransition (t - R))).2

set_option maxHeartbeats 4000000 in
/-- **The flux of a solution for a guided field** through the velocity of the one-forms is nearly
that of the vacua at the single times, if the flux of the limit current is small and the motion has
a small energy. -/
theorem AlignedField.IsGuided.eventually_abs_flux_le (h : N.IsGuided K κ ℓ η q G ξ V)
    (hG : IsMovingField G A G₁ G₂) {K₁ κ₁ : ℝ} (hκ₁ : 0 < κ₁)
    (hK₁ : ∀ s x, ‖deriv (fun s => formField N.frame (G s).form x) s‖ ≤ K₁ * Real.exp (-κ₁ * |s|))
    {f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} (hf : ∀ k x, f k x = -N.frame k x)
    {v : (x : M) → TangentSpace (𝓡 3) x}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction N.isFrame v))
    (hv1 : ∀ x, direction N.isFrame v x ⬝ᵥ direction N.isFrame v x = 1) {r : ℕ → ℝ}
    {z : ℕ → ℝ → MonopoleFloer.Field M} (hz : IsLargeSequence N.isFrame v
      (fun n => stoppedField G G₁ G₂ (Real.log (r n) ^ 2)) (fun t => (G t).field) r z) {E : ℝ}
    (hE : ∀ n a b, a ≤ b →
      ∫ t in a..b, fieldNorm N.frame 0 (timeDeriv 1 (z n) t) ^ 2 ≤ E * r n)
    (hE' : ∃ E', ∀ᶠ n in atTop, ∀ s, ∫ p in Icc s (s + 1) ×ˢ univ, energyDensity N.isFrame v
      (fun t => r n • stoppedField G G₁ G₂ (Real.log (r n) ^ 2) t) (z n) p.1 p.2
        ∂(volume.prod (frameVolume N.frame)) ≤ E' * r n)
    {τ : ℕ → ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}
    (hτ : ∀ n, IsZeroForm N.isFrame v
      (fun t => r n • stoppedField G G₁ G₂ (Real.log (r n) ^ 2) t) (z n) (τ n))
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) {Λ : PathForm M →ₗ[ℝ] ℝ}
    (hΛ : TendsToCurrent N.frame (fun t => (G t).field) U τ Λ) {δ₁ δ₂ e : ℝ}
    (hδ : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → (∀ t, χ t ∈ Icc 0 1) →
      |Λ (fun s x => χ s • deriv (fun s => formField N.frame (G s).form x) s, 0)| ≤ δ₁)
    (he0 : 0 ≤ e) (he : ∫⁻ p : ℝ × M, ‖deriv (fun t => (G t).field p.2) p.1‖ₑ ^ 2
      ∂(volume.prod (frameVolume N.frame)) ≤ .ofReal e)
    (hδ' : 4 * π * δ₁ + 7 * e < δ₂) : ∀ᶠ n in (U : Filter ℕ),
      ∀ (W : ℝ → M → Fin 3 → ℝ) (σ : ℝ → M → Fin 3 → Fin 3 → ℝ),
        (∀ t, IsVacuumData N.isFrame v (stoppedField G G₁ G₂ (Real.log (r n) ^ 2) t) (W t) (σ t)) →
        |∫ t, ∫ y, -deriv (fun t => stoppedForm f G G₁ G₂ (Real.log (r n) ^ 2) t y) t ⬝ᵥ
          (starCurvature N.isFrame v (z n t).1 y - W t y) ∂frameVolume N.frame| ≤ δ₂ := by
  have hfr : G₁.frame = N.frame := (hG.frame_eq 0).symm.trans (h.frame_eq 0)
  have hfG (k : Fin 3) (x : M) : f k x = -G₁.frame k x := by rw [hf, hfr]
  have hN : Continuous fun x => N.field x ⬝ᵥ N.field x :=
    N.contMDiff.continuous.dotProduct N.contMDiff.continuous
  obtain ⟨D, hD⟩ := hG.exists_derivSize_stoppedField_le 3
  rw [hfr] at hD
  have hK {m : ℝ} : IsCompact {x | m ≤ N.field x ⬝ᵥ N.field x} :=
    (isClosed_le continuous_const hN).isCompact
  -- the fields
  have hX (t : ℝ) (x : M) (hx : ¬ 1 ≤ N.field x ⬝ᵥ N.field x) :
      deriv (fun s => formField N.frame (G s).form x) t = 0 := by
    have h1 (s : ℝ) : formField N.frame (G s).form x = formField N.frame N.form x := by
      funext k
      exact congrArg (fun L => L fun _ => N.frame k x) (h.form_eq s x fun j p hp _ hpx =>
        hx (hpx ▸ (h.isLineMap j p hp).dotProduct_self.ge))
    simp only [h1, deriv_const]
  have hF (n : ℕ) (t : ℝ) (x : M) (hx : 1 / 2 ≤ N.field x ⬝ᵥ N.field x) :
      1 / 4 ≤ stoppedField G G₁ G₂ (Real.log (r n) ^ 2) t x ⬝ᵥ
        stoppedField G G₁ G₂ (Real.log (r n) ^ 2) t x := by
    linarith [(h.stoppedField_and hG (sq_nonneg (Real.log (r n))) t x).2]
  have hdiv (R t : ℝ) (x : M) : FrameHodge.codifferential N.isFrame
      (fun k x => stoppedField G G₁ G₂ R t x k) x = 0 := by
    have h1 := codifferential_stoppedField hG R t x
    simpa only [hfr] using h1
  have hW0 (n : ℕ) (t : ℝ) (x : M) (hx : ¬ 1 ≤ N.field x ⬝ᵥ N.field x) :
      deriv (fun t => stoppedForm f G G₁ G₂ (Real.log (r n) ^ 2) t x) t = 0 := by
    have h1 := hG.norm_deriv_stoppedForm_le hfG one_pos (x := x) (K := 0) (fun s => by
      rw [hfr, hX s x hx, norm_zero, zero_mul]) (sq_nonneg (Real.log (r n))) t
    rwa [mul_zero, zero_mul, norm_le_zero_iff] at h1
  have hW (n : ℕ) : IsSmoothFunctionFamily fun t y =>
      -deriv (fun t => stoppedForm f G G₁ G₂ (Real.log (r n) ^ 2) t y) t :=
    ContMDiff.neg (hG.isSmoothFunctionFamily_stoppedForm hfG _).deriv
  have hKK' {m m' : ℝ} (hm : m < m') : {x | m' ≤ N.field x ⬝ᵥ N.field x} ⊆
      interior {x | m ≤ N.field x ⬝ᵥ N.field x} :=
    subset_interior_iff.2 ⟨{x | m < N.field x ⬝ᵥ N.field x}, isOpen_lt continuous_const hN,
      fun _ => hm.trans_le, fun _ => le_of_lt (α := ℝ)⟩
  have hr := hz.tendsto_strength
  have hlog : Tendsto (fun n => Real.log (r n) ^ 2) atTop atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp Real.tendsto_log_atTop).comp hr
  obtain ⟨E', hE'⟩ := hE'
  obtain ⟨C, hC, hmass⟩ := exists_forall_mass_le (he := N.isFrame) hv hv1 D E'
    (show (0 : ℝ) < 1 / 4 by norm_num) hK hK (hKK' (show (1 / 2 : ℝ) < 3 / 4 by norm_num))
  have hα : IsSmoothFunctionFamily fun t => formField N.frame (G t).form := by
    have h1 := hG.contMDiff_form
    rw [hfr] at h1
    exact h1
  have hsnd {w : ℝ → M → Fin 3 → ℝ} (hw : IsSmoothFunctionFamily w) :
      IsSmoothFunctionFamily fun p : ℝ × ℝ => w p.2 := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (Prod.snd : ℝ × ℝ → ℝ) := contDiff_snd.contMDiff
    have h2 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        fun q : (ℝ × ℝ) × M => (q.1.2, q.2) := (h1.comp contMDiff_fst).prodMk contMDiff_snd
    exact ContMDiff.comp (g := fun p : ℝ × M => w p.1 p.2) hw h2
  refine eventually_forall_of_forall_seq (fun n => ?_) fun A σ hA => ?_
  · obtain ⟨A, σ, h1, -⟩ := LargeField.exists_isVacuumData (W := ℝ) (e := fun _ => N.frame)
      (he := fun _ => N.isFrame) (u := fun _ => v) (LargeField.isFrameFamily_const N.isFrame)
      (LargeField.isSmoothFunctionFamily_const hv) (fun _ => hv1)
      (hD (Real.log (r n) ^ 2)).1 (hdiv _)
    exact ⟨A, σ, h1⟩
  have hflux := hz.eventually_abs_integral_vacuum_le hv hv1 hτ hU hΛ (fun n => hdiv _)
    (hK (m := 1)) (hK (m := 3 / 4)) (hKK' (by norm_num)) hκ₁ (show (0 : ℝ) < 1 / 4 by norm_num)
    (D := max D ((1 + 2 / κ₁) * K₁)) (E := max C E)
    (fun n t y => ⟨((hD _).2 t y).trans (le_max_left _ _), fun hy =>
      hF n t y ((by norm_num : (1 / 2 : ℝ) ≤ 3 / 4).trans hy)⟩)
    (Φ := fun p => (G p.2).field)
    (X := fun p y => deriv (fun s => formField N.frame (G s).form y) p.2)
    (hsnd hz.smooth_limit)
    (fun p y => by
      have h1 := (G p.2).codifferential_eq_zero y
      simpa only [h.frame_eq p.2] using h1)
    (hsnd hα.deriv) (m := fun _ => 0) (m₀ := 0) tendsto_const_nhds
    (fun R => by
      filter_upwards [hU (hlog.eventually_gt_atTop R)] with n hn t ht
      have h1 := Real.smoothTransition.zero_of_nonpos (x := t - Real.log (r n) ^ 2)
        (by linarith [ht.2])
      have h2 := Real.smoothTransition.zero_of_nonpos (x := -t - Real.log (r n) ^ 2)
        (by linarith [ht.1])
      funext x
      simp [stoppedField, h1, h2])
    (by
      filter_upwards [hU hE', hU (hr.eventually_ge_atTop C)] with n h1 h2 s
      exact (hmass h2 (hD _).1 (fun t x => ⟨(hD _).2 t x, hF n t x⟩) (hz.isFlowOn n) h1 s).trans
        (le_max_left _ _))
    (by
      filter_upwards [hU (hr.eventually_ge_atTop 0)] with n hn R
      exact (setIntegral_velocity_le N.isFrame (hz.isFlowOn n).1 (hE n) (-R) R).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hn))
    hA hW
  apply hflux
  · intro R
    filter_upwards [hU (hlog.eventually_gt_atTop R)] with n hn t ht
    funext y
    have h1 : (fun t => stoppedForm f G G₁ G₂ (Real.log (r n) ^ 2) t y) =ᶠ[𝓝 t]
        fun s => -formField N.frame (G s).form y := by
      filter_upwards [(continuous_abs.tendsto t).eventually_lt_const ((abs_le.2 ht).trans_lt hn)]
        with s hs
      rw [stoppedForm_of_abs_le hfG _ _ hs.le, hfr]
    change -deriv (fun t => stoppedForm f G G₁ G₂ (Real.log (r n) ^ 2) t y) t =
      deriv (fun s => formField N.frame (G s).form y) t
    rw [h1.deriv_eq, deriv.fun_neg, neg_neg]
  · intro n t y hy
    exact neg_eq_zero.2 (hW0 n t y hy)
  · intro n t y
    rw [norm_neg]
    exact (hG.norm_deriv_stoppedForm_le hfG hκ₁ (fun s => hfr ▸ hK₁ s y) (sq_nonneg _) t).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  · intro χ h1 h2 h3
    exact hδ χ h1 h2 h3
  · intro R
    refine setIntegral_curl_velocity_le (he := N.isFrame) (w := fun t => (G t).field)
      (α := fun t => formField N.frame (G t).form) (s := fun x => N.field x ⬝ᵥ N.field x)
      hz.smooth_limit hα (fun t y k =>
        frameCurl_eq_of_extDeriv_apply (G t).isSmoothForm (h.frame_eq t ▸ (G t).extDeriv_apply) k y)
      (fun t y (hy : N.field y ⬝ᵥ N.field y < 1) => ?_)
      (fun t y (hy : 1 ≤ N.field y ⬝ᵥ N.field y) => ?_) he0 he R
    · have h4 (s : ℝ) : (G s).field y = N.field y :=
        (h.field_eq_or s y).resolve_right fun h5 => hy.ne h5.1
      simp only [h4, deriv_const]
    · obtain h4 | h4 := h.field_eq_or t y
      · rw [h4]
        linarith
      · have h5 : 0 ≤ ((G t).field y - N.field y) ⬝ᵥ ((G t).field y - N.field y) :=
          Finset.sum_nonneg fun _ _ => mul_self_nonneg _
        rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (N.field y), h4.1] at h5
        linarith [h4.2]
  · linarith

end SeibergWitten.HeegaardPlug
