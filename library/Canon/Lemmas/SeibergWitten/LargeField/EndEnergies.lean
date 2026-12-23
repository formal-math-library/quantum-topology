/-
The energies at the two ends of a solution for a large perturbation.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.UpperEnergy
import Canon.Lemmas.SeibergWitten.LargeField.BrokenTrajectories
import Canon.Lemmas.SeibergWitten.LargeField.SlowMass

/-!
# Energies at the ends of trajectories

We consider solutions of the Seiberg-Witten equations on the product of the line with a contact
three-manifold, for perturbations that tend to infinity. Let them be near closed orbits far up, and
let their energy be at most a multiple of the perturbation. Then the integral of the connection over
the Reeb field far up is at most that far down, up to a small number.

## Main results

* `SeibergWitten.LargeField.abs_integral_dotProduct_sub_le`: the integral at one time and over an
  interval.
* `SeibergWitten.LargeField.eventually_integral_le_of_integral_le`: paths of finite energy.
* `SeibergWitten.LargeField.eventually_integral_dotProduct_le`: the integrals at the ends.
-/

open EmbeddedContact Filter Manifold Manifold3 MeasureTheory FurtherProofs.MonopoleKnot Set
open SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}
  [MeasurableSpace Y] [BorelSpace Y]

/-- The integral of a connection at one time is near the integral over the next interval. -/
theorem abs_integral_dotProduct_sub_le
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hv : Continuous v)
    (hv1 : ∀ y, v y ⬝ᵥ v y = 1) {a : ℝ → Y → Fin 3 → ℝ} (ha : IsSmoothFunctionFamily a) {κ : ℝ}
    (hκ : 0 < κ) (s : ℝ) :
    |(∫ y, a s y ⬝ᵥ v y ∂frameVolume e) - ∫ t in s..(s + 1), ∫ y, a t y ⬝ᵥ v y ∂frameVolume e| ≤
      κ * (frameVolume e).real univ + κ⁻¹ * ∫ t in s..(s + 1), ∫ y,
        ‖imQ fun k => deriv (fun s => a s y k) t‖ ^ 2 ∂frameVolume e := by
  have hak (k : Fin 3) : IsSmoothFunctionFamily fun t y => a t y k :=
    ha.clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k)
  let F : C(ℝ × Y, ℝ) := ⟨fun p => a p.1 p.2 ⬝ᵥ v p.2,
    ha.continuous.dotProduct (hv.comp continuous_snd)⟩
  let F' : C(ℝ × Y, ℝ) := ⟨fun p => (fun k => deriv (fun s => a s p.2 k) p.1) ⬝ᵥ v p.2,
    (continuous_pi fun k => (hak k).deriv.continuous).dotProduct (hv.comp continuous_snd)⟩
  let A : C(ℝ × Y, ℝ) := ⟨fun p => ‖imQ fun k => deriv (fun s => a s p.2 k) p.1‖ ^ 2,
    (imQCLM.continuous.comp (continuous_pi fun k => (hak k).deriv.continuous)).norm.pow 2⟩
  have h1 (t : ℝ) (y : Y) : HasDerivAt (fun s => F (s, y)) (F' (t, y)) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
      ((hak k).differentiableAt y t).hasDerivAt.mul_const (v y k)
  have h2 (t : ℝ) (y : Y) : |F' (t, y)| ≤ κ * 1 + κ⁻¹ * A (t, y) := by
    set w : Fin 3 → ℝ := fun k => deriv (fun s => a s y k) t
    have h3 : (w ⬝ᵥ v y) ^ 2 ≤ ‖imQ w‖ ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (v y)
      rw [norm_sq_imQ]
      refine this.trans_eq ?_
      have h4 : ∑ k, v y k ^ 2 = 1 := (Finset.sum_congr rfl fun k _ => sq _).trans (hv1 y)
      rw [h4, mul_one]
    have h4 := abs_le_of_sq_le_sq h3 (norm_nonneg _)
    refine h4.trans (le_of_mul_le_mul_left ?_ hκ)
    change κ * ‖imQ w‖ ≤ κ * (κ * 1 + κ⁻¹ * ‖imQ w‖ ^ 2)
    rw [mul_add, mul_inv_cancel_left₀ hκ.ne']
    nlinarith [sq_nonneg (κ - ‖imQ w‖), sq_nonneg κ, sq_nonneg ‖imQ w‖]
  set f : ℝ → ℝ := fun t => ∫ y, F (t, y) ∂frameVolume e with hf
  set K : ℝ := slabIntegral he univ s (s + 1) (κ • 1 + κ⁻¹ • A) with hK
  have h3 (t : ℝ) : HasDerivAt f (∫ y, F' (t, y) ∂frameVolume e) t := by
    simpa only [setIntegral_univ] using hasDerivAt_setIntegral_frameVolume he univ h1 t
  have h4 (t : ℝ) (ht : t ∈ Icc s (s + 1)) : |f t - f s| ≤ K := by
    have h5 := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) (a := s) (b := t)
      (fun t _ => h3 t) (by
        simpa only [setIntegral_univ] using
          (continuous_setIntegral_frameVolume he univ F').intervalIntegrable s t)
    rw [← h5, ← slabIntegral_univ (he := he)]
    refine (abs_slabIntegral_le (G := κ • 1 + κ⁻¹ • A) MeasurableSet.univ ht.1
      fun t _ y _ => h2 t y).trans ?_
    exact slabIntegral_le_of_subset MeasurableSet.univ le_rfl ht.1 ht.2 fun t _ y _ =>
      add_nonneg (mul_nonneg hκ.le zero_le_one) (mul_nonneg (inv_nonneg.2 hκ.le) (sq_nonneg _))
  have h5 : f s - ∫ t in s..(s + 1), f t = ∫ t in s..(s + 1), (f s - f t) := by
    rw [intervalIntegral.integral_sub]
    · simp
    · exact intervalIntegrable_const
    · simpa only [setIntegral_univ] using
        (continuous_setIntegral_frameVolume he univ F).intervalIntegrable s (s + 1)
  change |f s - ∫ t in s..(s + 1), f t| ≤ _
  rw [h5, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K) fun t ht => ?_).trans_eq ?_
  · rw [uIoc_of_le (by linarith)] at ht
    rw [norm_sub_rev]
    exact h4 t ⟨ht.1.le, ht.2⟩
  · rw [hK, map_add, map_smul, map_smul, slabIntegral_one, slabIntegral_univ, add_sub_cancel_left,
      abs_one, mul_one, one_mul]
    rfl

/-- **Paths of finite energy** slow down at both ends. -/
theorem eventually_integral_le_of_integral_le
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {z : ℝ → MonopoleFloer.Field Y}
    (hz : MonopoleFloer.IsSmoothFamily z) {r E : ℝ} (hr : 1 ≤ r)
    (h : ∀ a b, a ≤ b → ∫ t in a..b, ∫ y, (‖imQ fun k => deriv (fun s => (z s).1 y k) t‖ ^ 2 +
      r * ‖deriv (fun s => (z s).2 y) t‖ ^ 2) ∂frameVolume e ≤ E) {l : Filter ℝ}
    (hl : l = atBot ∨ l = atTop) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ s in l,
      ∫ t in s..(s + 1), ∫ y, ‖imQ fun k => deriv (fun s => (z s).1 y k) t‖ ^ 2 ∂frameVolume e ≤ δ ∧
        ∫ t in s..(s + 1), ∫ y, ‖deriv (fun s => (z s).2 y) t‖ ∂frameVolume e ≤ δ := by
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.2
  let A : C(ℝ × Y, ℝ) := ⟨fun p => ‖imQ fun k => deriv (fun s => (z s).1 p.2 k) p.1‖ ^ 2,
    (imQCLM.continuous.comp (continuous_pi fun k => (ha.clm_comp (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 3 => ℝ) k)).deriv.continuous)).norm.pow 2⟩
  let F : C(ℝ × Y, ℝ) := ⟨fun p => ‖deriv (fun s => (z s).2 p.2) p.1‖, hφ.deriv.continuous.norm⟩
  let G : C(ℝ × Y, ℝ) := ⟨fun p => A p + r * F p ^ 2,
    A.continuous.add (continuous_const.mul (F.continuous.pow 2))⟩
  have hA0 (p : ℝ × Y) : 0 ≤ A p := sq_nonneg _
  have hG0 (p : ℝ × Y) : 0 ≤ G p := add_nonneg (hA0 p) (by positivity)
  set V := (frameVolume e).real univ
  have hV : 0 ≤ V := measureReal_nonneg
  have hκ : 0 < δ / (2 * (V + 1)) := by positivity
  set κ := δ / (2 * (V + 1))
  have h1 : Tendsto (fun s => ∫ t in s..(s + 1), ∫ y, G (t, y) ∂frameVolume e) l (𝓝 0) := by
    have h2 := tendsto_integral_add_one
      (MonopoleFloer.continuous_integral_frameVolume he G.continuous)
      (fun t => integral_nonneg fun y => hG0 (t, y)) h
    rcases hl with rfl | rfl
    exacts [h2.1, h2.2]
  filter_upwards [h1.eventually_le_const (lt_min hδ (by positivity : 0 < κ * (δ / 2)))] with s hs
  rw [← slabIntegral_univ (he := he) G] at hs
  have h2 : slabIntegral he univ s (s + 1) A ≤ slabIntegral he univ s (s + 1) G :=
    slabIntegral_mono MeasurableSet.univ (by linarith) fun t _ y _ =>
      le_add_of_nonneg_right (by positivity)
  have h3 : slabIntegral he univ s (s + 1) F ≤
      slabIntegral he univ s (s + 1) (κ • 1 + κ⁻¹ • G) := by
    refine slabIntegral_mono MeasurableSet.univ (by linarith) fun t _ y _ => ?_
    change F (t, y) ≤ κ * 1 + κ⁻¹ * (A (t, y) + r * F (t, y) ^ 2)
    refine le_of_mul_le_mul_left ?_ hκ
    rw [mul_add, mul_inv_cancel_left₀ hκ.ne']
    nlinarith [hA0 (t, y), sq_nonneg (κ - F (t, y)), sq_nonneg (F (t, y))]
  rw [map_add, map_smul, map_smul, slabIntegral_one, add_sub_cancel_left, one_mul, smul_eq_mul,
    smul_eq_mul] at h3
  refine ⟨((slabIntegral_univ A).symm.trans_le h2).trans (hs.trans (min_le_left _ _)),
    (slabIntegral_univ F).symm.trans_le (h3.trans ?_)⟩
  have h4 : κ⁻¹ * slabIntegral he univ s (s + 1) G ≤ δ / 2 :=
    (inv_mul_le_iff₀ hκ).2 (hs.trans (min_le_right _ _))
  have h5 : V * κ ≤ δ / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  linarith

variable [T2Space Y]

/-- **The integral of the connection along the Reeb field** is at the upper end at most that at the
lower end, up to a small number. -/
theorem eventually_integral_dotProduct_le
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (hb0 : ∀ y, FrameHodge.codifferential he (fun k x => b x k) y = 0) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {z : ℕ → ℝ → MonopoleFloer.Field Y}
    (hz : ∀ n, IsPath he u v b (r n) (z n))
    (hB : ∀ n, ∃ B, ∀ t y, ‖(z n t).2 y‖ ≤ B ∧
      gradientNorm he u (fun t => (z n t).1) (fun t => (z n t).2) t y ≤ B) {D : ℝ}
    (hD : ∀ n a b, a ≤ b → ∫ t in a..b, ∫ y,
      (‖imQ fun k => deriv (fun s => (z n s).1 y k) t‖ ^ 2 +
        r n * ‖deriv (fun s => (z n s).2 y) t‖ ^ 2) ∂frameVolume e ≤ D * r n)
    {τ : ℕ → ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}
    (hτ : ∀ n, IsWindingForm he u v (z n) (τ n)) {c : ℕ → (ℂ → ℝ × Y) → ℤ}
    (hc : ∀ n, IsDiscCount (smallSet he u v (z n)) (c n) ∧
      IsCountingForm (smallSet he u v (z n)) (c n) (τ n)) {ι : Type*} [Fintype ι]
    {T : ι → LinearTube e} (hT : ∀ i, (T i).IsAdapted he u v b)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hα : IsReebFrame o he α v) {L : ℝ} (hnd : IsNondegenerateBelow α L) {p : ι → ℕ}
    (hpL : ∑ i, p i * (T i).period < L) {Λ : ℝ}
    (hp : ∀ δ : ℝ, 0 < δ → (∀ i, δ < (T i).radius) → ∀ᶠ n in atTop, ∀ᶠ s in atTop,
      IsNearOrbits T p δ (alphaPath he u v (z n) s) ∧ |∫ y, (fun k => α y fun _ => e k y) ⬝ᵥ
        MonopoleFloer.starCurvature he u (z n s).1 y ∂frameVolume e| ≤ Λ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ s in atBot, ∀ᶠ s' in atTop, ∫ y, (z n s').1 y ⬝ᵥ v y ∂frameVolume e ≤
      (∫ y, (z n s).1 y ⬝ᵥ v y ∂frameVolume e) + ε := by
  have hD' (n : ℕ) (s : ℝ) := hD n s (s + 1) (by linarith)
  obtain ⟨P, hP, hPp, hPT, b₁, hb₁⟩ := exists_forall_tendstoCurve hdir hn hb hr hz hB hD' hτ hc hT
    hd hb0 hα 1 (p := p) (Λ := Λ) (by simpa using hp)
  have hR (i : ι) (t : ℝ) : Manifold3.IsReebVector α (T i (t, 0)) (e 0 (T i (t, 0))) := by
    simpa [(hT i).field_eq (t, 0) (by simpa using (T i).radius_pos), Fin.sum_univ_three]
      using hα.isReebVector (T i (t, 0))
  have hL : action α P < L := by
    rw [action_eq_sum_period (T := T) hα.isContactForm hd hR hPT]
    simpa only [hPp] using hpL
  set δ := ε / 200
  have hδ : 0 < δ := by positivity
  have h1 {δ : ℝ} (hδ : 0 < δ) := eventually_forall_abs_slabEnergy_sub_le hα.orientation
    hα.isContactForm (isTamedStructure_leftMul hα) (fun n => (hc n).2) (P := fun n t => b₁ n ≤ t)
    (fun n => ⟨_, le_rfl⟩) hP (fun b hb => hb₁ b (by simpa using hb)) hδ
  have h2 := eventually_forall_slabEnergy_le hα.orientation hα.isContactForm
    (isTamedStructure_leftMul hα) (fun n => (hc n).1) (fun n => (hc n).2) hnd
    (fun φ a B hφ h => isThickFormAt_of_abs_slabEnergy_le hdir hn hb hb0
      (hr.comp hφ.tendsto_atTop) (fun n => hz (φ n)) (fun n => hB (φ n)) (fun n => hD' (φ n))
      (fun n => hτ (φ n)) hα h) hL (fun δ hδ => (h1 hδ).mono fun n hn =>
        (eventually_ge_atTop (b₁ n)).mono fun t ht => by linarith [(abs_le.1 (hn t ht)).2]) hδ
  obtain ⟨c₀, C, hC, h3⟩ := exists_abs_slabEnergy_add_sub_le_add (he := he) hdir hn hb hb0 hα D
    (action α P + δ)
  have hC' : Tendsto (fun n => C / √(r n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hr)
  set V := (frameVolume e).real univ
  have hV : 0 ≤ V := measureReal_nonneg
  have hκ : 0 < δ / (2 * (V + 1)) := by positivity
  set κ := δ / (2 * (V + 1))
  filter_upwards [h1 hδ, h2, hr.eventually_ge_atTop C, hr.eventually_ge_atTop 1,
    hC'.eventually_le_const hδ] with n hn1 hn2 hn3 hn4 hn5
  obtain ⟨B, hB⟩ := hB n
  have h4 {l : Filter ℝ} (hl : l = atBot ∨ l = atTop) : ∀ᶠ s in l, |slabEnergy e α (τ n) s +
      (4 * Real.pi)⁻¹ * (∫ y, (z n s).1 y ⬝ᵥ v y ∂frameVolume e) - c₀| ≤ 3 * δ := by
    filter_upwards [eventually_integral_le_of_integral_le he (hz n).smooth hn4 (hD n) hl
      (lt_min one_pos (lt_min (div_pos hδ hC) (by positivity : 0 < κ * (δ / 2))))] with s hs
    have h5 := h3 (r n) hn3 (z n) B (hz n) (fun t y => (hB t y).1) (hD' n) (τ n) (hτ n) s (hn2 s)
      (hs.1.trans (min_le_left _ _))
    have h6 := mul_le_mul_of_nonneg_left (hs.2.trans ((min_le_right _ _).trans (min_le_left _ _)))
      hC.le
    rw [mul_div_cancel₀ _ hC.ne'] at h6
    have h7 := abs_integral_dotProduct_sub_le he hα.contMDiff.continuous hα.dotProduct_self
      (a := fun t => (z n t).1) (hz n).smooth.1 hκ s
    have h8 := (inv_mul_le_iff₀ hκ).2 (hs.1.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h9 : κ * V ≤ δ / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    set W := ∫ t in s..(s + 1), ∫ y, (z n t).1 y ⬝ᵥ v y ∂frameVolume e
    set I := ∫ y, (z n s).1 y ⬝ᵥ v y ∂frameVolume e
    have h10 : |I - W| ≤ δ := by linarith
    have h11 : (4 * Real.pi)⁻¹ * |I - W| ≤ δ := by
      rw [inv_mul_le_iff₀ (by positivity)]
      nlinarith [Real.pi_gt_three]
    rw [show slabEnergy e α (τ n) s + (4 * Real.pi)⁻¹ * I - c₀ = slabEnergy e α (τ n) s +
      (4 * Real.pi)⁻¹ * W - c₀ + (4 * Real.pi)⁻¹ * (I - W) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by positivity : 0 < (4 * Real.pi)⁻¹)]
    linarith
  filter_upwards [h4 (.inl rfl)] with s hs
  filter_upwards [h4 (.inr rfl), eventually_ge_atTop (b₁ n)] with s' hs' hs''
  have h5 := (abs_le.1 (hn1 s' hs'')).1
  have h6 := hn2 s
  have h7 := (abs_le.1 hs).1
  have h8 := (abs_le.1 hs').2
  generalize ∫ y, (z n s).1 y ⬝ᵥ v y ∂frameVolume e = I at h7 ⊢
  generalize ∫ y, (z n s').1 y ⬝ᵥ v y ∂frameVolume e = I' at h8 ⊢
  have h9 : (4 * Real.pi)⁻¹ * (I' - I) ≤ 8 * δ := by linarith
  rw [inv_mul_le_iff₀ (by positivity)] at h9
  have h10 : Real.pi * δ ≤ 4 * δ := mul_le_mul_of_nonneg_right Real.pi_le_four hδ.le
  have h11 : ε = 200 * δ := (mul_div_cancel₀ ε (by norm_num)).symm
  linarith

end SeibergWitten.LargeField
