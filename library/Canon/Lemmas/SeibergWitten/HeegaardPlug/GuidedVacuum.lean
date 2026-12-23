/-
The flux of a solution for a guided field and that of the vacua.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedFlux
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RigidEnergy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripAngle
import Canon.Lemmas.SeibergWitten.MovingPath.VacuumTails

/-!
# The flux of a solution and that of the vacua

A field that follows a holomorphic disc is stopped at late times. We consider solutions for larger
and larger multiples of it, and the fluxes of their curvatures through the velocity of the one-forms
of the field. They are near those of the vacua of the field, if the flux of the limit current is
small and the field moves little.

This holds for the fields between the stopped field and its late end, too.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.eventually_abs_integral_vacuum_le`
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField SeibergWitten.MovingPath SeibergWitten.VortexSurface
open scoped ContDiff ENNReal Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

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
/-- The vectors between the values of a moving field and its late end. -/
private theorem IsMovingField.lineMap_mem (hG : IsMovingField G A G₁ G₂) {x : M}
    {v : M → Fin 3 → ℝ} (hv : v x ∈ closedConvexHull ℝ (range fun s => (G s).field x)) {c : ℝ}
    (hc : c ∈ Icc 0 1) : AffineMap.lineMap G₂.field v c x ∈
      closedConvexHull ℝ (range fun s => (G s).field x) := by
  rw [AffineMap.pi_lineMap_apply]
  exact convex_closedConvexHull.lineMap_mem (isClosed_closedConvexHull.mem_of_tendsto
    (hG.isSteady.2 x).2 (.of_forall fun s => subset_closedConvexHull (mem_range_self s))) hv hc

/-- The velocity of the one-forms has a small curl, if the field moves little. -/
private theorem AlignedField.IsGuided.integral_curl_mul_le (h : N.IsGuided K κ ℓ η q G ξ V)
    (hG : IsMovingField G A G₁ G₂) {c : ℝ} (hc : c ∈ Icc 0 1) {S : ℝ} (hS : 0 ≤ S)
    (hGS : ∫⁻ p : ℝ × M, ‖deriv (fun t => (G t).field p.2) p.1‖ₑ ^ 2
      ∂(volume.prod (frameVolume N.frame)) ≤ ENNReal.ofReal S) (s : Set (ℝ × M)) :
    ∫ p in s, ‖fun k => frameCurl N.isFrame
        (fun k y => (c • deriv (fun s => formField N.frame (G s).form y) p.1) k) k p.2‖ *
        (‖deriv (fun t => AffineMap.lineMap G₂.field (G t).field c p.2) p.1‖ /
          √(AffineMap.lineMap G₂.field (G p.1).field c p.2 ⬝ᵥ
            AffineMap.lineMap G₂.field (G p.1).field c p.2))
          ∂(volume.prod (frameVolume N.frame)) ≤ 2 * S := by
  have hfr : G₁.frame = N.frame := (hG.frame_eq 0).symm.trans (h.frame_eq 0)
  have hform : IsSmoothFunctionFamily fun t => formField N.frame (G t).form :=
    hfr ▸ hG.contMDiff_form
  have hfield : IsSmoothFunctionFamily fun t => (G t).field := hG.isSteady.1.contMDiff
  have hcurl (t : ℝ) (x : M) : (fun k => frameCurl N.isFrame
      (fun k y => (c • deriv (fun s => formField N.frame (G s).form y) t) k) k x) =
        c • deriv (fun t => (G t).field x) t := by
    have h1 (s : ℝ) (k : Fin 3) :
        frameCurl N.isFrame (fun k y => formField N.frame (G s).form y k) k x = (G s).field x k :=
      frameCurl_eq_of_extDeriv_apply (G s).isSmoothForm (h.frame_eq s ▸ (G s).extDeriv_apply) k x
    funext k
    rw [Pi.smul_apply, ← (hasDerivAt_pi.1 (hfield.differentiableAt x t).hasDerivAt k).deriv]
    simp only [← h1]
    rw [deriv_frameCurl hform k t x]
    have h2 := frameCurl_add_mul (he := N.isFrame) (hform.deriv.contMDiff t)
      (hform.deriv.contMDiff t) (c - 1) k x
    have h3 (a : ℝ) : a + (c - 1) * a = c * a := by ring
    simp only [h3] at h2
    refine h2.trans (congrArg (c * ·) (congrArg (fun a => frameCurl N.isFrame a k x)
      (funext₂ fun k y => (hasDerivAt_pi.1 (hform.differentiableAt y t).hasDerivAt k).deriv.symm)))
  have hderiv (t : ℝ) (x : M) : deriv (fun t => AffineMap.lineMap G₂.field (G t).field c x) t =
      c • deriv (fun t => (G t).field x) t := by
    simp only [AffineMap.pi_lineMap_apply, AffineMap.lineMap_apply_module]
    rw [deriv_const_add, deriv_fun_const_smul _ (hfield.differentiableAt x t)]
  have hle (p : ℝ × M) : ‖c • deriv (fun t => (G t).field p.2) p.1‖ *
      (‖c • deriv (fun t => (G t).field p.2) p.1‖ /
        √(AffineMap.lineMap G₂.field (G p.1).field c p.2 ⬝ᵥ
          AffineMap.lineMap G₂.field (G p.1).field c p.2)) ≤
        2 * ‖deriv (fun t => (G t).field p.2) p.1‖ ^ 2 := by
    by_cases h1 : N.field p.2 ⬝ᵥ N.field p.2 = 1
    · have h5 := h.dotProduct_self_le_of_mem (hG.lineMap_mem (v := (G p.1).field) (x := p.2)
        (subset_closedConvexHull (mem_range_self p.1)) hc)
      rw [h1] at h5
      have h6 : 1 / 2 ≤ √(AffineMap.lineMap G₂.field (G p.1).field c p.2 ⬝ᵥ
          AffineMap.lineMap G₂.field (G p.1).field c p.2) := Real.le_sqrt_of_sq_le (by linarith)
      have h7 : ‖c • deriv (fun t => (G t).field p.2) p.1‖ ≤
          ‖deriv (fun t => (G t).field p.2) p.1‖ := by
        rw [norm_smul, Real.norm_of_nonneg hc.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hc.2
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg (c • deriv (fun t => (G t).field p.2) p.1),
        sq_nonneg ‖deriv (fun t => (G t).field p.2) p.1‖]
    · have h2 (t : ℝ) : (G t).field p.2 = N.field p.2 :=
        (h.field_eq_or t p.2).resolve_right fun h2 => h1 h2.1
      simp [h2]
  have h3 := mul_le_mul_right hGS 2
  rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top] at h3
  simp only [hcurl, hderiv]
  refine (Real.le_norm_self _).trans ((norm_integral_le_lintegral_norm _).trans
    (ENNReal.toReal_le_of_le_ofReal (b := 2 * S) (by positivity)
      ((setLIntegral_le_lintegral _ _).trans ((lintegral_mono fun p => ?_).trans
        (h3.trans_eq ?_)))))
  · rw [Real.norm_of_nonneg (by positivity)]
    refine (ENNReal.ofReal_le_ofReal (hle p)).trans_eq ?_
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
      ENNReal.ofReal_ofNat]
  · rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

/-- **The flux of a solution for a guided field** and that of the vacua, through the velocity of the
one-forms, are nearly the same, if that of the limit current is small and the field moves little.
The fields `u n` are between the stopped field and its end. -/
theorem AlignedField.IsGuided.eventually_abs_integral_vacuum_le (h : N.IsGuided K κ ℓ η q G ξ V)
    (hG : IsMovingField G A G₁ G₂) {K₁ κ₁ : ℝ} (hκ₁ : 0 < κ₁)
    (hK₁ : ∀ s x, ‖deriv (fun s => formField N.frame (G s).form x) s‖ ≤ K₁ * Real.exp (-κ₁ * |s|))
    {v : (x : M) → TangentSpace (𝓡 3) x}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction N.isFrame v))
    (hv1 : ∀ x, direction N.isFrame v x ⬝ᵥ direction N.isFrame v x = 1) {r m : ℕ → ℝ} {m₀ : ℝ}
    (hm : ∀ n, m n ∈ Icc 0 1) (hm₀ : Tendsto m atTop (𝓝 m₀)) {u : ℕ → ℝ → M → Fin 3 → ℝ}
    (hu : ∀ n t, u n t =
      AffineMap.lineMap G₂.field (stoppedField G G₁ G₂ (Real.log (r n) ^ 2) t) (m n))
    {z : ℕ → ℝ → MonopoleFloer.Field M} (hz : IsLargeSequence N.isFrame v u
      (fun t => AffineMap.lineMap G₂.field (G t).field m₀) r z) {E : ℝ}
    (hE : ∀ n a b, a ≤ b →
      ∫ t in a..b, fieldNorm N.frame 0 (timeDeriv 1 (z n) t) ^ 2 ≤ E * r n) {E' : ℝ}
    (hE' : ∀ᶠ n in atTop, ∀ s, ∫ p in Icc s (s + 1) ×ˢ univ, energyDensity N.isFrame v
      (fun t => r n • u n t) (z n) p.1 p.2 ∂(volume.prod (frameVolume N.frame)) ≤ E' * r n)
    {τ : ℕ → ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}
    (hτ : ∀ n, IsZeroForm N.isFrame v (fun t => r n • u n t) (z n) (τ n))
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) {Λ : PathForm M →ₗ[ℝ] ℝ}
    (hΛ : TendsToCurrent N.frame (fun t => AffineMap.lineMap G₂.field (G t).field m₀) U τ Λ)
    {W : ℕ → ℝ → M → Fin 3 → ℝ} {σ : ℕ → ℝ → M → Fin 3 → Fin 3 → ℝ}
    (hW : ∀ n t, IsVacuumData N.isFrame v (u n t) (W n t) (σ n t)) {δ₁ S δ₂ : ℝ}
    (hδ : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → (∀ t, χ t ∈ Icc 0 1) →
      |Λ (fun s x => χ s • deriv (fun s => formField N.frame (G s).form x) s, 0)| ≤ δ₁)
    (hS : 0 ≤ S) (hGS : ∫⁻ p : ℝ × M, ‖deriv (fun t => (G t).field p.2) p.1‖ₑ ^ 2
      ∂(volume.prod (frameVolume N.frame)) ≤ ENNReal.ofReal S)
    (hδ' : 4 * π * δ₁ + 12 * S < δ₂) : ∀ᶠ n in (U : Filter ℕ),
      m n * |∫ t, ∫ y, deriv (fun t => stoppedForm N.frame G G₁ G₂ (Real.log (r n) ^ 2) t y) t ⬝ᵥ
        (starCurvature N.isFrame v (z n t).1 y - W n t y) ∂frameVolume N.frame| ≤ δ₂ := by
  have hfr : G₁.frame = N.frame := (hG.frame_eq 0).symm.trans (h.frame_eq 0)
  obtain ⟨f, hf⟩ : ∃ f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x, ∀ k x, f k x = -G₁.frame k x :=
    ⟨_, fun _ _ => rfl⟩
  have hfN (R t : ℝ) (x : M) :
      stoppedForm N.frame G G₁ G₂ R t x = -stoppedForm f G G₁ G₂ R t x := by
    rw [stoppedForm_opposite hf, neg_neg, hfr]
  have hN : Continuous fun x => N.field x ⬝ᵥ N.field x :=
    N.contMDiff.continuous.dotProduct N.contMDiff.continuous
  have hr := hz.tendsto_strength
  have hm₀' : m₀ ∈ Icc (0 : ℝ) 1 := isClosed_Icc.mem_of_tendsto hm₀ (.of_forall hm)
  have hfield : IsSmoothFunctionFamily fun t => (G t).field := hG.isSteady.1.contMDiff
  have hform : IsSmoothFunctionFamily fun t => formField N.frame (G t).form :=
    hfr ▸ hG.contMDiff_form
  have hG₂ {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] :
      IsSmoothFunctionFamily fun _ : Q => G₂.field := G₂.contMDiff.comp contMDiff_snd
  obtain ⟨D₀, hD₀⟩ := hG.exists_derivSize_stoppedField_le 3
  obtain ⟨D₂, -, hD₂⟩ := exists_derivSize_const_le N.isFrame G₂.contMDiff 3
  rw [hfr] at hD₀
  -- the fields
  have hline (u : M → Fin 3 → ℝ) (b : ℝ) (x : M) :
      AffineMap.lineMap G₂.field u b x = (1 - b) • G₂.field x + b • u x := by
    rw [AffineMap.pi_lineMap_apply, AffineMap.lineMap_apply_module]
  have hux (n : ℕ) (t : ℝ) (x : M) : u n t x = (1 - m n) • G₂.field x +
      m n • stoppedField G G₁ G₂ (Real.log (r n) ^ 2) t x := by
    rw [hu, hline]
  have huD (n : ℕ) : IsSmoothFunctionFamily (u n) ∧
      ∀ t x, derivSize N.frame 3 (u n) t x ≤ D₂ + D₀ := by
    obtain ⟨h1, h2⟩ := hD₀ (Real.log (r n) ^ 2)
    have h3 : u n = fun t x => (1 - m n) • G₂.field x +
        m n • stoppedField G G₁ G₂ (Real.log (r n) ^ 2) t x := funext₂ (hux n)
    have h4 {a D : ℝ} {f : ℝ → M → Fin 3 → ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
        (hf : IsSmoothFunctionFamily f) (hfD : ∀ t x, derivSize N.frame 3 f t x ≤ D) (t : ℝ)
        (x : M) : derivSize N.frame 3 (fun t x => a • f t x) t x ≤ D := by
      refine (derivSize_clm_le N.isFrame (a • .id ℝ (Fin 3 → ℝ)) 3 hf t x).trans
        ((mul_le_of_le_one_left (derivSize_nonneg _ _ _ _) ?_).trans (hfD t x))
      rw [norm_smul, Real.norm_of_nonneg ha.1]
      exact mul_le_one₀ ha.2 (norm_nonneg _) ContinuousLinearMap.norm_id_le
    rw [h3]
    exact ⟨(hG₂.const_smul _).add (h1.const_smul _), fun t x =>
      (derivSize_add_le N.isFrame 3 (hG₂.const_smul _) (h1.const_smul _) t x).trans (add_le_add
        (h4 ⟨sub_nonneg.2 (hm n).2, sub_le_self _ (hm n).1⟩ hG₂ hD₂ t x) (h4 (hm n) h1 h2 t x))⟩
  have hF (n : ℕ) (t : ℝ) (x : M) (hx : 1 / 2 ≤ N.field x ⬝ᵥ N.field x) :
      1 / 4 ≤ u n t x ⬝ᵥ u n t x := by
    have h1 := h.dotProduct_self_le_of_mem (x := x) (hG.lineMap_mem (hG.stoppedField_mem
      convex_closedConvexHull isClosed_closedConvexHull (fun s => subset_closedConvexHull
        (mem_range_self s)) (sq_nonneg (Real.log (r n))) t) (hm n))
    rw [← hu] at h1
    linarith
  have hE0 {E : ExactField o} (hE : E.frame = N.frame) (x : M) :
      FrameHodge.codifferential N.isFrame (fun k y => E.field y k) x = 0 := by
    have h1 := E.codifferential_eq_zero x
    simp only [hE] at h1
    exact h1
  have hdiv (b : ℝ) {u : M → Fin 3 → ℝ} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ u)
      (hu0 : ∀ x, FrameHodge.codifferential N.isFrame (fun k y => u y k) x = 0) (x : M) :
      FrameHodge.codifferential N.isFrame
        (fun k y => AffineMap.lineMap G₂.field u b y k) x = 0 := by
    have h1 := codifferential_add_mul (he := N.isFrame) G₂.contMDiff G₂.contMDiff (-b) x
    have h2 := codifferential_add_mul (he := N.isFrame) (c := fun y => (1 - b) • G₂.field y)
      ((hG₂ (Q := ℝ)).const_smul (1 - b) |>.contMDiff 0) hu b x
    have h3 (a : ℝ) : a + -b * a = (1 - b) * a := by ring
    simp only [h3, hE0 (hG.frame_end_eq.trans hfr), mul_zero] at h1
    simp only [Pi.smul_apply, smul_eq_mul, h1, hu0, mul_zero, add_zero] at h2
    simpa only [hline, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h2
  have hK {m : ℝ} : IsCompact {x | m ≤ N.field x ⬝ᵥ N.field x} :=
    (isClosed_le continuous_const hN).isCompact
  have hKK' {m m' : ℝ} (hm : m < m') : {x | m' ≤ N.field x ⬝ᵥ N.field x} ⊆
      interior {x | m ≤ N.field x ⬝ᵥ N.field x} :=
    subset_interior_iff.2 ⟨{x | m < N.field x ⬝ᵥ N.field x}, isOpen_lt continuous_const hN,
      fun _ => hm.trans_le, fun _ => le_of_lt (α := ℝ)⟩
  -- the one-forms
  have hX (t : ℝ) (x : M) (hx : ¬ 1 ≤ N.field x ⬝ᵥ N.field x) :
      deriv (fun s => formField N.frame (G s).form x) t = 0 := by
    have h1 (s : ℝ) : formField N.frame (G s).form x = formField N.frame N.form x := by
      funext k
      exact congrArg (fun L => L fun _ => N.frame k x) (h.form_eq s x fun j p hp _ hpx =>
        hx (hpx ▸ (h.isLineMap j p hp).dotProduct_self.ge))
    simp only [h1, deriv_const]
  obtain ⟨C, hC, hmass⟩ := exists_forall_mass_le (he := N.isFrame) hv hv1 (D₂ + D₀) E'
    (show (0 : ℝ) < 1 / 4 by norm_num) hK hK (hKK' (show (1 / 2 : ℝ) < 3 / 4 by norm_num))
  have hlog : Tendsto (fun n => Real.log (r n) ^ 2) atTop atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp Real.tendsto_log_atTop).comp hr
  refine Eventually.mono (hz.eventually_abs_integral_vacuum_le hv hv1 hτ hU hΛ (fun n t y => ?_)
    (hK (m := 1)) (hK (m := 3 / 4)) (hKK' (by norm_num)) hκ₁ (show (0 : ℝ) < 1 / 4 by norm_num)
    (D := max (D₂ + D₀) ((1 + 2 / κ₁) * K₁)) (E := max C E)
    (fun n t y => ⟨((huD n).2 t y).trans (le_max_left _ _), fun hy => hF n t y ?_⟩)
    (Φ := fun p => AffineMap.lineMap G₂.field (G p.2).field p.1)
    (X := fun p y => p.1 • deriv (fun s => formField N.frame (G s).form y) p.2)
    ?_ ?_ ?_ (hm₀.mono_left hU) (fun R => ?_) ?_ ?_ hW
    (W := fun n t y =>
      m n • deriv (fun t => stoppedForm N.frame G G₁ G₂ (Real.log (r n) ^ 2) t y) t)
    (fun n => ?_) (fun R => ?_) (fun n t y hy => ?_) (fun n t y => ?_) (δ := δ₁) ?_ (S := 2 * S)
    (fun R => h.integral_curl_mul_le hG hm₀' hS hGS _) (δ' := δ₂) (by linarith)) fun n hn => ?_
  · obtain ⟨K', hK'⟩ := hG.exists_frameCurl_eq_stoppedField N.isFrame hfr
    obtain ⟨l, hl, hl'⟩ := hK' (Real.log (r n) ^ 2) t
    rw [hu]
    refine hdiv (m n) ((hD₀ _).1.contMDiff t) (fun x => ?_) y
    simp only [← (hl' _).2]
    exact FrameHodge.codifferential_frameCurl N.isFrame hl x
  · exact (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4).trans hy
  · have h1 : IsSmoothFunctionFamily fun (p : ℝ × ℝ) x =>
        (1 - p.1) • G₂.field x + p.1 • (G p.2).field x :=
      .add (.smul ((contDiff_const.sub contDiff_fst).contMDiff.comp contMDiff_fst) hG₂)
        (.smul (contDiff_fst.contMDiff.comp contMDiff_fst) (hfield.comp_left contDiff_snd))
    exact h1.congr fun p => hline _ _ _
  · exact fun p => hdiv p.1 ((hfield).contMDiff p.2) (hE0 (h.frame_eq p.2))
  · exact .smul (contDiff_fst.contMDiff.comp contMDiff_fst)
      (hform.deriv.comp_left contDiff_snd)
  · filter_upwards [hU (hlog.eventually_ge_atTop R)] with n hn t ht
    have h1 : stoppedField G G₁ G₂ (Real.log (r n) ^ 2) t = (G t).field := by
      funext x
      rw [stoppedField, Real.smoothTransition.zero_of_nonpos (by linarith [ht.1]),
        Real.smoothTransition.zero_of_nonpos (by linarith [ht.2])]
      simp
    rw [hu, h1]
  · filter_upwards [hU hE', hU (hr.eventually_ge_atTop C)] with n h1 h2 s
    exact (hmass h2 (huD n).1 (fun t x => ⟨(huD n).2 t x, hF n t x⟩) (hz.isFlowOn n) h1 s).trans
      (le_max_left _ _)
  · filter_upwards [hU (hr.eventually_ge_atTop 0)] with n hn R
    exact (setIntegral_velocity_le N.isFrame (hz.isFlowOn n).1 (hE n) (-R) R).trans
      (mul_le_mul_of_nonneg_right (le_max_right C E) hn)
  · have h1 : IsSmoothFunctionFamily (stoppedForm N.frame G G₁ G₂ (Real.log (r n) ^ 2)) :=
      (hG.isSmoothFunctionFamily_stoppedForm hf _).neg.congr fun p => hfN _ p.1 p.2
    exact h1.deriv.const_smul _
  · filter_upwards [hU (hlog.eventually_gt_atTop R)] with n hn t ht
    funext y
    have h1 : (fun t => stoppedForm N.frame G G₁ G₂ (Real.log (r n) ^ 2) t y) =ᶠ[𝓝 t]
        fun s => formField N.frame (G s).form y := by
      filter_upwards [(continuous_abs.tendsto t).eventually_lt_const ((abs_le.2 ht).trans_lt hn)]
        with s hs
      rw [hfN, stoppedForm_of_abs_le hf _ _ hs.le, hfr, neg_neg]
    exact congrArg (m n • ·) h1.deriv_eq
  · have h1 := hG.norm_deriv_stoppedForm_le hf one_pos (x := y) (K := 0) (fun s => by
      rw [hfr, hX s y hy, norm_zero, zero_mul]) (sq_nonneg (Real.log (r n))) t
    rw [mul_zero, zero_mul, norm_le_zero_iff] at h1
    simp only [hfN, deriv.fun_neg, h1, neg_zero, smul_zero]
  · simp only [hfN, deriv.fun_neg, norm_smul, norm_neg, Real.norm_of_nonneg (hm n).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hm n).2).trans
      ((hG.norm_deriv_stoppedForm_le hf hκ₁ (fun s => hfr ▸ hK₁ s y) (sq_nonneg _) t).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))
  · intro χ hχ hχc hχ1
    have h1 : (fun s x => χ s • m₀ • deriv (fun s => formField N.frame (G s).form x) s, 0) =
        m₀ • ((fun s x => χ s • deriv (fun s => formField N.frame (G s).form x) s, 0) :
          PathForm M) :=
      Prod.ext (funext₂ fun s x => smul_comm (χ s) m₀ _) (smul_zero m₀).symm
    rw [h1, map_smul, smul_eq_mul, abs_mul, abs_of_nonneg hm₀'.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hm₀'.2).trans (hδ χ hχ hχc hχ1)
  · simpa only [smul_dotProduct, smul_eq_mul, integral_const_mul, abs_mul,
      abs_of_nonneg (hm n).1] using hn

end SeibergWitten.HeegaardPlug
