/-
Late modes of functions on a wide strip as operators.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.EndCouplings
import Canon.Lemmas.SeibergWitten.VortexSurface.LateComodes

/-!
# Late modes as operators

The modes of functions on a wide strip are a bounded operator on paths. At late times it is near to
that of the limit of the curve, on functions whose linearised equation is bounded.

## Main result

* `SeibergWitten.VortexSurface.WideCurve.IsEnd.exists_norm_sub_le`: **late modes as operators.**
-/

open Complex Filter FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot FurtherProofs.PropertyP SeibergWitten.VortexLine Set
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerAnalysis

variable {d : ℕ} {α β k : ℝ} {S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
  {m c : Fin d → ℝ × ℝ →ᵇ ℝ}

/-- The energy of functions on the strip that are cut off in the time, in terms of the linearised
equation. -/
private theorem exists_sqrt_integral_le (hα : α ≤ 0) (hβ : 1 ≤ β) (k : ℝ) : ∃ C, 0 < C ∧
    ∀ {a : ℂ → EuclideanSpace ℂ (Fin d)} {x y : SquarePaths (IntervalFunctions d α β)} {θ : ℝ → ℝ},
      IsStripTest α β a → IsPlanePath a x → IsPlanePath (wideOperator S m c a) y →
      ContDiff ℝ ∞ θ → (∀ t, |θ t| ≤ 1) → (∀ t, |deriv θ t| ≤ k) →
        √(∫ z in {z : ℂ | z.re ∈ Icc α β},
          (‖θ z.im • a z‖ ^ 2 + ‖fderiv ℝ (fun z => θ z.im • a z) z‖ ^ 2)) ≤ C * (‖x‖ + ‖y‖) := by
  let F : SquarePaths (IntervalFunctions d α β) →L[ℝ] SquarePaths (IntervalFunctions d α β) :=
    fibreMul volume 2 (sliceTerm α β (wallField m c) + pageStripTerm α β S)
  obtain ⟨C, hC⟩ : ∃ C, C = 3 * (1 + |k| + |intervalMass α β|) * (1 + ‖F‖) := ⟨_, rfl⟩
  refine ⟨C, hC ▸ by positivity, fun {a x y θ} ha hx hy hθ hθ1 hk => ?_⟩
  have hαβ : α < β := by linarith
  obtain ⟨u, u', v, hu, hu', hv, -, -⟩ := ha.exists_path hαβ
  have h1 := hy.unique (isPlanePath_wideOperator hα hβ hu hu' hv (S := S) (m := m) (c := c))
  obtain rfl := hx.unique hu
  have h2 : IsPlanePath (fun z => (1 : ℝ) • fderiv ℝ a z I +
      ((intervalMass α β : ℂ) • a z - I • fderiv ℝ a z 1)) (u' + v) := by
    filter_upwards [hu', hv, Lp.coeFn_add u' v] with t h1 h2 h3
    rw [h3, Pi.add_apply]
    filter_upwards [h1, h2, Lp.coeFn_add (u' t) (v t)] with s h4 h5 h6
    rw [h6, Pi.add_apply, h4, h5, one_smul]
  refine (ha.sqrt_integral_le hαβ (one_mul 1) hx h2 hθ hθ1
    fun t => (hk t).trans (le_abs_self k)).trans ?_
  have h3 : u' + v = y - F x := by
    rw [h1, ← add_assoc, add_sub_cancel_right]
  rw [hC, mul_assoc _ (1 + ‖F‖), h3]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h4 := F.le_opNorm x
  have h5 := norm_sub_le y (F x)
  nlinarith [norm_nonneg F, norm_nonneg y]

end FloerAnalysis

namespace SeibergWitten.VortexSurface.WideCurve

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ} {X X' : WideCurve Y g} {Z : StripSize g}
  {ς κ ε : ℝ} {f : ℂ → ℝ} {η : Fin g → ℝ → ℝ} {τ : ℂ → ℝ}

/-- **Late modes as operators.** The operators `N` and `N₁` are the modes along a curve and along
its limit. They are near each other at late functions on the strip, if the linearised equations of
these are bounded. -/
theorem IsEnd.exists_norm_sub_le (h : X.IsEnd he u Z ς X')
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β)
    (hς : |ς| = 1) (hf : IsProfile κ f) (hκ : 0 < κ) (hη : IsEdgeCutoff Z.p₁ Z.q η) {δ₁ : ℝ}
    {Z₁ : Set ℂ} (hZ₁ : Z₁.Finite) (hτ : IsPointCutoff δ₁ Z₁ τ) (hτZ : Disjoint (tsupport τ) X.Z)
    (hε : 0 < ε) :
    ∃ ρ₀ δ : ℝ, 0 < δ ∧ ∀ {ρ : ℝ} {A φ A' φ' : ℝ → Y → ℍ[ℝ]} {H : Type*} [NormedAddCommGroup H]
      [InnerProductSpace ℝ H] {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
      {N N₁ : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H}, ρ₀ ≤ ρ →
      X.IsNear he u κ f δ ρ A φ → X'.IsNear he u κ f δ ρ A' φ' →
      (∀ᶠ t in atTop, φ (ς * t) = φ' (ς * t)) →
      (∀ V W, IsTestField univ V → IsTestField univ W →
        ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      (∀ a x, IsStripTest Z.α Z.β a → IsPlanePath a x →
        N x = ι (X.mode he u κ f ρ (cutStrip η τ a))) →
      (∀ a x, IsStripTest Z.α Z.β a → IsPlanePath a x →
        N₁ x = ι (X'.mode he u κ f ρ (cutStrip η (fun _ => 1) a))) →
      ∀ᶠ s in atTop, ∀ {a : ℂ → EuclideanSpace ℂ (Fin g)}
        {x x' y : SquarePaths (IntervalFunctions g Z.α Z.β)}, IsStripTest Z.α Z.β a →
        IsPlanePath a x → IsPlanePath (fun z => neckPath (-ς) s (Z.c * z.im) • a z) x' →
        IsPlanePath (wideOperator X.S X.m X.c a) y → ‖N₁ x' - N x'‖ ≤ ε * (‖x‖ + ‖y‖) := by
  obtain ⟨T, -, hτT, hT, -⟩ := hτ.exists_late hZ₁ hς
  have hT' : ∀ z ∈ X.Z, ς * z.im ≤ T := fun z hz =>
    hT z (image_eq_zero_of_notMem_tsupport fun h => hτZ.le_bot ⟨h, hz⟩)
  obtain ⟨k, -, hk⟩ := exists_abs_deriv_neck_le
  obtain ⟨C, hC, h0⟩ := exists_sqrt_integral_le (S := X.S) (m := X.m) (c := X.c) hα hβ (k * Z.c)
  obtain ⟨ρ₀, δ, hδ, h1⟩ := h.exists_pathMean_sub_le hX hς hT' hf hκ hη hτT (div_pos hε hC)
  obtain ⟨ρ₁, h2⟩ := hX.exists_isTestField_modes Z.r_pos hf hκ hη hτ.contDiff hτZ
  obtain ⟨ρ₂, h3⟩ := h.isWide.exists_isTestField_modes Z.r_pos hf hκ hη (τ := fun _ => 1)
    contDiff_const (by rw [h.eq_empty]; exact disjoint_bot_right)
  refine ⟨max ρ₀ (max ρ₁ ρ₂), δ, hδ, fun {ρ A φ A' φ' H _ _ ι N N₁} hρ hA hA' hφ hι hN hN₁ => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨T₁, h1⟩ := h1 hρ.1 hA hA' hφ
  filter_upwards [eventually_ge_atTop (Z.c * T₁ + 1 / 2)] with s hs a x x' y ha hx hx' hy
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ → ℝ, θ = fun t => neckPath (-ς) s (Z.c * t) := ⟨_, rfl⟩
  have hθc : ContDiff ℝ ∞ θ := by
    rw [hθ]
    exact contDiff_neckLeft.comp ((contDiff_const.mul (contDiff_const.mul contDiff_id)).add
      contDiff_const)
  have hx' : IsPlanePath (fun z => θ z.im • a z) x' := by rwa [hθ]
  have ha' : IsStripTest Z.α Z.β fun z => θ z.im • a z := by
    refine ⟨(hθc.comp imCLM.contDiff).smul ha.contDiff, ha.hasCompactSupport.smul_left
      (f := fun z : ℂ => θ z.im), fun t => ?_, fun t => ?_⟩
    · have h4 := ha.left t
      rw [map_smul, h4]
    · have h4 := ha.right t
      rw [map_smul, h4]
  have e1 := h2 _ hρ.2.1 _ ha'
  have e2 := h3 _ hρ.2.2 _ ha'
  have e3 : ∀ z ∈ tsupport fun z => θ z.im • a z, T₁ ≤ ς * z.im := by
    refine closure_minimal (fun z hz => ?_)
      (isClosed_le continuous_const (continuous_const.mul continuous_im))
    by_contra h4
    have h5 := mul_pos Z.c_pos (sub_pos.2 (lt_of_not_ge h4))
    refine left_ne_zero_of_smul hz ?_
    rw [hθ]
    exact neckLeft_eq_zero (by linarith)
  rw [hN₁ _ _ ha' hx', hN _ _ ha' hx', norm_sub_rev]
  have e4 := map_add_of_inner he hι (e1.1.sub e2.1) e2.1
  simp only [sub_add_cancel] at e4
  rw [e4, add_sub_cancel_right, norm_eq_pathMean_of_inner hι (e1.1.sub e2.1)]
  refine (h1 _ ha'.contDiff ha'.hasCompactSupport e3).1.trans ?_
  have e5 := h0 ha hx hy hθc (fun t => ?_) fun t => ?_
  · rw [div_mul_eq_mul_div, div_le_iff₀ hC, mul_assoc, mul_comm _ C]
    exact mul_le_mul_of_nonneg_left e5 hε.le
  · rw [hθ]
    exact abs_neckPath_le _ _ _
  · have h4 : HasDerivAt θ (deriv neckLeft (-ς * (Z.c * t) + s) * (-ς * (Z.c * 1))) t := by
      rw [hθ]
      exact (contDiff_neckLeft.differentiable (by simp) _).hasDerivAt.comp t
        ((((hasDerivAt_id t).const_mul Z.c).const_mul (-ς)).add_const s)
    rw [h4.deriv, mul_one, abs_mul, abs_mul, abs_neg, hς, one_mul, abs_of_pos Z.c_pos]
    exact mul_le_mul_of_nonneg_right (hk _).1 Z.c_pos.le

end SeibergWitten.VortexSurface.WideCurve
