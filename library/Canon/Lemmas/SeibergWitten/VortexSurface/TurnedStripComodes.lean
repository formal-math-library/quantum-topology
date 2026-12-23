/-
Turning the modes of the second type of functions on a wide strip.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ConormalSpinor
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeCoefficients
import Canon.Lemmas.SeibergWitten.VortexSurface.WideModes

/-!
# Turned modes of the second type

A complex structure on variations turns the modes of the second type along a holomorphic curve, up
to small errors, as it turns the spinors on the curve.

## Main results

* `SeibergWitten.VortexSurface.IsCurveSetting.exists_norm_sub_foot_le`: fields with bounded
  derivatives are near their values on the curve.
* `SeibergWitten.VortexSurface.IsCurveSetting.exists_pathMean_turn_unitComode_le`: the modes of
  spinors on the curve.
* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_pathMean_turn_comode_le`: the modes of
  functions on the strip.
-/

open Complex FloerAnalysis Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.DiscSurface SeibergWitten.LargeField SeibergWitten.VortexLine Set
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {κ d : ℝ} {g : ℂ → ℝ}
  {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y}
  {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

omit [T2Space Y] in
/-- The one-forms of the modes of the second type are linear maps with bounded derivatives. -/
private theorem exists_hasBoundedDerivs_comodeForm
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hσ : HasBoundedDerivs e σ) :
    ∃ L : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ], HasBoundedDerivs e L ∧
      ∀ t y w, L t y w = comodeForm e (direction he u y) σ t y w := by
  refine ⟨_, ((hasBoundedDerivs_const he hn).prodMk he (.pi he fun k => hσ.pathDeriv he k)).comp he
    (Φ := fun p => -(1 / 2 : ℝ) • ((1 / 2 : ℝ) • (.id ℝ ℍ[ℝ] - starQuaternionCLM)).comp
      (∑ k, ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (unit k)
        (imQCLM p.1 * starQuaternionCLM (p.2 k)))) (by fun_prop), fun t y w => ?_⟩
  have h1 (q : ℍ[ℝ]) : q.im = (1 / 2 : ℝ) • (q - starQuaternionCLM q) := by
    ext <;> simp [starQuaternionCLM] <;> ring
  rw [comodeForm, h1]
  simp [← mul_assoc]
  rfl

omit [T2Space Y] [CompactSpace Y] in
/-- The one-form of a turned conormal spinor. -/
private theorem comodeForm_mul_imQ (hσ : IsNormalSection he u v Ω σ P B)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) {p : ℝ × Y} (h0 : σ p.1 p.2 = 0) (hp : p ∈ Ω) {w : ℍ[ℝ]}
    (hw : ∀ a b : ℍ[ℝ], imQ (v p.1 p.2) * a = a * imQ (direction he u p.2) →
      imQ (v p.1 p.2) * b = b * imQ (direction he u p.2) →
        ⟪w, star (normalVector e σ p.1 p.2 a) * b⟫ = 0) :
    comodeForm e (direction he u p.2) σ p.1 p.2 (w * imQ (direction he u p.2)) =
      comodeForm e (direction he u p.2) σ p.1 p.2 w * imQ (v p.1 p.2) := by
  have hN : imQ (direction he u p.2) ≠ 0 := norm_ne_zero_iff.1 (by simp [norm_imQ (hn1 p.2)])
  obtain ⟨x, hx⟩ := exists_alphaPart_ne_zero (v p.1 p.2) (direction he u p.2)
  have ha := imQ_mul_alphaPart (φ := x) (hv1 p.1 p.2) (hn1 p.2)
  have h1 := (hσ.comodeForm_conormal hn hn1 hv hv1 h0 hp ha hw).2.2
  have h2 := (hσ.comodeForm_conormal hn hn1 hv hv1 h0 hp ha
    (w := w * imQ (direction he u p.2)) fun a b ha hb => by
      rw [inner_mul_imQ, mul_assoc, hw a _ ha (by rw [← mul_assoc, hb]), neg_zero]).2.2
  refine mul_right_cancel₀ hx (mul_right_cancel₀ hN ?_)
  rw [h2, mul_assoc _ (imQ (v p.1 p.2)), ha, ← mul_assoc, ← mul_assoc, h1]

/-- **Fields with bounded derivatives** are near their values on the curve. -/
theorem IsCurveSetting.exists_norm_sub_foot_le (h : IsCurveSetting he u v Ω σ P B d foot R)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {X : ℝ → Y → W}
    (hX : HasBoundedDerivs e X) : ∃ C, 0 ≤ C ∧ ∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → foot p ∈ Ω →
      ‖X p.1 p.2 - X (foot p).1 (foot p).2‖ ≤ C * ‖σ p.1 p.2‖ := by
  have hσ := h.isNormalSection
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  obtain ⟨K, hK0, hK⟩ := exists_norm_pathDeriv_le_of_forall hX.exists_norm_le
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_discMap h.exists_norm_le
  refine ⟨K * C, by positivity, fun p hp hf => ?_⟩
  obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' ℝ (X p.1 p.2 - X (foot p).1 (foot p).2)
  have h1 := abs_sub_foot_le hσ.contMDiff hσ.imQ_mul
    (contMDiff_direction he u h.contMDiff_field h.field_ne_zero) hn1 h.contMDiff h.dotProduct_self
    h.isRetraction hC0 hC hp (hσ.mem_regularSet hn1 h.dotProduct_self hf
      (h.isRetraction.eq_zero p hp)) (G := fun t y => g (X t y)) (K := K) fun q _ _ =>
        ⟨.of_forall fun z => g.contDiff.contMDiff.contMDiffAt.comp z (hX.contMDiff z), fun x => ?_⟩
  · rw [← map_sub, hgx] at h1
    exact (le_abs_self _).trans h1
  · have h2 := pathDeriv_comp (e := e) (g := g) (hX.contMDiff.mdifferentiableAt (x := q) (by simp))
      g.differentiableAt x
    rw [g.fderiv] at h2
    rw [h2]
    exact (g.le_of_opNorm_le hg _).trans ((one_mul _).trans_le (hK q.1 q.2 x))

variable [MeasurableSpace Y] [BorelSpace Y]

/-- **Turned modes of the second type.** For functions `c` and `c'` the mode of the spinor
`c w + c' w n` is nearly the mode of `w`, turned in the same way. -/
theorem IsCurveSetting.exists_pathMean_turn_unitComode_le
    (h : IsCurveSetting he u v Ω σ P B d foot R) (hg : IsProfile κ g) (hκ : 0 < κ)
    {c c' : ℝ → Y → ℝ} (hc : HasBoundedDerivs e c) (hc' : HasBoundedDerivs e c') : ∃ C, 0 ≤ C ∧
    ∀ (ρ : ℝ) (w w' : ℝ → Y → ℍ[ℝ]), 1 ≤ ρ → IsTestField univ w →
      IsTestField Ω (spread σ d foot w) → IsConormal he u v σ w →
      (∀ t y, σ t y = 0 →
        w' t y = c t y • w t y + c' t y • (w t y * imQ (direction he u y))) →
      pathMean e (fun t y => c t y • unitComode he u κ g σ d foot w ρ t y +
          c' t y • turnPair (v t y) (direction he u y) (unitComode he u κ g σ d foot w ρ t y) -
            unitComode he u κ g σ d foot w' ρ t y) ≤
        C / ρ * √(curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2) := by
  have hn := contMDiff_direction he u h.contMDiff_field h.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  have hσ := h.isNormalSection
  have hv : HasBoundedDerivs e v := ⟨h.contMDiff, h.exists_norm_pathDerivs_le⟩
  obtain ⟨L, hL, hL1⟩ := exists_hasBoundedDerivs_comodeForm (he := he) hn hσ.hasBoundedDerivs.1
  -- the turned spinor and its one-form
  obtain ⟨T, hT, hT1⟩ : ∃ T : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ], HasBoundedDerivs e T ∧ ∀ t y w,
      T t y w = c t y • w + c' t y • (w * imQ (direction he u y)) :=
    ⟨_, ((hc.prodMk he hc').prodMk he (hasBoundedDerivs_const he (imQCLM.contMDiff.comp hn))).comp
      he (Φ := fun p => p.1.1 • .id ℝ ℍ[ℝ] + p.1.2 • (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip p.2)
      (by fun_prop), fun t y w => rfl⟩
  obtain ⟨T', hT', hT1'⟩ : ∃ T' : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ], HasBoundedDerivs e T' ∧ ∀ t y w,
      T' t y w = c t y • L t y w + c' t y • (L t y w * imQ (v t y)) :=
    ⟨_, ((hc.prodMk he hc').prodMk he ((hv.comp he imQCLM.contDiff).prodMk he hL)).comp
      he (Φ := fun p => p.1.1 • p.2.2 + p.1.2 • ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip p.2.1).comp
        p.2.2) (by fun_prop), fun t y w => rfl⟩
  obtain ⟨C₀, hC₀, h0⟩ := exists_pathMean_modeValue_le hn hn1 h.contMDiff
    h.exists_norm_pathDerivs_le h.dotProduct_self hσ h.isRetraction h.exists_norm_le hg hκ
  obtain ⟨C₁, hC₁, h1⟩ := h.exists_norm_sub_foot_le hT
  obtain ⟨C₂, hC₂, h2⟩ := h.exists_norm_sub_foot_le hT'
  obtain ⟨C₃, hC₃, h3⟩ := h.exists_norm_sub_foot_le hL
  obtain ⟨M, hM⟩ := hT.exists_norm_le []
  obtain ⟨s, hs, hs0⟩ : ∃ s : ℝ, s = (√(∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2))⁻¹ ∧ 0 ≤ s :=
    ⟨_, rfl, by positivity⟩
  refine ⟨C₀ * (s * (C₁ + (C₂ + C₃ * |M|))), by positivity, fun ρ w w' hρ hw hwΩ hwc hw' => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have h4 (t : ℝ) (y : Y) : c t y • unitComode he u κ g σ d foot w ρ t y +
      c' t y • turnPair (v t y) (direction he u y) (unitComode he u κ g σ d foot w ρ t y) -
        unitComode he u κ g σ d foot w' ρ t y = modeValue κ g ρ ‖σ t y‖
      (s • (T' t y (spread σ d foot w t y) - L t y (spread σ d foot w' t y)))
      (s • (T t y (spread σ d foot w t y) - spread σ d foot w' t y)) := by
    have h5 (w : ℝ → Y → ℍ[ℝ]) : unitComode he u κ g σ d foot w ρ t y = modeValue κ g ρ ‖σ t y‖
        (s • L t y (spread σ d foot w t y)) (s • spread σ d foot w t y) := by
      rw [modeValue_smul, hs, hL1]
      rfl
    rw [h5, h5, turnPair_modeValue, ← modeValue_smul, ← modeValue_smul, ← modeValue_add,
      modeValue_sub, hT1, hT1']
    congr 1
    · simp only [smul_mul_assoc]
      module
    · simp only [smul_mul_assoc]
      module
  simp only [h4]
  rw [mul_div_assoc]
  refine h0 _ ρ _ _ w (by positivity) hρ hw hwΩ fun t y => ?_
  obtain ⟨f, hf⟩ : ∃ f, f = foot (t, y) := ⟨_, rfl⟩
  have h6 : spread σ d foot w' t y = T f.1 f.2 (spread σ d foot w t y) := by
    rcases lt_or_ge ‖σ t y‖ d with h6 | h6
    · rw [spread, spread, ← hf, map_smul, hT1, hw' _ _ (hf ▸ h.isRetraction.eq_zero (t, y) h6)]
    · rw [spread, spread, tubeCutoff_eq_zero h.isRetraction.pos (by linarith [h.isRetraction.pos]),
        zero_smul, zero_smul, map_zero]
  rw [h6]
  rcases eq_or_ne (spread σ d foot w t y) 0 with h7 | h7
  · simp [h7]
  obtain ⟨-, hp, hf0, hfΩ⟩ := hwΩ.foot_mem h.isRetraction (p := (t, y)) h7
  have k1 := h1 (t, y) hp hfΩ
  have k2 := h2 (t, y) hp hfΩ
  have k3 := h3 (t, y) hp hfΩ
  rw [← hf] at hf0 hfΩ k1 k2 k3
  have h8 : T' f.1 f.2 (spread σ d foot w t y) =
      L f.1 f.2 (T f.1 f.2 (spread σ d foot w t y)) := by
    rw [hT1', hT1, map_add, map_smul, map_smul, hL1, hL1, comodeForm_mul_imQ hσ hn hn1 h.contMDiff
      h.dotProduct_self hf0 hfΩ fun a b ha hb => ?_]
    rw [spread, ← hf, real_inner_smul_left, hwc _ _ hf0 a b ha hb, mul_zero]
  generalize spread σ d foot w t y = W at *
  have h9 : T' t y W - L t y (T f.1 f.2 W) =
      (T' t y - T' f.1 f.2) W - (L t y - L f.1 f.2) (T f.1 f.2 W) := by
    simp only [sub_apply, h8]
    abel
  have a1 := (T t y - T f.1 f.2).le_of_opNorm_le k1 W
  have a2 := (T' t y - T' f.1 f.2).le_of_opNorm_le k2 W
  have a3 := (L t y - L f.1 f.2).le_of_opNorm_le_of_le k3
    ((T f.1 f.2).le_of_opNorm_le ((hM f.1 f.2).trans (le_abs_self M)) W)
  have a4 := mul_le_mul_of_nonneg_left (add_le_add ((norm_sub_le _ _).trans (add_le_add a2 a3)) a1)
    hs0
  rw [h9, ← sub_apply, norm_smul, norm_smul, Real.norm_of_nonneg hs0, ← mul_add]
  refine a4.trans (le_of_eq_of_le (b := s * (C₁ + (C₂ + C₃ * |M|)) * ‖σ t y‖ * ‖W‖) (by ring)
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
  have a5 : 0 ≤ s * (C₁ + (C₂ + C₃ * |M|)) := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hρ0]
  linarith

/-- **Turned modes of functions on the strip.** If the function `b` has the values of `a` on the
curve, turned by functions `c` and `c'`, then its mode of the second type is nearly that of `a`,
turned in the same way. -/
theorem WideCurve.IsWide.exists_pathMean_turn_comode_le {m : ℕ} {K κ A r ℓ α β h κ₀ : ℝ} {f : ℂ → ℝ}
    {p q q' : Fin m → Bool → ℝ} {X : WideCurve Y m} (hX : X.IsWide he u K κ A r ℓ α β h p q q')
    (hf : IsProfile κ₀ f) (hκ₀ : 0 < κ₀) {c c' : ℝ → Y → ℝ} (hc : HasBoundedDerivs e c)
    (hc' : HasBoundedDerivs e c') : ∃ C, 0 ≤ C ∧
    ∀ (ρ : ℝ) (a b : ℂ → EuclideanSpace ℂ (Fin m)), 1 ≤ ρ →
      (∀ j, IsPlaneTest (stripPart r X.Z q' j) fun z => a z j) →
      (∀ t y, X.σ t y = 0 → X.L' (t, y) (b (X.π (t, y))) = c t y • X.L' (t, y) (a (X.π (t, y))) +
        c' t y • (X.L' (t, y) (a (X.π (t, y))) * imQ (direction he u y))) →
      pathMean e (fun t y => c t y • X.comode he u κ₀ f ρ a t y +
          c' t y • turnPair (X.v t y) (direction he u y) (X.comode he u κ₀ f ρ a t y) -
            X.comode he u κ₀ f ρ b t y) ≤ C / ρ * √(∫ z, ‖a z‖ ^ 2) := by
  obtain ⟨C, hC, h1⟩ :=
    hX.isCurveSetting_region.exists_pathMean_turn_unitComode_le hf hκ₀ hc hc'
  refine ⟨C * √|K|, by positivity, fun ρ a b hρ ha hab => ?_⟩
  obtain ⟨w, hw, hwΩ, hwc, hwa, e1⟩ := hX.exists_comode_eq ha
  have h2 := h1 ρ w (fun t y => X.L' (t, y) (b (X.π (t, y)))) hρ hw hwΩ hwc fun t y h0 => by
    rw [hwa t y h0, hab t y h0]
  rw [e1]
  have h3 := hX.isWideLift.curveIntegral_value_le (contDiff_of_isPlaneTest ha).continuous
    (hasCompactSupport_of_isPlaneTest ha) fun j => (ha j).tsupport_subset
  rw [hX.isCurveSetting_region.curveIntegral_congr (f := fun t y => ‖w t y‖ ^ 2) fun t y h0 => by
    rw [hwa t y h0]] at h2
  have h4 := Real.sqrt_le_sqrt (h3.trans (mul_le_mul_of_nonneg_right (le_abs_self K)
    (integral_nonneg fun _ => sq_nonneg _)))
  rw [Real.sqrt_mul (abs_nonneg K)] at h4
  refine h2.trans ((mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq (by ring))

end SeibergWitten.VortexSurface
