/-
Products of multiples of a variation with the modes of a vortex along a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveAdjoint
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeCoefficients

/-!
# Multiples of a variation near a vortex along a curve

Near a vortex along a holomorphic curve, a variation comes from a spinor on the curve, up to small
terms. If a variation `V` is a multiple of another one in its second entry, then its spinor on the
curve is nearly the multiple of the other spinor. So the products of `V`, and of its linearised
equations, with modes are integrals over the curve with this multiple.

## Main results

* `SeibergWitten.VortexSurface.isTestField_spread_smul`: multiples of spinors on the curve.
* `SeibergWitten.VortexSurface.isTestField_spread_of_curveOperator`: spinors on the curve with
  values of the linearised equation.
* `SeibergWitten.VortexSurface.exists_abs_integral_mul_mode_sub_le`: the products.
-/

open Manifold MeasureTheory FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine Set
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Products with a factor, for two numbers that are near each other. -/
private theorem mul_abs_sub_mul_le {ρ c I J J' x y : ℝ} (hρ : 0 ≤ ρ) (hc : 0 ≤ c)
    (h : ρ * |I - c * J'| ≤ x) (h' : ρ * |J' - J| ≤ y) : ρ * |I - c * J| ≤ x + c * y := by
  have h1 : |I - c * J| ≤ |I - c * J'| + c * |J' - J| := by
    rw [← abs_of_nonneg hc, ← abs_mul, abs_of_nonneg hc]
    refine le_of_eq_of_le ?_ (abs_add_le _ _)
    ring_nf
  linarith [mul_le_mul_of_nonneg_left h1 hρ, mul_le_mul_of_nonneg_left h' hc]

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

variable {v : ℝ → Y → Fin 3 → ℝ}
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Multiples of a spinor on the curve with support in a part of it. -/
theorem isTestField_spread_smul {d : ℝ} {Ω Ω₁ : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]}
    {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hσ : IsNormalSection he u v Ω σ P B)
    (hd : IsRetraction e σ d foot R) {β : ℝ → Y → ℝ} {x : ℝ → Y → ℍ[ℝ]}
    (hβ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => β p.1 p.2)
    (hx : IsTestField univ x) (hX : IsTestField Ω (spread σ d foot x))
    (hΩ₁ : ∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → foot p ∈ tsupport (fun p : ℝ × Y => β p.1 p.2) →
      p ∈ Ω₁) :
    IsTestField univ (fun t y => β t y • x t y) ∧
      IsTestField Ω (spread σ d foot fun t y => β t y • x t y) ∧
      IsTestField Ω₁ (spread σ d foot fun t y => β t y • x t y) := by
  have h1 : IsTestField univ fun t y => β t y • x t y :=
    hx.of_eq_zero (hβ.smul hx.1) fun t y h => by rw [h, smul_zero]
  have h2 : IsTestField Ω (spread σ d foot fun t y => β t y • x t y) :=
    hX.of_eq_zero (contMDiff_spread hσ.contMDiff hd h1.1) fun t y h => by
      rw [spread, smul_comm, show _ • x _ _ = 0 from h, smul_zero]
  have hd0 := hd.pos
  have h3 (p : ℝ × Y)
      (hp : p ∈ tsupport fun p : ℝ × Y => spread σ d foot (fun t y => β t y • x t y) p.1 p.2) :
      ‖σ p.1 p.2‖ < d := by
    refine (closure_minimal (t := {p : ℝ × Y | ‖σ p.1 p.2‖ ≤ 2 * d / 3}) (fun q hq => ?_)
      (isClosed_le hσ.contMDiff.continuous.norm continuous_const) hp : _ ≤ _).trans_lt (by linarith)
    exact not_lt.1 fun h : 2 * d / 3 < ‖σ q.1 q.2‖ => hq (by
      simp only [spread, tubeCutoff_eq_zero hd0 h.le, zero_smul])
  exact ⟨h1, h2, h2.1, h2.2.1, fun p hp => hΩ₁ p (h3 p hp) (tsupport_spread_subset hd
    hσ.contMDiff.continuous isClosed_closure (fun t y _ h0 => subset_tsupport _ fun h => h0 (by
      rw [show β t y = 0 from h, zero_smul])) hp (h3 p hp))⟩

section Curve

variable {κ d : ℝ} {g : ℂ → ℝ} {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y}
  {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  (hσ : IsNormalSection he u v Ω σ P B) (hd : IsRetraction e σ d foot R)
  (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C * (‖R t y h‖ +
    ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))
  (hΩ : ∀ p q : ℝ × Y, ‖σ p.1 p.2‖ < d → ‖σ q.1 q.2‖ < d → foot p = foot q → p ∈ Ω → q ∈ Ω)
  (hg : IsProfile κ g) (hκ : 0 < κ)

include hu hu0 hv hvl hv1 hσ hd hc hΩ hg hκ

omit hu hu0 hΩ hg hκ in
/-- Products with two spinors on the curve that are near each other. -/
theorem abs_curveIntegral_inner_sub_le (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {x x' w : ℝ → Y → ℍ[ℝ]}
    (hx : IsTestField univ x) (hX : IsTestField Ω (spread σ d foot x)) (hx' : IsTestField univ x')
    (hX' : IsTestField Ω (spread σ d foot x')) (hw : IsTestField univ w)
    (hW : IsTestField Ω (spread σ d foot w)) :
    |curveIntegral e σ foot (fun t y => ⟪x t y, w t y⟫) -
        curveIntegral e σ foot fun t y => ⟪x' t y, w t y⟫| ≤
      √(curveIntegral e σ foot fun t y => ‖x t y - x' t y‖ ^ 2) *
        √(curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2) := by
  have h1 := curveIntegral_add hn hn1 hv hvl hv1 hσ hd hc
    (hx.isCurveFunction_inner hd hX hw.1.continuous)
    (hx'.isCurveFunction_inner hd hX' hw.1.continuous) 1 (-1)
    (h := fun t y => ⟪x t y - x' t y, w t y⟫) fun t y _ => by rw [inner_sub_left]; ring
  have h2 : (spread σ d foot fun t y => x t y - x' t y) = fun t y =>
      spread σ d foot x t y - spread σ d foot x' t y :=
    funext fun t => funext fun y => smul_sub _ _ _
  have h3 := abs_curveIntegral_inner_le hn hn1 hv hvl hv1 hσ hd hc (hx.sub hx')
    (by rw [h2]; exact hX.sub hX') hw hW
  rw [h1] at h3
  convert h3 using 2
  ring

omit [MeasurableSpace Y] [BorelSpace Y] hvl hg hκ in
/-- Spinors on the curve with values of the linearised equation. -/
theorem isTestField_spread_of_curveOperator {η w : ℝ → Y → ℍ[ℝ]}
    (hη : IsTestField Ω (spread σ d foot η)) (hw : IsTestField univ w) (h : ∀ t y, σ t y = 0 →
      w t y = curveOperator he u P B σ (normalField he u v σ d foot η) t y) :
    IsTestField Ω (spread σ d foot w) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  refine isTestField_spread_of_tsupport hn hn1 hv hv1 hσ hd hΩ hc
    (isTestField_normalField (he := he) (u := u) hn hv hη) hw.1 fun p h0 hp => ?_
  rw [h p.1 p.2 h0, curveOperator_congr (η' := fun _ _ => 0)
    (notMem_tsupport_iff_eventuallyEq.1 hp), curveOperator_zero]

/-- **Products of multiples of a variation** with modes. -/
theorem exists_abs_integral_mul_mode_sub_le {Ω' : Set (ℝ × Y)} (hΩ' : Ω' ⊆ Ω)
    (hΩ'' : ∀ p q : ℝ × Y, ‖σ p.1 p.2‖ < d → ‖σ q.1 q.2‖ < d → foot p = foot q →
      p ∈ Ω' → q ∈ Ω') (K : ℝ) : ∃ C ρ₀ : ℝ, 0 ≤ C ∧
    ∀ (ρ N : ℝ) (M x : ℝ → Y → ℍ[ℝ]) (U V : ℝ → Y → SpinorPair), ρ₀ ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => M p.1 p.2) →
      (∀ t y, ‖M t y‖ ≤ 1) → (∀ t y k, ‖pathDeriv e M t y (unit k)‖ ≤ K) → IsTestField Ω' U →
      IsTestField Ω' V → (∀ t y, (V t y).snd = (U t y).snd * M t y) → IsTestField univ x →
      IsTestField Ω' (spread σ d foot x) → pathMean e U ≤ N →
      ρ * pathMean e (fun t y => U t y - comode he u κ g ρ σ (spread σ d foot x) t y) ≤ K * N →
      pathMean e V + pathMean e (pathHessian he u (-1) (vortexForm he u v g ρ P σ)
        (vortexSpinor κ g ρ σ B) V) ≤ K * N →
      ∀ η w : ℝ → Y → ℍ[ℝ], IsTestField Set.univ η → IsTestField Ω (spread σ d foot η) →
        (∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y)) → IsTestField Set.univ w →
        (∀ t y, σ t y = 0 →
          w t y = curveOperator he u P B σ (normalField he u v σ d foot η) t y) →
        ρ * |∫ p : ℝ × Y, ⟪pathHessian he u (-1) (vortexForm he u v g ρ P σ)
                (vortexSpinor κ g ρ σ B) V p.1 p.2,
              mode v e κ g ρ σ (normalField he u v σ d foot η) p.1 p.2⟫
                ∂(volume.prod (frameVolume e)) -
              (∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2) *
                curveIntegral e σ foot fun t y => ⟪x t y * M t y, w t y⟫| ≤
            C * N * √(curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2 + ‖w t y‖ ^ 2) ∧
        ρ * |∫ p : ℝ × Y, ⟪(V p.1 p.2).snd,
              (mode v e κ g ρ σ (normalField he u v σ d foot η) p.1 p.2).snd⟫
                ∂(volume.prod (frameVolume e)) -
              (∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 0 1‖ ^ 2) *
                curveIntegral e σ foot fun t y => ⟪x t y * M t y, η t y⟫| ≤
            C * N * √(curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2 + ‖w t y‖ ^ 2) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨C₁, ρ₁, h1⟩ :=
    exists_abs_integral_mode_sub_le hu hu0 hv hvl hv1 hσ hd hc hΩ hg hκ hΩ' hΩ''
  obtain ⟨C₂, ρ₂, hC₂, h2⟩ :=
    exists_sqrt_curveIntegral_sub_mul_le hn hn1 hv hvl hv1 hσ hd hc hg hκ K
  obtain ⟨C₃, ρ₃, hC₃, h3⟩ :=
    exists_sqrt_curveIntegral_le_pathMean hn hn1 hv hvl hv1 hσ hd hc hg hκ
  obtain ⟨C₄, hC₄, h4⟩ := exists_abs_integral_inner_snd_mode_sub_le hn hn1 hv hvl hv1 hσ hd hc hg hκ
  have hc1 : 0 ≤ ∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
  have hc2 : 0 ≤ ∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 0 1‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
  set c₁ := ∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2
  set c₂ := ∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 0 1‖ ^ 2
  -- the length of the spinor on the curve
  have hA {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ₃ ≤ ρ) {x : ℝ → Y → ℍ[ℝ]} {U : ℝ → Y → SpinorPair}
      (hU : IsTestField Ω U) (hx : IsTestField univ x) (hX : IsTestField Ω (spread σ d foot x)) :
      √(curveIntegral e σ foot fun t y => ‖x t y‖ ^ 2) ≤ C₃ * (pathMean e U +
        pathMean e fun t y => U t y - comode he u κ g ρ σ (spread σ d foot x) t y) := by
    refine (h3 ρ x hρ hx hX).trans (mul_le_mul_of_nonneg_left ?_ hC₃)
    have h5 := hU.pathMean_le_add he (hU.sub
      (isTestField_comode hg hρ0 hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul hX)) zero_le_one zero_le_one
        (F := fun t y => modeValue κ g ρ ‖σ t y‖ 0 (spread σ d foot x t y)) fun t y => ?_
    · rwa [one_mul, one_mul] at h5
    · rw [one_mul, one_mul]
      refine (norm_snd_modeValue.symm.trans_le (WithLp.norm_snd_le _
        (comode he u κ g ρ σ (spread σ d foot x) t y))).trans ?_
      rw [norm_sub_rev]
      exact norm_le_norm_add_norm_sub' _ _
  have hΩf {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ → Y → W}
      (hf : IsTestField Ω' f) : IsTestField Ω f := ⟨hf.1, hf.2.1, hf.2.2.trans hΩ'⟩
  obtain ⟨D, hD⟩ : ∃ D, D = C₂ * (|K| + |C₁| * |K| + C₃ * (1 + |K|)) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  refine ⟨|C₁| * |K| + c₁ * D + C₄ * (|C₁| * |K| + C₃ * (|K| + |C₁| * |K|)) + c₂ * D,
    max 1 (max ρ₁ (max ρ₂ ρ₃)), by positivity,
    fun ρ N M x U V hρ hM hM1 hMK hU hV hUV hx hX hUN hE hVN => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨hρ1, hρ₁, hρ₂, hρ₃⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  obtain ⟨x', hx', hX', -, hE', h'⟩ := h1 ρ V hρ₁ hV
  have hN : 0 ≤ N := (pathMean_nonneg U).trans hUN
  obtain ⟨hxM, hXM⟩ := hx.spread_mul hσ hd (hΩf hX) hM
  have hKN : K * N ≤ |K| * N := mul_le_mul_of_nonneg_right (le_abs_self K) hN
  have e1 := hE.trans hKN
  have e2 : ρ * pathMean e (fun t y => V t y - comode he u κ g ρ σ (spread σ d foot x') t y) ≤
      |C₁| * |K| * N := by
    refine hE'.trans ((mul_le_mul_of_nonneg_right (le_abs_self C₁)
      (add_nonneg (pathMean_nonneg _) (pathMean_nonneg _))).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hVN.trans hKN) (abs_nonneg C₁)
  have e3 := h2 ρ M x x' U V hρ₂ hM hM1 hMK (hΩf hU) (hΩf hV) hUV hx (hΩf hX) hx' (hΩf hX')
  have e4 := hA hρ0 hρ₃ (hΩf hU) hx (hΩf hX)
  have e5 := hA hρ0 hρ₃ (hΩf hV) hx' (hΩf hX')
  have p1 := pathMean_nonneg (e := e) fun t y =>
    U t y - comode he u κ g ρ σ (spread σ d foot x) t y
  have p2 := pathMean_nonneg (e := e) fun t y =>
    V t y - comode he u κ g ρ σ (spread σ d foot x') t y
  have le_mul {a : ℝ} (ha : 0 ≤ a) : a ≤ ρ * a := le_mul_of_one_le_left ha hρ1
  have e6 : √(curveIntegral e σ foot fun t y => ‖x t y‖ ^ 2) ≤ C₃ * (1 + |K|) * N := by
    refine e4.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [le_mul p1]) hC₃
  have e7 : √(curveIntegral e σ foot fun t y => ‖x' t y‖ ^ 2) ≤
      C₃ * (|K| + |C₁| * |K|) * N := by
    refine e5.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₃
    linarith [le_mul p2, pathMean_nonneg (e := e) (pathHessian he u (-1) (vortexForm he u v g ρ P σ)
      (vortexSpinor κ g ρ σ B) V)]
  have e8 : ρ * √(curveIntegral e σ foot fun t y => ‖x' t y - x t y * M t y‖ ^ 2) ≤ D * N := by
    refine (mul_le_mul_of_nonneg_left e3 hρ0.le).trans ?_
    rw [mul_left_comm, hD, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₂
    rw [mul_add, mul_add, mul_inv_cancel_left₀ hρ0.ne']
    linarith
  intro η w hη hηΩ hηv hw hwη
  have hwΩ := isTestField_spread_of_curveOperator hu hu0 hv hv1 hσ hd hc hΩ hηΩ hw hwη
  have j1 := h' η w hη hηΩ hηv hw hwη
  have j2 := h4 ρ x' η V hρ1 (hΩf hV) hx' (hΩf hX') hη hηΩ hηv
  have j3 := abs_curveIntegral_inner_sub_le hv hvl hv1 hσ hd hc hn hn1 hx' (hΩf hX') hxM hXM hw hwΩ
  have j4 := abs_curveIntegral_inner_sub_le hv hvl hv1 hσ hd hc hn hn1 hx' (hΩf hX') hxM hXM hη hηΩ
  have g1 := isCurveFunction_norm_sq hd hη hηΩ
  have g2 := isCurveFunction_norm_sq hd hw hwΩ
  have g3 := g1.of_eq_zero g2 (h := fun t y => ‖η t y‖ ^ 2 + ‖w t y‖ ^ 2) (g1.1.add g2.1)
    fun t y h h' => by rw [h, h', add_zero]
  have k1 := Real.sqrt_le_sqrt (curveIntegral_le hn hn1 hv hvl hv1 hσ hd hc g1 g3 fun t y _ =>
    le_add_of_nonneg_right (sq_nonneg ‖w t y‖))
  have k2 := Real.sqrt_le_sqrt (curveIntegral_le hn hn1 hv hvl hv1 hσ hd hc g2 g3 fun t y _ =>
    le_add_of_nonneg_left (sq_nonneg ‖η t y‖))
  have q1 := Real.sqrt_nonneg (curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2)
  have q2 := Real.sqrt_nonneg (curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2)
  set S := √(curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2 + ‖w t y‖ ^ 2)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  constructor
  · refine (mul_abs_sub_mul_le hρ0.le hc1 (x := |C₁| * |K| * N * S) (y := D * N * S)
      (j1.trans (mul_le_mul_of_nonneg_right ?_ hS)) ?_).trans ?_
    · refine (mul_le_mul_of_nonneg_right (le_abs_self C₁)
        (add_nonneg (pathMean_nonneg _) (pathMean_nonneg _))).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hVN.trans hKN) (abs_nonneg C₁)
    · refine (mul_le_mul_of_nonneg_left j3 hρ0.le).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul e8 k2 q2 (by positivity)
    · have r1 : 0 ≤ (C₄ * (|C₁| * |K| + C₃ * (|K| + |C₁| * |K|)) + c₂ * D) * N * S := by positivity
      linarith
  · refine (mul_abs_sub_mul_le hρ0.le hc2 (J' := curveIntegral e σ foot fun t y => ⟪x' t y, η t y⟫)
      (x := C₄ * (|C₁| * |K| + C₃ * (|K| + |C₁| * |K|)) * N * S) (y := D * N * S) ?_ ?_).trans ?_
    · refine (mul_le_mul_of_nonneg_left j2 hρ0.le).trans ?_
      rw [← mul_assoc]
      refine mul_le_mul ?_ k1 q1 (by positivity)
      rw [mul_left_comm, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC₄
      rw [mul_add, mul_inv_cancel_left₀ hρ0.ne', add_mul]
      exact add_le_add e2 e7
    · refine (mul_le_mul_of_nonneg_left j4 hρ0.le).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul e8 k1 q1 (by positivity)
    · have r1 : 0 ≤ (|C₁| * |K| + c₁ * D) * N * S := by positivity
      linarith

end Curve

end SeibergWitten.VortexSurface
