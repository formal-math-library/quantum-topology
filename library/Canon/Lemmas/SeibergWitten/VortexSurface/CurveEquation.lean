/-
The linearised equation of a holomorphic curve controls the derivatives of normal fields.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscLipschitz
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.Symbol

/-!
# The linearised equation of a curve

Normal fields of a holomorphic curve are sections of the line bundle near it that are constant on
the normal discs. The Dirac operator of the product controls their derivatives, and near the curve
it is the linearised equation of the curve. So the latter controls the derivatives of normal fields
in mean square.

## Main results

* `SeibergWitten.VortexSurface.exists_norm_sum_sub_curveOperator_le`: the linearised equation is the
  operator of Dirac up to terms of order zero.
* `SeibergWitten.VortexSurface.exists_curveMeanOne_le_of_norm_sum_le`: the operator of Dirac
  controls the derivatives of functions that are constant on normal discs.
* `SeibergWitten.VortexSurface.exists_curveMeanOne_le`: **the derivatives of normal fields**.
-/

open Filter Manifold MeasureTheory Set
open MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

section Cutoff

variable {Y : Type*} {σ : ℝ → Y → ℍ[ℝ]} {a t : ℝ} {y : Y}

theorem tubeCutoff_mem_Icc : tubeCutoff σ a t y ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem tubeCutoff_eq_one (ha : 0 < a) (h : ‖σ t y‖ ≤ a / 3) : tubeCutoff σ a t y = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h1 : 3 * ‖σ t y‖ / a ≤ 1 := (div_le_one ha).2 (by linarith)
  linarith

theorem tubeCutoff_eq_zero (ha : 0 < a) (h : 2 * a / 3 ≤ ‖σ t y‖) : tubeCutoff σ a t y = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h1 : 2 ≤ 3 * ‖σ t y‖ / a := (le_div_iff₀ ha).2 (by linarith)
  linarith

variable [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)

include hσ

/-- The cut-offs of tubes are smooth. -/
theorem contMDiff_tubeCutoff (ha : 0 < a) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => tubeCutoff σ a p.1 p.2 :=
  (contDiff_smoothTransition_norm ha).comp_contMDiff hσ

/-- The derivatives of the cut-offs of tubes are bounded by the inverse of the radius. -/
theorem exists_abs_pathDeriv_tubeCutoff_le {K : ℝ}
    (hK : ∀ t y h, ‖pathDeriv e σ t y h‖ ≤ K * ‖h‖) :
    ∃ C, 0 ≤ C ∧ ∀ a > 0, ∀ t y h, |pathDeriv e (tubeCutoff σ a) t y h| ≤ C / a * ‖h‖ := by
  let φ : ℍ[ℝ] → ℝ := fun w => Real.smoothTransition (2 - 3 * ‖w‖ / 1)
  have hφ : ContDiff ℝ ∞ φ := contDiff_smoothTransition_norm one_pos
  have hφc : HasCompactSupport φ := .intro (isCompact_closedBall 0 1) fun w hw => by
    refine Real.smoothTransition.zero_of_nonpos ?_
    have := not_le.1 (mt mem_closedBall_zero_iff.2 hw)
    linarith
  obtain ⟨C, hC⟩ := (hφ.continuous_fderiv (by simp)).bounded_above_of_compact_support (hφc.fderiv ℝ)
  refine ⟨|C| * |K|, by positivity, fun a ha t y h => ?_⟩
  have h1 : tubeCutoff σ a = fun t y => φ (a⁻¹ • σ t y) := by
    funext t y
    show Real.smoothTransition _ = Real.smoothTransition _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ha.le)]
    congr 1
    field_simp
  have h2 : HasFDerivAt (fun w => φ (a⁻¹ • w))
      ((fderiv ℝ φ (a⁻¹ • σ t y)).comp (a⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ])) (σ t y) :=
    (hφ.differentiable (by simp) _).hasFDerivAt.comp _ ((hasFDerivAt_id _).const_smul a⁻¹)
  rw [h1, pathDeriv_comp (hσ.mdifferentiable (by simp) (t, y)) h2.differentiableAt, h2.fderiv]
  refine ((fderiv ℝ φ (a⁻¹ • σ t y)).le_opNorm (a⁻¹ • pathDeriv e σ t y h)).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ha.le)]
  calc _ ≤ |C| * (a⁻¹ * (|K| * ‖h‖)) := by
        refine mul_le_mul ((hC _).trans (le_abs_self C)) (mul_le_mul_of_nonneg_left
          ((hK t y h).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg h)))
            (inv_nonneg.2 ha.le)) (by positivity) (abs_nonneg C)
    _ = _ := by ring

end Cutoff

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {σ : ℝ → Y → ℍ[ℝ]} {d : ℝ}
  {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- Where a function vanishes near a point, so do its derivatives. -/
theorem pathDeriv_eq_zero {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℝ → Y → W} {p : ℝ × Y} (hp : ∀ᶠ q : ℝ × Y in 𝓝 p, f q.1 q.2 = 0) (h : ℍ[ℝ]) :
    pathDeriv e f p.1 p.2 h = 0 := by
  rw [pathDeriv_congr (g := fun _ _ => 0) hp]
  simp [pathDeriv, frameDeriv_fun_const]

section Retraction

variable (hd : IsRetraction e σ d foot R) (hσ : Continuous fun p : ℝ × Y => σ p.1 p.2)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ → Y → W} {p : ℝ × Y}
  (hp : ‖σ p.1 p.2‖ < d)
include hd hσ hp

/-- **The chain rule** for functions that are constant on normal discs. -/
theorem IsRetraction.pathDeriv_comp
    (hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) (fun p : ℝ × Y => f p.1 p.2) (foot p))
    (h : ℍ[ℝ]) : pathDeriv e (fun s z => f (foot (s, z)).1 (foot (s, z)).2) p.1 p.2 h =
      pathDeriv e f (foot p).1 (foot p).2 (R p.1 p.2 h) := by
  have hU : IsOpen {p : ℝ × Y | ‖σ p.1 p.2‖ < d} := isOpen_lt hσ.norm continuous_const
  have h1 := (hd.contMDiffOn.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have h2 := hf.hasMFDerivAt.comp p h1.hasMFDerivAt
  rw [pathDeriv_eq_mfderiv_apply hf]
  refine (pathDeriv_eq_mfderiv (e := e)
    (f := fun s z => f (foot (s, z)).1 (foot (s, z)).2) h2 h).trans ?_
  exact congrArg _ (hd.mfderiv_apply p hp h)

/-- The derivatives of a function that is constant on normal discs, at a point of a disc and at its
centre. -/
theorem IsRetraction.norm_pathDeriv_sub_le
    (hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) (fun p : ℝ × Y => f p.1 p.2) (foot p))
    (h0 : ∀ᶠ q in 𝓝 p, f q.1 q.2 = f (foot q).1 (foot q).2)
    (h1 : ∀ᶠ q in 𝓝 (foot p), f q.1 q.2 = f (foot q).1 (foot q).2) (h : ℍ[ℝ]) :
    ‖pathDeriv e f p.1 p.2 h - pathDeriv e f (foot p).1 (foot p).2 h‖ ≤
      ‖R p.1 p.2 - R (foot p).1 (foot p).2‖ * ‖h‖ *
        ∑ k, ‖pathDeriv e f (foot p).1 (foot p).2 (unit k)‖ := by
  have h2 : σ (foot p).1 (foot p).2 = 0 := hd.eq_zero p hp
  have h3 : foot (foot p) = foot p := hd.eq_self _ h2
  have h4 := hd.pathDeriv_comp hσ (p := foot p) (f := f) (by rw [h2, norm_zero]; exact hd.pos)
    (by rwa [h3]) h
  rw [h3, ← pathDeriv_congr (g := fun s z => f (foot (s, z)).1 (foot (s, z)).2) h1] at h4
  rw [pathDeriv_congr (g := fun s z => f (foot (s, z)).1 (foot (s, z)).2) h0,
    hd.pathDeriv_comp hσ hp hf h, h4,
    pathDeriv_eq_sum _ _ _ (R p.1 p.2 h), pathDeriv_eq_sum _ _ _ (R (foot p).1 (foot p).2 h),
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun k _ => ?_
  rw [← sub_smul, ← inner_sub_right, norm_smul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_unit, one_mul]
  exact (R p.1 p.2 - R (foot p).1 (foot p).2).le_opNorm h

end Retraction

variable [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {P B : ℝ → Y → ℍ[ℝ]} (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)

include hn hn1 hv hvl in
/-- The derivatives of sections stay in the line bundle up to terms of order zero. -/
theorem exists_norm_betaPart_pathDeriv_le : ∃ C, 0 ≤ C ∧ ∀ η : ℝ → Y → ℍ[ℝ],
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => η p.1 p.2) →
    (∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y)) → ∀ t y h,
      ‖betaPart (v t y) (direction he u y) (pathDeriv e η t y h)‖ ≤ C * ‖η t y‖ * ‖h‖ := by
  obtain ⟨C, hC, h1⟩ := exists_norm_pathDeriv_le_of_forall hvl
  obtain ⟨D, hD, h2⟩ := exists_norm_pathDeriv_le he hn
  refine ⟨‖imQCLM‖ * (4 * D + C), by positivity, fun η hη hηv t y h => ?_⟩
  have hQ (w : Fin 3 → ℝ) : ‖imQ w‖ ≤ ‖imQCLM‖ * ‖w‖ := imQCLM.le_opNorm w
  rw [betaPart_pathDeriv hn hn1 hv hη hηv, norm_smul, norm_mul, norm_imQ (hn1 y), mul_one,
    Real.norm_of_nonneg (by norm_num)]
  have h3 := norm_sub_le (η t y * imQ (pathDeriv e (fun _ => direction he u) t y h))
    (imQ (pathDeriv e v t y h) * η t y)
  rw [norm_mul, norm_mul] at h3
  have h4 := mul_le_mul_of_nonneg_left ((hQ _).trans (mul_le_mul_of_nonneg_left
    (norm_pathDeriv_le (fun k => h2 k t y) h) (norm_nonneg imQCLM))) (norm_nonneg (η t y))
  have h5 := mul_le_mul_of_nonneg_right ((hQ _).trans (mul_le_mul_of_nonneg_left (h1 t y h)
    (norm_nonneg imQCLM))) (norm_nonneg (η t y))
  linarith [norm_nonneg (η t y * imQ (pathDeriv e (fun _ => direction he u) t y h) -
    imQ (pathDeriv e v t y h) * η t y)]

variable [T2Space Y] (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
  (hd : IsRetraction e σ d foot R) (hΩ : ∀ p q : ℝ × Y, ‖σ p.1 p.2‖ < d → ‖σ q.1 q.2‖ < d →
    foot p = foot q → p ∈ Ω → q ∈ Ω) (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h : ℍ[ℝ],
    ‖h‖ ≤ C * (‖R t y h‖ + ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))

include hn hn1 hv hv1 hσ hd hc in
/-- The differential of the retraction on a normal disc is near that at the centre. -/
private theorem exists_norm_retraction_sub_le : ∃ C, 0 ≤ C ∧ ∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d →
    foot p ∈ regularSet e σ → ‖R p.1 p.2 - R (foot p).1 (foot p).2‖ ≤ C * ‖σ p.1 p.2‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_discMap hc
  choose K hK using fun k : Fin 4 => hd.exists_le [k]
  have hs : Continuous fun p : ℝ × Y => σ p.1 p.2 := hσ.contMDiff.continuous
  have hU : IsOpen {p : ℝ × Y | ‖σ p.1 p.2‖ < d} := isOpen_lt hs.norm continuous_const
  have hR (q : ℝ × Y) (hq : ‖σ q.1 q.2‖ < d) (h : ℍ[ℝ]) :
      ‖pathDeriv e R q.1 q.2 h‖ ≤ 4 * (∑ k, |K k|) * ‖h‖ := norm_pathDeriv_le (fun k =>
    (hK k q.1 q.2 hq).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun i _ => abs_nonneg (K i)) (Finset.mem_univ k)))) h
  refine ⟨4 * (∑ k, |K k|) * C, by positivity, fun p hp hf => ?_⟩
  refine NormedSpace.norm_le_dual_bound ℝ (R p.1 p.2 - R (foot p).1 (foot p).2) (by positivity)
    fun f => ?_
  have h1 (q : ℝ × Y) (hq : ‖σ q.1 q.2‖ < d) :=
    hd.contMDiffAt he hs hq
  have h2 := abs_sub_foot_le hσ.contMDiff hσ.imQ_mul hn hn1 hv hv1 hd hC0 hC hp hf
    (G := fun t y => f (R t y)) (K := ‖f‖ * (4 * ∑ k, |K k|)) fun q hq _ => ?_
  · rw [map_sub, Real.norm_eq_abs]
    exact h2.trans_eq (by ring)
  · have hqd := hq.trans_lt hp
    refine ⟨?_, fun h => ?_⟩
    · filter_upwards [hU.mem_nhds hqd] with x hx
      exact f.contDiff.contMDiff.contMDiffAt.comp x (h1 x hx)
    · rw [pathDeriv_comp (g := f) ((h1 q hqd).mdifferentiableAt (by simp)) f.differentiableAt,
        ContinuousLinearMap.fderiv, mul_assoc]
      exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hR q hqd h) (norm_nonneg f))

omit [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] in
/-- Near the curve the functions that are constant on normal discs are not cut off. -/
theorem eventually_spread_eq (hd : IsRetraction e σ d foot R)
    (hσ : Continuous fun p : ℝ × Y => σ p.1 p.2) {W : Type*} [AddCommGroup W] [Module ℝ W]
    (η : ℝ → Y → W) {p : ℝ × Y} (hp : ‖σ p.1 p.2‖ < d / 3) : ∀ᶠ q : ℝ × Y in 𝓝 p,
      spread σ d foot η q.1 q.2 = η (foot q).1 (foot q).2 := by
  filter_upwards [(isOpen_lt hσ.norm continuous_const).mem_nhds hp] with q hq
  rw [spread, tubeCutoff_eq_one hd.pos (le_of_lt hq), one_smul]

omit [T2Space Y] in
include hn hn1 hv hvl hσ hd in
/-- **On the curve** the linearised equation is that of Dirac, up to terms of order zero. -/
theorem exists_norm_sum_sub_curveOperator_le : ∃ C, 0 ≤ C ∧ ∀ η : ℝ → Y → ℍ[ℝ],
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => η p.1 p.2) →
    (∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y)) →
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => spread σ d foot η p.1 p.2) →
    ∀ p : ℝ × Y, σ p.1 p.2 = 0 →
      ‖∑ k, star (unit k) * pathDeriv e (spread σ d foot η) p.1 p.2 (unit k) -
        curveOperator he u P B σ (normalField he u v σ d foot η) p.1 p.2‖ ≤ C * ‖η p.1 p.2‖ := by
  obtain ⟨K, hK⟩ := hσ.exists_fieldBounds hn hn1 hv hvl
  obtain ⟨C, hC0, hC⟩ := exists_norm_betaPart_pathDeriv_le (he := he) hn hn1 hv hvl
  obtain ⟨D, hD⟩ := hd.exists_le []
  choose A hA using fun k => (isBoundedOn_discMap (he := he) hσ.contMDiff
    (fun l => (hσ.exists_norm_le l).imp fun C hC t y => (hC t y).1) hn hv hvl hd k).1.2
  have hs : Continuous fun p : ℝ × Y => σ p.1 p.2 := hσ.contMDiff.continuous
  refine ⟨∑ k, |A k| + 4 * (C * |D|) + 8 * K ^ 2, by positivity, fun η hη hηv hH p hp => ?_⟩
  have hpd : ‖σ p.1 p.2‖ < d := by rw [hp, norm_zero]; exact hd.pos
  have h0 := eventually_spread_eq hd hs η (p := p) (by rw [hp, norm_zero]; linarith [hd.pos])
  have hf : foot p = p := hd.eq_self p hp
  have h1 : spread σ d foot η p.1 p.2 = η p.1 p.2 := by rw [h0.self_of_nhds, hf]
  set H := spread σ d foot η
  set N := normalField he u v σ d foot η
  have hN : N p.1 p.2 = η p.1 p.2 := by
    show alphaPart (v p.1 p.2) (direction he u p.2) (H p.1 p.2) = _
    rw [h1, alphaPart, hηv, mul_assoc, imQ_mul_self_of_dotProduct_self (hn1 _), mul_neg_one,
      sub_neg_eq_add, ← two_smul ℝ, smul_smul]
    norm_num
  have h2 (k : Fin 4) : ‖pathDeriv e H p.1 p.2 (unit k) - pathDeriv e N p.1 p.2 (unit k)‖ ≤
      (|A k| + C * |D|) * ‖η p.1 p.2‖ := by
    have hα : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ])
        (fun p : ℝ × Y => alphaMap (v p.1 p.2) (direction he u p.2)) (p.1, p.2) :=
      (contMDiff_alphaMap hn hv).mdifferentiable (by simp) p
    have hα' : N = fun s z => ContinuousLinearMap.id ℝ (ℍ[ℝ] →L[ℝ] ℍ[ℝ])
        (alphaMap (v s z) (direction he u z)) (H s z) := by
      funext s z
      rw [ContinuousLinearMap.id_apply, alphaMap_apply]
      rfl
    have h3 := pathDeriv_bilin (e := e) (ContinuousLinearMap.id ℝ (ℍ[ℝ] →L[ℝ] ℍ[ℝ]))
      (f := fun s z => alphaMap (v s z) (direction he u z)) hα
        (hH.mdifferentiable (by simp) (p.1, p.2)) (unit k)
    rw [← hα'] at h3
    simp only [ContinuousLinearMap.id_apply, alphaMap_apply] at h3
    have h4 := alphaPart_add_betaPart (v p.1 p.2) (direction he u p.2)
      (pathDeriv e H p.1 p.2 (unit k))
    have h5 : pathDeriv e H p.1 p.2 (unit k) = pathDeriv e η p.1 p.2 (R p.1 p.2 (unit k)) := by
      rw [pathDeriv_congr (g := fun s z => η (foot (s, z)).1 (foot (s, z)).2) h0,
        hd.pathDeriv_comp hs hpd (hη.mdifferentiable (by simp) _), hf]
    have h6 : ‖betaPart (v p.1 p.2) (direction he u p.2) (pathDeriv e H p.1 p.2 (unit k))‖ ≤
        C * |D| * ‖η p.1 p.2‖ := by
      rw [h5]
      refine (hC η hη hηv _ _ _).trans ?_
      have h6 := (R p.1 p.2).le_opNorm (unit k)
      rw [norm_unit, mul_one] at h6
      have h7 := mul_le_mul_of_nonneg_left (h6.trans ((hD _ _ hpd).trans (le_abs_self D)))
        (mul_nonneg hC0 (norm_nonneg (η p.1 p.2)))
      linarith
    have h7 : ‖pathDeriv e (fun s z => alphaMap (v s z) (direction he u z)) p.1 p.2 (unit k)
        (H p.1 p.2)‖ ≤ |A k| * ‖η p.1 p.2‖ := by
      rw [h1, pathDeriv_unit_eq_frameDeriv hα]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        ((hA k p hpd).2.trans (le_abs_self _)) (norm_nonneg _))
    rw [h3, add_comm, ← sub_sub, sub_eq_iff_eq_add'.2 h4.symm]
    linarith [norm_sub_le (betaPart (v p.1 p.2) (direction he u p.2)
      (pathDeriv e H p.1 p.2 (unit k))) (pathDeriv e (fun s z => alphaMap (v s z)
        (direction he u z)) p.1 p.2 (unit k) (H p.1 p.2))]
  have hK0 : 0 ≤ K := zero_le_one.trans hK.one_le
  have h3 (k : Fin 4) : ‖pathDeriv e N p.1 p.2 (unit k) - spinorDeriv he u P N p.1 p.2 (unit k)‖ ≤
      K / 2 * ‖η p.1 p.2‖ := by
    rw [spinorDeriv, sub_sub_cancel, hN, norm_smul, norm_mul (η p.1 p.2), norm_imQ (hn1 _), mul_one]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h4 := (norm_inner_le_norm (𝕜 := ℝ) (P p.1 p.2) (unit k)).trans_eq
      (by rw [norm_unit, mul_one])
    rw [norm_mul, Real.norm_of_nonneg (by norm_num)]
    linarith [hK.norm_form_le p.1 p.2]
  have h4 : ‖star (normalVector e σ p.1 p.2 (N p.1 p.2)) * B p.1 p.2‖ ≤
      4 * K ^ 2 * ‖η p.1 p.2‖ := by
    have h5 : ‖normalVector e σ p.1 p.2 (η p.1 p.2)‖ ≤ 4 * K * ‖η p.1 p.2‖ := by
      refine (norm_sum_le_of_le _ (n := fun _ => K * ‖η p.1 p.2‖) fun k _ => ?_).trans_eq
        (by simp; ring)
      rw [norm_smul, norm_unit, mul_one]
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact (hK.norm_deriv_le _ _ _).trans_eq (by rw [norm_unit, mul_one])
    rw [norm_mul, norm_star, hN]
    exact (mul_le_mul h5 (hK.norm_spinor_le _ _) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have h5 : ∑ k, star (unit k) * pathDeriv e H p.1 p.2 (unit k) -
      curveOperator he u P B σ N p.1 p.2 =
      ∑ k, star (unit k) * (pathDeriv e H p.1 p.2 (unit k) - pathDeriv e N p.1 p.2 (unit k)) +
        ∑ k, star (unit k) * (pathDeriv e N p.1 p.2 (unit k) -
          spinorDeriv he u P N p.1 p.2 (unit k)) +
            (star (normalVector e σ p.1 p.2 (N p.1 p.2)) * B p.1 p.2 +
              dirac he u p.2 0 (N p.1 p.2) 0) := by
    have h6 : ∑ k, star (unit k) * pathDeriv e H p.1 p.2 (unit k) =
        ∑ k, star (unit k) * (pathDeriv e H p.1 p.2 (unit k) - pathDeriv e N p.1 p.2 (unit k)) +
          ∑ k, star (unit k) * (pathDeriv e N p.1 p.2 (unit k) -
            spinorDeriv he u P N p.1 p.2 (unit k)) +
              ∑ k, star (unit k) * spinorDeriv he u P N p.1 p.2 (unit k) := by
      simp only [← Finset.sum_add_distrib, ← mul_add, sub_add_sub_cancel, sub_add_cancel]
    rw [h6, curveOperator, pathDirac_eq_sum]
    abel
  have h6 : ‖∑ k, star (unit k) * (pathDeriv e H p.1 p.2 (unit k) -
      pathDeriv e N p.1 p.2 (unit k))‖ ≤ ∑ k, (|A k| + C * |D|) * ‖η p.1 p.2‖ :=
    norm_sum_le_of_le _ fun k _ => by rw [norm_mul, norm_star, norm_unit, one_mul]; exact h2 k
  have h7 : ‖∑ k, star (unit k) * (pathDeriv e N p.1 p.2 (unit k) -
      spinorDeriv he u P N p.1 p.2 (unit k))‖ ≤ ∑ _k : Fin 4, K / 2 * ‖η p.1 p.2‖ :=
    norm_sum_le_of_le _ fun k _ => by rw [norm_mul, norm_star, norm_unit, one_mul]; exact h3 k
  have h8 := hK.norm_dirac_le p.2 (N p.1 p.2)
  rw [hN] at h4 h8
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h6
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h7
  push_cast at h6 h7
  have h9 : 3 * K * ‖η p.1 p.2‖ ≤ 4 * K ^ 2 * ‖η p.1 p.2‖ :=
    mul_le_mul_of_nonneg_right (by nlinarith [hK.one_le]) (norm_nonneg _)
  rw [h5]
  refine (norm_add₃_le).trans ((add_le_add (add_le_add h6 h7) (norm_add_le _ _)).trans ?_)
  rw [hN]
  linarith

include hn hn1 hv hv1 hσ hd hc in
/-- The derivatives of a normal field at a point of a normal disc and at its centre. -/
theorem exists_norm_pathDeriv_spread_sub_le : ∃ C, 0 ≤ C ∧ ∀ η : ℝ → Y → ℍ[ℝ],
    IsTestField Ω (spread σ d foot η) → ∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d / 3 → ∀ k,
      ‖pathDeriv e (spread σ d foot η) p.1 p.2 (unit k) -
          pathDeriv e (spread σ d foot η) (foot p).1 (foot p).2 (unit k)‖ ≤ C * ‖σ p.1 p.2‖ *
        ∑ j, ‖pathDeriv e (spread σ d foot η) (foot p).1 (foot p).2 (unit j)‖ := by
  obtain ⟨C, hC, h1⟩ := exists_norm_retraction_sub_le hn hn1 hv hv1 hσ hd hc
  refine ⟨C, hC, fun η hH p hp k => ?_⟩
  have hs : Continuous fun p : ℝ × Y => σ p.1 p.2 := hσ.contMDiff.continuous
  have hdp := hd.pos
  have hpd : ‖σ p.1 p.2‖ < d := lt_of_lt_of_le hp (by linarith)
  have h6 : σ (foot p).1 (foot p).2 = 0 := hd.eq_zero p hpd
  have hHf {p : ℝ × Y} (hp : ‖σ p.1 p.2‖ < d / 3) : ∀ᶠ q in 𝓝 p,
      spread σ d foot η q.1 q.2 = spread σ d foot η (foot q).1 (foot q).2 := by
    filter_upwards [eventually_spread_eq hd hs η hp, (isOpen_lt hs.norm continuous_const).mem_nhds
      hp] with q hq hq'
    have h6 := hd.eq_zero q (lt_of_lt_of_le hq' (by linarith))
    rw [hq, (eventually_spread_eq hd hs η (p := foot q)
      (by rw [h6, norm_zero]; linarith)).self_of_nhds, hd.eq_self _ h6]
  have h8 := hd.norm_pathDeriv_sub_le hs hpd (hH.1.mdifferentiable (by simp) (foot p)) (hHf hp)
    (hHf (by rw [h6, norm_zero]; linarith)) (unit k)
  rw [norm_unit, mul_one] at h8
  by_cases h9 : foot p ∈ tsupport fun p : ℝ × Y => spread σ d foot η p.1 p.2
  · exact h8.trans (mul_le_mul_of_nonneg_right (h1 p hpd (hσ.mem_regularSet hn1 hv1 (hH.2.2 h9)
      h6)) (Finset.sum_nonneg fun j _ => norm_nonneg _))
  · have h10 : ∑ j, ‖pathDeriv e (spread σ d foot η) (foot p).1 (foot p).2 (unit j)‖ = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [pathDeriv_eq_zero (notMem_tsupport_iff_eventuallyEq.1 h9), norm_zero]
    rw [h10, mul_zero]
    exact h8.trans_eq (by rw [h10, mul_zero])

include hn hn1 hv hv1 hσ hd hc in
/-- On a thin tube the derivatives on the curve are those of the field that is cut off. -/
private theorem exists_norm_le_sum_pathDeriv : ∃ a₀ > 0, ∀ a, 0 < a → a ≤ a₀ →
    ∀ η : ℝ → Y → ℍ[ℝ], IsTestField Ω (spread σ d foot η) → ∀ k t y,
      ‖tubeCutoff σ a t y •
          spread σ d foot (fun s z => pathDeriv e (spread σ d foot η) s z (unit k)) t y‖ ≤
        ∑ j, 2 * ‖pathDeriv e (fun s z => tubeCutoff σ (2 * a) s z • spread σ d foot η s z) t y
          (unit j)‖ := by
  obtain ⟨C, hC, h1⟩ := exists_norm_pathDeriv_spread_sub_le hn hn1 hv hv1 hσ hd hc
  have hdp := hd.pos
  refine ⟨min (d / 8) (1 / (8 * (C + 1))), lt_min (by positivity) (by positivity),
    fun a ha haa η hH k t y => ?_⟩
  have had := haa.trans (min_le_left _ _)
  have haC := (le_div_iff₀ (by positivity)).1 (haa.trans (min_le_right _ _))
  rcases le_or_gt (2 * a / 3) ‖σ t y‖ with h6 | h6
  · rw [tubeCutoff_eq_zero ha h6, zero_smul, norm_zero]
    exact Finset.sum_nonneg fun j _ => by positivity
  have h7 : ‖σ t y‖ < d / 3 := by linarith
  have h8 (j : Fin 4) : pathDeriv e (fun s z => tubeCutoff σ (2 * a) s z • spread σ d foot η s z)
      t y (unit j) = pathDeriv e (spread σ d foot η) t y (unit j) := by
    refine congrFun (pathDeriv_congr ?_) _
    filter_upwards [(isOpen_lt hσ.contMDiff.continuous.norm continuous_const).mem_nhds
      (x := (t, y)) h6] with q hq
    rw [tubeCutoff_eq_one (by positivity) (le_of_lt hq), one_smul]
  simp only [h8, ← Finset.mul_sum]
  have h2 := h1 η hH (t, y) h7
  set M := ∑ j, ‖pathDeriv e (spread σ d foot η) (foot (t, y)).1 (foot (t, y)).2 (unit j)‖
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun j _ => norm_nonneg _
  have h9 : M ≤ ∑ j, (‖pathDeriv e (spread σ d foot η) t y (unit j)‖ + C * ‖σ t y‖ * M) :=
    Finset.sum_le_sum fun j _ => (norm_le_norm_add_norm_sub _ _).trans (add_le_add_right (h2 j) _)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h9
  have h10 : C * ‖σ t y‖ * M ≤ 1 / 8 * M := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (h6.le.trans (by linarith)) hC).trans (by linarith : C * a ≤ _)) hM0
  have h11 : ‖tubeCutoff σ a t y •
      spread σ d foot (fun s z => pathDeriv e (spread σ d foot η) s z (unit k)) t y‖ ≤ M := by
    have h12 := tubeCutoff_mem_Icc (σ := σ) (a := a) (t := t) (y := y)
    rw [norm_smul, Real.norm_of_nonneg h12.1, spread, tubeCutoff_eq_one hdp h7.le, one_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h12.2).trans (Finset.single_le_sum
      (f := fun j => ‖pathDeriv e (spread σ d foot η) (foot (t, y)).1 (foot (t, y)).2 (unit j)‖)
        (fun j _ => norm_nonneg _) (Finset.mem_univ k))
  push_cast at h9
  linarith

include hn hn1 hv hvl hv1 hσ hd hc in
/-- The operator of Dirac on a function that is cut off, in terms of its values on the curve. -/
private theorem exists_norm_sum_le {c : Fin 4 → ℍ[ℝ]} (hc1 : ∀ k, ‖c k‖ = 1) {C₂ : ℝ}
    (hC₂ : 0 ≤ C₂) : ∃ C, 0 ≤ C ∧ ∀ a, 0 < a → a ≤ d / 8 → ∀ η w : ℝ → Y → ℍ[ℝ],
    IsTestField Ω (spread σ d foot η) →
    (∀ t y, σ t y = 0 → ‖∑ k, c k * pathDeriv e (spread σ d foot η) t y (unit k)‖ ≤
      ‖w t y‖ + C₂ * ‖η t y‖) → ∀ t y,
      ‖∑ k, c k * pathDeriv e (fun s z => tubeCutoff σ (2 * a) s z •
          spread σ d foot η s z) t y (unit k)‖ ≤ ‖spread σ d foot w t y‖ +
        ((C + C / a) * ‖spread σ d foot η t y‖ + C * a * ∑ j, ‖tubeCutoff σ (4 * a) t y •
          spread σ d foot (fun s z => pathDeriv e (spread σ d foot η) s z (unit j)) t y‖) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_norm_pathDeriv_spread_sub_le hn hn1 hv hv1 hσ hd hc
  obtain ⟨K, hK⟩ := hσ.exists_fieldBounds hn hn1 hv hvl
  obtain ⟨C₃, hC₃, h3⟩ := exists_abs_pathDeriv_tubeCutoff_le hσ.contMDiff hK.norm_deriv_le
  have hdp := hd.pos
  refine ⟨8 * C₁ + C₂ + 2 * C₃, by positivity, fun a ha had η w hH hw t y => ?_⟩
  have h4 : ∑ k, c k * pathDeriv e (fun s z => tubeCutoff σ (2 * a) s z •
      spread σ d foot η s z) t y (unit k) =
        ∑ k, c k * pathDeriv e (tubeCutoff σ (2 * a)) t y (unit k) •
          spread σ d foot η t y + tubeCutoff σ (2 * a) t y •
            ∑ k, c k * pathDeriv e (spread σ d foot η) t y (unit k) := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pathDeriv_smul ((contMDiff_tubeCutoff hσ.contMDiff (by positivity)).mdifferentiable
      (by simp) (t, y)) (hH.1.mdifferentiable (by simp) (t, y)), mul_add, mul_smul_comm,
      mul_smul_comm]
  have h5 : ‖∑ k, c k * pathDeriv e (tubeCutoff σ (2 * a)) t y (unit k) •
      spread σ d foot η t y‖ ≤ ∑ _k : Fin 4, C₃ / (2 * a) * ‖spread σ d foot η t y‖ := by
    refine norm_sum_le_of_le _ fun k _ => ?_
    rw [norm_mul, hc1, one_mul, norm_smul]
    refine mul_le_mul_of_nonneg_right ((h3 _ (by positivity) t y _).trans_eq ?_) (norm_nonneg _)
    rw [norm_unit, mul_one]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
  rw [h4]
  refine (norm_add_le _ _).trans ?_
  set M := ∑ j, ‖tubeCutoff σ (4 * a) t y •
    spread σ d foot (fun s z => pathDeriv e (spread σ d foot η) s z (unit j)) t y‖ with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun j _ => norm_nonneg _
  have hH0 := norm_nonneg (spread σ d foot η t y)
  have h6 : ‖tubeCutoff σ (2 * a) t y •
      ∑ k, c k * pathDeriv e (spread σ d foot η) t y (unit k)‖ ≤
        ‖spread σ d foot w t y‖ + (C₂ * ‖spread σ d foot η t y‖ + 8 * C₁ * a * M) := by
    rcases le_or_gt (2 * (2 * a) / 3) ‖σ t y‖ with h7 | h7
    · rw [tubeCutoff_eq_zero (by positivity) h7, zero_smul, norm_zero]
      positivity
    have h8 : ‖σ t y‖ < d / 3 := by linarith
    have h9 : σ (foot (t, y)).1 (foot (t, y)).2 = 0 := hd.eq_zero (t, y) (by linarith)
    have h10 := tubeCutoff_mem_Icc (σ := σ) (a := 2 * a) (t := t) (y := y)
    rw [norm_smul, Real.norm_of_nonneg h10.1]
    refine (mul_le_of_le_one_left (norm_nonneg _) h10.2).trans ?_
    have h11 := hw _ _ h9
    have h12 := h1 η hH (t, y) h8
    have h13 : ∑ j, ‖pathDeriv e (spread σ d foot η) (foot (t, y)).1 (foot (t, y)).2 (unit j)‖ =
        M := by
      rw [hM, tubeCutoff_eq_one (by positivity) (by linarith)]
      simp only [spread, tubeCutoff_eq_one hdp h8.le, one_smul]
    rw [h13] at h12
    have h14 : ‖∑ k, c k * pathDeriv e (spread σ d foot η) t y (unit k) -
        ∑ k, c k * pathDeriv e (spread σ d foot η) (foot (t, y)).1 (foot (t, y)).2 (unit k)‖ ≤
          ∑ _k : Fin 4, C₁ * ‖σ t y‖ * M := by
      rw [← Finset.sum_sub_distrib]
      refine norm_sum_le_of_le _ fun k _ => ?_
      rw [← mul_sub, norm_mul, hc1, one_mul]
      exact h12 k
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h14
    have h15 (f : ℝ → Y → ℍ[ℝ]) : spread σ d foot f t y = f (foot (t, y)).1 (foot (t, y)).2 := by
      rw [spread, tubeCutoff_eq_one hdp h8.le, one_smul]
    have h16 : C₁ * ‖σ t y‖ * M ≤ C₁ * (2 * a) * M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC₁) hM0
    have h17 := norm_le_norm_add_norm_sub (∑ k, c k * pathDeriv e (spread σ d foot η)
      (foot (t, y)).1 (foot (t, y)).2 (unit k)) (∑ k, c k *
        pathDeriv e (spread σ d foot η) t y (unit k))
    rw [norm_sub_rev] at h17
    rw [h15 w, h15 η]
    push_cast at h14
    linarith
  have h7 : 0 ≤ C₁ * ‖spread σ d foot η t y‖ := by positivity
  have h8 : 0 ≤ C₂ * a * M := by positivity
  have h9 : (4 : ℕ) * (C₃ / (2 * a) * ‖spread σ d foot η t y‖) =
      2 * C₃ / a * ‖spread σ d foot η t y‖ := by
    push_cast
    field_simp
    ring
  rw [h9] at h5
  have h10 : 0 ≤ (8 * C₁ + C₂) / a * ‖spread σ d foot η t y‖ := by positivity
  have h11 : 0 ≤ C₃ * a * M := by positivity
  have h12 : 0 ≤ C₃ * ‖spread σ d foot η t y‖ := by positivity
  rw [add_div]
  linarith

variable [MeasurableSpace Y] [BorelSpace Y]

omit [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Test fields are cut off. -/
private theorem isTestField_tubeCutoff_smul
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2) {a : ℝ}
    (ha : 0 < a) {f : ℝ → Y → ℍ[ℝ]} (hf : IsTestField Ω f) :
    IsTestField Ω fun t y => tubeCutoff σ a t y • f t y := by
  have h1 : Function.support (fun p : ℝ × Y => tubeCutoff σ a p.1 p.2 • f p.1 p.2) ⊆
      Function.support fun p : ℝ × Y => f p.1 p.2 := fun p hp h0 => hp (by
    show _ • f p.1 p.2 = 0
    rw [show f p.1 p.2 = 0 from h0, smul_zero])
  exact ⟨(contMDiff_tubeCutoff hσ ha).smul hf.1, hf.2.1.mono h1, (closure_mono h1).trans hf.2.2⟩

omit [T2Space Y] in
/-- **The inequality of Minkowski** for finitely many test fields. -/
private theorem pathMean_le_sum (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {ι : Type*} [Fintype ι] {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) {f : ι → ℝ → Y → ℍ[ℝ]}
    (hf : ∀ i, IsTestField Ω (f i)) {F : ℝ → Y → ℍ[ℝ]}
    (h : ∀ t y, ‖F t y‖ ≤ ∑ i, c i * ‖f i t y‖) :
    pathMean e F ≤ ∑ i, c i * pathMean e (f i) := by
  refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (pathMean_nonneg _))
  have hi (i j : ι) := ((hf i).integrable_norm_mul_norm he (hf j).1.continuous).const_mul
    (c i * c j)
  have h1 : pathMean e F ^ 2 ≤ ∫ p : ℝ × Y, ∑ i, ∑ j, c i * c j *
      (‖f i p.1 p.2‖ * ‖f j p.1 p.2‖) ∂(volume.prod (frameVolume e)) := by
    rw [pathMean_sq]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (integrable_finsetSum _
      fun i _ => integrable_finsetSum _ fun j _ => hi i j) (ae_of_all _ fun p => ?_)
    refine (pow_le_pow_left₀ (norm_nonneg _) (h p.1 p.2) 2).trans_eq ?_
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j] at h1
  refine h1.trans ?_
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left ((hf i).integral_norm_mul_norm_le he (hf j))
    (mul_nonneg (hc i) (hc j))).trans_eq (by ring)

omit [T2Space Y] [CompactSpace Y] [BorelSpace Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] in
/-- Both entries of the symbol on the product. -/
private theorem exists_pathSymbol_apply_eq {c : Fin 4 → ℍ[ℝ]} (hc : c = unit ∨ c = star unit) :
    ∃ J : ℍ[ℝ] →L[ℝ] SpinorPair, (∀ w, ‖J w‖ = ‖w‖) ∧
      ∀ k w, pathSymbol 1 (unit k) (J w) = J (c k * w) := by
  rcases hc with rfl | rfl
  · let J : ℍ[ℝ] →L[ℝ] SpinorPair :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm ∘L ContinuousLinearMap.inl ℝ ℍ[ℝ] ℍ[ℝ]
    have hJ (w : ℍ[ℝ]) : ‖J w‖ = ‖w‖ := WithLp.norm_toLp_fst _ _ _ w
    refine ⟨J, hJ, fun k w => congrArg (WithLp.toLp 2) (Prod.ext ?_ (mul_zero _))⟩
    show _ * w = _ * w
    congr 1
    ext <;> simp
  · let J : ℍ[ℝ] →L[ℝ] SpinorPair :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm ∘L ContinuousLinearMap.inr ℝ ℍ[ℝ] ℍ[ℝ]
    have hJ (w : ℍ[ℝ]) : ‖J w‖ = ‖w‖ := WithLp.norm_toLp_snd _ _ _ w
    refine ⟨J, hJ, fun k w => congrArg (WithLp.toLp 2) (Prod.ext (mul_zero _) ?_)⟩
    show _ * w = _ * w
    congr 1
    ext <;> simp

/-- The operator of Dirac controls the derivatives of test fields. -/
private theorem exists_sum_pathMean_le
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {c : Fin 4 → ℍ[ℝ]}
    (hc : c = unit ∨ c = star unit) : ∃ C, 0 ≤ C ∧ ∀ f : ℝ → Y → ℍ[ℝ], IsTestField univ f →
      ∑ k, pathMean e (fun t y => pathDeriv e f t y (unit k)) ≤
        2 * pathMean e (fun t y => ∑ k, c k * pathDeriv e f t y (unit k)) + C * pathMean e f := by
  obtain ⟨C, hC, h⟩ := exists_abs_pathMean_symbol_sub_le he
  refine ⟨4 * C, by positivity, fun f hf => ?_⟩
  obtain ⟨J, hJ, hJc⟩ := exists_pathSymbol_apply_eq hc
  have h1 (k : Fin 4) (t : ℝ) (y : Y) : pathDeriv e (fun t y => J (f t y)) t y (unit k) =
      J (pathDeriv e f t y (unit k)) := by
    rw [pathDeriv_comp (g := J) (hf.1.mdifferentiable (by simp) (t, y)) J.differentiableAt,
      ContinuousLinearMap.fderiv]
  have h2 : IsTestField univ fun t y => J (f t y) :=
    ⟨J.contDiff.comp_contMDiff hf.1, hf.2.1.comp_left (g := J) (map_zero J), subset_univ _⟩
  have h3 := h (fun t y => J (f t y)) 1 h2 (.inl rfl)
  have h4 (t : ℝ) (y : Y) : ∑ k, pathSymbol 1 (unit k) (J (pathDeriv e f t y (unit k))) =
      J (∑ k, c k * pathDeriv e f t y (unit k)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => hJc _ _
  have h5 (g : ℝ → Y → ℍ[ℝ]) : pathMean e (fun t y => J (g t y)) = pathMean e g := by
    simp only [pathMean, hJ]
  simp only [h1, h4, h5] at h3
  have h6 := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun k => pathMean e (fun t y => pathDeriv e f t y (unit k)))
  rw [Finset.card_univ, Fintype.card_fin] at h6
  set X := ∑ k, pathMean e (fun t y => pathDeriv e f t y (unit k))
  set S := pathMean e (fun t y => ∑ k, c k * pathDeriv e f t y (unit k))
  have hX : 0 ≤ X := Finset.sum_nonneg fun k _ => pathMean_nonneg _
  have hS : 0 ≤ S := pathMean_nonneg _
  have hf0 : 0 ≤ pathMean e f := pathMean_nonneg _
  have h7 := (abs_le.1 h3).1
  push_cast at h6
  by_contra hn
  have h8 : 2 * S + 4 * C * pathMean e f < X := not_le.1 hn
  have h9 : 0 ≤ 4 * C * pathMean e f := by positivity
  have h10 := mul_lt_mul_of_pos_right h8 (by linarith : 0 < X)
  have h11 := mul_le_mul_of_nonneg_left (by linarith : 2 * S ≤ X) hS
  linarith [sq X, sq S]

include hn hn1 hv hvl hv1 hσ hd hc

/-- **Norms over tubes** of different radii, for functions that are constant on normal discs. -/
private theorem exists_pathMean_tube_le : ∃ C a₀ : ℝ, 0 ≤ C ∧ 0 < a₀ ∧ ∀ a, 0 < a → a ≤ a₀ →
    ∀ ζ : ℝ → Y → ℍ[ℝ], IsTestField univ ζ → IsTestField Ω (spread σ d foot ζ) →
      IsTestField Ω (spread σ d foot fun t y => ‖ζ t y‖ ^ 2) →
      pathMean e (fun t y => tubeCutoff σ (4 * a) t y • spread σ d foot ζ t y) ≤
        C * pathMean e (fun t y => tubeCutoff σ a t y • spread σ d foot ζ t y) ∧
      pathMean e (spread σ d foot ζ) ≤
        C / a * pathMean e (fun t y => tubeCutoff σ a t y • spread σ d foot ζ t y) := by
  have := isFiniteMeasure_frameVolume he
  obtain ⟨C, ρ₀, h⟩ := exists_integral_spread_le hn hn1 hv hvl hv1 hσ hd hc one_pos
  refine ⟨Real.exp 4 * (3 * (|C| + 1)), min d (3 / max ρ₀ 1), by positivity,
    lt_min hd.pos (by positivity), fun a ha haa ζ hζ hζ' hf => ?_⟩
  have had : a ≤ d := haa.trans (min_le_left _ _)
  have hρ : ρ₀ ≤ 3 / a := by
    rw [le_div_iff₀ ha]
    have h1 := (le_div_iff₀ (by positivity)).1 (haa.trans (min_le_right _ _))
    nlinarith [le_max_left ρ₀ 1]
  obtain ⟨h1, h2⟩ := h (3 / a) hρ (fun t y => ‖ζ t y‖ ^ 2) (hζ.1.continuous.norm.pow 2)
    (hζ.2.1.mono fun p hp h0 => hp (by simp [show ζ p.1 p.2 = 0 from h0]))
    (fun _ _ => sq_nonneg _) hf.2.2
  set F := spread σ d foot fun t y => ‖ζ t y‖ ^ 2 with hF
  set S : ℝ → ℝ → Y → ℍ[ℝ] := fun a t y => tubeCutoff σ a t y • spread σ d foot ζ t y with hS
  have hsq (p : ℝ × Y) : ‖spread σ d foot ζ p.1 p.2‖ ^ 2 ≤ F p.1 p.2 := by
    have h3 := tubeCutoff_mem_Icc (σ := σ) (a := d) (t := p.1) (y := p.2)
    simp only [hF, spread, norm_smul, mul_pow, smul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [Real.norm_of_nonneg h3.1]
    nlinarith [h3.1, h3.2]
  have hSa := isTestField_tubeCutoff_smul hσ.contMDiff ha hζ'
  have h3 : ∫ p in {p : ℝ × Y | 3 / a * ‖σ p.1 p.2‖ ≤ 1}, F p.1 p.2
      ∂(volume.prod (frameVolume e)) ≤ pathMean e (S a) ^ 2 := by
    have hm : MeasurableSet {p : ℝ × Y | 3 / a * ‖σ p.1 p.2‖ ≤ 1} :=
      (isClosed_le (continuous_const.mul hσ.contMDiff.continuous.norm)
        continuous_const).measurableSet
    rw [pathMean_sq, setIntegral_congr_fun (g := fun p : ℝ × Y => ‖S a p.1 p.2‖ ^ 2) hm
      fun p hp => ?_]
    · exact setIntegral_le_integral (hSa.integrable_norm_sq he) (ae_of_all _ fun _ => sq_nonneg _)
    · have h4 : ‖σ p.1 p.2‖ ≤ a / 3 := by
        have h5 : 3 / a * ‖σ p.1 p.2‖ ≤ 1 := hp
        rw [div_mul_eq_mul_div, div_le_one ha] at h5
        linarith
      simp only [hS, hF, spread, tubeCutoff_eq_one ha h4,
        tubeCutoff_eq_one hd.pos (h4.trans (by linarith)), one_smul]
  have h4 : pathMean e (S (4 * a)) ^ 2 ≤ Real.exp 8 * ∫ p : ℝ × Y,
      Real.exp (-(1 * (3 / a) * ‖σ p.1 p.2‖)) * F p.1 p.2 ∂(volume.prod (frameVolume e)) := by
    rw [pathMean_sq, ← integral_const_mul]
    have hE : Continuous fun p : ℝ × Y => Real.exp (-(1 * (3 / a) * ‖σ p.1 p.2‖)) :=
      Real.continuous_exp.comp (continuous_const.mul hσ.contMDiff.continuous.norm).neg
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (((hE.mul
      hf.1.continuous).integrable_of_hasCompactSupport hf.2.1.mul_left).const_mul _)
        (ae_of_all _ fun p => ?_)
    have h5 := (sq_nonneg ‖spread σ d foot ζ p.1 p.2‖).trans (hsq p)
    show ‖tubeCutoff σ (4 * a) p.1 p.2 • spread σ d foot ζ p.1 p.2‖ ^ 2 ≤
      Real.exp 8 * (Real.exp (-(1 * (3 / a) * ‖σ p.1 p.2‖)) * F p.1 p.2)
    rcases le_or_gt (2 * (4 * a) / 3) ‖σ p.1 p.2‖ with h6 | h6
    · rw [tubeCutoff_eq_zero (by positivity) h6, zero_smul, norm_zero, zero_pow two_ne_zero]
      positivity
    · have h7 : 1 ≤ Real.exp 8 * Real.exp (-(1 * (3 / a) * ‖σ p.1 p.2‖)) := by
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        have h8 : 3 / a * ‖σ p.1 p.2‖ ≤ 8 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ ha]
          linarith
        linarith
      have h8 := tubeCutoff_mem_Icc (σ := σ) (a := 4 * a) (t := p.1) (y := p.2)
      rw [norm_smul, mul_pow, Real.norm_of_nonneg h8.1, ← mul_assoc]
      refine (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ h8.1 h8.2)).trans ((hsq p).trans ?_)
      exact le_mul_of_one_le_left h5 h7
  set X := pathMean e (S a)
  have hX : 0 ≤ X := pathMean_nonneg _
  set I := ∫ p : ℝ × Y, F p.1 p.2 ∂(volume.prod (frameVolume e))
  have hF0 (p : ℝ × Y) : 0 ≤ F p.1 p.2 := (sq_nonneg _).trans (hsq p)
  have hI : 0 ≤ I := integral_nonneg hF0
  have h5 : I ≤ |C| * (3 / a) ^ 2 * X ^ 2 := by
    refine h2.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)) h3
      (integral_nonneg hF0) (by positivity))
  have h6 := h4.trans (mul_le_mul_of_nonneg_left (h1.trans ((mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (le_abs_self C) (sq_nonneg (3 / a))) hI).trans
      (mul_le_mul_of_nonneg_left h5 (by positivity)))) (Real.exp_pos 8).le)
  have h7 : pathMean e (spread σ d foot ζ) ^ 2 ≤ I := by
    rw [pathMean_sq]
    exact integral_mono (hζ'.integrable_norm_sq he)
      (hf.1.continuous.integrable_of_hasCompactSupport hf.2.1) hsq
  have hC : |C| ^ 2 ≤ (3 * (|C| + 1)) ^ 2 := by nlinarith [abs_nonneg C]
  have hE : 1 ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
  constructor
  · refine le_of_sq_le_sq (h6.trans ?_) (by positivity)
    have h8 : Real.exp 8 = Real.exp 4 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    calc _ = Real.exp 4 ^ 2 * (|C| ^ 2 * X ^ 2) := by
          rw [h8]
          field_simp
      _ ≤ Real.exp 4 ^ 2 * ((3 * (|C| + 1)) ^ 2 * X ^ 2) := by gcongr
      _ = _ := by ring
  · refine le_of_sq_le_sq (h7.trans (h5.trans ?_)) (by positivity)
    calc _ ≤ (|C| + 1) ^ 2 * (3 / a) ^ 2 * X ^ 2 := by
          gcongr
          nlinarith [abs_nonneg C]
      _ ≤ Real.exp 4 ^ 2 * ((|C| + 1) ^ 2 * (3 / a) ^ 2 * X ^ 2) :=
          le_mul_of_one_le_left (by positivity) (one_le_pow₀ hE)
      _ = _ := by ring

include hΩ

omit hvl [MeasurableSpace Y] [BorelSpace Y] in
/-- Functions that vanish on the curve where a test field vanishes. -/
theorem isTestField_spread_of_tsupport {H : ℝ → Y → ℍ[ℝ]} (hH : IsTestField Ω H)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {ζ : ℝ → Y → W}
    (hζ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => ζ p.1 p.2)
    (h0 : ∀ p : ℝ × Y, σ p.1 p.2 = 0 → p ∉ tsupport (fun p : ℝ × Y => H p.1 p.2) →
      ζ p.1 p.2 = 0) : IsTestField Ω (spread σ d foot ζ) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_discMap hc
  have hZ : IsClosed {p : ℝ × Y | σ p.1 p.2 = 0} :=
    isClosed_eq hσ.contMDiff.continuous continuous_const
  refine isTestField_spread hσ.contMDiff hσ.imQ_mul hn hn1 hv hv1 hd hC0 hC hζ
    (K := {p : ℝ × Y | σ p.1 p.2 = 0} ∩ tsupport fun p : ℝ × Y => H p.1 p.2)
    (hH.2.1.isCompact.inter_left hZ)
    (fun p hp => hσ.mem_regularSet hn1 hv1 (hH.2.2 hp.2) hp.1)
    (fun t y ht hy => ⟨ht, by_contra fun h => hy (h0 (t, y) ht h)⟩) fun p hp hf => ?_
  have h1 : ‖σ (foot p).1 (foot p).2‖ < d := by rw [hf.1, norm_zero]; exact hd.pos
  exact hΩ (foot p) p h1 hp (hd.eq_self _ hf.1) (hH.2.2 hf.2)

/-- **The operator of Dirac** controls the derivatives of functions that are constant on normal
discs. -/
theorem exists_curveMeanOne_le_of_norm_sum_le {c : Fin 4 → ℍ[ℝ]} (hcu : c = unit ∨ c = star unit)
    {K : ℝ} (hK : 0 ≤ K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ η w : ℝ → Y → ℍ[ℝ],
    IsTestField Ω (spread σ d foot η) → IsTestField Ω (spread σ d foot w) →
    (∀ t y, σ t y = 0 → ‖∑ k, c k * pathDeriv e (spread σ d foot η) t y (unit k)‖ ≤
      ‖w t y‖ + K * ‖η t y‖) →
    curveMeanOne e σ d foot η ≤ C * (curveMean e σ d foot w + curveMean e σ d foot η) := by
  have hc1 (k : Fin 4) : ‖c k‖ = 1 := by
    rcases hcu with rfl | rfl
    · exact norm_unit k
    · exact (norm_star _).trans (norm_unit k)
  obtain ⟨C₁, hC₁, h1⟩ := exists_norm_sum_le hn hn1 hv hvl hv1 hσ hd hc hc1 hK
  obtain ⟨a₂, ha₂, h2⟩ := exists_norm_le_sum_pathDeriv hn hn1 hv hv1 hσ hd hc
  obtain ⟨C₃, hC₃, h3⟩ := exists_sum_pathMean_le he hcu
  obtain ⟨C₄, a₄, hC₄, ha₄, h4⟩ := exists_pathMean_tube_le hn hn1 hv hvl hv1 hσ hd hc
  have hdp := hd.pos
  obtain ⟨a, ha, had, haa₂, haa₄, haC⟩ : ∃ a > 0, a ≤ d / 8 ∧ a ≤ a₂ ∧ a ≤ a₄ ∧
      32 * (C₁ * C₄) * a ≤ 1 := by
    refine ⟨min (min (d / 8) (1 / (32 * (C₁ * C₄) + 1))) (min a₂ a₄), lt_min (lt_min (by positivity)
      (by positivity)) (lt_min ha₂ ha₄), (min_le_left _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _), ?_⟩
    have h6 : 0 ≤ 32 * (C₁ * C₄) := by positivity
    refine (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _)) h6).trans ?_
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  refine ⟨1 + C₄ / a * (32 + 16 * (2 * (C₁ + C₁ / a) + C₃)), by positivity,
    fun η w hH hw' hwη => ?_⟩
  set H := spread σ d foot η
  set ζ : Fin 4 → ℝ → Y → ℍ[ℝ] := fun k t y => pathDeriv e H t y (unit k)
  have hH0 (p : ℝ × Y) (hp : p ∉ tsupport fun p : ℝ × Y => H p.1 p.2) (k : Fin 4) :
      ζ k p.1 p.2 = 0 := pathDeriv_eq_zero (notMem_tsupport_iff_eventuallyEq.1 hp) _
  have hζ (k : Fin 4) : IsTestField Ω (ζ k) := hH.pathDeriv he (unit k)
  have hT (k : Fin 4) : IsTestField Ω (spread σ d foot (ζ k)) :=
    isTestField_spread_of_tsupport hn hn1 hv hv1 hσ hd hΩ hc hH (hζ k).1 fun p _ hp => hH0 p hp k
  have hT' (k : Fin 4) : IsTestField Ω (spread σ d foot fun t y => ‖ζ k t y‖ ^ 2) :=
    isTestField_spread_of_tsupport hn hn1 hv hv1 hσ hd hΩ hc hH
      ((contDiff_norm_sq ℝ).comp_contMDiff (hζ k).1) fun p _ hp => by
        rw [hH0 p hp k, norm_zero, zero_pow two_ne_zero]
  set N : ℝ → Y → ℍ[ℝ] := fun t y => tubeCutoff σ (2 * a) t y • H t y with hNdef
  have hN : IsTestField Ω N := isTestField_tubeCutoff_smul hσ.contMDiff (by positivity) hH
  set T : ℝ → Fin 4 → ℝ → Y → ℍ[ℝ] := fun b k t y =>
    tubeCutoff σ b t y • spread σ d foot (ζ k) t y
  have hTb (b : ℝ) (hb : 0 < b) (k : Fin 4) : IsTestField Ω (T b k) :=
    isTestField_tubeCutoff_smul hσ.contMDiff hb (hT k)
  have h5 (k : Fin 4) := h4 a ha haa₄ (ζ k) ⟨(hζ k).1, (hζ k).2.1, subset_univ _⟩ (hT k) (hT' k)
  set X := ∑ k, pathMean e (T a k) with hX
  -- the thin tube
  have h6 : X ≤ 8 * ∑ j, pathMean e (fun t y => pathDeriv e N t y (unit j)) := by
    have h7 (k : Fin 4) : pathMean e (T a k) ≤
        ∑ j, 2 * pathMean e (fun t y => pathDeriv e N t y (unit j)) :=
      pathMean_le_sum he (fun _ => zero_le_two) (fun j => hN.pathDeriv he (unit j))
        (h2 a ha haa₂ η hH k)
    refine (Finset.sum_le_sum fun k _ => h7 k).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    push_cast
    ring
  have h7 := h3 N ⟨hN.1, hN.2.1, subset_univ _⟩
  have h8 : pathMean e N ≤ pathMean e H := by
    have h9 := pathMean_le_sum he (ι := Unit) (c := 1) (fun _ => zero_le_one) (f := fun _ => H)
      (fun _ => hH) (F := N) fun t y => ?_
    · simpa using h9
    · have h10 := tubeCutoff_mem_Icc (σ := σ) (a := 2 * a) (t := t) (y := y)
      simpa [hNdef, norm_smul, abs_of_nonneg h10.1] using
        mul_le_of_le_one_left (norm_nonneg (H t y)) h10.2
  have h9 : pathMean e (fun t y => ∑ k, c k * pathDeriv e N t y (unit k)) ≤
      pathMean e (spread σ d foot w) + ((C₁ + C₁ / a) * pathMean e H +
        C₁ * a * ∑ j, pathMean e (T (4 * a) j)) := by
    have h10 := pathMean_le_sum he (ι := Option (Option (Fin 4)))
      (c := fun i => i.elim 1 fun i => i.elim (C₁ + C₁ / a) fun _ => C₁ * a)
      (f := fun i => i.elim (spread σ d foot w) fun i => i.elim H fun j => T (4 * a) j)
      (F := fun t y => ∑ k, c k * pathDeriv e N t y (unit k)) (Ω := Ω) ?_ ?_ ?_
    · simpa [Fintype.sum_option, Finset.mul_sum] using h10
    · rintro (_ | _ | j) <;> simp only [Option.elim] <;> positivity
    · rintro (_ | _ | j)
      exacts [hw', hH, hTb _ (by positivity) j]
    · intro t y
      simpa [Fintype.sum_option, Finset.mul_sum] using h1 a ha had η w hH hwη t y
  have h10 : ∑ j, pathMean e (T (4 * a) j) ≤ C₄ * X := by
    rw [hX, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => (h5 k).1
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun k _ => pathMean_nonneg _
  have h11 : X ≤ 32 * pathMean e (spread σ d foot w) +
      16 * (2 * (C₁ + C₁ / a) + C₃) * pathMean e H := by
    have h12 := mul_le_mul_of_nonneg_left h10 (by positivity : 0 ≤ C₁ * a)
    have h13 := mul_le_mul_of_nonneg_right haC hX0
    have h14 := mul_le_mul_of_nonneg_left h8 hC₃
    linarith
  -- the derivatives on the curve
  have h12 (k : Fin 4) : spread σ d foot (fun t y =>
      pathDeriv e (fun s z => η (foot (s, z)).1 (foot (s, z)).2) t y (unit k)) =
        spread σ d foot (ζ k) := by
    funext t y
    rcases le_or_gt (2 * d / 3) ‖σ t y‖ with h13 | h13
    · rw [spread, spread, tubeCutoff_eq_zero hdp h13, zero_smul, zero_smul]
    · have h14 : σ (foot (t, y)).1 (foot (t, y)).2 = 0 := hd.eq_zero (t, y) (by linarith)
      rw [spread, spread, ← pathDeriv_congr (f := H) (eventually_spread_eq hd
        hσ.contMDiff.continuous η (p := foot (t, y)) (by rw [h14, norm_zero]; linarith))]
  have h13 : ∑ k, pathMean e (spread σ d foot (ζ k)) ≤ C₄ / a * X := by
    rw [hX, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => (h5 k).2
  simp only [curveMeanOne, curveMean, h12, ← Finset.sum_div]
  rw [← add_div, ← add_div, mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ hdp.le
  have h14 := h13.trans (mul_le_mul_of_nonneg_left h11 (by positivity))
  have h15 : 0 ≤ pathMean e (spread σ d foot w) := pathMean_nonneg _
  have h16 : 0 ≤ pathMean e H := pathMean_nonneg _
  have h17 : 0 ≤ C₄ / a * (16 * (2 * (C₁ + C₁ / a) + C₃)) * pathMean e (spread σ d foot w) := by
    positivity
  have h18 : 0 ≤ C₄ / a * 32 * pathMean e H := by positivity
  linarith

/-- **The linearised equation of the curve** controls the derivatives of normal fields. -/
theorem exists_curveMeanOne_le : ∃ C : ℝ, ∀ η w : ℝ → Y → ℍ[ℝ], IsTestField Set.univ η →
    IsTestField Ω (spread σ d foot η) →
    (∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y)) → IsTestField Set.univ w →
    (∀ t y, σ t y = 0 →
      w t y = curveOperator he u P B σ (normalField he u v σ d foot η) t y) →
    curveMeanOne e σ d foot η ≤ C * (curveMean e σ d foot w + curveMean e σ d foot η) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_norm_sum_sub_curveOperator_le hn hn1 hv hvl hσ hd
  obtain ⟨C, -, h2⟩ := exists_curveMeanOne_le_of_norm_sum_le hn hn1 hv hvl hv1 hσ hd hΩ hc
    (c := star unit) (.inr rfl) hC₁
  obtain ⟨K, hK⟩ := hσ.exists_fieldBounds hn hn1 hv hvl
  refine ⟨C, fun η w hη hH hηv hw hwη => h2 η w hH ?_ fun t y h0 => ?_⟩
  · refine isTestField_spread_of_tsupport hn hn1 hv hv1 hσ hd hΩ hc hH hw.1 fun p hp hpH => ?_
    have h6 : ∀ᶠ q : ℝ × Y in 𝓝 p, normalField he u v σ d foot η q.1 q.2 = 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hpH] with q hq
      show alphaPart _ _ (spread σ d foot η q.1 q.2) = 0
      rw [show spread σ d foot η q.1 q.2 = 0 from hq, alphaPart, mul_zero, zero_mul, sub_zero,
        smul_zero]
    have h7 := norm_le_zero_iff.1 ((hK.norm_dirac_le p.2 0).trans_eq (by rw [norm_zero, mul_zero]))
    rw [hwη p.1 p.2 hp, curveOperator, pathDirac_eq_sum, h6.self_of_nhds, h7]
    simp [VortexSurface.spinorDeriv, normalVector, pathDeriv_eq_zero h6, h6.self_of_nhds]
  · rw [hwη t y h0]
    exact (norm_le_norm_add_norm_sub' _ _).trans
      (add_le_add le_rfl (h1 η hη.1 hηv hH.1 (t, y) h0))

end SeibergWitten.VortexSurface
