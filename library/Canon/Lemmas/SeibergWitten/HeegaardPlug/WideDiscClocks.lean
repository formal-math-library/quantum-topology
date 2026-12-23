/-
Clocks of holomorphic discs are clocks of the wide curves with their surfaces.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClockOfMotion
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageLifts
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RegularSurface
import Canon.Lemmas.SeibergWitten.VortexSurface.WideClock

/-!
# Clocks of discs on wide strips

A clock of a holomorphic disc sees how a point of its tuples moves in a small rectangle. It is a
clock of the wide curves that contain the surface of the disc.

## Main results

* `SeibergWitten.HeegaardPlug.exists_isInvertible_clockOperator_of_near`: near potentials.
* `SeibergWitten.HeegaardPlug.IsDiscPlan.exists_isClock`: **the clocks of discs on wide strips**.
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.TR HeegaardFloer MeasureTheory
open Manifold Metric MonopoleFloer FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open FurtherProofs.PropertyP (isInvertible_of_norm_sub_lt)
open SeibergWitten.LargeField SeibergWitten.VortexSurface Set SymmetricProductSpace Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

/-- The terms of near potentials. -/
private theorem norm_pageStripTerm_sub_le {g : ℕ}
    (S Q : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)) (t : ℝ) :
    ‖(pageStripTerm 0 1 S - pageStripTerm 0 1 Q) t‖ ≤ ‖S - Q‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  have h1 : ‖(sliceTerm 0 1 S t - sliceTerm 0 1 Q t : IntervalFunctions g 0 1 →L[ℝ] _)‖ ≤
      ‖S - Q‖ := by
    rw [sliceTerm_apply, sliceTerm_apply, ← map_sub]
    exact norm_fibreMul_restrict_le (norm_nonneg _) fun s _ => (S - Q).norm_coe_le_norm (s, t)
  have h2 : (pageStripTerm 0 1 S - pageStripTerm 0 1 Q) t x = changeInterval 0 1 0 1
      ((sliceTerm 0 1 S t - sliceTerm 0 1 Q t) (changeInterval 0 1 0 1 x)) := by
    simp only [BoundedContinuousFunction.sub_apply, pageStripTerm_apply, sub_apply,
      ContinuousLinearMap.comp_apply, map_sub]
    abel
  rw [h2]
  have h3 := (changeInterval (d := g) 0 1 0 1).le_of_opNorm_le norm_changeInterval_le x
  have h4 := (sliceTerm 0 1 S t - sliceTerm 0 1 Q t).le_of_opNorm_le_of_le h1 h3
  have h5 := (changeInterval (d := g) 0 1 0 1).le_of_opNorm_le_of_le norm_changeInterval_le h4
  linarith

/-- Potentials near one whose operator with the clock `θ` is invertible. The number `t` does not
depend on the potential and the clock. -/
theorem exists_isInvertible_clockOperator_of_near (g : ℕ) (A : ℝ) :
    let T (S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g))
      (θ : SquarePaths (IntervalFunctions g 0 1) →L[ℝ] Fin 1 → ℝ) :=
      clockOperator (timeGreen (intervalInverse 0 1)) (pageStripTerm 0 1 S) θ
    ∃ t > 0, ∀ {S Q θ}, ‖S - Q‖ ≤ t → ((T Q θ).coprod (0 : (Fin 0 → ℝ) →L[ℝ] _)).IsInvertible →
      (∀ x, ‖x‖ ≤ A * ‖(T Q θ).coprod (0 : (Fin 0 → ℝ) →L[ℝ] _) x‖) →
        (T S θ).IsInvertible ∧ ∀ x, ‖x‖ ≤ 2 * |A| * ‖T S θ x‖ := by
  set R : SquarePaths (IntervalFunctions g 0 1) →L[ℝ] SquarePaths (IntervalFunctions g 0 1) :=
    timeGreen (intervalInverse 0 1)
  intro T
  refine ⟨(2 * (|A| + 1) * (‖R‖ + 1))⁻¹, by positivity, fun {S Q θ} hSQ hinv hA => ?_⟩
  replace hinv : (T Q θ).IsInvertible := by
    have h1 : T Q θ = (T Q θ).coprod (0 : (Fin 0 → ℝ) →L[ℝ] _) ∘L .inl ℝ _ _ :=
      (ContinuousLinearMap.coprod_comp_inl _ _).symm
    rw [h1]
    exact hinv.comp ⟨.equivOfInverse (.inl ℝ _ _) (.fst ℝ _ _) (fun _ => rfl)
      fun _ => Prod.ext rfl (Subsingleton.elim _ _), rfl⟩
  replace hA (x : SquarePaths (IntervalFunctions g 0 1)) : ‖x‖ ≤ A * ‖T Q θ x‖ := by
    have h1 := hA (x, 0)
    rwa [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), ContinuousLinearMap.coprod_apply,
      zero_apply, add_zero] at h1
  have hA1 : 0 < |A| + 1 := by positivity
  have hR : 0 < ‖R‖ + 1 := by positivity
  have h1 : ‖T S θ - T Q θ‖ ≤ (2 * (|A| + 1))⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    have h1 : (T S θ - T Q θ) x =
        (fibreMul volume 2 (pageStripTerm 0 1 S - pageStripTerm 0 1 Q) (R x), 0) :=
      Prod.ext (DFunLike.congr_fun (greenOperator_sub R _ _) x) (sub_self _)
    rw [h1, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    refine (norm_fibreMul_le (norm_pageStripTerm_sub_le S Q) (R x)).trans
      ((mul_le_mul hSQ (R.le_opNorm x) (norm_nonneg _) (by positivity)).trans ?_)
    rw [mul_inv, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
    rw [mul_assoc]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [inv_mul_le_iff₀ hR]
    linarith
  refine ⟨isInvertible_of_norm_sub_lt hinv (c := (|A| + 1)⁻¹) (fun x => ?_)
    (h1.trans_lt (inv_strictAnti₀ hA1 (by linarith))), fun x => ?_⟩
  · rw [inv_mul_le_iff₀ hA1]
    exact (hA x).trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self A]) (norm_nonneg _))
  · have h2 := (T S θ - T Q θ).le_of_opNorm_le h1 x
    rw [sub_apply, norm_sub_rev] at h2
    have h3 := (norm_le_norm_add_norm_sub' _ _).trans (add_le_add_right h2 _)
    have h4 := (hA x).trans (mul_le_mul (le_abs_self A) h3 (norm_nonneg _) (abs_nonneg A))
    have h5 : |A| * ((2 * (|A| + 1))⁻¹ * ‖x‖) ≤ ‖x‖ / 2 := by
      rw [← mul_assoc, div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
      rw [mul_inv, ← mul_assoc, mul_comm |A|, mul_assoc]
      refine mul_le_of_le_one_right (by norm_num) ?_
      rw [mul_inv_le_iff₀ hA1]
      linarith
    linarith

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The normal field of a clock lives where the clock does. -/
private theorem mem_tsupport_clockField {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : M) → TangentSpace (𝓡 3) y} {v : ℝ → M → Fin 3 → ℝ} {σ : ℝ → M → ℍ[ℝ]} {b : ℝ → ℝ}
    {η : M → Fin 3 → ℝ} {t : ℝ} {y : M} (h : clockNormal he u v σ b η t y ≠ 0) :
    (t, y) ∈ tsupport fun p : ℝ × M => clockField he b η p.1 p.2 := by
  refine subset_tsupport _ fun h0 => h ?_
  have h1 : (2 * b t) • imQ (fun k => frameCurl he (fun i y => η y i) k y) = 0 :=
    congrArg (fun x : SpinorPair => x.fst) h0
  rcases smul_eq_zero.1 h1 with h2 | h2
  · rw [clockNormal, (mul_eq_zero.1 h2).resolve_left two_ne_zero, zero_smul]
  · have h3 : pathDeriv e σ t y 0 = 0 := (derivMap_apply σ (t, y) 0).symm.trans (map_zero _)
    rw [clockNormal, h2, h3, ← alphaMap_apply, map_zero, mul_zero, smul_zero]

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [Nonempty S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ : ℝ} {X : Fin g ⊕ Fin g → ℂ → ℂ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : S} {x y : SymmetricProductSpace S g}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {n : ℕ}

/-- **The clock of a disc** is a clock of the wide curves that contain the surface of the disc. The
form `θ` on functions on the strip and the potential `Q` are those of the disc, and the potential of
the curve is near `Q`. The bound does not depend on the curve. -/
theorem IsDiscPlan.exists_isClock (hD : IsPlugDiagram a b c T) (R : RegularDisc p a b s x y u n)
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) X)
    (C : StripClock (fun ζ => stripForm u (ζ.re, ζ.im)) (c.symm '' closedBall 0 1))
    {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} (hG : IsDiscFrame R.chart R.curve G)
    (Q : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)) (A : ℝ) :
    ∃ A' t₁ : ℝ, 0 < t₁ ∧ ∀ (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁
        (fun ζ => stripForm u (ζ.re, ζ.im)) X t₁) {x₁ r : ℝ} {E : Set ℂ} {π : ℝ × M → ℂ}
      {N N' : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]} {χ : PageFunction c}
      {θ : SquarePaths (IntervalFunctions g 0 1) →L[ℝ] Fin 1 → ℝ} {Y : WideCurve M g},
      let m₀ : ℝ := -D.μ / (1 - 2 * ε)
      let k₀ : ℝ := (1 - 2 * ε + 2 * D.μ) / (1 - 2 * ε)
      let β (t : ℝ) : ℝ := C.im (t / (1 - 2 * ε + 2 * D.μ))
      -- the part over the pages
      D.IsOverPages x₁ r E → D.IsMotionMap R.chart R.curve E π N N' →
      tsupport C.re ×ℂ tsupport C.im ⊆ E →
      -- the clock
      (∀ p t, χ.1 (p, t) = -((1 - 2 * ε + 2 * D.μ)⁻¹ ^ 2) *
        C.re ((2 - t - ε + D.μ) / (1 - 2 * ε + 2 * D.μ)) * C.weight p) → ‖θ‖ ≤ A →
      (∀ {α β : ℝ} {f : ℂ → EuclideanSpace ℂ (Fin g)} {x : SquarePaths (IntervalFunctions g α β)},
        α ≤ 0 → 1 ≤ β → AEStronglyMeasurable f → IsPlanePath f x →
          θ ((changeInterval α β 0 1).compLpL 2 volume x) 0 =
            ∫ ζ : ℂ, ⟪(C.re ζ.re * C.im ζ.im) • C.direction,
              pointVelocity R.chart C.chart C.center C.radius
                ((ζ.re, ζ.im), CR.rep R.curve (ζ.re, ζ.im))
                (G (ζ.re, ζ.im) (f (m₀ + k₀ * ζ)).ofLp)⟫) →
      let T := (clockOperator (timeGreen (intervalInverse 0 1)) (pageStripTerm 0 1 Q) θ).coprod
        (0 : (Fin 0 → ℝ) →L[ℝ] _)
      T.IsInvertible → (∀ x, ‖x‖ ≤ A * ‖T x‖) →
      -- the curve
      ‖Y.S - Q‖ ≤ t₁ → Y.v = D.v → Y.σ = D.σ → Y.foot = D.foot → interior Y.Ω ⊆ D.domain →
      tsupport (fun p : ℝ × M => clockField D.field.isFrame β (F.pageField χ) p.1 p.2) ⊆
        interior Y.Ω →
      (∀ p, (m₀ + k₀ * π p).re ∈ Ioo 0 1 → Y.π p = m₀ + k₀ * π p ∧
        ∀ b, Y.L p b = N p (G ((π p).re, (π p).im) b.ofLp)) →
      Y.IsClock D.field.isFrame D.u A' β (F.pageField χ)
        ((fun ζ : ℂ => m₀ + k₀ * ζ) '' (tsupport C.re ×ℂ tsupport C.im)) θ := by
  have hε := hP.mem_Ioc
  have hc := C.isStripClock
  have hz : c.symm 0 ∈ c.symm '' closedBall (0 : ℂ) 1 := ⟨0, by simp, rfl⟩
  have hsheet {ζ : ℂ} (hζ : stripForm u (ζ.re, ζ.im) ∈ onePoint C.chart C.center C.radius g) :
      let s := C.center + coordinate C.chart C.center C.radius (stripForm u (ζ.re, ζ.im)) + 0
      s ∈ ball C.center C.radius ∧ C.chart.symm s ∈ points (stripForm u (ζ.re, ζ.im)) := by
    obtain ⟨t, h1, h2, h3, h4⟩ := exists_points_eq_cons_coordinate hζ rfl
    simp only [add_zero]
    refine ⟨?_, h1 ▸ Multiset.mem_cons_self _ _⟩
    rwa [coordinate_eq h1 h2 h3 h4, add_sub_cancel, mem_ball_iff_norm]
  obtain ⟨t₁, ht₁, h1⟩ := hP.exists_isDualField_clockNormal hD C
  obtain ⟨t₂, ht₂, h2⟩ := hP.exists_isDualField hD C
  obtain ⟨K', t₃, ht₃, h3⟩ := hP.exists_curveIntegral_le_of_isDualField
    (isSheetChart_of_onePoint R.isHolomorphicDisk hc.mem_maximalAtlas hc.closedBall_subset)
    ((C.isPlaneTest hz).mono fun ζ hζ => ⟨hζ.1, hζ.2.1, (hsheet hζ.2.1).1⟩) fun ζ hζ => by
      obtain ⟨h1, h2, -, h3⟩ := (C.isPlaneTest hz).tsupport_subset hζ
      exact ⟨h1, fun h => h3 (h ▸ (hsheet h2).2)⟩
  obtain ⟨t₄, ht₄, h4⟩ := exists_isInvertible_clockOperator_of_near g A
  refine ⟨|K'| + 2 * |A|, min (min t₁ t₂) (min t₃ t₄), by positivity,
    fun D {x₁ r E π N N' χ θ Y} => ?_⟩
  intro m₀ k₀ β hE hm hCE hχ hθA hθ _ hinv hA hYS hv hσ hfoot hΩ hsupp hpage
  obtain ⟨⟨ht1, ht2⟩, ht3, ht4⟩ := le_min_iff.1 (le_refl (min (min t₁ t₂) (min t₃ t₄))) |>.imp
    le_min_iff.1 le_min_iff.1
  -- the function on the pages
  obtain ⟨χ', hχ', hχs, hβ, hβc, -⟩ := h2 D.μ ⟨D.pos, D.le.trans ht2⟩
  obtain rfl : χ = χ' := Subtype.ext (funext fun x => (hχ x.1 x.2).trans (hχ' x.1 x.2).symm)
  -- the normal field of the clock
  obtain ⟨h5, h6⟩ := h1 (D.ofLE ht1) hχ fun t y _ hs =>
    interior_maximal hΩ isOpen_interior (hsupp (mem_tsupport_clockField hs))
  have h7 : D.IsDualField (fun x => (x.1, C.chart.symm (C.center +
      coordinate C.chart C.center C.radius (stripForm u (x.1.re, x.1.im)) + x.2)))
      (fun ζ => (C.re ζ.re * C.im ζ.im) • C.direction) 0
      (clockNormal D.field.isFrame D.u D.v D.σ β (F.pageField χ)) :=
    ⟨h5.isTestField, h5.isNormal, h5.mem_region, h5.abs_sub_le⟩
  have hplace (ζ : ℂ) (hζ : ζ ∈ E) : (m₀ + k₀ * ζ : ℂ).re ∈ Ioo 0 1 := by
    have h := hE.mem_Ioo ζ hζ
    have hl : 0 < 1 - 2 * ε := by linarith [hε.2]
    have h' : (m₀ + k₀ * ζ : ℂ).re = (-D.μ + (1 - 2 * ε + 2 * D.μ) * ζ.re) / (1 - 2 * ε) := by
      rw [add_re, ofReal_re, re_ofReal_mul]
      ring
    rw [h']
    exact ⟨div_pos (by linarith [h.1]) hl, (div_lt_one hl).2 (by linarith [h.2])⟩
  obtain ⟨h8, h9⟩ := h4 (hYS.trans ht4) hinv hA
  have hA' : 2 * |A| ≤ |K'| + 2 * |A| := le_add_of_nonneg_left (abs_nonneg _)
  exact
    { contDiff := hβ
      hasCompactSupport := hβc
      contMDiff := (F.contMDiff_indicator χ).smul F.contMDiff
      tsupport_subset := hsupp
      exists_apply_eq := fun {t y} h0 h => by
        rw [hσ] at h0
        rw [hv, hσ] at h ⊢
        obtain ⟨ζ, hζ, h10, b, w, h11, h12⟩ := h6 t y h0 h
        have hζE := hCE hζ
        have hq := hc.mem_onePoint ζ hζ.1 hζ.2
        have hζs := hE.mem_strip hε ζ hζE
        obtain ⟨h13, h14, -⟩ := hm.eq_pageMotion ζ hζE C.chart hc.mem_maximalAtlas C.center C.radius
          hc.closedBall_subset hq
        obtain ⟨t', k1, k2, k3, k4⟩ := exists_points_eq_cons_coordinate hq rfl
        rw [← (pointVelocity_pointMotion R.isDiscChart R.isSectionOf hc.mem_maximalAtlas
          hc.closedBall_subset ⟨⟨hζs.1.le, hζs.2.le⟩, mem_univ _⟩ k1 k2 k3 k4 b).1] at h12
        have k5 := derivMap_eq_pageMotion_sheet F hε (fun x hx hx' => (hP.isProductAt x hx hx').1)
          R.isHolomorphicDisk D.isDiscSection.isCurveSetting.isNormalSection.contMDiff
          (hE.mem_Ioo ζ hζE) hc.mem_maximalAtlas hc.closedBall_subset hζs hq
          (hE.mem_region ζ hζE _ (k1 ▸ Multiset.mem_cons_self _ _)).1 h12
        have k6 : F.pageMap (narrowPoint ε D.μ (ζ, C.chart.symm (C.center +
            coordinate C.chart C.center C.radius (stripForm u (ζ.re, ζ.im)) + 0))) = (t, y) := h10
        rw [add_zero] at k6
        simp only [k6] at h13 h14
        have k7 := hplace _ (h13.symm ▸ hζE)
        obtain ⟨k8, k9⟩ := hpage (t, y) k7
        obtain ⟨v, hv'⟩ := (hG.bijective (ζ.re, ζ.im) ⟨⟨hζs.1.le, hζs.2.le⟩, mem_univ _⟩).2
          (pointMotion R.inverse u C.chart C.center C.radius (ζ.re, ζ.im) b)
        refine ⟨⟨ζ, hζ, by rw [k8, h13]⟩, k8 ▸ Ioo_subset_Icc_self k7, WithLp.toLp 2 v, ?_⟩
        rw [k9, h13, hv', h14, ← k5]
        exact h11.symm
      curveIntegral_le := by
        rw [hσ, hv, hfoot]
        refine (h3 (D.ofLE ht3) _ ⟨h5.isTestField, h5.isNormal, h5.mem_region,
          fun η h k1 k2 k3 => (h5.abs_sub_le η h k1 k2 k3).trans
            (mul_le_mul_of_nonneg_right ht₃.le (Real.sqrt_nonneg _))⟩).trans ?_
        rw [← sq_abs K']
        exact pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_right (by positivity)) 2
      apply_eq := fun {α β a x} hα hβ ha hx => by
        rw [hσ, hv, hfoot, hθ hα hβ ha.contDiff.continuous.aestronglyMeasurable hx]
        refine (hm.curveIntegral_clockNormal_frame hD R.isWhitneyDisk R.isDiscChart
          R.isHolomorphicDisk R.isSectionOf hP hE C hCE hχ hχs h7 hG.contDiffOn ha.contDiff
          (m := m₀) (k := k₀) fun t y _ hζ => ?_).symm
        obtain ⟨k1, k2⟩ := hpage (t, y) (hplace _ (hCE hζ))
        rw [k2, k1]
      norm_le := by linarith [le_abs_self A, abs_nonneg K', abs_nonneg A]
      isInvertible := h8
      norm_le_mul := fun x => (h9 x).trans (mul_le_mul_of_nonneg_right hA' (norm_nonneg _)) }

end SeibergWitten.HeegaardPlug
