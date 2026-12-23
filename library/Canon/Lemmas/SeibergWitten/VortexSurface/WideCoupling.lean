/-
The modes of functions that are cut off on the wide strip of a holomorphic curve.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.CutNorms
import Canon.Lemmas.SeibergWitten.VortexSurface.WideCuts
import Canon.Lemmas.SeibergWitten.VortexSurface.WideModes
import Canon.Lemmas.SeibergWitten.VortexSurface.WideOperator
import Canon.Lemmas.SeibergWitten.VortexSurface.WideSplit

/-!
# Modes of functions that are cut off

Functions on the wide strip of a holomorphic curve are cut off near its edges, and near the points
that are left out. Their modes test the linearised Seiberg-Witten equations.

## Main results

* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_norm_mode_cutStrip_le`: the norms of these
  modes.
* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_abs_inner_sub_le`: the equations.
-/

open Complex FloerAnalysis Manifold MeasureTheory
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface
open SeibergWitten.VortexLine Set
open scoped ContDiff Quaternion RealInnerProductSpace Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface.WideCurve

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ} {K κ A r ℓ α β h κ₀ : ℝ} {f : ℂ → ℝ}
  {p q q' : Fin g → Bool → ℝ} {X : WideCurve Y g} {η η₂ : Fin g → ℝ → ℝ} {τ τ₂ : ℂ → ℝ}

omit [T2Space Y] [CompactSpace Y] in
/-- At each point of the curve the field of a function that is cut off is a multiple of the field of
the function that is cut off farther out. -/
theorem IsWide.norm_apply_cutStrip_sq_le (hX : X.IsWide he u K κ A r ℓ α β h p q q')
    (hη : ∀ j s, η j s ∈ Icc (0 : ℝ) 1) (hη1 : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, η j s = 1)
    (hη2 : ∀ j s, η j s ≠ 0 → η₂ j s = 1) (hτ : ∀ z, τ z ∈ Icc (0 : ℝ) 1)
    (hτ2 : ∀ z, τ z ≠ 0 → τ₂ z = 1) {t : ℝ} {y : Y} (h0 : X.σ t y = 0)
    (a : ℂ → EuclideanSpace ℂ (Fin g))
    (h1 : ∀ j, X.π (t, y) ∉ stripPart r X.Z q' j → cutStrip η τ a (X.π (t, y)) j = 0) :
    ‖X.L (t, y) (cutStrip η τ a (X.π (t, y)))‖ ^ 2 ≤
      ⟪X.L (t, y) (cutStrip η τ a (X.π (t, y))), X.L (t, y) (cutStrip η₂ τ₂ a (X.π (t, y)))⟫ := by
  set z := X.π (t, y) with hz
  have key {s s₂ : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs2 : s ≠ 0 → s₂ = 1)
      (e1 : X.L (t, y) (cutStrip η τ a z) = s • X.L (t, y) (a z))
      (e2 : X.L (t, y) (cutStrip η₂ τ₂ a z) = s₂ • X.L (t, y) (a z)) :
      ‖X.L (t, y) (cutStrip η τ a z)‖ ^ 2 ≤
        ⟪X.L (t, y) (cutStrip η τ a z), X.L (t, y) (cutStrip η₂ τ₂ a z)⟫ := by
    rw [e1, e2]
    rcases eq_or_ne s 0 with rfl | h2
    · simp
    · rw [hs2 h2, one_smul, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs]
      exact mul_le_mul_of_nonneg_right (by nlinarith [hs.1, hs.2]) (sq_nonneg _)
  by_cases h2 : z.re ∈ Icc 0 1
  · have h3 (j : Fin g) : η j z.re = 1 := hη1 j _ h2
    refine key (hτ z) (hτ2 z) ?_ ?_ <;> rw [← map_smul] <;> congr 1 <;> ext j
    · simp [cutStrip, h3]
    · simp [cutStrip, hη2 j z.re (by simp [h3])]
  · by_cases h3 : ∃ i, z ∈ stripPart r X.Z q' i
    · obtain ⟨i, hi⟩ := h3
      obtain ⟨j, hj, h4⟩ := hX.isWideLift.exists_eq h0 hi h2
      refine key (s := η j z.re * τ z) (s₂ := η₂ j z.re * τ₂ z)
        ⟨mul_nonneg (hη j _).1 (hτ z).1, mul_le_one₀ (hη j _).2 (hτ z).1 (hτ z).2⟩ (fun h5 => ?_)
        ?_ ?_
      · rw [hη2 _ _ (left_ne_zero_of_mul h5), hτ2 _ (right_ne_zero_of_mul h5), one_mul]
      · rw [← map_smul]
        exact (h4 _ _ (by simp [cutStrip])).1
      · rw [← map_smul]
        exact (h4 _ _ (by simp [cutStrip])).1
    · have h4 : cutStrip η τ a z = 0 := by
        ext j
        exact h1 j fun h5 => h3 ⟨j, h5⟩
      simp [h4]

omit [T2Space Y] [CompactSpace Y] in
/-- Functions on the strip are normal fields, whose products can be integrated over the curve. -/
theorem IsWide.exists_curveField (hX : X.IsWide he u K κ A r ℓ α β h p q q')
    {a : ℂ → EuclideanSpace ℂ (Fin g)}
    (ha : ∀ j, IsPlaneTest (stripPart r X.Z q' j) fun z => a z j) : ∃ x : ℝ → Y → ℍ[ℝ],
      (Continuous fun p : ℝ × Y => x p.1 p.2) ∧
      (∀ t y, X.σ t y = 0 → x t y = X.L (t, y) (a (X.π (t, y)))) ∧
      ∀ w : ℝ → Y → ℍ[ℝ], (Continuous fun p : ℝ × Y => w p.1 p.2) →
        IsCurveFunction X.σ X.Ω fun t y => ⟪x t y, w t y⟫ := by
  obtain ⟨K', hL⟩ := hX.isWideLift.exists_isStripLift
  obtain ⟨x, _, hx, -, -, hx0, hxΩ⟩ := hL.exists_field a ha
  have hR := hX.isCurveSetting.isRetraction
  refine ⟨x, hx.1.continuous, fun t y h0 => (hx0 t y h0).1, fun w hw => ⟨hx.1.continuous.inner hw,
    hx.2.1.mono fun p hp h0 => hp (by simp [show x p.1 p.2 = 0 from h0]), ?_⟩⟩
  have h1 := hxΩ {p | ‖X.σ p.1 p.2‖ < X.d → X.π (X.foot p) ∈ tsupport a} fun p h1 h2 _ => h2
  intro p hp
  have h2 : p ∈ tsupport fun p : ℝ × Y => spread X.σ X.d X.foot x p.1 p.2 := by
    refine closure_mono (fun p hp h0 => hp.2 ?_) hp
    change ⟪x p.1 p.2, w p.1 p.2⟫ = 0
    rw [(spread_of_eq_zero hR hp.1).symm.trans h0, inner_zero_left]
  have hσ := hX.isCurveSetting.isNormalSection.contMDiff.continuous
  have h3 : X.σ p.1 p.2 = 0 := (isClosed_eq hσ continuous_const).closure_subset
    (closure_mono inter_subset_left hp)
  have h4 := h1.2.2 h2 (by
    rw [h3, norm_zero]
    exact hR.pos)
  rw [hR.eq_self p h3] at h4
  have h5 : tsupport a ⊆ ⋃ j, tsupport fun z => a z j := closure_minimal (fun z hz => by
    by_contra h5
    simp only [mem_iUnion, not_exists] at h5
    exact hz (PiLp.ext fun j => image_eq_zero_of_notMem_tsupport (f := fun z => a z j) (h5 j)))
      (isClosed_iUnion_of_finite fun j => isClosed_tsupport _)
  obtain ⟨j, hj⟩ := mem_iUnion.1 (h5 h4)
  exact interior_subset (hL.mem_interior j p.1 p.2 h3 ((ha j).tsupport_subset hj))

/-- **The products of fields that are cut off**, integrated over the curve. -/
theorem IsWide.curveIntegral_cutStrip_le (hX : X.IsWide he u K κ A r ℓ α β h p q q')
    (hη : ∀ j s, η j s ∈ Icc (0 : ℝ) 1) (hη1 : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, η j s = 1)
    (hη2 : ∀ j s, η j s ≠ 0 → η₂ j s = 1) (hτ : ∀ z, τ z ∈ Icc (0 : ℝ) 1)
    (hτ2 : ∀ z, τ z ≠ 0 → τ₂ z = 1) {a : ℂ → EuclideanSpace ℂ (Fin g)}
    (ha : ∀ j, IsPlaneTest (stripPart r X.Z q' j) fun z => cutStrip η τ a z j)
    (ha2 : ∀ j, IsPlaneTest (stripPart r X.Z q' j) fun z => cutStrip η₂ τ₂ a z j) :
    curveIntegral e X.σ X.foot (fun t y => ‖X.L (t, y) (cutStrip η τ a (X.π (t, y)))‖ ^ 2) ≤
      curveIntegral e X.σ X.foot fun t y => ⟪X.L (t, y) (cutStrip η τ a (X.π (t, y))),
        X.L (t, y) (cutStrip η₂ τ₂ a (X.π (t, y)))⟫ := by
  obtain ⟨x, hx, hx0, h1⟩ := hX.exists_curveField ha
  obtain ⟨w, hw, hw0, -⟩ := hX.exists_curveField ha2
  have hS := hX.isCurveSetting
  have h2 := curveIntegral_le (contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero)
    (fun y => dotProduct_direction_self he u (hS.field_ne_zero y)) hS.contMDiff
    hS.exists_norm_pathDerivs_le hS.dotProduct_self hS.isNormalSection hS.isRetraction
    hS.exists_norm_le (h1 x hx) (h1 w hw) fun t y h0 => ?_
  · refine (hS.curveIntegral_congr fun t y h0 => ?_).trans_le
      (h2.trans_eq (hS.curveIntegral_congr fun t y h0 => ?_))
    · rw [hx0 t y h0, real_inner_self_eq_norm_sq]
    · rw [hx0 t y h0, hw0 t y h0]
  · rw [hx0 t y h0, hw0 t y h0, real_inner_self_eq_norm_sq]
    exact hX.norm_apply_cutStrip_sq_le hη hη1 hη2 hτ hτ2 h0 a fun j hj => by_contra fun h3 =>
      hj ((ha j).tsupport_subset (subset_tsupport _ h3))

/-- **The modes of functions that are cut off** bound these functions, and their products with modes
of functions that are cut off farther out are not smaller than their squares. -/
theorem IsWide.exists_norm_mode_cutStrip_le (hX : X.IsWide he u K κ A r ℓ α β h p q q')
    (hK : 0 ≤ K) (hf : IsProfile κ₀ f) (hκ₀ : 0 < κ₀) : ∃ C, 0 ≤ C ∧
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : (ℝ → Y → SpinorPair) → H}
      {ρ : ℝ} {a : ℂ → EuclideanSpace ℂ (Fin g)} {x : SquarePaths (IntervalFunctions g α β)}
      {η η₂ : Fin g → ℝ → ℝ} {τ τ₂ : ℂ → ℝ}, 1 ≤ ρ →
      (∀ V W, IsTestField univ V → IsTestField univ W →
        ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      (∀ j s, η j s ∈ Icc (0 : ℝ) 1) → (∀ j, ∀ s ∈ Icc (0 : ℝ) 1, η j s = 1) →
      (∀ j s, η j s ≠ 0 → η₂ j s = 1) → (∀ z, τ z ∈ Icc (0 : ℝ) 1) →
      (∀ z, τ z ≠ 0 → τ₂ z = 1) → (∀ j s, η₂ j s ∈ Icc (0 : ℝ) 1) →
      (∀ j, ∀ s ∉ Icc α β, η₂ j s = 0) → (∀ z, τ₂ z ∈ Icc (0 : ℝ) 1) →
      (∀ j, IsPlaneTest (stripPart r X.Z q' j) fun z => cutStrip η τ a z j) →
      (∀ j, IsPlaneTest (stripPart r X.Z q' j) fun z => cutStrip η₂ τ₂ a z j) →
      IsPlanePath a x → let m := ι (X.mode he u κ₀ f ρ (cutStrip η τ a))
      ‖m‖ ^ 2 ≤ ⟪m, ι (X.mode he u κ₀ f ρ (cutStrip η₂ τ₂ a))⟫ + C / ρ * ‖x‖ ^ 2 ∧
        ∫ z, ‖cutStrip η τ a z‖ ^ 2 ≤ K * ‖m‖ ^ 2 + C / ρ * ‖x‖ ^ 2 := by
  obtain ⟨C, hC, h1⟩ := hX.exists_abs_integral_mode_sub_le hf hκ₀
  refine ⟨(2 + K) * C, by positivity, fun {H} _ _ {ι ρ a x η η₂ τ τ₂} hρ hι hη hη1 hη2 hτ hτ2 hη₂
    hη0 hτ₂ hc hc2 hx => ?_⟩
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  have hη0' (j : Fin g) (s : ℝ) (hs : s ∉ Icc α β) : η j s = 0 := by
    by_contra h2
    exact one_ne_zero ((hη2 j s h2).symm.trans (hη0 j s hs))
  have hcc := (contDiff_of_isPlaneTest hc).continuous
  have hcs := hasCompactSupport_of_isPlaneTest hc
  have h2 := hx.integral_norm_cutStrip_sq_le hη hη0' hτ hcc hcs
  have h3 := hx.integral_norm_cutStrip_sq_le hη₂ hη0 hτ₂ (contDiff_of_isPlaneTest hc2).continuous
    (hasCompactSupport_of_isPlaneTest hc2)
  have h4 : √(∫ z, ‖cutStrip η τ a z‖ ^ 2) ≤ ‖x‖ := Real.sqrt_le_left (norm_nonneg x) |>.2 h2
  have h5 : √(∫ z, ‖cutStrip η₂ τ₂ a z‖ ^ 2) ≤ ‖x‖ := Real.sqrt_le_left (norm_nonneg x) |>.2 h3
  obtain ⟨i1, h6⟩ := h1 ρ _ _ hρ hc hc
  obtain ⟨-, h7⟩ := h1 ρ _ _ hρ hc hc2
  obtain ⟨i2, -⟩ := h1 ρ _ _ hρ hc2 hc2
  have h8 := hX.curveIntegral_cutStrip_le hη hη1 hη2 hτ hτ2 hc hc2
  have h9 : C / ρ * (√(∫ z, ‖cutStrip η τ a z‖ ^ 2) * √(∫ z, ‖cutStrip η τ a z‖ ^ 2)) ≤
      C / ρ * ‖x‖ ^ 2 := by
    rw [sq]
    gcongr
  have k1 : C / ρ * (√(∫ z, ‖cutStrip η τ a z‖ ^ 2) * √(∫ z, ‖cutStrip η₂ τ₂ a z‖ ^ 2)) ≤
      C / ρ * ‖x‖ ^ 2 := by
    rw [sq]
    gcongr
  have k2 := hX.isWideLift.integral_le hcc hcs fun j => (hc j).tsupport_subset
  intro m
  have k3 : ‖m‖ ^ 2 = _ := (real_inner_self_eq_norm_sq m).symm.trans (hι _ _ i1 i1)
  simp only [real_inner_self_eq_norm_sq] at h6 k3
  rw [hι _ _ i1 i2, k3]
  obtain ⟨l1, l2⟩ := abs_le.1 (h6.trans h9)
  have k4 := mul_le_mul_of_nonneg_left (neg_le_sub_iff_le_add.1 l1) hK
  have k5 : 0 ≤ C / ρ * ‖x‖ ^ 2 := by positivity
  have k6 : (2 + K) * C / ρ * ‖x‖ ^ 2 = 2 * (C / ρ * ‖x‖ ^ 2) + K * (C / ρ * ‖x‖ ^ 2) := by ring
  have k7 := mul_nonneg hK k5
  rw [k6]
  constructor
  · linarith [abs_le.1 (h7.trans k1)]
  · linarith

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Modes of the second type at a point. -/
theorem comode_eq_zero {ρ t : ℝ} {y : Y} (hd : 0 < X.d) {c : ℂ → EuclideanSpace ℂ (Fin g)}
    (h : ‖X.σ t y‖ < X.d → X.L' (X.foot (t, y)) (c (X.π (X.foot (t, y)))) = 0) :
    X.comode he u κ₀ f ρ c t y = 0 := by
  have h1 : spread X.σ X.d X.foot (fun t y => X.L' (t, y) (c (X.π (t, y)))) t y = 0 := by
    by_cases h2 : ‖X.σ t y‖ < X.d
    · exact (congrArg _ (h h2)).trans (smul_zero _)
    · rw [spread, tubeCutoff_eq_zero hd (by linarith), zero_smul]
  simp [comode, unitComode, VortexSurface.comode, h1, modeValue]

omit [T2Space Y] [CompactSpace Y] in
/-- **The operator and functions that are cut off**: the error has a part behind the edges, and a
part near the points that are left out. -/
theorem IsWide.exists_operator_cutStrip_eq (hX : X.IsWide he u K κ A r ℓ α β h p q q')
    (hr : 0 < r) (hη : ∀ j, ContDiff ℝ ∞ (η j) ∧ (∀ s, η j s ∈ Icc (0 : ℝ) 1) ∧
      (∀ s ∈ Icc (q' j false) (q' j true), η j s = 1) ∧
      ∀ s ∉ Icc (q' j false - r / 2) (q' j true + r / 2), η j s = 0) (hτ : ContDiff ℝ ∞ τ)
    (hτ1 : ∀ z, τ z ∈ Icc (0 : ℝ) 1) (hτZ : Disjoint (tsupport τ) X.Z)
    (hτ0 : ∀ z : ℂ, z.re ∉ Ioo 0 1 → τ z = 1) {a : ℂ → EuclideanSpace ℂ (Fin g)}
    (ha : IsStripTest α β a) :
    ∃ c₁ c₂ : ℂ → EuclideanSpace ℂ (Fin g),
      (∀ c ∈ ({c₁, c₂} : Set (ℂ → EuclideanSpace ℂ (Fin g))), Continuous c ∧ HasCompactSupport c ∧
        ∀ j, tsupport (fun z => c z j) ⊆ stripPart r X.Z q' j) ∧
      (∀ z, X.operator (cutStrip η τ a) z = cutStrip η τ (X.operator a) z + c₁ z + c₂ z) ∧
      (∀ z j, ‖c₁ z j‖ ≤ 3 * (|deriv (η j) z.re| * ‖a z j‖)) ∧
      ∀ z j, ‖c₂ z j‖ ≤ 3 * (‖fderiv ℝ τ z‖ * ‖a z j‖) := by
  have hts (j : Fin g) : tsupport (fun z : ℂ => η j z.re * τ z) ⊆ stripPart r X.Z q' j :=
    tsupport_cutoff_subset hr (fun j => (hη j).2.2.2) hτZ j
  have hsupp {a : ℂ → EuclideanSpace ℂ (Fin g)} {z : ℂ} (hz : z ∉ tsupport a) :
      X.operator a z = 0 := by
    simp [operator, planeOperator, fderiv_of_notMem_tsupport ℝ hz,
      image_eq_zero_of_notMem_tsupport hz]
  have hcut {w : ℂ → EuclideanSpace ℂ (Fin g)} {z : ℂ} {j : Fin g}
      (hz : z ∉ tsupport fun z : ℂ => η j z.re * τ z) : cutStrip η τ w z j = 0 := by
    have h4 : η j z.re * τ z = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun z : ℂ => η j z.re * τ z) hz
    change (η j z.re * τ z) • w z j = 0
    rw [h4, zero_smul]
  have hc := isPlaneTest_cutStrip (a := a) hr (fun j => (hη j).1) (fun j => (hη j).2.2.2) hτ hτZ
    ha.contDiff ha.hasCompactSupport
  have hcc : HasCompactSupport (cutStrip η τ a) := ha.hasCompactSupport.mono fun z hz h4 => hz (by
    ext j
    simp [cutStrip, h4])
  obtain ⟨D, hD⟩ : ∃ D, D = fun z =>
    X.operator (cutStrip η τ a) z - cutStrip η τ (X.operator a) z := ⟨_, rfl⟩
  have hDc : Continuous D := hD ▸ (hX.continuous_operator hr.le hc).1.sub
    (hX.continuous_cutStrip_operator ha.contDiff (fun j => (hη j).1.continuous) hτ.continuous hts)
  have hq (j : Fin g) : q' j false < 0 ∧ 1 < q' j true := by
    have h1 := hX.hasBarriers.left j
    have h2 := hX.hasBarriers.right j
    exact ⟨by linarith, by linarith⟩
  have hDn (z : ℂ) (j : Fin g) :
      ‖D z j‖ ≤ 3 * (‖fderiv ℝ (fun z => η j z.re * τ z) z‖ * ‖a z j‖) := by
    rw [hD]
    exact hX.norm_operator_cutStrip_sub_le (fun j => (hη j).1) hτ (fun j s hs => (hη j).2.2.1 s
      ⟨(hq j).1.le.trans hs.1, hs.2.trans (hq j).2.le⟩) ha.contDiff z j
  -- the derivatives of the cut-off functions
  have hd1 {z : ℂ} (hz : z.re ∈ Icc 0 1) (j : Fin g) :
      fderiv ℝ (fun z : ℂ => η j z.re * τ z) z = fderiv ℝ τ z := by
    refine Filter.EventuallyEq.fderiv_eq ?_
    have h1 : ∀ᶠ x : ℂ in 𝓝 z, x.re ∈ Ioo (q' j false) (q' j true) :=
      continuous_re.continuousAt.eventually_mem (Ioo_mem_nhds (by linarith [hz.1, hq j])
        (by linarith [hz.2, hq j]))
    filter_upwards [h1] with x hx
    rw [(hη j).2.2.1 _ (Ioo_subset_Icc_self hx), one_mul]
  have hd0 {z : ℂ} (hz : z.re ∉ Ioo 0 1) : fderiv ℝ τ z = 0 :=
    IsLocalMax.fderiv_eq_zero (.of_forall fun x => (hτ1 x).2.trans_eq (hτ0 z hz).symm)
  have hd2 {z : ℂ} (hz : z.re ∉ Icc 0 1) (j : Fin g) :
      ‖fderiv ℝ (fun z : ℂ => η j z.re * τ z) z‖ ≤ |deriv (η j) z.re| := by
    have h1 : (fun z : ℂ => η j z.re * τ z) =ᶠ[𝓝 z] fun z => η j z.re := by
      filter_upwards [continuous_re.continuousAt.eventually_mem (isClosed_Icc.isOpen_compl.mem_nhds
        hz)] with x hx
      rw [hτ0 x fun h => hx (Ioo_subset_Icc_self h), mul_one]
    have h2 := (((hη j).1.differentiable (by simp) z.re).hasDerivAt.comp_hasFDerivAt z
      reCLM.hasFDerivAt).fderiv
    rw [h1.fderiv_eq]
    refine (congrArg norm h2).trans_le ?_
    rw [norm_smul, reCLM_norm, mul_one, Real.norm_eq_abs]
  let I₀ : Set ℂ := {z | z.re ∈ Icc 0 1}
  have hDs (j : Fin g) : Function.support (fun z => D z j) ⊆
      tsupport fun z : ℂ => η j z.re * τ z := fun z hz => by
    by_contra h4
    have h5 := hDn z j
    rw [fderiv_of_notMem_tsupport ℝ h4, norm_zero, zero_mul, mul_zero] at h5
    exact hz (norm_le_zero_iff.1 h5)
  have hDcc : HasCompactSupport D := ha.hasCompactSupport.mono' fun z hz => by
    by_contra h4
    refine hz (PiLp.ext fun j => norm_le_zero_iff.1 ((hDn z j).trans_eq ?_))
    simp [image_eq_zero_of_notMem_tsupport h4]
  have hc2 : Continuous (I₀.indicator D) := by
    refine continuous_indicator (fun z hz => PiLp.ext fun j => norm_le_zero_iff.1
      ((hDn z j).trans_eq ?_)) hDc.continuousOn
    have h1 : IsClosed I₀ := isClosed_Icc.preimage continuous_re
    have h2 : z.re ∈ Icc 0 1 := h1.closure_eq.subset hz.1
    have h3 : z.re ∉ Ioo 0 1 := fun h3 => hz.2 (interior_maximal
      (preimage_mono Ioo_subset_Icc_self) (isOpen_Ioo.preimage continuous_re) h3)
    rw [hd1 h2, hd0 h3, norm_zero, zero_mul, mul_zero]
  have hsub {c : ℂ → EuclideanSpace ℂ (Fin g)} (hcD : ∀ z, c z = 0 ∨ c z = D z) :
      HasCompactSupport c ∧ ∀ j, tsupport (fun z => c z j) ⊆ stripPart r X.Z q' j := by
    refine ⟨hDcc.mono fun z hz h1 => hz ?_, fun j => (closure_minimal (fun z hz => hDs j ?_)
      (isClosed_tsupport _)).trans (hts j)⟩
    · rcases hcD z with h2 | h2
      exacts [h2, h2.trans h1]
    · rcases hcD z with h2 | h2
      · exact (hz (by simp [h2])).elim
      · intro h3
        exact hz (by simpa [h2] using h3)
  refine ⟨D - I₀.indicator D, I₀.indicator D, ?_, fun z => ?_, fun z j => ?_, fun z j => ?_⟩
  · rintro c (rfl | rfl)
    · refine ⟨hDc.sub hc2, hsub fun z => ?_⟩
      by_cases h1 : z ∈ I₀ <;> simp [h1]
    · refine ⟨hc2, hsub fun z => ?_⟩
      by_cases h1 : z ∈ I₀ <;> simp [h1]
  · rw [Pi.sub_apply, add_assoc, sub_add_cancel, hD, add_sub_cancel]
  · by_cases h1 : z ∈ I₀
    · have h2 : (D - I₀.indicator D) z j = 0 := by simp [h1]
      rw [h2, norm_zero]
      positivity
    · have h2 : (D - I₀.indicator D) z j = D z j := by simp [h1]
      rw [h2]
      refine (hDn z j).trans ?_
      gcongr
      exact hd2 h1 j
  · by_cases h1 : z ∈ I₀
    · rw [indicator_of_mem h1]
      exact (hDn z j).trans_eq (by rw [hd1 h1])
    · rw [indicator_of_notMem h1]
      simp only [PiLp.zero_apply, norm_zero]
      positivity

/-- **The linearised equations, tested with the mode of a function that is cut off.** The function
`θ` is one where it is cut off at the edges. -/
theorem IsWide.exists_abs_inner_sub_le (hX : X.IsWide he u K κ A r ℓ α β h p q q') (hK : 0 ≤ K)
    (hr : 0 < r) (hf : IsProfile κ₀ f) (hκ₀ : 0 < κ₀)
    (hη : ∀ j, ContDiff ℝ ∞ (η j) ∧ (∀ s, η j s ∈ Icc (0 : ℝ) 1) ∧
      (∀ s ∈ Icc (q' j false) (q' j true), η j s = 1) ∧
      ∀ s ∉ Icc (q' j false - r / 2) (q' j true + r / 2), η j s = 0) (hτ : ContDiff ℝ ∞ τ)
    (hτ1 : ∀ z, τ z ∈ Icc (0 : ℝ) 1) (hτZ : Disjoint (tsupport τ) X.Z)
    (hτ0 : ∀ z : ℂ, z.re ∉ Ioo 0 1 → τ z = 1) {B : ℝ} (hB : 0 ≤ B)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ ρ₀ : ℝ, 0 < δ ∧
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : (ℝ → Y → SpinorPair) → H}
      {ρ E E' : ℝ} {A' φ : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → SpinorPair} {θ : ℝ → Y → ℝ}
      {a : ℂ → EuclideanSpace ℂ (Fin g)} {x y b w : SquarePaths (IntervalFunctions g α β)}
      {T : SquarePaths (IntervalFunctions g α β) →L[ℝ] H}, ρ₀ ≤ ρ → X.IsNear he u κ₀ f δ ρ A' φ →
      (∀ V W, IsTestField univ V → IsTestField univ W →
        ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      (∀ x, ‖T x‖ ≤ √(2 * K) * ‖x‖) →
      (∀ (c : ℂ → EuclideanSpace ℂ (Fin g)) x V, Continuous c → HasCompactSupport c →
        (∀ j, tsupport (fun z => c z j) ⊆ stripPart r X.Z q' j) → IsPlanePath c x →
        IsTestField univ V → ⟪ι V, T x⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, X.comode he u κ₀ f ρ c p.1 p.2⟫
          ∂(volume.prod (frameVolume e))) →
      IsTestField univ V → IsTestField univ (fun t y => θ t y • V t y) →
      -- where functions are cut off at the edges, `θ` is one
      (∀ t y, ‖X.σ t y‖ < X.d → θ t y ≠ 1 → ∀ c : EuclideanSpace ℂ (Fin g),
        (∀ j, deriv (η j) (X.π (X.foot (t, y))).re = 0 → c j = 0) →
          X.L' (X.foot (t, y)) c = 0) →
      IsStripTest α β a → IsPlanePath a x → IsPlanePath (wideOperator X.S X.m X.c a) y →
      IsPlanePath (X.rest p a) b → ‖b‖ ≤ B * (‖x‖ + ‖y‖) →
      IsPlanePath (cutStrip η τ fun z => wideOperator X.S X.m X.c a z + X.rest p a z) w →
      0 ≤ E → E ≤ B * (‖x‖ + ‖y‖) → 0 ≤ E' → E' ≤ B * (‖x‖ + ‖y‖) →
      ∫ z in {z : ℂ | z.re ∈ Icc α β}, ∑ j, deriv (η j) z.re ^ 2 * ‖a z j‖ ^ 2 ≤ E ^ 2 →
      ∫ z in {z : ℂ | z.re ∈ Icc α β}, ‖fderiv ℝ τ z‖ ^ 2 * ‖a z‖ ^ 2 ≤ E' ^ 2 →
        |⟪ι (pathHessian he u (-1) A' φ V), ι (X.mode he u κ₀ f ρ (cutStrip η τ a))⟫ -
            ⟪ι V, T w⟫| ≤
          ε * (‖ι V‖ + ‖ι (pathHessian he u (-1) A' φ V)‖) * (‖x‖ + ‖y‖) +
            5 * √K * (E' * ‖ι V‖ + E * ‖ι fun t y => θ t y • V t y‖) := by
  set ε' := ε / (3 + 13 * B) with hε'
  obtain ⟨δ, ρ₁, hδ, h1⟩ := hX.exists_abs_integral_hessian_sub_le hr.le hf hκ₀ ε' (by positivity)
  obtain ⟨C, hC, h3⟩ := hX.exists_abs_integral_mode_sub_le hf hκ₀
  refine ⟨δ, max ρ₁ 1, hδ, fun {H _ _ ι ρ E E' A' φ V θ a x y b w T} hρ hnear hι hTn hT hV hθV hθ
    ha hx hy hb hbB hw hE0 hEB hE0' hEB' hE hE' => ?_⟩
  obtain ⟨hρ1, hρ0⟩ : ρ₁ ≤ ρ ∧ 1 ≤ ρ := by simpa using hρ
  have hpm {W : ℝ → Y → SpinorPair} (hW : IsTestField univ W) : pathMean e W = ‖ι W‖ := by
    rw [pathMean, ← Real.sqrt_sq (norm_nonneg (ι W)), ← real_inner_self_eq_norm_sq, hι W W hW hW]
    simp only [real_inner_self_eq_norm_sq]
  have hη0 (j : Fin g) (s : ℝ) (hs : s ∉ Icc α β) : η j s = 0 := (hη j).2.2.2 s fun h3 => hs
    ⟨by linarith [h3.1, (hX.hasBarriers.left j).1],
      by linarith [h3.2, (hX.hasBarriers.right j).2.2.2]⟩
  have hη1 (j : Fin g) (s : ℝ) : η j s ∈ Icc (0 : ℝ) 1 := (hη j).2.1 s
  have hc := isPlaneTest_cutStrip (a := a) hr (fun j => (hη j).1) (fun j => (hη j).2.2.2) hτ hτZ
    ha.contDiff ha.hasCompactSupport
  obtain ⟨c₁, c₂, hcs, hO, hc1, hc2⟩ := hX.exists_operator_cutStrip_eq hr hη hτ hτ1 hτZ hτ0 ha
  obtain ⟨⟨i1, i2, i3⟩, j1, j2, j3⟩ : (Continuous c₁ ∧ HasCompactSupport c₁ ∧
      ∀ j, tsupport (fun z => c₁ z j) ⊆ stripPart r X.Z q' j) ∧ Continuous c₂ ∧
      HasCompactSupport c₂ ∧ ∀ j, tsupport (fun z => c₂ z j) ⊆ stripPart r X.Z q' j :=
    ⟨hcs _ (.inl rfl), hcs _ (.inr rfl)⟩
  obtain ⟨x₁, hx₁⟩ := exists_isPlanePath (α := α) (β := β) i1 i2
  obtain ⟨x₂, hx₂⟩ := exists_isPlanePath (α := α) (β := β) j1 j2
  -- the operator of the function that is cut off
  obtain ⟨k1, k2, k3⟩ := hX.continuous_operator hr.le hc
  have hOp : IsPlanePath (X.operator (cutStrip η τ a)) (w + x₁ + x₂) := by
    have h4 : X.operator a = fun z => wideOperator X.S X.m X.c a z + X.rest p a z :=
      funext fun z => PiLp.ext fun j => hX.operator_eq_add_rest a z j
    rw [← h4] at hw
    rw [funext hO]
    exact (hw.add hx₁).add hx₂
  -- the norms
  obtain ⟨s, hs⟩ : ∃ s, s = ‖x‖ + ‖y‖ := ⟨_, rfl⟩
  rw [← hs] at hbB hEB hEB' ⊢
  have hs0 : 0 ≤ s := hs ▸ by positivity
  have ha0 := ha.contDiff.continuous
  have n1 : ‖x₁‖ ≤ 3 * E := by
    have h4 (j : Fin g) : Continuous (deriv (η j)) := (hη j).1.continuous_deriv (by simp)
    refine hx₁.norm_le_of_integral_le hE0 i1 (by fun_prop) (ha.hasCompactSupport.mono
      fun z hz h5 => hz (by simp [h5])) (fun z => ?_) hE
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => (pow_le_pow_left₀ (norm_nonneg _) (hc1 z j) 2).trans_eq ?_
    rw [mul_pow, mul_pow, sq_abs]
    norm_num
  have n2 : ‖x₂‖ ≤ 3 * E' := by
    have h4 : Continuous (fderiv ℝ τ) := hτ.continuous_fderiv (by simp)
    refine hx₂.norm_le_of_integral_le hE0' j1 (by fun_prop) (ha.hasCompactSupport.mono
      fun z hz h5 => hz (by simp [h5])) (fun z => ?_) hE'
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => (pow_le_pow_left₀ (norm_nonneg _) (hc2 z j) 2).trans_eq ?_
    rw [mul_pow, mul_pow]
    norm_num
  have n3 : ‖w‖ ≤ s + B * s :=
    ((hy.add hb).norm_le hw (norm_cutStrip_le hη1 hτ1 _)).trans ((norm_add_le y b).trans
      (by linarith [norm_nonneg x]))
  have n4 : √(∫ z, ‖cutStrip η τ a z‖ ^ 2) ≤ s := by
    refine ((Real.sqrt_le_left (norm_nonneg x)).2 (hx.integral_norm_cutStrip_sq_le hη1 hη0 hτ1
      ((contDiff_piLp 2).2 fun j => (hc j).contDiff).continuous (ha.hasCompactSupport.mono
        fun z hz h5 => hz (PiLp.ext fun j => by simp [cutStrip, h5])))).trans ?_
    linarith [norm_nonneg y]
  have n5 : √(∫ z, ‖X.operator (cutStrip η τ a) z‖ ^ 2) ≤ s + B * s + 3 * E + 3 * E' := by
    have h4 (z : ℂ) (hz : z ∉ {z : ℂ | z.re ∈ Icc α β}) :
        ‖X.operator (cutStrip η τ a) z‖ ^ 2 = 0 := by
      have h5 : X.operator (cutStrip η τ a) z = 0 := PiLp.ext fun j => by
        by_contra h6
        have h7 := (k3 j (subset_tsupport _ h6)).2
        exact hz ⟨by linarith [h7.1, (hX.hasBarriers.left j).1],
          by linarith [h7.2, (hX.hasBarriers.right j).2.2.2]⟩
      simp [h5]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h4,
      ← hOp.norm_sq_eq k1.aestronglyMeasurable, Real.sqrt_sq (norm_nonneg _)]
    linarith [norm_add₃_le (a := w) (b := x₁) (c := x₂)]
  have hH := hV.pathHessian (he := he) hX.isCurveSetting.contMDiff_field
    hX.isCurveSetting.field_ne_zero hnear.contMDiff_form hnear.contMDiff_spinor (-1)
  obtain ⟨im, -⟩ := h3 ρ _ _ hρ0 hc hc
  have e1 := h1 ρ A' φ V _ hρ1 hnear hV hc
  rw [← hι _ _ hH im, hpm hV, hpm hH, ← hT _ _ V k1 k2 k3 hOp hV] at e1
  have e2 : ⟪ι V, T x₁⟫ = ⟪ι fun t y => θ t y • V t y, T x₁⟫ := by
    rw [hT _ _ V i1 i2 i3 hx₁ hV, hT _ _ _ i1 i2 i3 hx₁ hθV]
    refine integral_congr_ae (.of_forall fun p => ?_)
    by_cases h4 : θ p.1 p.2 = 1
    · simp only [h4, one_smul]
    · have h5 : X.comode he u κ₀ f ρ c₁ p.1 p.2 = 0 :=
        comode_eq_zero hX.isCurveSetting.isRetraction.pos fun h5 => hθ _ _ h5 h4 _ fun j h6 =>
          norm_le_zero_iff.1 ((hc1 _ j).trans_eq (by rw [h6, abs_zero, zero_mul, mul_zero]))
      simp only [h5, inner_zero_right]
  -- the sum of the errors
  obtain ⟨N, hN⟩ : ∃ N, N = ‖ι V‖ + ‖ι (pathHessian he u (-1) A' φ V)‖ := ⟨_, rfl⟩
  have hN0 : ‖ι V‖ ≤ N := hN ▸ le_add_of_nonneg_right (norm_nonneg _)
  have hN1 : 0 ≤ N := (norm_nonneg _).trans hN0
  have hK2 : √(2 * K) * 3 ≤ 5 * √K := by
    have h4 : √(2 * K) ≤ 3 / 2 * √K := by
      refine (Real.sqrt_le_left (by positivity)).2 ?_
      rw [mul_pow, Real.sq_sqrt hK]
      linarith
    linarith [Real.sqrt_nonneg K]
  have key {U : H} {x : SquarePaths (IntervalFunctions g α β)} {F : ℝ} (hF : 0 ≤ F)
      (h : ‖x‖ ≤ 3 * F) : |⟪U, T x⟫| ≤ 5 * √K * F * ‖U‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [mul_comm ‖U‖]
    refine mul_le_mul_of_nonneg_right ((hTn x).trans ?_) (norm_nonneg _)
    have h4 := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (2 * K))
    have h5 := mul_le_mul_of_nonneg_right hK2 hF
    linarith
  rw [← hN] at e1 ⊢
  have e3 := e1.trans (mul_le_mul_of_nonneg_left (add_le_add n4 n5) (by positivity))
  have e4 : ε' * N * (s + (s + B * s + 3 * E + 3 * E')) ≤ N * (ε * s) := by
    have h4 : s + (s + B * s + 3 * E + 3 * E') ≤ (3 + 13 * B) * s := by
      have h5 : 0 ≤ B * s := by positivity
      linarith
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
    rw [hε']
    field_simp
  have e5 := e2 ▸ key (U := ι fun t y => θ t y • V t y) hE0 n1
  have e6 := key (U := ι V) hE0' n2
  have e7 : ⟪ι (pathHessian he u (-1) A' φ V), ι (X.mode he u κ₀ f ρ (cutStrip η τ a))⟫ -
      ⟪ι V, T w⟫ = (⟪ι (pathHessian he u (-1) A' φ V), ι (X.mode he u κ₀ f ρ (cutStrip η τ a))⟫ -
        ⟪ι V, T (w + x₁ + x₂)⟫) + ⟪ι V, T x₁⟫ + ⟪ι V, T x₂⟫ := by
    rw [map_add, map_add, inner_add_right, inner_add_right]
    ring
  rw [e7]
  refine (abs_add_three _ _ _).trans ?_
  linarith

end SeibergWitten.VortexSurface.WideCurve
