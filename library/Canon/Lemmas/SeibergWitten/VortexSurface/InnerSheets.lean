/-
Conormal fields on the sheets of a holomorphic curve, as functions on a wide strip.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.EdgeSheets
import Canon.Lemmas.SeibergWitten.VortexSurface.WideSize

/-!
# Conormal fields on sheets

Near the edges of a wide strip and behind them a holomorphic curve has one sheet for each component
of the functions on the strip. There conormal fields are values of such functions.

## Main result

* `SeibergWitten.VortexSurface.EdgeSheets.IsAtlas.isInner`
-/

open Complex MeasureTheory Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- A conormal field on a compact part of a sheet is a function on this part. -/
private theorem IsCurveChart.exists_continuous {v : ℝ → Y → Fin 3 → ℝ} {σ P B : ℝ → Y → ℍ[ℝ]}
    {d K : ℝ} {foot : ℝ × Y → ℝ × Y} {U V Q : Set ℂ} {F : ℂ → ℝ × Y} {k k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]}
    {A A' C : ℂ → ℂ →L[ℝ] ℂ} (h : IsCurveChart he u v σ P B d foot K U F k k' A A' C)
    (hV : IsOpen V) (hVU : V ⊆ U) (hF : InjOn F V) (hσ : ∀ z ∈ V, σ (F z).1 (F z).2 = 0)
    (hQ : IsCompact Q) (hQV : Q ⊆ V) {w : ℝ → Y → ℍ[ℝ]} (hw : IsTestField univ w)
    (hc : IsConormal he u v σ w) (hwQ : ∀ t y, σ t y = 0 → w t y ≠ 0 → (t, y) ∈ F '' Q) :
    ∃ f : ℂ → ℂ, Continuous f ∧ (∀ z ∉ Q, f z = 0) ∧
      (∀ z ∈ V, w (F z).1 (F z).2 = k' z (f z)) ∧
      ∫ z, ‖f z‖ ^ 2 ≤ K * curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2 := by
  obtain ⟨f, hf, hfw⟩ := h.exists_function w hw hc Q hQ (hQV.trans hVU) hwQ
  have hfc := hf.contDiff.continuous
  have hi : Integrable fun z => ‖f z‖ ^ 2 :=
    (hfc.norm.pow 2).integrable_of_hasCompactSupport
      (hf.hasCompactSupport.mono fun z hz hz' => hz (by simp [hz']))
  have hW : IsOpen (V \ Q) := hV.sdiff hQ.isClosed
  have h0 : EqOn f 0 (V \ Q) := by
    have h1 := (h.curveIntegral_le (fun _ _ => 0) continuous_const ∅ isCompact_empty
      (empty_subset _) (fun _ _ _ h => absurd rfl h) ((V \ Q).indicator f)
      (.inr fun z hz => ?_)).2
    · have h2 : ∫ z in U, ‖(V \ Q).indicator f z‖ ^ 2 = ∫ z in V \ Q, ‖f z‖ ^ 2 := by
        rw [show ∫ z in V \ Q, ‖f z‖ ^ 2 = ∫ z in U ∩ (V \ Q), ‖f z‖ ^ 2 by
          rw [inter_eq_right.2 (sdiff_subset.trans hVU)], ← setIntegral_indicator hW.measurableSet]
        refine integral_congr_ae (.of_forall fun z => ?_)
        by_cases hz : z ∈ V \ Q
        · simp only [indicator_of_mem hz]
        · simp [indicator_of_notMem hz]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, curveIntegral,
        integral_zero, mul_zero, tendsto_const_nhds.limUnder_eq, h2] at h1
      have h3 := (setIntegral_eq_zero_iff_of_nonneg_ae (.of_forall fun z => sq_nonneg ‖f z‖)
        hi.integrableOn).1 (h1.antisymm (integral_nonneg fun z => sq_nonneg _))
      exact Measure.eqOn_open_of_ae_eq (h3.mono fun z hz => by simpa using hz) hW hfc.continuousOn
        continuousOn_const
    · by_cases hz' : z ∈ V \ Q
      · rw [indicator_of_mem hz', ← hfw z hz]
        by_contra h1
        obtain ⟨x, hx, h2⟩ := hwQ _ _ (hσ z hz'.1) (Ne.symm h1)
        exact hz'.2 (hF (hQV hx) hz'.1 h2 ▸ hx)
      · rw [indicator_of_notMem hz', map_zero]
  have h1 (z : ℂ) (hz : z ∉ Q) : V.indicator f z = 0 := by
    by_cases h : z ∈ V
    · rw [indicator_of_mem h, h0 ⟨h, hz⟩, Pi.zero_apply]
    · rw [indicator_of_notMem h]
  refine ⟨V.indicator f, continuous_iff_continuousAt.2 fun z => ?_, h1, fun z hz => ?_, ?_⟩
  · by_cases hz : z ∈ V
    · exact hfc.continuousAt.congr ((hV.eventually_mem hz).mono fun x hx =>
        (indicator_of_mem hx f).symm)
    · exact continuousAt_const.congr ((hQ.isClosed.isOpen_compl.eventually_mem fun h =>
        hz (hQV h)).mono fun x hx => (h1 x hx).symm)
  · rw [indicator_of_mem hz, hfw z (hVU hz)]
  · refine le_trans ?_ (h.curveIntegral_le w hw.1.continuous Q hQ (hQV.trans hVU) hwQ f
      (.inr hfw)).2
    calc ∫ z, ‖V.indicator f z‖ ^ 2 = ∫ z in V, ‖f z‖ ^ 2 := by
          rw [← integral_indicator hV.measurableSet]
          refine integral_congr_ae (.of_forall fun z => ?_)
          by_cases hz : z ∈ V <;> simp [hz]
      _ ≤ ∫ z in U, ‖f z‖ ^ 2 := setIntegral_mono_set hi.integrableOn
          (.of_forall fun z => sq_nonneg _) (.of_forall hVU)

/-- The part of a closed set near one edge is compact between two times. -/
private theorem exists_isCompact {g : ℕ} {r ℓ : ℝ} {q : Fin g → Bool → ℝ} (hℓ : ℓ ≤ 1 / 2)
    {i : Fin g} {E : Set ℂ} (hE : IsClosed E) (hEq : ∀ z ∈ E, ∃ s, z ∈ sheetPart r ℓ q i s) (R : ℝ)
    (s : Bool) : ∃ G, IsCompact G ∧ G ⊆ E ∩ sheetPart r ℓ q i s ∧
      ∀ z ∈ E ∩ sheetPart r ℓ q i s, |z.im| ≤ R → z ∈ G := by
  have h1 : ∀ z ∈ E, z ∈ sheetPart r ℓ q i s ↔ z.re ∈ if s then Ici (1 / 2) else Iic (1 / 2) := by
    intro z hz
    obtain ⟨s', hs'⟩ := hEq z hz
    cases s <;> cases s' <;> simp only [sheetPart, mem_ofPred_eq, if_true, Bool.false_eq_true,
      if_false, mem_Ioo, mem_Ici, mem_Iic] at hs' ⊢ <;> constructor <;> intro h <;>
        first | exact hs' | linarith [h.2] | linarith [h.1] | exfalso; linarith
  have h2 : IsClosed {z : ℂ | z.re ∈ if s then Ici (1 / 2 : ℝ) else Iic (1 / 2)} := by
    cases s
    · exact isClosed_Iic.preimage continuous_re
    · exact isClosed_Ici.preimage continuous_re
  have h3 : E ∩ {z : ℂ | z.re ∈ if s then Ici (1 / 2 : ℝ) else Iic (1 / 2)} ⊆
      sheetPart r ℓ q i s := fun z hz => (h1 z hz.1).2 hz.2
  refine ⟨E ∩ {z : ℂ | z.re ∈ if s then Ici (1 / 2 : ℝ) else Iic (1 / 2)} ∩ {z | z.im ∈ Icc (-R) R},
    Metric.isCompact_of_isClosed_isBounded
      ((hE.inter h2).inter (isClosed_Icc.preimage continuous_im))
      (((Metric.isBounded_Icc (min (q i false - r) (1 - ℓ)) (max ℓ (q i true + r))).reProdIm
        (Metric.isBounded_Icc (-R) R)).subset fun z hz => ⟨?_, hz.2⟩),
    fun z hz => ⟨hz.1.1, h3 hz.1⟩, fun z hz hR => ⟨⟨hz.1, (h1 z hz.1).1 hz.2⟩, abs_le.1 hR⟩⟩
  have h4 := h3 hz.1
  cases s
  · exact ⟨(min_le_left _ _).trans h4.1.le, h4.2.le.trans (le_max_left _ _)⟩
  · exact ⟨(min_le_right _ _).trans h4.1.le, h4.2.le.trans (le_max_right _ _)⟩

/-- **Conormal fields on the sheets are functions on the wide strip.** -/
theorem EdgeSheets.IsAtlas.isInner [T2Space Y] [CompactSpace Y] {g : ℕ} {K K₁ r ℓ k : ℝ}
    {p q : Fin g → Bool → ℝ} {π₀ : ℝ × Y → ℂ}
    {L₀ L₀' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]} {X : EdgeSheets Y g}
    {Q : WideCurve Y g} (hS : IsCurveSetting he u Q.v Q.Ω Q.σ Q.P Q.B Q.d Q.foot Q.R)
    (h : X.IsAtlas he u Q.v Q.Ω Q.σ Q.P Q.B Q.d Q.foot K r ℓ Q.Z p q π₀ L₀ L₀' Q.S Q.m Q.c)
    (hj : X.IsJoined r ℓ q π₀ L₀ L₀' Q.π Q.L Q.L') (hℓ : ℓ ≤ 1 / 2) (hr : 0 < r)
    (hq : ∀ i, q i false ≤ 0 ∧ 1 ≤ q i true) (hk : 0 < k)
    (ht : ∀ i s, ∀ z ∈ sheetPart r ℓ q i s, (X.point i s z).1 = k * z.im)
    {E : Fin g → Set ℂ} (hE : ∀ i, IsClosed (E i) ∧ ∀ z ∈ E i, ∃ s, z ∈ sheetPart r ℓ q i s)
    (hX : ∀ i s, ∃ (U : Set ℂ) (A A' C : ℂ → ℂ →L[ℝ] ℂ), E i ∩ sheetPart r ℓ q i s ⊆ interior U ∧
      IsCurveChart he u Q.v Q.σ Q.P Q.B Q.d Q.foot K₁ U (X.point i s) (X.field i s) (X.value i s)
        A A' C) {θ : ℝ → Y → ℝ} (hθ : HasBoundedDerivs e θ)
    (hθw : ∀ t y, θ t y ∈ Icc (0 : ℝ) 1 ∧ (θ t y ≠ 0 → 3 ≤ Q.w t y))
    (hθE : ∀ t y, Q.σ t y = 0 → θ t y ≠ 0 →
      ∃ i s, ∃ z ∈ E i ∩ sheetPart r ℓ q i s, X.point i s z = (t, y)) : Q.IsInner he u K₁ E θ := by
  refine ⟨hθ, fun t y => (hθw t y).1, fun h1 => (hθw _ _).2 h1, fun {t y} h0 h1 {b} hb => ?_,
    fun {x} hx hc hx0 => ?_⟩
  · obtain ⟨i, s, z, ⟨hz, hz'⟩, h2⟩ := hθE t y h0 h1
    obtain ⟨h3, h4⟩ := hj.sheet i s z hz'
    rw [← h2] at hb ⊢
    rw [(h4 b).1, not_imp_comm.1 (hb i) (by rwa [h3, not_not]), map_zero]
  obtain ⟨T, hT⟩ := (hx.2.1.isCompact.image continuous_fst).isBounded.exists_norm_le
  choose G hGc hGE hG using fun n : Fin g × Bool =>
    exists_isCompact hℓ (hE n.1).1 (hE n.1).2 (T / k) n.2
  let V (n : Fin g × Bool) := sheetPart r ℓ q n.1 n.2
  let F (n : Fin g × Bool) := X.point n.1 n.2
  have hF {n m : Fin g × Bool} {z z' : ℂ} (hz : z ∈ V n) (hz' : z' ∈ V m) (h1 : F n z = F m z') :
      n = m ∧ z = z' := by
    obtain ⟨h2, h3, h4⟩ := h.eq_of_eq _ _ _ _ z z' hz hz' h1
    exact ⟨Prod.ext h2 h3, h4⟩
  have hcl (n : Fin g × Bool) : IsClosed (F n '' G n) := ((hGc n).image_of_continuousOn
    ((h.continuousOn n.1 n.2).1.mono ((hGE n).trans inter_subset_right))).isClosed
  -- the parts of the field on the sheets
  choose χ hχ0 hχ1 _ using fun n : Fin g × Bool => exists_contMDiffMap_zero_one_of_isClosed (n := ⊤)
    (𝓘(ℝ, ℝ).prod (𝓡 3)) ((toFinite {m | m ≠ n}).isClosed_biUnion fun m _ => hcl m) (hcl n)
    (disjoint_left.2 fun a ha hb => by
      obtain ⟨m, hm, z, hz, rfl⟩ := mem_iUnion₂.1 ha
      obtain ⟨z', hz', h1⟩ := hb
      exact hm (hF (hGE n hz').2 (hGE m hz).2 h1).1.symm)
  obtain ⟨w, hw⟩ : ∃ w : Fin g × Bool → ℝ → Y → ℍ[ℝ], ∀ n t y, w n t y = χ n (t, y) • x t y :=
    ⟨_, fun _ _ _ => rfl⟩
  have hwt (n : Fin g × Bool) : IsTestField univ (w n) := by
    refine ⟨?_, hx.2.1.mono fun p hp (hp' : x p.1 p.2 = 0) => hp ?_, subset_univ _⟩
    · simp only [hw]
      exact (χ n).contMDiff.smul hx.1
    · exact (hw n p.1 p.2).trans (by rw [hp', smul_zero])
  have hwc (n : Fin g × Bool) : IsConormal he u Q.v Q.σ (w n) := fun t y h0 a b ha hb => by
    rw [hw, real_inner_smul_left, hc t y h0 a b ha hb, mul_zero]
  have hxG (t : ℝ) (y : Y) (h0 : Q.σ t y = 0) (h1 : x t y ≠ 0) : ∃ n, (t, y) ∈ F n '' G n := by
    obtain ⟨i, s, z, hz, h2⟩ := hθE t y h0 (mt (hx0 t y) h1)
    refine ⟨(i, s), z, hG (i, s) z hz ?_, h2⟩
    have h3 := hT t ⟨(t, y), subset_tsupport _ h1, rfl⟩
    rwa [show t = k * z.im by rw [← ht i s z hz.2, h2], norm_mul, Real.norm_of_nonneg hk.le,
      Real.norm_eq_abs, mul_comm, ← le_div_iff₀ hk] at h3
  have hwG (n : Fin g × Bool) (t : ℝ) (y : Y) (h0 : Q.σ t y = 0) (h1 : w n t y ≠ 0) :
      (t, y) ∈ F n '' G n := by
    rw [hw, smul_ne_zero_iff] at h1
    obtain ⟨m, hm⟩ := hxG t y h0 h1.2
    by_cases h2 : m = n
    · exact h2 ▸ hm
    · exact absurd (hχ0 n (mem_biUnion h2 hm)) h1.1
  have hwx (n : Fin g × Bool) (t : ℝ) (y : Y) (h0 : Q.σ t y = 0) (h1 : (t, y) ∈ F n '' V n) :
      w n t y = x t y := by
    by_cases h2 : x t y = 0
    · rw [hw, h2, smul_zero]
    · obtain ⟨m, hm⟩ := hxG t y h0 h2
      obtain ⟨z, hz, h3⟩ := h1
      obtain ⟨z', hz', h4⟩ := id hm
      obtain rfl := (hF hz (hGE m hz').2 (h3.trans h4.symm)).1
      rw [hw, hχ1 n hm, Pi.one_apply, one_smul]
  -- the function
  choose U A A' C hU hX using hX
  choose f hf hf0 hfw hfK using fun n : Fin g × Bool => (hX n.1 n.2).exists_continuous
    (isOpen_interior.inter (isOpen_sheetPart _ _ _ _ _)) (inter_subset_left.trans interior_subset)
    (fun z hz z' hz' h1 => (hF hz.2 hz'.2 h1).2) (fun z hz => (h.mem_interior _ _ z hz.2).2)
    (hGc n) (fun z hz => ⟨hU _ _ (hGE n hz), (hGE n hz).2⟩) (hwt n) (hwc n) (hwG n)
  replace hfw (n : Fin g × Bool) (z : ℂ) (hz : z ∈ V n) :
      w n (F n z).1 (F n z).2 = X.value n.1 n.2 z (f n z) := by
    by_cases h1 : z ∈ G n
    · exact hfw n z ⟨hU _ _ (hGE n h1), hz⟩
    · rw [hf0 n z h1, map_zero]
      by_contra h2
      obtain ⟨z', hz', h3⟩ := hwG n _ _ (h.mem_interior _ _ z hz).2 h2
      exact h1 ((hF (hGE n hz').2 hz h3).2 ▸ hz')
  have hf1 (i : Fin g) (s s' : Bool) (z : ℂ) (hz : z ∈ V (i, s)) (hs : s' ≠ s) :
      f (i, s') z = 0 :=
    hf0 _ z fun h1 => hs (eq_of_mem_sheetPart hℓ (hGE _ h1).2 hz)
  have hfi (i : Fin g) (s : Bool) (z : ℂ) (hz : z ∈ V (i, s)) : ∑ s, f (i, s) z = f (i, s) z :=
    Finset.sum_eq_single s (fun s' _ hs => hf1 i s s' z hz hs) (by simp)
  refine ⟨fun z => WithLp.toLp 2 fun i => ∑ s, f (i, s) z, (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => continuous_finsetSum _ fun s _ => hf (i, s)),
    HasCompactSupport.intro (isCompact_iUnion hGc) fun z hz => PiLp.ext fun i =>
      Finset.sum_eq_zero fun s _ => hf0 (i, s) z fun h1 => hz (mem_iUnion.2 ⟨_, h1⟩),
    fun t y h0 => ?_, fun j z hz => ?_, ?_⟩
  · by_cases h1 : ∃ n, (t, y) ∈ F n '' V n
    · obtain ⟨n, z, hz, h2⟩ := h1
      obtain ⟨h3, h4⟩ := hj.sheet n.1 n.2 z hz
      have h5 := hfw n z hz
      change X.point n.1 n.2 z = (t, y) at h2
      change w n (X.point n.1 n.2 z).1 (X.point n.1 n.2 z).2 = _ at h5
      rw [h2] at h3 h4 h5
      rw [h3, (h4 _).2, ← hwx n t y h0 ⟨z, hz, h2⟩, h5]
      exact congrArg _ (hfi n.1 n.2 z hz)
    · have h2 : x t y = 0 := by
        by_contra h2
        obtain ⟨n, z, hz, h3⟩ := hxG t y h0 h2
        exact h1 ⟨n, z, (hGE n hz).2, h3⟩
      have h3 : (.toLp 2 fun i => ∑ s, f (i, s) (Q.π (t, y)) : EuclideanSpace ℂ (Fin g)) = 0 := by
        refine PiLp.ext fun i => ?_
        change ∑ s, f (i, s) (Q.π (t, y)) = 0
        refine Finset.sum_eq_zero fun s _ => hf0 (i, s) _ fun h3 => h1 ?_
        replace h3 := (hGE _ h3).2
        obtain h4 | ⟨j, s', z, hz, -, h4⟩ | ⟨-, h4, -⟩ := hj.cases (t, y)
        · rw [(hj.page _ h4).1] at h3
          obtain ⟨j, h5⟩ := h.exists_point i s t y h0 h3 h4
          refine ⟨(j, s), _, ?_, h5⟩
          have h6 := hq j
          cases s <;> simp only [V, sheetPart, mem_ofPred_eq, if_true, Bool.false_eq_true,
            if_false, mem_Ioo] at h3 ⊢
          · exact ⟨by linarith [h4.1], h3.2⟩
          · exact ⟨h3.1, by linarith [h4.2]⟩
        · exact ⟨(j, s'), z, hz, h4⟩
        · exact absurd h3 (h4 i s)
      exact (congrArg _ h3).trans ((map_zero _).trans h2.symm)
  · by_contra h1
    exact hz (Finset.sum_eq_zero fun s _ => hf0 (j, s) z fun h2 => h1 (hGE _ h2).1 :
      ∑ s, f (j, s) z = 0)
  · have h1 (z : ℂ) : ‖WithLp.toLp 2 fun i => ∑ s, f (i, s) z‖ ^ 2 = ∑ n, ‖f n z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fintype.sum_bool]
      by_cases h2 : f (i, true) z = 0
      · simp [h2]
      · simp [hf1 i true false z (hGE _ (not_imp_comm.1 (hf0 (i, true) z) h2)).2 (by simp)]
    simp only [h1]
    rw [integral_finsetSum (f := fun n z => ‖f n z‖ ^ 2) _ fun n _ =>
      ((hf n).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.intro (hGc n) fun z hz => by simp [hf0 n z hz])]
    refine (Finset.sum_le_sum fun n _ => hfK n).trans_eq ?_
    rw [← Finset.mul_sum, curveIntegral_eq_sum
      (contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero)
      (fun y => dotProduct_direction_self he u (hS.field_ne_zero y)) hS.contMDiff hS.dotProduct_self
      hS.isNormalSection hS.isRetraction hS.exists_norm_le hS.exists_norm_pathDerivs_le
      (f := fun n t y => ‖w n t y‖ ^ 2) (fun n => (hwt n).1.continuous.norm.pow 2)
      (fun n => (hwt n).2.1.mono fun p hp hp' => hp (by simp [hp'])) (fun n t y => sq_nonneg _)
      (fun n => (closure_minimal (fun p hp => hwG n p.1 p.2 hp.1 fun h => hp.2 (by simp [h]))
        (hcl n)).trans ?_) fun t y h0 => ?_]
    · rintro _ ⟨z, hz, rfl⟩
      exact interior_subset (h.mem_interior n.1 n.2 z (hGE n hz).2).1
    · by_cases h2 : x t y = 0
      · simp [hw, h2]
      · obtain ⟨n, z, hz, h3⟩ := hxG t y h0 h2
        rw [Finset.sum_eq_single n (fun m _ hm => ?_) (by simp), hwx n t y h0 ⟨z, (hGE n hz).2, h3⟩]
        by_contra h4
        obtain ⟨z', hz', h5⟩ := hwG m t y h0 fun h5 => h4 (by simp [h5])
        exact hm (hF (hGE m hz').2 (hGE n hz).2 (h5.trans h3.symm)).1

end SeibergWitten.VortexSurface
