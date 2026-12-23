/-
A smoothing at a box moved onto the turns of the model.
-/
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.SupportedDiffeomorph
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.ModelCoords
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.PoleFacts
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.TurnMove

/-!
# The smoothing on the turns of the model

The motion of the turns, carried into the manifold by the box, moves a smoothing to a link which,
read through the box after a squeeze onto the window, consists of the two turns of the model.  On
both turns a smoothing runs with decreasing parameter `v = u * re z`: far out it does, as it runs
there along the strands, and the sign cannot change along a turn.  So the axes of the charts at
the poles are increasing parameters of the moved link.

## Main results

* `SeibergWitten.TorsionSide.BallCut.exists_movedSmoothing`: the moved smoothing.
-/

open Set Filter Function Metric Kirby.CrossingCircle
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

/-- The point at the parameter `v` of the turn of sign `σ`. -/
private def turnPoint (σ v : ℝ) : ℝ × ℂ :=
  (σ * bandWidth v, ((σ * clampProfile v : ℝ) : ℂ))

/-- The parameter of a point of a turn. -/
private def turnCoord (p : ℝ × ℂ) : ℝ :=
  p.1 * p.2.re

private theorem contDiff_turnPoint (σ : ℝ) : ContDiff ℝ ∞ (turnPoint σ) :=
  (contDiff_const.mul contDiff_bandWidth).prodMk
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_clampProfile))

private theorem contDiff_turnCoord : ContDiff ℝ ∞ turnCoord :=
  contDiff_fst.mul (Complex.reCLM.contDiff.comp contDiff_snd)

private theorem turnCoord_turnPoint {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (v : ℝ) :
    turnCoord (turnPoint σ v) = v := by
  have := (bandWidth_pos v).ne'
  rcases hσ with rfl | rfl <;> simp [turnCoord, turnPoint, clampProfile_eq_div] <;> field_simp

private theorem turnPoint_mem_window {σ v : ℝ} (hσ : σ = 1 ∨ σ = -1) (hv : |v| < 2) :
    turnPoint σ v ∈ window := by
  have hσ' : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  refine ⟨?_, ?_⟩
  · simp only [turnPoint, abs_mul, hσ', one_mul, abs_of_pos (bandWidth_pos v)]
    rcases le_or_gt |v| 1 with h | h
    · exact (bandWidth_le_one h).trans_lt (by norm_num)
    · rwa [bandWidth_of_one_le h.le]
  · simp only [turnPoint, Complex.norm_real, Real.norm_eq_abs, abs_mul, hσ', one_mul]
    linarith [abs_clampProfile_le_one v]

private theorem turnPoint_mem_bandTurns {σ v : ℝ} (hσ : σ = 1 ∨ σ = -1) (hv : |v| < 2) :
    turnPoint σ v ∈ bandTurns :=
  ⟨turnPoint_mem_window hσ hv, σ, v, hσ, rfl⟩

private theorem turnPoint_three_halves {σ : ℝ} :
    turnPoint σ (3 / 2) = (σ * (3 / 2), (σ : ℂ)) := by
  have h : 1 ≤ |(3 / 2 : ℝ)| := by norm_num
  rw [turnPoint, bandWidth_of_one_le h, clampProfile_of_one_le h]
  norm_num

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The parameter, in the box, of the point at the parameter `τ` of a component. -/
private def boxParam {m : ℕ} (Φ : ℝ × ℂ → M) (L : Knot.Link (𝓡 3) M m) (c : Fin m) (τ : ℝ) : ℝ :=
  turnCoord (invFunOn Φ window (L c τ))

private theorem deriv_boxParam_congr {m : ℕ} (Φ : ℝ × ℂ → M) (L : Knot.Link (𝓡 3) M m)
    {c c' : Fin m} {t t' : ℝ} (h : L c t = L c' t') :
    deriv (boxParam Φ L c) t = deriv (boxParam Φ L c') t' := by
  obtain ⟨rfl, j, hj⟩ := L.injective h
  have e : boxParam Φ L c = fun τ => boxParam Φ L c (τ + j * (2 * Real.pi)) := funext fun τ =>
    congrArg (fun x => turnCoord (invFunOn Φ window x)) ((L.periodic c).int_mul j τ).symm
  rw [show t = t' + j * (2 * Real.pi) by linarith]
  conv_rhs => rw [e]
  exact (deriv_comp_add_const _ _ _).symm

variable [IsManifold (𝓡 3) ∞ M] {m m₀ : ℕ} {L : Knot.Link (𝓡 3) M m} {a b : Fin m}
  {Φ : ℝ × ℂ → M} {L₀ : Knot.Link (𝓡 3) M m₀}

omit [IsManifold (𝓡 3) ∞ M] in
/-- **A turn has smooth parameters**, inverse to its parameter in the box. -/
private theorem exists_turnParam (hbox : IsBox L a b Φ) (h₀ : IsSmoothing L Φ L₀) {σ v : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hv : |v| < 2) {c : Fin m₀} {t : ℝ}
    (ht : L₀ c t = Φ (turnPoint σ v)) :
    ∃ (U : Set ℝ) (g : ℝ → ℝ), IsOpen U ∧ v ∈ U ∧ ContDiffOn ℝ ∞ g U ∧ g v = t ∧
      deriv g v * deriv (boxParam Φ L₀ c) t = 1 ∧
      ContinuousAt (fun v' => deriv (boxParam Φ L₀ c) (g v')) v ∧
      ∀ᶠ v' in 𝓝 v, L₀ c (g v') = Φ (turnPoint σ v') := by
  set W : Set ℝ := L₀ c ⁻¹' (Φ '' window)
  have hW : IsOpen W := ((isOpen_iff_mem_nhds.2 (by
    rintro _ ⟨p, hp, rfl⟩
    exact (hbox.exists_contMDiffAt_invFunOn hp).2)).preimage (L₀.contMDiff c).continuous)
  have hp := turnPoint_mem_window hσ hv
  have htW : t ∈ W := ⟨_, hp, ht.symm⟩
  have hf : ∀ τ ∈ W, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℂ) ∞ (invFunOn Φ window ∘ L₀ c) τ := by
    intro τ hτ
    obtain ⟨p, hp', e⟩ := hτ
    refine ContMDiffAt.comp (I' := 𝓡 3) τ ?_ (L₀.contMDiff c τ)
    rw [← e]
    exact (hbox.exists_contMDiffAt_invFunOn hp').1
  have hH : ContDiffOn ℝ ∞ (boxParam Φ L₀ c) W := fun τ hτ =>
    (contDiff_turnCoord.contDiffAt.comp τ (hf τ hτ).contDiffAt).contDiffWithinAt
  have hft : invFunOn Φ window (L₀ c t) = turnPoint σ v := by rw [ht, hbox.invFunOn_apply hp]
  have hHt : boxParam Φ L₀ c t = v := by rw [boxParam, hft, turnCoord_turnPoint hσ]
  -- near `t` the component follows the turn
  have hsign : ∀ᶠ τ in 𝓝 t, 0 < σ * (invFunOn Φ window (L₀ c τ)).1 := by
    refine (continuousAt_const.mul (hf t htW).continuousAt.fst).eventually (lt_mem_nhds ?_)
    show 0 < σ * (invFunOn Φ window (L₀ c t)).1
    rw [hft]
    rcases hσ with rfl | rfl <;> simpa [turnPoint] using bandWidth_pos v
  have hev : ∀ᶠ τ in 𝓝 t, L₀ c τ = Φ (turnPoint σ (boxParam Φ L₀ c τ)) := by
    filter_upwards [hsign, hW.mem_nhds htW] with τ hτ ⟨p, hp', e⟩
    rw [← e, hbox.invFunOn_apply hp'] at hτ
    obtain ⟨-, σ', v', hσ', rfl⟩ := (h₀.inside p hp').1 (e ▸ mem_iUnion.2 ⟨c, τ, rfl⟩)
    have hb := bandWidth_pos v'
    have hs : σ' = σ := by rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl <;> simp at hτ ⊢
                           <;> linarith
    subst hs
    rw [boxParam, ← e, hbox.invFunOn_apply hp']
    show Φ _ = Φ (turnPoint σ' (turnCoord (turnPoint σ' v')))
    rw [turnCoord_turnPoint hσ]
    rfl
  have hHd : DifferentiableAt ℝ (boxParam Φ L₀ c) t :=
    (hH.contDiffAt (hW.mem_nhds htW)).differentiableAt (by simp)
  have hne : deriv (boxParam Φ L₀ c) t ≠ 0 := by
    intro h0
    refine L₀.mfderiv_ne_zero c t ?_
    rw [EventuallyEq.mfderiv_eq (f := fun τ => Φ (turnPoint σ (boxParam Φ L₀ c τ))) hev]
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (Φ ∘ turnPoint σ) (boxParam Φ L₀ c t) := by
      rw [hHt]
      exact ((hbox.contMDiffOn.contMDiffAt (isOpen_window.mem_nhds hp)).comp v
        (contDiff_turnPoint σ).contMDiff.contMDiffAt).mdifferentiableAt (by simp)
    refine (mfderiv_comp (g := Φ ∘ turnPoint σ) t hd hHd.mdifferentiableAt).trans ?_
    rw [mfderiv_eq_fderiv, ← toSpanSingleton_deriv, h0]
    simp
    exact ContinuousLinearMap.comp_zero _
  -- the inverse parameter
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (boxParam Φ L₀ c) t := by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ ?_
    · filter_upwards [hW.mem_nhds htW] with τ hτ
      exact (hH.contDiffAt (hW.mem_nhds hτ)).contMDiffAt
    · rw [mfderiv_eq_fderiv, ← toSpanSingleton_deriv]
      refine ⟨fun (x y : ℝ) (e : x • deriv (boxParam Φ L₀ c) t = y • deriv (boxParam Φ L₀ c) t) =>
        smul_left_injective ℝ hne e, fun (y : ℝ) => ⟨(y / deriv (boxParam Φ L₀ c) t : ℝ),
          show (y / deriv (boxParam Φ L₀ c) t) • deriv (boxParam Φ L₀ c) t = y by simp [hne]⟩⟩
  set g := hloc.localInverse
  have hvU : v ∈ g.source := hHt ▸ hloc.localInverse_mem_source
  have hgU : ContDiffOn ℝ ∞ g g.source :=
    contMDiffOn_iff_contDiffOn.1 hloc.contmdiffOn_localInverse
  have hnh : g.source ∈ 𝓝 v := hloc.localInverse_open_source.mem_nhds hvU
  have hgv : g v = t := by
    rw [← hHt]
    exact hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hgc : ContinuousAt g v := hgU.continuousOn.continuousAt hnh
  have hinv : ∀ᶠ v' in 𝓝 v, boxParam Φ L₀ c (g v') = v' := by
    filter_upwards [hnh] with v' hv'
    exact hloc.localInverse_right_inv hv'
  refine ⟨g.source, g, hloc.localInverse_open_source, hvU, hgU, hgv, ?_, ?_, ?_⟩
  · have h1 : HasDerivAt g (deriv g v) v :=
      ((hgU.contDiffAt hnh).differentiableAt (by simp)).hasDerivAt
    have h2 : HasDerivAt (boxParam Φ L₀ c) (deriv (boxParam Φ L₀ c) t) (g v) :=
      hgv ▸ hHd.hasDerivAt
    rw [mul_comm]
    exact (h2.comp v h1).unique ((hasDerivAt_id v).congr_of_eventuallyEq hinv)
  · exact ContinuousAt.comp
      (hgv ▸ (hH.continuousOn_deriv_of_isOpen hW (by simp)).continuousAt (hW.mem_nhds htW)) hgc
  · filter_upwards [hinv, (hgc.tendsto.mono_right (by rw [hgv])).eventually hev] with v' h1 h2
    rw [h2, h1]

omit [IsManifold (𝓡 3) ∞ M] in
/-- **A smoothing runs along both turns with decreasing parameter.** -/
private theorem deriv_boxParam_neg (hbox : IsBox L a b Φ) (h₀ : IsSmoothing L Φ L₀) {σ v : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hv : |v| < 2) {c : Fin m₀} {t : ℝ}
    (ht : L₀ c t = Φ (turnPoint σ v)) : deriv (boxParam Φ L₀ c) t < 0 := by
  have hex : ∀ w : Ioo (-2 : ℝ) 2, ∃ c t, L₀ c t = Φ (turnPoint σ w) := fun w =>
    have hw : |(w : ℝ)| < 2 := abs_lt.2 w.2
    mem_iUnion.1 ((h₀.inside _ (turnPoint_mem_window hσ hw)).2 (turnPoint_mem_bandTurns hσ hw))
  choose C T hCT using hex
  set D : Ioo (-2 : ℝ) 2 → ℝ := fun w => deriv (boxParam Φ L₀ (C w)) (T w)
  have hD0 : ∀ w, D w ≠ 0 := fun w e => by
    obtain ⟨U, g, -, -, -, -, h1, -⟩ := exists_turnParam hbox h₀ hσ (abs_lt.2 w.2) (hCT w)
    simp only [D] at e
    simp [e] at h1
  have hDc : Continuous D := continuous_iff_continuousAt.2 fun w => by
    obtain ⟨U, g, -, -, -, -, -, hc, hev⟩ := exists_turnParam hbox h₀ hσ (abs_lt.2 w.2) (hCT w)
    refine (hc.comp continuousAt_subtype_val).congr ?_
    filter_upwards [continuousAt_subtype_val.eventually hev] with w' hw'
    exact deriv_boxParam_congr Φ L₀ (hw'.trans (hCT w').symm)
  -- far out the smoothing runs along a strand
  have hfar : D ⟨3 / 2, by norm_num⟩ < 0 := by
    set w₀ : Ioo (-2 : ℝ) 2 := ⟨3 / 2, by norm_num⟩
    set t₀ := T w₀
    have hp : turnPoint σ (3 / 2) ∈ window := turnPoint_mem_window hσ (by norm_num)
    have ht₀ : L₀ (C w₀) t₀ = Φ (σ * (3 / 2), (σ : ℂ)) :=
      (hCT w₀).trans (by rw [← turnPoint_three_halves])
    have hnot : L₀ (C w₀) t₀ ∉ Φ '' core := by
      rintro ⟨p, hpc, e⟩
      have : p = (σ * (3 / 2), (σ : ℂ)) := hbox.injOn (core_subset_window hpc)
        (turnPoint_three_halves ▸ hp) (e.trans ht₀)
      have h1 := abs_le.2 hpc.1
      rw [this] at h1
      rcases hσ with rfl | rfl <;> norm_num at h1
    obtain ⟨k, s, r, hr, he⟩ := h₀.locally _ _ hnot
    have hs : L k s = Φ (σ * (3 / 2), (σ : ℂ)) := by
      rw [← ht₀, he.self_of_nhds, sub_self, mul_zero, add_zero]
    obtain ⟨d, s₁, r₁, hr₁, hseg⟩ : ∃ d, ∃ s₁ r₁ : ℝ, 0 < r₁ ∧ ∀ u : ℝ, |u| < 2 →
        Φ (u, (σ : ℂ)) = L d (s₁ - σ * (r₁ * u)) := by
      rcases hσ with rfl | rfl
      · obtain ⟨s₁, r₁, hr₁, h⟩ := hbox.segment_one
        exact ⟨b, s₁, r₁, hr₁, fun u hu => by simpa using h u hu⟩
      · obtain ⟨s₁, r₁, hr₁, h⟩ := hbox.segment_neg_one
        exact ⟨a, s₁, r₁, hr₁, fun u hu => by simpa using h u hu⟩
    have hu₀ : |σ * (3 / 2)| < 2 := by rcases hσ with rfl | rfl <;> norm_num
    obtain ⟨rfl, j, hj⟩ := L.injective (hs.trans (hseg _ hu₀))
    set u : ℝ → ℝ := fun τ => σ * (3 / 2) - σ * (r / r₁ * (τ - t₀))
    have hu : ∀ᶠ τ in 𝓝 t₀, |u τ| < 2 := by
      have hc : Continuous fun τ => |u τ| :=
        (continuous_const.sub (continuous_const.mul
          (continuous_const.mul (continuous_id.sub continuous_const)))).abs
      exact hc.continuousAt.eventually (gt_mem_nhds (by simpa [u] using hu₀))
    have hline : boxParam Φ L₀ (C w₀) =ᶠ[𝓝 t₀] fun τ => 3 / 2 - r / r₁ * (τ - t₀) := by
      filter_upwards [hu, he] with τ hτu hτ
      have hmem : (u τ, (σ : ℂ)) ∈ window :=
        ⟨hτu, by rcases hσ with rfl | rfl <;> norm_num⟩
      have e : L₀ (C w₀) τ = Φ (u τ, (σ : ℂ)) := by
        rw [hτ, hseg _ hτu, ← (L.periodic k).sub_int_mul_eq j (x := s + r * (τ - t₀))]
        congr 1
        simp only [u]
        have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
        field_simp
        linear_combination 2 * hj - 2 * r * (τ - t₀) * hσ2
      rw [boxParam, e, hbox.invFunOn_apply hmem, turnCoord]
      rcases hσ with rfl | rfl <;> simp [u]
      ring
    show deriv (boxParam Φ L₀ (C w₀)) t₀ < 0
    have hd : HasDerivAt (fun τ => 3 / 2 - r / r₁ * (τ - t₀)) (-(r / r₁ * 1)) t₀ :=
      (((hasDerivAt_id' t₀).sub_const t₀).const_mul (r / r₁)).const_sub (3 / 2 : ℝ)
    rw [hline.deriv_eq, hd.deriv]
    simpa using div_pos hr hr₁
  have : PreconnectedSpace (Ioo (-2 : ℝ) 2) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
  rw [deriv_boxParam_congr Φ L₀ (ht.trans (hCT ⟨v, abs_lt.1 hv⟩).symm)]
  refine lt_of_not_ge fun hge => ?_
  obtain ⟨w, hw⟩ := intermediate_value_univ ⟨3 / 2, by norm_num⟩ ⟨v, abs_lt.1 hv⟩ hDc
    ⟨hfar.le, hge⟩
  exact hD0 w hw

/-- The profile of the model's turns as a function of `v`. -/
private def turnWidth (e v : ℝ) : ℝ :=
  √(turnSq e (v ^ 2))

private theorem contDiff_turnWidth {e : ℝ} (he : 0 < e) (he5 : e ≤ 1 / 5) :
    ContDiff ℝ ∞ (turnWidth e) :=
  ((contDiff_turnSq he he5).comp (contDiff_id.pow 2)).sqrt fun v =>
    (lt_of_lt_of_le (by norm_num) (turnSq_ge (v ^ 2) (sq_nonneg v)).1).ne'

private theorem turnWidth_bounds {e v : ℝ} (hv : |v| ≤ 6 / 5) :
    4 / 5 ≤ turnWidth e v ∧ turnWidth e v ≤ 6 / 5 := by
  have hv2 : v ^ 2 ≤ (6 / 5) ^ 2 := by rw [← sq_abs v]; gcongr
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩⟩
  · linarith [(turnSq_ge (e := e) (v ^ 2) (sq_nonneg v)).1]
  · rcases le_or_gt (v ^ 2) (17 / 16) with h | h
    · linarith [turnSq_le (e := e) (sq_nonneg v) h]
    · rwa [turnSq_of_ge h.le]

private theorem turnWidth_of_ge {e v : ℝ} (hv : 6 / 5 ≤ |v|) : turnWidth e v = |v| := by
  rw [turnWidth, turnSq_of_ge (by nlinarith [sq_abs v]), Real.sqrt_sq_eq_abs]

private theorem norm_turnWidth_div_le {e σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (v : ℝ) :
    ‖((σ * (v / turnWidth e v) : ℝ) : ℂ)‖ ≤ 4 := by
  have hσ' : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have h : |v| ≤ turnWidth e v := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (turnSq_ge _ (sq_nonneg v)).2
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, hσ', one_mul, abs_div,
    abs_of_nonneg (show 0 ≤ turnWidth e v from Real.sqrt_nonneg _)]
  exact (div_le_one_of_le₀ h (Real.sqrt_nonneg _)).trans (by norm_num)

/-- The squeeze carries the turns of the model onto their parts in the window. -/
private theorem squeeze_mem_iff {e : ℝ} {k : ℝ × ℂ → ℝ × ℂ} (hkw : ∀ p, k p ∈ window)
    (hkinj : Injective k) (hkid : ∀ p, |p.1| ≤ 19 / 10 → ‖p.2‖ ≤ 4 → k p = p)
    (hks : ∀ p, ∀ s : ℂ, s = 1 ∨ s = -1 → ((k p).2 = s ↔ p.2 = s)) (p : ℝ × ℂ) :
    (∃ σ v : ℝ, (σ = 1 ∨ σ = -1) ∧ |v| < 2 ∧
        k p = (σ * turnWidth e v, ((σ * (v / turnWidth e v) : ℝ) : ℂ))) ↔ p ∈ modelTurns e := by
  -- inside the fixed part of the squeeze nothing happens, outside the turns are straight
  have hstrand : ∀ (u : ℝ) (z : ℂ), (z = 1 ∨ z = -1) → 6 / 5 ≤ |u| → ∃ σ v : ℝ,
      (σ = 1 ∨ σ = -1) ∧ |v| = |u| ∧
        (u, z) = (σ * turnWidth e v, ((σ * (v / turnWidth e v) : ℝ) : ℂ)) := by
    intro u z hz hu
    have hu0 : u ≠ 0 := fun h => by rw [h] at hu; norm_num at hu
    have hσ : |u| / u = 1 ∨ |u| / u = -1 := by
      rcases lt_or_gt_of_ne hu0 with h | h
      · exact Or.inr (by rw [abs_of_neg h, neg_div, div_self hu0])
      · exact Or.inl (by rw [abs_of_pos h, div_self hu0])
    have hu' : |u| ≠ 0 := abs_ne_zero.2 hu0
    have hfst : u = |u| / u * |u| := by
      rw [div_mul_eq_mul_div, abs_mul_abs_self, mul_div_cancel_right₀ _ hu0]
    rcases hz with rfl | rfl
    · refine ⟨|u| / u, u, hσ, rfl, ?_⟩
      rw [turnWidth_of_ge hu]
      exact Prod.ext hfst (by simp [hu0, hu'])
    · refine ⟨|u| / u, -u, hσ, abs_neg u, ?_⟩
      rw [turnWidth_of_ge (by rwa [abs_neg]), abs_neg]
      exact Prod.ext hfst (by simp [hu0, hu', neg_div])
  have hfarz : ∀ σ v : ℝ, (σ = 1 ∨ σ = -1) → 19 / 10 < |σ * turnWidth e v| →
      ((σ * (v / turnWidth e v) : ℝ) : ℂ) = 1 ∨ ((σ * (v / turnWidth e v) : ℝ) : ℂ) = -1 := by
    intro σ v hσ h
    have hσ' : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    rw [abs_mul, hσ', one_mul, abs_of_nonneg (show 0 ≤ turnWidth e v from Real.sqrt_nonneg _)] at h
    have hv : 6 / 5 ≤ |v| := by
      by_contra hc
      linarith [(turnWidth_bounds (e := e) (not_le.1 hc).le).2]
    have hv0 : v ≠ 0 := fun h => by rw [h] at hv; norm_num at hv
    rw [turnWidth_of_ge hv]
    rcases lt_or_gt_of_ne hv0 with h | h <;> rcases hσ with rfl | rfl <;>
      simp [abs_of_neg, abs_of_pos, h, hv0]
  constructor
  · rintro ⟨σ, v, hσ, -, hkp⟩
    rcases le_or_gt |(k p).1| (19 / 10) with h | h
    · have hfix : k p = p := hkinj (hkid _ h (by rw [hkp]; exact norm_turnWidth_div_le hσ v))
      exact ⟨σ, v, hσ, hfix.symm.trans hkp⟩
    · rw [hkp] at h
      have hz : p.2 = 1 ∨ p.2 = -1 :=
        (hfarz σ v hσ h).imp
          (fun e' => (hks p 1 (Or.inl rfl)).1 (by rw [hkp]; exact e'))
          (fun e' => (hks p (-1) (Or.inr rfl)).1 (by rw [hkp]; exact e'))
      have hp1 : 6 / 5 ≤ |p.1| := by
        by_contra hc
        have hfix := hkid p (by linarith [not_le.1 hc])
          (by rcases hz with h' | h' <;> simp [h'])
        rw [hkp] at hfix
        rw [← hfix] at hc
        linarith [not_le.1 hc]
      obtain ⟨σ', v', hσ', -, h'⟩ := hstrand p.1 p.2 hz hp1
      exact ⟨σ', v', hσ', h'⟩
  · rintro ⟨σ, v, hσ, hp⟩
    have hp' : p = (σ * turnWidth e v, ((σ * (v / turnWidth e v) : ℝ) : ℂ)) := hp
    rcases le_or_gt |p.1| (19 / 10) with h | h
    · refine ⟨σ, v, hσ, ?_, by rw [hkid p h (by rw [hp']; exact norm_turnWidth_div_le hσ v), hp']⟩
      by_contra! hc
      rw [hp'] at h
      simp only [turnWidth_of_ge (e := e) (show 6 / 5 ≤ |v| by linarith), abs_mul, abs_abs] at h
      rcases hσ with rfl | rfl <;> norm_num at h <;> linarith
    · have hz : p.2 = 1 ∨ p.2 = -1 := by
        rw [hp'] at h ⊢
        exact hfarz σ v hσ h
      have hkz : (k p).2 = 1 ∨ (k p).2 = -1 :=
        hz.imp (hks p 1 (Or.inl rfl)).2 (hks p (-1) (Or.inr rfl)).2
      have hk1 : 6 / 5 ≤ |(k p).1| := by
        by_contra hc
        have hfix := hkid (k p) (by linarith [not_le.1 hc])
          (by rcases hkz with h' | h' <;> simp [h'])
        rw [hkinj hfix] at hc
        linarith [not_le.1 hc]
      obtain ⟨σ', v', hσ', hv', h'⟩ := hstrand (k p).1 (k p).2 hkz hk1
      exact ⟨σ', v', hσ', hv' ▸ (hkw p).1, h'⟩

variable [T2Space M]

/-- **The smoothing moved onto the turns of the model.**  An orientation preserving diffeomorphism
supported in the window moves the smoothing to a link which, through the squeezed box, is the
model's turns, which runs along the link off the part fixed by the squeeze, and of which the axes
of the charts at the poles are increasing parameters at two separated points. -/
theorem exists_movedSmoothing (hbox : IsBox L a b Φ) (h₀ : IsSmoothing L Φ L₀) {e : ℝ}
    (he : 0 < e) (he5 : e ≤ 1 / 5) {k : ℝ × ℂ → ℝ × ℂ} (hkw : ∀ p, k p ∈ window)
    (hkinj : Injective k) (hkid : ∀ p, |p.1| ≤ 19 / 10 → ‖p.2‖ ≤ 4 → k p = p)
    (hks : ∀ p, ∀ s : ℂ, s = 1 ∨ s = -1 → ((k p).2 = s ↔ p.2 = s)) :
    ∃ (J : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (L₀' : Knot.Link (𝓡 3) M m₀),
      (∀ (o : Manifold.Orientation (𝓡 3) M) (x : M), o.PreservesAt o J x) ∧
      (∀ i t, L₀' i t = J (L₀ i t)) ∧ (∀ x ∉ Φ '' window, J x = x) ∧
      (∀ p : ℝ × ℂ, Φ (k p) ∈ L₀'.carrier ↔ p ∈ modelTurns e) ∧
      L₀'.carrier \ Φ '' window = L.carrier \ Φ '' window ∧
      (∀ c t, L₀' c t ∉ Φ '' (Icc (-(19 / 10)) (19 / 10) ×ˢ closedBall (0 : ℂ) 4) →
        ∃ l, ∃ s r : ℝ, 0 < r ∧ ∀ᶠ τ in 𝓝 t, L₀' c τ = L l (s + r * (τ - t))) ∧
      ∃ (comp : Fin 2 → Fin m₀) (base : Fin 2 → ℝ) (γ : Fin 2 → ℝ → ℝ),
        (∀ j, γ j 0 = base j) ∧ (∀ j, ∃ ε > 0, ContDiffOn ℝ ∞ (γ j) (Ioo (-ε) ε)) ∧
        (∀ j, 0 < deriv (γ j) 0) ∧
        (∀ j (s : ℝ), ∀ᶠ x in 𝓝 (0 : ℝ),
          L₀' (comp j) (γ j x) = Φ (k (poleChart (![1, -1] j) s (x, 0)))) ∧
        ∀ i j, i ≠ j → comp i ≠ comp j ∨ ∀ z : ℤ, base i - base j ≠ z * (2 * Real.pi) := by
  obtain ⟨J₀, hJb, hJs, hJd, ⟨K, hK, hKsub, hJK⟩, hJt⟩ := exists_turnMove
    (contDiff_turnWidth he he5)
    (fun v hv => ⟨(turnWidth_bounds hv).1, (turnWidth_bounds hv).2.trans (by norm_num)⟩)
    fun v hv => turnWidth_of_ge hv
  set C : Set (ℝ × ℂ) := Icc (-(19 / 10)) (19 / 10) ×ˢ closedBall (0 : ℂ) 4
  have hKC : K ⊆ C := fun p hp =>
    ⟨abs_le.1 (hKsub hp).1.le, mem_closedBall_zero_iff.2 (hKsub hp).2.le⟩
  have hKw : K ⊆ window := fun p hp =>
    ⟨(hKsub hp).1.trans (by norm_num), (hKsub hp).2.trans (by norm_num)⟩
  have hmaps : ∀ p, J₀ p ∈ window ↔ p ∈ window := fun p => by
    by_cases hp : p ∈ K
    · have : J₀ p ∈ K := by
        by_contra hc
        exact hc (by rwa [hJb.1 (hJK _ hc)])
      exact iff_of_true (hKw this) (hKw hp)
    · rw [hJK p hp]
  have hΦ : ∀ p ∈ window, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Φ p := fun p hp => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ (hbox.bijective p hp)
    filter_upwards [isOpen_window.mem_nhds hp] with q hq
    exact hbox.contMDiffOn.contMDiffAt (isOpen_window.mem_nhds hq)
  have hJl : ∀ p, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ J₀ p := fun p => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun q => hJs.contMDiff.contMDiffAt) ?_
    rw [mfderiv_eq_fderiv]
    exact (Module.End.isUnit_iff _).1
      ((LinearMap.isUnit_iff_isUnit_det (fderiv ℝ J₀ p).toLinearMap).2 (hJd p).ne'.isUnit)
  have hbij : Bijective (Manifold.implantOn Φ window J₀) := by
    refine ⟨Manifold.injective_implantOn hbox.injOn hJb.1 fun p => (hmaps p).2, fun y => ?_⟩
    by_cases hy : y ∈ Φ '' window
    · obtain ⟨q, hq, rfl⟩ := hy
      obtain ⟨p, rfl⟩ := hJb.2 q
      exact ⟨Φ p, Manifold.implantOn_apply hbox.injOn _ ((hmaps p).1 hq)⟩
    · exact ⟨y, Manifold.implantOn_of_notMem _ hy⟩
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (Manifold.implantOn Φ window J₀) := fun x =>
    Manifold.isLocalDiffeomorphAt_implantOn isOpen_window hΦ hbox.injOn hK hKw hJl hJK
      (fun p => (hmaps p).2) x
  let J : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M := hloc.diffeomorphOfBijective hbij
  have hJΦ : ∀ p ∈ window, J (Φ p) = Φ (J₀ p) := fun p hp =>
    Manifold.implantOn_apply hbox.injOn _ hp
  have hJout : ∀ x ∉ Φ '' K, J x = x := fun x hx =>
    Manifold.implantOn_of_notMem_image hbox.injOn hJK hx
  have hJwin : ∀ x ∉ Φ '' window, J x = x := fun x hx => hJout x (mt (image_mono hKw ·) hx)
  have hKcl : IsClosed (Φ '' K) :=
    (hK.image_of_continuousOn (hbox.contMDiffOn.continuousOn.mono hKw)).isClosed
  have hor : ∀ o : Manifold.Orientation (𝓡 3) M, o.Preserves o J := fun o => by
    refine o.preserves_diffeomorph_of_eq_off (by simp) J (D := Φ '' window)
      ?_ hKcl (image_mono hKw) hJout (x₀ := Φ (0, 9 / 2)) ?_ ?_
    · have hconv : window = Ioo (-2 : ℝ) 2 ×ˢ ball (0 : ℂ) 5 := by
        ext p
        simp [window, abs_lt, and_assoc]
      refine IsPreconnected.image ?_ _ hbox.contMDiffOn.continuousOn
      rw [hconv]
      exact ((convex_Ioo _ _).prod (convex_ball _ _)).isPreconnected
    · exact mem_image_of_mem Φ ⟨by norm_num, by norm_num⟩
    · rintro ⟨p, hp, e'⟩
      have := hbox.injOn (hKw hp) ⟨by norm_num, by norm_num⟩ e'
      rw [this] at hp
      have := (hKsub hp).2
      norm_num at this
  have hd : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) J x) := fun x =>
    ((J.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective
  set L₀' := L₀.map J J.contMDiff J.injective hd
  have hcar : L₀'.carrier = J '' L₀.carrier := L₀.carrier_map J J.contMDiff J.injective hd
  refine ⟨J, L₀', hor, fun i t => rfl, hJwin, fun p => ?_, ?_, fun c t hct => ?_, ?_⟩
  · rw [hcar]
    obtain ⟨q, hq⟩ := hJb.2 (k p)
    have hqw : q ∈ window := (hmaps q).1 (hq ▸ hkw p)
    rw [← hq, ← hJΦ q hqw, Function.Injective.mem_set_image (f := J) J.injective, h₀.inside q hqw,
      ← squeeze_mem_iff hkw hkinj hkid hks p, ← hq]
    constructor
    · rintro ⟨-, σ, v, hσ, rfl⟩
      refine ⟨σ, v, hσ, ?_, hJt σ v hσ⟩
      have h := hqw.1
      rw [abs_mul, abs_of_pos (bandWidth_pos v)] at h
      have : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
      rw [this, one_mul] at h
      exact (abs_le_bandWidth v).trans_lt h
    · rintro ⟨σ, v, hσ, hv, h⟩
      rw [← hJt σ v hσ] at h
      exact hJb.1 h ▸ turnPoint_mem_bandTurns hσ hv
  · rw [hcar, ← h₀.outside]
    ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hx⟩
      have : J y = y := J.injective (hJwin _ hx)
      rw [this] at hx ⊢
      exact ⟨hy, hx⟩
    · rintro ⟨hy, hx⟩
      exact ⟨⟨x, hy, hJwin x hx⟩, hx⟩
  · have hx : L₀' c t = L₀ c t :=
      J.injective (hJout _ (mt (image_mono hKC ·) hct))
    obtain ⟨l, s, r, hr, hev⟩ := h₀.locally c t fun h => hct (by
      rw [hx]
      refine image_mono (fun p hp => ?_) h
      exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩)
    refine ⟨l, s, r, hr, ?_⟩
    have hnot : L₀ c t ∉ Φ '' K := hx ▸ mt (image_mono hKC ·) hct
    filter_upwards [hev, (L₀.contMDiff c).continuous.continuousAt.eventually
      (hKcl.isOpen_compl.mem_nhds hnot)] with τ hτ hτK
    exact (hJout _ hτK).trans hτ
  · have hτ : ∀ j : Fin 2, (![1, -1] : Fin 2 → ℝ) j = 1 ∨ (![1, -1] : Fin 2 → ℝ) j = -1 :=
      fun j => by fin_cases j <;> simp
    have hv : ContDiff ℝ ∞ fun x : ℝ => -2 * x / (1 + x ^ 2) :=
      (contDiff_const.mul contDiff_id).div (contDiff_const.add (contDiff_id.pow 2))
        fun x => by positivity
    have hv0 : (fun x : ℝ => -2 * x / (1 + x ^ 2)) 0 = 0 := by simp
    have hex : ∀ j : Fin 2, ∃ c, ∃ γ : ℝ → ℝ,
        L₀ c (γ 0) = Φ (turnPoint (![1, -1] j) 0) ∧
        (∃ ε > 0, ContDiffOn ℝ ∞ γ (Ioo (-ε) ε)) ∧ 0 < deriv γ 0 ∧
        ∀ᶠ x in 𝓝 (0 : ℝ), L₀ c (γ x) = Φ (turnPoint (![1, -1] j) (-2 * x / (1 + x ^ 2))) := by
      intro j
      obtain ⟨c, t, ht⟩ := mem_iUnion.1 ((h₀.inside _
        (turnPoint_mem_window (hτ j) (v := 0) (by norm_num))).2
          (turnPoint_mem_bandTurns (hτ j) (by norm_num)))
      obtain ⟨U, g, hU, hU0, hgU, hg0, hg1, -, hgev⟩ :=
        exists_turnParam hbox h₀ (hτ j) (by norm_num) ht
      have hneg := deriv_boxParam_neg hbox h₀ (hτ j) (by norm_num) ht
      have hvd : HasDerivAt (fun x : ℝ => -2 * x / (1 + x ^ 2)) (-2) 0 := by
        have h := ((hasDerivAt_id (0 : ℝ)).const_mul (-2)).fun_div
          (((hasDerivAt_id (0 : ℝ)).fun_pow 2).const_add 1) (by norm_num)
        simpa using h
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
        (hv.continuous.continuousAt.preimage_mem_nhds (hv0 ▸ hU.mem_nhds hU0))
      refine ⟨c, fun x => g (-2 * x / (1 + x ^ 2)), by simp [hg0, ht], ⟨ε, hε,
        hgU.comp hv.contDiffOn fun x hx => hball ?_⟩, ?_, ?_⟩
      · rwa [Real.ball_eq_Ioo, zero_sub, zero_add]
      · have hgd : HasDerivAt g (deriv g 0) ((fun x : ℝ => -2 * x / (1 + x ^ 2)) 0) := by
          rw [hv0]
          exact ((hgU.contDiffAt (hU.mem_nhds hU0)).differentiableAt (by simp)).hasDerivAt
        have hd' := hgd.comp 0 hvd
        rw [show (fun x : ℝ => g (-2 * x / (1 + x ^ 2))) =
          g ∘ fun x => -2 * x / (1 + x ^ 2) from rfl, hd'.deriv]
        nlinarith
      · exact (hv.continuous.tendsto' 0 0 hv0).eventually hgev
    choose comp γ hγ0 hγs hγd hγev using hex
    refine ⟨comp, fun j => γ j 0, γ, fun j => rfl, hγs, hγd, fun j s => ?_, fun i j hij => ?_⟩
    · filter_upwards [hγev j, eventually_poleChart_axis (s := s) (hτ j) he he5,
        (hv.continuous.tendsto' 0 0 hv0).eventually (ball_mem_nhds 0 one_pos)] with x h1 h2 h3
      rw [dist_zero_right, Real.norm_eq_abs] at h3
      set v := -2 * x / (1 + x ^ 2)
      show J (L₀ (comp j) (γ j x)) = _
      rw [h1, hJΦ _ (turnPoint_mem_window (hτ j) (h3.trans one_lt_two)), turnPoint,
        hJt _ _ (hτ j), h2]
      have hb := turnWidth_bounds (e := e) (show |v| ≤ 6 / 5 by linarith)
      have hσ' : |(![1, -1] : Fin 2 → ℝ) j| = 1 := by rcases hτ j with h | h <;> simp [h]
      rw [hkid]
      · rfl
      · show |_ * turnWidth e v| ≤ 19 / 10
        rw [abs_mul, hσ', one_mul, abs_of_nonneg (by linarith)]
        linarith
      · exact norm_turnWidth_div_le (hτ j) v
    · by_contra! hc
      obtain ⟨hc1, z, hz⟩ := hc
      have heq : L₀ (comp i) (γ i 0) = L₀ (comp j) (γ j 0) := by
        rw [hc1, show γ i 0 = γ j 0 + z * (2 * Real.pi) by linarith]
        exact (L₀.periodic (comp j)).int_mul z _
      rw [hγ0, hγ0] at heq
      have h := congrArg Prod.fst (hbox.injOn (turnPoint_mem_window (hτ i) (by norm_num))
        (turnPoint_mem_window (hτ j) (by norm_num)) heq)
      simp only [turnPoint] at h
      have h' := mul_right_cancel₀ (bandWidth_pos 0).ne' h
      fin_cases i <;> fin_cases j <;> simp at hij h' <;> norm_num at h'

end SeibergWitten.TorsionSide.BallCut

end
