/-
Bounds for the rates of trajectories spread.
-/
import Canon.Lemmas.Analysis.QuietStretches
import Canon.Lemmas.MonopoleFloer.Limits.RateBound
import Canon.Lemmas.MonopoleFloer.Limits.ReducibleRestPoints
import Canon.Lemmas.MonopoleFloer.Limits.TrajectoryLines

/-!
# The spread of bounds for the rate

Let the critical points on the blow-up be nondegenerate for a tame perturbation, and let other
perturbations be near it up to hills whose radii are small.  If a trajectory of bounded energy has a
bound for its rate at one time, then it has one at all later times.  Indeed, over most of the time
the trajectory is near rest points.  The rate does not climb near reducible ones, and it is bounded
near irreducible ones.

## Main results

* `MonopoleFloer.exists_rate_le_of_near`: the rate near a reducible rest point.
* `MonopoleFloer.exists_rate_le_of_quiet`: the rate over times with little energy.
* `MonopoleFloer.exists_rate_le`: **bounds for the rate spread**.
-/

open scoped Manifold ContDiff Topology
open Set MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction contMDiff_direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

/-- The square of a function that decays exponentially from both ends of an interval. -/
private theorem integral_exp_sq_le (C : ℝ) {μ s t : ℝ} (hμ : 0 < μ) (hst : s ≤ t) :
    ∫ τ in s..t, (C * (Real.exp (-μ * (τ - s)) + Real.exp (-μ * (t - τ)))) ^ 2 ≤
      2 * C ^ 2 / μ := by
  let G (τ : ℝ) : ℝ := C ^ 2 / μ *
    (Real.exp (2 * (-μ * (t - τ))) - Real.exp (2 * (-μ * (τ - s))))
  have hG (τ : ℝ) : HasDerivAt G (2 * C ^ 2 *
      (Real.exp (2 * (-μ * (t - τ))) + Real.exp (2 * (-μ * (τ - s))))) τ := by
    have h1 := (((hasDerivAt_id τ).const_sub t).const_mul (-μ)).const_mul 2
    have h2 := (((hasDerivAt_id τ).sub_const s).const_mul (-μ)).const_mul 2
    refine ((h1.exp.sub h2.exp).const_mul (C ^ 2 / μ)).congr_deriv ?_
    simp only [id]
    field_simp
    ring
  refine (intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hst (g := G)
    (fun τ _ => (hG τ).continuousAt.continuousWithinAt) (fun τ _ => (hG τ).hasDerivWithinAt)
    (Continuous.integrableOn_Icc (by fun_prop)) fun τ _ => ?_).trans ?_
  · rw [two_mul (-μ * (t - τ)), two_mul (-μ * (τ - s)), Real.exp_add, Real.exp_add, mul_pow]
    nlinarith [sq_nonneg (C * (Real.exp (-μ * (t - τ)) - Real.exp (-μ * (τ - s))))]
  · have h1 := Real.exp_pos (2 * (-μ * (t - s)))
    have h2 : 0 ≤ C ^ 2 / μ := by positivity
    simp only [G, sub_self, mul_zero, Real.exp_zero]
    rw [mul_div_assoc]
    nlinarith [mul_nonneg h2 h1.le]

/-- **A curve near an isolated point of a set** stays near it, as long as it is near the set. -/
private theorem forall_norm_sub_le_of_isolated {X : Type*} [NormedAddCommGroup X] {f : ℝ → X}
    {Z : Set X} {x : X} {s t t₀ η : ℝ} (hf : Continuous f) (hη : 0 < η)
    (hZ : ∀ y ∈ Z, ‖y - x‖ ≤ 3 * η → y = x) (ht₀ : t₀ ∈ Icc s t) (h0 : ‖f t₀ - x‖ ≤ η)
    (h : ∀ τ ∈ Icc s t, ‖f τ - x‖ ≤ 2 * η → ∃ y ∈ Z, ‖f τ - y‖ ≤ η) :
    ∀ τ ∈ Icc s t, ‖f τ - x‖ ≤ η := by
  have h1 (τ : ℝ) (hτ : τ ∈ Icc s t) (h2 : ‖f τ - x‖ ≤ 2 * η) : ‖f τ - x‖ ≤ η := by
    obtain ⟨y, hy, hyf⟩ := h τ hτ h2
    have h3 := norm_sub_le_norm_sub_add_norm_sub y (f τ) x
    rw [norm_sub_rev y (f τ)] at h3
    rwa [hZ y hy (by linarith)] at hyf
  have hd : Continuous fun τ => ‖f τ - x‖ := (hf.sub continuous_const).norm
  intro τ hτ
  by_contra h2
  have h3 : 2 * η < ‖f τ - x‖ := not_le.1 fun h3 => h2 (h1 τ hτ h3)
  obtain ⟨σ, hσ, h4 : ‖f σ - x‖ = 2 * η⟩ := isPreconnected_Icc.intermediate_value ht₀ hτ
    hd.continuousOn ⟨h0.trans (by linarith), h3.le⟩
  linarith [h1 σ hσ h4.le]

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
variable [ConnectedSpace Y] {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} {q : Field Y → Field Y}
  (hq : IsTame e.isFrame u q) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] (A : ℝ)
include hu hu0 hq

variable (hc : ∀ c, IsCriticalPoint e.isFrame u q c → IsNondegenerate e.isFrame u q c)
include hc

/-- **The rate does not climb near a reducible rest point.** -/
theorem exists_rate_le_of_near {K : Set (Completion (FrameFields e.isFrame SpinorPair))}
    (hK : IsCompact K) {x : FrameFields e.isFrame SpinorPair}
    (hx : pairField e.isFrame u q (extendedSection.symm ⇑x) = 0)
    (hx0 : (extendedSection.symm ⇑x).2.2 = 0) : ∃ C, ∃ ρ > 0, ∀ (Q : TameFamily e.isFrame u E)
      (k : ℝ → ℝ) (ε : ℕ → E) (δ : ℕ → ℝ) (q' : ℕ → Field Y → Field Y),
      TendsToPerturbation Q k q ε δ q' → ∀ L, ∃ r > 0, ∀ᶠ n in atTop, ∀ I v w s t,
        IsLineOver u I (fun _ => q' n) v w → s ≤ t → Icc s t ⊆ I →
        IsFiniteLine u (fun _ => q' n) A (Icc s t) w →
        (∀ τ ∈ Icc s t, ‖hT.embed 2 (w τ) - hT.embed 2 x‖ ≤ ρ ∧
          ∃ y ∈ K, ‖hT.embed 2 (w τ) - y‖ ≤ r) →
        rate e.isFrame u q (pairPoint e.toFun (extendedSection.symm ⇑(v s)).2) ≤ L →
          rate e.isFrame u q (pairPoint e.toFun (extendedSection.symm ⇑(v t)).2) ≤ L + C := by
  have h1 := (pairField_eq_zero_iff hu hu0 hq (isSmoothExtended_symm x.contMDiff)).1 hx
  have h2 : extendedSection.symm ⇑x = (0, (extendedSection.symm ⇑x).2.1, 0) :=
    Prod.ext h1.1 (Prod.ext rfl hx0)
  have h3 := ((LinearEquiv.eq_symm_apply _).1 h2.symm).symm
  obtain ⟨C₁, μ, hμ, ρ₁, hρ₁, H₁⟩ :=
    exists_norm_le_exp_near hu hu0 (hT := hT) hq E A hc (h2 ▸ hx) h3
  obtain ⟨C₂, ρ₂, hρ₂, H₂⟩ := exists_rate_le_near hu hu0 hq E hK h3 (hT := hT)
  set B := 2 * C₁ ^ 2 / μ
  refine ⟨|C₂| * (B + 4 * |C₁|) + 3, min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun Q k ε δ q' h L => ?_⟩
  obtain ⟨r₂, hr₂, H₂⟩ := H₂ Q B L
  obtain ⟨r₁, hr₁, H₁⟩ := H₁ K hK Q k ε δ q' h r₂ hr₂
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
  filter_upwards [H₁, h.tendsto_parameter.norm.eventually_le_const (by simpa using hr₂)]
    with n H₁ hε I v w s t hv hst hI hw hwx hL
  let g (τ : ℝ) : ℝ := |C₁| * (Real.exp (-μ * (τ - s)) + Real.exp (-μ * (t - τ)))
  have hg0 (τ : ℝ) : 0 ≤ g τ := by positivity
  have hg (τ : ℝ) (hτ : τ ∈ Icc s t) : g τ ≤ 2 * |C₁| := by
    have h4 : Real.exp (-μ * (τ - s)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hτ.1])
    have h5 : Real.exp (-μ * (t - τ)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hτ.2])
    nlinarith [abs_nonneg C₁]
  have h4 := H₁ w s t hw fun τ hτ => ⟨(hwx τ hτ).1.trans (min_le_left _ _),
    (hwx τ hτ).2.imp fun y hy => ⟨hy.1, hy.2.trans (min_le_left _ _)⟩⟩
  rw [h.eq_add n] at hv
  refine (H₂ (ε n) _ I v w hε (h.contDiff.comp (contDiff_id.div_const _)) hv g s t hst hI
    (by fun_prop) hg0 (fun τ hτ => ⟨(hwx τ hτ).2.imp fun y hy => ⟨hy.1, hy.2.trans
      (min_le_right _ _)⟩, le_min ((hwx τ hτ).1.trans (min_le_right _ _)) ?_⟩) ?_ hL).trans ?_
  · refine (h4 τ hτ).trans (add_le_add_left (mul_le_mul_of_nonneg_right (le_abs_self C₁) ?_) _)
    positivity
  · exact (integral_exp_sq_le |C₁| hμ hst).trans_eq (by rw [sq_abs])
  · have hB : 0 ≤ B := by positivity
    have h5 := hg s (left_mem_Icc.2 hst)
    have h6 := hg t (right_mem_Icc.2 hst)
    have h7 : C₂ * (B + g s + g t) ≤ |C₂| * (B + 4 * |C₁|) :=
      mul_le_mul (le_abs_self C₂) (by linarith) (by linarith [hg0 s, hg0 t]) (abs_nonneg C₂)
    linarith

/-- **The rate along lines near rest points** does not climb, if the rest points are reducible, and
it is bounded otherwise. -/
theorem exists_rate_le_or_abs_rate_le : ∃ C, ∃ η > 0, ∀ (Q : TameFamily e.isFrame u E)
    (k : ℝ → ℝ) (ε : ℕ → E) (δ : ℕ → ℝ) (q' : ℕ → Field Y → Field Y),
    TendsToPerturbation Q k q ε δ q' → ∀ L, ∀ᶠ n in atTop, ∀ I v w s t t₀,
      IsLineOver u I (fun _ => q' n) v w → Icc s t ⊆ I → t₀ ∈ Icc s t →
      IsFiniteLine u (fun _ => q' n) (A + 2) (Icc (s - 3) (t + 3)) w → ‖w t₀‖ ≤ A →
      (∀ τ ∈ Icc s t, ‖w τ‖ ≤ A + 2 → ∃ x : FrameFields e.isFrame SpinorPair,
        pairField e.isFrame u q (extendedSection.symm ⇑x) = 0 ∧
          ‖hT.embed 2 (w τ) - hT.embed 2 x‖ ≤ η) →
      rate e.isFrame u q (pairPoint e.toFun (extendedSection.symm ⇑(v s)).2) ≤ L →
        rate e.isFrame u q (pairPoint e.toFun (extendedSection.symm ⇑(v t)).2) ≤ L + C ∨
          |rate e.isFrame u q (pairPoint e.toFun (extendedSection.symm ⇑(v t₀)).2)| ≤ C := by
  obtain ⟨K, hK, HK⟩ := exists_isCompact_values hu hu0 hq E (A + 2) (hT := hT)
  -- the rest points
  have hF := finite_reducible_restPoints hu hu0 hq (A + 2) hc
  set F := {x : FrameFields e.isFrame SpinorPair |
    pairField e.isFrame u q (extendedSection.symm ⇑x) = 0 ∧ (extendedSection.symm ⇑x).2.2 = 0 ∧
      ‖x‖ ≤ A + 2}
  choose! ρ hρ Hρ using fun (x : FrameFields e.isFrame SpinorPair) (hx : x ∈ F) =>
    exists_eq_of_norm_embed_sub_le hu hu0 hq hc hx.1 hx.2.1 (hT := hT)
  choose! C₁ ρ₁ hρ₁ H₁ using fun (x : FrameFields e.isFrame SpinorPair) (hx : x ∈ F) =>
    exists_rate_le_of_near hu hu0 hq E (A + 2) hc hK hx.1 hx.2.1 (hT := hT)
  obtain ⟨C₀, hC₀⟩ := (hF.image C₁).bddAbove
  obtain ⟨Q₀, -⟩ := exists_tendsToPerturbation (e := e) hu hu0 ℝ q
  obtain ⟨ι, b, lam, J, N, hJ⟩ := exists_isCoulombFlow hu hu0 (hT := hT) hq Q₀ 1
  obtain ⟨C₂, ρ₂, hρ₂, H₂⟩ := exists_abs_rate_le hu hu0 hq hJ
    (isCompact_irreducible_restPoints hu hu0 hq (A + 2) hc (hT := hT)) (by
      rintro _ ⟨x, -, hx0, -, rfl⟩ h
      exact hx0 ((hJ.apply_embed_eq_zero_iff hu0 2 x).1 h))
  -- the size of the neighbourhoods
  have hN (x : FrameFields e.isFrame SpinorPair) : ‖x‖ ≤ ‖hT.inclusion ^ 2‖ * ‖hT.embed 2 x‖ := by
    refine Eq.trans_le ?_ ((hT.inclusion ^ 2).le_opNorm (hT.embed 2 x))
    rw [show (hT.inclusion ^ 2) (hT.embed 2 x) = x from hT.inclusion_pow_embed 0 2 x,
      Completion.norm_coe]
  have h0 (c : ℝ) : Tendsto (fun η : ℝ => c * η) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds
  obtain ⟨η, ⟨⟨⟨hηF, hη₂⟩, hηN⟩, hη⟩⟩ := (((((eventually_all_finite hF).2 fun x hx =>
    ((h0 3).eventually_le_const (hρ x hx)).and ((h0 1).eventually_le_const (hρ₁ x hx))).and
      ((h0 1).eventually_le_const hρ₂)).and
        ((h0 (‖hT.inclusion ^ 2‖ * 3)).eventually_le_const two_pos)).and
          eventually_mem_nhdsWithin).exists
  simp only [one_mul, mem_Ioi] at hηF hη₂ hη
  refine ⟨max C₀ C₂, η, hη, fun Q k ε δ q' h L => ?_⟩
  choose! r hr Hr using fun x (hx : x ∈ F) => H₁ x hx Q k ε δ q' h L
  obtain ⟨r₀, hr₀F, hr₀⟩ := (((eventually_all_finite hF).2 fun x hx =>
    (h0 1).eventually_le_const (hr x hx)).and eventually_mem_nhdsWithin).exists
  simp only [one_mul] at hr₀F
  filter_upwards [HK Q k ε δ q' h r₀ hr₀, (eventually_all_finite hF).2 Hr]
    with n HK Hr I v w s t t₀ hvw hI ht₀ hw hw₀ hwx hL
  have h3 {y : FrameFields e.isFrame SpinorPair}
      (hy : ‖hT.embed 2 y - hT.embed 2 (w t₀)‖ ≤ 3 * η) : ‖y‖ ≤ A + 2 := by
    have h4 := hN (y - w t₀)
    rw [map_sub] at h4
    have h5 := mul_le_mul_of_nonneg_left hy (norm_nonneg (hT.inclusion ^ 2))
    linarith [norm_le_norm_add_norm_sub' y (w t₀)]
  obtain ⟨x, hx, hxw⟩ := hwx t₀ ht₀ (hw₀.trans (by linarith))
  have hxM : ‖x‖ ≤ A + 2 := h3 (by rw [norm_sub_rev]; linarith)
  by_cases hx0 : (extendedSection.symm ⇑x).2.2 = 0
  · have hxF : x ∈ F := ⟨hx, hx0, hxM⟩
    have hwM (τ : ℝ) (h4 : ‖hT.embed 2 (w τ) - hT.embed 2 x‖ ≤ 2 * η) : ‖w τ‖ ≤ A + 2 := by
      have h5 := norm_sub_le_norm_sub_add_norm_sub (hT.embed 2 (w τ)) (hT.embed 2 x)
        (hT.embed 2 (w t₀))
      rw [norm_sub_rev (hT.embed 2 x)] at h5
      exact h3 (by linarith)
    have h4 := forall_norm_sub_le_of_isolated (Z := {y | ∃ x : FrameFields e.isFrame SpinorPair,
      pairField e.isFrame u q (extendedSection.symm ⇑x) = 0 ∧ hT.embed 2 x = y})
      ((isJetScale_freeOperator hu hu0 hn hT).continuous_embed hw.isSmoothFamily 2) hη ?_ ht₀ hxw
        fun τ hτ h4 => ?_
    · have hst := ht₀.1.trans ht₀.2
      refine .inl ((Hr x hxF I v w s t hvw hst hI (hw.subset (Icc_subset_Icc (by linarith)
        (by linarith))) (fun τ hτ => ⟨(h4 τ hτ).trans (hηF x hxF).2, ?_⟩) hL).trans
          (add_le_add_right ((hC₀ (mem_image_of_mem _ hxF)).trans (le_max_left _ _)) _))
      obtain ⟨y, hy, hyw⟩ := HK (fun σ => w (σ + τ)) (hw.comp_add_right τ fun σ hσ =>
        ⟨by linarith [hσ.1, hτ.1], by linarith [hσ.2, hτ.2]⟩) (by
          rw [zero_add]
          exact hwM τ ((h4 τ hτ).trans (by linarith)))
      rw [zero_add] at hyw
      exact ⟨y, hy, hyw.trans (hr₀F x hxF)⟩
    · rintro _ ⟨y, hy, rfl⟩ h4
      rw [Hρ x hxF y hy (h4.trans (hηF x hxF).1)]
    · obtain ⟨y, hy, hyw⟩ := hwx τ hτ (hwM τ h4)
      exact ⟨_, ⟨y, hy, rfl⟩, hyw⟩
  · exact .inr ((H₂ _ _ v w t₀ hvw ⟨_, ⟨x, hx, hx0, hxM, rfl⟩, hxw.trans hη₂⟩).trans
      (le_max_right _ _))

/-- **The rate does not climb over quiet stretches.** -/
theorem exists_rate_le_of_quiet : ∃ C, ∃ R > 0, ∃ ι > 0, ∀ (Q : TameFamily e.isFrame u E)
    (k : ℝ → ℝ) (ε : ℕ → E) (δ : ℕ → ℝ) (q' : ℕ → Field Y → Field Y),
    TendsToPerturbation Q k q ε δ q' → ∀ L, ∀ᶠ n in atTop,
    ∀ (γ : ℝ → BlownUp Y) (a b s t : ℝ), IsTrajectoryOn e.isFrame u (fun _ => q' n) (Icc a b) γ →
      ∫ τ in a..b, fieldNorm e.toFun 0 (gradient e.isFrame u (q' n) (γ τ).blowDown) ^ 2 ≤ A →
      a + 4 + R ≤ s → s ≤ t → t + R ≤ b - 4 →
      (∀ τ ∈ Icc s t, ∫ σ in (τ - R)..(τ + R),
        fieldNorm e.toFun 0 (gradient e.isFrame u (q' n) (γ σ).blowDown) ^ 2 ≤ ι) →
      rate e.isFrame u q (γ s) ≤ L → rate e.isFrame u q (γ t) ≤ L + C := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator (e := e) hu hu0 hn
  obtain ⟨M, hM0, hM⟩ := exists_isLineOver_of_isTrajectoryOn hu hu0 hq E A
  obtain ⟨C, η, hη, HC⟩ := exists_rate_le_or_abs_rate_le hu hu0 hq E M hc (hT := hT)
  obtain ⟨R, hR, ι, hι, HR⟩ := exists_pairField_eq_zero_near hu hu0 hq E (M + 2) hη (hT := hT)
  refine ⟨2 * |C|, R, hR, ι, hι, fun Q k ε δ q' h L => ?_⟩
  filter_upwards [hM Q k ε δ q' h, HC Q k ε δ q' h L, HR Q k ε δ q' h]
    with n hM HC HR γ a b s t hγ hA has hst htb hι hL
  have h1 {t₀ : ℝ} (ht₀ : t₀ ∈ Icc s t) :
      rate e.isFrame u q (γ t) ≤ L + C ∨ |rate e.isFrame u q (γ t₀)| ≤ C := by
    obtain ⟨v, w, hvw, hw, hw₀, h2⟩ := hM γ a b t₀ hγ hA
      ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
    have h3 := HC _ v w s t t₀ hvw (Icc_subset_Icc (by linarith) (by linarith)) ht₀
      ((hw.subset (Icc_subset_Icc (by linarith) (by linarith))).mono (by linarith)) hw₀
        (fun τ hτ hwτ => ?_) ((h2 s).1.trans_le hL)
    · rwa [(h2 t).1, (h2 t₀).1] at h3
    · have h3 := HR (fun σ => w (σ + τ)) ((hw.comp_add_right τ fun σ hσ =>
        ⟨by linarith [hσ.1, hτ.1], by linarith [hσ.2, hτ.2]⟩).mono (by linarith)) (by simpa)
      simp only [(h2 _).2, zero_add] at h3
      refine h3 ?_
      rw [intervalIntegral.integral_comp_add_right (fun σ =>
        fieldNorm e.toFun 0 (gradient e.isFrame u (q' n) (γ σ).blowDown) ^ 2), neg_add_eq_sub,
        add_comm R]
      exact hι τ hτ
  rcases h1 (left_mem_Icc.2 hst) with h3 | h3
  · linarith [le_abs_self C, abs_nonneg C]
  rcases h1 (right_mem_Icc.2 hst) with h4 | h4
  · linarith [le_abs_self C, abs_nonneg C]
  · linarith [(abs_le.1 h3).1, (abs_le.1 h4).2, le_abs_self C]

/-- **Bounds for the rate spread** along trajectories of bounded energy. -/
theorem exists_rate_le : ∃ M, ∀ (Q : TameFamily e.isFrame u E) (k : ℝ → ℝ) (ε : ℕ → E)
    (δ : ℕ → ℝ) (q' : ℕ → Field Y → Field Y), TendsToPerturbation Q k q ε δ q' →
    ∀ L, ∀ᶠ n in atTop, ∀ (γ : ℝ → BlownUp Y) (a b s t : ℝ),
      IsTrajectoryOn e.isFrame u (fun _ => q' n) (Icc a b) γ →
      ∫ τ in a..b, fieldNorm e.toFun 0 (gradient e.isFrame u (q' n) (γ τ).blowDown) ^ 2 ≤ A →
      a + 4 ≤ s → s ≤ t → t + 4 ≤ b → rate e.isFrame u q (γ s) ≤ L →
        rate e.isFrame u q (γ t) ≤ L + M := by
  obtain ⟨C₁, H₁⟩ := exists_rate_le_add_of_le_one hu hu0 hq E A
  obtain ⟨C₂, R, hR, ι, hι, H₂⟩ := exists_rate_le_of_quiet hu hu0 hq E A hc
  obtain ⟨M, HM⟩ := exists_le_add_of_quiet A (|C₁| + |C₂| + 1) hR hι
  refine ⟨M, fun Q k ε δ q' h L => ?_⟩
  filter_upwards [H₁ Q k ε δ q' h, (Finset.eventually_all (Finset.range (⌈M⌉₊ + 1))).2 fun j _ =>
    H₂ Q k ε δ q' h (L + j)] with n H₁ H₂ γ a b s t hγ hA has hst htb hL
  have hb : IsSmoothFamily fun t => (γ t).blowDown := ⟨hγ.isSmoothTangentPath.1.1,
    (hγ.isSmoothTangentPath.2.contMDiff.comp contMDiff_fst).smul hγ.isSmoothTangentPath.1.2⟩
  have hG : Continuous fun τ =>
      fieldNorm e.toFun 0 (gradient e.isFrame u (q' n) (γ τ).blowDown) ^ 2 :=
    (continuous_fieldNorm_family e.isFrame (hb.gradient (contMDiff_direction e.isFrame u hu hu0)
      (q := fun _ => q' n) fun _ hz => IsSmoothMap.isSmoothFamily_apply
        ((h.isTameFamily hu hu0 hq).2 n).smooth hz) 0).pow 2
  have h1 := HM _ (fun τ => max (rate e.isFrame u q (γ τ)) L) (a + 4) (b - 4) L hG
    (fun τ => sq_nonneg _) ((intervalIntegral.integral_mono_interval (by linarith) (by linarith)
      (by linarith) (ae_of_all _ fun τ => sq_nonneg _) (hG.intervalIntegrable _ _)).trans hA)
        (fun s t has hst hts htb => ?_) (fun s t has hst htb hι hL => ?_) s t has hst
          (by linarith) (max_le hL le_rfl)
  · rw [max_eq_right hL] at h1
    exact (le_max_left _ _).trans h1
  · have h2 := H₁ γ a b s t hγ hA has hst hts (by linarith)
    refine max_le ?_ ?_
    · linarith [le_abs_self C₁, abs_nonneg C₂, le_max_left (rate e.isFrame u q (γ s)) L]
    · linarith [abs_nonneg C₁, abs_nonneg C₂, le_max_right (rate e.isFrame u q (γ s)) L]
  · set l := max (rate e.isFrame u q (γ s)) L
    have h2 : 0 ≤ l - L := sub_nonneg.2 (le_max_right _ _)
    have h3 := H₂ ⌈l - L⌉₊ (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.ceil_mono (by linarith))))
      γ a b s t hγ hA has hst htb hι (by
        linarith [Nat.le_ceil (l - L), le_max_left (rate e.isFrame u q (γ s)) L])
    refine max_le ?_ ?_
    · linarith [Nat.ceil_lt_add_one h2, le_abs_self C₂, abs_nonneg C₁]
    · linarith [abs_nonneg C₁, abs_nonneg C₂]

end MonopoleFloer
