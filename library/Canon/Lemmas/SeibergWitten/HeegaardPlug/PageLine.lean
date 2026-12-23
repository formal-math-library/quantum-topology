/-
The trajectories of the field of a plug in its pages.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OrbitCurrent
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageChart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugTime

/-!
# Lines in the pages

In the pages the trajectories of the field of a plug are the lines of the points of the surface. So
each point of the times from one to two is on such a line, or it is a zero of the field.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.exists_forall_page_eq`: the trajectories.
* `SeibergWitten.HeegaardPlug.PlugField.mfderiv_page`: their speed off the handles.
* `SeibergWitten.HeegaardPlug.PlugField.HasTime.mem_page_target`: the points off the zeros.
-/

open Complex Filter Manifold Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug.PlugField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ} (F : PlugField o ι a b c thin T L)

/-- A curve with the direction of the field runs along a line of the pages. -/
theorem exists_forall_page_eq [T2Space M] (hT : 6 < T) {G : ExactField o} {γ : ℝ → M}
    (hγ : G.IsTrajectory γ) {κ θ : ℝ → ℝ} {α β : ℝ}
    (h : ∀ t ∈ Ioo α β, θ t ∈ Ioo 1 2 ∧ F.winding (γ t) = exp (2 * π / T * (κ t + θ t * I)) ∧
      ∃ k : ℝ, G.vector (G.field (γ t)) (γ t) = k • F.vector (F.field (γ t)) (γ t)) :
    ∃ p, ∀ t ∈ Ioo α β, (p, θ t) ∈ F.page.source ∧ F.page (p, θ t) = γ t := by
  have : IsManifold 𝓘(ℝ, ℂ) 1 S := IsManifold.of_le (n := ∞) (by norm_num)
  have h0 := F.isSmoothChart_page.mdifferentiable
  have h1 (t : ℝ) (ht : t ∈ Ioo α β) : γ t ∈ F.page.target :=
    F.mem_page (γ t) (κ t + θ t * I) (by simpa using (h t ht).1) (h t ht).2.1
  have h2 (t : ℝ) (ht : t ∈ Ioo α β) : (show ℂ × ℝ from mfderiv (𝓡 3) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))
      F.page.symm (γ t) (G.vector (G.field (γ t)) (γ t))).1 = 0 := by
    obtain ⟨k, hk⟩ := (h t ht).2.2
    obtain ⟨q, hq, hqt⟩ : ∃ q ∈ F.page.source, F.page q = γ t :=
      ⟨_, F.page.map_target (h1 t ht), F.page.right_inv (h1 t ht)⟩
    obtain ⟨k', -, hk'⟩ := F.vector_page q hq
    rw [hk, ← hqt, hk', smul_smul, map_smul]
    exact (congrArg (fun v : ℂ × ℝ => ((k * k') • v).1) (congrArg (fun A => A ((0 : ℂ), (1 : ℝ)))
      (h0.symm_comp_deriv hq))).trans (smul_zero _)
  have h3 (t : ℝ) (ht : t ∈ Ioo α β) : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ)
      (fun t => (F.page.symm (γ t)).1) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (0 : TangentSpace 𝓘(ℝ, ℂ) (F.page.symm (γ t)).1)) := by
    refine ((hasMFDerivAt_fst (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℝ)) (x := F.page.symm (γ t))).comp t
      ((h0.mdifferentiableAt_symm (h1 t ht)).hasMFDerivAt.comp t (hγ t))).congr_mfderiv
        (ContinuousLinearMap.ext fun (a : ℝ) => ?_)
    refine (congrArg (fun v : ℂ × ℝ => v.1) (map_smul (mfderiv (𝓡 3) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))
      F.page.symm (γ t)) a (G.vector (G.field (γ t)) (γ t)))).trans ?_
    exact congrArg (a • ·) (h2 t ht)
  -- the middle point of the line does not move
  have hs (t : ℝ) (ht : t ∈ Ioo α β) : ((F.page.symm (γ t)).1, (3 / 2 : ℝ)) ∈ F.page.source :=
    mem_page_source_of_mem_Ioo (F.page_source ▸ F.page.map_target (h1 t ht)).1 (by norm_num)
  let x (t : ℝ) : M := F.page ((F.page.symm (γ t)).1, 3 / 2)
  have h4 (t : ℝ) (ht : t ∈ Ioo α β) : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) x t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (0 : TangentSpace (𝓡 3) (x t))) := by
    refine ((h0.mdifferentiableAt (hs t ht)).hasMFDerivAt.comp t
      ((h3 t ht).prodMk (hasMFDerivAt_const (3 / 2 : ℝ) t))).congr_mfderiv ?_
    refine ContinuousLinearMap.ext fun (r : ℝ) => ?_
    have h5 : (r • (0 : ℂ), (0 : ℝ)) = 0 := Prod.ext (smul_zero r) rfl
    exact (congrArg (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page
      ((F.page.symm (γ t)).1, (3 / 2 : ℝ))) h5).trans ((map_zero _).trans (smul_zero r).symm)
  set m := (α + β) / 2
  refine ⟨(F.page.symm (γ m)).1, fun t ht => ?_⟩
  have hm : m ∈ Ioo α β :=
    ⟨left_lt_add_div_two.2 (ht.1.trans ht.2), add_div_two_lt_right.2 (ht.1.trans ht.2)⟩
  have h5 : x t = x m := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (I := 𝓡 3)
    (v := fun _ => 0) (γ' := fun _ => x m) hm
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3) : M → Type _))
    (fun t ht => (h4 t ht).hasMFDerivWithinAt) ((isMIntegralCurve_const rfl).isMIntegralCurveOn _)
    rfl ht
  have h6 := F.page.map_target (h1 t ht)
  have h7 : (F.page.symm (γ t)).2 = θ t := by
    have h7 := F.winding_page _ h6
    rw [F.page.right_inv (h1 t ht), (h t ht).2.1] at h7
    rw [F.page_source] at h6
    refine (eq_of_exp_eq (by linarith) ?_ h7).symm
    rw [abs_lt]
    constructor <;> linarith [h6.2.1.1, h6.2.1.2, (h t ht).1.1, (h t ht).1.2]
  have h8 : ((F.page.symm (γ m)).1, θ t) = F.page.symm (γ t) :=
    Prod.ext (congrArg Prod.fst (F.page.injOn (hs t ht) (hs m hm) h5)).symm h7.symm
  exact h8 ▸ ⟨h6, F.page.right_inv (h1 t ht)⟩

variable {F}

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- Off the handles the lines of the pages are trajectories. -/
theorem mfderiv_page (hT : 0 < T) {q : S × ℝ} (hq : q ∈ F.page.source)
    (hqF : F.page q ∉ F.handles) :
    mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page q ((0 : ℂ), (1 : ℝ)) =
      F.vector (F.field (F.page q)) (F.page q) := by
  obtain ⟨k, hk, hv⟩ := F.vector_page q hq
  have h1 := ((F.contMDiff_winding.mdifferentiableAt (by simp)).hasMFDerivAt.comp q
    (F.isSmoothChart_page.mdifferentiable.mdifferentiableAt hq).hasMFDerivAt).comp q.2
      ((hasMFDerivAt_const q.1 q.2).prodMk (hasMFDerivAt_id q.2))
  have h2 : HasDerivAt (fun t : ℝ => F.winding (F.page (q.1, t)))
      (2 * π / T * I * F.winding (F.page q)) q.2 := by
    have h2 : ∀ᶠ t in 𝓝 q.2, (q.1, t) ∈ F.page.source :=
      ContinuousAt.eventually_mem (f := fun t => (q.1, t)) (by fun_prop)
        (F.page.open_source.mem_nhds hq)
    have h3 := ((((ofRealCLM.hasDerivAt (x := q.2)).mul_const I).const_add
      (F.height q.1 : ℂ)).const_mul (2 * π / T : ℂ)).cexp
    refine (h3.congr_deriv ?_).congr_of_eventuallyEq (h2.mono fun t ht => F.winding_page _ ht)
    rw [F.winding_page q hq]
    simp
    ring
  have h3 : (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) F.winding (F.page q)
      (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page q ((0 : ℂ), (1 : ℝ)))) =
        2 * π / T * I * F.winding (F.page q) :=
    (congrArg (fun A => A (1 : ℝ)) (hasMFDerivAt_unique h1 h2.hasFDerivAt.hasMFDerivAt)).trans
      (one_smul ℝ _)
  have h4 : 2 * π / T * I * F.winding (F.page q) ≠ 0 := by
    rw [F.winding_page q hq]
    have := hT.ne'
    simp [exp_ne_zero, Real.pi_ne_zero, this]
  have h5 := F.mfderiv_winding_vector hqF
  rw [hv, map_smul] at h5
  have h6 : (k : ℂ) = 1 := mul_right_cancel₀ h4 (by
    rw [one_mul, ← real_smul]
    exact (congrArg (k • ·) h3).symm.trans h5)
  rw [hv, ofReal_eq_one.1 h6, one_smul]

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- The complex time along a part of a trajectory. -/
private theorem exists_time (hT : 0 < T) {G : ExactField o} {γ : ℝ → M} (hγ : G.IsTrajectory γ)
    {h t : ℝ} (h0 : F.winding (γ 0) = exp (2 * π / T * (h + t * I))) :
    ∃ δ > 0, ∃ κ θ : ℝ → ℝ, θ 0 = t ∧ ∀ s ∈ Ioo (-δ) δ,
      F.winding (γ s) = exp (2 * π / T * (κ s + θ s * I)) ∧
        HasDerivAt θ (F.timeSpeed G (γ s)) s := by
  have hW : F.winding (γ 0) ≠ 0 := h0 ▸ exp_ne_zero _
  have hT' : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT.ne'
  set f : ℝ → ℂ := fun s => F.winding (γ s) / F.winding (γ 0)
  have hf : Continuous f := (F.contMDiff_winding.continuous.comp hγ.continuous).div_const _
  have h1 : f 0 = 1 := div_self hW
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 (hf.continuousAt.eventually_mem
    (isOpen_slitPlane.mem_nhds (h1 ▸ one_mem_slitPlane)))
  refine ⟨δ, hδ, fun s => h + (T / (2 * π) * log (f s)).re,
    fun s => t + (T / (2 * π) * log (f s)).im, by simp [h1], fun s hs => ?_⟩
  have h3 : f s ∈ slitPlane := h2 (by rwa [Real.dist_0_eq_abs, abs_lt])
  have h4 := slitPlane_ne_zero h3
  constructor
  · have h5 : (2 * π / T * ((h + (T / (2 * π) * log (f s)).re : ℝ) +
        (t + (T / (2 * π) * log (f s)).im : ℝ) * I) : ℂ) = 2 * π / T * (h + t * I) + log (f s) := by
      have h6 : 2 * π / T * (T / (2 * π) * log (f s)) = log (f s) := by field_simp
      push_cast
      linear_combination 2 * π / T * re_add_im (T / (2 * π) * log (f s)) + h6
    rw [h5, exp_add, ← h0, exp_log h4, mul_div_cancel₀ _ hW]
  · have h5 := ((hγ.hasDerivAt (F.contMDiff_winding.mdifferentiableAt (by simp))).div_const
      (F.winding (γ 0))).clog_real h3
    have h6 := imCLM.hasFDerivAt.comp_hasDerivAt s (h5.const_mul (T / (2 * π) : ℂ))
    refine (h6.const_add t).congr_deriv ?_
    have h7 : (T / (2 * π) : ℂ) = (T / (2 * π) : ℝ) := by push_cast; rfl
    rw [div_div_div_cancel_right₀ hW, h7]
    exact im_ofReal_mul _ _

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- The end of a part of a line of the pages. -/
private theorem mem_page_target_of_tendsto [T2Space M] {l : Filter ℝ} [l.NeBot] {γ : ℝ → M} {x : M}
    (hγ : Tendsto γ l (𝓝 x)) {θ : ℝ → ℝ} {t : ℝ} (hθ : Tendsto θ l (𝓝 t)) {p : S}
    (hp : (p, t) ∈ F.page.source) (h : ∀ᶠ s in l, F.page (p, θ s) = γ s) : x ∈ F.page.target := by
  have h1 := (F.page.continuousAt hp).tendsto.comp ((tendsto_const_nhds (x := p)).prodMk_nhds hθ)
  rw [tendsto_nhds_unique hγ (h1.congr' h)]
  exact F.page.map_source hp

/-- A point at the times of the plug is in the pages, or it is a zero of the field. -/
theorem HasTime.mem_page_target [T2Space M] [CompactSpace M] (hF : F.HasTime) (hT : 6 < T) {x : M}
    (h0 : F.field x ≠ 0) {h t : ℝ} (ht : t ∈ Icc 1 2)
    (hx : F.winding x = exp (2 * π / T * (h + t * I))) : x ∈ F.page.target := by
  by_cases h1 : t ∈ Ioo 1 2
  · exact F.mem_page x _ (by simpa using h1) hx
  obtain ⟨γ, hγ, rfl⟩ := F.exists_isTrajectory x
  obtain ⟨δ, hδ, κ, θ, rfl, hθ⟩ := exists_time (by linarith) hγ hx
  have h2 := (hθ 0 ⟨by linarith, hδ⟩).2
  have h3 : ∀ᶠ s in 𝓝 0, SignType.sign (θ s - θ 0) = SignType.sign (s - 0) :=
    eventually_nhdsWithin_sign_eq_of_deriv_pos (f := fun s => θ s - θ 0)
      ((h2.sub_const (θ 0)).deriv ▸ hF _ h0 (hx ▸ exp_ne_zero _)) (sub_self _)
  obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff.1 (h3.and ((h2.continuousAt.eventually_mem
    (Ioo_mem_nhds (sub_one_lt (θ 0)) (lt_add_one (θ 0)))).and
      (Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ)))
  have h5 {α β : ℝ} (h : ∀ s ∈ Ioo α β, |s| < ε ∧ θ s ∈ Ioo 1 2) :
      ∃ p, ∀ s ∈ Ioo α β, (p, θ s) ∈ F.page.source ∧ F.page (p, θ s) = γ s :=
    F.exists_forall_page_eq hT hγ fun s hs => ⟨(h s hs).2, (hθ s (h4 (by
      rw [Real.dist_0_eq_abs]
      exact (h s hs).1)).2.2).1, 1, (one_smul _ _).symm⟩
  have h6 (l : Filter ℝ) (hl : l ≤ 𝓝 0) : Tendsto γ l (𝓝 (γ 0)) ∧ Tendsto θ l (𝓝 (θ 0)) :=
    ⟨(hγ.continuous.tendsto 0).mono_left hl, h2.continuousAt.tendsto.mono_left hl⟩
  obtain h7 | h7 : θ 0 = 1 ∨ θ 0 = 2 := by
    rw [mem_Ioo, not_and, not_lt] at h1
    exact ht.1.eq_or_lt.imp Eq.symm fun h => ht.2.antisymm (h1 h)
  · have h8 (s : ℝ) (hs : s ∈ Ioo 0 ε) : |s| < ε ∧ θ s ∈ Ioo 1 2 := by
      have h8 : |s| < ε := by rw [abs_of_pos hs.1]; exact hs.2
      have h9 := h4 ((Real.dist_0_eq_abs s).trans_lt h8)
      rw [sub_zero, sign_pos hs.1, sign_eq_one_iff, sub_pos, h7] at h9
      exact ⟨h8, h9.1, h9.2.1.2.trans_eq (by norm_num)⟩
    obtain ⟨p, hp⟩ := h5 h8
    have h9 := F.page_source ▸ (hp (ε / 2) ⟨half_pos hε, half_lt_self hε⟩).1
    have h10 : Ioo 0 ε ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT hε
    have h11 := h6 (𝓝[>] 0) nhdsWithin_le_nhds
    by_cases h12 : ∃ i, p ∈ range (a i)
    · obtain ⟨i, hi⟩ := h12
      have h13 := (F.tendsto_lower i p hi).comp (tendsto_nhdsWithin_iff.2 ⟨h7 ▸ h11.2,
        Filter.eventually_of_mem h10 fun s hs => (h8 s hs).2.1⟩)
      rw [tendsto_nhds_unique h11.1 (h13.congr' (Filter.eventually_of_mem h10 fun s hs =>
        (hp s hs).2)), (F.isFlatZero_lower i).field_zero] at h0
      exact (h0 rfl).elim
    · refine F.mem_page_target_of_tendsto h11.1 h11.2 ?_
        (Filter.eventually_of_mem h10 fun s hs => (hp s hs).2)
      rw [h7, F.page_source]
      exact ⟨h9.1, by norm_num, fun _ i hi => h12 ⟨i, hi⟩, fun h => by norm_num at h⟩
  · have h8 (s : ℝ) (hs : s ∈ Ioo (-ε) 0) : |s| < ε ∧ θ s ∈ Ioo 1 2 := by
      have h8 : |s| < ε := by rw [abs_of_neg hs.2]; linarith [hs.1]
      have h9 := h4 ((Real.dist_0_eq_abs s).trans_lt h8)
      rw [sub_zero, sign_neg hs.2, sign_eq_neg_one_iff, sub_neg, h7] at h9
      exact ⟨h8, (by norm_num : (1 : ℝ) = 2 - 1).trans_lt h9.2.1.1, h9.1⟩
    obtain ⟨p, hp⟩ := h5 h8
    have h9 := F.page_source ▸ (hp (-(ε / 2)) ⟨by linarith, by linarith⟩).1
    have h10 : Ioo (-ε) 0 ∈ 𝓝[<] 0 := Ioo_mem_nhdsLT (neg_lt_zero.2 hε)
    have h11 := h6 (𝓝[<] 0) nhdsWithin_le_nhds
    by_cases h12 : ∃ i, p ∈ range (b i)
    · obtain ⟨i, hi⟩ := h12
      have h13 := (F.tendsto_upper i p hi).comp (tendsto_nhdsWithin_iff.2 ⟨h7 ▸ h11.2,
        Filter.eventually_of_mem h10 fun s hs => (h8 s hs).2.2⟩)
      rw [tendsto_nhds_unique h11.1 (h13.congr' (Filter.eventually_of_mem h10 fun s hs =>
        (hp s hs).2)), (F.isFlatZero_upper i).field_zero] at h0
      exact (h0 rfl).elim
    · refine F.mem_page_target_of_tendsto h11.1 h11.2 ?_
        (Filter.eventually_of_mem h10 fun s hs => (hp s hs).2)
      rw [h7, F.page_source]
      exact ⟨h9.1, by norm_num, fun h => by norm_num at h, fun _ i hi => h12 ⟨i, hi⟩⟩

end SeibergWitten.HeegaardPlug.PlugField
