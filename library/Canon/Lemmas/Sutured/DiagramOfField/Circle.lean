/-
The circle in which the ascending disc of a saddle meets a higher level.
-/
import Canon.Lemmas.Sutured.DiagramOfField.LevelTime
import Canon.Lemmas.Sutured.DiagramOfField.Saddle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The ascending circle

If no zero lies above a saddle up to the level zero, the small circle of the expanding plane of
the saddle is carried by the flow onto the points of level zero whose orbits come from the
saddle: a smoothly immersed circle without double points.

## Main definitions

* `Sutured.planeInclusion k`, `Sutured.planeProjection k`: the expanding plane.

## Main results

* `Sutured.IsSaddleChart.apply_eq_zero_of_backward`.
* `Sutured.IsSaddleChart.exists_ascendingCircle`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Sutured

/-- The plane of space where the coordinate `k` vanishes, as a copy of `ℂ`. -/
def planeInclusion (k : Fin 3) : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Complex.reCLM.smulRight (EuclideanSpace.single (k.succAbove 0) 1) +
    Complex.imCLM.smulRight (EuclideanSpace.single (k.succAbove 1) 1)

/-- The two coordinates other than `k`, as a complex number. -/
def planeProjection (k : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  (EuclideanSpace.proj (k.succAbove 0) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (k.succAbove 1) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight Complex.I

/-- The projection undoes the inclusion. -/
theorem planeProjection_planeInclusion (k : Fin 3) (z : ℂ) :
    planeProjection k (planeInclusion k z) = z := by
  fin_cases k <;> simp [planeProjection, planeInclusion, PiLp.add_apply,
    PiLp.smul_apply, Fin.succAbove]

/-- The plane is where the coordinate vanishes. -/
theorem planeInclusion_apply_self (k : Fin 3) (z : ℂ) : planeInclusion k z k = 0 := by
  fin_cases k <;> simp [planeInclusion, PiLp.add_apply, PiLp.smul_apply, Fin.succAbove]

/-- A point of the plane is given by its projection. -/
theorem planeInclusion_planeProjection {k : Fin 3} {x : EuclideanSpace ℝ (Fin 3)} (hx : x k = 0) :
    planeInclusion k (planeProjection k x) = x := by
  refine PiLp.ext fun i => ?_
  fin_cases k <;> fin_cases i <;>
    simp_all [planeInclusion, planeProjection, PiLp.add_apply, PiLp.smul_apply, Fin.succAbove]

/-- The inclusion of the plane keeps lengths. -/
theorem norm_planeInclusion (k : Fin 3) (z : ℂ) : ‖planeInclusion k z‖ = ‖z‖ := by
  rw [EuclideanSpace.norm_eq, Complex.norm_def, Complex.normSq_apply]
  congr 1
  fin_cases k <;> simp [planeInclusion, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply,
    Fin.succAbove, pow_two]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

namespace IsSaddleChart

variable {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {Θ : ℝ → M → M} {p : M} {k : Fin 3}
  {Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))} (hΦ : IsSaddleChart v p k Φ)
  (h : IsHeightFlow v g Θ)

include hΦ

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The field vanishes in the chart only at the centre. -/
theorem field_ne_zero {q : M} (hq : q ∈ Φ.source) (hne : Φ q ≠ 0) : v q ≠ 0 := fun h0 => hne <| by
  have h1 := hΦ.reading q hq
  rw [h0] at h1
  refine PiLp.ext fun i => ?_
  have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z i)
    ((mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Φ q).map_zero.symm.trans h1)
  have h3 : saddleSign k i * Φ q i = 0 := h2.symm
  rcases eq_or_ne i k with rfl | hi
  · simpa [saddleSign] using h3
  · simpa [saddleSign, hi] using h3

include h

/-- A point whose orbit has stayed in a bounded part of the chart since ever lies in the
expanding plane. -/
theorem apply_eq_zero_of_backward {q : M} {T r : ℝ} (hsrc : ∀ t ≤ T, Θ t q ∈ Φ.source)
    (hbd : ∀ t ≤ T, ‖Φ (Θ t q)‖ ≤ r) : Φ (Θ T q) k = 0 := by
  refine abs_nonpos_iff.1 (le_of_tendsto_of_tendsto (b := atBot) tendsto_const_nhds
    (show Tendsto (fun a : ℝ => Real.exp (a - T) * r) atBot (𝓝 0) by
      simpa [sub_eq_add_neg] using (Real.tendsto_exp_atBot.comp
        (tendsto_atBot_add_const_right atBot (-T) tendsto_id)).mul_const r)
    ?_)
  filter_upwards [eventually_le_atBot T] with a ha
  rw [hΦ.apply_flow h ha fun u hu => hsrc u hu.2, saddleFlow_apply]
  simp only [saddleSign, if_true, neg_one_mul, neg_sub, abs_mul, Real.abs_exp]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  exact ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le _ _)).trans (hbd a ha)

variable [T2Space M] [CompactSpace M]

/-- **The ascending circle**: the points of level zero whose orbits come from a saddle below it,
with no zero in between, form an immersed circle without double points. -/
theorem exists_ascendingCircle (hp : g p < 0)
    (hslab : ∀ q, g p < g q → g q ≤ 0 → v q ≠ 0) :
    ∃ L : Circle → M, ContMDiff (𝓡 1) (𝓡∂ 3) ∞ L ∧ Injective L ∧
      (∀ z, Injective (mfderiv (𝓡 1) (𝓡∂ 3) L z)) ∧
      range L = {q | q ∈ (𝓡∂ 3).interior M ∧ g q = 0 ∧
        Tendsto (fun t => Θ t q) atBot (𝓝 p)} := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  -- a ball of the chart below the level
  obtain ⟨r, hr, hball⟩ : ∃ r > (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ < 2 * r →
      x ∈ Φ.target ∧ g (Φ.symm x) < 0 := by
    have hc : ContinuousAt (g ∘ Φ.symm) 0 :=
      h.contMDiff_height.continuous.continuousAt.comp (Φ.continuousAt_symm hΦ.zero_mem_target)
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem
      (Φ.open_target.mem_nhds hΦ.zero_mem_target)
      (hc.preimage_mem_nhds (Iio_mem_nhds (show (g ∘ Φ.symm) 0 < 0 by
        rw [comp_apply, hΦ.symm_zero]; exact hp))))
    exact ⟨ε / 2, half_pos hε, fun x hx =>
      hsub (by rw [mem_ball_zero_iff]; linarith)⟩
  have happly : ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ < 2 * r →
      Φ.symm x ∈ Φ.source ∧ Φ (Φ.symm x) = x := fun x hx =>
    ⟨Φ.map_target (hball x hx).1, Φ.right_inv (hball x hx).1⟩
  -- orbits of the plane inside the ball
  have hplane : ∀ x : EuclideanSpace ℝ (Fin 3), x k = 0 → ∀ t : ℝ, ‖x‖ < 2 * r →
      Real.exp t * ‖x‖ < 2 * r → Θ t (Φ.symm x) = Φ.symm (Real.exp t • x) := by
    intro x hx t h0 h1
    rw [← saddleFlow_eq_smul hx]
    refine hΦ.flow_symm h fun s hs => (hball _ ?_).1
    rw [saddleFlow_eq_smul hx, norm_smul, Real.norm_eq_abs, Real.abs_exp]
    rcases le_total 0 t with ht | ht
    · rw [uIcc_of_le ht] at hs
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hs.2) (norm_nonneg x)) h1
    · rw [uIcc_of_ge ht] at hs
      refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg x) ?_) h0
      exact Real.exp_le_one_iff.2 hs.2
  have hback : ∀ x : EuclideanSpace ℝ (Fin 3), x k = 0 → ‖x‖ < 2 * r →
      Tendsto (fun t => Θ t (Φ.symm x)) atBot (𝓝 p) := by
    intro x hx h0
    have h2 : Tendsto (fun t : ℝ => Φ.symm (Real.exp t • x)) atBot (𝓝 p) := by
      rw [← hΦ.symm_zero]
      refine (Φ.continuousAt_symm hΦ.zero_mem_target).tendsto.comp ?_
      simpa using Real.tendsto_exp_atBot.smul_const x
    refine h2.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    exact (hplane x hx t h0 (lt_of_le_of_lt
      (mul_le_of_le_one_left (norm_nonneg x) (Real.exp_le_one_iff.2 ht)) h0)).symm
  -- the small circle
  set P : Circle → EuclideanSpace ℝ (Fin 3) := fun z => planeInclusion k (r • (z : ℂ))
  have hPk : ∀ z, P z k = 0 := fun z => planeInclusion_apply_self k _
  have hPn : ∀ z, ‖P z‖ = r := fun z => by
    rw [show ‖P z‖ = ‖r • (z : ℂ)‖ from norm_planeInclusion k _, norm_smul, Circle.norm_coe,
      mul_one, Real.norm_eq_abs, abs_of_pos hr]
  have hP2 : ∀ z, ‖P z‖ < 2 * r := fun z => by rw [hPn]; linarith
  set S : Circle → M := fun z => Φ.symm (P z)
  have hSi : ∀ z, S z ∈ (𝓡∂ 3).interior M := fun z => hΦ.subset_interior (happly _ (hP2 z)).1
  have hSv : ∀ z, v (S z) ≠ 0 := fun z => hΦ.field_ne_zero (happly _ (hP2 z)).1 (by
    rw [(happly _ (hP2 z)).2, ← norm_ne_zero_iff, hPn]; exact hr.ne')
  have hSg : ∀ z, g p < g (S z) ∧ g (S z) < 0 := fun z => by
    refine ⟨?_, (hball _ (hP2 z)).2⟩
    have h1 : g p ≤ g (Θ (-1) (S z)) := (h.monotone_height (S z)).le_of_tendsto
      ((h.contMDiff_height.continuous.tendsto p).comp (hback _ (hPk z) (hP2 z))) (-1)
    have h2 : g (Θ (-1) (S z)) < g (Θ 0 (S z)) := h.strictMono_height (hSv z) (by norm_num)
    rw [h.map_zero] at h2
    linarith
  have hex : ∀ z, ∃ t, g (Θ t (S z)) = 0 := fun z =>
    h.exists_time_of_slab (lo := g (S z)) (hi := 0)
      (fun q hq => hslab q ((hSg z).1.trans_le hq.1) hq.2)
      ⟨le_rfl, (hSg z).2.le⟩ ⟨(hSg z).2.le, le_rfl⟩
  set L : Circle → M := fun z => Θ (levelTime g Θ 0 (S z)) (S z)
  have hS : ContMDiff (𝓡 1) (𝓡∂ 3) ∞ S := fun z => by
    have hP : ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ P :=
      ((planeInclusion k).contDiff.comp (contDiff_const_smul r)).contMDiff.comp contMDiff_coe_sphere
    exact (hΦ.smooth_symm.contMDiffAt (Φ.open_target.mem_nhds (hball _ (hP2 z)).1)).comp z (hP z)
  have hL : ContMDiff (𝓡 1) (𝓡∂ 3) ∞ L := fun z =>
    (h.contMDiffAt_flow_levelTime (hSi z) (hSv z) (hex z)).comp z (hS z)
  have hLi : ∀ z, L z ∈ (𝓡∂ 3).interior M := fun z => (h.mem_interior_iff _ _).2 (hSi z)
  refine ⟨L, hL, ?_, ?_, ?_⟩
  · -- two points of the small circle on one orbit are equal
    have key : ∀ z z' (t : ℝ), t ≤ 0 → Θ t (S z) = S z' → z = z' := by
      intro z z' t ht he
      have h1 : Θ t (S z) = Φ.symm (Real.exp t • P z) := hplane _ (hPk z) t (hP2 z)
        (lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ht)) (hP2 z))
      rw [h1] at he
      have h2 : ‖Real.exp t • P z‖ < 2 * r := by
        rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ht))
          (hP2 z)
      have h3 := congrArg Φ he
      rw [(happly _ h2).2, (happly _ (hP2 z')).2] at h3
      have h4 : Real.exp t = 1 := by
        have := congrArg norm h3
        rw [norm_smul, hPn, hPn, Real.norm_eq_abs, Real.abs_exp] at this
        exact mul_right_cancel₀ hr.ne' (this.trans (one_mul r).symm)
      rw [h4, one_smul] at h3
      have h5 := congrArg (planeProjection k) h3
      simp only [P, planeProjection_planeInclusion] at h5
      exact Subtype.ext (smul_right_injective ℂ hr.ne' h5)
    intro z z' he
    set t := -levelTime g Θ 0 (S z') + levelTime g Θ 0 (S z)
    have h1 : Θ t (S z) = S z' := by
      rw [h.map_add]; exact (congrArg _ he).trans (h.flow_neg_flow _ _)
    rcases le_total t 0 with ht | ht
    · exact key z z' t ht h1
    · exact (key z' z (-t) (neg_nonpos.2 ht) (by rw [← h1, h.flow_neg_flow])).symm
  · intro z₀
    set τ₀ := levelTime g Θ 0 (S z₀)
    set ξ : M → ℂ := fun q => planeProjection k (Φ (Θ (-τ₀) q))
    set R : M → ℂ := fun q => ‖ξ q‖⁻¹ • ξ q
    -- along the circle the reading is a positive multiple of the parameter
    have hR : ∀ᶠ z in 𝓝 z₀, R (L z) = (z : ℂ) := by
      have hδ : ∀ᶠ z in 𝓝 z₀, Real.exp (-τ₀ + levelTime g Θ 0 (S z)) * r < 2 * r := by
        have hc : ContinuousAt (fun z => Real.exp (-τ₀ + levelTime g Θ 0 (S z)) * r) z₀ :=
          ((Real.continuous_exp.continuousAt.comp ((continuousAt_const.add
            ((h.continuousAt_levelTime (hSv z₀) (hex z₀)).comp hS.continuous.continuousAt))))).mul
              continuousAt_const
        exact hc.eventually (eventually_lt_nhds (by simp [τ₀]; linarith))
      filter_upwards [hδ] with z hz
      set δ := -τ₀ + levelTime g Θ 0 (S z) with hδdef
      have h1 : Θ (-τ₀) (L z) = Φ.symm (Real.exp δ • P z) := by
        rw [show Θ (-τ₀) (L z) = Θ δ (S z) from (h.map_add _ _ _).symm]
        exact hplane _ (hPk z) δ (hP2 z) (by rw [hPn]; exact hz)
      have h2 : ‖Real.exp δ • P z‖ < 2 * r := by
        rw [norm_smul, hPn, Real.norm_eq_abs, Real.abs_exp]; exact hz
      have h3 : ξ (L z) = (Real.exp δ * r) • (z : ℂ) := by
        simp only [ξ]
        rw [h1, (happly _ h2).2, map_smul]
        simp only [P, planeProjection_planeInclusion, smul_smul]
      simp only [R, h3, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
        abs_of_pos (mul_pos (Real.exp_pos δ) hr), smul_smul,
        inv_mul_cancel₀ (mul_pos (Real.exp_pos δ) hr).ne', one_smul]
    have hsm : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ R (L z₀) := by
      have hq : Θ (-τ₀) (L z₀) = S z₀ := h.flow_neg_flow _ _
      have hξ : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ ξ (L z₀) :=
        ((planeProjection k).contDiff.contMDiff.contMDiffAt).comp (L z₀)
          ((hΦ.smooth.contMDiffAt (hq.symm ▸ Φ.open_source.mem_nhds (happly _ (hP2 z₀)).1)).comp
            (L z₀) (h.contMDiffAt_time _ (hLi z₀)))
      have hne : ξ (L z₀) ≠ 0 := by
        simp only [ξ, hq, S, (happly _ (hP2 z₀)).2, P, planeProjection_planeInclusion]
        exact smul_ne_zero hr.ne' (Circle.coe_ne_zero z₀)
      exact ContMDiffAt.comp (g := fun w : ℂ => ‖w‖⁻¹ • w) (L z₀)
        (((contDiffAt_norm ℝ hne).inv (norm_ne_zero_iff.2 hne)).smul contDiffAt_id).contMDiffAt hξ
    have h1 := mfderiv_comp z₀ (hsm.mdifferentiableAt (by simp))
      ((hL z₀).mdifferentiableAt (by simp))
    have h2 : (R ∘ L) =ᶠ[𝓝 z₀] (fun z : Circle => (z : ℂ)) := hR
    rw [h2.mfderiv_eq] at h1
    have h3 : Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) z₀) := by
      have h4 := injective_mvfderiv_subtypeVal_sphere (E := ℂ) (n := 1) z₀
      exact h4
    rw [h1] at h3
    exact Injective.of_comp (f := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℂ) R (L z₀)) h3
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      refine ⟨hLi z, IsHeightFlow.apply_levelTime (hex z), ?_⟩
      have : (fun t => Θ t (L z)) = (fun t => Θ t (S z)) ∘ fun t => t + levelTime g Θ 0 (S z) :=
        funext fun t => (h.map_add t _ _).symm
      rw [this]
      exact (hback _ (hPk z) (hP2 z)).comp
        (tendsto_atBot_add_const_right atBot _ tendsto_id)
    · rintro q ⟨-, hq0, hqt⟩
      have hev : ∀ᶠ t in atBot, Θ t q ∈ Φ.source ∧ ‖Φ (Θ t q)‖ < r := by
        have h1 : Tendsto (fun t => Φ (Θ t q)) atBot (𝓝 0) :=
          hΦ.apply_eq_zero ▸ (Φ.continuousAt hΦ.mem).tendsto.comp hqt
        exact (hqt.eventually (Φ.open_source.mem_nhds hΦ.mem)).and
          (h1.norm.eventually (eventually_lt_nhds (by simpa using hr)))
      obtain ⟨T, hT⟩ := eventually_atBot.1 hev
      set x := Φ (Θ T q)
      have hxk : x k = 0 := hΦ.apply_eq_zero_of_backward h (fun t ht => (hT t ht).1)
        fun t ht => (hT t ht).2.le
      have hxr : ‖x‖ < r := (hT T le_rfl).2
      have hx0 : 0 < ‖x‖ := norm_pos_iff.2 fun h0 => by
        have hTp : Θ T q = p := by
          have h1 := Φ.left_inv (hT T le_rfl).1
          rw [show Φ (Θ T q) = 0 from h0, hΦ.symm_zero] at h1
          exact h1.symm
        have hvp : v p = 0 := by
          by_contra hne
          have hlim : Tendsto (fun t => g (Θ t q)) atBot (𝓝 (g (Θ T q))) := by
            rw [hTp]; exact (h.contMDiff_height.continuous.tendsto p).comp hqt
          have hvq : v (Θ T q) ≠ 0 := hTp ▸ hne
          have h1 := (h.monotone_height q).le_of_tendsto hlim (T - 1)
          have h2 : g (Θ (-1) (Θ T q)) < g (Θ 0 (Θ T q)) :=
            h.strictMono_height hvq (by norm_num)
          rw [← h.map_add, h.map_zero, neg_add_eq_sub] at h2
          linarith
        have h1 := congrArg (Θ (-T)) hTp
        rw [h.flow_neg_flow, h.flow_of_eq_zero hvp] at h1
        rw [h1] at hq0
        linarith
      set δ := Real.log (r / ‖x‖)
      have he : Real.exp δ = r / ‖x‖ := Real.exp_log (div_pos hr hx0)
      set w : ℂ := (Real.exp δ / r) • planeProjection k x
      have hw : ‖w‖ = 1 := by
        have : ‖planeProjection k x‖ = ‖x‖ := by
          conv_rhs => rw [← planeInclusion_planeProjection hxk, norm_planeInclusion]
        rw [norm_smul, this, he, Real.norm_eq_abs, abs_of_pos (div_pos (div_pos hr hx0) hr)]
        field_simp
      set z : Circle := ⟨w, mem_sphere_zero_iff_norm.2 hw⟩
      have hPz : P z = Real.exp δ • x := by
        show planeInclusion k (r • w) = _
        rw [smul_smul, mul_div_cancel₀ _ hr.ne', map_smul, planeInclusion_planeProjection hxk]
      have hSz : S z = Θ (δ + T) q := by
        show Φ.symm (P z) = _
        rw [hPz, h.map_add, ← hplane x hxk δ (by linarith)
          (by rw [he, div_mul_cancel₀ _ hx0.ne']; linarith), Φ.left_inv (hT T le_rfl).1]
      refine ⟨z, ?_⟩
      have hvq : v (S z) ≠ 0 := hSv z
      show Θ (levelTime g Θ 0 (S z)) (S z) = q
      have h2 : levelTime g Θ 0 (S z) = -(δ + T) := h.levelTime_eq hvq
        (by rw [hSz, h.flow_neg_flow]; exact hq0)
      rw [h2, hSz, h.flow_neg_flow]

end IsSaddleChart

end Sutured
