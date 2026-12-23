/-
The lines of a plug near its zeros.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Coordinates
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineArea
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineCollar

/-!
# The zeros of a plug as saddles

The lines through the pages of a plug run into the saddles at its zeros. In the coordinates of such
a saddle the two-form of the plug is the product of the angle and of the area.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.exists_isLineSaddle`: the lines near a zero.
* `SeibergWitten.HeegaardPlug.ExactField.IsFlatZero.extDeriv_apply`: the two-form.
-/

open Complex Filter Function HeegaardFloer Manifold Metric Set Topology
open scoped ContDiff Manifold Matrix Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

/-- The time `s` before the one of a zero, as a time of the page. -/
def timeChange (σ t₀ : ℝ) (hσ : σ ≠ 0) : OpenPartialHomeomorph (S × ℝ) (S × ℝ) :=
  ((Homeomorph.refl S).prodCongr
    ((Homeomorph.mulLeft₀ σ hσ).trans (Homeomorph.subLeft t₀))).toOpenPartialHomeomorph

/-- The change of the time is smooth. -/
theorem isSmoothChart_timeChange {σ t₀ : ℝ} (hσ : σ ≠ 0) :
    IsSmoothChart (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))
      (timeChange (S := S) σ t₀ hσ) := by
  have h1 : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) ∞
      fun q : S × ℝ => (q.1, t₀ - σ * q.2) :=
    contMDiff_fst.prodMk ((contDiff_const.sub (contDiff_const.mul contDiff_id)).contMDiff.comp
      contMDiff_snd)
  have h2 : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) ∞
      fun q : S × ℝ => (q.1, σ⁻¹ * (t₀ - q.2)) :=
    contMDiff_fst.prodMk ((contDiff_const.mul (contDiff_const.sub contDiff_id)).contMDiff.comp
      contMDiff_snd)
  refine ⟨h1.contMDiffOn, h2.contMDiffOn.congr fun q _ => Prod.ext rfl ?_⟩
  change σ⁻¹ * (-q.2 + t₀) = σ⁻¹ * (t₀ - q.2)
  ring

/-- The differential of the change of the time. -/
theorem mfderiv_timeChange {σ t₀ : ℝ} (hσ : σ ≠ 0) (q : S × ℝ) (v : ℂ × ℝ) :
    mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (timeChange (S := S) σ t₀ hσ) q v =
      (v.1, -(σ * v.2)) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t₀ - σ * t) q.2
      (-(σ • ContinuousLinearMap.id ℝ ℝ)) :=
    (((hasFDerivAt_id q.2).const_mul σ).const_sub t₀).hasMFDerivAt
  have h2 := (hasMFDerivAt_fst (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℝ)) q).prodMk
    (h1.comp q (hasMFDerivAt_snd (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℝ)) q))
  exact congrArg (fun A : ℂ × ℝ →L[ℝ] ℂ × ℝ => A v) h2.mfderiv

/-- The lines of the plug near a zero run into a saddle. -/
theorem PlugField.exists_isLineSaddle [T2Space S] (F : PlugField o ι a b c thin T L) (hT : 6 < T)
    {γ : Fin g → Circle → S} (hγ : ∀ j, Continuous (γ j)) (i : Fin g)
    (hd : ∀ j ≠ i, Disjoint (range (γ i)) (range (γ j)))
    (hc : Disjoint (range (γ i)) (c.symm '' closedBall 0 1)) {σ t₀ : ℝ} (hσ : σ ^ 2 = 1)
    {f : OpenPartialHomeomorph (ℂ × ℝ) M} (hf : F.IsFlatZero σ F.scale f)
    (hs : ∀ p : S, ∀ s : ℝ, |s| < 1 / 4 → ((p, t₀ - σ * s) ∈ F.page.source ↔
      p ≠ c.symm 0 ∧ (0 ≤ s → ∀ j, p ∉ range (γ j))))
    (hl : ∀ p ∈ range (γ i), Tendsto (fun s => F.page (p, t₀ - σ * s)) (𝓝[<] 0) (𝓝 (f 0))) :
    ∃ (e : OpenPartialHomeomorph (S × ℝ) M) (O : Set S) (r : ℝ),
      IsLineSaddle e f O (range (γ i)) r ∧ ∀ q ∈ e.source,
        (q.1, t₀ - σ * q.2) ∈ F.page.source ∧ e q = F.page (q.1, t₀ - σ * q.2) := by
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    norm_num at hσ
  set O : Set S := {p | p ≠ c.symm 0 ∧ ∀ j ≠ i, p ∉ range (γ j)}
  have hO : IsOpen O := by
    have h1 : O = {c.symm 0}ᶜ ∩ ⋂ j, ⋂ (_ : j ≠ i), (range (γ j))ᶜ := by
      ext p
      simp [O]
    rw [h1]
    exact isClosed_singleton.isOpen_compl.inter (isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => (isCompact_range (hγ j)).isClosed.isOpen_compl)
  set V : Set (S × ℝ) := {q | q.1 ∈ O ∧ |q.2| < 1 / 4}
  have hV : IsOpen V := (hO.preimage continuous_fst).inter
    (isOpen_lt continuous_snd.abs continuous_const)
  set e := ((timeChange σ t₀ hσ0).trans F.page).restrOpen V hV
  have he (q : S × ℝ) : e q = F.page (q.1, t₀ - σ * q.2) := rfl
  have hes (q : S × ℝ) : q ∈ e.source ↔ (q.1, t₀ - σ * q.2) ∈ F.page.source ∧ q ∈ V := by
    change (True ∧ _) ∧ _ ↔ _
    rw [true_and]
    rfl
  have hC : range (γ i) ⊆ O := fun p hp => ⟨fun h1 => hc.le_bot ⟨hp, 0, by simp, h1.symm⟩,
    fun j hj hpj => (hd j hj).le_bot ⟨hp, hpj⟩⟩
  have hπ := Real.pi_pos
  have hσ1 : |σ| = 1 := by
    rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, hσ, one_pow]
  have hW : F.winding (f 0) = exp (2 * π / T * (t₀ * I)) := by
    have hp := mem_range_self (f := γ i) 1
    refine tendsto_nhds_unique ((F.contMDiff_winding.continuous.tendsto _).comp (hl _ hp)) ?_
    have h1 : Continuous fun s : ℝ => exp (2 * π / T * ((t₀ - σ * s : ℝ) * I)) := by fun_prop
    refine ((h1.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (-(1 / 4) : ℝ) < 0 by norm_num)] with s h2
    refine Eq.trans ?_ (F.winding_page _ ((hs (γ i 1) s (abs_lt.2 ⟨h2.1, h2.2.trans
      (by norm_num)⟩)).2 ⟨(hC hp).1, fun h3 => (h2.2.not_ge h3).elim⟩)).symm
    rw [F.height_eq_zero _ fun h3 => hc.le_bot ⟨hp, h3⟩, ofReal_zero, zero_add]
  have hlog (x : M) (hx : x ∈ e.target) :
      (e.symm x).2 = -(σ * T / (2 * π)) * (log (F.winding x / F.winding (f 0))).im := by
    have h1 := (hes _).1 (e.map_target hx)
    have h2 := F.winding_page _ h1.1
    rw [← he, e.right_inv hx] at h2
    set q := e.symm x
    have h3 : F.winding x / F.winding (f 0) =
        exp ((2 * π / T * F.height q.1 : ℝ) + (-(2 * π / T * (σ * q.2)) : ℝ) * I) := by
      rw [h2, hW, ← exp_sub]
      congr 1
      push_cast
      ring
    have h4 : |2 * π / T * (σ * q.2)| < π := by
      rw [abs_mul, abs_mul, hσ1, one_mul, abs_of_pos (by positivity)]
      have h4 := h1.2.2
      have h5 : 2 * π / T * |q.2| = π * (2 * |q.2| / T) := by ring
      rw [h5]
      refine mul_lt_of_lt_one_right hπ ((div_lt_one (by linarith)).2 (by linarith))
    have h5 := abs_lt.1 h4
    rw [h3, log_exp (by simp; linarith) (by simp; linarith)]
    simp
    field_simp
    linear_combination (-q.2) * hσ
  have ht : Tendsto (fun x => (e.symm x).2) (𝓝[e.target] f 0) (𝓝 0) := by
    have h1 : Tendsto (fun x => F.winding x / F.winding (f 0)) (𝓝 (f 0)) (𝓝 1) := by
      have h1 := (F.contMDiff_winding.continuous.tendsto (f 0)).div_const (F.winding (f 0))
      rwa [div_self (hW ▸ exp_ne_zero _)] at h1
    have h2 := (continuous_im.tendsto _).comp
      ((continuousAt_clog (by simp : (1 : ℂ) ∈ slitPlane)).tendsto.comp h1)
    rw [log_one, zero_im] at h2
    have h3 := (h2.const_mul (-(σ * T / (2 * π)))).mono_left (nhdsWithin_le_nhds (s := e.target))
    rw [mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx using (hlog x hx).symm
  have h0 : (0 : ℂ × ℝ) ∈ f.source := by
    rw [hf.source_eq]
    simp
  have hr : ∀ᶠ p in 𝓝 (0 : ℂ × ℝ), p ∈ f.source ∧
      (f p ∈ e.target → |(e.symm (f p)).2| ≤ 1 / 8) := by
    refine Eventually.and (f.open_source.mem_nhds h0) ?_
    refine (f.continuousAt h0).eventually
      (p := fun x => x ∈ e.target → |(e.symm x).2| ≤ 1 / 8) ?_
    refine eventually_nhdsWithin_iff.1 (ht.eventually (p := fun t => |t| ≤ 1 / 8) ?_)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 / 8 by norm_num)] with t ht
    exact (mem_ball_zero_iff.1 ht).le
  obtain ⟨r, hr0, hr⟩ := Metric.eventually_nhds_iff_ball.1 hr
  refine ⟨e, O, r, ⟨((isSmoothChart_timeChange hσ0).trans F.isSmoothChart_page).restrOpen hV,
    hf.isSmoothChart, fun q => ?_, hr0, fun p hp => (hr p hp).1, fun p hp hpe => ?_, ht,
    fun p hp => (hr p hp).2, fun p hp => hl p hp, hC⟩, fun q hq => ⟨((hes q).1 hq).1, rfl⟩⟩
  · rw [hes]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h2, h3, fun h4 => ((hs _ _ h3).1 h1).2 h4 i⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨(hs _ _ h2).2 ⟨h1.1, fun h4 j => ?_⟩, h1, h2⟩
      rcases eq_or_ne j i with rfl | hj
      exacts [h3 h4, h1.2 j hj]
  · set q := e.symm (f p)
    have hq := (hes q).1 (e.map_target hpe)
    set q' : S × ℝ := (q.1, t₀ - σ * q.2)
    obtain ⟨k, hk, h1⟩ := F.vector_page q' hq.1
    have hqp : F.page q' = f p := e.right_inv hpe
    set A : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page q'
    set B : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p
    have h2 : mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) e q ((0 : ℂ), (1 : ℝ)) = A (0, -(σ * 1)) := by
      rw [← mfderiv_timeChange (t₀ := t₀) hσ0 q (0, 1)]
      exact mfderiv_comp_apply (I := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))
        (I'' := 𝓡 3) (g := F.page) (f := timeChange σ t₀ hσ0) q
        ((F.isSmoothChart_page.eventually_contMDiffAt hq.1).self_of_nhds.mdifferentiableAt
          (by simp))
        (((isSmoothChart_timeChange hσ0).eventually_contMDiffAt
          (mem_univ q)).self_of_nhds.mdifferentiableAt (by simp)) (0, 1)
    have hρ := F.scale_pos
    obtain ⟨κ, hκ⟩ : ∃ κ, κ = σ / (2 * F.scale) := ⟨_, rfl⟩
    have hκ' : F.scale * κ = σ / 2 := by
      rw [hκ]
      field_simp
    have h3 : B (κ • (p.1, -2 * p.2)) = k • A (0, 1) := by
      refine (hf.mfderiv_apply p hp _).trans (Eq.trans ?_ ((congrArg (fun x : M =>
        (F.vector (F.field x) x : EuclideanSpace ℝ (Fin 3))) hqp.symm).trans h1))
      rw [hf.field_apply p hp]
      refine congrArg (fun v => F.vector v (f p)) (funext fun j => ?_)
      fin_cases j <;> simp [← hκ'] <;> ring
    refine ⟨(2 * F.scale * k)⁻¹, by positivity, h2.trans ?_⟩
    have h4 : ((0 : ℂ), -(σ * 1)) = (-σ) • ((0 : ℂ), (1 : ℝ)) := Prod.ext (by simp) (by simp)
    have h5 : A (0, 1) = k⁻¹ • B (κ • (p.1, -2 * p.2)) := by
      rw [h3, inv_smul_smul₀ hk.ne']
    change A (0, -(σ * 1)) = (2 * F.scale * k)⁻¹ • B (-p.1, 2 * p.2)
    rw [h4, map_smul, h5, ← map_smul, ← map_smul, ← map_smul, smul_smul, smul_smul]
    have h6 : -σ * k⁻¹ * κ = -(2 * F.scale * k)⁻¹ := by
      rw [hκ]
      field_simp
      linear_combination -hσ
    rw [h6]
    exact congrArg B (Prod.ext (by simp) (by simp))

/-- The angle about a zero and the area are coordinates in which the two-form is `dx dy`. -/
theorem ExactField.IsFlatZero.extDeriv_apply {F : ExactField o} {σ ρ w R : ℝ}
    {f : OpenPartialHomeomorph (ℂ × ℝ) M} (hf : F.IsFlatZero σ ρ f) (hσ : σ ^ 2 = 1) (hρ : ρ ≠ 0)
    (hw : w ≠ 0) (hR : R ≠ 0) {z : ℂ} (hz : flatPoint σ ρ w R z ∈ f.source) :
    extDeriv (𝓡 3) F.form (f (flatPoint σ ρ w R z))
      ![mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f (flatPoint σ ρ w R z)
        ((2 * π / w * I * (flatPoint σ ρ w R z).1), (0 : ℝ)),
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f (flatPoint σ ρ w R z)
        ((0 : ℂ), σ * w / (π * ρ ^ 2 * R ^ 2))] = 1 := by
  set p := flatPoint σ ρ w R z
  rw [hf.mfderiv_apply p hz, hf.mfderiv_apply p hz]
  refine (F.extDeriv_apply _ _ _).trans ?_
  rw [hf.field_apply p hz]
  have hp : p.1.re ^ 2 + p.1.im ^ 2 = R ^ 2 := by
    have h1 : ‖p.1‖ ^ 2 = R ^ 2 := by
      rw [show p.1 = R * exp (2 * π * z.re / w * I) from rfl, norm_mul, norm_exp_angle, mul_one,
        norm_real, Real.norm_eq_abs, sq_abs]
    rw [← h1, Complex.sq_norm, normSq_apply]
    ring
  have h1 : (2 * π / w * I * p.1 : ℂ).re = -(2 * π / w * p.1.im) := by
    have h1 : (2 * π / w * I * p.1 : ℂ) = ((2 * π / w : ℝ) : ℂ) * (I * p.1) := by push_cast; ring
    rw [h1, re_ofReal_mul]
    simp
  have h2 : (2 * π / w * I * p.1 : ℂ).im = 2 * π / w * p.1.re := by
    have h1 : (2 * π / w * I * p.1 : ℂ) = ((2 * π / w : ℝ) : ℂ) * (I * p.1) := by push_cast; ring
    rw [h1, im_ofReal_mul]
    simp
  rw [h1, h2, cross_apply, Matrix.vec3_dotProduct]
  simp
  have h3 : σ / 2 * p.1.re * (ρ * (2 * π / w * p.1.re) * (ρ * (σ * w / (π * ρ ^ 2 * R ^ 2)))) +
      σ / 2 * p.1.im * (ρ * (2 * π / w * p.1.im) * (ρ * (σ * w / (π * ρ ^ 2 * R ^ 2)))) =
        σ ^ 2 * (p.1.re ^ 2 + p.1.im ^ 2) / R ^ 2 := by
    field_simp
  rw [h3, hσ, hp, one_mul, div_self (pow_ne_zero 2 hR)]

/-- The times of a line through the pages form an interval. -/
theorem PlugField.isPreconnected_times (F : PlugField o ι a b c thin T L) (p : S) :
    IsPreconnected {t | (p, t) ∈ F.page.source} := by
  refine OrdConnected.isPreconnected ⟨fun t ht t' ht' x hx => ?_⟩
  simp only [F.page_source, pageDomain, mem_ofPred] at ht ht' ⊢
  exact ⟨ht.1, ⟨ht.2.1.1.trans_le hx.1, hx.2.trans_lt ht'.2.1.2⟩, fun h => ht.2.2.1 (hx.1.trans h),
    fun h => ht'.2.2.2 (h.trans hx.2)⟩

/-- The two-form of the field vanishes on the field. -/
theorem PlugField.extDeriv_page (F : PlugField o ι a b c thin T L) {q : S × ℝ}
    (hq : q ∈ F.page.source) (u : EuclideanSpace ℝ (Fin 3)) : extDeriv (𝓡 3) F.form (F.page q)
      ![mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page q ((0 : ℂ), (1 : ℝ)), u] = 0 := by
  obtain ⟨k, hk, h1⟩ := F.vector_page q hq
  set X : EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page q ((0 : ℂ), (1 : ℝ))
  set θ : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ := extDeriv (𝓡 3) F.form (F.page q)
  have h2 : θ ![k • X, u] = 0 := by
    rw [← show F.vector (F.field (F.page q)) (F.page q) = k • X from h1,
      ← F.vector_coord (F.page q) u]
    exact (F.extDeriv_apply _ _ _).trans (dot_self_cross _ _)
  have h3 : θ ![k • X, u] = k * θ ![X, u] := by
    change θ.curryLeft (k • X) ![u] = _
    rw [map_smul]
    rfl
  exact (mul_eq_zero_iff_left hk.ne').1 (h3.symm.trans h2)

/-- The two-form of the field is the same form of the surface at all times. -/
theorem PlugField.extDeriv_page_eq [IsManifold 𝓘(ℝ, ℂ) ∞ S] (F : PlugField o ι a b c thin T L)
    {p : S} {t t' : ℝ} (ht : (p, t) ∈ F.page.source) (ht' : (p, t') ∈ F.page.source) (u v : ℂ) :
    extDeriv (𝓡 3) F.form (F.page (p, t))
      ![mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page (p, t) (u, (0 : ℝ)),
        mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page (p, t) (v, (0 : ℝ))] =
    extDeriv (𝓡 3) F.form (F.page (p, t'))
      ![mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page (p, t') (u, (0 : ℝ)),
        mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page (p, t') (v, (0 : ℝ))] :=
  F.isSmoothChart_page.apply_eq F.isSmoothForm.extDeriv (extDeriv_extDeriv F.isSmoothForm)
    (fun _ hq u => F.extDeriv_page hq u) (F.isPreconnected_times p) ht ht' u v

end SeibergWitten.HeegaardPlug
