/-
Extension by zero of forms supported in one chart.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Stokes
import Mathlib.Topology.Sequences

/-!
# Extension by zero

The charts of an atlas with a partition of unity behave as those of a Hausdorff space: the points
of one chart that lie over a compact set of another form a closed set.  So a field of forms with
compact support in one chart extends by zero to a global form.

* `HodgeRiemann.ChartAtlas.isClosed_preimage_trans`: the closedness.
* `HodgeRiemann.ChartAtlas.extend`: the extension by zero.
* `HodgeRiemann.ChartAtlas.integral_extend_mul`: integrals against it are taken in the chart.
-/

open Filter
open scoped ContDiff Topology

noncomputable section

namespace HodgeRiemann

/-- Constant forms pulled back along a smooth map are smooth. -/
theorem Form.contDiffAt_pullback_fderiv {d e : ℕ} {h : (Fin d → ℂ) → (Fin e → ℂ)}
    {z : Fin d → ℂ} (hh : ContDiffAt ℝ ∞ h z) (x : Form e) :
    ContDiffAt ℝ ∞ (fun w => pullback (fderiv ℝ h w).toLinearMap x) z := by
  obtain ⟨u, rfl⟩ := (exteriorAlgEquiv e).surjective x
  induction u using CliffordAlgebra.left_induction with
  | algebraMap r =>
    simp only [AlgEquiv.commutes, AlgHom.commutes]
    exact contDiffAt_const
  | add u v hu hv =>
    simp only [map_add]
    exact hu.add hv
  | ι_mul u m hu =>
    have hm : ∀ w, pullback (fderiv ℝ h w).toLinearMap
        (exteriorAlgEquiv e (ExteriorAlgebra.ι ℝ m * u)) =
        (∑ a, m a • ∑ b, coordFun a (fderiv ℝ h w (coordVec b)) • coordForm b) *
          pullback (fderiv ℝ h w).toLinearMap (exteriorAlgEquiv e u) := fun w => by
      simp only [map_mul, exteriorAlgEquiv_ι, map_sum, map_smul, pullback_coordForm]
      rfl
    refine ContDiffAt.congr_of_eventuallyEq ?_ (Eventually.of_forall hm)
    refine contDiffAt_mul (ContDiffAt.sum fun a _ => ContDiffAt.const_smul (m a)
      (ContDiffAt.sum fun b _ => ?_)) hu
    have hb : ContDiffAt ℝ ∞ (fun w => coordFun a (fderiv ℝ h w (coordVec b))) z :=
      (LinearMap.toContinuousLinearMap (coordFun a)).contDiff.contDiffAt.comp z
        ((hh.fderiv_right (m := ∞) (by norm_cast)).clm_apply contDiffAt_const)
    exact hb.smul (contDiffAt_const (c := coordForm b))

namespace ChartAtlas

variable {ι : Type} [Fintype ι] {d : ℕ} (X : ChartAtlas ι d) {σ : ι}

/-- The points of the chart `τ` over a compact set of the chart `σ` form a closed set. -/
theorem isClosed_preimage_trans (τ σ : ι) {K : Set (Fin d → ℂ)} (hK : IsCompact K) :
    IsClosed (X.dom τ σ ∩ X.trans τ σ ⁻¹' K) := by
  refine isClosed_of_closure_subset fun z hz => ?_
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hz
  obtain ⟨w, hw, φ, hφ, hsub⟩ := hK.tendsto_subseq fun n => (hu n).2
  have hlim' : Tendsto (u ∘ φ) atTop (𝓝 z) := hlim.comp hφ.tendsto_atTop
  suffices hzdom : z ∈ X.dom τ σ by
    refine ⟨hzdom, ?_⟩
    have := tendsto_nhds_unique ((X.contDiffAt_trans hzdom).continuousAt.tendsto.comp hlim') hsub
    rwa [Set.mem_preimage, this]
  obtain ⟨υ, hυ⟩ : ∃ υ, X.bump υ τ z ≠ 0 := by
    by_contra! h
    simpa [h] using X.sum_bump τ z
  have hzυ : z ∈ X.dom τ υ := X.tsupport_bump υ τ (subset_tsupport _ hυ)
  -- the bump function of `υ` shows that the limit `w` lies in the chart `υ`
  have hwυ : w ∈ X.dom σ υ := by
    have h1 := ((X.bump_smooth υ σ).continuous.tendsto w).comp hsub
    have h2 := ((X.bump_smooth υ τ).continuous.tendsto z).comp hlim'
    have h12 : X.bump υ σ w = X.bump υ τ z := tendsto_nhds_unique h1 (h2.congr fun n => by
      simp only [Function.comp_apply, X.bump_trans υ τ σ _ (hu (φ n)).1])
    exact X.tsupport_bump υ σ (subset_tsupport _ (h12 ▸ hυ :))
  have heq : X.trans τ υ z = X.trans σ υ w := by
    refine tendsto_nhds_unique ((X.contDiffAt_trans hzυ).continuousAt.tendsto.comp hlim')
      (Tendsto.congr' ?_ ((X.contDiffAt_trans hwυ).continuousAt.tendsto.comp hsub))
    filter_upwards [hlim'.eventually_mem ((X.isOpen_dom τ υ).mem_nhds hzυ)] with n hn
    exact (X.cocycle τ σ υ _ (hu (φ n)).1 hn).2
  have hp : X.trans σ υ w ∈ X.dom υ σ := X.mapsTo σ υ hwυ
  have hp' : X.trans σ υ w ∈ X.dom υ τ := heq ▸ X.mapsTo τ υ hzυ
  have h := (X.cocycle υ τ σ _ hp' hp).1
  rwa [← heq, X.inverse τ υ z hzυ] at h

open Classical in
/-- A field of forms of the chart `σ` extended by zero. -/
def extend (σ : ι) (u : (Fin d → ℂ) → Form d) : ι → (Fin d → ℂ) → Form d :=
  fun τ => (X.dom τ σ).piecewise (Form.pullField (X.trans τ σ) u) 0

variable {u v : (Fin d → ℂ) → Form d}

theorem extend_of_mem {τ : ι} {z : Fin d → ℂ} (hz : z ∈ X.dom τ σ) :
    X.extend σ u τ z = Form.pullField (X.trans τ σ) u z :=
  by classical exact Set.piecewise_eq_of_mem _ _ _ hz

theorem extend_of_notMem {τ : ι} {z : Fin d → ℂ} (hz : z ∉ X.dom τ σ) :
    X.extend σ u τ z = 0 :=
  by classical exact Set.piecewise_eq_of_notMem _ _ _ hz

theorem extend_self (σ : ι) (u : (Fin d → ℂ) → Form d) : X.extend σ u σ = u := by
  funext z
  have h : X.trans σ σ = id := funext (X.trans_self σ)
  rw [X.extend_of_mem (X.dom_self σ ▸ Set.mem_univ z), h, Form.pullField, fderiv_id,
    ContinuousLinearMap.coe_id, Form.pullback_id]
  rfl

theorem mem_of_extend_ne_zero {τ : ι} {z : Fin d → ℂ} (h : X.extend σ u τ z ≠ 0) :
    z ∈ X.dom τ σ ∧ X.trans τ σ z ∈ tsupport u := by
  have hz : z ∈ X.dom τ σ := by_contra fun hz => h (X.extend_of_notMem hz)
  refine ⟨hz, subset_tsupport _ fun h0 => h ?_⟩
  rw [X.extend_of_mem hz, Form.pullField, h0, map_zero]

/-- Near a point of the chart the extension is zero or the pullback. -/
theorem extend_eventuallyEq (hc : HasCompactSupport u) (τ : ι) (z : Fin d → ℂ) :
    (z ∈ X.dom τ σ ∧ X.extend σ u τ =ᶠ[𝓝 z] Form.pullField (X.trans τ σ) u) ∨
      X.extend σ u τ =ᶠ[𝓝 z] 0 := by
  by_cases hz : z ∈ X.dom τ σ
  · exact .inl ⟨hz, eventually_of_mem ((X.isOpen_dom τ σ).mem_nhds hz) fun _ => X.extend_of_mem⟩
  · refine .inr (eventually_of_mem
      ((X.isClosed_preimage_trans τ σ hc).isOpen_compl.mem_nhds fun h => hz h.1) fun w hw => ?_)
    by_contra h
    exact hw (X.mem_of_extend_ne_zero h)

theorem extend_mem_gr {k : ℕ} (hu : ∀ z, u z ∈ Form.gr d k) : X.extend σ u ∈ gr k := fun τ z => by
  by_cases hz : z ∈ X.dom τ σ
  · exact X.extend_of_mem hz ▸ Form.pullback_mem_gr _ (hu _)
  · exact X.extend_of_notMem hz ▸ zero_mem _

theorem extend_add : X.extend σ (u + v) = X.extend σ u + X.extend σ v := by
  funext τ z
  by_cases hz : z ∈ X.dom τ σ
  · simp only [Pi.add_apply, X.extend_of_mem hz, Form.pullField, map_add]
  · simp only [Pi.add_apply, X.extend_of_notMem hz, add_zero]

theorem extend_smul (r : ℝ) : X.extend σ (r • u) = r • X.extend σ u := by
  funext τ z
  by_cases hz : z ∈ X.dom τ σ
  · simp only [Pi.smul_apply, X.extend_of_mem hz, Form.pullField, map_smul]
  · simp only [Pi.smul_apply, X.extend_of_notMem hz, smul_zero]

theorem contDiffAt_pullField_trans {τ : ι} {z : Fin d → ℂ} (hz : z ∈ X.dom τ σ)
    (hu : ContDiff ℝ ∞ u) : ContDiffAt ℝ ∞ (Form.pullField (X.trans τ σ) u) z := by
  have hexp : Form.pullField (X.trans τ σ) u = fun w => ∑ s,
      u (X.trans τ σ w) s • Form.pullback (fderiv ℝ (X.trans τ σ) w).toLinearMap
        (Form.monomial s) := funext fun w => by
    conv_lhs => rw [Form.pullField, ← Form.sum_smul_monomial (u (X.trans τ σ w))]
    simp only [map_sum, map_smul]
  rw [hexp]
  exact ContDiffAt.sum fun s _ => ((Form.coeffCLM s).contDiff.contDiffAt.comp z
    (hu.contDiffAt.comp z (X.contDiffAt_trans hz))).smul
      (Form.contDiffAt_pullback_fderiv (X.contDiffAt_trans hz) (Form.monomial s))

/-- The extension by zero is global. -/
theorem isGlobal_extend (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    X.IsGlobal (X.extend σ u) := by
  refine ⟨fun τ => contDiff_iff_contDiffAt.2 fun z => ?_, fun τ υ z hz => ?_⟩
  · rcases X.extend_eventuallyEq hc τ z with ⟨hz, h⟩ | h
    · exact (X.contDiffAt_pullField_trans hz hu).congr_of_eventuallyEq h
    · exact contDiffAt_const.congr_of_eventuallyEq h
  · by_cases hzσ : z ∈ X.dom τ σ
    · obtain ⟨hυσ, htr⟩ := X.cocycle τ υ σ z hz hzσ
      have hD : fderiv ℝ (X.trans τ σ) z =
          (fderiv ℝ (X.trans υ σ) (X.trans τ υ z)).comp (fderiv ℝ (X.trans τ υ) z) := by
        have h : X.trans τ σ =ᶠ[𝓝 z] X.trans υ σ ∘ X.trans τ υ :=
          eventually_of_mem (inter_mem ((X.isOpen_dom τ υ).mem_nhds hz)
            ((X.isOpen_dom τ σ).mem_nhds hzσ)) fun w hw => (X.cocycle τ υ σ w hw.1 hw.2).2.symm
        rw [h.fderiv_eq, fderiv_comp z ((X.contDiffAt_trans hυσ).differentiableAt (by simp))
          ((X.contDiffAt_trans hz).differentiableAt (by simp))]
      rw [X.extend_of_mem hzσ, X.extend_of_mem hυσ, Form.pullField, Form.pullField, htr, hD,
        ← AlgHom.comp_apply, ← Form.pullback_comp]
      rfl
    · rw [X.extend_of_notMem hzσ]
      have hn : X.trans τ υ z ∉ X.dom υ σ := fun hn => hzσ <| by
        have := (X.cocycle υ τ σ _ (X.mapsTo τ υ hz) hn).1
        rwa [X.inverse τ υ z hz] at this
      rw [X.extend_of_notMem hn, map_zero]

/-- Integrals against the extension are taken in the chart. -/
theorem integral_extend_mul (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    {g : ι → (Fin d → ℂ) → Form d} (hg : X.IsGlobal g) :
    X.integral (X.extend σ u * g) = ∫ z, Form.top d (u z * g σ z) := by
  rw [X.integral_eq_of_support (X.globalForms.mul_mem (X.isGlobal_extend hu hc) hg) σ hc
    fun τ z h => X.mem_of_extend_ne_zero fun h0 => h (by simp [h0])]
  simp only [Pi.mul_apply, X.extend_self]

end ChartAtlas

end HodgeRiemann
