/-
Jets of a family in the chart around a point and in a chart around another one.
-/
import Canon.Lemmas.SurfaceKnot.Coordinates
import Canon.Lemmas.SurfaceKnot.Perturb.Jets

/-!
# Jets in two charts

The differential data that general position refers to are taken in the chart around each point.
They are determined by the jet in the chart around any other point: the first derivative up to a
bijection of the plane, the second up to the same bijection and the image of the first.

* `SurfaceKnot.Family.exists_jet_eq`: the comparison.
* `SurfaceKnot.Family.injective_fderiv_chartMap`: a family is immersive in every chart.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

-- the space of jets is a product of spaces of iterated linear maps
set_option maxSynthPendingDepth 3

namespace SurfaceKnot

variable {M : Type*} [TopologicalSpace M] {A : Atlas M}

namespace Atlas

variable (A)

/-- The change from the chart around `b` to that around `a`, near `b`. -/
theorem exists_change {a b : M} (hb : b ∈ (A.chart a).source) :
    ∃ φ : E2 → E2, ContDiffAt ℝ ∞ φ (A.chart b b) ∧ φ (A.chart b b) = A.chart a b ∧
      Function.Bijective (fderiv ℝ φ (A.chart b b)) ∧
      ∀ᶠ x in 𝓝 (A.chart b b), (A.chart b).symm x = (A.chart a).symm (φ x) := by
  have hmem : A.chart b b ∈ (A.chart b).target ∩ (A.chart b).symm ⁻¹' (A.chart a).source :=
    ⟨(A.chart b).map_source (A.mem_source b),
      show (A.chart b).symm (A.chart b b) ∈ _ by
        rw [(A.chart b).left_inv (A.mem_source b)]; exact hb⟩
  have hopen : IsOpen ((A.chart b).target ∩ (A.chart b).symm ⁻¹' (A.chart a).source) :=
    (A.chart b).isOpen_inter_preimage_symm (A.chart a).open_source
  refine ⟨A.chart a ∘ (A.chart b).symm, (A.smooth_change b a).contDiffAt (hopen.mem_nhds hmem),
    by simp [(A.chart b).left_inv (A.mem_source b)], ?_, ?_⟩
  · set T := fderiv ℝ (A.chart a ∘ (A.chart b).symm) (A.chart b b) with hT
    have h := (A.det_change_pos b a _ hmem).ne'
    have hinj : Function.Injective T := fun u v huv => by
      by_contra hne
      refine h (LinearMap.det_eq_zero_iff_ker_ne_bot.2 fun hker => hne ?_)
      exact LinearMap.ker_eq_bot.1 hker huv
    exact ⟨hinj, LinearMap.injective_iff_surjective.1
      (show Function.Injective T.toLinearMap from hinj)⟩
  · filter_upwards [hopen.mem_nhds hmem] with x hx
    exact ((A.chart a).left_inv hx.2).symm

end Atlas

namespace Family

variable (e : Family A)

/-- **Jets in two charts.**  At a point `b` of the chart around `a`, the data of general position
are given by the jet of the projection in that chart. -/
theorem exists_jet_eq {a b : M} (hb : b ∈ (A.chart a).source) (t : ℝ) :
    ∃ T : E2 →L[ℝ] E2, Function.Bijective T ∧
      e.shadow t b = (jet2 (e.chartShadow a) (t, A.chart a b)).1 ∧
      (∀ w, e.shadowDeriv t b w = jetDir (T w) (jet2 (e.chartShadow a) (t, A.chart a b))) ∧
      e.shadowVelocity t b = jetVel (jet2 (e.chartShadow a) (t, A.chart a b)) ∧
      ∀ w, ∃ u, e.shadowSecond t b w = jetSec (T w) (jet2 (e.chartShadow a) (t, A.chart a b)) +
        jetDir u (jet2 (e.chartShadow a) (t, A.chart a b)) := by
  obtain ⟨φ, hφ, hφ₀, hT, hev⟩ := A.exists_change hb
  set x₀ := A.chart b b
  set G := e.chartShadow a
  set F : E2 → E3 := fun x => G (t, x)
  have htgt : φ x₀ ∈ (A.chart a).target := hφ₀ ▸ (A.chart a).map_source hb
  have hG : ∀ {x}, x ∈ (A.chart a).target → ContDiffAt ℝ 2 G (t, x) := fun hx =>
    (e.contDiffAt_chartShadow (p := (t, _)) hx).of_le (WithTop.coe_le_coe.2 le_top)
  have hφ2 : ContDiffAt ℝ 2 φ x₀ := hφ.of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨φ1, φ2⟩ := GenericProjection.eventually_differentiableAt hφ2
  have hF : ∀ {x}, x ∈ (A.chart a).target →
      HasFDerivAt F ((fderiv ℝ G (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E2)) x := fun {x} hx =>
    ((hG hx).differentiableAt (by norm_num)).hasFDerivAt.comp x
      ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  have heq : e.shadow t ∘ (A.chart b).symm =ᶠ[𝓝 x₀] F ∘ φ := by
    filter_upwards [hev] with x hx
    simp [F, G, chartShadow, chartMap, shadow, hx]
  have hd : fderiv ℝ (e.shadow t ∘ (A.chart b).symm) =ᶠ[𝓝 x₀] fun x =>
      ((fderiv ℝ G (t, φ x)).comp (ContinuousLinearMap.inr ℝ ℝ E2)).comp (fderiv ℝ φ x) := by
    have h1 : ∀ᶠ x in 𝓝 x₀, φ x ∈ (A.chart a).target :=
      hφ.continuousAt.eventually ((A.chart a).open_target.mem_nhds htgt)
    filter_upwards [heq.fderiv (𝕜 := ℝ), h1, φ1] with x hx hx1 hx2
    rw [hx]
    exact ((hF hx1).comp x hx2.hasFDerivAt).fderiv
  refine ⟨fderiv ℝ φ x₀, hT, ?_, fun w => ?_, ?_, fun w => ?_⟩
  · simp [jet2, G, chartShadow, chartMap, shadow, (A.chart a).left_inv hb]
  · rw [shadowDeriv, hd.eq_of_nhds, hφ₀]
    rfl
  · exact e.shadowVelocity_eq t hb
  · refine ⟨fderiv ℝ (fderiv ℝ φ) x₀ w w, ?_⟩
    obtain ⟨-, hG2⟩ := GenericProjection.eventually_differentiableAt (hG htgt)
    set R : (ℝ × E2 →L[ℝ] E3) →L[ℝ] E2 →L[ℝ] E3 :=
      (ContinuousLinearMap.compL ℝ E2 (ℝ × E2) E3).flip (ContinuousLinearMap.inr ℝ ℝ E2) with hR
    have hl : HasFDerivAt (𝕜 := ℝ)
        (fun x => (fderiv ℝ G (t, φ x)).comp (ContinuousLinearMap.inr ℝ ℝ E2))
        (R.comp ((fderiv ℝ (fderiv ℝ G) (t, φ x₀)).comp
          ((0 : E2 →L[ℝ] ℝ).prod (fderiv ℝ φ x₀)))) x₀ :=
      R.hasFDerivAt.comp x₀ (hG2.hasFDerivAt.comp x₀
        ((hasFDerivAt_const t x₀).prodMk φ1.self_of_nhds.hasFDerivAt))
    rw [shadowSecond, iteratedFDeriv_two_apply, hd.fderiv_eq,
      fderiv_clm_comp hl.differentiableAt φ2, hl.fderiv]
    simp only [hR, jet2, hφ₀, jetSec_apply, jetDir_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.inr_apply, zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact add_comm _ _

/-- A family is immersive in every chart. -/
theorem injective_fderiv_chartMap {a : M} {p : ℝ × E2} (hp : p.2 ∈ (A.chart a).target) (w : E2)
    (hw : fderiv ℝ (e.chartMap a) p (0, w) = 0) : w = 0 := by
  obtain ⟨t, x⟩ := p
  set b := (A.chart a).symm x with hbdef
  have hb : b ∈ (A.chart a).source := (A.chart a).map_target hp
  obtain ⟨φ, hφ, hφ₀, hT, hev⟩ := A.exists_change hb
  rw [(A.chart a).right_inv hp] at hφ₀
  replace hφ₀ : φ (A.chart b b) = x := hφ₀
  have hF : HasFDerivAt (fun y => e.chartMap a (t, y))
      ((fderiv ℝ (e.chartMap a) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E2)) x :=
    ((e.contDiffAt_chartMap (p := (t, x)) hp).differentiableAt (by simp)).hasFDerivAt.comp x
      ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  have heq : e.toFun t ∘ (A.chart b).symm =ᶠ[𝓝 (A.chart b b)]
      (fun y => e.chartMap a (t, y)) ∘ φ := by
    filter_upwards [hev] with y hy
    simp [chartMap, hy]
  have hd : fderiv ℝ (e.toFun t ∘ (A.chart b).symm) (A.chart b b) =
      ((fderiv ℝ (e.chartMap a) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E2)).comp
        (fderiv ℝ φ (A.chart b b)) := by
    rw [heq.fderiv_eq]
    rw [← hφ₀] at hF ⊢
    exact (hF.comp _ (hφ.differentiableAt (by simp)).hasFDerivAt).fderiv
  obtain ⟨u, rfl⟩ := hT.2 w
  set D := fderiv ℝ (e.toFun t ∘ (A.chart b).symm) (A.chart b b) with hD
  have h0 : D u = 0 := by rw [hd]; simpa using hw
  have hsum : u 0 • A.tangent (e.toFun t) b 0 + u 1 • A.tangent (e.toFun t) b 1 = 0 := by
    simp only [Atlas.tangent, ← hD, ← map_smul, ← map_add, ← E2.eq_sum_single]
    exact h0
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1
    (show LinearIndependent ℝ ![A.tangent (e.toFun t) b 0, A.tangent (e.toFun t) b 1] by
      convert e.immersion t b using 1; funext i; fin_cases i <;> rfl) _ _ hsum
  have : u = 0 := by ext i; fin_cases i <;> simpa
  rw [this, map_zero]

end Family

end SurfaceKnot
