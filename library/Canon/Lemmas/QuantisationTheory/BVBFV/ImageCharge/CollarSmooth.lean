/-
Smooth forms of a piece read in collar coordinates.
-/
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.CollarForm
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.TwoSides

/-!
# Smooth forms in collar coordinates

A smooth form of a piece, cut off in collar coordinates, extends smoothly across height zero.  So
it has every positive order with all its derivatives, and on tangential vectors it tends to the
cut-off pull-back to the seam.

## Main results

* `QuantisationTheory.BVBFV.exists_contDiff_collarForm`: the extension.
* `QuantisationTheory.BVBFV.collarForm_smooth_seam`: regularity and limit.
-/

open Module Set Filter Function
open QuantisationTheory.BVBFV.CrossPropagator QuantisationTheory.BVBFV.SeamRegularisation
open scoped Manifold ContDiff Topology
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n q : ℕ} {Q : PolarisedManifold n} {x₀ : Q.M} {Φ : PointVector n → PointVector n}
  {O : Set (PointVector n)} {κ : PointVector n → ℝ}
  {χ : (x : Q.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}

/-- **The cut-off form extends smoothly.** -/
theorem exists_contDiff_collarForm (hχ : Manifold.IsSmoothForm (𝓡∂ (n + 1)) χ) (hO : IsOpen O)
    (hΦ : ContDiffOn ℝ ∞ Φ O)
    (hmem : ∀ u ∈ O, 0 ≤ u 0 → Φ u ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target)
    (hκ : ContDiff ℝ ∞ κ) (hκO : tsupport κ ⊆ O) :
    ∃ H : SeamVector n × (Unit → ℝ) → (SeamVector n × (Unit → ℝ)) [⋀^Fin q]→L[ℝ] ℝ,
      ContDiff ℝ ∞ H ∧ ∀ z, 0 ≤ z.2 () → H z = collarForm κ x₀ Φ χ z := by
  set C : Set (PointVector n) := {u | 0 ≤ u 0}
  have hC : IsClosed C :=
    isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous
  set g : PointVector n → PointVector n [⋀^Fin q]→L[ℝ] ℝ := fun u =>
    κ u • (show PointVector n [⋀^Fin q]→L[ℝ] ℝ from
      χ ((extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ u))).compContinuousLinearMap (collarTangent x₀ Φ u)
  have hgO : ContDiffOn ℝ ∞ g (O ∩ C) := by
    refine hκ.contDiffOn.smul ?_
    exact (Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
      (((hχ x₀).comp (hΦ.mono inter_subset_left) fun u hu => hmem u hu.1 hu.2).prodMk
        ((hΦ.fderiv_of_isOpen hO le_rfl).mono inter_subset_left)))
  obtain ⟨G, hG, hGeq⟩ := SeeleyExtension.exists_contMDiff_eqOn_of_local
    (I := 𝓘(ℝ, PointVector n)) hC (f := g) fun u _ => by
      by_cases hu : u ∈ O
      · obtain ⟨f, U, hU, huU, hf, hfeq⟩ :=
          SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds
            (EuclideanSpace.proj (0 : Fin (n + 1)) : PointVector n →L[ℝ] ℝ)
            (e := EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) (by simp) (a := 0)
            (f := g) (U := O) hgO (hO.mem_nhds hu)
        exact ⟨U, hU.mem_nhds huU, f, hf.contMDiffOn, fun y hy => hfeq y hy.1 hy.2⟩
      · exact ⟨(tsupport κ)ᶜ, (isClosed_tsupport κ).isOpen_compl.mem_nhds fun h => hu (hκO h),
          fun _ => 0, contMDiffOn_const, fun y hy => by
            simp [g, image_eq_zero_of_notMem_tsupport hy.1]⟩
  refine ⟨fun z => (G (collarPointMap z)).compContinuousLinearMap collarPointMap,
    (ContinuousAlternatingMap.compContinuousLinearMapCLM collarPointMap :
      (PointVector n [⋀^Fin q]→L[ℝ] ℝ) →L[ℝ]
        (SeamVector n × (Unit → ℝ)) [⋀^Fin q]→L[ℝ] ℝ).contDiff.comp
      ((contMDiff_iff_contDiff.1 hG).comp collarPointMap.contDiff), fun z hz => ?_⟩
  beta_reduce
  rw [hGeq (show collarPointMap z ∈ C by simpa [C] using hz)]
  exact ContinuousAlternatingMap.ext fun v => rfl

variable {S : Type} [TopologicalSpace S] [ChartedSpace (SeamVector n) S]
  [IsManifold (𝓡 n) ∞ S] {j : S → Q.M} {s₀ : S}

/-- **A smooth form at the seam**: regularity and limit. -/
theorem collarForm_smooth_seam (hχ : Manifold.IsSmoothForm (𝓡∂ (n + 1)) χ)
    (hj : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ j) (hO : IsOpen O) (hΦ : ContDiffOn ℝ ∞ Φ O)
    (hmem : ∀ u ∈ O, 0 ≤ u 0 → Φ u ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target)
    (hseam : ∀ a, seamInclusion a ∈ O → a ∈ (extChartAt (𝓡 n) s₀).target ∧
      (extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ (seamInclusion a)) =
        j ((extChartAt (𝓡 n) s₀).symm a))
    (hκ : ContDiff ℝ ∞ κ) (hκO : tsupport κ ⊆ O) :
    ContDiffOn ℝ ∞ (collarForm κ x₀ Φ χ) (univ ×ˢ univ.pi fun _ => Ioi 0) ∧
      (∀ {δ : ℝ} {m : ℕ}, 0 < δ → ∀ v, HasOrder univ m (fun _ => δ) fun z =>
        collarForm κ x₀ Φ χ z v) ∧
      ∀ v : Fin q → SeamVector n,
        (∀ {δ : ℝ} {m : ℕ}, 0 < δ → HasOrder univ m (fun _ => δ)
          (heightDeriv fun z => collarForm κ x₀ Φ χ z fun i => (v i, 0))) ∧
        ∀ a, Tendsto (fun t => collarForm κ x₀ Φ χ (a, fun _ => t) fun i => (v i, 0)) (𝓝[>] 0)
          (𝓝 (κ (seamInclusion a) *
            Manifold.formInChartB (𝓡 n) s₀ (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) j χ) a v)) := by
  obtain ⟨H, hH, heq⟩ := exists_contDiff_collarForm hχ hO hΦ hmem hκ hκO
  set Z : Set (SeamVector n × (Unit → ℝ)) := univ ×ˢ univ.pi fun _ => Ioi 0
  have hZ : IsOpen Z := isOpen_univ.prod (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi)
  have hEq : EqOn H (collarForm κ x₀ Φ χ) Z := fun z hz => heq z (le_of_lt (hz.2 () (mem_univ _)))
  have hHv : ∀ v, ContDiff ℝ ∞ fun z => H z v := fun v =>
    (ContinuousAlternatingMap.apply ℝ _ ℝ v).contDiff.comp hH
  refine ⟨hH.contDiffOn.congr fun z hz => (hEq hz).symm, fun hδ v =>
    (hasOrder_of_contDiff (fun _ => hδ.le) (hHv v)).congr isOpen_univ fun z hz => by
      beta_reduce; rw [hEq hz], fun v => ⟨fun hδ => ?_, fun a => ?_⟩⟩
  · refine (hasOrder_of_contDiff (fun _ => hδ.le) (((hHv fun i => (v i, 0)).fderiv_right
      le_rfl).clm_apply (contDiff_const (c := ((0 : SeamVector n), Pi.single () (1 : ℝ)))))).congr
        isOpen_univ fun z hz => ?_
    have hev : (fun z => H z fun i => (v i, 0)) =ᶠ[𝓝 z]
        fun z => collarForm κ x₀ Φ χ z fun i => (v i, 0) :=
      eventually_of_mem (hZ.mem_nhds hz) fun y hy => by beta_reduce; rw [hEq hy]
    simp only [heightDeriv, hev.fderiv_eq]
  · have hlim : Tendsto (fun t : ℝ => H (a, fun _ => t) fun i => (v i, 0)) (𝓝[>] 0)
        (𝓝 (collarForm κ x₀ Φ χ (a, fun _ => 0) fun i => (v i, 0))) := by
      rw [← heq (a, fun _ => 0) le_rfl]
      exact (((hHv fun i => (v i, 0)).continuous.comp
        (show Continuous fun t : ℝ => (a, fun _ : Unit => t) by fun_prop)).tendsto 0).mono_left
          nhdsWithin_le_nhds
    refine (Eq.subst (motive := fun x => Tendsto _ (𝓝[>] (0 : ℝ)) (𝓝 x)) ?_ hlim).congr'
      (eventually_mem_nhdsWithin.mono fun t (ht : t ∈ Ioi (0 : ℝ)) => by
        beta_reduce; rw [heq (a, fun _ => t) ht.le])
    rw [collarForm, ContinuousAlternatingMap.smul_apply, smul_eq_mul, collarPointMap_apply,
      show polarPoint (0 : ℝ) a = seamInclusion a by simp [polarPoint]]
    by_cases ha : seamInclusion a ∈ tsupport κ
    swap
    · simp [image_eq_zero_of_notMem_tsupport ha]
    refine congrArg (κ (seamInclusion a) * ·) ?_
    obtain ⟨hat, hsymm⟩ := hseam a (hκO ha)
    set e₀ := extChartAt (𝓡 n) s₀
    set e := extChartAt (𝓡∂ (n + 1)) x₀
    have hut : Φ (seamInclusion a) ∈ e.target :=
      hmem _ (hκO ha) (le_of_eq (seamInclusion_zero a).symm)
    have hev : e ∘ j ∘ e₀.symm =ᶠ[𝓝 a] fun b => Φ (seamInclusion b) := by
      filter_upwards [(hO.preimage seamInclusion.continuous).mem_nhds (hκO ha)] with b hb
      rw [comp_apply, comp_apply, ← (hseam b hb).2,
        e.right_inv (hmem _ hb (le_of_eq (seamInclusion_zero b).symm))]
    rw [formInChartB_pullback_apply_eq (I' := 𝓡∂ (n + 1)) (y₀ := x₀) hat
        (show j (e₀.symm a) ∈ e.source by rw [← hsymm]; exact e.map_target hut)
        (hj.mdifferentiableAt (by simp)) χ,
      ModelWithCorners.range_eq_univ, fderivWithin_univ, hev.fderiv_eq, hev.self_of_nhds,
      show fderiv ℝ (fun b => Φ (seamInclusion b)) a =
        (fderiv ℝ Φ (seamInclusion a)).comp seamInclusion from
      (((hΦ.contDiffAt (hO.mem_nhds (hκO ha))).differentiableAt (by simp)).hasFDerivAt.comp a
        seamInclusion.hasFDerivAt).fderiv]
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Manifold.formInChartB,
      collarTangent]
    refine congrArg (χ (e.symm (Φ (seamInclusion a)))) (funext fun i => ?_)
    simp [polarPoint]
    rfl

end QuantisationTheory.BVBFV

end
