/-
Continuously differentiable closed transversals are topological closed transversals.
-/
import Canon.Lemmas.Topology.Pseudogroup.Transversal
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Continuously differentiable transversals

* `Topology.Pseudogroup.IsC1ClosedTransversal.isClosedTransversal`: for a foliation of
  codimension one, a curve whose velocity is nowhere tangent to the leaves crosses the plaques of
  every chart monotonically.
-/

namespace Topology.Pseudogroup

open Set Filter Bundle
open scoped _root_.Manifold _root_.Topology ContDiff

variable {n : ℕ} {M : Type*} [TopologicalSpace M] {V H : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [TopologicalSpace H] {I : ModelWithCorners ℝ V H} [ChartedSpace H M]
  [IsManifold I 1 M]

/-- For a foliation of codimension one, a continuously differentiable closed transversal is a
closed transversal: near each parameter it meets each plaque of a chart only once. -/
theorem IsC1ClosedTransversal.isClosedTransversal {F : CodimensionFoliation n 1 M} {γ : ℝ → M}
    (hγ : IsC1ClosedTransversal I F γ) : IsClosedTransversal F γ := by
  obtain ⟨hfield, hC1, hper, hv⟩ := hγ
  refine ⟨hC1.continuous, hper, fun t ψ hψ htψ => ?_⟩
  obtain ⟨φ, hφ, ht, hL⟩ := hfield (γ t)
  refine transverseAt_of_chart hC1.continuous.continuousAt hφ ht ?_ ψ hψ htψ
  set e := extChartAt I (γ t) with he
  set q₀ := φ (γ t) with hq₀
  -- the derivative along the plaques, read in the chart of the manifold at `γ t`
  let P : EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin (n - 1)) → M := fun q u => φ.symm (u, q.2)
  let D : EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] V := fun q => fderiv ℝ (e ∘ P q) q.1
  set W := φ.target ∩ φ.symm ⁻¹' e.source with hW
  have hWo : IsOpen W := φ.isOpen_inter_preimage_symm (isOpen_extChartAt_source (γ t))
  have hWq : q₀ ∈ W := ⟨φ.map_source ht, show φ.symm (φ (γ t)) ∈ e.source by
    rw [φ.left_inv ht]; exact mem_extChartAt_source (γ t)⟩
  have hE : ∀ x ∈ e.source, MDifferentiableAt I 𝓘(ℝ, V) e x := fun x hx =>
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I])
  have hP : ∀ q ∈ W, DifferentiableAt ℝ (e ∘ P q) q.1 := fun q hq =>
    ((hE _ hq.2).comp q.1 (hL.1 q hq.1).1).differentiableAt
  have hDv : ∀ v, ContinuousOn (fun q => D q v) W := by
    intro v
    have hT : ContinuousOn (tangentMap I 𝓘(ℝ, V) e) (TotalSpace.proj ⁻¹' e.source) := by
      refine ((contMDiffOn_extChartAt (n := 1) (I := I) (x := γ t)).continuousOn_tangentMapWithin
        le_rfl (chartAt H (γ t)).open_source.uniqueMDiffOn).mono ?_ |>.congr fun p hp => ?_
      · rw [he, extChartAt_source]
      · refine (tangentMapWithin_eq_tangentMap ?_ (hE _ hp)).symm
        exact (chartAt H (γ t)).open_source.uniqueMDiffOn p.1
          (by rwa [← extChartAt_source I])
    have hS : ContinuousOn (fun q => tangentMap 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - 1))) I (P q)
        ⟨q.1, v⟩) W :=
      hL.2.comp (continuous_id.prodMk continuous_const).continuousOn fun q hq =>
        ⟨hq.1, mem_univ _⟩
    have hsnd : Continuous fun p : TangentBundle 𝓘(ℝ, V) V => (p.2 : V) :=
      continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).continuous
    refine (hsnd.comp_continuousOn (hT.comp hS fun q hq => hq.2)).congr fun q hq => ?_
    show fderiv ℝ (e ∘ P q) q.1 v = _
    rw [← mfderiv_eq_fderiv, mfderiv_comp q.1 (hE _ hq.2) (hL.1 q hq.1).1]
    rfl
  have hD : ContinuousOn D W := continuousOn_clm_apply.2 hDv
  -- the velocity, read in the same chart
  set c := e ∘ γ with hc
  have hcd : ContDiffAt ℝ 1 c t :=
    ((contMDiffAt_extChartAt (n := 1)).comp t hC1.contMDiffAt).contDiffAt
  set w := deriv c t with hw
  have hstrict : HasStrictDerivAt c w t := hcd.hasStrictDerivAt one_ne_zero
  have hPq : P q₀ q₀.1 = γ t := φ.left_inv ht
  have hcomp : ∀ v, D q₀ v = mfderiv I 𝓘(ℝ, V) e (γ t)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - 1))) I (P q₀) q₀.1 v) := fun v => by
    show fderiv ℝ (e ∘ P q₀) q₀.1 v = _
    rw [← mfderiv_eq_fderiv, mfderiv_comp q₀.1 (hE _ hWq.2) (hL.1 q₀ hWq.1).1]
    rw [← hPq]
    rfl
  have hwc : w = mfderiv I 𝓘(ℝ, V) e (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) := by
    rw [hw, hc, ← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv,
      mfderiv_comp t (hE _ (mem_extChartAt_source _)) (hC1.mdifferentiableAt one_ne_zero)]
    rfl
  have hinjE : Function.Injective (mfderiv I 𝓘(ℝ, V) e (γ t)) :=
    (isInvertible_mfderiv_extChartAt (mem_extChartAt_source (γ t))).injective
  -- velocity and tangent plane are independent
  let L : ℝ × EuclideanSpace ℝ (Fin (n - 1)) →ₗ[ℝ] V :=
    (LinearMap.toSpanSingleton ℝ V w).coprod (D q₀).toLinearMap
  have hinj : LinearMap.ker L = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun ⟨k, du⟩ h => ?_
    change k • w + D q₀ du = 0 at h
    by_cases hk : k = 0
    · subst hk
      rw [zero_smul, zero_add, hcomp] at h
      have h1 := hinjE (h.trans (map_zero _).symm)
      have h2 := (hL.1 q₀ hWq.1).2 (h1.trans (map_zero _).symm)
      exact Prod.ext rfl h2
    · refine absurd ⟨-(k⁻¹ • du), ?_⟩ (hv t φ hφ hL ht)
      apply hinjE
      refine ((hcomp _).symm.trans ?_).trans hwc
      rw [map_neg, map_smul, neg_eq_iff_eq_neg, inv_smul_eq_iff₀ hk, smul_neg]
      exact eq_neg_of_add_eq_zero_right h
  obtain ⟨K, hK, hanti⟩ := L.exists_antilipschitzWith hinj
  have hK' : (0 : ℝ) < K := NNReal.coe_pos.2 hK
  set η : ℝ := 1 / (4 * K) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (hWo.mem_nhds hWq)
    ((hD.continuousAt (hWo.mem_nhds hWq)).preimage_mem_nhds (Metric.ball_mem_nhds _ hη0)))
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.1
    (((hC1.continuous.continuousAt (x := t)).eventually (φ.open_source.mem_nhds ht)).and
      (((φ.continuousAt ht).comp hC1.continuous.continuousAt).eventually
        (Metric.ball_mem_nhds _ hr)))
  obtain ⟨S, hS, hSb⟩ : ∃ S ∈ 𝓝 t, ∀ a ∈ S, ∀ b ∈ S, ‖c b - c a - (b - a) • w‖ ≤ η * |b - a| := by
    have h := (hstrict.hasStrictFDerivAt.isLittleO.def hη0)
    rw [nhds_prod_eq] at h
    obtain ⟨A, hA, B, hB, hAB⟩ := Filter.eventually_prod_iff.1 h
    refine ⟨{a | A a ∧ B a}, hA.and hB, fun a ha b hb => ?_⟩
    simpa [Real.norm_eq_abs] using hAB hb.1 ha.2
  obtain ⟨δ', hδ', hS⟩ := Metric.mem_nhds_iff.1 hS
  set d := min δ δ'
  have hmem : ∀ a ∈ Ioo (t - d) (t + d),
      γ a ∈ φ.source ∧ φ (γ a) ∈ Metric.ball q₀ r ∧ a ∈ S := fun a ha => by
    have h1 : dist a t < d := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ha.1, ha.2]
    exact ⟨(hnear (h1.trans_le (min_le_left _ _))).1, (hnear (h1.trans_le (min_le_left _ _))).2,
      hS (h1.trans_le (min_le_right _ _))⟩
  have hd : 0 < d := lt_min hδ hδ'
  refine ⟨d, hd, ?_⟩
  refine ContinuousOn.strictMonoOn_of_injOn_Ioo (by linarith) ?_ fun a ha b hb hab => ?_
  · exact (PiLp.continuous_apply 2 _ 0).comp_continuousOn (continuous_snd.comp_continuousOn
      (φ.continuousOn.comp hC1.continuous.continuousOn fun s hs => (hmem s hs).1))
  obtain ⟨hsa, hba, haS⟩ := hmem a ha
  obtain ⟨hsb, hbb, hbS⟩ := hmem b hb
  set qa := φ (γ a) with hqa
  set qb := φ (γ b) with hqb
  have hy : qb.2 = qa.2 := by
    rw [← coordOne_apply_zero qb.2, ← coordOne_apply_zero qa.2]
    exact congrArg coordOne hab.symm
  have hseg : ∀ u ∈ segment ℝ qa.1 qb.1, (u, qa.2) ∈ Metric.ball q₀ r := fun u hu => by
    rw [← ball_prod_same] at hba hbb ⊢
    exact ⟨(convex_ball _ _).segment_subset hba.1 hbb.1 hu, hba.2⟩
  have hmvt := (convex_segment qa.1 qb.1).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := e ∘ P qa) (f' := fun u => D (u, qa.2)) (φ := D q₀) (C := η)
    (fun u hu => ((hP (u, qa.2) (hball (hseg u hu)).1).hasFDerivAt).hasFDerivWithinAt)
    (fun u hu => le_of_lt (by simpa [dist_eq_norm] using (hball (hseg u hu)).2))
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  have hPa : (e ∘ P qa) qa.1 = c a := congrArg e (φ.left_inv hsa)
  have hPb : (e ∘ P qa) qb.1 = c b := by
    show e (φ.symm (qb.1, qa.2)) = e (γ b)
    rw [← hy, hqb, Prod.mk.eta, φ.left_inv hsb]
  rw [hPa, hPb] at hmvt
  have hlin : ‖L (b - a, -(qb.1 - qa.1))‖ ≤ η * |b - a| + η * ‖qb.1 - qa.1‖ := by
    show ‖(b - a) • w + D q₀ (-(qb.1 - qa.1))‖ ≤ _
    rw [map_neg, show (b - a) • w + -D q₀ (qb.1 - qa.1) =
      -(c b - c a - (b - a) • w) + (c b - c a - D q₀ (qb.1 - qa.1)) by abel]
    exact (norm_add_le _ _).trans (add_le_add ((norm_neg _).trans_le (hSb a haS b hbS)) hmvt)
  have h1 := hanti.le_mul_dist (b - a, -(qb.1 - qa.1)) 0
  rw [dist_zero_right, map_zero, dist_zero_right] at h1
  have h2 : |b - a| ≤ ‖((b - a, -(qb.1 - qa.1)) : ℝ × EuclideanSpace ℝ (Fin (n - 1)))‖ :=
    le_max_left _ _
  have h3 : ‖qb.1 - qa.1‖ ≤
      ‖((b - a, -(qb.1 - qa.1)) : ℝ × EuclideanSpace ℝ (Fin (n - 1)))‖ :=
    (norm_neg _).symm.trans_le (le_max_right _ _)
  set N := ‖((b - a, -(qb.1 - qa.1)) : ℝ × EuclideanSpace ℝ (Fin (n - 1)))‖
  have h4 : N ≤ N / 2 := by
    refine (h1.trans (mul_le_mul_of_nonneg_left (hlin.trans (add_le_add
      (mul_le_mul_of_nonneg_left h2 hη0.le) (mul_le_mul_of_nonneg_left h3 hη0.le)))
          hK'.le)).trans ?_
    rw [hη]; field_simp; ring_nf; exact le_rfl
  have h5 : |b - a| ≤ 0 := h2.trans (by linarith)
  linarith [abs_nonpos_iff.1 h5]

end Topology.Pseudogroup
