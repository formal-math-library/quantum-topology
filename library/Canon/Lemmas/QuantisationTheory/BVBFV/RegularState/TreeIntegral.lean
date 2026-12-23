/-
Integrals over configurations in the coordinates of a tree chart.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationStokes
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.OnePoint.Piece
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.TreeReading
import Mathlib.Topology.Instances.Sign

/-!
# Integrals over configurations in tree coordinates

The integral over configurations of a form of top degree which vanishes off the domain of a tree
chart is the integral of its coefficient in the tree coordinates over those with positive relative
scales, up to a sign which is locally constant.

## Main results

* `QuantisationTheory.BVBFV.TreeChart.exists_configurationIntegral_eq`
-/

open MeasureTheory Module Set Function Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

/-- The derivative of the positions has one orientation. -/
theorem ClusterTree.exists_sign_det_position {n m : ℕ} (T : ClusterTree n m) :
    ∃ σ : ℝ, σ * σ = 1 ∧ ∀ q ∈ T.posCoords,
      (fderiv ℝ T.position q).det ≠ 0 ∧ (SignType.sign (fderiv ℝ T.position q).det : ℝ) = σ := by
  have hne : ∀ q ∈ T.posCoords, (fderiv ℝ T.position q).det ≠ 0 := fun q hq h0 =>
    (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne' (LinearMap.ker_eq_bot.2
      (T.injective_fderiv_position fun S => (hq S).ne'))
  have hc : ContinuousOn (fun q => SignType.sign (fderiv ℝ T.position q).det) T.posCoords :=
    fun q hq => ((continuousAt_sign_of_ne_zero (hne q hq)).comp
      (f := fun q => (fderiv ℝ T.position q).det) (ContinuousLinearMap.continuous_det.comp
        (T.contDiff_position.continuous_fderiv (by simp))).continuousAt).continuousWithinAt
  rcases T.posCoords.eq_empty_or_nonempty with h | ⟨q₀, hq₀⟩
  · exact ⟨1, one_mul 1, by simp [h]⟩
  · refine ⟨SignType.sign (fderiv ℝ T.position q₀).det, ?_, fun q hq => ⟨hne q hq,
      congrArg _ (T.convex_posCoords.isPreconnected.constant hc hq hq₀)⟩⟩
    rcases lt_or_gt_of_ne (hne q₀ hq₀) with h | h
    · simp [sign_neg h]
    · simp [sign_pos h]

variable {n m d D : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ε : N → EuclideanSpace ℝ (Fin D)}

/-- A continuous sign is locally constant. -/
theorem eventuallyEq_of_mul_self_eq_one {X : Type*} [TopologicalSpace X] {s : X → ℝ} {U : Set X}
    (hU : IsOpen U) (hs : ContinuousOn s U) (h1 : ∀ x ∈ U, s x * s x = 1) {x : X} (hx : x ∈ U) :
    s =ᶠ[𝓝 x] fun _ => s x := by
  filter_upwards [(hs.continuousAt (hU.mem_nhds hx)).eventually (Metric.ball_mem_nhds _ one_pos),
    hU.mem_nhds hx] with y hy hyU
  rw [Real.dist_eq] at hy
  rcases mul_self_eq_one_iff.1 (h1 x hx) with h | h <;>
    rcases mul_self_eq_one_iff.1 (h1 y hyU) with h' | h' <;> rw [h, h'] at hy ⊢ <;> norm_num at hy

namespace TreeChart

variable (C : TreeChart (n := n) ε m)

variable [T2Space N] [CompactSpace N]

/-- **The integral in tree coordinates.** -/
theorem exists_configurationIntegral_eq (oN : Manifold.Orientation (𝓡 n) N) :
    ∃ s : PowerVector n m → ℝ,
      (∀ q ∈ C.coords, s q * s q = 1 ∧ s =ᶠ[𝓝 q] fun _ => s q) ∧
      ∀ Ω : (Fin m → N) → PowerVector n m [⋀^Fin (0 * (n + 1) + m * n)]→L[ℝ] ℝ,
        IsConfigurationIntegrable (emptyOrientation n) oN
          (fun (_ : Fin 0 → Empty) y w => ((Ω y fun r => (w r).2 : ℝ) : ℂ)) →
        (∀ y, Injective y → blowupMap (ε ∘ y) ∉ C.domain → Ω y = 0) →
        configurationIntegral (emptyOrientation n) oN
            (fun (_ : Fin 0 → Empty) y w => ((Ω y fun r => (w r).2 : ℝ) : ℂ)) =
          ((∫ q in C.inner, s q * C.reading Ω q (seamBasis n m) : ℝ) : ℂ) := by
  classical
  obtain ⟨σ, hσ, hdet⟩ := C.tree.exists_sign_det_position
  have hcont : ContinuousOn (fun q => σ * ∏ i, chartSign oN (C.centre i) (C.point q i)) C.coords :=
    continuousOn_const.mul (continuousOn_finsetProd _ fun i _ =>
      (continuousOn_chartSign oN (C.centre i)).comp
        ((continuousOn_extChartAt_symm (C.centre i)).comp ((continuous_apply i).comp
          C.tree.contDiff_position.continuous).continuousOn fun q hq => C.position_mem q hq i)
        fun q hq => (extChartAt (𝓡 n) (C.centre i)).map_target (C.position_mem q hq i))
  have hsq : ∀ q, (σ * ∏ i, chartSign oN (C.centre i) (C.point q i)) *
      (σ * ∏ i, chartSign oN (C.centre i) (C.point q i)) = 1 := fun q => by
    have h : ∀ i, chartSign oN (C.centre i) (C.point q i) *
        chartSign oN (C.centre i) (C.point q i) = 1 := fun i => by
      have h1 : |chartSign oN (C.centre i) (C.point q i)| = 1 := _root_.BVBFV.abs_frameSign _ _
      rw [← abs_mul_abs_self, h1, one_mul]
    rw [mul_mul_mul_comm, hσ, ← Finset.prod_mul_distrib, Finset.prod_congr rfl fun i _ => h i]
    simp
  refine ⟨fun q => σ * ∏ i, chartSign oN (C.centre i) (C.point q i), fun q hq => ⟨hsq q,
    eventuallyEq_of_mul_self_eq_one C.isOpen_coords hcont (fun q _ => hsq q) hq⟩, ?_⟩
  have key : ∀ Ω : (Fin m → N) → PowerVector n m [⋀^Fin (0 * (n + 1) + m * n)]→L[ℝ] ℝ,
      IsConfigurationIntegrable (emptyOrientation n) oN
        (fun (_ : Fin 0 → Empty) y w => ((Ω y fun r => (w r).2 : ℝ) : ℂ)) →
      (∀ y, ¬(Injective y ∧ blowupMap (ε ∘ y) ∈ C.domain) → Ω y = 0) →
      configurationIntegral (emptyOrientation n) oN
          (fun (_ : Fin 0 → Empty) y w => ((Ω y fun r => (w r).2 : ℝ) : ℂ)) =
        ((∫ q in C.inner, (σ * ∏ i, chartSign oN (C.centre i) (C.point q i)) *
          C.reading Ω q (seamBasis n m) : ℝ) : ℂ) := by
    intro Ω hint hΩ
    set F : (Fin 0 → Empty) → (Fin m → N) →
        (Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) → ℂ :=
      fun _ y w => ((Ω y fun r => (w r).2 : ℝ) : ℂ)
    have htop : IsTopForm (n := n) F := fun x y =>
      ⟨Complex.ofRealCLM.toLinearMap.compAlternatingMap
        ((Ω y).toAlternatingMap.compLinearMap (LinearMap.snd ℝ _ _)), fun w => rfl⟩
    set c : Fin 0 → Empty := Fin.elim0
    have hsupp : ∀ x y, ¬IsInCharts (n := n) c C.centre x y → ∀ w, F x y w = 0 := by
      intro x y hxy w
      have h : Ω y = 0 := hΩ y fun h => hxy
        ⟨fun v => v.elim0, fun i => ((C.toCoords_spec h.1 h.2).2.2.1 i).1⟩
      simp [F, h]
    obtain ⟨-, hV⟩ := configurationIntegral_eq_chart htop hint c C.centre hsupp
    rw [hV]
    set pt : PowerVector n m → Fin m → N := fun v i => (extChartAt (𝓡 n) (C.centre i)).symm (v i)
    set G : PowerVector n m → ℝ := fun v => (∏ i, chartSign oN (C.centre i) (pt v i)) *
      Ω (pt v) (powerTangent C.centre v ∘ seamBasis n m)
    set S' : Set (PowerVector n m) :=
      {v | (∀ i, v i ∈ (extChartAt (𝓡 n) (C.centre i)).target) ∧ Injective (pt v)}
    have htarget : configurationTarget (n := n) c C.centre = {u | u.2 ∈ S'} := by
      ext u
      exact ⟨fun h => ⟨h.2.1, h.2.2.2⟩, fun h => ⟨fun v => v.elim0, h.1, fun v => v.elim0, h.2⟩⟩
    have hcoef : EqOn (chartCoefficient (emptyOrientation n) oN F c C.centre)
        (fun u => (G u.2 : ℂ)) (configurationTarget (n := n) c C.centre) := by
      intro u _
      have hframe : (fun a => (configurationFrame c (configurationBulkPoint c u) C.centre (pt u.2)
          a).2) = powerTangent C.centre u.2 ∘ seamBasis n m := snd_configurationFrame_eq c _ _ u.2
      show ((configurationSign (emptyOrientation n) oN c (configurationBulkPoint c u) C.centre
        (pt u.2) : ℝ) : ℂ) * ((Ω (pt u.2) fun a => (configurationFrame c
          (configurationBulkPoint c u) C.centre (pt u.2) a).2 : ℝ) : ℂ) = _
      rw [hframe, ← Complex.ofReal_mul, configurationSign, Finset.univ_eq_empty, Finset.prod_empty,
        one_mul]
      rfl
    have hS' : MeasurableSet S' := by
      have h := (measurableSet_target (n := n) (c := c) (e := C.centre)).preimage
        (measurable_prodMk_left (x := (0 : Fin 0 → EuclideanSpace ℝ (Fin (n + 1)))))
      rwa [htarget] at h
    set Q := C.inner
    have hQ : MeasurableSet Q := C.isOpen_inner.measurableSet
    have hsub : C.tree.position '' Q ⊆ S' := by
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨C.position_mem q hq.1, injective_point hq⟩
    have hzero : ∀ v ∈ S' \ C.tree.position '' Q, G v = 0 := by
      intro v hv
      refine mul_eq_zero_of_right _ ?_
      rw [hΩ (pt v) fun h => hv.2 ?_]
      · rfl
      · obtain ⟨h1, h2, h3, -⟩ := C.toCoords_spec h.1 h.2
        refine ⟨_, ⟨h1, h2⟩, funext fun i => (h3 i).2.trans ?_⟩
        exact (extChartAt (𝓡 n) (C.centre i)).right_inv (hv.1.1 i)
    have hinj : InjOn C.tree.position Q := fun q hq q' hq' h => by
      rw [← C.tree.coordinates_position fun S => (hq.2 S).ne', h,
        C.tree.coordinates_position fun S => (hq'.2 S).ne']
    rw [setIntegral_congr_fun measurableSet_target hcoef, htarget,
      setIntegral_snd S' fun v => (G v : ℂ), integral_complex_ofReal,
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS' hsub hzero,
      integral_image_eq_integral_abs_det_fderiv_smul volume hQ (fun q _ =>
        (C.tree.contDiff_position.differentiable (by simp) q).hasFDerivAt.hasFDerivWithinAt) hinj]
    refine congrArg _ (setIntegral_congr_fun hQ fun q hq => ?_)
    have hb := Manifold.alternatingMap_apply_comp_basis (seamBasis n m)
      (kernelReading Ω C.centre (C.tree.position q)).toAlternatingMap
      (fderiv ℝ C.tree.position q).toLinearMap
    have hb' : C.reading Ω q (seamBasis n m) = (fderiv ℝ C.tree.position q).det *
        Ω (C.point q) (powerTangent C.centre (C.tree.position q) ∘ seamBasis n m) := hb
    rw [hb', smul_eq_mul, ← (hdet q hq.2).2]
    have hs := sign_mul_self (fderiv ℝ C.tree.position q).det
    show |(fderiv ℝ C.tree.position q).det| * ((∏ i, chartSign oN (C.centre i) (C.point q i)) *
      Ω (C.point q) _) = _
    rw [← hs]
    ring
  intro Ω hint hΩ
  set Ω' : (Fin m → N) → PowerVector n m [⋀^Fin (0 * (n + 1) + m * n)]→L[ℝ] ℝ := fun y =>
    if Injective y ∧ blowupMap (ε ∘ y) ∈ C.domain then Ω y else 0
  have hΩ' : ∀ y, Injective y → Ω' y = Ω y := fun y hy => by
    by_cases h : blowupMap (ε ∘ y) ∈ C.domain
    · exact if_pos ⟨hy, h⟩
    · exact (if_neg fun h' => h h'.2).trans (hΩ y hy h).symm
  have hcongr := configurationIntegral_congr (oM := emptyOrientation n) (oN := oN)
    (F := fun (_ : Fin 0 → Empty) y w => ((Ω y fun r => (w r).2 : ℝ) : ℂ))
    (F' := fun _ y w => ((Ω' y fun r => (w r).2 : ℝ) : ℂ)) fun x y _ hy _ w => by rw [hΩ' y hy]
  rw [hcongr.2, key Ω' (hcongr.1.1 hint) fun y h => if_neg h]
  refine congrArg _ (setIntegral_congr_fun C.isOpen_inner.measurableSet fun q hq => ?_)
  exact congrArg (fun a : PowerVector n m [⋀^Fin (0 * (n + 1) + m * n)]→L[ℝ] ℝ => _ *
    a.compContinuousLinearMap (C.pointDeriv q) (seamBasis n m))
      (hΩ' (C.point q) (injective_point hq))

end TreeChart

end QuantisationTheory.BVBFV

end
