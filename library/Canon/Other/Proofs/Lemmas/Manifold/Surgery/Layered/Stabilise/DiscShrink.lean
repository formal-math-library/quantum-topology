import Canon.Other.Proofs.Lemmas.Analysis.SmoothFlow
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Moving a disc of a connected surface into an open set

The inward flow, cut off, shrinks any bounded part of the plane to an arbitrarily small ball
about the origin, fixing the far points; and the centre can be pushed anywhere.

## Main results

* `exists_isSupportedDiffeotopic_shrink`: the shrinking;
* `exists_isIsotopicToIdIn_image_subset`: a bounded part of an embedded plane moved into an open
  set.
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

namespace Canon

/-- A supported diffeotopy of the plane that carries one ball into any other about the origin. -/
theorem exists_isSupportedDiffeotopic_shrink {n : ℕ} (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), IsSupportedDiffeotopic G ∧
      MapsTo G (closedBall 0 r) (ball 0 ε) := by
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
    ⟨|r| + 1, |r| + 2, by positivity, by linarith⟩
  let V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun q => -(χ q • q)
  have hV : ContDiff ℝ ∞ V := ((χ.contDiff (n := ⊤)).smul contDiff_id).neg
  have hcs : HasCompactSupport V :=
    (χ.hasCompactSupport.smul_right (f' := fun q => q)).comp_left (g := fun v => -v) neg_zero
  obtain ⟨K, hK⟩ := hV.lipschitzWith_of_hasCompactSupport hcs (by simp)
  obtain ⟨C, hC⟩ := hV.continuous.bounded_above_of_compact_support hcs
  obtain ⟨Φ, hΦ, h0, hadd, hd⟩ :=
    exists_smoothFlow hK (fun q => (hC q).trans (Real.le_coe_toNNReal C)) hV
  have hfix : ∀ q ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) (|r| + 2), ∀ t, Φ t q = q := by
    intro q hq t
    refine congrFun (integralCurve_unique hK (hd q) (δ := fun _ => q) (fun s => ?_) (t₀ := 0)
      (by simp [h0])) t
    have : V q = 0 := by
      simp only [mem_closedBall, not_le] at hq
      simp [V, χ.zero_of_le_dist hq.le]
    rw [this]
    exact hasDerivAt_const s q
  -- points of the inner ball go straight to the origin
  have hin : ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r, ∀ t : ℝ, 0 ≤ t →
      Φ t q = Real.exp (-t) • q := by
    intro q hq t ht
    refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => V) (s := fun _ => univ)
      (a := 0) (b := t) (f := fun s => Φ s q) (g := fun s => Real.exp (-s) • q)
      (fun _ _ => hK.lipschitzOnWith)
      (fun s _ => ((hd q s).continuousAt).continuousWithinAt)
      (fun s _ => (hd q s).hasDerivWithinAt) (fun _ _ => mem_univ _)
      (fun s _ => (by fun_prop : Continuous fun s : ℝ => Real.exp (-s) • q).continuousWithinAt)
      (fun s hs => ?_) (fun _ _ => mem_univ _) (by simp [h0]) (right_mem_Icc.2 ht)
    refine (((hasDerivAt_neg s).exp).smul_const q).congr_deriv ?_ |>.hasDerivWithinAt
    have h1 : Real.exp (-s) • q ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) χ.rIn := by
      rw [mem_closedBall_zero_iff] at hq ⊢
      rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
      calc Real.exp (-s) * ‖q‖ ≤ 1 * r := mul_le_mul (Real.exp_le_one_iff.2 (by linarith [hs.1]))
              hq (norm_nonneg _) zero_le_one
        _ ≤ |r| + 1 := by linarith [le_abs_self r]
    simp [V, χ.one_of_mem_closedBall h1]
  obtain ⟨T, hT0, hT⟩ : ∃ T : ℝ, 0 ≤ T ∧ Real.exp (-T) * r < ε := by
    have := ((Real.tendsto_exp_neg_atTop_nhds_zero.mul_const r).eventually
      (eventually_lt_nhds (by rwa [zero_mul] : 0 * r < ε))).and (eventually_ge_atTop (0 : ℝ))
    obtain ⟨T, hT, hT0⟩ := this.exists
    exact ⟨T, hT0, hT⟩
  have hinj : ∀ s : ℝ, Injective (Φ s) := fun s a b h => by
    simpa [← hadd, h0] using congrArg (Φ (-s)) h
  refine ⟨Φ T, ⟨fun s => Φ (s * T), closedBall 0 (|r| + 2), isCompact_closedBall _ _,
    hΦ.comp ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd), fun s q hq => hfix q hq _,
    fun q => by simp [h0], by simp, fun s => hinj _, fun s q => ?_⟩, fun q hq => ?_⟩
  · have hs : ∀ u : ℝ, ContDiff ℝ ∞ (Φ u) := fun u => hΦ.comp (contDiff_const.prodMk contDiff_id)
    have hc : fderiv ℝ (Φ (-(s * T)) ∘ Φ (s * T)) q = ContinuousLinearMap.id ℝ _ := by
      rw [show Φ (-(s * T)) ∘ Φ (s * T) = id from funext fun x => by simp [← hadd, h0], fderiv_id]
    rw [fderiv_comp q ((hs _).differentiable (by simp) _) ((hs _).differentiable (by simp) _)] at hc
    intro a b hab
    have := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ
      (Fin n) => (L a, L b)) hc
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id', id, hab] at this
    exact (Prod.ext_iff.1 this).1.symm.trans (Prod.ext_iff.1 this).2
  · rw [hin q hq T hT0, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, Real.abs_exp]
    rw [mem_closedBall_zero_iff] at hq
    exact (mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le).trans_lt hT

variable {n : ℕ} {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin n)) F]
  [IsManifold (𝓡 n) ∞ F] [T2Space F]

/-- A bounded part of an embedded plane of a connected manifold is carried into any non-empty
open set by an isotopy with compact support. -/
theorem exists_isIsotopicToIdIn_image_subset [PreconnectedSpace F]
    {π : EuclideanSpace ℝ (Fin n) → F} (hπ : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ π)
    (hi : Injective π) (r : ℝ) {O : Set F} (hO : IsOpen O) {p : F} (hp : p ∈ O) :
    ∃ g, IsIsotopicToIdIn (𝓡 n) univ g ∧ g '' (π '' closedBall 0 r) ⊆ O := by
  obtain ⟨g₁, hg₁, hg₁0⟩ := exists_isIsotopicToIdIn_apply_eq (n := n) isOpen_univ
    isPreconnected_univ (mem_univ (π 0)) (mem_univ p)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ((hO.preimage hg₁.contMDiff.continuous).preimage
    hπ.contMDiff.continuous) 0 (show g₁ (π 0) ∈ O by rwa [hg₁0])
  obtain ⟨G, hG, hGr⟩ := exists_isSupportedDiffeotopic_shrink (n := n) r hε
  refine ⟨g₁ ∘ extendById π G, hg₁.comp
    (isIsotopicToIdIn_extendById_of_supported hπ hi (subset_univ _) hG), ?_⟩
  rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  rw [comp_apply, extendById_apply hi]
  exact hball (hGr hq)

end Canon
