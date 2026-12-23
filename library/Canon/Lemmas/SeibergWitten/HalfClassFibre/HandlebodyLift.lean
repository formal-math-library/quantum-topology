/-
Maps without zeros on a handlebody lift to spinors.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.SpinorLift
import Canon.Lemmas.Manifold3.Handlebody
import Canon.Lemmas.Topology.PoleDegree
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.TietzeExtension

/-!
# Lifts to spinors on a handlebody

A smooth image of the plane in three-space has empty interior.  So a map without zeros of a
compact subset of the plane to three-space is homotopic, through maps without zeros, to one which
extends to the plane without zeros.  That one lifts to spinors on a disc, and a lift passes along
the homotopy.  A handlebody flattens to a disc with holes.

## Main results

* `SeibergWitten.exists_lift_of_isCompact_plane`: compact subsets of the plane.
* `SeibergWitten.exists_lift_of_homeomorph_handlebody`: handlebodies.
-/

open Set Metric PoleDegree EulerVect FloerAnalysis.SpinClass
open scoped ContDiff

noncomputable section

namespace SeibergWitten

/-- A map without zeros on a compact subset of the plane lifts to spinors. -/
theorem exists_lift_of_isCompact_plane {K : Set ℂ} (hK : IsCompact K) {f : ℂ → ℝ × ℂ}
    (hf : ContinuousOn f K) (h0 : ∀ z ∈ K, f z ≠ 0) :
    ∃ s : ℂ → ℂ × ℂ, ContinuousOn s K ∧ ∀ z ∈ K, IsSpinor (f z) (s z) ∧ s z ≠ 0 := by
  obtain ⟨δ, hδ, hδle⟩ := hK.exists_forall_le' hf.norm fun z hz => norm_pos_iff.2 (h0 z hz)
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hK.isClosed ⟨K.domRestrict f, hf.domRestrict⟩
  have hgf : ∀ z ∈ K, g z = f z := fun z hz => DFunLike.congr_fun hg ⟨z, hz⟩
  obtain ⟨m, hm, hmg, -⟩ := g.continuous.exists_contDiff_approx 1 continuous_const
    fun _ => show (0 : ℝ) < δ / 4 by linarith
  have hd : dimH (range m) < Module.finrank ℝ (ℝ × ℂ) := by
    refine hm.dimH_range_le.trans_lt ?_
    simp [Module.finrank_prod, Complex.finrank_real_complex]
    norm_num
  obtain ⟨c, hcm, hc⟩ :=
    (dense_compl_of_dimH_lt_finrank hd).exists_dist_lt (0 : ℝ × ℂ) (show 0 < δ / 4 by linarith)
  rw [dist_zero_left] at hc
  let p : ℂ → ℝ × ℂ := fun z => m z - c
  have hp0 : ∀ z, p z ≠ 0 := fun z h => hcm ⟨z, sub_eq_zero.1 h⟩
  have hp : Continuous p := hm.continuous.sub continuous_const
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ K, (1 - t) • f z + t • p z ≠ 0 := fun t ht z hz e => by
    have h1 : ‖t • (p z - f z)‖ = ‖f z‖ := by
      rw [show t • (p z - f z) = -f z by
        rw [smul_sub, eq_neg_iff_add_eq_zero, ← e]
        module, norm_neg]
    have h2 : ‖p z - f z‖ < δ / 2 := by
      have e : p z - f z = (m z - g z) - c := by
        rw [hgf z hz]
        exact sub_right_comm _ _ _
      rw [e]
      calc ‖(m z - g z) - c‖ ≤ ‖m z - g z‖ + ‖c‖ := norm_sub_le _ _
        _ < δ / 4 + δ / 4 := add_lt_add (by simpa [dist_eq_norm] using hmg z) hc
        _ = δ / 2 := by ring
    rw [norm_smul, Real.norm_of_nonneg ht.1] at h1
    nlinarith [norm_nonneg (p z - f z), hδle z hz, ht.2]
  -- a disc that holds the set
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨σ, hσc, hσ⟩ := exists_hasPoleDegree_lift (f := fun ζ : ℂ => p (R • ζ))
    (hp.comp (continuous_const_smul R)).continuousOn fun ζ _ => hp0 _
  have hmem : ∀ z ∈ K, R⁻¹ • z ∈ closedBall (0 : ℂ) 1 := fun z hz => by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR.le,
      inv_mul_le_one₀ hR]
    exact hKR z hz
  obtain ⟨s, hs, hs', -⟩ := exists_lift_rel hK
    (f := fun q : ℝ × ℂ => (1 - q.1) • f q.2 + q.1 • p q.2)
    (((continuousOn_const.sub continuous_fst.continuousOn).smul
      (hf.comp continuous_snd.continuousOn fun q hq => hq.2)).add
      (continuous_fst.smul (hp.comp continuous_snd)).continuousOn)
    (fun q hq => hseg q.1 hq.1 q.2 hq.2) (s₁ := fun z => σ (R⁻¹ • z))
    (hσc.comp (continuous_const_smul _).continuousOn hmem) fun z hz => by
      have h := hσ _ (hmem z hz)
      simp only [smul_smul, mul_inv_cancel₀ hR.ne', one_smul] at h
      simpa using h
  exact ⟨s, hs, fun z hz => by simpa using hs' z hz⟩

/-- A map without zeros lifts to spinors on a piece homeomorphic to a handlebody. -/
theorem exists_lift_of_homeomorph_handlebody {M : Type*} [TopologicalSpace M] {H : Set M} {g : ℕ}
    (e : H ≃ₜ Manifold3.handlebody g) {n : M → ℝ × ℂ} (hn : Continuous n) (h0 : ∀ q, n q ≠ 0) :
    ∃ s : M → ℂ × ℂ, ContinuousOn s H ∧ ∀ q ∈ H, IsSpinor (n q) (s q) ∧ s q ≠ 0 := by
  classical
  let F : ℂ × ℝ → ℝ × ℂ := fun x =>
    if h : x ∈ Manifold3.handlebody g then n (e.symm ⟨x, h⟩) else (1, 0)
  have hF : ContinuousOn F (Manifold3.handlebody g) := by
    rw [continuousOn_iff_continuous_domRestrict,
      show (Manifold3.handlebody g).domRestrict F = fun x => n (e.symm x) from
        funext fun x => dif_pos x.2]
    fun_prop
  have hF0 : ∀ x ∈ Manifold3.handlebody g, F x ≠ 0 := fun x hx => by
    simp only [F, dif_pos hx]
    exact h0 _
  have hbase : ∀ z ∈ Manifold3.discWithHoles g, (z, (0 : ℝ)) ∈ Manifold3.handlebody g := fun z hz =>
    ⟨hz, left_mem_Icc.2 zero_le_one⟩
  obtain ⟨σ, hσc, hσ⟩ := exists_lift_of_isCompact_plane (Manifold3.isCompact_discWithHoles g)
    (hF.comp (continuous_id.prodMk continuous_const).continuousOn hbase)
    fun z hz => hF0 _ (hbase z hz)
  have hflat : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Manifold3.handlebody g,
      (q.2.1, (1 - q.1) * q.2.2) ∈ Manifold3.handlebody g := fun q hq => by
    obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hq
    exact ⟨h3, mul_nonneg (by linarith) h4, by nlinarith⟩
  obtain ⟨S, hSc, hS, -⟩ := exists_lift_rel (Manifold3.isCompact_handlebody g)
    (f := fun q : ℝ × (ℂ × ℝ) => F (q.2.1, (1 - q.1) * q.2.2))
    (hF.comp (by fun_prop) hflat) (fun q hq => hF0 _ (hflat q hq)) (s₁ := fun x => σ x.1)
    (hσc.comp continuous_fst.continuousOn fun x hx => hx.1)
    fun x hx => by simpa using hσ x.1 hx.1
  refine ⟨fun q => if h : q ∈ H then S (e ⟨q, h⟩) else 0, ?_, fun q hq => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict,
      show H.domRestrict (fun q => if h : q ∈ H then S (e ⟨q, h⟩) else 0) = fun q => S (e q) from
        funext fun q => dif_pos q.2]
    exact hSc.comp_continuous (by fun_prop) fun q => (e q).2
  · have h := hS _ (e ⟨q, hq⟩).2
    simp only [sub_zero, one_mul, Prod.mk.eta, F, dif_pos (e ⟨q, hq⟩).2, Subtype.coe_eta,
      Homeomorph.symm_apply_apply] at h
    simpa only [dif_pos hq] using h

end SeibergWitten
