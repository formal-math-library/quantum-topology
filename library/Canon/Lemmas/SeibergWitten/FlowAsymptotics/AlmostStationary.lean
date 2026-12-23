/-
Pairs with small gradient are close to stationary pairs.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.SlabField
import Canon.Lemmas.SeibergWitten.Compactness.SmoothCoulomb
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.SmoothLimits

/-!
# Almost stationary pairs

On a closed three-manifold the Chern-Simons-Dirac functional is perturbed by the scalar product with
a fixed one-form.  If the gradients at a sequence of smooth pairs tend to zero in square mean, then
a subsequence has gauge transforms in the Coulomb slice which converge to a smooth stationary pair,
together with the derivatives of first order.

## Main results

* `SeibergWitten.FlowAsymptotics.exists_tendsto_of_tendsto_gradient`: the convergence.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter MonopoleFloer
open FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.FlowAsymptotics

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {c : Y → Fin 3 → ℝ} (hc : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ c)

include hu hu0 hc

/-- **Almost stationary pairs are close to stationary ones.** -/
theorem exists_tendsto_of_tendsto_gradient {x : ℕ → MonopoleFloer.Field Y}
    (hx : ∀ n, IsSmoothField (x n))
    (h : Tendsto (fun n => fieldNorm e 0 (gradient he u (fun _ => (c, 0)) (x n))) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℕ → Y → ℂ, (∀ n, g n ∈ gaugeGroup Y) ∧
      (∀ n, orbitAdjoint he u 0 (gaugeField he u (g n) (x (φ n))) = 0) ∧
      ∃ x₀, IsStationary he u (fun _ => (c, 0)) x₀ ∧ orbitAdjoint he u 0 x₀ = 0 ∧
        Tendsto (fun n => fieldNorm e 1 (gaugeField he u (g n) (x (φ n)) - x₀)) atTop (𝓝 0) := by
  have hE := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)
  have hn := contMDiff_direction he u hu hu0
  have := isFiniteMeasure_frameVolume he
  have hη (k : Fin 3) : MemLp (fun y => frameTwoForm he c y ![e (k + 1) y, e (k + 2) y]) 2
      (frameVolume e) := by
    simp only [frameTwoForm_apply_succ]
    exact (contMDiff_pi_space.1 hc k).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  obtain ⟨F, hF⟩ : ∃ F : Configuration he → Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e),
      ∀ d, ⇑(F d) =ᵐ[frameVolume e] fun y =>
        seibergWittenAt he u (frameTwoForm he c) y (d.1 y) := by
    obtain ⟨L, hL⟩ := exists_monopoleLinearLp hE he hu hu0
    obtain ⟨Q, hQ⟩ := exists_monopoleQuadraticLp hE he hu hu0
    obtain ⟨F₀, hF₀⟩ := exists_monopoleConstLp he hu hu0 (frameTwoForm he c) (memLp_pi_iff.2 hη)
    exact ⟨fun d => F₀ + L d + Q d d, fun d => (coeFn_monopoleValue hF₀ hL hQ d).1⟩
  have hgs {z : MonopoleFloer.Field Y} (hz : IsSmoothField z) :
      IsSmoothField (gradient he u (fun _ => (c, 0)) z) := by
    have h1 := isSmoothField_gradient he hn hz
    rw [gradient_eq_add]
    exact ⟨h1.1.add hc, h1.2.add contMDiff_const⟩
  have hFv {z : MonopoleFloer.Field Y} (hz : IsSmoothField z) :
      ∀ᵐ y ∂frameVolume e, F (pairJet he hz) y =
        -doubledPair (gradient he u (fun _ => (c, 0)) z) y := by
    filter_upwards [hF (pairJet he hz), coeFn_pairJet (he := he) hz] with y h1 h2
    rw [h1, h2, seibergWittenAt_frameTwoForm c hz]
  have hFn {z : MonopoleFloer.Field Y} (hz : IsSmoothField z) :=
    norm_le_fieldNorm he (hgs hz) (hFv hz)
  -- the Coulomb gauge
  obtain ⟨B, hB⟩ := h.bddAbove_range
  obtain ⟨C, hC⟩ := exists_contMDiff_gauge_norm_le hE ⟨hu, hu0⟩ hη hF (2 * B)
  choose g v hv hg hg1 hform hco hle using fun n => hC _ (contMDiff_doubledPair (hx n))
    ((hFn (hx n)).trans (mul_le_mul_of_nonneg_left (hB ⟨n, rfl⟩) zero_le_two))
  have hgg (n : ℕ) : (fun y => (g n y)⁻¹) ∈ gaugeGroup Y := inv_mem_gaugeGroup ⟨hg n, hg1 n⟩
  set z : ℕ → MonopoleFloer.Field Y := fun n => gaugeField he u (fun y => (g n y)⁻¹) (x n)
  have hz (n : ℕ) : IsSmoothField (z n) := isSmoothField_gaugeField hn (hgg n) (hx n)
  have hzv (n : ℕ) : v n = doubledPair (z n) := funext fun y => by
    have hg0 (y : Y) : g n y ≠ 0 := norm_ne_zero_iff.1 (by simp [hg1 n y])
    rw [hform]
    refine Prod.ext (spinorSMul_smul _ _ _ _) (funext fun i => ?_)
    have h1 := frameDeriv_fun_mul e i ((hg n).mdifferentiableAt (x := y) (by simp))
      ((hgg n).1.mdifferentiableAt (by simp))
    simp only [mul_inv_cancel₀ (hg0 _), frameDeriv_fun_const] at h1
    simp only [z, doubledPair, gaugeField, inv_inv, eq_neg_of_add_eq_zero_left h1.symm,
      Complex.neg_im]
    ring_nf
  have hJ (n : ℕ) : Manifold.FrameHodge.smoothJet he (hv n) = pairJet he (hz n) :=
    eq_pairJet (hz n) ((FrameHodge.coeFn_smoothJet he (hv n)).mono fun p hp => by rw [hp, ← hzv])
  simp only [hJ] at hco hle
  have hF0 : Tendsto (fun n => F (pairJet he (hz n))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (by simpa using h.const_mul 2)
    refine (hFn (hz n)).trans_eq ?_
    rw [gradient_gaugeField_of_equivariant hu0 hn (hgg n) (hx n),
      fieldNorm_zero_turnField hu0 (hgg n)]
    exact Prod.ext rfl (funext fun y => by simp [turnField, spinorSMul])
  obtain ⟨φ, d, hφ, hd, hFd⟩ := exists_subseq_tendsto_of_coclosed hE ⟨hu, hu0⟩ hη hF hle hco hF0
  -- the limit is smooth
  have hdc : d ∈ coclosedSlice he :=
    (isClosed_coclosedSlice he).mem_of_tendsto hd (.of_forall fun n => hco (φ n))
  obtain ⟨x₀, hx₀, rfl⟩ := exists_eq_pairJet hu hu0 hc hdc
    ((hF d).symm.trans (Lp.eq_zero_iff_ae_eq_zero.1 hFd))
  refine ⟨φ, hφ, fun n y => (g (φ n) y)⁻¹, fun n => hgg (φ n), fun n =>
    (pairJet_mem_coclosedSlice (hz (φ n))).1 (hco (φ n)), x₀, ⟨hx₀, ?_⟩,
    (pairJet_mem_coclosedSlice hx₀).1 hdc, ?_⟩
  · have := isOpenPosMeasure_frameVolume he
    have h1 := (contMDiff_doubledPair (hgs hx₀)).continuous
    have h2 : doubledPair (gradient he u (fun _ => (c, 0)) x₀) = 0 := by
      refine (h1.ae_eq_iff_eq (frameVolume e) continuous_zero).1 ?_
      filter_upwards [hFv hx₀, Lp.eq_zero_iff_ae_eq_zero.1 hFd] with y h3 h4
      exact neg_eq_zero.1 (h3.symm.trans h4)
    refine Prod.ext (funext fun y => congrArg Prod.snd (congrFun h2 y)) (funext fun y => ?_)
    exact (smul_eq_zero.1 (congrArg Prod.fst (congrFun h2 y))).resolve_left two_ne_zero
  · refine squeeze_zero (fun n => Real.sqrt_nonneg _) (fun n => fieldNorm_one_le (he := he)
      (x := z (φ n) - x₀) ⟨(hz (φ n)).1.sub hx₀.1, (hz (φ n)).2.sub hx₀.2⟩) ?_
    have h1 := (tendsto_iff_norm_sub_tendsto_zero.1 hd).const_mul 4
    simp only [Function.comp_apply, pairJet_sub] at h1
    simpa using h1

end SeibergWitten.FlowAsymptotics
