/-
Tubes in other parameters of their circles.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.TubeSystem
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.Crossing

/-!
# Tubes in other parameters

Tubes read in other parameters of their circles, which run in the same direction, are isotopic to
the given ones.

## Main results

* `Links5.Cerf.exists_inverse_lift`: the inverse of a change of the parameter.
* `Links5.Cerf.areIsotopicTubes_retime`, `Links5.Cerf.areIsotopicTubes_update`: the isotopy.
-/

open Set Function HandleCalculus.Cerf
open scoped Manifold ContDiff Real

noncomputable section

namespace Links5.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] {m : ℕ}
  {S : Set M} {T : Fin m → ℝ × ℂ → M} {θ : Fin m → ℝ → ℝ}

/-- A change of the parameter of a circle has an inverse. -/
theorem exists_inverse_lift {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hd : ∀ t, 0 < deriv ζ t)
    (hp : ∀ t, ζ (t + 2 * π) = ζ t + 2 * π) : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧
      (∀ t, 0 < deriv θ t) ∧ (∀ t, θ (t + 2 * π) = θ t + 2 * π) ∧ (∀ t, θ (ζ t) = t) ∧
      ∀ t, ζ (θ t) = t := by
  have hm := strictMono_of_deriv_pos hd
  have hs : Surjective ζ := fun y => by
    have hz : ∀ n : ℤ, ζ (n * (2 * π)) = ζ 0 + n * (2 * π) := fun n => by
      have h : Periodic (fun t => ζ t - t) (2 * π) := fun t => by
        show ζ (t + 2 * π) - (t + 2 * π) = ζ t - t
        rw [hp]
        ring
      have h' : ζ (0 + n * (2 * π)) - (0 + n * (2 * π)) = ζ 0 - 0 := (h.int_mul n) 0
      rw [zero_add] at h'
      linarith
    have h2π := Real.two_pi_pos
    set k := ⌊(y - ζ 0) / (2 * π)⌋
    have h1 := (le_div_iff₀ h2π).1 (Int.floor_le ((y - ζ 0) / (2 * π)))
    have h2 := (div_lt_iff₀ h2π).1 (Int.lt_floor_add_one ((y - ζ 0) / (2 * π)))
    refine mem_range_of_exists_le_of_exists_ge hζ.continuous ⟨k * (2 * π), ?_⟩
      ⟨(k + 1 : ℤ) * (2 * π), ?_⟩
    · rw [hz]
      linarith
    · rw [hz]
      push_cast
      linarith
  set e : ℝ ≃ₜ ℝ := (hm.orderIsoOfSurjective ζ hs).toHomeomorph
  have h1 : ∀ t, e.symm (ζ t) = t := e.symm_apply_apply
  have h2 : ∀ t, ζ (e.symm t) = t := e.apply_symm_apply
  have hd' : ∀ t, HasDerivAt ζ (deriv ζ t) t := fun t => (hζ.differentiable (by simp) t).hasDerivAt
  refine ⟨e.symm, e.contDiff_symm_deriv (fun t => (hd t).ne') hd' hζ, fun t => ?_, fun t => ?_, h1,
    h2⟩
  · rw [(HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt (hd' _) (hd _).ne'
      (Filter.Eventually.of_forall h2)).deriv]
    exact inv_pos.2 (hd _)
  · exact hm.injective (by rw [h2, hp, h2])

/-- Tubes in other parameters are tubes. -/
theorem isTubeSystem_retime (hT : IsTubeSystem S T) (hθ : ∀ i, ContDiff ℝ ∞ (θ i))
    (hd : ∀ i t, 0 < deriv (θ i) t) (hp : ∀ i t, θ i (t + 2 * π) = θ i t + 2 * π) :
    IsTubeSystem S fun i p => T i (θ i p.1, p.2) := by
  refine hT.comp (G := fun i p => (θ i p.1, p.2))
    (fun i => ((hθ i).comp contDiff_fst).prodMk contDiff_snd) (fun i p => ?_)
    (fun i t w => ⟨rfl, 1, by simp [hp]⟩) fun i s t w w' hw hk => ⟨hw, ?_⟩
  · have h : HasFDerivAt (fun q : ℝ × ℂ => (θ i q.1, q.2))
        ((deriv (θ i) p.1 • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
      ((((hθ i).differentiable (by simp) p.1).hasDerivAt).comp_hasFDerivAt p hasFDerivAt_fst).prodMk
        hasFDerivAt_snd
    rw [h.fderiv]
    intro u v e
    simp only [ContinuousLinearMap.prod_apply, Prod.mk.injEq, smul_apply,
      ContinuousLinearMap.coe_fst', smul_eq_mul, ContinuousLinearMap.coe_snd'] at e
    exact Prod.ext (mul_left_cancel₀ (hd i p.1).ne' e.1) e.2
  · obtain ⟨k, hk⟩ := hk
    have h : ∀ n : ℤ, θ i (t + n * (2 * π)) = θ i t + n * (2 * π) := fun n => by
      have h : Periodic (fun t => θ i t - t) (2 * π) := fun t => by
        show θ i (t + 2 * π) - (t + 2 * π) = θ i t - t
        rw [hp]
        ring
      have h' : θ i (t + n * (2 * π)) - (t + n * (2 * π)) = θ i t - t := (h.int_mul n) t
      linarith
    have e : θ i s = θ i (t + k * (2 * π)) := by
      rw [h]
      linarith
    exact ⟨k, by linarith [(strictMono_of_deriv_pos (hd i)).injective e]⟩

/-- **Tubes in other parameters of the same direction are isotopic to the given ones.** -/
theorem areIsotopicTubes_retime (hT : IsTubeSystem S T) (hθ : ∀ i, ContDiff ℝ ∞ (θ i))
    (hd : ∀ i t, 0 < deriv (θ i) t) (hp : ∀ i t, θ i (t + 2 * π) = θ i t + 2 * π) :
    AreIsotopicTubes S T fun i p => T i (θ i p.1, p.2) := by
  set χ := Real.smoothTransition
  refine ⟨fun u i p => T i ((1 - χ u) * p.1 + χ u * θ i p.1, p.2), fun i => ?_, fun u => ?_,
    by simp [χ], by simp [χ]⟩
  · have hu : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => χ q.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    have h : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ =>
        ((1 - χ q.1) * q.2.1 + χ q.1 * θ i q.2.1, q.2.2) :=
      (((contDiff_const.sub hu).mul contDiff_snd.fst).add
        (hu.mul ((hθ i).comp contDiff_snd.fst))).prodMk contDiff_snd.snd
    exact (hT.contMDiff i).comp (contMDiff_triple_of_contDiff h)
  · have h0 : 0 ≤ χ u := Real.smoothTransition.nonneg u
    have h1 : χ u ≤ 1 := Real.smoothTransition.le_one u
    refine isTubeSystem_retime hT (θ := fun i t => (1 - χ u) * t + χ u * θ i t)
      (fun i => (contDiff_const.mul contDiff_id).add (contDiff_const.mul (hθ i)))
      (fun i t => ?_) fun i t => ?_
    · have h : HasDerivAt (fun t => (1 - χ u) * t + χ u * θ i t)
          ((1 - χ u) * 1 + χ u * deriv (θ i) t) t :=
        ((hasDerivAt_id t).const_mul _).add
          (((hθ i).differentiable (by simp) t).hasDerivAt.const_mul _)
      rw [h.deriv]
      rcases h1.eq_or_lt with h | h
      · rw [h]
        linarith [hd i t]
      · nlinarith [mul_nonneg h0 (hd i t).le]
    · rw [hp]
      ring

/-- One tube in another parameter of its circle. -/
theorem areIsotopicTubes_update (hT : IsTubeSystem S T) (i : Fin m) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hd : ∀ t, 0 < deriv φ t) (hp : ∀ t, φ (t + 2 * π) = φ t + 2 * π) :
    IsTubeSystem S (update T i fun p => T i (φ p.1, p.2)) ∧
      AreIsotopicTubes S T (update T i fun p => T i (φ p.1, p.2)) := by
  set Φ : Fin m → ℝ → ℝ := update (fun _ => id) i φ
  have hΦ : ∀ k, ContDiff ℝ ∞ (Φ k) ∧ (∀ t, 0 < deriv (Φ k) t) ∧
      ∀ t, Φ k (t + 2 * π) = Φ k t + 2 * π := fun k => by
    rcases eq_or_ne k i with rfl | hk
    · rw [show Φ k = φ from update_self ..]
      exact ⟨hφ, hd, hp⟩
    · rw [show Φ k = id from update_of_ne hk ..]
      exact ⟨contDiff_id, fun t => by simp, fun t => rfl⟩
  have e : (update T i fun p => T i (φ p.1, p.2)) = fun k p => T k (Φ k p.1, p.2) := by
    funext k
    rcases eq_or_ne k i with rfl | hk
    · rw [update_self, show Φ k = φ from update_self ..]
    · rw [update_of_ne hk, show Φ k = id from update_of_ne hk ..]
      rfl
  rw [e]
  exact ⟨isTubeSystem_retime hT (fun k => (hΦ k).1) (fun k => (hΦ k).2.1) fun k => (hΦ k).2.2,
    areIsotopicTubes_retime hT (fun k => (hΦ k).1) (fun k => (hΦ k).2.1) fun k => (hΦ k).2.2⟩

end Links5.Cerf
