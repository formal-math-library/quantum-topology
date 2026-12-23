/-
Points moved along a vector by supported families.
-/
import Mathlib.Analysis.Normed.Module.HahnBanach
import Canon.Lemmas.Manifold.SupportedHomogeneity

/-!
# Moving a point along a vector

A point of an open set of a finite-dimensional real vector space is moved by each small vector by a
family supported in the set which moves every point along this vector, so that it keeps each
subspace that contains the vector.

## Main results

* `Manifold.eventually_exists_isSupportedFamily_add`
-/

open Set Function Metric Filter
open scoped ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {U : Set E}

/-- **Moving a point along a vector.**  A point of an open set is moved by each small vector by a
family supported in the set which moves all points along this vector. -/
theorem eventually_exists_isSupportedFamily_add (hU : IsOpen U) {x : E} (hx : x ∈ U) :
    ∀ᶠ v in 𝓝 (0 : E), ∃ Θ, IsSupportedFamily U Θ ∧ Θ 1 x = x + v ∧
      ∀ t z, ∃ a : ℝ, Θ t z = z + a • v := by
  obtain ⟨R, hR, hRU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  obtain ⟨r, hr, hrR⟩ : ∃ r > 0, r + r = R := ⟨R / 2, half_pos hR, add_halves R⟩
  filter_upwards [ball_mem_nhds (0 : E) hr] with v hv
  rcases eq_or_ne v 0 with rfl | hv0
  · exact ⟨fun _ z => z, .refl U, (add_zero x).symm, fun _ z => ⟨0, by simp⟩⟩
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  obtain ⟨f, hf, hfv⟩ := exists_dual_vector ℝ v hn.ne'
  have hfv' : f v = ‖v‖ := by simpa using hfv
  obtain ⟨φ, hφ, hφv⟩ := exists_isSupportedFamily_apply_eq (U := Ioo (-r) r) isOpen_Ioo
    isPreconnected_Ioo (x := 0) (y := ‖v‖) ⟨by linarith, hr⟩
      ⟨by linarith, by simpa using hv⟩
  obtain ⟨h1, h2, ⟨φ', h3, h4⟩, C, hC, hCr, hid⟩ := hφ
  let β : ContDiffBump (0 : E) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  -- the part of a vector across `v`
  let p (z : E) : E := z - x - (f (z - x) / ‖v‖) • v
  have hp (z : E) (a : ℝ) : p (z + a • v) = p z := by
    simp only [p, add_sub_right_comm, map_add, map_smul, hfv', smul_eq_mul, add_div,
      mul_div_cancel_right₀ _ hn.ne', add_smul]
    abel
  let g (ψ : ℝ → ℝ → ℝ) (t : ℝ) (z : E) : E :=
    z + ((ψ (t * β (p z)) (f (z - x)) - f (z - x)) / ‖v‖) • v
  have hg {ψ : ℝ → ℝ → ℝ} (hψ : ContDiff ℝ ∞ (uncurry ψ)) : ContDiff ℝ ∞ (uncurry (g ψ)) := by
    have h5 : ContDiff ℝ ∞ fun q : ℝ × E => f (q.2 - x) :=
      f.contDiff.comp (contDiff_snd.sub contDiff_const)
    have h6 : ContDiff ℝ ∞ fun q : ℝ × E => β (p q.2) :=
      β.contDiff.comp ((contDiff_snd.sub contDiff_const).sub ((h5.div_const _).smul contDiff_const))
    exact contDiff_snd.add ((((hψ.comp ((contDiff_fst.mul h6).prodMk h5)).sub h5).div_const
      _).smul contDiff_const)
  have hgg {ψ ψ' : ℝ → ℝ → ℝ} (h : ∀ t y, ψ' t (ψ t y) = y) (t : ℝ) (z : E) :
      g ψ' t (g ψ t z) = z := by
    have h5 : f (g ψ t z - x) = ψ (t * β (p z)) (f (z - x)) := by
      simp only [g, add_sub_right_comm, map_add, map_smul, hfv', smul_eq_mul,
        div_mul_cancel₀ _ hn.ne']
      ring
    have h6 : p (g ψ t z) = p z := hp _ _
    change g ψ t z + ((ψ' (t * β (p (g ψ t z))) (f (g ψ t z - x)) - f (g ψ t z - x)) / ‖v‖) • v = z
    rw [h5, h6, h, add_assoc, ← add_smul, ← add_div]
    simp
  have hb {z : E} (h5 : f (z - x) ∈ C) (h6 : p z ∈ closedBall 0 r) : z ∈ closedBall x R := by
    rw [mem_closedBall_zero_iff] at h6
    rw [mem_closedBall, dist_eq_norm, ← hrR]
    have h7 : z - x = p z + (f (z - x) / ‖v‖) • v := (sub_add_cancel _ _).symm
    have h8 : ‖(f (z - x) / ‖v‖) • v‖ = |f (z - x)| := by
      rw [norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ hn.ne', Real.norm_eq_abs]
    exact (h7 ▸ norm_add_le _ _).trans (add_le_add h6 (h8 ▸ (abs_lt.2 (hCr h5)).le))
  refine ⟨g φ, ⟨hg h1, fun z => by simp [g, h2], ⟨g φ', hg h3, fun t z =>
    ⟨hgg (fun t y => (h4 t y).1) t z, hgg (fun t y => (h4 t y).2) t z⟩⟩,
    {z | f (z - x) ∈ C ∧ p z ∈ closedBall 0 r}, ?_, ?_, fun t z hz => ?_⟩, ?_, fun t z => ⟨_, rfl⟩⟩
  · refine (isCompact_closedBall x R).of_isClosed_subset ?_ fun z hz => hb hz.1 hz.2
    exact (hC.isClosed.preimage (by fun_prop)).inter (isClosed_closedBall.preimage (by fun_prop))
  · exact fun z hz => hRU (hb hz.1 hz.2)
  · have h5 : φ (t * β (p z)) (f (z - x)) = f (z - x) := by
      by_cases h6 : f (z - x) ∈ C
      · rw [β.zero_of_le_dist (not_le.1 fun h7 => hz ⟨h6, h7⟩).le, mul_zero, h2]
      · exact hid _ _ h6
    change z + ((φ (t * β (p z)) (f (z - x)) - f (z - x)) / ‖v‖) • v = z
    rw [h5, sub_self, zero_div, zero_smul, add_zero]
  · have h5 : β 0 = 1 := β.one_of_mem_closedBall (mem_closedBall_self β.rIn_pos.le)
    simp [g, p, h5, hφv, hn.ne']

end Manifold
