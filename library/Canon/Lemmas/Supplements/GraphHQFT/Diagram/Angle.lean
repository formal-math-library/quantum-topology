/-
The angle along a curve on the strands of a closed braid.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Drawn.Strand
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Curves on the strands of a closed braid

A curve that lies on the strands of a drawn closed braid stays on one strand, and its angle around
the axis is a continuous function.  If the curve does not meet itself, the angle is monotone.

## Main results

* `Supplements.GraphHQFT.exists_angle`: the angle along a curve on the strands.
* `Supplements.GraphHQFT.exists_monotone_angle`: it is monotone if the curve is injective.
-/

open Set Function
open Braid Braid.ClosedBraid
open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.SurgeryHQFT.Exact

noncomputable section

namespace Supplements.GraphHQFT

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The point of the strand `k` at the angle `θ`. -/
def strandPoint (k : Fin n) (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  spacePoint n (drawnPoint w k θ) θ

/-- A strand is continuous. -/
theorem continuous_strandPoint (k : Fin n) : Continuous (strandPoint w k) := by
  have h := (contDiff_drawnPoint w k).continuous
  unfold strandPoint spacePoint cyl pagePos
  fun_prop

/-- After full turns a strand is the one through the slot that it has reached. -/
theorem strandPoint_add (k : Fin n) (θ : ℝ) (j : ℤ) :
    strandPoint w k (θ + j * (2 * Real.pi)) = strandPoint w ((strandPerm w ^ j) k) θ := by
  rw [strandPoint, drawnPoint_add_int_mul, spacePoint_add_int_mul, strandPoint]

/-- Points on strands agree only on one strand and at one angle, up to full turns. -/
theorem strandPoint_eq_iff {k k' : Fin n} {θ θ' : ℝ} : strandPoint w k θ = strandPoint w k' θ' ↔
    ∃ j : ℤ, θ = θ' + j * (2 * Real.pi) ∧ (strandPerm w ^ j) k = k' := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨h', j, hj⟩ := eq_of_spacePoint_eq ((drawnPoint_re_mem w k θ).2.trans (by linarith))
      ((drawnPoint_re_mem w k' θ').2.trans_lt (by linarith)) h
    refine ⟨j, hj, ?_⟩
    rw [hj, drawnPoint_add_int_mul] at h'
    exact eq_of_drawnPoint_near w (θ := θ') (by rw [h']; norm_num) (by rw [h']; norm_num)
  · rintro ⟨j, rfl, rfl⟩
    exact strandPoint_add w k θ' j

variable {w}

/-- **A curve on the strands** stays on one of them, and its angle is continuous. -/
theorem exists_angle {g : ℝ → EuclideanSpace ℝ (Fin 3)} (hg : Continuous g)
    (h : ∀ t, ∃ k θ, g t = strandPoint w k θ) :
    ∃ (k : Fin n) (θ : ℝ → ℝ), Continuous θ ∧ ∀ t, g t = strandPoint w k (θ t) := by
  have hpi := Real.two_pi_pos
  choose k α hα using h
  -- the angle as an element of the circle
  let c : ℝ → ℂ := fun t => ⟨g t 0, g t 1⟩
  have hc (t : ℝ) : ∃ r : ℝ, 0 < r ∧
      c t = r * ((α t : Real.Angle).cos + (α t : Real.Angle).sin * Complex.I) := by
    refine ⟨n - (drawnPoint w (k t) (α t)).re, by
      linarith [(drawnPoint_re_mem w (k t) (α t)).2], ?_⟩
    simp only [c, hα t, strandPoint, spacePoint, cyl, pagePos, Real.Angle.cos_coe,
      Real.Angle.sin_coe]
    apply Complex.ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  have harg (t : ℝ) : (Complex.arg (c t) : Real.Angle) = α t := by
    obtain ⟨r, hr, h⟩ := hc t
    rw [h, Complex.arg_mul_cos_add_sin_mul_I_coe_angle hr]
  have hcont : Continuous fun t => (Complex.arg (c t) : Real.Angle) := by
    have hcc : Continuous c := by
      have : c = fun t => ((g t 0 : ℝ) : ℂ) + (g t 1 : ℝ) * Complex.I := by
        funext t
        apply Complex.ext <;> simp [c]
      rw [this]
      fun_prop
    refine continuous_iff_continuousAt.2 fun t => ?_
    refine (Complex.continuousAt_arg_coe_angle (x := c t) fun h0 => ?_).comp hcc.continuousAt
    obtain ⟨r, hr, h⟩ := hc t
    have h := h.symm.trans h0
    rw [mul_eq_zero, or_iff_right (by exact_mod_cast hr.ne')] at h
    have h₁ := congrArg Complex.re h
    have h₂ := congrArg Complex.im h
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin] at h₁ h₂
    have h := Real.cos_sq_add_sin_sq (α t)
    rw [h₁, h₂] at h
    norm_num at h
  -- a continuous choice of it
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ :=
    (AddCircle.isCoveringMap_coe (2 * Real.pi)).existsUnique_continuousMap_lifts
      ⟨fun t => (Complex.arg (c t) : Real.Angle), hcont⟩ 0 (α 0) (harg 0).symm
  have hθ (t : ℝ) : ∃ j : ℤ, α t = θ t + j * (2 * Real.pi) := by
    have h : (θ t : Real.Angle) = α t := (congrFun hθ t).trans (harg t)
    obtain ⟨j, hj⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h.symm
    exact ⟨j, by linear_combination hj⟩
  -- the curve stays on one strand
  have hk (t : ℝ) : ∃ k : Fin n, g t = strandPoint w k (θ t) := by
    obtain ⟨j, hj⟩ := hθ t
    exact ⟨(strandPerm w ^ j) (k t), by rw [hα, hj, strandPoint_add]⟩
  choose κ hκ using hk
  have hclosed (i : Fin n) : IsClosed (κ ⁻¹' {i}) := by
    have : κ ⁻¹' {i} = {t | g t = strandPoint w i (θ t)} := by
      ext t
      refine ⟨?_, fun h => ?_⟩
      · rintro rfl
        exact hκ t
      · obtain ⟨j, hj, h⟩ := (strandPoint_eq_iff w).1 ((hκ t).symm.trans h)
        obtain rfl : j = 0 := by
          have : (j : ℝ) * (2 * Real.pi) = 0 := by linarith
          exact_mod_cast (mul_eq_zero.1 this).resolve_right hpi.ne'
        simpa using h
    rw [this]
    exact isClosed_eq hg ((continuous_strandPoint w i).comp θ.continuous)
  have hκc : Continuous κ := continuous_iff_isClosed.2 fun s _ => by
    rw [← biUnion_of_singleton s, preimage_iUnion₂]
    exact s.toFinite.isClosed_biUnion fun i _ => hclosed i
  exact ⟨κ 0, θ, θ.continuous, fun t =>
    PreconnectedSpace.constant inferInstance hκc (x := t) (y := 0) ▸ hκ t⟩

/-- **A curve on the strands that does not meet itself** runs along its strand in one direction. -/
theorem exists_monotone_angle {g : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (hi : InjOn g (Icc a b))
    (h : ∀ t ∈ Icc a b, ∃ k θ, g t = strandPoint w k θ) :
    ∃ (k : Fin n) (θ : ℝ → ℝ), ContinuousOn θ (Icc a b) ∧
      (StrictMonoOn θ (Icc a b) ∨ StrictAntiOn θ (Icc a b)) ∧
        ∀ t ∈ Icc a b, g t = strandPoint w k (θ t) := by
  obtain ⟨k, θ, hθ, he⟩ := exists_angle (w := w) (g := fun t => g (projIcc a b hab t))
    (hg.domRestrict.comp continuous_projIcc) fun t => h _ (projIcc a b hab t).2
  have he' (t : ℝ) (ht : t ∈ Icc a b) : g t = strandPoint w k (θ t) := by
    simpa [projIcc_of_mem hab ht] using he t
  exact ⟨k, θ, hθ.continuousOn, hθ.continuousOn.strictMonoOn_of_injOn_Icc' hab fun s hs t ht e =>
    hi hs ht (by rw [he' s hs, he' t ht, e]), he'⟩

end Supplements.GraphHQFT

end
