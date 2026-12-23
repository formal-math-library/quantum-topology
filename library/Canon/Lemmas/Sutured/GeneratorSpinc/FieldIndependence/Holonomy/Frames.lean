/-
Positive frames carried to a level along the orbits.
-/
import Canon.Lemmas.Sutured.GeneratorSpinc.FlowFrame
import Canon.Lemmas.Sutured.DiagramOfField.SlabCoordinates

/-!
# Frames at the crossing points

The differential of the crossing point of a level is that of a time map up to multiples of the
field, so with the field in front it keeps positive frames.  Two vectors on which one linear form
is positive complete the same pairs of its kernel to positive frames.

## Main results

* `Sutured.IsHeightFlow.isPositiveFrame_levelPoint`.
* `Sutured.isPositiveFrame_congr_kernel`, `Sutured.apply_pos_of_isPositiveFrame`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Module

noncomputable section

namespace Sutured

/-- Three-space, the model of the tangent spaces. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Cramer's rule for a linear form which vanishes on two of three vectors. -/
theorem spaceDet_mul_apply (l : E3 →L[ℝ] ℝ) (u u' x y : E3) (hx : l x = 0) (hy : l y = 0) :
    spaceDet ![u, x, y] * l u' = spaceDet ![u', x, y] * l u := by
  have hv : spaceDet ![u, x, y] • u' = spaceDet ![u', x, y] • u + spaceDet ![u, u', y] • x +
      spaceDet ![u, x, u'] • y := by
    refine PiLp.ext fun i => ?_
    simp [spaceDet, Basis.det_apply, Matrix.det_fin_three, Basis.toMatrix_apply]
    fin_cases i <;> simp <;> ring
  simpa [hx, hy] using congrArg l hv

/-- Adding multiples of the first vector to the others keeps the determinant. -/
theorem spaceDet_add_multiples (u x y : E3) (s t : ℝ) :
    spaceDet ![u, s • u + x, t • u + y] = spaceDet ![u, x, y] := by
  simp [spaceDet, Basis.det_apply, Matrix.det_fin_three, Basis.toMatrix_apply]
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {o : Manifold.Orientation (𝓡∂ 3) M}

/-- A linear form is positive on the first vectors of two positive frames together, if it
vanishes on the other two. -/
theorem apply_pos_of_isPositiveFrame {p : M} {u u' x y : TangentSpace (𝓡∂ 3) p}
    (l : TangentSpace (𝓡∂ 3) p →L[ℝ] ℝ) (hu : 0 < l u) (hx : l x = 0) (hy : l y = 0)
    (h : IsPositiveFrame o p ![u, x, y]) (h' : IsPositiveFrame o p ![u', x, y]) : 0 < l u' := by
  rw [isPositiveFrame_iff_det] at h h'
  have hd : frameDet ![u, x, y] * l u' = frameDet ![u', x, y] * l u :=
    spaceDet_mul_apply l u u' x y hx hy
  have h2 : 0 < o.sign spaceBasis.orientation p * frameDet ![u, x, y] * l u' := by
    rw [mul_assoc, hd, ← mul_assoc]
    exact mul_pos h' hu
  exact pos_of_mul_pos_right h2 h.le

/-- Two vectors on which a linear form is positive complete the same pairs of its kernel. -/
theorem isPositiveFrame_congr_kernel {p : M} {u u' x y : TangentSpace (𝓡∂ 3) p}
    (l : TangentSpace (𝓡∂ 3) p →L[ℝ] ℝ) (hu : 0 < l u) (hu' : 0 < l u') (hx : l x = 0)
    (hy : l y = 0) (h : IsPositiveFrame o p ![u, x, y]) : IsPositiveFrame o p ![u', x, y] := by
  rw [isPositiveFrame_iff_det] at h ⊢
  have hd : frameDet ![u, x, y] * l u' = frameDet ![u', x, y] * l u :=
    spaceDet_mul_apply l u u' x y hx hy
  have h2 : 0 < o.sign spaceBasis.orientation p * frameDet ![u', x, y] * l u := by
    rw [mul_assoc, ← hd, ← mul_assoc]
    exact mul_pos h hu'
  exact pos_of_mul_pos_left h2 hu.le

variable [T2Space M] [CompactSpace M] {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ}
  {Θ : ℝ → M → M} {c : ℝ} {q : M}

namespace IsHeightFlow

variable (h : IsHeightFlow v g Θ)
include h

/-- The time maps carry the field to itself. -/
theorem mfderiv_time_field (hq : q ∈ (𝓡∂ 3).interior M) (t : ℝ) :
    mfderiv (𝓡∂ 3) (𝓡∂ 3) (Θ t) q (v q) = v (Θ t q) := by
  have hd : HasMFDerivAt (𝓡∂ 3) (𝓡∂ 3) (Θ t) (Θ 0 q) (mfderiv (𝓡∂ 3) (𝓡∂ 3) (Θ t) q) := by
    rw [h.map_zero]
    exact ((h.contMDiffAt_time t hq).mdifferentiableAt (by simp)).hasMFDerivAt
  have h1 := hd.comp 0 (h.isMIntegralCurve q 0)
  have h2 := (h.isMIntegralCurve q).comp_add t 0
  rw [show Θ t ∘ (fun s => Θ s q) = (fun s => Θ s q) ∘ (· + t) from funext fun s => by
    simp [comp_apply, ← h.map_add, add_comm]] at h1
  have h3 : (show E3 from mfderiv (𝓡∂ 3) (𝓡∂ 3) (Θ t) q ((1 : ℝ) • v (Θ 0 q))) =
      (1 : ℝ) • (show E3 from v (Θ (0 + t) q)) :=
    DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) (1 : ℝ)
  simp only [one_smul] at h3
  rw [h.map_zero, zero_add] at h3
  exact h3.trans (one_smul ℝ (v (Θ t q)))

/-- The differential of the crossing point. -/
theorem mfderiv_levelPoint_apply (hqi : q ∈ (𝓡∂ 3).interior M) (hq : v q ≠ 0)
    (hex : ∃ t, g (Θ t q) = c) (u : TangentSpace (𝓡∂ 3) q) :
    (show E3 from mfderiv (𝓡∂ 3) (𝓡∂ 3) (levelPoint g Θ c) q u) =
      (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (levelTime g Θ c) q u) •
          (show E3 from v (levelPoint g Θ c q)) +
        (show E3 from mfderiv (𝓡∂ 3) (𝓡∂ 3) (Θ (levelTime g Θ c q)) q u) := by
  set τ := levelTime g Θ c q
  have hτ : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (levelTime g Θ c) q :=
    (h.contMDiffAt_levelTime hqi hq hex).mdifferentiableAt (by simp)
  have hΘ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) (fun p : ℝ × M => Θ p.1 p.2) (τ, q) :=
    (h.contMDiffAt_flow hqi).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp_apply (f := fun p => (levelTime g Θ c p, id p)) q hΘ
    (hτ.prodMk (mdifferentiableAt_id (I := 𝓡∂ 3) (x := q))) u
  rw [hτ.mfderiv_prod mdifferentiableAt_id, mfderiv_id] at h1
  refine h1.trans ((mfderiv_prod_eq_add_apply hΘ).trans ?_)
  refine congrArg₂ (· + ·) ?_ rfl
  rw [(h.isMIntegralCurve q τ).mfderiv]
  rfl

/-- The crossing point of the field's own line does not move. -/
theorem isPositiveFrame_levelPoint (hqi : q ∈ (𝓡∂ 3).interior M) (hq : v q ≠ 0)
    (hex : ∃ t, g (Θ t q) = c) {x y : TangentSpace (𝓡∂ 3) q}
    (hp : IsPositiveFrame o q ![v q, x, y]) :
    IsPositiveFrame o (levelPoint g Θ c q) ![v (levelPoint g Θ c q),
      mfderiv (𝓡∂ 3) (𝓡∂ 3) (levelPoint g Θ c) q x,
      mfderiv (𝓡∂ 3) (𝓡∂ 3) (levelPoint g Θ c) q y] := by
  set z := levelPoint g Θ c q
  have h1 : IsPositiveFrame o z ![v z, (show E3 from mfderiv (𝓡∂ 3) (𝓡∂ 3)
      (Θ (levelTime g Θ c q)) q x), (show E3 from mfderiv (𝓡∂ 3) (𝓡∂ 3)
      (Θ (levelTime g Θ c q)) q y)] := by
    refine (isPositiveFrame_congr rfl fun i => ?_).1
      (h.isPositiveFrame_mfderiv_time hqi hp (levelTime g Θ c q))
    fin_cases i
    · exact h.mfderiv_time_field hqi _
    all_goals rfl
  rw [isPositiveFrame_iff_det] at h1 ⊢
  refine h1.trans_eq (congrArg _ ?_)
  show spaceDet _ = spaceDet ![(show E3 from v z),
    (show E3 from mfderiv (𝓡∂ 3) (𝓡∂ 3) (levelPoint g Θ c) q x),
    (show E3 from mfderiv (𝓡∂ 3) (𝓡∂ 3) (levelPoint g Θ c) q y)]
  rw [h.mfderiv_levelPoint_apply hqi hq hex x, h.mfderiv_levelPoint_apply hqi hq hex y,
    spaceDet_add_multiples]
  rfl

/-- The crossing points are tangent to their level. -/
theorem mfderiv_height_levelPoint (hqi : q ∈ (𝓡∂ 3).interior M) (hq : v q ≠ 0)
    (hex : ∃ t, g (Θ t q) = c) (u : TangentSpace (𝓡∂ 3) q) :
    (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g (levelPoint g Θ c q)
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) (levelPoint g Θ c) q u)) = 0 := by
  have he : g ∘ levelPoint g Θ c =ᶠ[𝓝 q] fun _ => c :=
    (h.eventually_levelTime_mem hq hex one_pos).mono fun x hx => height_levelPoint hx.1
  have h1 := mfderiv_comp_apply q ((h.contMDiff_height _).mdifferentiableAt (by simp))
    ((h.contMDiffAt_flow_levelTime hqi hq hex).mdifferentiableAt (by simp)) u
  refine h1.symm.trans ?_
  show (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (g ∘ levelPoint g Θ c) q) u = 0
  rw [he.mfderiv_eq, mfderiv_const]
  rfl

end IsHeightFlow

end Sutured

end
