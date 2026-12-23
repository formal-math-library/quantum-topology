/-
Rigid solutions between monopoles with labels are trajectories with labels.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ConstantPerturbation
import Canon.Lemmas.MonopoleFloer.Levels.DegreeExists
import Canon.Lemmas.MonopoleFloer.Levels.RigidValue
import Canon.Lemmas.MonopoleFloer.Limits.Energy
import Canon.Lemmas.MonopoleFloer.Lines.LabelLimits
import Canon.Lemmas.MonopoleFloer.Lines.LabelledFlow
import Canon.Lemmas.SeibergWitten.VortexSurface.RigidLine

/-!
# Rigid solutions and labels

A rigid solution for a one-form that does not move is a trajectory of monopole Floer theory. If its
ends have labels, its energy is bounded by the level of the first one.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine.isLabelledFlow`
-/

open MonopoleFloer Set

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {Λ : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {w : ℝ → D.Slice → Fin 3 → ℝ}
  {κ a δ E E' : ℝ} {f : ℝ → ℝ}

/-- **Rigid solutions for a one-form that rests** are trajectories with the labels of their ends,
and their energy is bounded by the level of the labels. -/
theorem IsRigidLine.isLabelledFlow {c : D.Slice → Fin 3 → ℝ} (hc : D.perturbation = fun _ => (c, 0))
    {t S : ℝ} {m : ℕ} {b : Fin m → ℝ → ℝ} {η : Fin m → D.Slice → Fin 3 → ℝ}
    {x y : MonopoleFloer.Field D.Slice} {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : D.IsRigidLine (fun _ => w t) S b η x y z) (h : D.IsClusterLabelling lab w κ f a δ E)
    (hκ : 0 < κ) (hδ : δ ≤ 1) (hE : 4 * ((a + 2) / κ) ≤ E') (ht : t ∈ Icc 0 1)
    {l l' : GradedLabel A} (hx : x ∈ lab l) (hy : y ∈ lab l') (hl : A l.label ≤ a) :
    D.IsLabelledFlow lab (fun _ => (w t, 0)) E' l l' z := by
  let B := D.perturb (h.isTame t)
  have hxB := hz.isNondegenerate_left.1.toIsStationary
  have hyB := hz.isNondegenerate_right.1.toIsStationary
  have hxs := hxB.smooth
  have hys := hyB.smooth
  have hf : IsFlowLine B.isLocalFrameOn B.field B.perturbation x y z :=
    ⟨hz.isMovingLine.smooth, hz.isMovingLine.flow, hz.isMovingLine.tendsto_atBot, hz.tendsto_atTop⟩
  have hlab := h.isLabelling
  refine ⟨⟨hf.smooth, fun t _ => hf.flow t⟩, fun s t' hst => ?_,
    hlab.eventually_mem hf.smooth hxs hf.tendsto_atBot hx,
    hlab.eventually_mem hf.smooth hys hf.tendsto_atTop hy⟩
  have h1 (τ : ℝ) : fieldNorm D.frame 0 (timeDeriv 1 z τ) =
      fieldNorm D.frame 0 (gradient D.isLocalFrameOn D.field (fun _ => (w t, 0)) (z τ)) := by
    rw [hf.flow]
    simp [fieldNorm, derivNormSq]
    rfl
  simp only [h1]
  refine (integral_gradient_le (D := B) hxs hys hf hst).trans ?_
  obtain ⟨i, hi⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := D) hxs)
  obtain ⟨j, hj⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := D) hys)
  have h2 : i - j = m := by
    rw [HasDegree.sub_eq_flow hi hj hxs hys, ← hz.flow_eq]
    exact (flow_eq_of_const hc _ hxs hys).symm
  have h3 := (abs_le.1 (h.abs_level_sub_le ht hxB (zeroPart_mem_symmOps hxs) (by simp) hi hx)).2
  have h4 := h.neg_one_le ht hyB (zeroPart_mem_symmOps hys) (by simp) hj
  have h5 : (0 : ℝ) ≤ κ * (2 * Real.pi ^ 2 * (i - j)) := by
    have : (i - j : ℝ) = m := by exact_mod_cast h2
    rw [this]
    positivity
  refine (mul_le_mul_of_nonneg_left ?_ zero_le_four).trans hE
  rw [le_div_iff₀ hκ]
  simp only [value] at h3 h4
  linarith

end FurtherProofs.MonopoleKnot.SliceDatum
