/-
Orientation under locally uniform limits.
-/
import Canon.Lemmas.Topology.LocalDegreeDichotomy
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Wirtinger
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Orientation of limits of homeomorphisms

A map which is continuous and injective near a point has local degree one there as soon as it is
a uniform limit of injective continuous maps of local degree one: on a small sphere its direction
is deformed along segments to that of a nearby approximant.

## Main results

* `LocalDegree.isOrientationPreservingAt_of_tendstoUniformlyOn`: local degree one passes to
  injective uniform limits.
* `MeasurableRiemann.isOrientationPreservingAt_of_normSq_lt`: a differentiable map of the plane
  with `‖∂̄f‖ < ‖∂f‖` has local degree one.
* `MeasurableRiemann.isOrientationPreservingAt_of_tendstoUniformlyOn_closedBall`: the form used
  for limits of quasiconformal diffeomorphisms of the plane.
-/

open Complex Filter Function Metric Set Topology
open scoped unitInterval

noncomputable section

namespace LocalDegree

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A uniform limit on a closed ball, injective and continuous there, of injective continuous
maps of local degree one at the centre has local degree one at the centre. -/
theorem isOrientationPreservingAt_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → E → E} {g : E → E} {x : E} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn g (closedBall x r)) (hi : InjOn g (closedBall x r))
    (hF : ∀ᶠ i in l, ContinuousOn (F i) (closedBall x r) ∧ InjOn (F i) (closedBall x r) ∧
      IsOrientationPreservingAt (F i) x)
    (hlim : TendstoUniformlyOn F g l (closedBall x r)) : IsOrientationPreservingAt g x := by
  set d : sphere (0 : E) 1 → E := fun u => g (x + r • (u : E)) - g x with hd
  have hdc : Continuous d := (hc.comp_continuous (by fun_prop) fun u =>
    add_smul_mem_closedBall x hr.le u).sub continuous_const
  obtain ⟨m, hm, hmd⟩ : ∃ m : ℝ, 0 < m ∧ ∀ u, m ≤ ‖d u‖ := by
    rcases isEmpty_or_nonempty (sphere (0 : E) 1) with he | he
    · exact ⟨1, one_pos, fun u => (IsEmpty.false u).elim⟩
    · obtain ⟨u₀, -, hu₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hdc.norm.continuousOn
      exact ⟨‖d u₀‖, norm_pos_iff.2 (sub_ne_zero_of_injOn hi hr Subset.rfl u₀), fun u =>
        isMinOn_iff.1 hu₀ u (mem_univ u)⟩
  obtain ⟨i, ⟨hic, hii, hiop⟩, hclose⟩ :=
    (hF.and (Metric.tendstoUniformlyOn_iff.1 hlim (m / 3) (by positivity))).exists
  obtain ⟨f', hf', hfid⟩ := exists_homotopic_id hic hii hiop hr Subset.rfl
  obtain ⟨f, hf⟩ := exists_sphereDir hc hi hr Subset.rfl
  set d' : sphere (0 : E) 1 → E := fun u => F i (x + r • (u : E)) - F i x with hd'
  have hd'c : Continuous d' := (hic.comp_continuous (by fun_prop) fun u =>
    add_smul_mem_closedBall x hr.le u).sub continuous_const
  have hnear : ∀ u, ‖d' u - d u‖ ≤ 2 * (m / 3) := fun u => by
    have h1 := hclose _ (add_smul_mem_closedBall x hr.le u)
    have h2 := hclose x (mem_closedBall_self hr.le)
    rw [dist_eq_norm, norm_sub_rev] at h1 h2
    calc ‖d' u - d u‖
        = ‖(F i (x + r • (u : E)) - g (x + r • (u : E))) - (F i x - g x)‖ := by
          simp only [hd, hd']; rw [sub_sub_sub_comm]
      _ ≤ 2 * (m / 3) := (norm_sub_le _ _).trans (by linarith)
  have hne : ∀ p : I × sphere (0 : E) 1, d p.2 + (p.1 : ℝ) • (d' p.2 - d p.2) ≠ 0 := by
    intro p h
    have h1 : ‖d p.2‖ = ‖(p.1 : ℝ) • (d' p.2 - d p.2)‖ :=
      (congrArg norm (eq_neg_of_add_eq_zero_left h)).trans (norm_neg _)
    rw [norm_smul, Real.norm_of_nonneg p.1.2.1] at h1
    have h2 : (p.1 : ℝ) * ‖d' p.2 - d p.2‖ ≤ 1 * (2 * (m / 3)) :=
      mul_le_mul p.1.2.2 (hnear p.2) (norm_nonneg _) zero_le_one
    linarith [hmd p.2]
  have hhom : f.Homotopic f' := by
    refine ⟨⟨direction.comp ⟨fun p => ⟨d p.2 + (p.1 : ℝ) • (d' p.2 - d p.2), hne p⟩,
      Continuous.subtype_mk (by fun_prop) _⟩, fun u => Subtype.ext ?_, fun u => Subtype.ext ?_⟩⟩
    · simp [coe_direction, hd, hf u]
    · simp [coe_direction, hd', hf' u]
  exact isOrientationPreservingAt_of_homotopic_id hc hi hr Subset.rfl hf (hhom.trans hfid)

end LocalDegree

namespace MeasurableRiemann

open StableMappingClass.Moduli

/-- A differentiable map of the plane with `‖∂̄f‖ < ‖∂f‖` has local degree one. -/
theorem isOrientationPreservingAt_of_normSq_lt {f : ℂ → ℂ} (hf : Differentiable ℝ f) {z : ℂ}
    (h : normSq (wirtingerBar f z) < normSq (wirtinger f z)) : IsOrientationPreservingAt f z := by
  refine isOrientationPreservingAt_of_hasFDerivAt (hf z).hasFDerivAt
    (Eventually.of_forall fun y => hf.continuous.continuousAt) ?_
  rw [det_fderiv]
  linarith

/-- An injective continuous map of the plane which is a uniform limit on discs of injective
differentiable maps with `‖∂̄f‖ < ‖∂f‖` has local degree one everywhere. -/
theorem isOrientationPreservingAt_of_tendstoUniformlyOn_closedBall {ι : Type*} {l : Filter ι}
    [l.NeBot] {F : ι → ℂ → ℂ} {g : ℂ → ℂ} (hc : Continuous g) (hi : Injective g)
    (hF : ∀ᶠ i in l, Differentiable ℝ (F i) ∧ Injective (F i) ∧
      ∀ z, normSq (wirtingerBar (F i) z) < normSq (wirtinger (F i) z))
    (hlim : ∀ T : ℝ, TendstoUniformlyOn F g l (closedBall 0 T)) (x : ℂ) :
    IsOrientationPreservingAt g x :=
  LocalDegree.isOrientationPreservingAt_of_tendstoUniformlyOn one_pos hc.continuousOn hi.injOn
    (hF.mono fun i hi' => ⟨hi'.1.continuous.continuousOn, hi'.2.1.injOn,
      isOrientationPreservingAt_of_normSq_lt hi'.1 (hi'.2.2 x)⟩)
    ((hlim (‖x‖ + 1)).mono fun y hy => mem_closedBall_zero_iff.2 <| by
      have := norm_le_norm_add_norm_sub' y x
      rw [mem_closedBall, dist_eq_norm] at hy
      linarith)

end MeasurableRiemann
