/-
Primitives in time of families of smooth vectors.
-/
import Canon.Lemmas.Analysis.ParametricInterval
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Primitive

/-!
# Primitives of families in time

A family of paths of smooth vectors, which depends smoothly on the parameter and the time in every
order, has a primitive in time which does so too.  If the paths decay early, the primitive converges
there to a smooth vector.

## Main results

* `MonopoleFloer.exists_familyPrimitive`: the primitive.
* `MonopoleFloer.exists_tendsto_atBot_of_integrableOn`: its limits.
-/

open scoped ContDiff Topology
open Set Module Filter UniformSpace MeasureTheory
open FarTopology.InstantonClosed.Cylinder (inclusion_pow_embed_self)
open FurtherProofs.InstantonKnot (HasSmoothCore)
open SpectralFlow (SolvableOperator)

noncomputable section

namespace MonopoleFloer

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T} (hc : HasSmoothCore hT)
include hc

/-- **Primitives in time of smooth families** of smooth vectors. -/
theorem exists_familyPrimitive {w : ℝ × ℝ → S} (hw : ∀ n, ContDiff ℝ ∞ fun p => hT.embed n (w p)) :
    ∃ P : ℝ × ℝ → S, (∀ n, ContDiff ℝ ∞ fun p => hT.embed n (P p)) ∧
      ∀ n p, hT.embed n (P p) = ∫ r in (0 : ℝ)..p.2, hT.embed n (w (p.1, r)) := by
  have hi (n : ℕ) (p : ℝ × ℝ) : (hT.inclusion ^ n) (∫ r in (0 : ℝ)..p.2, hT.embed n (w (p.1, r))) =
      ∫ r in (0 : ℝ)..p.2, hT.embed 0 (w (p.1, r)) := by
    have h1 : Continuous fun r : ℝ => hT.embed n (w (p.1, r)) :=
      (hw n).continuous.comp (continuous_const.prodMk continuous_id)
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ (h1.intervalIntegrable _ _)]
    simp only [inclusion_pow_embed_self, SolvableOperator.embed_zero]
  choose P hP using fun p => hc _ fun n => ⟨_, hi n p⟩
  have hPe (n : ℕ) (p : ℝ × ℝ) : hT.embed n (P p) =
      ∫ r in (0 : ℝ)..p.2, hT.embed n (w (p.1, r)) :=
    hT.injective_inclusion_pow n (((inclusion_pow_embed_self hT n (P p)).trans (hP p)).trans
      (hi n p).symm)
  refine ⟨P, fun n => ?_, hPe⟩
  simp only [hPe]
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      p.2 • ∫ r in (0 : ℝ)..1, hT.embed n (w (p.1, p.2 * r)) :=
    contDiff_snd.smul (contDiffOn_univ.1 (ParametricInterval.contDiffOn_integral isOpen_univ
      (f := fun q : (ℝ × ℝ) × ℝ => hT.embed n (w (q.1.1, q.1.2 * q.2)))
        ((hw n).comp (by fun_prop)).contDiffOn))
  refine Eq.mp (congrArg (ContDiff ℝ ∞) (funext fun p => ?_)) h1
  have h2 := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun r => hT.embed n (w (p.1, r))) p.2
  rwa [mul_zero, mul_one] at h2

/-- Primitives of paths which are integrable at early times converge there. -/
theorem exists_tendsto_atBot_of_integrableOn {w : ℝ → S}
    (hw : ∀ n, IntegrableOn (fun t => hT.embed n (w t)) (Iic 0)) {P : ℝ → S}
    (hP : ∀ n t, hT.embed n (P t) = ∫ r in (0 : ℝ)..t, hT.embed n (w r)) :
    ∃ x : S, ∀ n, Tendsto (fun t => hT.embed n (P t)) atBot (𝓝 (hT.embed n x)) := by
  have hi (n : ℕ) : (hT.inclusion ^ n) (-∫ r in Iic 0, hT.embed n (w r)) =
      -∫ r in Iic 0, hT.embed 0 (w r) := by
    rw [map_neg, ← ContinuousLinearMap.integral_comp_comm _ (hw n)]
    simp only [inclusion_pow_embed_self, SolvableOperator.embed_zero]
  obtain ⟨x, hx⟩ := hc _ fun n => ⟨_, hi n⟩
  refine ⟨x, fun n => ?_⟩
  rw [hT.injective_inclusion_pow n (((inclusion_pow_embed_self hT n x).trans hx).trans (hi n).symm)]
  refine (intervalIntegral_tendsto_integral_Iic 0 (hw n) tendsto_id).neg.congr fun t => ?_
  rw [hP, intervalIntegral.integral_symm, neg_neg]
  rfl

end MonopoleFloer
