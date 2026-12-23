/-
Primitives in the time of families of smooth vectors.
-/
import Canon.Lemmas.Diagram.RegularHomotopy
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Primitive

/-!
# Primitives of families in a scale of Hilbert spaces

Let paths of smooth vectors depend on parameters, smoothly in every order of a scale of Hilbert
spaces.  Then so do their primitives in the time.  If a path decays exponentially at `-∞` in every
order, then its primitive converges there.

## Main results

* `RefinedNotions.exists_familyPrimitive`: the primitives.
* `RefinedNotions.exists_tendsto_atBot_embed`: their limits.
-/

open Set Module Filter Topology UniformSpace MeasureTheory
open FarTopology.InstantonClosed.Cylinder (inclusion_pow_embed_self)
open FurtherProofs.InstantonKnot (HasSmoothCore)
open scoped ContDiff
open SpectralFlow (SolvableOperator)

noncomputable section

namespace RefinedNotions

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T} (hc : HasSmoothCore hT)

include hc

/-- **Primitives in the time** of a family which is smooth in every order. -/
theorem exists_familyPrimitive {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {w : P → ℝ → S} (hw : ∀ n, ContDiff ℝ ∞ fun p : P × ℝ => hT.embed n (w p.1 p.2)) :
    ∃ g : P → ℝ → S, (∀ n, ContDiff ℝ ∞ fun p : P × ℝ => hT.embed n (g p.1 p.2)) ∧
      (∀ x, g x 0 = 0) ∧
        ∀ n x t, HasDerivAt (fun r => hT.embed n (g x r)) (hT.embed n (w x t)) t := by
  have hct (n : ℕ) (x : P) : Continuous fun t => hT.embed n (w x t) :=
    (hw n).continuous.comp (Continuous.prodMk_right x)
  have h1 (n : ℕ) (x : P) (t : ℝ) : (hT.inclusion ^ n) (∫ r in (0 : ℝ)..t, hT.embed n (w x r)) =
      ∫ r in (0 : ℝ)..t, hT.embed 0 (w x r) := by
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ ((hct n x).intervalIntegrable _ _)]
    simp only [inclusion_pow_embed_self, SolvableOperator.embed_zero]
  choose g hg using fun x t => hc (∫ r in (0 : ℝ)..t, hT.embed 0 (w x r)) fun n => ⟨_, h1 n x t⟩
  have hgn (n : ℕ) (x : P) (t : ℝ) : hT.embed n (g x t) = ∫ r in (0 : ℝ)..t, hT.embed n (w x r) :=
    hT.injective_inclusion_pow n (((inclusion_pow_embed_self hT n (g x t)).trans (hg x t)).trans
      (h1 n x t).symm)
  refine ⟨g, fun n => ?_, fun x => hT.embed_injective 0 ?_, fun n x t => ?_⟩
  · simp only [hgn]
    exact Diagram.RegularHomotopy.contDiff_primitive (f := fun x r => hT.embed n (w x r)) (hw n) 0
  · rw [hgn, intervalIntegral.integral_same, map_zero]
  · simp only [hgn]
    exact ((hct n x).integral_hasStrictDerivAt 0 t).hasDerivAt

/-- **Primitives converge** at `-∞` if their derivatives decay exponentially in every order. -/
theorem exists_tendsto_atBot_embed {g w : ℝ → S} (hw : ∀ n, Continuous fun t => hT.embed n (w t))
    (hg : ∀ n t, HasDerivAt (fun r => hT.embed n (g r)) (hT.embed n (w t)) t) {r : ℝ} (hr : 0 < r)
    (h : ∀ n, ∃ C, ∀ t ≤ 0, ‖hT.embed n (w t)‖ ≤ C * Real.exp (r * t)) :
    ∃ x : S, ∀ n, Tendsto (fun t => hT.embed n (g t)) atBot (𝓝 (hT.embed n x)) := by
  have hi (n : ℕ) : IntegrableOn (fun t => hT.embed n (w t)) (Iic 0) := by
    obtain ⟨C, hC⟩ := h n
    refine Integrable.mono' ((integrableOn_exp_mul_Iic hr 0).const_mul C)
      (hw n).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Iic).2 (ae_of_all _ hC))
  have h1 (n : ℕ) := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Iic (a := 0)
    (fun t _ => hg n t) (hi n)
  set L : ℕ → Completion S := fun n => limUnder atBot fun t => hT.embed n (g t)
  have h2 (n : ℕ) : (hT.inclusion ^ n) (L n) = L 0 := by
    have h3 := ((hT.inclusion ^ n).continuous.tendsto _).comp (h1 n)
    simp only [Function.comp_def, inclusion_pow_embed_self] at h3
    exact tendsto_nhds_unique h3 (h1 0)
  obtain ⟨x, hx⟩ := hc (L 0) fun n => ⟨L n, h2 n⟩
  refine ⟨x, fun n => ?_⟩
  rw [hT.injective_inclusion_pow n (((inclusion_pow_embed_self hT n x).trans hx).trans (h2 n).symm)]
  exact h1 n

end RefinedNotions
