/-
The core curve of a band as a parametrized knot.
-/
import Canon.Knot.Basic
import Canon.Skein.FramedLink
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The core curve of a band

A band of a framed link is parametrised by the strip `ℝ × [-1, 1]`, of period `1` in the first
variable.  Its core curve, at the height `0`, is a smoothly embedded circle.  Read with the
circle as the real line modulo `2π`, it is a parametrized knot in the sense of `Knot.Link`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The core curve `x ↦ b i (x / 2π, 0)` of a band of a family of bands is a parametrized
knot. -/
theorem IsBandFamily.exists_coreKnot [IsManifold I ∞ M] [T2Space M]
    {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (i : Fin n) : ∃ K : Knot.Link I M 1, ∀ x, K 0 x = b i (x / (2 * Real.pi), 0) := by
  have hc : ContDiff ℝ ∞ fun x : ℝ => ((x / (2 * Real.pi), (0 : ℝ)) : ℝ × ℝ) :=
    (contDiff_id.div_const _).prodMk contDiff_const
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  refine ⟨{ toFun := fun _ x => b i (x / (2 * Real.pi), 0)
            contMDiff' := fun _ => (hb.1 i).comp hc.contMDiff
            periodic' := fun _ x => ?_
            mfderiv_ne_zero' := fun _ x => ?_
            injective' := fun j j' s t h => ⟨Subsingleton.elim j j', ?_⟩ }, fun x => rfl⟩
  · show b i ((x + 2 * Real.pi) / (2 * Real.pi), 0) = b i (x / (2 * Real.pi), 0)
    rw [add_div, div_self hpi]
    exact hb.2.1 i _ _
  · intro h0
    have hcd : HasDerivAt (fun x : ℝ => ((x / (2 * Real.pi), (0 : ℝ)) : ℝ × ℝ))
        (1 / (2 * Real.pi), 0) x :=
      (HasDerivAt.div_const (hasDerivAt_id x) (2 * Real.pi)).prodMk
        (hasDerivAt_const x (0 : ℝ))
    have hcm : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ)
        (fun x : ℝ => ((x / (2 * Real.pi), (0 : ℝ)) : ℝ × ℝ)) x
        (ContinuousLinearMap.toSpanSingleton ℝ ((1 / (2 * Real.pi), (0 : ℝ)) : ℝ × ℝ)) :=
      hcd.hasFDerivAt.hasMFDerivAt
    have hbm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (b i) (x / (2 * Real.pi), 0) :=
      (hb.1 i).mdifferentiableAt (by simp)
    have hcomp := (hbm.hasMFDerivAt.comp x hcm).mfderiv
    have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (x / (2 * Real.pi), 0)
        ((1 / (2 * Real.pi), (0 : ℝ)) : ℝ × ℝ) = 0 := by
      have h2 := DFunLike.congr_fun (hcomp.symm.trans h0) (1 : ℝ)
      change mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (x / (2 * Real.pi), 0)
        (ContinuousLinearMap.toSpanSingleton ℝ ((1 / (2 * Real.pi), (0 : ℝ)) : ℝ × ℝ)
          (1 : ℝ)) = 0 at h2
      rwa [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h2
    have hinj := hb.2.2.1 i (x / (2 * Real.pi)) 0 (by simp)
    have h3 : ((1 / (2 * Real.pi), (0 : ℝ)) : ℝ × ℝ) = 0 :=
      hinj (h1.trans (map_zero _).symm)
    exact absurd (congrArg Prod.fst h3) (one_div_ne_zero hpi)
  · obtain ⟨-, -, k, hk⟩ := hb.2.2.2.1 i i (s / (2 * Real.pi)) 0 (t / (2 * Real.pi)) 0
      (by simp) (by simp) h
    refine ⟨-k, ?_⟩
    have h4 : t = s + k * (2 * Real.pi) := by
      field_simp at hk
      linarith
    push_cast
    linarith

end Skein

end
