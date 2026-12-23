import Canon.Lemmas.Port.Manifold.Morse
import Canon.Lemmas.Port.TQFT.Bordism.Ends
import Canon.Lemmas.Port.Notions.TQFT.Disc
import Canon.Lemmas.Port.Notions.Manifold.Morse
import Canon.Lemmas.Port.Notions.TQFT.Bordism
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# The cap beside a strand

On a disjoint union critical points and Hessians are those of the parts. So the height of the
disc beside the height of the cylinder is an adapted Morse function with one critical point.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Port.Examples.CapStrand

open Port.Manifold Port.TQFT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] {a : M → ℝ} {b : M' → ℝ}

theorem isCriticalPoint_inl_iff (ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ a) (hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b)
    (x : M) : IsCriticalPoint I (Sum.elim a b) (Sum.inl x) ↔ IsCriticalPoint I a x := by
  have hF : MDifferentiableAt I 𝓘(ℝ, ℝ) (Sum.elim a b) (Sum.inl x) :=
    (ha.sumElim hb).contMDiffAt.mdifferentiableAt (by simp)
  have h : mfderiv I 𝓘(ℝ, ℝ) a x = mfderiv I 𝓘(ℝ, ℝ) (Sum.elim a b) (Sum.inl x) := by
    have hc := mfderiv_comp (I' := I) x hF ((ContMDiff.inl (n := ∞)).mdifferentiable (by simp) x)
    rw [Sum.elim_comp_inl] at hc
    refine hc.trans (ContinuousLinearMap.ext fun v ↦ ?_)
    exact congrArg (mfderiv I 𝓘(ℝ, ℝ) (Sum.elim a b) (Sum.inl x))
      (DFunLike.congr_fun (differential_inl (I := I) (M' := M') x) v)
  exact ⟨fun hx ↦ ⟨ha.contMDiffAt.mdifferentiableAt (by simp), h.trans hx.2⟩,
    fun hx ↦ ⟨hF, h.symm.trans hx.2⟩⟩

theorem isCriticalPoint_inr_iff (ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ a) (hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b)
    (x : M') : IsCriticalPoint I (Sum.elim a b) (Sum.inr x) ↔ IsCriticalPoint I b x := by
  have hF : MDifferentiableAt I 𝓘(ℝ, ℝ) (Sum.elim a b) (Sum.inr x) :=
    (ha.sumElim hb).contMDiffAt.mdifferentiableAt (by simp)
  have h : mfderiv I 𝓘(ℝ, ℝ) b x = mfderiv I 𝓘(ℝ, ℝ) (Sum.elim a b) (Sum.inr x) := by
    have hc := mfderiv_comp (I' := I) x hF ((ContMDiff.inr (n := ∞)).mdifferentiable (by simp) x)
    rw [Sum.elim_comp_inr] at hc
    refine hc.trans (ContinuousLinearMap.ext fun v ↦ ?_)
    exact congrArg (mfderiv I 𝓘(ℝ, ℝ) (Sum.elim a b) (Sum.inr x))
      (DFunLike.congr_fun (differential_inr (I := I) (M := M) x) v)
  exact ⟨fun hx ↦ ⟨hb.contMDiffAt.mdifferentiableAt (by simp), h.trans hx.2⟩,
    fun hx ↦ ⟨hF, h.symm.trans hx.2⟩⟩

theorem isMorseFunction_sumElim (ha : IsMorseFunction I a) (hb : IsMorseFunction I b) :
    IsMorseFunction I (Sum.elim a b) := by
  refine ⟨ha.1.sumElim hb.1, ?_⟩
  rintro (x | x) hx
  · obtain ⟨hi, -, -, hu⟩ := ha.2 x ((isCriticalPoint_inl_iff ha.1 hb.1 x).1 hx)
    have : Nonempty H := nonempty_of_chartedSpace x
    refine ⟨?_, (ha.1.sumElim hb.1).contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top), hx,
      fun u h ↦ hu u fun v ↦ ?_⟩
    · simpa [ModelWithCorners.IsInteriorPoint, extChartAt, ChartedSpace.sum_chartAt_inl,
          Sum.inl_injective.extend_apply] using hi
    · refine Eq.trans ?_ (h v)
      simp [chartHessian, extChartAt, ChartedSpace.sum_chartAt_inl, Sum.inl_injective.extend_apply,
          Function.comp_def]
  · obtain ⟨hi, -, -, hu⟩ := hb.2 x ((isCriticalPoint_inr_iff ha.1 hb.1 x).1 hx)
    have : Nonempty H := nonempty_of_chartedSpace x
    refine ⟨?_, (ha.1.sumElim hb.1).contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top), hx,
      fun u h ↦ hu u fun v ↦ ?_⟩
    · simpa [ModelWithCorners.IsInteriorPoint, extChartAt, ChartedSpace.sum_chartAt_inr,
          Sum.inr_injective.extend_apply] using hi
    · refine Eq.trans ?_ (h v)
      simp [chartHessian, extChartAt, ChartedSpace.sum_chartAt_inr, Sum.inr_injective.extend_apply,
          Function.comp_def]

/-- The height on the cylinder over the circle. -/
def coord (p : Circle × Icc (0 : ℝ) 1) : ℝ := p.2

end Port.Examples.CapStrand
