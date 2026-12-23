import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# The zeros of a function across a line as a graph

A smooth function of a point and a number with non-zero derivative in the number at a zero has its
zeros nearby on the graph of a function that is smooth near the point.

## Main results

* `Canon.exists_graph_zeros`
-/

open Set Filter Topology
open scoped ContDiff

namespace Canon

/-- Near a zero at which it rises or falls in the last variable, the zeros of a smooth function are
the graph of a function that is smooth on a neighbourhood. -/
theorem exists_graph_zeros {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E × ℝ → ℝ} {u : E × ℝ} {V : Set (E × ℝ)} (hV : IsOpen V) (hu : u ∈ V)
    (hf : ContDiffOn ℝ ∞ f V) (h0 : f u = 0) (hd : fderiv ℝ f u (0, 1) ≠ 0) :
    ∃ ψ : E → ℝ, ψ u.1 = u.2 ∧ (∀ᶠ q in 𝓝 u.1, ContDiffAt ℝ ∞ ψ q ∧ f (q, ψ q) = 0) ∧
      ∀ᶠ v in 𝓝 u, f v = 0 → ψ v.1 = v.2 := by
  have hat : ∀ v ∈ V, ContDiffAt ℝ ∞ f v := fun v hv => hf.contDiffAt (hV.mem_nhds hv)
  have hinv : ∀ v, fderiv ℝ f v (0, 1) ≠ 0 →
      (fderiv ℝ f v ∘L .inr ℝ E ℝ).IsInvertible := fun v hv => by
    set c := fderiv ℝ f v (0, 1)
    exact ⟨(LinearEquiv.smulOfNeZero ℝ ℝ c hv).toContinuousLinearEquiv,
      ContinuousLinearMap.ext_ring (by simp [c])⟩
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  set ψ := (hat u hu).implicitFunction hn (hinv u hd)
  have hψu : ψ u.1 = u.2 := (hat u hu).implicitFunction_apply_self hn (hinv u hd)
  have hψ : ContDiffAt ℝ 1 ψ u.1 :=
    ((hat u hu).contDiffAt_implicitFunction hn (hinv u hd)).of_le (by simp)
  have heq := (hat u hu).eventually_apply_eq_iff_implicitFunction hn (hinv u hd)
  have hzero := (hat u hu).eventually_apply_implicitFunction hn (hinv u hd)
  rw [h0] at heq hzero
  refine ⟨ψ, hψu, ?_, heq.mono fun v hv h => hv.1 h⟩
  have hc : ContinuousAt (fun q => (q, ψ q)) u.1 := continuousAt_id.prodMk hψ.continuousAt
  have hgood : ∀ᶠ v in 𝓝 u, v ∈ V ∧ fderiv ℝ f v (0, 1) ≠ 0 :=
    (hV.eventually_mem hu).and ((((hf.continuousOn_fderiv_of_isOpen hV (by simp)).continuousAt
      (hV.mem_nhds hu)).clm_apply continuousAt_const).eventually_ne hd)
  have hgood' : ∀ᶠ q in 𝓝 u.1, (q, ψ q) ∈ V ∧ fderiv ℝ f (q, ψ q) (0, 1) ≠ 0 :=
    (hc.tendsto.mono_right (le_of_eq (by rw [hψu]))).eventually hgood
  filter_upwards [hgood', hzero.eventually_nhds, hψ.eventually (by simp),
    hzero] with q ⟨hqV, hqd⟩ hqz hqψ hq0
  refine ⟨?_, hq0⟩
  have hat' := hat _ hqV
  refine (hat'.contDiffAt_implicitFunction hn (hinv _ hqd)).congr_of_eventuallyEq ?_
  have hcq : ContinuousAt (fun q' => (q', ψ q')) q := continuousAt_id.prodMk hqψ.continuousAt
  filter_upwards [hcq.eventually (hat'.eventually_apply_eq_iff_implicitFunction hn (hinv _ hqd)),
    hqz] with q' hq' hz'
  exact (hq'.1 (hz'.trans hq0.symm)).symm

end Canon
