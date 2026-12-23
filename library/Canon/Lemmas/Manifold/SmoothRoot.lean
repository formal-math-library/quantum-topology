/-
A continuous root of an equation with positive derivative in the unknown is smooth.
-/
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Smooth roots

Let `F` be a real function of a number `t` and of a point of a manifold, and let `T` be a
continuous function with `F (T y) y = 0`.  Where the derivative of `F` in `t` does not vanish and
`F` is smooth, `T` is smooth.

## Main results

* `Manifold.contMDiffAt_root`.
-/

open Filter Set
open scoped Manifold ContDiff Topology

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A continuous solution of an equation whose derivative in the unknown does not vanish is
smooth. -/
theorem contMDiffAt_root {F : ℝ → M → ℝ} {T : M → ℝ} {x : M} {d : ℝ}
    (hF : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun q : ℝ × M => F q.1 q.2) (T x, x))
    (hd : HasDerivAt (fun t => F t x) d (T x)) (hd0 : d ≠ 0) (hT : ContinuousAt T x)
    (hroot : ∀ᶠ y in 𝓝 x, F (T y) y = 0) : ContMDiffAt I 𝓘(ℝ) ∞ T x := by
  set e := extChartAt I x with he
  let G : E × ℝ → ℝ := fun q => F q.2 (e.symm q.1)
  have hsymm : ContMDiffAt 𝓘(ℝ, E) I ∞ e.symm (e x) :=
    (contMDiffOn_extChartAt_symm x).contMDiffAt (extChartAt_target_mem_nhds x)
  have hex : e.symm (e x) = x := extChartAt_to_inv x
  have hG : ContDiffAt ℝ ∞ G (e x, T x) := by
    rw [← contMDiffAt_iff_contDiffAt]
    exact (hex.symm ▸ hF :
        ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun q : ℝ × M => F q.1 q.2) (T x, e.symm (e x))).comp
      (e x, T x) ((contDiffAt_snd.contMDiffAt).prodMk
        (hsymm.comp (e x, T x) contDiffAt_fst.contMDiffAt))
  have hinv : (fderiv ℝ G (e x, T x) ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
    have h1 : HasDerivAt (fun t => G (e x, t)) (fderiv ℝ G (e x, T x) (0, 1)) (T x) :=
      (hG.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (T x)
        ((hasDerivAt_const (T x) (e x)).prodMk (hasDerivAt_id (T x)))
    have h2 : (fun t => G (e x, t)) = fun t => F t x := funext fun t => by simp only [G, hex]
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 d hd0),
      ContinuousLinearMap.ext_ring ?_⟩
    simp [← (h2 ▸ h1).unique hd]
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have h0 : G (e x, T x) = 0 := by simpa only [G, hex] using hroot.self_of_nhds
  set ψ := hG.implicitFunction hn hinv
  refine ((hG.contDiffAt_implicitFunction hn hinv).contMDiffAt.comp x
    (contMDiffAt_extChartAt (x := x))).congr_of_eventuallyEq ?_
  have hc : Tendsto (fun y => (e y, T y)) (𝓝 x) (𝓝 (e x, T x)) :=
    (continuousAt_extChartAt x).tendsto.prodMk_nhds hT
  filter_upwards [hroot, extChartAt_source_mem_nhds (I := I) x,
    hc.eventually (hG.eventually_apply_eq_iff_implicitFunction hn hinv)] with y hy hys hiff
  exact ((hiff.1 (by simp only [h0, G, e.left_inv hys, hy]))).symm

end Manifold
