/-
Closed manifolds that fibre over the circle have no Heegaard splitting of genus zero.
-/
import Canon.HeegaardFloer.ContactClass.Cobordism
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Manifold3.Heegaard
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

/-!
# The genus of the diagrams of a fibred manifold

A map of a simply connected closed manifold to the circle lifts to the line, and is critical where
the lift is largest. So the fibred manifold of a surgery on a binding is not the three-sphere, and
its Heegaard diagrams have positive genus.

## Main results

* `RefinedNotions.not_isPositive`: maps of simply connected manifolds to the circle.
* `RefinedNotions.genus_pos_of_bindingSurgery`: diagrams of the fibred manifold.
-/

open Set Function Filter HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace RefinedNotions

/-- **Maps to the circle** of simply connected closed manifolds have a critical point. -/
theorem not_isPositive {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [SimplyConnectedSpace M] {f : M → ℂ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f) (h0 : ∀ x, f x ≠ 0) {u : ∀ x : M, TangentSpace (𝓡 3) x} :
    ¬BindingSurgery.IsPositive (𝓡 3) f u := fun hu => by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨f, hf.continuous⟩ (Complex.exp_log (h0 x₀)) h0
  have hL' : ∀ x, Complex.exp (L x) = f x := congrFun hL
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := M))
    (Complex.continuous_im.comp L.continuous).continuousOn
  let A : ℂ →L[ℝ] ℝ := Complex.imCLM ∘L (ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ (f x)))
  have hmax : IsLocalMax (A ∘ f) x := by
    have h1 : ∀ᶠ y in 𝓝 x, -Real.pi < (L y).im - (L x).im := by
      have h2 : Continuous fun y => (L y).im - (L x).im := by fun_prop
      exact h2.continuousAt.eventually_const_lt (by simp [Real.pi_pos])
    filter_upwards [h1] with y hy
    have h3 : ∀ y, A (f y) = Real.exp ((L x).re + (L y).re) * Real.sin ((L y).im - (L x).im) := by
      intro y
      show (starRingEnd ℂ (f x) * f y).im = _
      rw [← hL' x, ← hL' y, ← Complex.exp_conj, ← Complex.exp_add, Complex.exp_im]
      simp [sub_eq_neg_add]
    have h4 : (L y).im - (L x).im ≤ 0 := sub_nonpos.2 (hx (mem_univ y))
    show A (f y) ≤ A (f x)
    rw [h3, h3, sub_self, Real.sin_zero, mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (Real.sin_nonpos_of_nonpos_of_neg_pi_le h4 hy.le)
  have hd := (hf.mdifferentiable (by simp) x).hasMFDerivAt
  have hA : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (A ∘ f) x (A ∘L mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f x) :=
    A.hasMFDerivAt.comp x hd
  let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := A ∘L mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f x
  have h5 : HasFDerivWithinAt (writtenInExtChartAt (𝓡 3) 𝓘(ℝ, ℝ) x (A ∘ f)) B univ
      (extChartAt (𝓡 3) x x) := (𝓡 3).range_eq_univ ▸ hA.2
  have h6 : IsLocalMax (writtenInExtChartAt (𝓡 3) 𝓘(ℝ, ℝ) x (A ∘ f)) (extChartAt (𝓡 3) x x) := by
    have h7 := (continuousAt_extChartAt_symm (I := 𝓡 3) x).tendsto
    rw [extChartAt_to_inv] at h7
    filter_upwards [h7.eventually hmax] with z hz
    simpa [writtenInExtChartAt, chartAt_self_eq] using hz
  exact (hu x).ne' (congrArg (fun B => B (u x))
    (h6.hasFDerivAt_eq_zero (hasFDerivWithinAt_univ.1 h5)))

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {π : X.carrier → ℂ}

/-- **The fibred manifold** of a surgery on a binding has no Heegaard splitting of genus zero. -/
theorem genus_pos_of_bindingSurgery (S : BindingSurgery X K π)
    {o : Manifold.Orientation (𝓡 3) S.result.carrier} (D : AnalyticDiagram o) : 0 < D.genus := by
  refine Nat.pos_of_ne_zero fun h0 => ?_
  have hs := D.isDiagram.complexStructure.isHeegaardSplitting
  rw [h0] at hs
  obtain ⟨G⟩ := hs.nonempty_homeomorph_sphere
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : SimplyConnectedSpace S.result.carrier := G.toHomotopyEquiv.simplyConnectedSpace
  exact not_isPositive S.isExtended.1 (fun x => norm_ne_zero_iff.1
    ((S.isExtended.2.1 x).1.trans_ne one_ne_zero)) S.normal.2.2

end RefinedNotions

end
