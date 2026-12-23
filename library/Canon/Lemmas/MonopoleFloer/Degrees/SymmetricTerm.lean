/-
The relative index of symmetric terms.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.RelativeIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.FlowIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.LateKernel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.SmoothEigenvector
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.EndTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.InjectiveEnd

/-!
# The relative index of symmetric terms

A symmetric term of order zero has no imaginary eigenvalue if its operator has no kernel.  The
relative index of two such terms is a spectral flow.

## Main results

* `MonopoleFloer.hasGap_of_injective`: there are no imaginary eigenvalues.
* `MonopoleFloer.relativeIndex_eq_boundedFlow`: the relative index is a spectral flow.
-/

open Module UniformSpace
open FurtherProofs.MonopoleKnot FurtherProofs.InstantonKnot SemilinearFlow
open FarTopology.InstantonClosed (symmOps perturbed boundedFlow)
open SpectralFlow (CompactResolvent SolvableOperator)
open scoped RealInnerProductSpace

noncomputable section

namespace MonopoleFloer

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T} (hc : HasSmoothCore hT) {Q Q' : End ℝ S}
  {B B' : Completion S →L[ℝ] Completion S}

/-- Operators without imaginary eigenvalues have no kernel. -/
theorem injective_of_hasGap (hT : T.IsSymmetric) (h : HasGap T 0 B) (hB : ∀ v : S, B v = Q v) :
    Function.Injective (T - Q) := by
  obtain ⟨R, R', hR, hR', h⟩ := h
  refine (injective_iff_map_eq_zero _).2 fun v hv => Completion.coe_injective S
    ((h 0 0 v 0 (by simp) fun w => ⟨?_, by simp⟩).1.trans Completion.coe_zero.symm)
  have h1 : ⟪v, (-T + R') w⟫ = 0 := by
    rw [LinearMap.add_apply, LinearMap.neg_apply, inner_add_right, inner_neg_right, ← hT,
      ← Completion.inner_coe v, ← hR', ContinuousLinearMap.adjoint_inner_right, hB,
      Completion.inner_coe, neg_add_eq_sub, ← inner_sub_left, ← neg_sub (T v)]
    rw [LinearMap.sub_apply] at hv
    rw [hv, neg_zero, inner_zero_left]
  simpa using h1

include hc

/-- **Symmetric terms** have no imaginary eigenvalue if there is no kernel. -/
theorem hasGap_of_injective (hQ : Q ∈ adjointableTerms hT) (hs : Q.IsSymmetric)
    (h0 : Function.Injective (T - Q)) (hB : ∀ v : S, B v = Q v) : HasGap T 0 B := by
  refine hasGap_of_inner_eq hB hs fun m τ x y hm h => ?_
  obtain rfl := abs_nonpos_iff.1 hm
  obtain ⟨_, hQ, -⟩ := hQ
  obtain ⟨v, w, rfl, rfl, hv, hw⟩ := h.exists_coe_eq hc (fun n => (hQ n).1) hs
  rw [zero_smul, zero_sub] at hv
  rw [zero_smul, zero_add] at hw
  have h1 : -(τ * ‖w‖ ^ 2) = τ * ‖v‖ ^ 2 := by
    have h2 : ⟪Q v - T v, w⟫ = ⟪v, Q w - T w⟫ := by
      rw [inner_sub_left, inner_sub_right, hs, hT.isSymmetric]
    rwa [hv, hw, inner_neg_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h2
  have h2 {a : S} (h : Q a - T a = 0) : a = 0 :=
    h0 (by rw [LinearMap.sub_apply, ← neg_sub, h, neg_zero, map_zero])
  suffices v = 0 ∧ w = 0 by
    rw [this.1, this.2]
    exact ⟨Completion.coe_zero, Completion.coe_zero⟩
  rcases eq_or_ne τ 0 with rfl | hτ
  · exact ⟨h2 (by rw [hv, zero_smul, neg_zero]), h2 (by rw [hw, zero_smul])⟩
  have h3 := (mul_eq_zero.1 (by linarith : τ * (‖w‖ ^ 2 + ‖v‖ ^ 2) = 0)).resolve_left hτ
  have h4 := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h3
  exact ⟨by simpa using h4.2, by simpa using h4.1⟩

/-- **The relative index of symmetric terms** is the spectral flow between their operators. -/
theorem relativeIndex_eq_boundedFlow (hQ : Q ∈ adjointableTerms hT) (hs : Q.IsSymmetric)
    (h0 : Function.Injective (T - Q)) (hB : ∀ v : S, B v = Q v) (hQ' : Q' ∈ adjointableTerms hT)
    (hs' : Q'.IsSymmetric) (h0' : Function.Injective (T - Q')) (hB' : ∀ v : S, B' v = Q' v)
    {Y 𝓗 : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {j A : Y →L[ℝ] 𝓗}
    (hA : CompactResolvent j A) {ι : S →ₗᵢ[ℝ] 𝓗} (hι : DenseRange ι) {c : S → Y}
    (hj : ∀ v, j (c v) = ι v) {Z Z' : 𝓗 →L[ℝ] 𝓗} (hZ : Z ∈ symmOps 𝓗) (hZ' : Z' ∈ symmOps 𝓗)
    (hZQ : ∀ v, perturbed j A Z (c v) = ι ((Q - T) v))
    (hZQ' : ∀ v, perturbed j A Z' (c v) = ι ((Q' - T) v)) :
    relativeIndex T B B' = boundedFlow j A Z Z' := by
  have h1 {Q : End ℝ S} (hQ : Q ∈ adjointableTerms hT) (hs : Q.IsSymmetric) :
      SolvableOperator (T - Q) :=
    have ⟨_, h, _⟩ := hQ
    IsBoundedTerm.solvableOperator_sub hc ⟨(h 0).1, 0, fun n _ => (h n).1⟩ hs
  have h2 {Q : End ℝ S} {B : Completion S →L[ℝ] Completion S} (hB : ∀ v : S, B v = Q v) (v : S) :
      B v = ((T v - (T - Q) v : S) : Completion S) := by
    rw [hB, LinearMap.sub_apply, sub_sub_cancel]
  have h3 {Q : End ℝ S} {Z : 𝓗 →L[ℝ] 𝓗} (h : ∀ v, perturbed j A Z (c v) = ι ((Q - T) v)) (v : S) :
      perturbed j A Z (c v) = ι (-((T - Q) v)) := by
    rw [h, ← LinearMap.neg_apply, neg_sub]
  exact index_eq_boundedFlow hT.isSymmetric (h1 hQ hs) h0 (h1 hQ' hs') h0' (h2 hB) (h2 hB')
    tendsto_stepTerm_atBot tendsto_stepTerm_atTop hA hι hj hZ hZ' (h3 hZQ) (h3 hZQ')

end MonopoleFloer
