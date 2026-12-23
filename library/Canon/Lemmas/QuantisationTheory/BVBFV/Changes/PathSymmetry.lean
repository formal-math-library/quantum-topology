/-
Operators lifted from the boundary keep the symmetric functionals.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.MarkedPathSeries
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.Commutator.Vanishing
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TimeFamily.Lifted

/-!
# Symmetry passes from the boundary to residual fields

Lifts of fields on boundary variables keep the symmetric functionals when the fields do.  So the
boundary operator and the series of the collapses with a mark keep the symmetric functionals on
any data with these boundary fields.

## Main results

* `QuantisationTheory.BVBFV.isSymmetricFunctional_boundaryOperator_with_eta`
* `QuantisationTheory.BVBFV.isSymmetricFunctional_markedSeries`
-/

open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {G : GaugeData n M N}

variable [T2Space N] [CompactSpace N] [Fintype ι] {V : Interaction n M ι}
  {oN : Manifold.Orientation (𝓡 n) N}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **`Ω` keeps the symmetric functionals** of any data with boundary fields on which the values of
its kernel are symmetric. -/
theorem isSymmetricFunctional_boundaryOperator_with_eta (hn : n ≠ 0) (hA : IsClopen G.aPart)
    {η : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
    (hK : ∀ (K : ℕ) g, IsSymmetricFunctional (G := G.boundaryData G.eta) (ι := ι) g →
      IsSymmetricFunctional (G := G.boundaryData G.eta) fun U =>
        listKernelValue (operatorKernel V (G.boundaryData η) oN K U) g)
    {f : List (G.variables ι).Point → StateRing} (hf : IsSymmetricFunctional f) :
    IsSymmetricFunctional (G := G) (boundaryOperator V { G with eta := η } oN f) := by
  refine isSymmetricFunctional_of_relations fun m r hr => PowerSeries.ext fun j => ?_
  rw [map_zero]
  have h := AgreeUpTo.list_sum r (fun e _ =>
    (agreeUpTo_boundaryOperator { G with eta := η } hA V hn oN j f e.2).mul_left e.1) j le_rfl
  refine h.trans ?_
  have hlift : IsSymmetricFunctional (G := G)
      (collapseField (operatorKernel V { G with eta := η } oN j) f) := by
    refine isSymmetricFunctional_collapseField (fun g hg => ?_) hf
    have e : (fun S => listKernelValue (operatorKernel V { G with eta := η } oN j S) g) =
        fun S => listKernelValue (liftKernel G (operatorKernel V (G.boundaryData η) oN j) S) g := by
      funext S
      by_cases hS : ∃ x ∈ S, CompositeIndex.block? x.1 = none
      · rw [operatorKernel_eq_nil_of_mem V { G with eta := η } oN j hS]
        exact (congrArg (listKernelValue · g) (liftKernel_eq_nil_of_mem (G := G) _ hS)).symm
      obtain ⟨S', rfl⟩ := exists_map_boundaryInclusion G S fun x hx hb => hS ⟨x, hx, hb⟩
      rw [listKernelValue_operatorKernel_with_eta_inclusion]
      exact (listKernelValue_liftKernel (G := G) _ S' g).symm
    rw [e]
    exact isSymmetricFunctional_liftKernel (hK j) hg
  have hF := hr.2 _ (((isSymmetricFunctional_derivation_boundaryMap hA hf).smul
    (constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1)).add hlift)
  refine Eq.trans ?_ ((congrArg (PowerSeries.coeff j) hF).trans (map_zero _))
  simp only [listKernelValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    derivation_boundaryMap_with_eta]

section Marked

variable {q : ℕ} {P : PolarisedManifold n} {W : Interaction n P.M ι} {H : GaugeData n P.M P.N}
  {lam : P.PairForm q} {oP : Manifold.Orientation (𝓡 n) P.N}

omit [Fintype ι] in
/-- **The series of the collapses with a mark keeps the symmetric functionals** of any data with
boundary fields on which the values of its kernel are symmetric. -/
theorem isSymmetricFunctional_markedSeries (hn : n ≠ 0) {η : P.PairForm n}
    (hK : ∀ (K : ℕ) g, IsSymmetricFunctional (G := H.boundaryData H.eta) (ι := ι) g →
      IsSymmetricFunctional (G := H.boundaryData H.eta) fun U =>
        listKernelValue (markedKernel W (H.boundaryData η) lam oP K U) g)
    {f : List (H.variables ι).Point → StateRing} (hf : IsSymmetricFunctional f) :
    IsSymmetricFunctional (G := H) (markedSeries W { H with eta := η } lam oP f) := by
  refine isSymmetricFunctional_of_relations fun m r hr => PowerSeries.ext fun j => ?_
  rw [map_zero]
  have h := AgreeUpTo.list_sum r (fun e _ => (agreeUpTo_markedSeries (V := W)
    (G := { H with eta := η }) (lam := lam) (oN := oP) hn j f e.2).mul_left e.1) j le_rfl
  refine h.trans ?_
  have hlift : IsSymmetricFunctional (G := H)
      (collapseField (markedKernel W { H with eta := η } lam oP j) f) := by
    refine isSymmetricFunctional_collapseField (fun g hg => ?_) hf
    have e : (fun S => listKernelValue (markedKernel W { H with eta := η } lam oP j S) g) =
        fun S => listKernelValue
          (liftKernel H (markedKernel W (H.boundaryData η) lam oP j) S) g := by
      funext S
      by_cases hS : ∃ x ∈ S, CompositeIndex.block? x.1 = none
      · rw [markedKernel_eq_nil_of_mem W { H with eta := η } lam oP j hS]
        exact (congrArg (listKernelValue · g) (liftKernel_eq_nil_of_mem (G := H) _ hS)).symm
      obtain ⟨S', rfl⟩ := exists_map_boundaryInclusion H S fun x hx hb => hS ⟨x, hx, hb⟩
      rw [listKernelValue_markedKernel_with_eta_inclusion]
      exact (listKernelValue_liftKernel (G := H) _ S' g).symm
    rw [e]
    exact isSymmetricFunctional_liftKernel (hK j) hg
  exact (congrArg (PowerSeries.coeff j) (hr.2 _ hlift)).trans (map_zero _)

end Marked

end QuantisationTheory.BVBFV
