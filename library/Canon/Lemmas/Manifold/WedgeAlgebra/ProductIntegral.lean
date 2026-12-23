/-
The integral of a product of forms pulled back from the factors of a product manifold.
-/
import Canon.Lemmas.Manifold.Integral.Fubini
import Canon.Lemmas.Manifold.WedgeAlgebra.Leibniz

/-!
# The integral of `pr₁*α ∧ pr₂*β`

* `Manifold.WedgeAlgebra.integral_wedgeForms_fst_snd`: on a product of compact oriented
  manifolds it is the product of the integrals of `α` and of `β`.
-/

open Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.WedgeAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]
  [CompactSpace N] {k l : ℕ}

/-- The integral over `M × N` of `pr₁*α ∧ pr₂*β` for forms of top degree is `∫ α * ∫ β`. -/
theorem integral_wedgeForms_fst_snd (o : Orientation I M) (o' : Orientation J N)
    (hk : k = finrank ℝ E) (hl : l = finrank ℝ F)
    {α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}
    {β : (y : N) → TangentSpace J y [⋀^Fin l]→L[ℝ] ℝ}
    (hα : ContinuousInCharts I α) (hβ : ContinuousInCharts J β) :
    integral (I.prod J) (o.prod o')
        (wedgeForms (pullback (I.prod J) I Prod.fst α) (pullback (I.prod J) J Prod.snd β)) =
      integral I o α * integral J o' β := by
  subst hk hl
  refine integral_prod_eq_mul o o' rfl rfl finrank_prod.symm hα hβ fun x y v w => ?_
  refine Eq.trans (congrArg _ ?_) (wedgeForms_fst_snd α β x y v w)
  funext i
  induction i using Fin.addCases with
  | left a =>
    refine Eq.trans ?_ (Fin.append_left (α := E × F) _ _ a).symm
    show Sum.elim _ _ ((_root_.Orientation.finSumFinrankEquiv ℝ E F).symm _) = _
    rw [show (_root_.Orientation.finSumFinrankEquiv ℝ E F).symm
      (Fin.cast finrank_prod.symm (Fin.castAdd (finrank ℝ F) a)) = Sum.inl a from by
        rw [Equiv.symm_apply_eq]; rfl]
    rfl
  | right a =>
    refine Eq.trans ?_ (Fin.append_right (α := E × F) _ _ a).symm
    show Sum.elim _ _ ((_root_.Orientation.finSumFinrankEquiv ℝ E F).symm _) = _
    rw [show (_root_.Orientation.finSumFinrankEquiv ℝ E F).symm
      (Fin.cast finrank_prod.symm (Fin.natAdd (finrank ℝ E) a)) = Sum.inr a from by
        rw [Equiv.symm_apply_eq]; rfl]
    rfl

end Manifold.WedgeAlgebra
