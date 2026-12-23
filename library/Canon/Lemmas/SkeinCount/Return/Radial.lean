/-
The linking form of a radial brane is zero.
-/
import Canon.Geometry.SkeinCount.Scheme

/-!
# Radial branes and linking forms

The chain of a radial brane does not come back to the Lagrangian.  So zero is a linking form, and
the linking numbers and the count are those of the radial brane.

## Main results

* `SkeinsOnBranes.RadialBraneFamily.linkingForm`: the linking form.
* `SkeinsOnBranes.RadialBraneFamily.linkingNumber_linkingForm`: the linking numbers.
* `SkeinsOnBranes.RadialBraneFamily.isLinkedCount_iff`: the count.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.RadialBraneFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]

/-- The linking form of a family of radial branes, for which there is no curve `γ`. -/
def linkingForm {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {σ : P → SymplecticForm 𝓘(ℝ, E) X} (B : RadialBraneFamily σ IM M) :
    B.toBraneFamily.LinkingForm where
  chainComponent := B.chainComponent
  chainComponent_boundaryParam := B.chainComponent_boundaryParam
  toFun := 0
  passing s H c _ _ _ _ _ := by
    refine (sub_self _).trans (finsum_mem_eq_zero_of_forall_eq_zero fun q hq => ?_).symm
    rw [Manifold.intersectionSign, dif_neg fun h => B.chainMap_notMem s q.2 hq.2.2 ⟨_, h.1⟩,
      mul_zero,
      Finsupp.single_zero]

variable {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} (B : RadialBraneFamily σ IM M)

/-- With this linking form a radial brane has its own linking numbers. -/
theorem linkingNumber_linkingForm (s : ℝ) (u : NodalMap E X) :
    B.linkingForm.linkingNumber s u = u.linkingNumber B s := by
  have h : ∀ N, B.linkingForm.IsBoundaryValue s u N → N = 0 := fun N ⟨_, _, hN⟩ => hN
  unfold BraneFamily.LinkingForm.linkingNumber
  split_ifs with hN
  · rw [h _ hN.choose_spec, add_zero]
    rfl
  · rw [add_zero]
    rfl

/-- With this linking form a scheme for radial branes has its own count. -/
theorem isLinkedCount_iff {B : RadialBraneFamily σ IM M} {A : B.RelativeClass}
    {S : PerturbationScheme B A} {P : Set S.Param} {w : S.Param → S.Point → ℤ} {l : S.Param}
    {x : CompletedSkein B.orientation} :
    PerturbationScheme.IsLinkedCount (B := B.toBraneFamily) S B.linkingForm P w l x ↔
      S.IsSkeinCount P w l x := by
  have h : (fun c => B.linkingForm.linkingNumber (S.time l) (S.curve c)) =
      fun c => (S.curve c).linkingNumber B (S.time l) :=
    funext fun c => B.linkingNumber_linkingForm _ _
  unfold PerturbationScheme.IsLinkedCount
  rw [h]
  rfl

end SkeinsOnBranes.RadialBraneFamily
