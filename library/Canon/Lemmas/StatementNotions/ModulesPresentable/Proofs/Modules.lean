import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.Presentable
import Canon.Bridge.Proofs.InfinityCat.SectionKan.FreeModules
import Canon.InfinityCat.Conservative
import Canon.InfinityCat.LeftModuleObjects
import Canon.InfinityCat.PresentableFibration
import Canon.InfinityCat.PreservesLimits
import Canon.Lemmas.InfinityCat.ForgetConservative
import Canon.Lemmas.InfinityCat.PresentableFibrationCriterion
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Proofs.CoCartesianFibration
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Proofs.Presentable
import Canon.Lemmas.InfinityCat.RightAdjointLimits
import Canon.Lemmas.InfinityCat.SmallModelMappingSpaces
import Canon.Lemmas.StatementNotions.ModulesPresentable.Proofs.ModuleColimits
import Canon.Lemmas.StatementNotions.ModulesPresentable.SmallFillers

/-!
# Modules in a presentable infinity-category acted on by any monoidal one

Let `r : M ⟶ A` be left tensored over `p`, with presentable underlying infinity-category, such
that tensoring with each object preserves small colimits.  The left modules over an algebra form a
presentable infinity-category, restriction preserves small limits and colimits and the projection
to algebras is a presentable fibration (Lurie, *Higher algebra*, Corollary 4.2.3.7).  The monoidal
infinity-category is arbitrary.

## Main results

* `InfinityCat.ModulesPresentable.leftModulesOver`
* `InfinityCat.ModulesPresentable.restriction`
* `InfinityCat.ModulesPresentable.isPresentableFibration`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.ModulesPresentable

variable {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} (hr : IsLeftTensored p r)
  (hU : ∃ _ : Quasicategory (tensoredUnderlying p r : SSet.{u}),
    IsPresentable.{w} (tensoredUnderlying p r : SSet.{u}))
  (hact : ∀ (T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (tensoredUnderlying p r : SSet.{u}) ⟶
      tensoredUnderlying p r), IsActionFunctor p r T →
    ∀ c : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌, PreservesSmallColimits.{w}
      (lift (SSet.const c) (𝟙 (tensoredUnderlying p r : SSet.{u})) ≫ T))

include hr hU hact

/-- The modules over an algebra form a presentable infinity-category; forgetting is conservative,
preserves small limits and colimits and has a left adjoint that tensors with the algebra. -/
theorem leftModulesOver (a : (algebraObjects p) _⦋0⦌) :
    ∃ (hX : Quasicategory (InfinityCat.leftModulesOver p r a))
      (hM' : Quasicategory (tensoredUnderlying p r : SSet.{u}))
      (F : (⟨_, hM'⟩ : QCat.{u}) ⟶ ⟨_, hX⟩),
      IsPresentable.{w} (InfinityCat.leftModulesOver p r a) ∧
        IsConservative (leftModulesForget p r a) ∧
        PreservesSmallLimits.{w} (leftModulesForget p r a) ∧
        PreservesSmallColimits.{w} (leftModulesForget p r a) ∧
        Nonempty (InfinityCat.Adjunction F (ObjectProperty.homMk (leftModulesForget p r a))) ∧
        IsTensoringBy p r a (F.hom ≫ leftModulesForget p r a) := by
  obtain ⟨hM', hpM⟩ := hU
  have := hr.innerFibration
  have hX := quasicategory_leftModulesOver r a
  obtain ⟨F, ⟨adj⟩, hF⟩ := SectionKan.exists_adjunction_leftModulesForget hr a hX hM'
  have hc := isConservative_leftModulesForget hr a
  exact ⟨hX, hM', F, adj.isPresentable_of_conservative hpM hc
    (hasSmallFillers_leftModulesOver hr (hasSmallFillers_of_locallySmall hpM.2.1) a)
    (fun K hK _ => (leftModulesOver_colimits hr hpM.1 hact hK a).1)
    (fun K hK _ => (leftModulesOver_colimits hr hpM.1 hact hK a).2), hc,
    adj.preservesSmallLimits, (preservesSmallColimits_iff _).2 fun K hK =>
      (leftModulesOver_colimits hr hpM.1 hact hK a).2, ⟨adj⟩, hF⟩

/-- Restriction along a morphism of algebras exists and preserves small limits and colimits. -/
theorem restriction {a b : (algebraObjects p) _⦋0⦌} (f : Edge a b) :
    (∃ G : InfinityCat.leftModulesOver p r b ⟶ InfinityCat.leftModulesOver p r a,
        IsRestrictionOfScalars f G) ∧
      ∀ G : InfinityCat.leftModulesOver p r b ⟶ InfinityCat.leftModulesOver p r a,
        IsRestrictionOfScalars f G → PreservesSmallLimits.{w} G ∧ PreservesSmallColimits.{w} G := by
  obtain ⟨hQ, -⟩ := id hU
  refine ⟨hr.exists_isRestrictionOfScalars f, fun G hG => ?_⟩
  obtain ⟨ha, -, -, hPa, hca, hla, hka, -⟩ := leftModulesOver hr hU hact a
  obtain ⟨hb, -, -, -, -, hlb, hkb, -⟩ := leftModulesOver hr hU hact b
  exact hG.preservesSmallLimits_and_preservesSmallColimits hca hla hka hlb hkb
    hPa.hasSmallLimits hPa.1

/-- The projection from modules to algebras is a presentable fibration. -/
theorem isPresentableFibration :
    IsPresentableFibration.{w} (X := leftModuleObjects p r) (S := algebraObjects p)
      (leftModulesToAlgebras p r) := by
  have hfib : ∀ a, ∃ _ : Quasicategory (InfinityCat.leftModulesOver p r a),
      IsPresentable.{w} (InfinityCat.leftModulesOver p r a) := fun a => by
    obtain ⟨hX, -, -, hp, -⟩ := leftModulesOver hr hU hact a
    exact ⟨hX, hp⟩
  exact isPresentableFibration_of_isCoCartesianFibration_op
    (hr.isCoCartesianFibration_leftModulesToAlgebras hfib
      fun f => (restriction hr hU hact f).2)
    hr.isCoCartesianFibration_op_leftModulesToAlgebras hfib

end InfinityCat.ModulesPresentable
