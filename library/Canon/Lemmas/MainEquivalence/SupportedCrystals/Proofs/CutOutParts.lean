import Canon.Bridge.Proofs.DerivedGeometry.IndProper.PullbackUniversal
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.FibreProductAdjointable
import Canon.Lemmas.LanglandsTheory.Kashiwara.Proofs.Closed

/-!
# Cut-out parts of base changes

Crystals have images along the map of a cut-out part of a base change of a morphism to the base, as
soon as they have images along the morphism.

## Main results

* `MainEquivalence.isUniversallyLeftAdjointable_of_cutOut`
-/

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral SSet
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberProduct fiberProductSnd)
open LanglandsTheory.Kashiwara (CutOut)
open LanglandsTheory.Hecke (isUniversallyLeftAdjointable_deRhamMap_fiberProductSnd)

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {A C D P : ClassicalPrestack k}
  {U : C.toBasedCategory ⥤ᵇ D.toBasedCategory} {E : P.toBasedCategory ⥤ᵇ D.toBasedCategory}

/-- **A cut-out part of a base change** of a universally left adjointable morphism is universally
left adjointable. -/
theorem isUniversallyLeftAdjointable_of_cutOut
    (hU : Prestack.IsUniversallyLeftAdjointable (deRhamMap U)) {S O : Set (fiberProduct U E).obj}
    (h : CutOut (fiberProduct U E) S O)
    (G : A.toBasedCategory ⥤ᵇ (fiberProduct U E).toBasedCategory)
    (hS : ∀ a, IsReduced (A.p.obj a) → G.obj a ∈ S)
    (hff : ∀ a b : A.obj, IsReduced (A.p.obj b) →
      Function.Bijective (G.map : (a ⟶ b) → (G.obj a ⟶ G.obj b)))
    (hcov : ∀ b ∈ S, IsReduced ((fiberProduct U E).p.obj b) → ∃ a, Nonempty (G.obj a ⟶ b)) :
    Prestack.IsUniversallyLeftAdjointable (deRhamMap (G.comp (fiberProductSnd U E))) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have h₁ : Prestack.IsUniversallyLeftAdjointable (deRhamMap G) :=
    h.isUniversallyLeftAdjointable_deRhamMap G hS hff hcov
  rw [deRhamMap_comp']
  exact Prestack.IsUniversallyLeftAdjointable.comp (fun _ _ => h₁.isLeftAdjointableAt_field _)
    (isUniversallyLeftAdjointable_deRhamMap_fiberProductSnd hU E)

end MainEquivalence
