import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.ColourActions
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.PlainFibreMaps

/-!
# Colours that act on modules without scalars

Let a family over the operators of Hecke actions be given.  What is carried, and the colours that
act, in its part without scalars are carried and act in the family.

## Main results

* `SatakeTheory.Carries.comp_plainFibreIso`: what is carried.
* `SatakeTheory.CoarseFunctor.IsColourAction.exists_isPair`: colours that act.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits InfinityCat
  LanglandsStatement LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory

variable {A R K : SSet.{u + 1}} {Q : A ⟶ nerve HeckeActionOperad.{u + 1}}
  (hQ : IsCoCartesianFibration Q)

include hQ in
/-- Modules carried in the part without scalars are carried in the family. -/
theorem Carries.comp_plainFibreIso {P P' : PlainOperator.{u + 1}} {φ : P ⟶ P'}
    {x : K ⟶ (fibre (plainProj Q) (nerveEquiv.symm P) : SSet.{u + 1})}
    {y : K ⟶ (fibre (plainProj Q) (nerveEquiv.symm P') : SSet.{u + 1})}
    (h : Carries (plainProj Q) φ x y) : Carries Q (PlainOperator.toHecke.map φ)
      (x ≫ (plainFibreIso Q P).hom) (y ≫ (plainFibreIso Q P').hom) := by
  have s := IsPullback.of_hasPullback Q (nerveMap PlainOperator.toHecke)
  exact h.comp_nerveMap s.w (fun _ => hQ.isCoCartesianEdge_app_of_isPullback s)
    (plainFibreIso_hom_ι Q P) (plainFibreIso_hom_ι Q P')

namespace CoarseFunctor

open NewLabels

variable {r : R ⟶ nerve FactorisationOperad.{u + 1}} (hr : IsCoCartesianFibration r) {c : A ⟶ R}
  (hc : c ≫ r = Q ≫ nerveMap algebraPart) {L : NewLabels.{u + 1} 0}
  {C : (fibre r (nerveEquiv.symm (colour.obj L)) : SSet.{u + 1}) _⦋0⦌} {n m : ℕ}
  {f : (⟨colour.obj L, n⟩ : PlainOperator.{u + 1}) ⟶ PlainOperator.moduleObject m}
  {a : modulesOver (plainProj Q) n ⟶ modulesOver (plainProj Q) m}

include hQ hr in
/-- **A colour that acts on modules without scalars** acts on them in the family. -/
theorem IsColourAction.exists_isPair
    (ha : IsColourAction (plainProj Q) (pullback.fst _ _ ≫ c) C f a)
    (x : K ⟶ modulesOver (plainProj Q) n) :
    ∃ g : K ⟶ (fibre Q (nerveEquiv.symm
        (PlainOperator.operator ⟨colour.obj L, n⟩)) : SSet.{u + 1}),
      IsPair hc (ModuleFibre.forgetColours (colour.obj L) n) (SSet.const C)
        (x ≫ (plainFibreIso Q (PlainOperator.moduleObject n)).hom) g ∧
      Carries Q (PlainOperator.toHecke.map f) g
        ((x ≫ a) ≫ (plainFibreIso Q (PlainOperator.moduleObject m)).hom) := by
  have := hr.1
  obtain ⟨g, h₁, h₂, h₃⟩ := ha
  refine ⟨(x ≫ g) ≫ (plainFibreIso Q _).hom, ⟨DerivedGeometry.areNaturallyEquivalent_of_ι ?_, ?_⟩,
    Carries.comp_plainFibreIso hQ (h₃.precomp x)⟩
  · have h := CatTransfer.areNaturallyEquivalentOver_comp_left x h₂
    rw [comp_const] at h
    refine (congrArg₂ (AreNaturallyEquivalentOver r) ?_ ?_).mpr h
    · rw [Category.assoc, coloursAt_ι, Category.assoc, plainFibreIso_hom_ι_assoc]
      simp only [Category.assoc]
    · exact SSet.const_comp _ _
  · have h := Carries.comp_plainFibreIso hQ (h₁.precomp x)
    rwa [Category.comp_id] at h

end CoarseFunctor

end SatakeTheory
