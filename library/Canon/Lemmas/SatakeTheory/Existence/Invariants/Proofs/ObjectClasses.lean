import Canon.Lemmas.SatakeTheory.Existence.Invariants.Proofs.ColourObjects
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.ColourClasses
import Canon.Lemmas.SatakeTheory.TupleFibre.OnePosition

/-!
# The class of the object of a sheaf over one colour

A sheaf on the points over a colour is an object over the tuple with this colour alone.  The sheaf
of this object at the colour is the given one.

## Main results

* `SatakeTheory.exists_section_colourObjects`: the objects of sheaves as sections.
* `SatakeTheory.colourClass_colourObjects`: their classes.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsStatement LanglandsSpectral
open LanglandsTheory.Sections (toParts)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {V : SSet.{u + 1}}
  {ω : V ⟶ nerve FactorisationOperation.{u + 1}} {a : V ⟶ animatedAlgebras k}
  (hV : leftFibrations (lift ω a)) {Y : FactorisationOperad.{u + 1}} {i : Fin Y.index.card}
  (hi : ∀ s, s = i)

/-- **The object over one colour of a sheaf** is given by a section with this sheaf. -/
theorem exists_section_colourObjects :
    ∃ s : (Prestack.QCoh (colourPrestack hV Y i) : SSet.{u + 1}) ⟶ sheavesOver ω a (.mk₀ Y),
      s ≫ toFibre _ _ _ (ComposableArrows.mk₀ Y) = colourObjects hV hi ∧
        s ≫ positionSheaf hV (.mk₀ Y) i = 𝟙 _ := by
  have ht : toParts (pullback.fst a (toAnimated k) ≫ ω) (.mk₀ Y) i ≫
      partPoints.toIdentity hi _ 0 = 𝟙 _ := by
    refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    exact (Category.assoc _ _ _).trans ((congrArg (toParts _ _ _ ≫ ·)
      (pullback.lift_snd _ _ _)).trans ((pullback.lift_snd _ _ _).trans (Category.id_comp _).symm))
  obtain ⟨s, hs, h⟩ := exists_vertexSections_of_one hi (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k) (Prestack.dgPoints.algebra _)
    (operationDGPointsIso hV (Operation.identity Y i)).inv
    ((Iso.inv_comp_eq _).2 (operationDGPointsIso_hom_base hV _).symm)
    (toPositionPrestack_base (σ₀ := .mk₀ Y) hV i)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ht).trans (Category.id_comp _)))
  let σ₀ := ComposableArrows.mk₀ Y
  have := isIso_ofPositionSheaf (σ₀ := σ₀) hV i
  refine ⟨s, hs, (cancel_mono (ofPositionSheaf (σ₀ := σ₀) hV i)).1 ?_⟩
  exact (Category.assoc _ _ _).trans ((congrArg (s ≫ ·)
    (positionSheaf_ofPositionSheaf (σ₀ := σ₀) hV i)).trans (h.trans (Category.id_comp _).symm))

/-- **The sheaf at the colour** of the object of a sheaf has the same class. -/
theorem colourClass_colourObjects [InnerFibration (sheafFamily.proj ω a)]
    (x : (Prestack.QCoh (colourPrestack hV Y i) : SSet.{u + 1}) _⦋0⦌) :
    colourClass hV ((colourObjects hV hi).app _ x) i = Prestack.sheafClass x := by
  obtain ⟨s, hs, h⟩ := exists_section_colourObjects hV hi
  rw [← hs]
  refine (colourClass_toFibre hV (s.app _ x) i).trans ?_
  exact congrArg (fun f => Prestack.sheafClass (f.app _ x)) h

end SatakeTheory
