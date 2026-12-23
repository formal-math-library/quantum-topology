import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Proofs.WholeEvaluation
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.ColourClasses
import Canon.Lemmas.SatakeTheory.Unique.Proofs.RepresentationClass

/-!
# Classes of sheaves given at the labels

An object of the family of sheaves over the spaces of tuples with points of `W` may be given, over
one colour with `n + 1` labels in one cluster, by a sheaf on the power of `W`.  Its class at the
colour is then the inverse image of the class of that sheaf.

## Main results

* `SatakeTheory.sectionMap_positionSheaf`: the modules of the sheaf at a colour.
* `SatakeTheory.colourClass_eq_pullbackClass`: the class of an object given at the labels.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral ClassicalLanglands
  CartesianMonoidalCategory SSet LanglandsTheory LanglandsSpectral.LineBundleMaps
open LanglandsTheory.Sections (positionPart positionOperation positionPoints toParts)

noncomputable section

namespace SatakeTheory

section Value

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {B E W : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{u + 1}} {σ₀ : ComposableArrows O 0}

/-- The values of the only value of a section over a tuple are those of the section. -/
theorem sectionValue_valueVertex {s : partPoints ω (constantChain σ₀ 0) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (constantChain σ₀ 0) s) :
    lift (𝟙 _) (SSet.const (valueVertex hs (mkTriple 0 0 0))) ≫ vertexFamily ω β p σ₀ = s := by
  have h : insertParts ω σ₀ (OrderHom.const (Fin 1) (mkTriple (n := 0) 0 0 0)) = fst _ _ := by
    refine hom_ext_of_partAt (fun d x k => (partAt_insertParts ω σ₀ _ x k).trans ?_)
      (insertParts_snd ω σ₀ _)
    exact part_ext (Subtype.ext (Prod.ext (Subsingleton.elim (α := Fin 1) _ _)
      (Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (Subsingleton.elim (α := Fin 1) _ _)))) HEq.rfl
  have e := whiskerLeft_valueSimplex ω β p σ₀ hs (OrderHom.const (Fin 1) (mkTriple 0 0 0))
  rw [h] at e
  have hc : valueSimplex ω β p σ₀ hs (OrderHom.const (Fin 1) (mkTriple 0 0 0)) =
      SSet.const (valueVertex hs (mkTriple 0 0 0)) :=
    (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm.trans (SSet.yonedaEquiv_symm_zero _)
  refine Eq.trans ?_ ((congrArg (lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ ·) e).trans
    ((lift_fst_assoc _ _ _).trans (Category.id_comp _)))
  rw [hc, lift_whiskerLeft_assoc, SSet.comp_const]

end Value

section Section

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {a : W ⟶ animatedAlgebras k} (hW : SSet.leftFibrations (lift ω a)) {σ₀ : ComposableArrows O 0}

/-- The modules of the sheaf at a position of an object given by a section over the parts. -/
theorem sectionMap_positionSheaf
    {s : partPoints (pullback.fst a (toAnimated k) ≫ ω) (constantChain σ₀ 0) ⟶ moduleFamily k}
    (hs : IsCorrespondenceSection (pullback.fst a (toAnimated k) ≫ ω)
      (pullback.snd a (toAnimated k)) (moduleFamilyProj k) (constantChain σ₀ 0) s)
    (r : Fin (π.obj (σ₀.obj 0)).card) :
    sectionMap _ ((positionSheaf hW σ₀ r).app _ (valueVertex hs (mkTriple 0 0 0))) =
      (operationDGPointsIso hW (positionOperation σ₀ r)).hom ≫ toParts _ σ₀ r ≫ s := by
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (positionSheaf_ofPositionSheaf hW
    (σ₀ := σ₀) r) (op ⦋0⦌)) (valueVertex hs (mkTriple 0 0 0))
  have h₂ := congrArg sectionValue h₁
  refine (sectionMap_eq_qcohFamily _).trans ((Iso.inv_comp_eq _).1 ?_)
  refine (sectionValue_positionSections _ _ _).symm.trans (h₂.trans ?_)
  refine (sectionValue_restriction _ _ _).trans (congrArg (toParts _ σ₀ r ≫ ·) ?_)
  exact sectionValue_valueVertex hs

end Section

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {n : ℕ}
  (hV : leftFibrations (lift (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W)))
  [InnerFibration (sheafFamily.proj (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W))]

/-- **The class of an object given at the labels** by a sheaf on the power. -/
theorem colourClass_eq_pullbackClass
    {O : (sheafFamily (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W)) _⦋0⦌}
    (h : O.1 = wholeVertex n) {E : (QCoh (prestackPower W (n + 1)) : SSet.{u + 1}) _⦋0⦌}
    (hE : AreNaturallyEquivalentOver (moduleFamilyProj k)
      (eqToHom (congrArg (partPoints _) h.symm) ≫ O.2.1) (classEvaluation X W n ≫ sectionMap _ E))
    (hO : O ∈ (fibre (sheafFamily.proj (spectralSpace.toOperation X W)
      (spectralSpace.toAlgebras X W))
        (nerveEquiv.symm (⟨FinPtd.of 1, fun _ => FactorisationColour.whole n true⟩ :
          FactorisationOperad.{u + 1})) : Subcomplex _).obj (op ⦋0⦌)) :
    colourClass hV ⟨O, hO⟩ (0 : Fin 1) = pullbackClass (wholeEval X W n hV) (sheafClass E) := by
  obtain ⟨σ, s, hs⟩ := O
  change σ = wholeVertex n at h
  subst h
  have h₁ := colourClass_toFibre hV (valueVertex (σ₀ := wholeVertex n) hs (mkTriple 0 0 0))
    (wholeIndex.{u} n)
  rw [toFibre_valueVertex (σ₀ := wholeVertex n) hs] at h₁
  refine h₁.trans ((sheafClass_eq_of_sectionMap ?_).trans (pullbackClass_sheafClass _ _).symm)
  refine (congrArg₂ (AreNaturallyEquivalentOver (moduleFamilyProj k))
    (Eq.trans ?_ (sectionMap_positionSheaf hV (σ₀ := wholeVertex n) hs (wholeIndex.{u} n)).symm)
    (Eq.trans ?_ (sectionMap_pullback _ _).symm)).mp
      (CatTransfer.areNaturallyEquivalentOver_comp_left (toWholeClassPoints X W n hV) hE)
  · exact (congrArg (toWholeClassPoints X W n hV ≫ ·) (Category.id_comp s)).trans
      (Category.assoc _ _ _)
  · rw [← toWholeClassPoints_classEvaluation, Category.assoc]

end SatakeTheory
