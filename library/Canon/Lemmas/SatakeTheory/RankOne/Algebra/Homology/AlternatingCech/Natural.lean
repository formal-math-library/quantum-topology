import Canon.Lemmas.Algebra.Homology.AlternatingCech.Complexes
import Canon.Lemmas.Algebra.Homology.AlternatingCech.MapIso
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# Naturality of alternating Čech complexes of complexes of diagrams

The total complex of the diagram of a complex is natural in the functor to diagrams, and commutes
with additive functors applied before it or, if they preserve finite products, after it, all
compatibly with shifts.

## Main results

* `CategoryTheory.AlternatingCech.totalOnMap`, `totalOnIso`: naturality in the functor.
* `CategoryTheory.AlternatingCech.totalOnPostcompIso`: additive functors applied after.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe w v v' v'' u u' u''

open CategoryTheory Limits

noncomputable section

namespace SatakeTheory.RankOne.CategoryTheory.AlternatingCech

open _root_.CategoryTheory.AlternatingCech

variable {ι : Type w} [LinearOrder ι] {E : Type u'} [Category.{v'} E] [Preadditive E]
  {A : Type u} [Category.{v} A] [Preadditive A] [HasFiniteProducts A]
  {Φ Φ' : E ⥤ Finset ι ⥤ A} [Φ.Additive] [Φ'.Additive]
  {U : Finset (Finset ι)} (hU : IsUpperFamily U)

/-- The map of diagrams of complexes induced by a transformation of functors to diagrams. -/
abbrev systemMap (τ : Φ ⟶ Φ') : system Φ ⟶ system Φ' :=
  Functor.whiskerRight (NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)) _

/-- The transformation of total complexes induced by a transformation of functors to diagrams. -/
def totalOnMap (τ : Φ ⟶ Φ') : totalOn Φ hU ⟶ totalOn Φ' hU :=
  Functor.whiskerRight (systemMap τ) (totalFunctor hU)

section Postcomp

variable {B : Type u''} [Category.{v''} B] [Preadditive B] [HasFiniteProducts B] (H : A ⥤ B)
  [H.Additive] [∀ (G : Finset ι ⥤ CochainComplex A ℤ) (n : ℤ), PreservesLimit
    (Discrete.functor fun s : U ↦ (G.obj s.1).X (n + 1 - (s.1.card : ℤ))) H]

variable (Φ) in
/-- The image of the diagram of a complex is the diagram for the composite. -/
def systemPostcompIso (K : CochainComplex E ℤ) :
    (system Φ).obj K ⋙ H.mapHomologicalComplex (ComplexShape.up ℤ) ≅
      (system (Φ ⋙ (Functor.whiskeringRight _ _ _).obj H)).obj K :=
  NatIso.ofComponents
    (fun s ↦ HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _)
      fun p q _ ↦ (Category.id_comp _).trans (Category.comp_id _).symm)
    fun {s t} f ↦ by
      refine HomologicalComplex.hom_ext _ _ fun p ↦ ?_
      exact (Category.comp_id _).trans (Category.id_comp _).symm

variable (Φ U) in
/-- The typed form of the comparison in one degree. -/
def postcompHom (K : CochainComplex E ℤ) (n : ℤ) :
    H.obj (obj ((system Φ).obj K) U n) ⟶
      obj ((system (Φ ⋙ (Functor.whiskeringRight _ _ _).obj H)).obj K) U n :=
  (mapObjIso H U ((system Φ).obj K) n).hom ≫ mapObj U (systemPostcompIso Φ H K).hom n

variable (Φ) in
@[reassoc]
lemma postcompHom_proj (K : CochainComplex E ℤ) (n : ℤ) (s : Finset ι) (p : ℤ) :
    postcompHom Φ U H K n ≫
        proj ((system (Φ ⋙ (Functor.whiskeringRight _ _ _).obj H)).obj K) U n s p =
      H.map (proj ((system Φ).obj K) U n s p) := by
  rw [postcompHom, Category.assoc, mapObj_proj, ← Category.assoc, mapObjIso_hom_proj]
  exact Category.comp_id _

variable (Φ) in
/-- **The total complex commutes with additive functors preserving finite products.** -/
def totalOnPostcompIso :
    totalOn Φ hU ⋙ H.mapHomologicalComplex (ComplexShape.up ℤ) ≅
      totalOn (Φ ⋙ (Functor.whiskeringRight _ _ _).obj H) hU :=
  NatIso.ofComponents
    (fun K ↦ mapTotalIso H hU ((system Φ).obj K) ≪≫
      (totalFunctor hU).mapIso (systemPostcompIso Φ H K))
    fun {K L} f ↦ HomologicalComplex.hom_ext _ _ fun n ↦ hom_ext fun s _ p _ ↦ by
      change (H.map (mapObj U ((system Φ).map f) n) ≫ postcompHom Φ U H L n) ≫ _ =
        (postcompHom Φ U H K n ≫
          mapObj U ((system (Φ ⋙ (Functor.whiskeringRight _ _ _).obj H)).map f) n) ≫ _
      rw [Category.assoc, postcompHom_proj, Category.assoc, mapObj_proj]
      exact (((H.map_comp _ _).symm.trans (congrArg H.map (mapObj_proj _ n s p))).trans
        (H.map_comp _ _)).trans ((congrArg (· ≫ _) (postcompHom_proj Φ H K n s p).symm).trans
          (Category.assoc _ _ _))

end Postcomp

end SatakeTheory.RankOne.CategoryTheory.AlternatingCech
