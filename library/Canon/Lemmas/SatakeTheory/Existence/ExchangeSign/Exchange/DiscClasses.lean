import Canon.Lemmas.SatakeTheory.Existence.ClassValues.AwayClasses
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Exchange.ConvolvedValues

/-!
# Classes of a join on the disc

Let a sheaf over two labels have a universal image over one label, and let the image have one class
of some degree at the point of a sign diagram.  Then classes of the sheaf on the disc, of the degree
below, are seen on the punctured disc.

## Main results

* `SatakeTheory.SignDiagram.eq_of_restrict`: classes on the punctured disc.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite ClassicalLanglands InfinityCat
  DerivedGeometry LanglandsStatement LanglandsStatement.FactorisationOperad LanglandsTheory
  LanglandsSpectral
open LanglandsTheory.UnitAssociative (steps)
open SSet (Quasicategory)

namespace SatakeTheory.SignDiagram

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {d : ℤ}
  (D : SignDiagram k H X d) {W : SSet.{u + 1}} {ω : W ⟶ nerve FactorisationOperation.{u + 1}}
  {β : W ⟶ DGAlgebra k}
  {G : nerve (OperationTest (ReducedTest.operation (RootedChainPoint.toBase k H X))) ⟶ W}
  {hG : G ≫ ω = smallNerveMap (Comma.snd _ _)}
  [Quasicategory (correspondenceFamily ω β (moduleFamilyProj k))]
  (hα : G ≫ β = nerveMap (Comma.fst (ReducedTest.operation (RootedChainPoint.toBase k H X)) (𝟭 _)) ≫
    ReducedTest.algebras (RootedChainPoint.toBase k H X)) {J E : SheafHo ω β} {δ : J ⟶ E}
  [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift (mergeLabels 1) δ]

include hα

/-- **Classes on the disc are seen on the punctured disc**, in a degree below one in which the image
over one label has one class at the point. -/
theorem eq_of_restrict
    (hδ : ∀ {η η' θ : ClassTuple k}, D.MergedValue hG δ η θ → D.MergedValue hG δ η' θ → η = η')
    {n : ℤ} (hn : ∀ {η η' : ClassTuple k}, IsClassAt hG E (ReducedTest.mark (D.obj_one 0)) η →
      IsClassAt hG E (ReducedTest.mark (D.obj_one 0)) η' → (∀ q, (η.cls q).1 = n + 1) →
        (∀ q, (η'.cls q).1 = n + 1) → η = η') {η η' θ : ClassTuple k}
    (hη : ∀ q, (η.cls q).1 = n) (hη' : ∀ q, (η'.cls q).1 = n)
    (h : ReducedTest.Moves hG J D.restrictHom.two (D.onDisc.obj_two 0) (D.offPoint.obj_two 0) η θ)
    (h' : ReducedTest.Moves hG J D.restrictHom.two (D.onDisc.obj_two 0) (D.offPoint.obj_two 0) η'
      θ) : η = η' := by
  refine MovesTo.eq_of_away hα (u₀ := (chainTests k H X).map D.evalHom.two)
    ((ReducedTest.map_mark D.evalHom.isMapOver_two _ (D.atPoint.obj_two 0)).trans
      (Category.comp_id _))
    D.coordinate_mem D.surjective_eval D.ker_eval D.isLocalization
    (ReducedTest.algebras_map D.evalHom.isMapOver_two)
    (ReducedTest.algebras_map D.restrictHom.isMapOver_two) (fun {ζ ζ'} hζ hζ' hd hd' => ?_)
    h.2 h'.2 hη hη'
  obtain ⟨w, hw⟩ := D.exists_mergedValue hα (δ := δ) hζ
  obtain ⟨w', hw'⟩ := D.exists_mergedValue hα (δ := δ) hζ'
  have degree {ζ w : ClassTuple k} (hw : D.MergedValue hG δ ζ w) (hd : ∀ q, (ζ.cls q).1 = n + 1)
      (q) : (w.cls q).1 = n + 1 :=
    (SpanValue.degree hw (e := fun _ => n + 1) (fun _ _ => hd) (I := Finset.univ)
      (fun b : Fin 1 => iff_of_true (Finset.mem_univ b) (Subsingleton.elim 0 b ▸ rfl)) q).trans
        (Fin.sum_univ_one _)
  obtain rfl := hn hw.isClassAt hw'.isClassAt (degree hw hd) (degree hw' hd')
  exact hδ hw hw'

end SatakeTheory.SignDiagram
