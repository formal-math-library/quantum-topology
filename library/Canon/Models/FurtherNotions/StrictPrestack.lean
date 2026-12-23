import Canon.Lemmas.Checks.InfinityCat.CoCartesianFibration
import Canon.Lemmas.DerivedGeometry.CotangentSpace.StrictModel
import Canon.Lemmas.FurtherTheory.RelativeMapping.ClassifyingLoops
import Canon.Lemmas.InfinityCat.CatTransfer.DescendedSegal
import Canon.Lemmas.InfinityCat.EquivalenceOverFibration
import Canon.Lemmas.InfinityCat.FamilyEdgeEquivalence
import Canon.Lemmas.InfinityCat.FamilySheaves.MemberTransfer
import Canon.Models.FurtherTheory.QCAffine.SimplicialAlgebras

/-!
# The prestack of a functor on simplicial algebras

A functor from simplicial algebras to Kan complexes that inverts weak equivalences is a strict
model of a prestack, because animated algebras are the localisation of simplicial algebras.

## Main results

* `DerivedGeometry.exists_descended_leftFibration`: left fibrations descend along localisations.
* `DerivedGeometry.exists_prestack`: the prestack of a functor.
-/

universe u

open CategoryTheory Limits Simplicial SSet InfinityCat LanglandsSpectral
open InfinityCat.Monadicity (objVertex homEdge fibreTransport fibreValueIso)
open InfinityCat.RelativeLocalization (nerveDownIso)
open MainEquivalence (diagramNerve)
open Checks.CoCartesianFibration (leftFibrations_iff_isCoCartesianFibration)

noncomputable section

namespace DerivedGeometry

section Descent

variable {C D X A B : SSet.{u}}

/-- A simplicial set equivalent to a Kan complex is a Kan complex. -/
theorem kanComplex_of_isEquivalence {F : A ⟶ B} (hF : IsEquivalence F) [KanComplex B] :
    KanComplex A := by
  have := hF.1
  have h : core A = ⊤ := top_le_iff.1 fun d x _ e =>
    hF.isInvertibleEdge_of_map (Edge.mk' _) (isInvertibleEdge_of_kanComplex _)
  have : KanComplex (core A : SSet.{u}) := kanComplex_core_of_innerHorns A
  have : IsIso (core A).ι := by
    rw [h]
    infer_instance
  exact HigherCat.kanComplex_of_isIso (inv (core A).ι)

/-- A left fibration descends along a localisation of its base at edges along which it transports
by equivalences. -/
theorem exists_descended_leftFibration [Quasicategory C] [Quasicategory D] {L : C ⟶ D}
    {S : C _⦋1⦌ → Prop} (hL : IsLocalizationAt S L) {q : X ⟶ C} (hq : leftFibrations q)
    (hS : ∀ σ, S σ → ∀ F, IsAssociatedFunctor q (Edge.mk' σ) F → IsEquivalence F) :
    ∃ (M : SSet.{u}) (q' : M ⟶ D) (N : SSet.{u}) (t : N ⟶ M) (r : N ⟶ C) (Ψ : N ⟶ X),
      leftFibrations q' ∧ IsPullback t r q' L ∧ IsEquivalenceOver r q Ψ := by
  obtain ⟨M, q', N, t, r, Ψ, hq', sq, hΨ⟩ := exists_descended_coCartesianFibration hL
    (leftFibrations.isCoCartesianFibration hq) hS
  refine ⟨M, q', N, t, r, Ψ,
    leftFibrations_iff_isCoCartesianFibration.2 ⟨hq', fun d => ?_⟩, sq, hΨ⟩
  have := hq'.1
  have := (IsCoCartesianFibration.of_isPullback sq hq').1
  have := (leftFibrations.isCoCartesianFibration hq).1
  obtain ⟨c, e, he⟩ := exists_isInvertibleEdge_of_isLocalizationAt hL d
  have : KanComplex (fibre q c : SSet.{u}) := (leftFibrations_iff_isCoCartesianFibration.1 hq).2 c
  have : KanComplex (fibre r c : SSet.{u}) :=
    kanComplex_of_isEquivalence (hΨ.isEquivalence_fibreMap c)
  obtain ⟨i, -⟩ := exists_fibre_iso_of_isPullback sq (s := c) rfl
  have : KanComplex (fibre q' (L.app _ c) : SSet.{u}) := HigherCat.kanComplex_of_isIso i.inv
  obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq' e
  obtain ⟨-, -, G, hG⟩ :=
    hF.isEquivalence_of_isInvertibleEdge hq' ((isInvertibleEdge_iff_edge e).1 he)
  exact kanComplex_of_isEquivalence (F := G) ⟨inferInstance, inferInstance, F, hG.2.symm, hG.1.symm⟩

end Descent

/-- The relative nerve of a diagram of Kan complexes transports by equivalences along the arrows
that the diagram inverts. -/
theorem isEquivalence_of_isAssociatedFunctor_diagramNerve {A : Type (u + 1)} [Category.{u} A]
    {F : ULiftHom.{u + 1} A ⥤ SSet.{u + 1}} (hF : ∀ i, KanComplex (F.obj i))
    {σ : (nerve A : SSet.{u + 1}) _⦋1⦌}
    (hσ : HigherCat.IsWeakEquivalence
      (F.map (ULiftHom.up.{u, u + 1}.map (σ : ComposableArrows A 1).hom))) :
    ∀ G, IsAssociatedFunctor (diagramNerve F).hom (Edge.mk' σ) G → IsEquivalence G := by
  have hQ : ∀ i, Quasicategory (F.obj i) := fun i => inferInstance
  let f := ULiftHom.up.{u, u + 1}.map (σ : ComposableArrows A 1).hom
  let e := (nerve.edgeMk f).map (nerveDownIso A).hom
  refine forall_isAssociatedFunctor_isEquivalence_of_edge_eq (e := e) ?_ fun G hG => ?_
  · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  · have h := Monadicity.isAssociatedFunctor_fibreTransport (e := (nerveDownIso A).hom) f hQ e rfl
    have h₁ := InfinityCat.quasicategory_of_iso (fibreValueIso F (nerveDownIso A).hom
      (ULiftHom.up.obj (σ : ComposableArrows A 1).left))
    have h₂ := isEquivalence_of_isIso (fibreValueIso F (nerveDownIso A).hom
      (ULiftHom.up.obj (σ : ComposableArrows A 1).left)).inv
    have h₃ := isEquivalence_of_isIso (fibreValueIso F (nerveDownIso A).hom
      (ULiftHom.up.obj (σ : ComposableArrows A 1).right)).hom
    exact (h₂.comp (((isEquivalence_iff_isWeakEquivalence _).2 hσ).comp
      h₃)).of_areNaturallyEquivalent
        (h.areNaturallyEquivalent (Monadicity.isCoCartesianFibration_proj_comp hQ _) rfl hG)

variable {k : Type u} [CommRing k]

/-- **The prestack of a functor that inverts weak equivalences.** -/
theorem exists_prestack
    {T : ULiftHom.{u + 1} (SimplicialObject (CommAlgCat.{u} k)) ⥤ SSet.{u + 1}}
    (hT : ∀ B, KanComplex (T.obj B))
    (hw : ∀ {A B : SimplicialObject (CommAlgCat.{u} k)} (f : A ⟶ B),
      ProductDiagram.simplicialWeakEquivalences k f →
        HigherCat.IsWeakEquivalence (T.map (ULiftHom.up.{u, u + 1}.map f))) :
    ∃ (Y : Prestack k)
      (m : Over.mk ((diagramNerve T).hom ≫ animatedAlgebras.ofSimplicialAlgebraFunctor k) ⟶ Y.obj),
      ∀ B, HigherCat.IsWeakEquivalence (modelFibre m B) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨M, q, N, t, r, Ψ, hq, sq, hΨ⟩ := exists_descended_leftFibration
    (FurtherTheory.QCAffine.isLocalizationAt_ofSimplicialAlgebraFunctor k)
    (MainEquivalence.leftFibrations_diagramNerve hT) fun σ hσ =>
      isEquivalence_of_isAssociatedFunctor_diagramNerve hT (hw _ hσ)
  have hr : leftFibrations r := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq hq
  obtain ⟨g, hg, -⟩ := hΨ.exists_inverse (leftFibrations.isCoCartesianFibration hr)
  let γ : diagramNerve T ⟶ Over.mk r := Over.homMk g hg.1
  have hγ := FurtherTheory.RelativeMapping.isWeakEquivalence_fibreMapAt hr γ hg
  let m : Over.mk ((diagramNerve T).hom ≫ animatedAlgebras.ofSimplicialAlgebraFunctor k) ⟶
      Over.mk q := Over.homMk (g ≫ t) (by
    refine (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) sq.w).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hg.1))
  refine ⟨⟨Over.mk q, hq⟩, m, fun B => ?_⟩
  have sq' := (IsPullback.of_hasPullback r (SSet.const (X := Δ[0]) (objectVertex B))).paste_horiz sq
  rw [const_comp] at sq'
  have e : overFibreMap γ (objectVertex B) ≫ pullback.fst r _ = pullback.fst _ _ ≫ g :=
    pullback.lift_fst _ _ _
  have h : (MainEquivalence.diagramValueIso T B).hom ≫ overFibreMap γ (objectVertex B) ≫
      sq'.isoPullback.hom ≫ pullback.fst _ _ = Monadicity.valueIncl T _ ≫ g ≫ t := by
    rw [sq'.isoPullback_hom_fst, reassoc_of% e]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g ≫ t)
      (FurtherNotions.isPullback_valueIncl T B).isoPullback_hom_fst)
  refine (congrArg HigherCat.IsWeakEquivalence (pullback.hom_ext ?_
    (stdSimplex.isTerminalObj₀.hom_ext _ _))).mp ((HigherCat.isWeakEquivalence_of_isIso
      (MainEquivalence.diagramValueIso T B).hom).comp ((hγ (objectVertex B)).comp
        (HigherCat.isWeakEquivalence_of_isIso sq'.isoPullback.hom)))
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
    (h.trans (modelFibre_fst (Y := ⟨Over.mk q, hq⟩) m B).symm))

end DerivedGeometry

end
