import Canon.Bridge.Proofs.InfinityCat.PrLLimits.Pullback
import Canon.Bridge.Proofs.InfinityCat.PrLimits.MappingParts
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.InfinityCat.PrLimits.PullbackR

/-!
# Pullbacks in `PrL`

A cocontinuous functor between presentable infinity-categories is, up to equivalence, the
isofibration of its invertible arrows, and a strict pullback along such an isofibration is
presentable with strict pullbacks of mapping objects.  So in the opposite categories every span
has a colimit, preserved by forgetting presentability (Lurie, *Higher topos theory*,
Proposition 5.5.3.13).

## Main results

* `InfinityCat.PresentableObj.invertsEdge_ofNerve_op`: equivalences are invertible.
* `InfinityCat.PresentableObj.hasPreservedColimit_span_op`: pullbacks in `PrL`.
-/

universe w u

open CategoryTheory SSet Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite Limits HomotopicalAlgebra InfinityCat CoherentNerve SatakeTheory.RankOne.CoherentNerve
open SSet.modelCategoryQuillen

namespace SatakeTheory.RankOne.InfinityCat.PresentableObj

open _root_.InfinityCat.PresentableObj

/-- An edge of mappings between parallel morphisms lies in the mapping space. -/
theorem exists_edge_mappingSpace {A B : PresentableObj.{w, u}} {f g : A ⟶ B}
    (h : AreNaturallyEquivalent f.1 g.1) :
    ∃ s : (sHom A B) _⦋1⦌,
      (sHom A B).δ 1 s = homEquiv' A B f ∧ (sHom A B).δ 0 s = homEquiv' A B g := by
  obtain ⟨⟨s, hs⟩, h₁, h₀⟩ := CatObj.exists_edge_mappingSpace (A :=
    PresentableObj.forget.{w, u}.obj A)
    (B := PresentableObj.forget.{w, u}.obj B) (f := f.1) (g := g.1) h
  have e₁ := (congrArg Subtype.val h₁ :)
  have e₀ := (congrArg Subtype.val h₀ :)
  refine ⟨⟨s, hs, mem_fullSubcomplex_of_edge (X := sHom A.carrier B.carrier)
    (Edge.mk s e₁ e₀) ?_ ?_⟩, Subtype.ext e₁, Subtype.ext e₀⟩
  · change SSet.PreservesSmallColimits.{w} ((homEquiv' _ _).symm _)
    exact (Equiv.symm_apply_apply (homEquiv' A.carrier B.carrier) f.1).symm ▸ f.2
  · change SSet.PreservesSmallColimits.{w} ((homEquiv' _ _).symm _)
    exact (Equiv.symm_apply_apply (homEquiv' A.carrier B.carrier) g.1).symm ▸ g.2

/-- An equivalence is an invertible edge of the opposite of `PrL`. -/
theorem invertsEdge_ofNerve_op {A B : PresentableObj.{w, u}} (f : A ⟶ B)
    (hf : IsEquivalence f.1) :
    InvertsEdge (ofNerve PresentableObj.{w, u}ᵒᵖ) (ComposableArrows.mk₁ f.op) := by
  obtain ⟨_, _, g, h₁, h₂⟩ := hf
  have hge : IsEquivalence g := ⟨inferInstance, inferInstance, f.1, h₂.symm, h₁.symm⟩
  let g' : B ⟶ A := ⟨g, hge.preservesSmallColimits⟩
  obtain ⟨s, hs₁, hs₀⟩ := exists_edge_mappingSpace (A := A) (B := A) (f := 𝟙 A) (g := f ≫ g') h₁
  obtain ⟨t, ht₁, ht₀⟩ :=
    exists_edge_mappingSpace (A := B) (B := B) (f := 𝟙 B) (g := g' ≫ f) h₂.symm
  have : ∀ X Y : PresentableObj.{w, u}ᵒᵖ, KanComplex (sHom X Y) := kanComplex_sHom_op
  obtain ⟨e, he, hinv⟩ :=
    exists_invStruct_of_homotopies (C := PresentableObj.{w, u}ᵒᵖ) f.op g'.op t ht₁ ht₀ s hs₁ hs₀
  exact isInvertibleEdge_of_edge_eq he ((isInvertibleEdge_iff_edge e).2 ⟨hinv.some.ofEq rfl⟩)

/-- The image of a morphism under the opposite of forgetting presentability. -/
theorem underlying_oppositeFunctor_forget {A B : PresentableObj.{w, u}} (f : A ⟶ B) :
    (CoherentNerve.underlying (CoherentNerve.oppositeFunctor PresentableObj.forget.{w, u})).map f.op
    =
      (show PresentableObj.forget.{w, u}.obj A ⟶ PresentableObj.forget.{w, u}.obj B from f.1).op :=
      by
  rw [underlying_map]
  exact (Equiv.symm_apply_eq _).2 rfl

open arrowsFrom in
/-- **Pullbacks in `PrL`, preserved by forgetting presentability.** -/
theorem hasPreservedColimit_span_op
    (σ : pushout intervalZero.{u + 1} intervalZero.{u + 1} ⟶
      SimplicialNerve PresentableObj.{w, u}ᵒᵖ) :
    HasPreservedColimit (mapOfEnriched (oppositeFunctor PresentableObj.forget.{w, u})) σ := by
  have : ∀ X Y : PresentableObj.{w, u}ᵒᵖ, KanComplex (sHom X Y) := kanComplex_sHom_op
  have : ∀ X Y : CatObj.{u}, KanComplex (sHom X Y) := CatObj.kanComplex_sHom
  have : ∀ X Y : CatObj.{u}ᵒᵖ, KanComplex (sHom X Y) := kanComplex_sHom_op
  have : Quasicategory (SimplicialNerve PresentableObj.{w, u}ᵒᵖ) := quasicategory_simplicialNerve
  have : Quasicategory (SimplicialNerve CatObj.{u}ᵒᵖ) := quasicategory_simplicialNerve
  obtain ⟨B₀, Y₀, Z₀, g₀, g₀', hl, hr⟩ := exists_span_eq_edgeMap σ
  obtain ⟨B, rfl⟩ : ∃ B, op B = B₀ := ⟨B₀.unop, rfl⟩
  obtain ⟨Y, rfl⟩ : ∃ Y, op Y = Y₀ := ⟨Y₀.unop, rfl⟩
  obtain ⟨Z, rfl⟩ : ∃ Z, op Z = Z₀ := ⟨Z₀.unop, rfl⟩
  obtain ⟨g, rfl⟩ : ∃ g : Y ⟶ B, g.op = g₀ := ⟨g₀.unop, rfl⟩
  obtain ⟨g', rfl⟩ : ∃ g' : Z ⟶ B, g'.op = g₀' := ⟨g₀'.unop, rfl⟩
  let M : SSet.{u} := (invertiblePart g.1 : SSet.{u})
  have hi : InfinityCat.IsIsofibration ((invertiblePart g.1).ι ≫ π g.1) :=
    isIsofibration_invertiblePart_π
  have : Quasicategory M := hi.1
  have hb := trivialFibrations_invertiblePart_base (F := g.1)
  have hbe : IsEquivalence ((invertiblePart g.1).ι ≫ base g.1) :=
    isEquivalence_of_trivialFibration _ fun n =>
      hb _ (MorphismProperty.monomorphisms.infer_property _)
  have hse : IsEquivalence (idArrowPart g.1) :=
    hbe.of_comp_right (idArrowPart_base.symm ▸ isEquivalence_of_isIso (𝟙 Y.carrier))
  have hM : InfinityCat.IsPresentable.{w} M :=
    (isPresentable_iff_of_trivialFibration hb).2 Y.isPresentable
  have hic : SSet.PreservesSmallColimits.{w} ((invertiblePart g.1).ι ≫ π g.1) := by
    have e := (areNaturallyEquivalent_of_comp_eq hb
      (f := ((invertiblePart g.1).ι ≫ base g.1) ≫ idArrowPart g.1) (g := 𝟙 _)
      (by rw [Category.assoc, idArrowPart_base, Category.comp_id, Category.id_comp])).comp_right
        ((invertiblePart g.1).ι ≫ π g.1)
    rw [Category.id_comp, Category.assoc, idArrowPart_π] at e
    exact preservesSmallColimits_of_areNaturallyEquivalent
      (fun K hK => hasColimitsOfShape_of_isCocomplete B.isPresentable.1 hK)
      (preservesSmallColimits_comp hbe.preservesSmallColimits g.2) e
  have sq := IsPullback.of_hasPullback g'.1 ((invertiblePart g.1).ι ≫ π g.1)
  have : Quasicategory (pullback g'.1 ((invertiblePart g.1).ι ≫ π g.1)) :=
    (hi.of_isPullback sq.flip).1
  obtain ⟨-, ha, hb'⟩ :=
    cocontinuous_of_isPullback hi sq Z.isPresentable.1 hM.1 g'.2 hic
  let P : PresentableObj.{w, u} := ⟨pullback g'.1 ((invertiblePart g.1).ι ≫ π g.1), inferInstance,
    isPresentable_of_isPullback_isofibration sq hi Z.isPresentable hM B.isPresentable g'.2 hic⟩
  let T : PresentableObj.{w, u} := ⟨M, inferInstance, hM⟩
  let i : T ⟶ B := ⟨_, hic⟩
  let a : P ⟶ T := ⟨pullback.snd g'.1 ((invertiblePart g.1).ι ≫ π g.1), hb'⟩
  let b : P ⟶ Z := ⟨pullback.fst g'.1 ((invertiblePart g.1).ι ≫ π g.1), ha⟩
  let r : Y ⟶ T := ⟨idArrowPart g.1, hse.preservesSmallColimits⟩
  have w : i.op ≫ a.op = g'.op ≫ b.op :=
    congrArg Quiver.Hom.op (Subtype.ext (sq.w.symm : a.1 ≫ i.1 = b.1 ≫ g'.1))
  refine hasPreservedColimit_span (oppositeFunctor PresentableObj.forget.{w, u}) w
    (isPullback_eHomWhiskerRight_op fun X => (isPullback_eHomWhiskerLeft X
      (a := b) (b := a) (f := g') (g := i) sq hi.2.2.1).flip)
    (fibration_eHomWhiskerRight_op fun X => fibration_eHomWhiskerLeft X hi)
    ?_ ?_ (invertsEdge_ofNerve_op r hse) σ
    (hl.trans (congrArg edgeMap (congrArg Quiver.Hom.op (Subtype.ext idArrowPart_π.symm)))) hr
  · rw [underlying_oppositeFunctor_forget, underlying_oppositeFunctor_forget,
      underlying_oppositeFunctor_forget, underlying_oppositeFunctor_forget]
    exact isPullback_eHomWhiskerRight_op fun X =>
      (CatObj.isPullback_eHomWhiskerLeft X hi.2.2.1 sq).flip
  · rw [underlying_oppositeFunctor_forget]
    exact fibration_eHomWhiskerRight_op fun X => CatObj.fibration_eHomWhiskerLeft X hi

end SatakeTheory.RankOne.InfinityCat.PresentableObj
