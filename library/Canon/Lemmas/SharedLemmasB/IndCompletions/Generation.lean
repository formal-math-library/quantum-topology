/-
Objects that generate an ind-completion generate the completed category under finite colimits.
-/
import Canon.Lemmas.SharedLemmasB.IndCompletions.Extension

/-!
# Generation of a category by generators of its ind-completion

* `isClosedUnderColimitsOfShape_map`: a fully faithful functor that preserves colimits of a shape
  takes properties closed under them to properties closed under them.
* `prop_of_isStrongGenerator`: a property that is closed under finite colimits holds for every
  object of a category as soon as it holds for objects that generate the ind-completion.
* `isEquivalence_postcompBilinear_of_embedding`: when the values of a functor of two variables
  generate, its universal property for a target passes to full subcategories of the target that are
  closed under finite colimits.
-/

universe u

open CategoryTheory CategoryTheory.Limits TensorCat

namespace SharedLemmasB.IndCompletions

/-- The image of a property closed under colimits of a shape under a fully faithful functor that
preserves these is closed under them. -/
theorem isClosedUnderColimitsOfShape_map {Q : Type*} [Category* Q] {P : Type*} [Category* P]
    (K : Q ⥤ P) [K.Full] [K.Faithful] (J : Type*) [Category* J] [HasColimitsOfShape J Q]
    [PreservesColimitsOfShape J K] (S : ObjectProperty Q) [S.IsClosedUnderIsomorphisms]
    [S.IsClosedUnderColimitsOfShape J] : (S.map K).IsClosedUnderColimitsOfShape J := by
  refine ⟨fun X ⟨p⟩ => ?_⟩
  let F : J ⥤ Q := Functor.essImage.liftFunctor p.diag K fun j =>
    have ⟨x, _, e⟩ := p.prop_diag_obj j
    ⟨x, e⟩
  let a : F ⋙ K ≅ p.diag := Functor.essImage.liftFunctorCompIso _ _ _
  have hF (j : J) : S (F.obj j) := by
    obtain ⟨x, hx, ⟨e⟩⟩ := p.prop_diag_obj j
    exact S.prop_of_iso (K.preimageIso (e ≪≫ (a.app j).symm)) hx
  exact ⟨colimit F, S.prop_colimit F hF, ⟨(isColimitOfPreserves K
    (colimit.isColimit F)).coconePointsIsoOfNatIso p.isColimit a⟩⟩

attribute [local instance] Cardinal.fact_isRegular_aleph0 in
/-- A property of the objects of a category with finite colimits that is closed under these holds
for all objects as soon as it holds for objects that generate the ind-completion. -/
theorem prop_of_isStrongGenerator {Q : Type (u + 1)} [Category.{u} Q] {P : Type (u + 1)}
    [Category.{u} P] [HasColimitsOfSize.{u, u} P] {K : Q ⥤ P} [HasFiniteColimits Q]
    [PreservesFiniteColimits K] (hK : PrTensor.IsIndCompletion K) {G : ObjectProperty P}
    [ObjectProperty.Small.{u} G] (hG : G.IsStrongGenerator) (S : ObjectProperty Q)
    [S.IsClosedUnderIsomorphisms]
    (hS : ∀ (J : Type u) [SmallCategory J] [FinCategory J], S.IsClosedUnderColimitsOfShape J)
    (h : G ≤ S.map K) (q : Q) : S q := by
  have := hK.full
  have := hK.faithful
  have hG' : G ≤ isCardinalPresentable P Cardinal.aleph0.{u} := fun X hX => by
    obtain ⟨x, -, ⟨e⟩⟩ := (S.prop_map_iff K X).1 (h X hX)
    have : IsCardinalPresentable (K.obj x) Cardinal.aleph0.{u} := hK.isFinitelyPresentable_obj x
    exact isCardinalPresentable_of_iso e _
  have hq : isCardinalPresentable P Cardinal.aleph0.{u} (K.obj q) := hK.isFinitelyPresentable_obj q
  rw [IsStrongGenerator.colimitsCardinalClosure_eq_isCardinalPresentable hG hG'] at hq
  have key : G.colimitsCardinalClosure Cardinal.aleph0.{u} ≤ S.map K := by
    refine G.colimitsCardinalClosure_le _ (fun J _ hJ => ?_) h
    obtain ⟨_⟩ := (Arrow.finite_iff J).1 ((hasCardinalLT_aleph0_iff _).1 hJ)
    have := hS J
    exact isClosedUnderColimitsOfShape_map K J S
  obtain ⟨x, hx, ⟨e⟩⟩ := (S.prop_map_iff K _).1 (key _ hq)
  exact S.prop_of_iso (K.preimageIso e) hx

variable {k : Type u} [Field k] {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]
variable {E' : Type (u + 1)} [Category.{u} E'] [Preadditive E'] [Linear k E']
variable (Y : E ⥤ E') [Y.Full] [Y.Faithful] [Y.Additive] [Y.Linear k]

/-- A functor is right exact and linear when its composite with a fully faithful linear functor
is. -/
theorem isRightExactLinear_of_comp {X : Type (u + 1)} [Category.{u} X] [Preadditive X] [Linear k X]
    {G : X ⥤ E} (h : IsRightExactLinear k (G ⋙ Y)) : IsRightExactLinear k G := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨⟨fun {a b f g} => Y.map_injective ?_⟩, ⟨fun {a b} f r => Y.map_injective ?_⟩,
    ⟨fun J _ _ => preservesColimitsOfShape_of_reflects_of_preserves G Y⟩⟩
  · exact ((G ⋙ Y).map_add).trans Y.map_add.symm
  · exact ((G ⋙ Y).map_smul r f).trans (Y.map_smul r _).symm

variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
variable [HasFiniteColimits E] [PreservesFiniteColimits Y]

include Y in
/-- When the values of a functor of two variables generate under finite colimits, its universal
property for a target gives the one for a full subcategory closed under finite colimits. -/
theorem isEquivalence_postcompBilinear_of_embedding {T : M ⥤ N ⥤ P} (hT : IsRightExactBilinear k T)
    (h : (postcompBilinear k E' T hT).IsEquivalence)
    (gen : ∀ (S : ObjectProperty P) [S.IsClosedUnderIsomorphisms],
      (∀ (J : Type u) [SmallCategory J] [FinCategory J], S.IsClosedUnderColimitsOfShape J) →
        (∀ m n, S ((T.obj m).obj n)) → ∀ q, S q) :
    (postcompBilinear k E T hT).IsEquivalence := by
  have hY : IsRightExactLinear k Y := ⟨inferInstance, inferInstance, inferInstance⟩
  let V : (rightExactLinear k P E).FullSubcategory ⥤ (rightExactLinear k P E').FullSubcategory :=
    (rightExactLinear k P E').lift
      ((rightExactLinear k P E).ι ⋙ (Functor.whiskeringRight P E E').obj Y)
      fun G => G.property.comp hY
  let W := (Functor.whiskeringRight M (N ⥤ E) (N ⥤ E')).obj ((Functor.whiskeringRight N E E').obj Y)
  have fW : W.FullyFaithful :=
    ((Functor.FullyFaithful.ofFullyFaithful Y).whiskeringRight N).whiskeringRight M
  have fP := (Functor.FullyFaithful.ofFullyFaithful Y).whiskeringRight P
  let R := postcompBilinear k E T hT
  let R' := postcompBilinear k E' T hT
  exact
    { faithful := ⟨fun {G G'} f g e => by
        have e' : R'.map (V.map f) = R'.map (V.map g) := ObjectProperty.hom_ext _
          (congrArg (fun t : R.obj G ⟶ R.obj G' => W.map t.hom) e)
        exact ObjectProperty.hom_ext _ (fP.map_injective
          (congrArg (fun t => t.hom) (R'.map_injective e')))⟩
      full := ⟨fun {G G'} f => by
        let f' : R'.obj (V.obj G) ⟶ R'.obj (V.obj G') := ObjectProperty.homMk (W.map f.hom)
        obtain ⟨g, hg⟩ := R'.map_surjective f'
        refine ⟨ObjectProperty.homMk (fP.preimage g.hom), ObjectProperty.hom_ext _
          (fW.map_injective (Eq.trans ?_ (congrArg (fun t => t.hom) hg)))⟩
        exact congrArg (fun t => Functor.whiskerLeft T ((Functor.whiskeringRight N P E').map t))
          (fP.map_preimage g.hom)⟩
      essSurj := ⟨fun F => by
        let F' : (rightExactBilinear k M N E').FullSubcategory := ⟨W.obj F.obj,
          fun m => (F.property.1 m).comp hY, fun n => (F.property.2 n).comp hY⟩
        let G := R'.objPreimage F'
        let e : T ⋙ (Functor.whiskeringRight N P E').obj G.obj ≅ W.obj F.obj :=
          (rightExactBilinear k M N E').ι.mapIso (R'.objObjPreimageIso F')
        have hG (q : P) : Y.essImage (G.obj.obj q) := by
          obtain ⟨_, _, _⟩ := G.property
          obtain ⟨x, -, e'⟩ := gen (((⊤ : ObjectProperty E).map Y).inverseImage G.obj)
            (fun J _ _ =>
              have := isClosedUnderColimitsOfShape_map Y J ⊤
              inferInstance)
            (fun m n => ⟨(F.obj.obj m).obj n, trivial, ⟨((e.app m).app n).symm⟩⟩) q
          exact ⟨x, e'⟩
        let G₀ := Functor.essImage.liftFunctor G.obj Y hG
        let a : G₀ ⋙ Y ≅ G.obj := Functor.essImage.liftFunctorCompIso G.obj Y hG
        refine ⟨⟨G₀, isRightExactLinear_of_comp Y (IsRightExactLinear.of_iso a.symm G.property)⟩,
          ⟨ObjectProperty.isoMk _ (fW.preimageIso ?_)⟩⟩
        exact Functor.isoWhiskerLeft T ((Functor.whiskeringRight N P E').mapIso a) ≪≫ e⟩ }

end SharedLemmasB.IndCompletions
