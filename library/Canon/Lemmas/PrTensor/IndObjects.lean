/-
Ind-completions and Mathlib's category of ind-objects.
-/
import Mathlib.CategoryTheory.Limits.Indization.Category
import Mathlib.CategoryTheory.Presentable.Finite

/-!
# Recognising the category of ind-objects

Mathlib's category `Ind C` of ind-objects of `C` comes with the fully faithful functor
`Ind.yoneda : C ⥤ Ind C`. This file relates it to the conditions that recognise an
ind-completion: a functor `I : M₀ ⥤ M` that is fully faithful, has finitely presentable
values, whose target has small filtered colimits, and such that every object of the target is
a small filtered colimit of values of `I`.

* `PrTensorLemmas.isFinitelyPresentable_indYoneda_obj`,
  `PrTensorLemmas.exists_isColimit_indYoneda`: the functor `Ind.yoneda` satisfies the
  conditions.
* `PrTensorLemmas.exists_equivalence_ind`: a functor `I : M₀ ⥤ M` that satisfies them
  identifies `M` with `Ind M₀`, compatibly with `I` and `Ind.yoneda`. The equivalence sends
  `Y` to the presheaf `X ↦ Hom(I X, Y)`.
* `PrTensorLemmas.indCompletion_of_equivalence`: the conditions pass along an equivalence
  of the target categories.
-/

universe v u w₀ w w'

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits Opposite

section Yoneda

variable {C : Type u} [Category.{v} C]

/-- Morphisms out of the image of `X` in the category of ind-objects are the sections over
`X` of the underlying presheaf, naturally. -/
noncomputable def indYonedaCoyonedaIso (X : C) :
    coyoneda.obj (op ((Ind.yoneda (C := C)).obj X)) ≅
      Ind.inclusion C ⋙ (evaluation Cᵒᵖ (Type v)).obj (op X) :=
  NatIso.ofComponents
    (fun A => Equiv.toIso
      ((Ind.inclusion.fullyFaithful (C := C)).homEquiv.trans
        (((Iso.homFromEquiv (Ind.yonedaCompInclusion.app X)).trans yonedaEquiv))))
    (by
      intro A B f
      ext g
      simp [yonedaEquiv, Functor.FullyFaithful.homEquiv, Iso.homFromEquiv])

/-- The image of an object of `C` in the category of ind-objects of `C` is finitely
presentable. -/
theorem isFinitelyPresentable_indYoneda_obj (X : C) :
    IsFinitelyPresentable.{v} ((Ind.yoneda (C := C)).obj X) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimits]
  exact ⟨fun J _ _ => preservesColimitsOfShape_of_natIso (indYonedaCoyonedaIso X).symm⟩

/-- Every ind-object of `C` is the colimit of a small filtered diagram of images of objects
of `C`. -/
theorem exists_isColimit_indYoneda (A : Ind C) :
    ∃ (J : Type v) (_ : SmallCategory J) (_ : IsFiltered J) (F : J ⥤ C)
      (c : Cocone (F ⋙ Ind.yoneda)), Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ A) :=
  ⟨(Ind.presentation A).I, inferInstance, inferInstance, (Ind.presentation A).F,
    colimit.cocone _, ⟨colimit.isColimit _⟩, ⟨Ind.colimitPresentationCompYoneda A⟩⟩

end Yoneda

section Recognition

variable {M₀ : Type w₀} [Category.{u} M₀] {M : Type w} [Category.{u} M] (I : M₀ ⥤ M)

/-- The Yoneda embedding of `M` restricted along `I : M₀ ⥤ M`: an object `Y` of `M` goes to
the presheaf `X ↦ Hom(I X, Y)` on `M₀`. -/
def restrictedYoneda : M ⥤ M₀ᵒᵖ ⥤ Type u :=
  yoneda ⋙ (Functor.whiskeringLeft M₀ᵒᵖ Mᵒᵖ (Type u)).obj I.op

/-- For a fully faithful `I`, the restricted Yoneda functor of `I`, precomposed with `I`, is
the Yoneda embedding of `M₀`. -/
noncomputable def yonedaIsoCompRestrictedYoneda [I.Full] [I.Faithful] :
    yoneda ≅ I ⋙ restrictedYoneda I :=
  NatIso.ofComponents
    (fun X => NatIso.ofComponents
      (fun X' => Equiv.toIso (Functor.FullyFaithful.ofFullyFaithful I).homEquiv)
      (by intros; ext; simp [restrictedYoneda, Functor.FullyFaithful.homEquiv]))
    (by intros; ext; simp [restrictedYoneda, Functor.FullyFaithful.homEquiv])

variable {I}

/-- If the values of `I` are finitely presentable, the restricted Yoneda functor of `I` sends
colimit cocones of small filtered diagrams to colimit cocones. -/
noncomputable def isColimitRestrictedYonedaMapCocone
    (hI : ∀ X, IsFinitelyPresentable.{u} (I.obj X))
    {J : Type u} [SmallCategory J] [IsFiltered J] {G : J ⥤ M} {c : Cocone G}
    (hc : IsColimit c) : IsColimit ((restrictedYoneda I).mapCocone c) :=
  evaluationJointlyReflectsColimits _ fun X =>
    haveI := hI X.unop
    (isColimitOfPreserves (coyoneda.obj (op (I.obj X.unop))) hc : _)

/-- The colimit cocone over `F ⋙ yoneda` that the restricted Yoneda functor of `I` makes of
a colimit cocone over `F ⋙ I`. -/
noncomputable def isColimitPrecomposeMapCocone [I.Full] [I.Faithful]
    (hI : ∀ X, IsFinitelyPresentable.{u} (I.obj X))
    {J : Type u} [SmallCategory J] [IsFiltered J] {F : J ⥤ M₀} {c : Cocone (F ⋙ I)}
    (hc : IsColimit c) :
    IsColimit
      ((Cocone.precompose (Functor.isoWhiskerLeft F (yonedaIsoCompRestrictedYoneda I)).hom).obj
        ((restrictedYoneda I).mapCocone c)) :=
  (IsColimit.precomposeHomEquiv (Functor.isoWhiskerLeft F (yonedaIsoCompRestrictedYoneda I))
    _).symm (isColimitRestrictedYonedaMapCocone hI hc)

/-- If the values of the fully faithful functor `I` are finitely presentable, the restricted
Yoneda functor of `I` sends a small filtered colimit of values of `I` to an ind-object. -/
theorem isIndObject_restrictedYoneda_obj [I.Full] [I.Faithful]
    (hI : ∀ X, IsFinitelyPresentable.{u} (I.obj X)) (Y : M)
    (hY : ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J) (F : J ⥤ M₀)
      (c : Cocone (F ⋙ I)), Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ Y)) :
    IsIndObject ((restrictedYoneda I).obj Y) := by
  obtain ⟨J, _, _, F, c, ⟨hc⟩, ⟨e⟩⟩ := hY
  exact (IsIndObject.mk (IndObjectPresentation.ofCocone _
    (isColimitPrecomposeMapCocone hI hc))).map ((restrictedYoneda I).map e.hom)

/-- If every object of `M` is a colimit of values of `I`, the restricted Yoneda functor of
`I` is faithful. -/
theorem faithful_restrictedYoneda
    (hd : ∀ Y : M, ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J) (F : J ⥤ M₀)
      (c : Cocone (F ⋙ I)), Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ Y)) :
    (restrictedYoneda I).Faithful where
  map_injective {Y Y'} f g h := by
    obtain ⟨J, _, _, F, c, ⟨hc⟩, ⟨e⟩⟩ := hd Y
    rw [← cancel_epi e.hom]
    refine hc.hom_ext fun j => ?_
    have := congrArg (fun φ => φ.app (op (F.obj j)) (c.ι.app j ≫ e.hom)) h
    change (c.ι.app j ≫ e.hom) ≫ f = (c.ι.app j ≫ e.hom) ≫ g at this
    simpa using this

/-- If `I` is full with finitely presentable values and every object of `M` is a small
filtered colimit of values of `I`, the restricted Yoneda functor of `I` is full: a natural
transformation `Hom(I -, Y) ⟶ Hom(I -, Y')` is determined by its values on the legs of a
colimit cocone with point `Y`, and these values form a cocone with point `Y'`. -/
theorem full_restrictedYoneda [I.Full] (hI : ∀ X, IsFinitelyPresentable.{u} (I.obj X))
    (hd : ∀ Y : M, ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J) (F : J ⥤ M₀)
      (c : Cocone (F ⋙ I)), Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ Y)) :
    (restrictedYoneda I).Full where
  map_surjective {Y Y'} φ := by
    obtain ⟨J, _, _, F, c, ⟨hc⟩, ⟨e⟩⟩ := hd Y
    -- the natural transformation as a family of maps between sets of morphisms
    obtain ⟨ψ, hψ, hψφ⟩ : ∃ ψ : ∀ X : M₀, (I.obj X ⟶ Y) → (I.obj X ⟶ Y'),
        (∀ {X X' : M₀} (b : X ⟶ X') (a : I.obj X' ⟶ Y),
          ψ X (I.map b ≫ a) = I.map b ≫ ψ X' a) ∧
          ∀ (X : M₀) (a : I.obj X ⟶ Y), φ.app (op X) a = ψ X a :=
      ⟨fun X a => φ.app (op X) a, fun b a => NatTrans.naturality_apply φ b.op a,
        fun _ _ => rfl⟩
    let s : Cocone (F ⋙ I) :=
      { pt := Y'
        ι :=
          { app := fun j => ψ (F.obj j) (c.ι.app j ≫ e.hom)
            naturality := fun j j' w => by
              have hw : I.map (F.map w) ≫ c.ι.app j' = c.ι.app j := c.w w
              change I.map (F.map w) ≫ ψ (F.obj j') (c.ι.app j' ≫ e.hom) =
                ψ (F.obj j) (c.ι.app j ≫ e.hom) ≫ 𝟙 Y'
              rw [Category.comp_id, ← hψ, ← Category.assoc, hw] } }
    have hs : ∀ j, c.ι.app j ≫ hc.desc s = ψ (F.obj j) (c.ι.app j ≫ e.hom) :=
      fun j => hc.fac s j
    refine ⟨e.inv ≫ hc.desc s, ?_⟩
    ext ⟨X⟩ a'
    obtain ⟨a, rfl⟩ : ∃ a : I.obj X ⟶ Y, a = a' := ⟨a', rfl⟩
    have := hI X
    obtain ⟨j, p, hp⟩ := IsFinitelyPresentable.exists_hom_of_isColimit (X := I.obj X) hc
      (a ≫ e.inv)
    obtain ⟨b, rfl⟩ := I.map_surjective p
    have ha : a = I.map b ≫ c.ι.app j ≫ e.hom := by
      rw [← Category.assoc, hp, Category.assoc, e.inv_hom_id, Category.comp_id]
    refine Eq.trans ?_ (hψφ X a).symm
    change a ≫ e.inv ≫ hc.desc s = ψ X a
    rw [ha, hψ, ← hs]
    simp only [Category.assoc, e.hom_inv_id_assoc]

section Equivalence

variable [I.Full] [I.Faithful] (hI : ∀ X, IsFinitelyPresentable.{u} (I.obj X))
  (hd : ∀ Y : M, ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J) (F : J ⥤ M₀)
    (c : Cocone (F ⋙ I)), Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ Y))

/-- The functor from `M` to the category of ind-objects of `M₀` that the restricted Yoneda
functor of `I` gives. -/
noncomputable def toInd : M ⥤ Ind M₀ :=
  ObjectProperty.lift _ (restrictedYoneda I)
      (fun Y => isIndObject_restrictedYoneda_obj hI Y (hd Y)) ⋙
    (Ind.equivalence M₀).inverse

/-- The functor `toInd`, followed by the inclusion of ind-objects into presheaves, is the
restricted Yoneda functor of `I`. -/
noncomputable def toIndCompInclusion : toInd hI hd ⋙ Ind.inclusion M₀ ≅ restrictedYoneda I :=
  Functor.isoWhiskerLeft (ObjectProperty.lift _ _ _)
    (Functor.isoWhiskerRight (Ind.equivalence M₀).counitIso (ObjectProperty.ι _))

/-- The functor `toInd` restricts along `I` to the canonical functor from `M₀` to its
ind-objects. -/
noncomputable def compToIndIso : I ⋙ toInd hI hd ≅ Ind.yoneda :=
  ((Ind.inclusion.fullyFaithful (C := M₀)).whiskeringRight M₀).preimageIso
    (Functor.isoWhiskerLeft I (toIndCompInclusion hI hd) ≪≫
      (yonedaIsoCompRestrictedYoneda I).symm ≪≫ Ind.yonedaCompInclusion.symm)

/-- The functor `toInd` is faithful. -/
theorem faithful_toInd : (toInd hI hd).Faithful :=
  have := faithful_restrictedYoneda hd
  Functor.Faithful.of_comp_iso (toIndCompInclusion hI hd)

/-- The functor `toInd` is full. -/
theorem full_toInd : (toInd hI hd).Full :=
  have := full_restrictedYoneda hI hd
  Functor.Full.of_comp_faithful_iso (toIndCompInclusion hI hd)

/-- The functor `toInd` is essentially surjective: an ind-object presented by a filtered
diagram `F` in `M₀` is the image of the colimit of `F ⋙ I` in `M`. -/
theorem essSurj_toInd [HasFilteredColimitsOfSize.{u, u} M] : (toInd hI hd).EssSurj where
  mem_essImage A := by
    let P := Ind.presentation A
    have : HasColimitsOfShape P.I M := HasFilteredColimitsOfSize.HasColimitsOfShape P.I
    let Y : M := colimit (P.F ⋙ I)
    have e1 : (restrictedYoneda I).obj Y ≅ (Ind.inclusion M₀).obj A :=
      IsColimit.coconePointUniqueUpToIso
        (isColimitPrecomposeMapCocone hI (colimit.isColimit (P.F ⋙ I))) P.coconeIsColimit
    exact ⟨Y, ⟨(Ind.inclusion.fullyFaithful (C := M₀)).preimageIso
      ((toIndCompInclusion hI hd).app Y ≪≫ e1)⟩⟩

include hI hd in
/-- The recognition of ind-completions: if `I : M₀ ⥤ M` is fully faithful with finitely
presentable values, `M` has small filtered colimits and every object of `M` is a small
filtered colimit of values of `I`, then `M` is equivalent to the category of ind-objects of
`M₀`, by an equivalence that restricts along `I` to the canonical functor from `M₀` to its
ind-objects. -/
theorem exists_equivalence_ind [HasFilteredColimitsOfSize.{u, u} M] :
    ∃ E : M ≌ Ind M₀, Nonempty (I ⋙ E.functor ≅ Ind.yoneda) := by
  have := faithful_toInd hI hd
  have := full_toInd hI hd
  have := essSurj_toInd hI hd
  have : (toInd hI hd).IsEquivalence := {}
  exact ⟨(toInd hI hd).asEquivalence, ⟨compToIndIso hI hd⟩⟩

end Equivalence

section Transport

variable {M' : Type w'} [Category.{u} M']

/-- The conditions that recognise an ind-completion pass along an equivalence of the target
categories: if `I' : M₀ ⥤ M'` is fully faithful with finitely presentable values, `M'` has
small filtered colimits and every object of `M'` is a small filtered colimit of values of
`I'`, then the same holds for every `I : M₀ ⥤ M` that an equivalence `M ≌ M'` carries to
`I'`. -/
theorem indCompletion_of_equivalence (I : M₀ ⥤ M) (I' : M₀ ⥤ M') (E : M ≌ M')
    (e : I ⋙ E.functor ≅ I') [I'.Full] [I'.Faithful]
    (hI' : ∀ X, IsFinitelyPresentable.{u} (I'.obj X)) [HasFilteredColimitsOfSize.{u, u} M']
    (hd' : ∀ Y : M', ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J) (F : J ⥤ M₀)
      (c : Cocone (F ⋙ I')), Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ Y)) :
    I.Full ∧ I.Faithful ∧ (∀ X, IsFinitelyPresentable.{u} (I.obj X)) ∧
      HasFilteredColimitsOfSize.{u, u} M ∧
      ∀ Y : M, ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J) (F : J ⥤ M₀)
        (c : Cocone (F ⋙ I)), Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ Y) := by
  let i : I ≅ I' ⋙ E.inverse :=
    (Functor.rightUnitor I).symm ≪≫ Functor.isoWhiskerLeft I E.unitIso ≪≫
      (Functor.associator I E.functor E.inverse).symm ≪≫ Functor.isoWhiskerRight e E.inverse
  refine ⟨Functor.Full.of_iso i.symm, Functor.Faithful.of_iso i.symm, fun X => ?_,
    ⟨fun J _ _ => Adjunction.hasColimitsOfShape_of_equivalence E.functor⟩, fun Y => ?_⟩
  · have : Fact (Cardinal.aleph0.{u}).IsRegular := Cardinal.fact_isRegular_aleph0
    have := hI' X
    have : IsFinitelyPresentable.{u} ((I' ⋙ E.inverse).obj X) :=
      isCardinalPresentable_of_isEquivalence (I'.obj X) _ E.inverse
    exact isCardinalPresentable_of_iso (i.symm.app X) _
  · obtain ⟨J, _, _, F, c', ⟨hc'⟩, ⟨e'⟩⟩ := hd' (E.functor.obj Y)
    exact ⟨J, inferInstance, inferInstance, F,
      (Cocone.precompose (Functor.isoWhiskerLeft F i).hom).obj (E.inverse.mapCocone c'),
      ⟨(IsColimit.precomposeHomEquiv (Functor.isoWhiskerLeft F i) _).symm
        (isColimitOfPreserves E.inverse hc')⟩,
      ⟨E.inverse.mapIso e' ≪≫ (E.unitIso.app Y).symm⟩⟩

end Transport

end Recognition

end PrTensorLemmas
