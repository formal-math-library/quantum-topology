import Canon.Other.Proofs.Category.DeligneKellyProduct
import Canon.Other.Proofs.Lemmas.Category.CocontinuousLinear
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Presentable.StrongGenerator

/-!
# Test categories of Deligne–Kelly products

The universal properties of Deligne–Kelly products are asked for test categories with objects in
the universe `max u (v + 1)`, in which the large locally presentable categories live. They pass
along equivalences by cocontinuous linear functors, so they hold for every test category with few
enough objects, in particular for one in the universe of the product.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w v u u' u'' u₁ u₂ w₁ r

section Shrunk

variable {L : Type u'} [Category.{v} L] [IsLocallyPresentable.{v} L] {T : Type r} (F : T ≃ L)

/-- A category induced along a bijection of objects from a locally presentable one is locally
presentable. -/
theorem isLocallyPresentable_inducedCategory :
    IsLocallyPresentable.{v} (InducedCategory L F) := by
  obtain ⟨κ, hκ, h⟩ := IsLocallyPresentable.exists_cardinal.{v} L
  have : Fact κ.IsRegular := hκ
  let D' := inducedFunctor (F : T → L)
  have : HasColimitsOfSize.{v, v} (InducedCategory L F) :=
    ⟨fun J _ ↦ Adjunction.hasColimitsOfShape_of_equivalence D'⟩
  obtain ⟨P, hP, hP', hP''⟩ :=
    (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator L κ).1 inferInstance
  have : ObjectProperty.Small.{v} P := hP
  let g : Subtype P → InducedCategory L F := fun X ↦ D'.objPreimage X.1
  let c : ∀ X : Subtype P, D'.obj (g X) ≅ X.1 := fun X ↦ D'.objObjPreimageIso X.1
  refine ⟨κ, hκ, (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator _ κ).2
    ⟨ObjectProperty.ofObj g, inferInstance, ?_, ?_⟩⟩
  · obtain ⟨hs, hm⟩ := ObjectProperty.isStrongGenerator_iff.1 hP'
    refine ObjectProperty.isStrongGenerator_iff.2 ⟨fun X Y f f' hf ↦ ?_, fun X Y i _ hi ↦ ?_⟩
    · refine D'.map_injective (hs _ _ fun G hG l ↦ ?_)
      have e := congrArg D'.map (hf _ ⟨⟨G, hG⟩⟩ (D'.preimage ((c ⟨G, hG⟩).hom ≫ l)))
      simp only [Functor.map_comp, Functor.map_preimage, Category.assoc, cancel_epi] at e
      exact e
    · have : IsIso (D'.map i) := hm (D'.map i) fun G hG l ↦ by
        obtain ⟨m, hm'⟩ := hi _ ⟨⟨G, hG⟩⟩ (D'.preimage ((c ⟨G, hG⟩).hom ≫ l))
        refine ⟨(c ⟨G, hG⟩).inv ≫ D'.map m, ?_⟩
        have e := congrArg D'.map hm'
        simp only [Functor.map_comp, Functor.map_preimage] at e
        exact (Category.assoc _ _ _).trans ((congrArg _ e).trans (Iso.inv_hom_id_assoc _ _))
      exact isIso_of_fully_faithful D' i
  · rintro _ ⟨X⟩
    have : IsCardinalPresentable X.1 κ := hP'' X.1 X.2
    have := isCardinalPresentable_of_equivalence X.1 κ D'.asEquivalence.symm
    exact this

end Shrunk

section Plain

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  {L : Type u'} [Category.{v} L] [Preadditive L] [Linear k L]
  {L' : Type u''} [Category.{v} L'] [Preadditive L'] [Linear k L']

/-- The universal property of a bifunctor for one test category gives it for an equivalent one. -/
theorem IsCocontinuousBilinear.isEquivalence_core_postcomp_of_equivalence {B : C ⥤ D ⥤ P}
    (h : IsCocontinuousBilinear k B) (e : L ≌ L') (hU : IsCocontinuousLinear k e.functor)
    (hV : IsCocontinuousLinear k e.inverse) [(h.postcomp k L').core.IsEquivalence] :
    (h.postcomp k L).core.IsEquivalence := by
  let R : CocontinuousLinearFunctor k P L ⥤ CocontinuousLinearFunctor k P L' :=
    ObjectProperty.lift (cocontinuousLinearFunctors k P L')
      (ObjectProperty.ι _ ⋙ (Functor.whiskeringRight P L L').obj e.functor)
      fun G ↦ G.property.comp hU
  let S : CocontinuousBilinearFunctor k C D L ⥤ CocontinuousBilinearFunctor k C D L' :=
    ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ (Functor.whiskeringRight C _ _).obj
      ((Functor.whiskeringRight D L L').obj e.functor)) fun F ↦ F.property.comp k hU
  have : R.EssSurj := ⟨fun G ↦ ⟨⟨G.obj ⋙ e.inverse, G.property.comp hV⟩,
    ⟨ObjectProperty.isoMk _ (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft G.obj e.counitIso ≪≫ Functor.rightUnitor _)⟩⟩⟩
  have : S.EssSurj := ⟨fun F ↦ ⟨⟨_, F.property.comp k hV⟩,
    ⟨ObjectProperty.isoMk _ (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft F.obj ((Functor.whiskeringRightObjCompIso e.inverse e.functor) ≪≫
        (Functor.whiskeringRight D L' L').mapIso e.counitIso ≪≫
          Functor.whiskeringRightObjIdIso) ≪≫ Functor.rightUnitor _)⟩⟩⟩
  have : R.Faithful := ⟨fun h ↦ ObjectProperty.hom_ext _
    (((Functor.whiskeringRight P L L').obj e.functor).map_injective (congrArg (·.hom) h))⟩
  have : R.Full := ⟨fun t ↦
    ⟨ObjectProperty.homMk (((Functor.whiskeringRight P L L').obj e.functor).preimage t.hom),
      ObjectProperty.hom_ext _
        (((Functor.whiskeringRight P L L').obj e.functor).map_preimage t.hom)⟩⟩
  have : R.IsEquivalence := { }
  have : S.IsEquivalence := { }
  let i : h.postcomp k L ⋙ S ≅ R ⋙ h.postcomp k L' :=
    NatIso.ofComponents (fun G ↦ ObjectProperty.isoMk _ (Iso.refl _)) fun f ↦
      ObjectProperty.hom_ext _ ((Category.comp_id _).trans (Category.id_comp _).symm)
  have : R.core.IsEquivalence := R.asEquivalence.core.isEquivalence_functor
  have : S.core.IsEquivalence := S.asEquivalence.core.isEquivalence_functor
  have : ((h.postcomp k L).core ⋙ S.core).IsEquivalence :=
    Functor.isEquivalence_of_iso ((Functor.coreComp R (h.postcomp k L')).symm ≪≫ i.symm.core ≪≫
      Functor.coreComp (h.postcomp k L) S)
  exact Functor.isEquivalence_of_comp_right _ S.core

end Plain

section Balanced

variable {k : Type w} [CommRing k] {A : Type w₁} [Category.{v} A] [MonoidalCategory A]
  {M : Type u₁} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction A M]
  {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction A N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  {L : Type u'} [Category.{v} L] [Preadditive L] [Linear k L]
  {L' : Type u''} [Category.{v} L'] [Preadditive L'] [Linear k L']

namespace BalancedFunctor

/-- The universal property of a balanced functor for one test category gives it for an equivalent
one. -/
theorem isEquivalence_cocontinuousPostcomp_of_equivalence {B : BalancedFunctor k A M N P}
    (h : IsCocontinuousBilinear k B.toFunctor) (e : L ≌ L')
    (hU : IsCocontinuousLinear k e.functor) (hV : IsCocontinuousLinear k e.inverse)
    [(cocontinuousPostcomp h L').IsEquivalence] : (cocontinuousPostcomp h L).IsEquivalence := by
  let U : RightExactLinearFunctor k L L' := ⟨e.functor, hU.isRightExactLinear k⟩
  let V : RightExactLinearFunctor k L' L := ⟨e.inverse, hV.isRightExactLinear k⟩
  let R : CocontinuousLinearFunctor k P L ⥤ CocontinuousLinearFunctor k P L' :=
    ObjectProperty.lift (cocontinuousLinearFunctors k P L')
      (ObjectProperty.ι _ ⋙ (Functor.whiskeringRight P L L').obj e.functor)
      fun G ↦ G.property.comp hU
  let S : CocontinuousBalancedFunctor k A M N L ⥤ CocontinuousBalancedFunctor k A M N L' :=
    { obj := fun F ↦ ⟨F.obj.postcompObj U, F.property.comp k hU⟩
      map := fun t ↦ ObjectProperty.homMk
        { toNatTrans := Functor.whiskerRight t.hom.toNatTrans
            ((Functor.whiskeringRight N L L').obj e.functor)
          comm := fun m c n ↦ by
            exact (e.functor.map_comp _ _).symm.trans
              ((congrArg e.functor.map (t.hom.comm m c n)).trans (e.functor.map_comp _ _)) }
      map_id := fun F ↦ ObjectProperty.hom_ext _ (hom_ext (by
        ext m n; exact e.functor.map_id _))
      map_comp := fun t t' ↦ ObjectProperty.hom_ext _ (hom_ext (by
        ext m n; exact e.functor.map_comp _ _)) }
  have : R.EssSurj := ⟨fun G ↦ ⟨⟨G.obj ⋙ e.inverse, G.property.comp hV⟩,
    ⟨ObjectProperty.isoMk _ (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft G.obj e.counitIso ≪≫ Functor.rightUnitor _)⟩⟩⟩
  have : R.Faithful := ⟨fun h ↦ ObjectProperty.hom_ext _
    (((Functor.whiskeringRight P L L').obj e.functor).map_injective (congrArg (·.hom) h))⟩
  have : R.Full := ⟨fun t ↦
    ⟨ObjectProperty.homMk (((Functor.whiskeringRight P L L').obj e.functor).preimage t.hom),
      ObjectProperty.hom_ext _
        (((Functor.whiskeringRight P L L').obj e.functor).map_preimage t.hom)⟩⟩
  have : R.IsEquivalence := { }
  have : S.Faithful := ⟨fun {F F'} t t' ht ↦ ObjectProperty.hom_ext _ (hom_ext (by
    ext m n
    exact e.functor.map_injective
      (congrArg (fun s : S.obj F ⟶ S.obj F' ↦ (s.hom.toNatTrans.app m).app n) ht)))⟩
  have : S.Full := ⟨fun {F F'} t ↦ ⟨ObjectProperty.homMk
      { toNatTrans :=
          { app := fun m ↦
              { app := fun n ↦ e.functor.preimage ((t.hom.toNatTrans.app m).app n)
                naturality := fun n n' f ↦ e.functor.map_injective (by
                  rw [Functor.map_comp, Functor.map_comp]
                  erw [Functor.map_preimage, Functor.map_preimage]
                  exact (t.hom.toNatTrans.app m).naturality f) }
            naturality := fun m m' f ↦ NatTrans.ext (funext fun n ↦ e.functor.map_injective (by
              rw [NatTrans.comp_app, NatTrans.comp_app, Functor.map_comp, Functor.map_comp]
              erw [Functor.map_preimage, Functor.map_preimage]
              exact congr(($(t.hom.toNatTrans.naturality f)).app n))) }
        comm := fun m c n ↦ e.functor.map_injective (by
          rw [Functor.map_comp, Functor.map_comp]
          erw [Functor.map_preimage, Functor.map_preimage]
          exact t.hom.comm m c n) },
    ObjectProperty.hom_ext _ (hom_ext (NatTrans.ext (funext fun m ↦ NatTrans.ext (funext fun n ↦
      e.functor.map_preimage _))))⟩⟩
  have : S.EssSurj := ⟨fun F ↦ ⟨⟨F.obj.postcompObj V, F.property.comp k hV⟩,
    ⟨ObjectProperty.isoMk _
      { hom :=
          { toNatTrans :=
              { app := fun m ↦
                  { app := fun n ↦ e.counitIso.hom.app ((F.obj.toFunctor.obj m).obj n)
                    naturality := fun n n' f ↦
                      e.counitIso.hom.naturality ((F.obj.toFunctor.obj m).map f) }
                naturality := fun m m' f ↦ NatTrans.ext (funext fun n ↦
                  e.counitIso.hom.naturality ((F.obj.toFunctor.map f).app n)) }
            comm := fun m c n ↦ e.counitIso.hom.naturality (F.obj.balance m c n).hom }
        inv :=
          { toNatTrans :=
              { app := fun m ↦
                  { app := fun n ↦ e.counitIso.inv.app ((F.obj.toFunctor.obj m).obj n)
                    naturality := fun n n' f ↦
                      e.counitIso.inv.naturality ((F.obj.toFunctor.obj m).map f) }
                naturality := fun m m' f ↦ NatTrans.ext (funext fun n ↦
                  e.counitIso.inv.naturality ((F.obj.toFunctor.map f).app n)) }
            comm := fun m c n ↦ e.counitIso.inv.naturality (F.obj.balance m c n).hom }
        hom_inv_id := hom_ext (NatTrans.ext (funext fun m ↦ NatTrans.ext (funext fun n ↦
          e.counitIso.hom_inv_id_app _)))
        inv_hom_id := hom_ext (NatTrans.ext (funext fun m ↦ NatTrans.ext (funext fun n ↦
          e.counitIso.inv_hom_id_app _))) }⟩⟩⟩
  have : S.IsEquivalence := { }
  let i : R ⋙ cocontinuousPostcomp h L' ≅ cocontinuousPostcomp h L ⋙ S :=
    NatIso.ofComponents (fun G ↦ ObjectProperty.isoMk _
      { hom := { toNatTrans := 𝟙 _, comm := fun m c n ↦
          (Category.comp_id _).trans (Category.id_comp _).symm }
        inv := { toNatTrans := 𝟙 _, comm := fun m c n ↦
          (Category.comp_id _).trans (Category.id_comp _).symm }
        hom_inv_id := hom_ext (Category.id_comp _)
        inv_hom_id := hom_ext (Category.id_comp _) }) fun f ↦
      ObjectProperty.hom_ext _ (hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm))
  have := Functor.isEquivalence_of_iso i
  exact Functor.isEquivalence_of_comp_right _ S

end BalancedFunctor

end Balanced

section Small

variable {k : Type w} [CommRing k] {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  (L : Type u') [Category.{v} L] [Preadditive L] [Linear k L] [Small.{max u (v + 1)} L]

/-- A category with few objects, seen with its objects in the universe of test categories, is
linearly equivalent to itself by cocontinuous functors. -/
theorem isCocontinuousLinear_inducedFunctor :
    IsCocontinuousLinear k
        (inducedFunctor (equivShrink.{max u (v + 1)} L).symm).asEquivalence.functor ∧
      IsCocontinuousLinear k
        (inducedFunctor (equivShrink.{max u (v + 1)} L).symm).asEquivalence.inverse := by
  let e := (inducedFunctor (equivShrink.{max u (v + 1)} L).symm).asEquivalence
  have : e.functor.Additive :=
    inferInstanceAs (inducedFunctor (equivShrink.{max u (v + 1)} L).symm).Additive
  have : e.functor.Linear k :=
    inferInstanceAs ((inducedFunctor (equivShrink.{max u (v + 1)} L).symm).Linear k)
  exact ⟨⟨‹_›, ‹_›, e.toAdjunction.leftAdjoint_preservesColimits⟩,
    ⟨inferInstance, inferInstance, e.symm.toAdjunction.leftAdjoint_preservesColimits⟩⟩

variable [IsLocallyPresentable.{v} L]

/-- The universal property of a Deligne–Kelly product holds for every test category with few
enough objects, for example one in the universe of the product. -/
theorem IsDeligneKellyProduct.isEquivalence_small {C : Type u₁} [Category.{v} C] [Preadditive C]
    [Linear k C] {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] {B : C ⥤ D ⥤ P}
    (h : IsDeligneKellyProduct k B) :
    (h.isCocontinuousBilinear.postcomp k L).core.IsEquivalence :=
  let e := (inducedFunctor (equivShrink.{max u (v + 1)} L).symm).asEquivalence
  have := isLocallyPresentable_inducedCategory (equivShrink.{max u (v + 1)} L).symm
  have := h.isEquivalence (InducedCategory L (equivShrink.{max u (v + 1)} L).symm)
  h.isCocontinuousBilinear.isEquivalence_core_postcomp_of_equivalence e.symm
    (isCocontinuousLinear_inducedFunctor (k := k) L).2
    (isCocontinuousLinear_inducedFunctor (k := k) L).1

/-- The universal property of a balanced Deligne–Kelly product holds for every test category with
few enough objects, for example one in the universe of the product. -/
theorem BalancedFunctor.IsBalancedDeligneKellyProduct.isEquivalence_small {A : Type w₁}
    [Category.{v} A] [MonoidalCategory A] {M : Type u₁} [Category.{v} M] [Preadditive M]
    [Linear k M] [MonoidalRightAction A M] {N : Type u₂} [Category.{v} N] [Preadditive N]
    [Linear k N] [MonoidalLeftAction A N] {B : BalancedFunctor k A M N P}
    (h : B.IsBalancedDeligneKellyProduct) :
    (cocontinuousPostcomp h.isCocontinuousBilinear L).IsEquivalence :=
  let e := (inducedFunctor (equivShrink.{max u (v + 1)} L).symm).asEquivalence
  have := isLocallyPresentable_inducedCategory (equivShrink.{max u (v + 1)} L).symm
  have := h.isEquivalence (InducedCategory L (equivShrink.{max u (v + 1)} L).symm)
  isEquivalence_cocontinuousPostcomp_of_equivalence h.isCocontinuousBilinear e.symm
    (isCocontinuousLinear_inducedFunctor (k := k) L).2
    (isCocontinuousLinear_inducedFunctor (k := k) L).1

end Small

end Canon
