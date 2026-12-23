import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.Transfer

/-!
# Natural equivalences of groups of maps

Let families of objects `P` of an abelian category and of coefficients `L` be given, with an
endomorphism of `P`. The groups of maps from `P` to the shifts of `L` are compared with those of
other families, in another abelian category.

## Main definitions

* `StatementNotions.WebsterWilliamson.Edge.IsMapsEquiv`: the groups agree, naturally in both families.
-/

universe w w' w'' v v' v'' u u' u''

open CategoryTheory DerivedCategory Limits

noncomputable section

namespace StatementNotions.WebsterWilliamson.Edge

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A] {B : Type u'}
  [Category.{v'} B] [Abelian B] [HasDerivedCategory.{w'} B] {C : Type u''} [Category.{v''} C]
  [Abelian C] [HasDerivedCategory.{w''} C] (R K : Type) [CommRing R] [CommRing K] [Algebra R K]
  [Linear R A] [Linear R B] [Linear R C] {J I : Type} [Preorder J] [Preorder I]

/-- The groups of maps of two pairs of families agree, naturally in both families and with the
endomorphisms of the first ones. -/
def IsMapsEquiv {P : J ⥤ A} (t : P ⟶ P) (L : I ⥤ DerivedCategory A) {P' : J ⥤ B} (t' : P' ⟶ P')
    (L' : I ⥤ DerivedCategory B) : Prop :=
  ∃ e : ∀ j i a, Maps R K (P.obj j) (L.obj i) a ≃ₗ[K] Maps R K (P'.obj j) (L'.obj i) a,
    (∀ {j j' i i'} (f : j ⟶ j') (g : i ⟶ i') a x,
      e j i' a (Maps.map (P.map f) (L.map g) a x) = Maps.map (P'.map f) (L'.map g) a (e j' i a x)) ∧
    ∀ j i a x, e j i a (Maps.map (t.app j) (𝟙 _) a x) = Maps.map (t'.app j) (𝟙 _) a (e j i a x)

variable {R K} {P : J ⥤ A} {t : P ⟶ P} {L : I ⥤ DerivedCategory A} {P' : J ⥤ B} {t' : P' ⟶ P'}
  {L' : I ⥤ DerivedCategory B} {P'' : J ⥤ C} {t'' : P'' ⟶ P''} {L'' : I ⥤ DerivedCategory C}

theorem IsMapsEquiv.symm (h : IsMapsEquiv R K t L t' L') : IsMapsEquiv R K t' L' t L := by
  obtain ⟨e, h₁, h₂⟩ := h
  refine ⟨fun j i a => (e j i a).symm, fun {j j' i i'} f g a x => ?_, fun j i a x => ?_⟩
  · exact (e j i' a).symm_apply_eq.2 (by rw [h₁, LinearEquiv.apply_symm_apply])
  · exact (e j i a).symm_apply_eq.2 (by rw [h₂, LinearEquiv.apply_symm_apply])

theorem IsMapsEquiv.trans (h : IsMapsEquiv R K t L t' L') (h' : IsMapsEquiv R K t' L' t'' L'') :
    IsMapsEquiv R K t L t'' L'' := by
  obtain ⟨e, h₁, h₂⟩ := h
  obtain ⟨e', h₁', h₂'⟩ := h'
  refine ⟨fun j i a => (e j i a).trans (e' j i a), fun f g a x => ?_, fun j i a x => ?_⟩
  · rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, h₁, h₁']
  · rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, h₂, h₂']

theorem IsMapsEquiv.of_iso {P₁ : J ⥤ A} {t₁ : P₁ ⟶ P₁} {L₁ : I ⥤ DerivedCategory A} (e : P ≅ P₁)
    (he : t ≫ e.hom = e.hom ≫ t₁) (e' : L ≅ L₁) : IsMapsEquiv R K t L t₁ L₁ := by
  have ht : e.inv ≫ t = t₁ ≫ e.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← he, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine ⟨fun j i a => .ofLinearMap (Maps.map (e.inv.app j) (e'.hom.app i) a)
    (Maps.map (e.hom.app j) (e'.inv.app i) a) (LinearMap.ext fun x => ?_)
      (LinearMap.ext fun x => ?_), fun f g a x => ?_, fun j i a x => ?_⟩
  · rw [LinearMap.comp_apply, Maps.map_map, Iso.inv_hom_id_app, Iso.inv_hom_id_app, Maps.map_id]
    rfl
  · rw [LinearMap.comp_apply, Maps.map_map, Iso.hom_inv_id_app, Iso.hom_inv_id_app, Maps.map_id]
    rfl
  · exact Maps.map_comm (e.inv.naturality f).symm (e'.hom.naturality g) x
  · exact Maps.map_comm (congrArg (NatTrans.app · j) ht)
      ((Category.id_comp _).trans (Category.comp_id _).symm) x

/-- An exact functor that induces bijections on the groups of extensions. -/
theorem IsMapsEquiv.of_functor [HasExt.{w} A] [HasExt.{w'} B] (U : A ⥤ B) [U.Additive] [U.Linear R]
    [PreservesFiniteLimits U] [PreservesFiniteColimits U] (L : I ⥤ A)
    (h : ∀ j i n, Function.Bijective (U.mapExtAddHom (P.obj j) (L.obj i) n)) :
    IsMapsEquiv R K t (L ⋙ singleFunctor A 0) (Functor.whiskerRight t U)
      ((L ⋙ U) ⋙ singleFunctor B 0) := by
  refine ⟨fun j i a => .ofBijective (Maps.functor U (P.obj j) (L.obj i) a)
    (Maps.bijective_functor (h j i) a), fun f g a x => Maps.functor_map U _ _ a x,
      fun j i a x => ?_⟩
  have := Maps.functor_map U (t.app j) (𝟙 (L.obj i)) a x
  simpa using! this

end StatementNotions.WebsterWilliamson.Edge
