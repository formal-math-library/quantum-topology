import Canon.Lemmas.SimplicialPresheaf.Discrete
import Canon.CategoryTheory.MorphismProperty.ExternalProducts

/-! # External products with a representable, mapped into a levelwise discrete presheaf

Maps `Y_c ⊠ A ⟶ Z` into a levelwise discrete simplicial presheaf `Z` on a product of two
categories are the maps `A ⟶ Z(c, -)`. Hence a levelwise discrete `Z` is local for the maps
`(P, Q)^*(Y_c ⊠ s)` as soon as each `Z(c, -)` sees `s` as a bijection on maps, for `(P, Q)` full
and essentially surjective. -/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

noncomputable section

universe u

namespace CategoryTheory.DiscretePresheaf

section Whisker

variable {J L V : Type*} [Category* J] [Category* L] [Category* V]

/-- Restriction along a full and essentially surjective functor is a bijection on natural
transformations. -/
theorem bijective_whiskerLeft (E : J ⥤ L) [E.Full] [E.EssSurj] (X X' : L ⥤ V) :
    Function.Bijective fun φ : X ⟶ X' => E.whiskerLeft φ := by
  constructor
  · intro φ φ' h
    ext l
    have hj : φ.app (E.obj (E.objPreimage l)) = φ'.app (E.obj (E.objPreimage l)) :=
      congrArg (fun θ : E ⋙ X ⟶ E ⋙ X' => θ.app (E.objPreimage l)) h
    rw [← cancel_epi (X.map (E.objObjPreimageIso l).hom), φ.naturality, φ'.naturality, hj]
  · intro θ
    refine ⟨{ app := fun l => X.map (E.objObjPreimageIso l).inv ≫ θ.app (E.objPreimage l) ≫
                X'.map (E.objObjPreimageIso l).hom
              naturality := ?_ }, ?_⟩
    · intro l l' f
      obtain ⟨v, hv⟩ := E.map_surjective
        ((E.objObjPreimageIso l).hom ≫ f ≫ (E.objObjPreimageIso l').inv)
      have hn : X.map (E.map v) ≫ θ.app _ = θ.app _ ≫ X'.map (E.map v) := θ.naturality v
      have h1 : X.map f ≫ X.map (E.objObjPreimageIso l').inv =
          X.map (E.objObjPreimageIso l).inv ≫ X.map (E.map v) := by
        rw [hv, ← X.map_comp, ← X.map_comp, Iso.inv_hom_id_assoc]
      have h2 : X'.map (E.map v) ≫ X'.map (E.objObjPreimageIso l').hom =
          X'.map (E.objObjPreimageIso l).hom ≫ X'.map f := by
        rw [hv, ← X'.map_comp, ← X'.map_comp, Category.assoc, Category.assoc, Iso.inv_hom_id,
          Category.comp_id]
      rw [reassoc_of% h1, reassoc_of% hn, h2, Category.assoc, Category.assoc]
    · ext j
      obtain ⟨w, hw⟩ := E.map_surjective (E.objObjPreimageIso (E.obj j)).hom
      have hn : X.map (E.map w) ≫ θ.app _ = θ.app _ ≫ X'.map (E.map w) := θ.naturality w
      change X.map (E.objObjPreimageIso (E.obj j)).inv ≫ θ.app _ ≫
        X'.map (E.objObjPreimageIso (E.obj j)).hom = θ.app j
      rw [← hw, ← hn, ← Category.assoc, ← X.map_comp, hw, Iso.inv_hom_id, X.map_id,
        Category.id_comp]

/-- The pairing of the two projections of a product of categories is full. -/
theorem full_fst_prod'_snd (C D : Type*) [Category* C] [Category* D] :
    ((Prod.fst C D).prod' (Prod.snd C D)).Full :=
  ⟨fun {_ _} f => ⟨f, rfl⟩⟩

/-- The pairing of the two projections of a product of categories is essentially surjective. -/
theorem essSurj_fst_prod'_snd (C D : Type*) [Category* C] [Category* D] :
    ((Prod.fst C D).prod' (Prod.snd C D)).EssSurj :=
  ⟨fun y => ⟨y, ⟨Iso.refl _⟩⟩⟩

/-- The exchange of the two factors of a product of categories is full. -/
theorem full_snd_prod'_fst (C D : Type*) [Category* C] [Category* D] :
    ((Prod.snd C D).prod' (Prod.fst C D)).Full :=
  ⟨fun {_ _} f => ⟨(f.2, f.1), rfl⟩⟩

/-- The exchange of the two factors of a product of categories is essentially surjective. -/
theorem essSurj_snd_prod'_fst (C D : Type*) [Category* C] [Category* D] :
    ((Prod.snd C D).prod' (Prod.fst C D)).EssSurj :=
  ⟨fun y => ⟨(y.2, y.1), ⟨Iso.refl _⟩⟩⟩

end Whisker

section External

variable {K K' : Type u} [SmallCategory K] [SmallCategory K']

/-- The external product `Y_c ⊠ A` of the levelwise discrete representable at `c` with a
simplicial presheaf `A` on the other factor. -/
abbrev extRepr (c : K) (A : K' ⥤ SSet.{u}) : K × K' ⥤ SSet.{u} :=
  (externalProductBifunctor K K' SSet.{u}).obj
    (coyoneda.obj (op c) ⋙ Functor.const SimplexCategoryᵒᵖ, A)

/-- The external product `Y_c ⊠ s` of the levelwise discrete representable at `c` with a map. -/
abbrev extReprMap (c : K) {A B : K' ⥤ SSet.{u}} (s : A ⟶ B) : extRepr c A ⟶ extRepr c B :=
  (externalProductBifunctor K K' SSet.{u}).map
    (Prod.mkHom (𝟙 (coyoneda.obj (op c) ⋙ Functor.const SimplexCategoryᵒᵖ)) s)

/-- A simplex of `(Y_c ⊠ A)(x, a)` is a pair of a map `c ⟶ x` and a simplex of `A(a)`; a map of
the index category acts by composition on the first and through `A` on the second. -/
theorem extRepr_map_app (c : K) (A : K' ⥤ SSet.{u}) {x x' : K × K'} (g : x ⟶ x')
    (n : SimplexCategoryᵒᵖ) (p : (c ⟶ x.1) × (A.obj x.2).obj n) :
    ((extRepr c A).map g).app n p = (p.1 ≫ g.1, (A.map g.2).app n p.2) :=
  rfl

/-- The map `Y_c ⊠ s` acts on the second entry of a pair. -/
theorem extReprMap_app_app (c : K) {A B : K' ⥤ SSet.{u}} (s : A ⟶ B) (x : K × K')
    (n : SimplexCategoryᵒᵖ) (p : (c ⟶ x.1) × (A.obj x.2).obj n) :
    ((extReprMap c s).app x).app n p = (p.1, (s.app x.2).app n p.2) :=
  rfl

/-- The simplicial operators act on the second entry of a pair. -/
theorem extRepr_obj_map (c : K) (A : K' ⥤ SSet.{u}) (x : K × K')
    {n k : SimplexCategoryᵒᵖ} (θ : n ⟶ k) (p : (c ⟶ x.1) × (A.obj x.2).obj n) :
    ((extRepr c A).obj x).map θ p = (p.1, (A.obj x.2).map θ p.2) :=
  rfl

/-- The unit `A ⟶ (Y_c ⊠ A)(c, -)`, pairing a simplex with the identity of `c`. -/
def extReprUnit (c : K) (A : K' ⥤ SSet.{u}) : A ⟶ Prod.sectR c K' ⋙ extRepr c A where
  app a :=
    { app n := TypeCat.ofHom fun α => ((𝟙 c : c ⟶ c), α)
      naturality n k θ := by
        ext α
        rfl }
  naturality a a' f := by
    ext n α
    change ((𝟙 c : c ⟶ c), (A.map f).app n α) =
      ((extRepr c A).map ((Prod.sectR c K').map f)).app n ((𝟙 c : c ⟶ c), α)
    rw [extRepr_map_app]
    exact Prod.ext (Category.comp_id _).symm rfl

/-- The unit is natural in the simplicial presheaf. -/
theorem extReprUnit_naturality (c : K) {A B : K' ⥤ SSet.{u}} (s : A ⟶ B) :
    extReprUnit c A ≫ (Prod.sectR c K').whiskerLeft (extReprMap c s) = s ≫ extReprUnit c B :=
  rfl

variable (c : K) (A : K' ⥤ SSet.{u}) (Z₀ : K × K' ⥤ Type u)

/-- The map `Y_c ⊠ A ⟶ Z` into a levelwise discrete `Z` with a given restriction
`A ⟶ Z(c, -)`: a pair `(f, α)` goes to the image of `α` under `Z(f, 𝟙)`. -/
def extReprLift (ψ : A ⟶ (Prod.sectR c K' ⋙ Z₀) ⋙ Functor.const SimplexCategoryᵒᵖ) :
    extRepr c A ⟶ Z₀ ⋙ Functor.const SimplexCategoryᵒᵖ where
  app x :=
    { app n := TypeCat.ofHom fun p : (c ⟶ x.1) × ((A.obj x.2).obj n) =>
        Z₀.map ((p.1, 𝟙 x.2) : (c, x.2) ⟶ x) ((ψ.app x.2).app n p.2)
      naturality n k θ := by
        ext p
        exact congrArg (fun z => Z₀.map ((p.1, 𝟙 x.2) : (c, x.2) ⟶ x) z)
          (app_map (T := Z₀.obj (c, x.2)) (ψ.app x.2) θ p.2) }
  naturality x x' f := by
    ext n ⟨g, α⟩
    have hψ : (ψ.app x'.2).app n ((A.map f.2).app n α) =
        Z₀.map ((𝟙 c, f.2) : (c, x.2) ⟶ (c, x'.2)) ((ψ.app x.2).app n α) :=
      congrArg (fun χ : (A.obj x.2) ⟶ disc (Z₀.obj (c, x'.2)) => χ.app n α) (ψ.naturality f.2)
    have e : (((𝟙 c, f.2) : (c, x.2) ⟶ (c, x'.2)) ≫ ((g ≫ f.1, 𝟙 x'.2) : (c, x'.2) ⟶ x')) =
        ((g, 𝟙 x.2) : (c, x.2) ⟶ x) ≫ f :=
      Prod.ext (by simp) (by simp)
    change Z₀.map ((g ≫ f.1, 𝟙 x'.2) : (c, x'.2) ⟶ x')
        ((ψ.app x'.2).app n ((A.map f.2).app n α)) =
      Z₀.map f (Z₀.map ((g, 𝟙 x.2) : (c, x.2) ⟶ x) ((ψ.app x.2).app n α))
    rw [hψ]
    exact (Z₀.map_comp_apply _ _ _).symm.trans
      ((congrArg (fun h => Z₀.map h ((ψ.app x.2).app n α)) e).trans (Z₀.map_comp_apply _ _ _))

/-- Restricting `extReprLift` along the unit gives the map back. -/
theorem extReprUnit_lift (ψ : A ⟶ (Prod.sectR c K' ⋙ Z₀) ⋙ Functor.const SimplexCategoryᵒᵖ) :
    extReprUnit c A ≫ (Prod.sectR c K').whiskerLeft (extReprLift c A Z₀ ψ) = ψ := by
  ext a n α
  exact Z₀.map_id_apply (c, a) ((ψ.app a).app n α)

/-- A map `Y_c ⊠ A ⟶ Z` into a levelwise discrete `Z` is `extReprLift` of its restriction
along the unit. -/
theorem extReprLift_unit (φ : extRepr c A ⟶ Z₀ ⋙ Functor.const SimplexCategoryᵒᵖ) :
    extReprLift c A Z₀ (extReprUnit c A ≫ (Prod.sectR c K').whiskerLeft φ) = φ := by
  ext x n ⟨g, α⟩
  have hφ : (φ.app x).app n (((extRepr c A).map ((g, 𝟙 x.2) : (c, x.2) ⟶ x)).app n
      ((𝟙 c : c ⟶ c), α)) =
      Z₀.map ((g, 𝟙 x.2) : (c, x.2) ⟶ x) ((φ.app (c, x.2)).app n ((𝟙 c : c ⟶ c), α)) :=
    congrArg (fun χ : (extRepr c A).obj (c, x.2) ⟶ disc (Z₀.obj x) =>
      χ.app n ((𝟙 c : c ⟶ c), α)) (φ.naturality ((g, 𝟙 x.2) : (c, x.2) ⟶ x))
  rw [extRepr_map_app] at hφ
  have e : (((𝟙 c : c ⟶ c) ≫ g, (A.map (𝟙 x.2)).app n α) : (c ⟶ x.1) × (A.obj x.2).obj n) =
      (g, α) := Prod.ext (Category.id_comp g) (by rw [A.map_id]; rfl)
  exact hφ.symm.trans (congrArg (fun q => (φ.app x).app n q) e)

/-- Maps `Y_c ⊠ A ⟶ Z` into a levelwise discrete `Z` are the maps `A ⟶ Z(c, -)`. -/
def extReprHomEquiv : (extRepr c A ⟶ Z₀ ⋙ Functor.const SimplexCategoryᵒᵖ) ≃
    (A ⟶ (Prod.sectR c K' ⋙ Z₀) ⋙ Functor.const SimplexCategoryᵒᵖ) where
  toFun φ := extReprUnit c A ≫ (Prod.sectR c K').whiskerLeft φ
  invFun ψ := extReprLift c A Z₀ ψ
  left_inv φ := extReprLift_unit c A Z₀ φ
  right_inv ψ := extReprUnit_lift c A Z₀ ψ

variable {A}

/-- `extReprHomEquiv` turns precomposition with `Y_c ⊠ s` into precomposition with `s`. -/
theorem extReprHomEquiv_comp {B : K' ⥤ SSet.{u}} (s : A ⟶ B)
    (φ : extRepr c B ⟶ Z₀ ⋙ Functor.const SimplexCategoryᵒᵖ) :
    extReprHomEquiv c A Z₀ (extReprMap c s ≫ φ) = s ≫ extReprHomEquiv c B Z₀ φ :=
  rfl

/-- Precomposition with `Y_c ⊠ s` is a bijection on maps into the levelwise discrete `Z` exactly
when precomposition with `s` is a bijection on maps into `Z(c, -)`. -/
theorem bijective_extReprMap_comp_iff {B : K' ⥤ SSet.{u}} (s : A ⟶ B) :
    Function.Bijective (fun φ : extRepr c B ⟶ Z₀ ⋙ Functor.const SimplexCategoryᵒᵖ =>
        extReprMap c s ≫ φ) ↔
      Function.Bijective
        fun ψ : B ⟶ (Prod.sectR c K' ⋙ Z₀) ⋙ Functor.const SimplexCategoryᵒᵖ => s ≫ ψ := by
  have e : (fun φ : extRepr c B ⟶ Z₀ ⋙ Functor.const SimplexCategoryᵒᵖ => extReprMap c s ≫ φ) =
      (extReprHomEquiv c A Z₀).symm ∘
        (fun ψ : B ⟶ (Prod.sectR c K' ⋙ Z₀) ⋙ Functor.const SimplexCategoryᵒᵖ => s ≫ ψ) ∘
          extReprHomEquiv c B Z₀ := by
    funext φ
    simp only [Function.comp_apply, ← extReprHomEquiv_comp, Equiv.symm_apply_apply]
  rw [e, Equiv.comp_bijective, Equiv.bijective_comp]

/-- Precomposition with the pull-back `(P, Q)^*(Y_c ⊠ s)` along a full and essentially surjective
`(P, Q)` is a bijection on maps into the pull-back of the levelwise discrete `Z` exactly when
precomposition with `s` is a bijection on maps into `Z(c, -)`. -/
theorem bijective_whiskerLeft_extReprMap_comp_iff {J : Type u} [SmallCategory J] (P : J ⥤ K)
    (Q : J ⥤ K') [(P.prod' Q).Full] [(P.prod' Q).EssSurj] {B : K' ⥤ SSet.{u}} (s : A ⟶ B) :
    Function.Bijective (fun φ : P.prod' Q ⋙ extRepr c B ⟶
        (P.prod' Q ⋙ Z₀) ⋙ Functor.const SimplexCategoryᵒᵖ =>
        (P.prod' Q).whiskerLeft (extReprMap c s) ≫ φ) ↔
      Function.Bijective
        fun ψ : B ⟶ (Prod.sectR c K' ⋙ Z₀) ⋙ Functor.const SimplexCategoryᵒᵖ => s ≫ ψ := by
  have hA := bijective_whiskerLeft (P.prod' Q) (extRepr c A)
    (Z₀ ⋙ Functor.const SimplexCategoryᵒᵖ)
  have hB := bijective_whiskerLeft (P.prod' Q) (extRepr c B)
    (Z₀ ⋙ Functor.const SimplexCategoryᵒᵖ)
  rw [← bijective_extReprMap_comp_iff c Z₀ s, ← Function.Bijective.of_comp_iff _ hB,
    ← Function.Bijective.of_comp_iff' hA]
  rfl

/-- A levelwise discrete `Z`, pulled back along a full and essentially surjective `(P, Q)`, sees
every map of the class `{Y_c ⊠ w}` of external products as a weak equivalence as soon as each
`Z(c, -)` sees every `w ∈ W` as a bijection on maps. -/
theorem weakEquivalences_mappingSpacePrecomp_of_externalProducts {J : Type u} [SmallCategory J]
    (P : J ⥤ K) (Q : J ⥤ K') [(P.prod' Q).Full] [(P.prod' Q).EssSurj]
    (Z₀ : K × K' ⥤ Type u) (W : MorphismProperty (K' ⥤ SSet.{u}))
    (hW : ∀ (c : K) ⦃A B : K' ⥤ SSet.{u}⦄ (s : A ⟶ B), W s → Function.Bijective
      fun ψ : B ⟶ (Prod.sectR c K' ⋙ Z₀) ⋙ Functor.const SimplexCategoryᵒᵖ => s ≫ ψ)
    ⦃X Y : J ⥤ SSet.{u}⦄ (f : X ⟶ Y)
    (hf : MorphismProperty.externalProducts P Q
      (fun c : K => coyoneda.obj (op c) ⋙ Functor.const SimplexCategoryᵒᵖ) W f) :
    SSet.weakEquivalences (SimplicialPresheaf.mappingSpacePrecomp f
      ((P.prod' Q ⋙ Z₀) ⋙ Functor.const SimplexCategoryᵒᵖ)) := by
  obtain ⟨⟨c, ⟨⟨A, B, s⟩, hs⟩⟩⟩ := hf
  exact (weakEquivalences_mappingSpacePrecomp_iff _ _).2
    ((bijective_whiskerLeft_extReprMap_comp_iff c Z₀ P Q s).2 (hW c s hs))

end External

end CategoryTheory.DiscretePresheaf
