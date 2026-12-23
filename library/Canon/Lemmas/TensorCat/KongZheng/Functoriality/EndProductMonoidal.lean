/-
The product of two categories of bimodule endofunctors is monoidal.
-/
import Canon.Lemmas.TensorCat.Dual.InducedAdjoint
import Canon.Lemmas.TensorCat.InducedFunctorComp
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.EndProduct

/-!
# Composition and the product of endofunctor categories

* `TensorCat.FinBimodCat.Composite.endProdTensor`: the composite of two induced endofunctors is
  induced by the composites.
* `TensorCat.FinBimodCat.Composite.endProdMonoidal`: the bifunctor `endProdFunctor` is monoidal
  for the componentwise tensor product.
-/

noncomputable section

namespace TensorCat.FinBimodCat.Composite

open CategoryTheory MonoidalCategory BalancedFunctor

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {k : Type w} [Field k] {A B C : FinTensorCat.{w, v, u} k} {M : FinBimodCat k A B}
  {N : FinBimodCat k B C} {P : FinBimodCat k A C} (c : Composite M N P)

section Auxiliary

variable {D : Type*} [Category D]

/-- A morphism whose composite with an isomorphism is the identity is the inverse. -/
private theorem inv_aux {X Y : D} (g : X ⟶ Y) (e : Y ≅ X) (h : 𝟙 X ≫ g ≫ e.hom = 𝟙 X) :
    g = e.inv := by
  rw [← Category.id_comp e.inv, ← h]; simp

/-- The diagram chase for naturality in the first factor. -/
private theorem natural_left_aux {H H₁ : D ⥤ D} (θ : H ⟶ H₁) {o o' R R' R'' T Z : D} (u : o ⟶ o')
    {e : H.obj o' ⟶ R} (e₁ : H₁.obj o' ≅ R'') {p : R ⟶ R'} {q : R' ⟶ R''}
    (w : T ≅ R) (z : R'' ⟶ Z) (hθ : θ.app o' = e ≫ p ≫ q ≫ e₁.inv) :
    θ.app o ≫ H₁.map u ≫ e₁.hom ≫ z = (H.map u ≫ e ≫ w.inv) ≫ w.hom ≫ p ≫ q ≫ z := by
  rw [← θ.naturality_assoc, hθ]
  simp

/-- The diagram chase for naturality in the second factor. -/
private theorem natural_right_aux (H : D ⥤ D) {o X X' X'' o₂ R R' R'' T Z : D} {a : o ⟶ X}
    {p : X ⟶ X'} {q : X' ⟶ X''} (a₂ : o₂ ≅ X'') {e₂ : H.obj X'' ⟶ R''} {e : H.obj X ⟶ R}
    {p' : R ⟶ R'} {q' : R' ⟶ R''} (w : T ≅ R) (z : R'' ⟶ Z)
    (h : H.map (p ≫ q) ≫ e₂ = e ≫ p' ≫ q') :
    H.map (a ≫ p ≫ q ≫ a₂.inv) ≫ H.map a₂.hom ≫ e₂ ≫ z =
      (H.map a ≫ e ≫ w.inv) ≫ w.hom ≫ p' ≫ q' ≫ z := by
  simp [← reassoc_of% h]

/-- The diagram chase for associativity. -/
private theorem assoc_aux {H H' K : D ⥤ D} (θ : H' ⋙ H ⟶ K) {o o' X X' R T Z : D} (u : o ⟶ o')
    {a : H'.obj o' ⟶ X} (w' : X' ≅ X) {b : H.obj X ⟶ R} (v : K.obj o' ≅ R) (w : T ≅ R)
    {i₁ i₂ : R ⟶ R} (h₁ : i₁ = 𝟙 R) (h₂ : i₂ = 𝟙 R) (z : R ⟶ Z)
    (hθ : θ.app o' = H.map a ≫ b ≫ v.inv) :
    θ.app o ≫ (K.map u ≫ v.hom ≫ w.inv) ≫ w.hom ≫ i₁ ≫ i₂ ≫ z =
      𝟙 _ ≫ H.map (H'.map u ≫ a ≫ w'.inv) ≫ H.map w'.hom ≫ b ≫ z := by
  subst h₁ h₂
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Category.id_comp]
  rw [← θ.naturality_assoc, hθ]
  simp

/-- The diagram chase for the left unit. -/
private theorem unit_left_aux {K : D ⥤ D} (θ : 𝟭 D ⟶ K) {o R T : D} (e : o ≅ R) (v : K.obj R ≅ R)
    (w : T ≅ R) {i₁ i₂ : R ⟶ R} (h₁ : i₁ = 𝟙 R) (h₂ : i₂ = 𝟙 R) (hθ : θ.app R = v.inv) :
    θ.app o ≫ (K.map e.hom ≫ v.hom ≫ w.inv) ≫ w.hom ≫ i₁ ≫ i₂ ≫ e.inv = 𝟙 o := by
  subst h₁ h₂
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Category.id_comp]
  rw [← θ.naturality_assoc, hθ]
  simp

/-- The diagram chase for the right unit. -/
private theorem unit_right_aux (H : D ⥤ D) {o X R T : D} (a : X ≅ o) (e : H.obj o ≅ R) (w : T ≅ R)
    {i₁ i₂ : R ⟶ R} (h₁ : i₁ = 𝟙 R) (h₂ : i₂ = 𝟙 R) :
    H.map a.inv ≫ (H.map a.hom ≫ e.hom ≫ w.inv) ≫ w.hom ≫ i₁ ≫ i₂ ≫ e.inv = 𝟙 (H.obj o) := by
  subst h₁ h₂
  simp

end Auxiliary

section Hom

variable (F F' : M ⟶ M) (G G' : N ⟶ N)

/-- The isomorphisms `F (F' m) ⊠ G (G' n)` of a composite of induced endofunctors. -/
def compIso (m : M.carrier) (n : N.carrier) :
    (c.endProd F' G' ≫ c.endProd F G).toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
      (c.functor.functor.obj ((F' ≫ F).toFunctor.obj m)).obj ((G' ≫ G).toFunctor.obj n) :=
  (c.endProd F G).toFunctor.mapIso (c.endProdIso F' G' m n) ≪≫
    c.endProdIso F G (F'.toFunctor.obj m) (G'.toFunctor.obj n)

/-- The composite comparison is an induced isomorphism for the composite of two products. -/
theorem isInducedIso_compIso :
    c.IsInducedIso c (F' ≫ F) (G' ≫ G) (c.endProd F' G' ≫ c.endProd F G)
      (c.compIso F F' G G') :=
  IsInducedFunctorIso.comp (c.isInducedIso_endProdIso F' G') (c.isInducedIso_endProdIso F G)

/-- The comparison as a morphism. -/
def endProdTensorHom : c.endProd F' G' ≫ c.endProd F G ⟶ c.endProd (F' ≫ F) (G' ≫ G) :=
  ((c.isInducedIso_compIso F F' G G').existsUnique_hom (c.isInducedIso_endProdIso _ _)
    (c.isBalancedFamily_pairFamily (𝟙 _) (𝟙 _))
    (c.isOuterCompatible_pairFamily (𝟙 _) (𝟙 _))).choose

/-- The tensorator at a universal object is the composite comparison followed by the comparison of
the composites. -/
theorem endProdTensorHom_app (m : M.carrier) (n : N.carrier) :
    (c.endProdTensorHom F F' G G').1.app ((c.functor.functor.obj m).obj n) =
      (c.compIso F F' G G' m n).hom ≫ (c.endProdIso (F' ≫ F) (G' ≫ G) m n).inv := by
  have h := ((c.isInducedIso_compIso F F' G G').existsUnique_hom (c.isInducedIso_endProdIso _ _)
    (c.isBalancedFamily_pairFamily (𝟙 _) (𝟙 _))
    (c.isOuterCompatible_pairFamily (𝟙 _) (𝟙 _))).choose_spec.1 m n
  rw [Iso.inv_comp_eq, ← Iso.eq_comp_inv] at h
  refine h.trans ?_
  simp [pairFamily]

instance : IsIso (c.endProdTensorHom F F' G G') :=
  c.endHom_isIso _ fun m n => by
    rw [endProdTensorHom_app]
    infer_instance

/-- The composite of two induced endofunctors is induced by the composites. -/
def endProdTensor : c.endProd F' G' ≫ c.endProd F G ≅ c.endProd (F' ≫ F) (G' ≫ G) :=
  asIso (c.endProdTensorHom F F' G G')

/-- The tensorator isomorphism at a universal object, componentwise. -/
theorem endProdTensor_hom_app (m : M.carrier) (n : N.carrier) :
    (c.endProdTensor F F' G G').hom.1.app ((c.functor.functor.obj m).obj n) =
      (c.endProd F G).toFunctor.map (c.endProdIso F' G' m n).hom ≫
        (c.endProdIso F G (F'.toFunctor.obj m) (G'.toFunctor.obj n)).hom ≫
          (c.endProdIso (F' ≫ F) (G' ≫ G) m n).inv :=
  (c.endProdTensorHom_app F F' G G' m n).trans (Category.assoc _ _ _)

/-- The identity as a morphism to the endofunctor induced by the identities. -/
def endProdUnitHom : 𝟙 P ⟶ c.endProd (𝟙 M) (𝟙 N) :=
  (c.isInducedIso_refl.existsUnique_hom (c.isInducedIso_endProdIso _ _)
    (c.isBalancedFamily_pairFamily (𝟙 _) (𝟙 _))
    (c.isOuterCompatible_pairFamily (𝟙 _) (𝟙 _))).choose

/-- The unit comparison at a universal object is the inverse comparison of the identities. -/
theorem endProdUnitHom_app (m : M.carrier) (n : N.carrier) :
    c.endProdUnitHom.1.app ((c.functor.functor.obj m).obj n) =
      (c.endProdIso (𝟙 M) (𝟙 N) m n).inv := by
  have h := (c.isInducedIso_refl.existsUnique_hom (c.isInducedIso_endProdIso _ _)
    (c.isBalancedFamily_pairFamily (𝟙 _) (𝟙 _))
    (c.isOuterCompatible_pairFamily (𝟙 _) (𝟙 _))).choose_spec.1 m n
  refine inv_aux _ _ (h.trans ?_)
  simp [pairFamily]
  rfl

instance : IsIso c.endProdUnitHom :=
  c.endHom_isIso _ fun m n => by
    rw [endProdUnitHom_app]
    exact Iso.isIso_inv _

/-- The identity is induced by the identities. -/
def endProdUnit : 𝟙 P ≅ c.endProd (𝟙 M) (𝟙 N) :=
  asIso c.endProdUnitHom

/-- The unit isomorphism at a universal object, componentwise. -/
theorem endProdUnit_hom_app (m : M.carrier) (n : N.carrier) :
    c.endProdUnit.hom.1.app ((c.functor.functor.obj m).obj n) =
      (c.endProdIso (𝟙 M) (𝟙 N) m n).inv :=
  c.endProdUnitHom_app m n

end Hom

section Laws

variable {F F₁ F' F₂ : M ⟶ M} {G G₁ G' G₂ : N ⟶ N}

/-- The tensorator is natural in the factor applied last. -/
theorem endProdTensor_natural_left (α : F ⟶ F₁) (β : G ⟶ G₁) :
    Bicategory.whiskerLeft (c.endProd F' G') (c.endProdMap α β) ≫
        (c.endProdTensor F₁ F' G₁ G').hom =
      (c.endProdTensor F F' G G').hom ≫
        c.endProdMap (Bicategory.whiskerLeft F' α) (Bicategory.whiskerLeft G' β) :=
  c.endHom_ext fun m n => by
    simp only [comp₂_val_app, whiskerLeft_val_app, endProdTensor_hom_app, endProdMap_app]
    exact natural_left_aux (c.endProdMap α β).1 _ _ _ _ (c.endProdMap_app α β _ _)

/-- The tensorator is natural in the factor applied first. -/
theorem endProdTensor_natural_right (α : F' ⟶ F₂) (β : G' ⟶ G₂) :
    Bicategory.whiskerRight (c.endProdMap α β) (c.endProd F G) ≫
        (c.endProdTensor F F₂ G G₂).hom =
      (c.endProdTensor F F' G G').hom ≫
        c.endProdMap (Bicategory.whiskerRight α F) (Bicategory.whiskerRight β G) :=
  c.endHom_ext fun m n => by
    simp only [comp₂_val_app, whiskerRight_val_app, endProdTensor_hom_app, endProdMap_app]
    exact natural_right_aux (c.endProd F G).toFunctor _ _ _
      ((c.isInducedIso_endProdIso F G).1 (α.1.app m) (β.1.app n))

/-- The tensorator is associative. -/
theorem endProdTensor_assoc (F'' : M ⟶ M) (G'' : N ⟶ N) :
    Bicategory.whiskerLeft (c.endProd F'' G'') (c.endProdTensor F F' G G').hom ≫
        (c.endProdTensor (F' ≫ F) F'' (G' ≫ G) G'').hom ≫
          c.endProdMap (Bicategory.associator F'' F' F).inv (Bicategory.associator G'' G' G).inv =
      (Bicategory.associator (c.endProd F'' G'') (c.endProd F' G') (c.endProd F G)).inv ≫
        Bicategory.whiskerRight (c.endProdTensor F' F'' G' G'').hom (c.endProd F G) ≫
          (c.endProdTensor F (F'' ≫ F') G (G'' ≫ G')).hom :=
  c.endHom_ext fun m n => by
    simp only [comp₂_val_app, whiskerLeft_val_app, whiskerRight_val_app, endProdTensor_hom_app,
      endProdMap_app, associator_inv_val_app]
    exact assoc_aux (c.endProdTensor F F' G G').hom.1 _
      (c.endProdIso (F'' ≫ F') (G'' ≫ G') m n)
      (c.endProdIso (F' ≫ F) (G' ≫ G) (F''.toFunctor.obj m) (G''.toFunctor.obj n))
      (c.endProdIso (F'' ≫ F' ≫ F) (G'' ≫ G' ≫ G) m n) (congrArg (fun t => NatTrans.app t _) (CategoryTheory.Functor.map_id c.functor.functor _)) (CategoryTheory.Functor.map_id _ _) _
      (endProdTensor_hom_app ..)

/-- The tensorator is compatible with the unit on the left. -/
theorem endProdTensor_unit_left :
    Bicategory.whiskerLeft (c.endProd F' G') c.endProdUnit.hom ≫
        (c.endProdTensor (𝟙 M) F' (𝟙 N) G').hom ≫
          c.endProdMap (Bicategory.rightUnitor F').hom (Bicategory.rightUnitor G').hom =
      (Bicategory.rightUnitor (c.endProd F' G')).hom :=
  c.endHom_ext fun m n => by
    simp only [comp₂_val_app, whiskerLeft_val_app, endProdTensor_hom_app, endProdMap_app,
      rightUnitor_hom_val_app]
    exact unit_left_aux c.endProdUnit.hom.1 (c.endProdIso F' G' m n)
      (c.endProdIso (𝟙 M) (𝟙 N) (F'.toFunctor.obj m) (G'.toFunctor.obj n))
      (c.endProdIso (F' ≫ 𝟙 M) (G' ≫ 𝟙 N) m n) (congrArg (fun t => NatTrans.app t _) (CategoryTheory.Functor.map_id c.functor.functor _)) (CategoryTheory.Functor.map_id _ _)
      (endProdUnit_hom_app ..)

/-- The tensorator is compatible with the unit on the right. -/
theorem endProdTensor_unit_right :
    Bicategory.whiskerRight c.endProdUnit.hom (c.endProd F G) ≫
        (c.endProdTensor F (𝟙 M) G (𝟙 N)).hom ≫
          c.endProdMap (Bicategory.leftUnitor F).hom (Bicategory.leftUnitor G).hom =
      (Bicategory.leftUnitor (c.endProd F G)).hom :=
  c.endHom_ext fun m n => by
    simp only [comp₂_val_app, whiskerRight_val_app, endProdTensor_hom_app, endProdMap_app,
      leftUnitor_hom_val_app, endProdUnit_hom_app]
    exact unit_right_aux (c.endProd F G).toFunctor (c.endProdIso (𝟙 M) (𝟙 N) m n)
      (c.endProdIso F G m n) (c.endProdIso (𝟙 M ≫ F) (𝟙 N ≫ G) m n) (congrArg (fun t => NatTrans.app t _) (CategoryTheory.Functor.map_id c.functor.functor _)) (CategoryTheory.Functor.map_id _ _)

end Laws

/-- The product of two morphisms splits into a product in each factor. -/
theorem endProdMap_split {F F' : M ⟶ M} {G G' : N ⟶ N} (α : F ⟶ F') (β : G ⟶ G') :
    c.endProdMap α (𝟙 G) ≫ c.endProdMap (𝟙 F') β = c.endProdMap α β := by
  rw [← endProdMap_comp, Category.comp_id, Category.id_comp]

/-- The functor of pairs. -/
theorem uncurry_endProdFunctor_map {p q : M.endCat × N.endCat} (f : p ⟶ q) :
    (Functor.uncurry.obj c.endProdFunctor).map f =
      (mopFunctor (EndMonoidal P)).map (c.endProdMap f.1.unmop f.2.unmop) := by
  refine ((mopFunctor (EndMonoidal P)).map_comp
    (c.endProdMap f.1.unmop (𝟙 _)) (c.endProdMap (𝟙 _) f.2.unmop)).symm.trans ?_
  exact congrArg (mopFunctor (EndMonoidal P)).map (c.endProdMap_split _ _)

/-- The bifunctor of induced endofunctors is monoidal for the componentwise tensor product. -/
@[instance_reducible]
def endProdMonoidal : (Functor.uncurry.obj c.endProdFunctor).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (mopFunctor (EndMonoidal P)).mapIso c.endProdUnit
      μIso := fun p q => (mopFunctor (EndMonoidal P)).mapIso
        (c.endProdTensor p.1.unmop q.1.unmop p.2.unmop q.2.unmop)
      μIso_hom_natural_left := fun {p p'} f q => by
        rw [uncurry_endProdFunctor_map, uncurry_endProdFunctor_map]
        exact congrArg (mopFunctor (EndMonoidal P)).map
          (c.endProdTensor_natural_left f.1.unmop f.2.unmop)
      μIso_hom_natural_right := fun {q q'} p f => by
        rw [uncurry_endProdFunctor_map, uncurry_endProdFunctor_map]
        exact congrArg (mopFunctor (EndMonoidal P)).map
          (c.endProdTensor_natural_right f.1.unmop f.2.unmop)
      associativity := fun p q r => by
        rw [uncurry_endProdFunctor_map]
        exact congrArg (mopFunctor (EndMonoidal P)).map
          (c.endProdTensor_assoc r.1.unmop r.2.unmop)
      left_unitality := fun p => by
        rw [uncurry_endProdFunctor_map]
        exact congrArg (mopFunctor (EndMonoidal P)).map c.endProdTensor_unit_left.symm
      right_unitality := fun p => by
        rw [uncurry_endProdFunctor_map]
        exact congrArg (mopFunctor (EndMonoidal P)).map c.endProdTensor_unit_right.symm }

end TensorCat.FinBimodCat.Composite
