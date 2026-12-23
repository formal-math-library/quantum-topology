/-
The unitors of the chosen products of module categories.
-/
import Canon.Lemmas.TensorCat.Suspension.Associator
import Canon.Lemmas.TensorCat.Suspension.UnitObject

/-!
# The regular module category as unit of the chosen products

The unitors send `x ⊠ 1` and `1 ⊠ x` to `x`. The objects of these two forms are dense, so a
transformation out of `X ⊠ A` or `A ⊠ X` is fixed there, and the unitors are pseudonatural
equivalences with cells carried at all of them.

## Main definitions

* `TensorCat.Suspension.Products.rightHom`, `TensorCat.Suspension.Products.leftHom`: the unitors,
  with `boxRight` and `boxLeft` their values at all `x ⊠ a` and `a ⊠ x`.
* `TensorCat.Suspension.Products.rightNatIso`, `TensorCat.Suspension.Products.leftNatIso`: the
  naturality cells.
* `TensorCat.Suspension.Products.tensorUnit`: the regular module category with its unitors.
* `TensorCat.Suspension.Products.extRight`, `TensorCat.Suspension.Products.extLeft`: comparison
  at the objects `x ⊠ 1` and `1 ⊠ x`; `ext₃_left`, `ext₃_middle` and `ext₃_right` for three
  factors of which one is the unit.
-/

universe w v u

open CategoryTheory Bicategory MonoidalCategory MonoidalRightAction
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans MonoidalRightAction

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace TensorCat.Suspension

open SemisimpleModuleCat

variable {k : Type w} [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]

namespace Multi

variable {Sh₁ Sh₁' Sh₂ Sh₂' : ActionShape.{w, v, u} k A}
  {X Y T T' : SemisimpleModuleCat.{v, u} k A}

/-- A multilinear functor of one variable is the restriction of its module functor. -/
def toHomIso (Θ : Multi (ActionShape.leaf X) T) : pushObj (toHom Θ) (leafProbe X) ≅ Θ :=
  isoMk (Iso.refl _) fun _ x c => by
    change 𝟙 _ ≫ (Θ.lin () x c).hom =
      (Θ.functor.map (𝟙 _) ≫ (Θ.lin () x c).hom) ≫ 𝟙 _ ⊵ᵣ c
    simp

/-- Transport commutes with the slices in the first block. -/
def pushLeft (H : T ⟶ T') (Θ : Multi (Sh₁.prod Sh₂) T) (j : Sh₂.I) :
    pushObj H (Θ.left j) ≅ (pushObj H Θ).left j :=
  isoMk (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm) fun s i c => by
    change 𝟙 _ ≫ H.functor.map _ ≫ Functor.OplaxRightLinear.δᵣ H.functor _ c =
      (H.functor.map _ ≫ Functor.OplaxRightLinear.δᵣ H.functor _ c) ≫ 𝟙 _ ⊵ᵣ c
    simp

/-- Transport commutes with the slices in the second block. -/
def pushRight (H : T ⟶ T') (Θ : Multi (Sh₁.prod Sh₂) T) (i : Sh₁.I) :
    pushObj H (Θ.right i) ≅ (pushObj H Θ).right i :=
  isoMk (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm) fun s j c => by
    change 𝟙 _ ≫ H.functor.map _ ≫ Functor.OplaxRightLinear.δᵣ H.functor _ c =
      (H.functor.map _ ≫ Functor.OplaxRightLinear.δᵣ H.functor _ c) ≫ 𝟙 _ ⊵ᵣ c
    simp

/-- The slices of an isomorphism in the first block. -/
def leftIso {Θ Θ' : Multi (Sh₁.prod Sh₂) T} (e : Θ ≅ Θ') (j : Sh₂.I) : Θ.left j ≅ Θ'.left j :=
  isoMk (NatIso.ofComponents (fun i => appIso e (i, j)) fun {i i'} f =>
      e.hom.nat.naturality (X := (i, j)) (Y := (i', j)) (f, 𝟙 j))
    fun s i c => e.hom.comm (.inl s) (i, j) c

/-- The slices of an isomorphism in the second block. -/
def rightIso {Θ Θ' : Multi (Sh₁.prod Sh₂) T} (e : Θ ≅ Θ') (i : Sh₁.I) :
    Θ.right i ≅ Θ'.right i :=
  isoMk (NatIso.ofComponents (fun j => appIso e (i, j)) fun {j j'} g =>
      e.hom.nat.naturality (X := (i, j)) (Y := (i, j')) (𝟙 i, g))
    fun s j c => e.hom.comm (.inr s) (i, j) c

/-- A slice of a pullback in the first block. -/
def leftReindex (r₁ : ShapeMap Sh₁ Sh₁') (r₂ : ShapeMap Sh₂ Sh₂')
    (Θ : Multi (Sh₁'.prod Sh₂') T) (j : Sh₂.I) :
    (Θ.reindex (r₁.prodMap r₂)).left j ≅ (Θ.left (r₂.functor.obj j)).reindex r₁ :=
  isoMk (NatIso.ofComponents (fun _ => Iso.refl _) fun {i i'} f => by
      change Θ.functor.map (X := (_, _)) (Y := (_, _)) (r₁.functor.map f, r₂.functor.map (𝟙 j)) ≫
          𝟙 _ = 𝟙 _ ≫ Θ.functor.map (X := (_, _)) (Y := (_, _)) (r₁.functor.map f, 𝟙 _)
      rw [r₂.functor.map_id]
      simp) fun s i c => by
    change 𝟙 _ ≫ Θ.functor.map (X := (_, _)) (Y := (_, _)) ((r₁.act s i c).hom, 𝟙 _) ≫ _ =
      (Θ.functor.map (X := (_, _)) (Y := (_, _)) ((r₁.act s i c).hom, 𝟙 _) ≫ _) ≫ 𝟙 _ ⊵ᵣ c
    simp

/-- A slice of a pullback in the second block. -/
def rightReindex (r₁ : ShapeMap Sh₁ Sh₁') (r₂ : ShapeMap Sh₂ Sh₂')
    (Θ : Multi (Sh₁'.prod Sh₂') T) (i : Sh₁.I) :
    (Θ.reindex (r₁.prodMap r₂)).right i ≅ (Θ.right (r₁.functor.obj i)).reindex r₂ :=
  isoMk (NatIso.ofComponents (fun _ => Iso.refl _) fun {j j'} f => by
      change Θ.functor.map (X := (_, _)) (Y := (_, _)) (r₁.functor.map (𝟙 i), r₂.functor.map f) ≫
          𝟙 _ = 𝟙 _ ≫ Θ.functor.map (X := (r₁.functor.obj i, r₂.functor.obj j))
            (Y := (r₁.functor.obj i, r₂.functor.obj j')) (𝟙 _, r₂.functor.map f)
      rw [r₁.functor.map_id]
      simp) fun s j c => by
    change 𝟙 _ ≫ Θ.functor.map (X := (r₁.functor.obj i, r₂.functor.obj (Sh₂.obj s j c)))
        (Y := (r₁.functor.obj i, Sh₂'.obj (r₂.var s) (r₂.functor.obj j) c))
        (𝟙 _, (r₂.act s j c).hom) ≫ _ =
      (Θ.functor.map (X := (r₁.functor.obj i, r₂.functor.obj (Sh₂.obj s j c)))
        (Y := (r₁.functor.obj i, Sh₂'.obj (r₂.var s) (r₂.functor.obj j) c))
        (𝟙 _, (r₂.act s j c).hom) ≫ _) ≫ 𝟙 _ ⊵ᵣ c
    simp

/-- A module functor as a pullback of the identity of its target. -/
def leafReindexHom (F : X ⟶ Y) :
    (leafProbe Y).reindex (ShapeMap.ofHom F) ≅ pushObj F (leafProbe X) :=
  isoMk (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm) fun s x c => by
    change 𝟙 _ ≫ F.functor.map (𝟙 _) ≫ (lineator F x c).hom =
      ((lineator F x c).hom ≫ 𝟙 _) ≫ 𝟙 _ ⊵ᵣ c
    simp

end Multi

variable [IsFiniteAbelian k A] [IsSemisimple A] [BraidedCategory A]

namespace Products

variable (P : Products.{w, v, u} k A) (X : SemisimpleModuleCat.{v, u} k A)

/-- All `x ⊠ 1`. -/
abbrev probeRightUnit : Multi (ActionShape.leaf X) (P.obj X (regular k A)) :=
  (P.pairing X (regular k A)).left (𝟙_ A)

/-- All `1 ⊠ x`. -/
abbrev probeLeftUnit : Multi (ActionShape.leaf X) (P.obj (regular k A) X) :=
  (P.pairing (regular k A) X).right (𝟙_ A)

/-- The objects `x ⊠ 1` are dense. -/
theorem isDense_probeRightUnit : (P.probeRightUnit X).IsDense :=
  (P.isUniversal X (regular k A)).isDense_left_one

/-- The objects `1 ⊠ x` are dense. -/
theorem isDense_probeLeftUnit : (P.probeLeftUnit X).IsDense :=
  (P.isUniversal (regular k A) X).isDense_right_one

/-- The right unitor `X ⊠ A ⟶ X`. -/
def rightHom : P.obj X (regular k A) ⟶ X :=
  ((P.isUniversal X (regular k A)).lifts_left_one (Multi.leafProbe X)).choose

/-- The left unitor `A ⊠ X ⟶ X`. -/
def leftHom : P.obj (regular k A) X ⟶ X :=
  ((P.isUniversal (regular k A) X).lifts_right_one (Multi.leafProbe X)).choose

/-- The right unitor on all `x ⊠ 1`. -/
def rightHomIso : Multi.pushObj (P.rightHom X) (P.probeRightUnit X) ≅ Multi.leafProbe X :=
  ((P.isUniversal X (regular k A)).lifts_left_one (Multi.leafProbe X)).choose_spec.some

/-- The left unitor on all `1 ⊠ x`. -/
def leftHomIso : Multi.pushObj (P.leftHom X) (P.probeLeftUnit X) ≅ Multi.leafProbe X :=
  ((P.isUniversal (regular k A) X).lifts_right_one (Multi.leafProbe X)).choose_spec.some

/-- The module functor `x ↦ x ⊠ 1`. -/
def rightInvHom : X ⟶ P.obj X (regular k A) := Multi.toHom (P.probeRightUnit X)

/-- The module functor `x ↦ 1 ⊠ x`. -/
def leftInvHom : X ⟶ P.obj (regular k A) X := Multi.toHom (P.probeLeftUnit X)

variable {X}

/-- The isomorphism `r (x ⊠ 1) ≅ x`. -/
def boxRightOne (x : X.carrier) : (P.rightHom X).functor.obj (P.pure x (𝟙_ A)) ≅ x :=
  Multi.appIso (P.rightHomIso X) x

/-- The isomorphism `l (1 ⊠ x) ≅ x`. -/
def boxLeftOne (x : X.carrier) :
    (P.leftHom X).functor.obj (P.pure (X := regular k A) (𝟙_ A) x) ≅ x :=
  Multi.appIso (P.leftHomIso X) x

/-- The comparison at `x ⊠ 1` is natural. -/
@[reassoc]
theorem boxRightOne_natural {x x' : X.carrier} (f : x ⟶ x') :
    (P.rightHom X).functor.map (P.pureHom f (𝟙 (𝟙_ A))) ≫ (P.boxRightOne x').hom =
      (P.boxRightOne x).hom ≫ f :=
  (P.rightHomIso X).hom.nat.naturality f

/-- The comparison at `1 ⊠ x` is natural. -/
@[reassoc]
theorem boxLeftOne_natural {x x' : X.carrier} (f : x ⟶ x') :
    (P.leftHom X).functor.map (P.pureHom (X := regular k A) (𝟙 (𝟙_ A)) f) ≫
        (P.boxLeftOne x').hom =
      (P.boxLeftOne x).hom ≫ f :=
  (P.leftHomIso X).hom.nat.naturality f

/-- The right unitor sends `x ⊠ 1` to `x`. -/
instance mapsRightHom (x : X.carrier) : Maps (P.rightHom X) (P.pure x (𝟙_ A)) x :=
  ⟨P.boxRightOne x⟩

/-- The left unitor sends `1 ⊠ x` to `x`. -/
instance mapsLeftHom (x : X.carrier) :
    Maps (P.leftHom X) (P.pure (X := regular k A) (𝟙_ A) x) x :=
  ⟨P.boxLeftOne x⟩

/-- The inverse right unitor sends `x` to `x ⊠ 1`. -/
instance mapsRightInvHom (x : X.carrier) : Maps (P.rightInvHom X) x (P.pure x (𝟙_ A)) :=
  ⟨Iso.refl _⟩

/-- The inverse left unitor sends `x` to `1 ⊠ x`. -/
instance mapsLeftInvHom (x : X.carrier) :
    Maps (P.leftInvHom X) x (P.pure (X := regular k A) (𝟙_ A) x) :=
  ⟨Iso.refl _⟩

variable {T : SemisimpleModuleCat.{v, u} k A}

/-- Transformations out of `X ⊠ A` agree once they agree on all `x ⊠ 1`. -/
theorem extRight {F G : P.obj X (regular k A) ⟶ T} {η θ : F ⟶ G}
    (h : ∀ x : X.carrier, η.1.app (P.pure x (𝟙_ A)) = θ.1.app (P.pure x (𝟙_ A))) : η = θ :=
  (P.isDense_probeRightUnit X).hom_ext h

/-- Transformations out of `A ⊠ X` agree once they agree on all `1 ⊠ x`. -/
theorem extLeft {F G : P.obj (regular k A) X ⟶ T} {η θ : F ⟶ G}
    (h : ∀ x : X.carrier, η.1.app (P.pure (X := regular k A) (𝟙_ A) x) =
      θ.1.app (P.pure (X := regular k A) (𝟙_ A) x)) : η = θ :=
  (P.isDense_probeLeftUnit X).hom_ext h

/-- Transformations out of `(A ⊠ X) ⊠ Y` agree once they agree on all `(1 ⊠ x) ⊠ y`. -/
theorem ext₃_left {Y : SemisimpleModuleCat.{v, u} k A}
    {F G : P.obj (P.obj (regular k A) X) Y ⟶ T} {η θ : F ⟶ G}
    (h : ∀ (x : X.carrier) (y : Y.carrier),
      η.1.app (P.pure (P.pure (X := regular k A) (𝟙_ A) x) y) =
        θ.1.app (P.pure (P.pure (X := regular k A) (𝟙_ A) x) y)) : η = θ :=
  (P.isDense_boxes (P.isDense_probeLeftUnit X) Multi.isDense_leafProbe).hom_ext
    fun i => h i.1 i.2

/-- Transformations out of `(X ⊠ A) ⊠ Y` agree once they agree on all `(x ⊠ 1) ⊠ y`. -/
theorem ext₃_middle {Y : SemisimpleModuleCat.{v, u} k A}
    {F G : P.obj (P.obj X (regular k A)) Y ⟶ T} {η θ : F ⟶ G}
    (h : ∀ (x : X.carrier) (y : Y.carrier),
      η.1.app (P.pure (P.pure (Y := regular k A) x (𝟙_ A)) y) =
        θ.1.app (P.pure (P.pure (Y := regular k A) x (𝟙_ A)) y)) : η = θ :=
  (P.isDense_boxes (P.isDense_probeRightUnit X) Multi.isDense_leafProbe).hom_ext
    fun i => h i.1 i.2

/-- Transformations out of `(X ⊠ Y) ⊠ A` agree once they agree on all `(x ⊠ y) ⊠ 1`. -/
theorem ext₃_right {Y : SemisimpleModuleCat.{v, u} k A}
    {F G : P.obj (P.obj X Y) (regular k A) ⟶ T} {η θ : F ⟶ G}
    (h : ∀ (x : X.carrier) (y : Y.carrier),
      η.1.app (P.pure (Y := regular k A) (P.pure x y) (𝟙_ A)) =
        θ.1.app (P.pure (Y := regular k A) (P.pure x y) (𝟙_ A))) : η = θ := by
  have h' : P.rightInvHom (P.obj X Y) ◁ η = P.rightInvHom (P.obj X Y) ◁ θ := P.ext₂ h
  exact P.extRight fun z =>
    congrArg (fun t : P.rightInvHom (P.obj X Y) ≫ F ⟶ P.rightInvHom (P.obj X Y) ≫ G =>
      t.1.app z) h'

/-- The value of the right unitor at all `x ⊠ a`. -/
def boxRight (x : X.carrier) (a : A) :
    (P.rightHom X).functor.obj (P.pure (Y := regular k A) x a) ≅ x ⊙ᵣ a :=
  (Multi.pushObj (P.rightHom X) (P.pairing X (regular k A))).regularIso x a ≪≫
    ((curriedAction A X.carrier).obj a).mapIso (P.boxRightOne x)

/-- The value of the left unitor at all `a ⊠ x`. -/
def boxLeft (a : A) (x : X.carrier) :
    (P.leftHom X).functor.obj (P.pure (X := regular k A) a x) ≅ x ⊙ᵣ a :=
  (Multi.pushObj (P.leftHom X) (P.pairing (regular k A) X)).flip.regularIso x a ≪≫
    ((curriedAction A X.carrier).obj a).mapIso (P.boxLeftOne x)

/-- The value at `x ⊠ a` is natural. -/
theorem boxRight_natural {x x' : X.carrier} {a a' : A} (f : x ⟶ x') (g : a ⟶ a') :
    (P.rightHom X).functor.map (P.pureHom (Y := regular k A) f g) ≫ (P.boxRight x' a').hom =
      (P.boxRight x a).hom ≫ f ⊵ᵣ a ≫ x' ⊴ᵣ g := by
  have h := (Multi.pushObj (P.rightHom X) (P.pairing X (regular k A))).regularIso_natural f g
  have hn : (P.rightHom X).functor.map (P.pureHom f (𝟙 (𝟙_ A))) ⊵ᵣ a ≫
      (P.boxRightOne x').hom ⊵ᵣ a = (P.boxRightOne x).hom ⊵ᵣ a ≫ f ⊵ᵣ a := by
    rw [← comp_actionHomLeft, boxRightOne_natural, comp_actionHomLeft]
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h)).trans ?_
  change (_ ≫ (P.rightHom X).functor.map (P.pureHom f (𝟙 (𝟙_ A))) ⊵ᵣ a ≫ _ ⊴ᵣ g) ≫
      (P.boxRightOne x').hom ⊵ᵣ a' = (_ ≫ (P.boxRightOne x).hom ⊵ᵣ a) ≫ _
  simp only [Category.assoc]
  rw [action_exchange, reassoc_of% hn]

/-- The value at `a ⊠ x` is natural. -/
theorem boxLeft_natural {a a' : A} {x x' : X.carrier} (g : a ⟶ a') (f : x ⟶ x') :
    (P.leftHom X).functor.map (P.pureHom (X := regular k A) g f) ≫ (P.boxLeft a' x').hom =
      (P.boxLeft a x).hom ≫ f ⊵ᵣ a ≫ x' ⊴ᵣ g := by
  have h := (Multi.pushObj (P.leftHom X) (P.pairing (regular k A) X)).flip.regularIso_natural f g
  have hn : (P.leftHom X).functor.map (P.pureHom (X := regular k A) (𝟙 (𝟙_ A)) f) ⊵ᵣ a ≫
      (P.boxLeftOne x').hom ⊵ᵣ a = (P.boxLeftOne x).hom ⊵ᵣ a ≫ f ⊵ᵣ a := by
    rw [← comp_actionHomLeft, boxLeftOne_natural, comp_actionHomLeft]
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h)).trans ?_
  change (_ ≫ (P.leftHom X).functor.map (P.pureHom (X := regular k A) (𝟙 (𝟙_ A)) f) ⊵ᵣ a ≫
      _ ⊴ᵣ g) ≫ (P.boxLeftOne x').hom ⊵ᵣ a' = (_ ≫ (P.boxLeftOne x).hom ⊵ᵣ a) ≫ _
  simp only [Category.assoc]
  rw [action_exchange, reassoc_of% hn]

variable (X)

/-- The right unitor is an equivalence. -/
theorem isEquivalence_rightHom : Bicategory.IsEquivalence (P.rightHom X) :=
  ⟨P.rightInvHom X,
    ⟨(P.isDense_probeRightUnit X).liftIso (Multi.pushId _ ≪≫
      (Multi.toHomIso (P.probeRightUnit X)).symm ≪≫
      Multi.pushIso (P.rightInvHom X) (P.rightHomIso X).symm ≪≫ (Multi.pushComp _ _ _).symm)⟩,
    ⟨Multi.isDense_leafProbe.liftIso (Multi.pushComp _ _ _ ≪≫
      Multi.pushIso (P.rightHom X) (Multi.toHomIso (P.probeRightUnit X)) ≪≫ P.rightHomIso X ≪≫
        (Multi.pushId _).symm)⟩⟩

/-- The left unitor is an equivalence. -/
theorem isEquivalence_leftHom : Bicategory.IsEquivalence (P.leftHom X) :=
  ⟨P.leftInvHom X,
    ⟨(P.isDense_probeLeftUnit X).liftIso (Multi.pushId _ ≪≫
      (Multi.toHomIso (P.probeLeftUnit X)).symm ≪≫
      Multi.pushIso (P.leftInvHom X) (P.leftHomIso X).symm ≪≫ (Multi.pushComp _ _ _).symm)⟩,
    ⟨Multi.isDense_leafProbe.liftIso (Multi.pushComp _ _ _ ≪≫
      Multi.pushIso (P.leftHom X) (Multi.toHomIso (P.probeLeftUnit X)) ≪≫ P.leftHomIso X ≪≫
        (Multi.pushId _).symm)⟩⟩

variable {X} {Y : SemisimpleModuleCat.{v, u} k A}

/-- The naturality cell of the right unitor. -/
def rightNatIso (F : X ⟶ Y) :
    P.tensorHom F (𝟙 (regular k A)) ≫ P.rightHom Y ≅ P.rightHom X ≫ F :=
  (P.isDense_probeRightUnit X).liftIso
    (Multi.pushComp _ _ _ ≪≫
      Multi.pushIso (P.rightHom Y) (Multi.pushLeft _ _ _ ≪≫
        Multi.leftIso (P.tensorHomIso F (𝟙 (regular k A))) (𝟙_ A) ≪≫
        Multi.leftReindex _ _ _ _) ≪≫
      Multi.pushReindex (P.rightHom Y) (ShapeMap.ofHom F) (P.probeRightUnit Y) ≪≫
      Multi.reindexIso (ShapeMap.ofHom F) (P.rightHomIso Y) ≪≫ Multi.leafReindexHom F ≪≫
      Multi.pushIso F (P.rightHomIso X).symm ≪≫ (Multi.pushComp _ _ _).symm)

/-- The naturality cell of the left unitor. -/
def leftNatIso (F : X ⟶ Y) :
    P.tensorHom (𝟙 (regular k A)) F ≫ P.leftHom Y ≅ P.leftHom X ≫ F :=
  (P.isDense_probeLeftUnit X).liftIso
    (Multi.pushComp _ _ _ ≪≫
      Multi.pushIso (P.leftHom Y) (Multi.pushRight _ _ _ ≪≫
        Multi.rightIso (P.tensorHomIso (𝟙 (regular k A)) F) (𝟙_ A) ≪≫
        Multi.rightReindex _ _ _ _) ≪≫
      Multi.pushReindex (P.leftHom Y) (ShapeMap.ofHom F) (P.probeLeftUnit Y) ≪≫
      Multi.reindexIso (ShapeMap.ofHom F) (P.leftHomIso Y) ≪≫ Multi.leafReindexHom F ≪≫
      Multi.pushIso F (P.leftHomIso X).symm ≪≫ (Multi.pushComp _ _ _).symm)

/-- The naturality cell at `x ⊠ 1`. -/
@[reassoc]
theorem rightNatIso_app (F : X ⟶ Y) (x : X.carrier) :
    (P.rightNatIso F).hom.1.app (P.pure x (𝟙_ A)) ≫ F.functor.map (P.boxRightOne x).hom =
      (P.rightHom Y).functor.map (P.boxMap F (𝟙 (regular k A)) x (𝟙_ A)).hom ≫
        (P.boxRightOne (F.functor.obj x)).hom := by
  refine (congrArg (· ≫ _) ((P.isDense_probeRightUnit X).lift_app _ x)).trans ?_
  change (𝟙 _ ≫ (P.rightHom Y).functor.map (𝟙 _ ≫
      (P.boxMap F (𝟙 (regular k A)) x (𝟙_ A)).hom ≫ 𝟙 _) ≫ 𝟙 _ ≫
      (P.boxRightOne (F.functor.obj x)).hom ≫ 𝟙 _ ≫ F.functor.map (P.boxRightOne x).inv ≫
        𝟙 _) ≫ F.functor.map (P.boxRightOne x).hom = _
  simp only [Category.id_comp, Category.comp_id, Category.assoc, ← Functor.map_comp,
    Iso.inv_hom_id]
  exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (F.functor.map_id x)).trans (Category.comp_id _))

/-- The naturality cell at `1 ⊠ x`. -/
@[reassoc]
theorem leftNatIso_app (F : X ⟶ Y) (x : X.carrier) :
    (P.leftNatIso F).hom.1.app (P.pure (X := regular k A) (𝟙_ A) x) ≫
        F.functor.map (P.boxLeftOne x).hom =
      (P.leftHom Y).functor.map (P.boxMap (𝟙 (regular k A)) F (𝟙_ A) x).hom ≫
        (P.boxLeftOne (F.functor.obj x)).hom := by
  refine (congrArg (· ≫ _) ((P.isDense_probeLeftUnit X).lift_app _ x)).trans ?_
  change (𝟙 _ ≫ (P.leftHom Y).functor.map (𝟙 _ ≫
      (P.boxMap (𝟙 (regular k A)) F (𝟙_ A) x).hom ≫ 𝟙 _) ≫ 𝟙 _ ≫
      (P.boxLeftOne (F.functor.obj x)).hom ≫ 𝟙 _ ≫ F.functor.map (P.boxLeftOne x).inv ≫
        𝟙 _) ≫ F.functor.map (P.boxLeftOne x).hom = _
  simp only [Category.id_comp, Category.comp_id, Category.assoc, ← Functor.map_comp,
    Iso.inv_hom_id]
  exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (F.functor.map_id x)).trans (Category.comp_id _))

/-- The naturality cell of the right unitor is carried. -/
theorem carried_rightNatIso (F : X ⟶ Y) (x : X.carrier) {y : Y.carrier} [f : Maps F x y] :
    Carried (P.pure x (𝟙_ A)) (P.rightNatIso F).hom := by
  change (P.rightNatIso F).hom.1.app (P.pure x (𝟙_ A)) ≫
      F.functor.map (P.boxRightOne x).hom ≫ f.iso.hom =
    (P.rightHom Y).functor.map ((P.boxMap F (𝟙 (regular k A)) x (𝟙_ A)).hom ≫
      P.pureHom f.iso.hom (𝟙 (𝟙_ A))) ≫ (P.boxRightOne y).hom
  rw [Functor.map_comp, Category.assoc, boxRightOne_natural, rightNatIso_app_assoc]

/-- The naturality cell of the left unitor is carried. -/
theorem carried_leftNatIso (F : X ⟶ Y) (x : X.carrier) {y : Y.carrier} [f : Maps F x y] :
    Carried (P.pure (X := regular k A) (𝟙_ A) x) (P.leftNatIso F).hom := by
  change (P.leftNatIso F).hom.1.app (P.pure (X := regular k A) (𝟙_ A) x) ≫
      F.functor.map (P.boxLeftOne x).hom ≫ f.iso.hom =
    (P.leftHom Y).functor.map ((P.boxMap (𝟙 (regular k A)) F (𝟙_ A) x).hom ≫
      P.pureHom (X := regular k A) (𝟙 (𝟙_ A)) f.iso.hom) ≫ (P.boxLeftOne y).hom
  rw [Functor.map_comp, Category.assoc, boxLeftOne_natural, leftNatIso_app_assoc]

variable {F G : X ⟶ Y}

/-- The naturality cells of the right unitor commute with transformations. -/
theorem rightNatIso_naturality (η : F ⟶ G) :
    P.tensorHom₂ η (𝟙 (𝟙 (regular k A))) ▷ P.rightHom Y ≫ (P.rightNatIso G).hom =
      (P.rightNatIso F).hom ≫ P.rightHom X ◁ η := by
  refine P.extRight fun x => ?_
  rw [← cancel_mono (G.functor.mapIso (P.boxRightOne x)).hom]
  change ((P.rightHom Y).functor.map
        ((P.tensorHom₂ η (𝟙 (𝟙 (regular k A)))).1.app (P.pure x (𝟙_ A))) ≫
      (P.rightNatIso G).hom.1.app (P.pure x (𝟙_ A))) ≫ G.functor.map (P.boxRightOne x).hom =
    ((P.rightNatIso F).hom.1.app (P.pure x (𝟙_ A)) ≫ η.1.app _) ≫
      G.functor.map (P.boxRightOne x).hom
  rw [Category.assoc, Category.assoc, ← η.1.naturality, rightNatIso_app,
    rightNatIso_app_assoc, ← Functor.map_comp_assoc, tensorHom₂_app, Functor.map_comp,
    Category.assoc]
  exact congrArg (_ ≫ ·) (P.boxRightOne_natural (η.1.app x))

/-- The naturality cells of the left unitor commute with transformations. -/
theorem leftNatIso_naturality (η : F ⟶ G) :
    P.tensorHom₂ (𝟙 (𝟙 (regular k A))) η ▷ P.leftHom Y ≫ (P.leftNatIso G).hom =
      (P.leftNatIso F).hom ≫ P.leftHom X ◁ η := by
  refine P.extLeft fun x => ?_
  rw [← cancel_mono (G.functor.mapIso (P.boxLeftOne x)).hom]
  change ((P.leftHom Y).functor.map
        ((P.tensorHom₂ (𝟙 (𝟙 (regular k A))) η).1.app (P.pure (X := regular k A) (𝟙_ A) x)) ≫
      (P.leftNatIso G).hom.1.app (P.pure (X := regular k A) (𝟙_ A) x)) ≫
        G.functor.map (P.boxLeftOne x).hom =
    ((P.leftNatIso F).hom.1.app (P.pure (X := regular k A) (𝟙_ A) x) ≫ η.1.app _) ≫
      G.functor.map (P.boxLeftOne x).hom
  rw [Category.assoc, Category.assoc, ← η.1.naturality, leftNatIso_app,
    leftNatIso_app_assoc, ← Functor.map_comp_assoc, tensorHom₂_app, Functor.map_comp,
    Category.assoc]
  exact congrArg (_ ≫ ·) (P.boxLeftOne_natural (η.1.app x))

set_option maxHeartbeats 1000000 in
/-- The right unitors as a strong transformation. -/
def rightTrans :
    (Bicategory.Prod.sectL (SemisimpleModuleCat.{v, u} k A) (regular k A)).toPseudofunctor.comp
        P.tensor ⟶ Pseudofunctor.id (SemisimpleModuleCat.{v, u} k A) where
  app X := P.rightHom X
  naturality f := P.rightNatIso f
  naturality_naturality η := P.rightNatIso_naturality η
  naturality_id X := by
    dsimp [Bicategory.Prod.sectL, StrictlyUnitaryPseudofunctor.mk', tensor, Pseudofunctor.comp,
      PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, Pseudofunctor.id,
      PrelaxFunctor.id, PrelaxFunctorStruct.id, Prefunctor.id, PrelaxFunctor.map₂Iso,
      PrelaxFunctor.mapFunctor, Functor.mapIso, Iso.trans, Iso.prod, Iso.refl]
    refine P.extRight fun x => Carried.eq (y := x) ?_ ?_
    all_goals repeat' first
      | with_reducible exact carried_id _ _
      | with_reducible exact P.carried_tensorId _ _
      | with_reducible exact P.carried_rightNatIso _ _
      | with_reducible exact carried_leftUnitor _ _
      | with_reducible exact carried_rightUnitor_inv _ _
      | with_reducible apply Carried.comp
      | with_reducible apply Carried.whiskerLeft
      | with_reducible apply Carried.whiskerRight
      | with_reducible apply Carried.tensorHom₂
  naturality_comp {X Y Z} f g := by
    dsimp [Bicategory.Prod.sectL, StrictlyUnitaryPseudofunctor.mk', tensor, Pseudofunctor.comp,
      PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, Pseudofunctor.id,
      PrelaxFunctor.id, PrelaxFunctorStruct.id, Prefunctor.id, PrelaxFunctor.map₂Iso,
      PrelaxFunctor.mapFunctor, Functor.mapIso, Iso.trans, Iso.prod, Iso.refl]
    refine P.extRight fun x => Carried.eq (y := g.functor.obj (f.functor.obj x)) ?_ ?_
    all_goals repeat' first
      | with_reducible exact carried_id _ _
      | with_reducible exact P.carried_tensorComp _ _ _ _ _ _
      | with_reducible exact P.carried_rightNatIso _ _
      | with_reducible exact carried_associator _ _ _ _
      | with_reducible exact carried_associator_inv _ _ _ _
      | with_reducible exact carried_leftUnitor_inv _ _
      | with_reducible exact carried_rightUnitor_inv _ _
      | with_reducible apply Carried.comp
      | with_reducible apply Carried.whiskerLeft
      | with_reducible apply Carried.whiskerRight
      | with_reducible apply Carried.tensorHom₂

set_option maxHeartbeats 1000000 in
/-- The left unitors as a strong transformation. -/
def leftTrans :
    (Bicategory.Prod.sectR (regular k A) (SemisimpleModuleCat.{v, u} k A)).toPseudofunctor.comp
        P.tensor ⟶ Pseudofunctor.id (SemisimpleModuleCat.{v, u} k A) where
  app X := P.leftHom X
  naturality f := P.leftNatIso f
  naturality_naturality η := P.leftNatIso_naturality η
  naturality_id X := by
    dsimp [Bicategory.Prod.sectR, StrictlyUnitaryPseudofunctor.mk', tensor, Pseudofunctor.comp,
      PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, Pseudofunctor.id,
      PrelaxFunctor.id, PrelaxFunctorStruct.id, Prefunctor.id, PrelaxFunctor.map₂Iso,
      PrelaxFunctor.mapFunctor, Functor.mapIso, Iso.trans, Iso.prod, Iso.refl]
    refine P.extLeft fun x => Carried.eq (y := x) ?_ ?_
    all_goals repeat' first
      | with_reducible exact carried_id _ _
      | with_reducible exact P.carried_tensorId _ _
      | with_reducible exact P.carried_leftNatIso _ _
      | with_reducible exact carried_leftUnitor _ _
      | with_reducible exact carried_rightUnitor_inv _ _
      | with_reducible apply Carried.comp
      | with_reducible apply Carried.whiskerLeft
      | with_reducible apply Carried.whiskerRight
      | with_reducible apply Carried.tensorHom₂
  naturality_comp {X Y Z} f g := by
    dsimp [Bicategory.Prod.sectR, StrictlyUnitaryPseudofunctor.mk', tensor, Pseudofunctor.comp,
      PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, Pseudofunctor.id,
      PrelaxFunctor.id, PrelaxFunctorStruct.id, Prefunctor.id, PrelaxFunctor.map₂Iso,
      PrelaxFunctor.mapFunctor, Functor.mapIso, Iso.trans, Iso.prod, Iso.refl]
    refine P.extLeft fun x => Carried.eq (y := g.functor.obj (f.functor.obj x)) ?_ ?_
    all_goals repeat' first
      | with_reducible exact carried_id _ _
      | with_reducible exact P.carried_tensorComp _ _ _ _ _ _
      | with_reducible exact P.carried_leftNatIso _ _
      | with_reducible exact carried_associator _ _ _ _
      | with_reducible exact carried_associator_inv _ _ _ _
      | with_reducible exact carried_leftUnitor_inv _ _
      | with_reducible exact carried_rightUnitor_inv _ _
      | with_reducible apply Carried.comp
      | with_reducible apply Carried.whiskerLeft
      | with_reducible apply Carried.whiskerRight
      | with_reducible apply Carried.tensorHom₂

/-- The right unitors form an equivalence of homomorphisms. -/
theorem isEquivalence_rightTrans : Bicategory.IsEquivalence P.rightTrans :=
  Pseudofunctor.StrongTrans.isEquivalence_of_app P.rightTrans fun X => P.isEquivalence_rightHom X

/-- The left unitors form an equivalence of homomorphisms. -/
theorem isEquivalence_leftTrans : Bicategory.IsEquivalence P.leftTrans :=
  Pseudofunctor.StrongTrans.isEquivalence_of_app P.leftTrans fun X => P.isEquivalence_leftHom X

/-- The regular module category as unit object, with the unitors. -/
abbrev tensorUnit : TensorUnit P.assocData where
  unit := regular k A
  leftUnitor :=
    Bicategory.Equivalence.mkOfAdjointifyCounit (P.isEquivalence_leftTrans.choose_spec.1.some)
      (P.isEquivalence_leftTrans.choose_spec.2.some)
  rightUnitor :=
    Bicategory.Equivalence.mkOfAdjointifyCounit (P.isEquivalence_rightTrans.choose_spec.1.some)
      (P.isEquivalence_rightTrans.choose_spec.2.some)

end Products

end TensorCat.Suspension

end
