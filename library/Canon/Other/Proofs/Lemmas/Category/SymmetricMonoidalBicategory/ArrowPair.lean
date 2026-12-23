import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Solve

/-!
# Pairs of 2-cells between squares

The 1-morphisms of a bicategory are the objects of a bicategory whose 1-morphisms are the
invertible squares and whose 2-morphisms are all pairs of 2-cells between the sides of two squares,
with operations componentwise. A symmetric monoidal structure passes to it componentwise. A pair is
*compatible* when it commutes with the two squares; compatible pairs contain the structure cells
and are closed under the operations and under cancellation of invertible factors and of whiskering
with 1-morphisms having inverses up to invertible 2-cells.
-/

universe w v u

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod

/-- The 1-morphisms of a bicategory, as objects. -/
structure ArrowPair (C : Type u) [Bicategory.{w, v} C] where
  /-- The source. -/
  left : C
  /-- The target. -/
  right : C
  /-- The 1-morphism. -/
  hom : left ⟶ right

namespace ArrowPair

variable {C : Type u} [Bicategory.{w, v} C]

/-- A morphism of 1-morphisms: two 1-morphisms and an invertible square on them. -/
structure Hom (X Y : ArrowPair C) where
  /-- The 1-morphism between the sources. -/
  left : X.left ⟶ Y.left
  /-- The 1-morphism between the targets. -/
  right : X.right ⟶ Y.right
  /-- The square. -/
  square : BicatSquare left right X.hom Y.hom

/-- Composition of squares by pasting. -/
instance categoryStruct : CategoryStruct (ArrowPair C) where
  Hom := Hom
  id X := ⟨𝟙 X.left, 𝟙 X.right, BicatSquare.id X.hom⟩
  comp f g := ⟨Hom.left f ≫ Hom.left g, Hom.right f ≫ Hom.right g,
    BicatSquare.paste (Hom.square f) (Hom.square g)⟩

/-- A pair of 2-cells between the sides of two squares. -/
@[ext]
structure Hom₂ {X Y : ArrowPair C} (f g : X ⟶ Y) where
  /-- The 2-cell between the sources. -/
  left : (Hom.left f) ⟶ (Hom.left g)
  /-- The 2-cell between the targets. -/
  right : (Hom.right f) ⟶ (Hom.right g)

/-- Pairs compose componentwise. -/
instance homCategory (X Y : ArrowPair C) : Category.{w} (X ⟶ Y) where
  Hom := Hom₂
  id f := ⟨𝟙 (Hom.left f), 𝟙 (Hom.right f)⟩
  comp η θ := ⟨(Hom₂.left η) ≫ (Hom₂.left θ), (Hom₂.right η) ≫ (Hom₂.right θ)⟩
  id_comp _ := Hom₂.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Hom₂.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Hom₂.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- An invertible pair from invertible 2-cells. -/
abbrev isoMk {X Y : ArrowPair C} {f g : X ⟶ Y} (l : Hom.left f ≅ Hom.left g)
    (r : Hom.right f ≅ Hom.right g) :
    f ≅ g where
  hom := ⟨l.hom, r.hom⟩
  inv := ⟨l.inv, r.inv⟩
  hom_inv_id := Hom₂.ext l.hom_inv_id r.hom_inv_id
  inv_hom_id := Hom₂.ext l.inv_hom_id r.inv_hom_id

/-- The first component of an invertible pair. -/
abbrev leftIso {X Y : ArrowPair C} {f g : X ⟶ Y} (e : f ≅ g) : Hom.left f ≅ Hom.left g :=
  ⟨Hom₂.left e.hom, Hom₂.left e.inv, congrArg Hom₂.left e.hom_inv_id,
    congrArg Hom₂.left e.inv_hom_id⟩

/-- The second component of an invertible pair. -/
abbrev rightIso {X Y : ArrowPair C} {f g : X ⟶ Y} (e : f ≅ g) : Hom.right f ≅ Hom.right g :=
  ⟨Hom₂.right e.hom, Hom₂.right e.inv, congrArg Hom₂.right e.hom_inv_id,
    congrArg Hom₂.right e.inv_hom_id⟩

/-- The bicategory of 1-morphisms, squares and pairs of 2-cells. -/
instance bicategory : Bicategory.{w, max v w} (ArrowPair C) where
  whiskerLeft f _ _ η := Hom₂.mk ((Hom.left f) ◁ (Hom₂.left η)) ((Hom.right f) ◁ (Hom₂.right η))
  whiskerRight η h := Hom₂.mk ((Hom₂.left η) ▷ (Hom.left h)) ((Hom₂.right η) ▷ (Hom.right h))
  associator f g h := isoMk (α_ (Hom.left f) (Hom.left g) (Hom.left h))
    (α_ (Hom.right f) (Hom.right g) (Hom.right h))
  leftUnitor f := isoMk (λ_ (Hom.left f)) (λ_ (Hom.right f))
  rightUnitor f := isoMk (ρ_ (Hom.left f)) (ρ_ (Hom.right f))
  whiskerLeft_id _ _ := Hom₂.ext (whiskerLeft_id _ _) (whiskerLeft_id _ _)
  whiskerLeft_comp _ _ _ _ _ _ := Hom₂.ext (whiskerLeft_comp _ _ _) (whiskerLeft_comp _ _ _)
  id_whiskerLeft _ := Hom₂.ext (id_whiskerLeft _) (id_whiskerLeft _)
  comp_whiskerLeft _ _ _ _ _ := Hom₂.ext (comp_whiskerLeft _ _ _) (comp_whiskerLeft _ _ _)
  id_whiskerRight _ _ := Hom₂.ext (id_whiskerRight _ _) (id_whiskerRight _ _)
  comp_whiskerRight _ _ _ := Hom₂.ext (comp_whiskerRight _ _ _) (comp_whiskerRight _ _ _)
  whiskerRight_id _ := Hom₂.ext (whiskerRight_id _) (whiskerRight_id _)
  whiskerRight_comp _ _ _ := Hom₂.ext (whiskerRight_comp _ _ _) (whiskerRight_comp _ _ _)
  whisker_assoc _ _ _ _ _ := Hom₂.ext (whisker_assoc _ _ _) (whisker_assoc _ _ _)
  whisker_exchange _ _ := Hom₂.ext (whisker_exchange _ _) (whisker_exchange _ _)
  pentagon _ _ _ _ := Hom₂.ext (pentagon _ _ _ _) (pentagon _ _ _ _)
  triangle _ _ := Hom₂.ext (triangle _ _) (triangle _ _)

section

variable [SymmetricMonoidalBicategoryData C]

open SymmetricMonoidalBicategoryData

/-- The tensor product of 1-morphisms, squares and pairs. -/
abbrev tensorPseudofunctor : Pseudofunctor (ArrowPair C × ArrowPair C) (ArrowPair C) where
  obj X := ⟨tensorObj X.1.left X.2.left, tensorObj X.1.right X.2.right, tensorHom X.1.hom X.2.hom⟩
  map f := Hom.mk (tensorHom (Hom.left f.1) (Hom.left f.2))
    (tensorHom (Hom.right f.1) (Hom.right f.2))
    (BicatSquare.tensor (Hom.square f.1) (Hom.square f.2))
  map₂ η := Hom₂.mk (tensorHom₂ (Hom₂.left η.1) (Hom₂.left η.2))
    (tensorHom₂ (Hom₂.right η.1) (Hom₂.right η.2))
  map₂_id _ := Hom₂.ext (tensor.map₂_id _) (tensor.map₂_id _)
  map₂_comp {_ _ f g h} η θ := Hom₂.ext
    (tensor.map₂_comp (f := Hom.left f.1 ×ₘ Hom.left f.2) (g := Hom.left g.1 ×ₘ Hom.left g.2)
      (h := Hom.left h.1 ×ₘ Hom.left h.2) (Hom₂.left η.1, Hom₂.left η.2)
      (Hom₂.left θ.1, Hom₂.left θ.2))
    (tensor.map₂_comp (f := Hom.right f.1 ×ₘ Hom.right f.2) (g := Hom.right g.1 ×ₘ Hom.right g.2)
      (h := Hom.right h.1 ×ₘ Hom.right h.2) (Hom₂.right η.1, Hom₂.right η.2)
      (Hom₂.right θ.1, Hom₂.right θ.2))
  mapId X := isoMk (tensorId X.1.left X.2.left) (tensorId X.1.right X.2.right)
  mapComp f g := isoMk
    (tensor.mapComp (Hom.left f.1 ×ₘ Hom.left f.2) (Hom.left g.1 ×ₘ Hom.left g.2))
    (tensor.mapComp (Hom.right f.1 ×ₘ Hom.right f.2) (Hom.right g.1 ×ₘ Hom.right g.2))
  map₂_whisker_left {_ _ _} f {g h} η := Hom₂.ext
    (tensor.map₂_whisker_left (Hom.left f.1 ×ₘ Hom.left f.2) (g := Hom.left g.1 ×ₘ Hom.left g.2)
      (h := Hom.left h.1 ×ₘ Hom.left h.2) (Hom₂.left η.1, Hom₂.left η.2))
    (tensor.map₂_whisker_left (Hom.right f.1 ×ₘ Hom.right f.2)
      (g := Hom.right g.1 ×ₘ Hom.right g.2)
      (h := Hom.right h.1 ×ₘ Hom.right h.2) (Hom₂.right η.1, Hom₂.right η.2))
  map₂_whisker_right {_ _ _ f g} η h := Hom₂.ext
    (tensor.map₂_whisker_right (f := Hom.left f.1 ×ₘ Hom.left f.2)
      (g := Hom.left g.1 ×ₘ Hom.left g.2)
      (Hom₂.left η.1, Hom₂.left η.2) (Hom.left h.1 ×ₘ Hom.left h.2))
    (tensor.map₂_whisker_right (f := Hom.right f.1 ×ₘ Hom.right f.2)
      (g := Hom.right g.1 ×ₘ Hom.right g.2)
      (Hom₂.right η.1, Hom₂.right η.2) (Hom.right h.1 ×ₘ Hom.right h.2))
  map₂_associator f g h := Hom₂.ext
    (tensor.map₂_associator (Hom.left f.1 ×ₘ Hom.left f.2) (Hom.left g.1 ×ₘ Hom.left g.2)
      (Hom.left h.1 ×ₘ Hom.left h.2))
    (tensor.map₂_associator (Hom.right f.1 ×ₘ Hom.right f.2) (Hom.right g.1 ×ₘ Hom.right g.2)
      (Hom.right h.1 ×ₘ Hom.right h.2))
  map₂_left_unitor f := Hom₂.ext (tensor.map₂_left_unitor ((Hom.left f.1) ×ₘ (Hom.left f.2)))
    (tensor.map₂_left_unitor ((Hom.right f.1) ×ₘ (Hom.right f.2)))
  map₂_right_unitor f := Hom₂.ext (tensor.map₂_right_unitor ((Hom.left f.1) ×ₘ (Hom.left f.2)))
    (tensor.map₂_right_unitor ((Hom.right f.1) ×ₘ (Hom.right f.2)))

/-- The componentwise symmetric monoidal data. -/
@[reducible]
instance data : SymmetricMonoidalBicategoryData (ArrowPair C) where
  unit := ⟨unit, unit, 𝟙 unit⟩
  tensor := tensorPseudofunctor
  associator X Y Z :=
    { hom := ⟨(SymmetricMonoidalBicategoryData.associator X.left Y.left Z.left).hom,
        (SymmetricMonoidalBicategoryData.associator X.right Y.right Z.right).hom,
        associatorNat X.hom Y.hom Z.hom⟩
      inv := ⟨(SymmetricMonoidalBicategoryData.associator X.left Y.left Z.left).inv,
        (SymmetricMonoidalBicategoryData.associator X.right Y.right Z.right).inv,
        (associatorNat X.hom Y.hom Z.hom).mate⟩
      unit := isoMk (SymmetricMonoidalBicategoryData.associator X.left Y.left Z.left).unit
        (SymmetricMonoidalBicategoryData.associator X.right Y.right Z.right).unit
      counit := isoMk (SymmetricMonoidalBicategoryData.associator X.left Y.left Z.left).counit
        (SymmetricMonoidalBicategoryData.associator X.right Y.right Z.right).counit
      left_triangle := Iso.ext (Hom₂.ext
        (SymmetricMonoidalBicategoryData.associator X.left Y.left Z.left).left_triangle_hom
        (SymmetricMonoidalBicategoryData.associator X.right Y.right Z.right).left_triangle_hom) }
  associatorNat f g h := isoMk (associatorNat (Hom.left f) (Hom.left g) (Hom.left h))
    (associatorNat (Hom.right f) (Hom.right g) (Hom.right h))
  leftUnitor X :=
    { hom := ⟨(SymmetricMonoidalBicategoryData.leftUnitor X.left).hom,
        (SymmetricMonoidalBicategoryData.leftUnitor X.right).hom, leftUnitorNat X.hom⟩
      inv := ⟨(SymmetricMonoidalBicategoryData.leftUnitor X.left).inv,
        (SymmetricMonoidalBicategoryData.leftUnitor X.right).inv,
        (leftUnitorNat X.hom).mate⟩
      unit := isoMk (SymmetricMonoidalBicategoryData.leftUnitor X.left).unit
        (SymmetricMonoidalBicategoryData.leftUnitor X.right).unit
      counit := isoMk (SymmetricMonoidalBicategoryData.leftUnitor X.left).counit
        (SymmetricMonoidalBicategoryData.leftUnitor X.right).counit
      left_triangle := Iso.ext (Hom₂.ext
        (SymmetricMonoidalBicategoryData.leftUnitor X.left).left_triangle_hom
        (SymmetricMonoidalBicategoryData.leftUnitor X.right).left_triangle_hom) }
  leftUnitorNat f := isoMk (leftUnitorNat (Hom.left f)) (leftUnitorNat (Hom.right f))
  rightUnitor X :=
    { hom := ⟨(SymmetricMonoidalBicategoryData.rightUnitor X.left).hom,
        (SymmetricMonoidalBicategoryData.rightUnitor X.right).hom, rightUnitorNat X.hom⟩
      inv := ⟨(SymmetricMonoidalBicategoryData.rightUnitor X.left).inv,
        (SymmetricMonoidalBicategoryData.rightUnitor X.right).inv,
        (rightUnitorNat X.hom).mate⟩
      unit := isoMk (SymmetricMonoidalBicategoryData.rightUnitor X.left).unit
        (SymmetricMonoidalBicategoryData.rightUnitor X.right).unit
      counit := isoMk (SymmetricMonoidalBicategoryData.rightUnitor X.left).counit
        (SymmetricMonoidalBicategoryData.rightUnitor X.right).counit
      left_triangle := Iso.ext (Hom₂.ext
        (SymmetricMonoidalBicategoryData.rightUnitor X.left).left_triangle_hom
        (SymmetricMonoidalBicategoryData.rightUnitor X.right).left_triangle_hom) }
  rightUnitorNat f := isoMk (rightUnitorNat (Hom.left f)) (rightUnitorNat (Hom.right f))
  braiding X Y := ⟨braiding X.left Y.left, braiding X.right Y.right, braidingNat X.hom Y.hom⟩
  braidingNat f g := isoMk (braidingNat (Hom.left f) (Hom.left g))
    (braidingNat (Hom.right f) (Hom.right g))
  pentagonator X Y Z W := isoMk (pentagonator X.left Y.left Z.left W.left)
    (pentagonator X.right Y.right Z.right W.right)
  middleUnit X Y := isoMk (middleUnit X.left Y.left) (middleUnit X.right Y.right)
  leftUnit X Y := isoMk (leftUnit X.left Y.left) (leftUnit X.right Y.right)
  rightUnit X Y := isoMk (rightUnit X.left Y.left) (rightUnit X.right Y.right)
  hexagonatorForward X Y Z := isoMk (hexagonatorForward X.left Y.left Z.left)
    (hexagonatorForward X.right Y.right Z.right)
  hexagonatorReverse X Y Z := isoMk (hexagonatorReverse X.left Y.left Z.left)
    (hexagonatorReverse X.right Y.right Z.right)
  syllepsis X Y := isoMk (syllepsis X.left Y.left) (syllepsis X.right Y.right)

end

/-- A pair is compatible when it commutes with the two squares. The closure properties are
instances, so that compatibility of a pasting of compatible cells is found by instance search. -/
class IsCompatiblePair {X Y : ArrowPair C} {f g : X ⟶ Y} (η : f ⟶ g) : Prop where
  /-- The two pastings with the squares agree. -/
  commutes : X.hom ◁ Hom₂.right η ≫ (Hom.square g).hom =
    (Hom.square f).hom ≫ Hom₂.left η ▷ Y.hom

variable {X Y Z W : ArrowPair C} {f g h : X ⟶ Y}

/-- Compatibility of a pair is naturality of the transposed squares. -/
theorem isCompatiblePair_iff (η : f ⟶ g) :
    IsCompatiblePair η ↔ BicatSquare.IsNatural (u := X.hom) (v := Y.hom) (Hom.square f).symm
      (Hom.square g).symm (Hom₂.left η) (Hom₂.right η) :=
  ⟨fun h => BicatSquare.isNatural_symm_iff.2 h.commutes,
    fun h => ⟨BicatSquare.isNatural_symm_iff.1 h⟩⟩

namespace IsCompatiblePair

/-- Compatible pairs compose. -/
instance comp (η : f ⟶ g) (θ : g ⟶ h) [hη : IsCompatiblePair η] [hθ : IsCompatiblePair θ] :
    IsCompatiblePair (η ≫ θ) :=
  (isCompatiblePair_iff _).2 (((isCompatiblePair_iff _).1 hη).trans ((isCompatiblePair_iff _).1 hθ))

/-- An identity pair is compatible. -/
instance id (f : X ⟶ Y) : IsCompatiblePair (𝟙 f) :=
  (isCompatiblePair_iff _).2 (BicatSquare.isNatural_refl (Hom.square f).symm)

/-- The inverse of a compatible invertible pair is compatible. -/
instance inv (e : f ≅ g) [he : IsCompatiblePair e.hom] : IsCompatiblePair e.inv := by
  exact (isCompatiblePair_iff _).2 (BicatSquare.IsNatural.inv_cells (p := leftIso e)
    (q := rightIso e) ((isCompatiblePair_iff _).1 he))

/-- An identity isomorphism is compatible. -/
instance refl (f : X ⟶ Y) : IsCompatiblePair (Iso.refl f).hom :=
  IsCompatiblePair.id f

/-- A composite of compatible isomorphisms is compatible. -/
instance trans (e : f ≅ g) (e' : g ≅ h) [IsCompatiblePair e.hom] [IsCompatiblePair e'.hom] :
    IsCompatiblePair (e ≪≫ e').hom :=
  IsCompatiblePair.comp e.hom e'.hom

/-- The reverse of a compatible isomorphism is compatible. -/
instance symm (e : f ≅ g) [IsCompatiblePair e.hom] : IsCompatiblePair e.symm.hom :=
  IsCompatiblePair.inv e

/-- An invertible compatible first factor cancels. -/
theorem comp_left_iff (η : f ⟶ g) (θ : g ⟶ h) [IsIso η] [hη : IsCompatiblePair η] :
    IsCompatiblePair (η ≫ θ) ↔ IsCompatiblePair θ := by
  refine ⟨fun hθ => ?_, fun hθ => inferInstance⟩
  have : IsCompatiblePair (asIso η).hom := hη
  have h' : IsCompatiblePair ((asIso η).inv ≫ η ≫ θ) := IsCompatiblePair.comp _ _
  simpa using h'

/-- An invertible compatible second factor cancels. -/
theorem comp_right_iff (η : f ⟶ g) (θ : g ⟶ h) [IsIso θ] [hθ : IsCompatiblePair θ] :
    IsCompatiblePair (η ≫ θ) ↔ IsCompatiblePair η := by
  refine ⟨fun hη => ?_, fun hη => inferInstance⟩
  have : IsCompatiblePair (asIso θ).hom := hθ
  have h' : IsCompatiblePair ((η ≫ θ) ≫ (asIso θ).inv) := IsCompatiblePair.comp _ _
  simpa using h'

/-- Whiskering on the left preserves compatibility. -/
instance whiskerLeft (k : W ⟶ X) (η : f ⟶ g) [hη : IsCompatiblePair η] :
    IsCompatiblePair (k ◁ η) := by
  rw [isCompatiblePair_iff] at hη ⊢
  have h := (BicatSquare.isNatural_refl (Hom.square k).symm).comp hη
  simp only [id_whiskerRight, Category.id_comp] at h
  rw [show (Hom.square (k ≫ f)).symm = _ from BicatSquare.paste_symm (Hom.square k) (Hom.square f),
    show (Hom.square (k ≫ g)).symm = _ from BicatSquare.paste_symm (Hom.square k) (Hom.square g)]
  exact h

/-- Whiskering on the right preserves compatibility. -/
instance whiskerRight (η : f ⟶ g) (k : Y ⟶ Z) [hη : IsCompatiblePair η] :
    IsCompatiblePair (η ▷ k) := by
  rw [isCompatiblePair_iff] at hη ⊢
  have h := hη.comp (BicatSquare.isNatural_refl (Hom.square k).symm)
  simp only [Bicategory.whiskerLeft_id, Category.comp_id] at h
  rw [show (Hom.square (f ≫ k)).symm = _ from BicatSquare.paste_symm (Hom.square f) (Hom.square k),
    show (Hom.square (g ≫ k)).symm = _ from BicatSquare.paste_symm (Hom.square g) (Hom.square k)]
  exact h

/-- Whiskering a compatible isomorphism on the left preserves compatibility. -/
instance whiskerLeft_iso (k : W ⟶ X) (e : f ≅ g) [IsCompatiblePair e.hom] :
    IsCompatiblePair (whiskerLeftIso k e).hom :=
  IsCompatiblePair.whiskerLeft k e.hom

/-- Whiskering a compatible isomorphism on the right preserves compatibility. -/
instance whiskerRight_iso (e : f ≅ g) (k : Y ⟶ Z) [IsCompatiblePair e.hom] :
    IsCompatiblePair (whiskerRightIso e k).hom :=
  IsCompatiblePair.whiskerRight e.hom k

/-- Whiskering on the left by a square with an inverse reflects compatibility. -/
theorem of_whiskerLeft {k : W ⟶ X} {η : f ⟶ g} {k₀ : X ⟶ W} (i : k₀ ≫ k ≅ 𝟙 X)
    (hη : IsCompatiblePair (k ◁ η)) : IsCompatiblePair η := by
  rw [isCompatiblePair_iff] at hη ⊢
  rw [show (Hom.square (k ≫ f)).symm = _ from BicatSquare.paste_symm (Hom.square k) (Hom.square f),
    show (Hom.square (k ≫ g)).symm = _ from
      BicatSquare.paste_symm (Hom.square k) (Hom.square g)] at hη
  exact hη.of_comp_left (leftIso i)

/-- Whiskering on the right by a square with an inverse reflects compatibility. -/
theorem of_whiskerRight {η : f ⟶ g} {k : Y ⟶ Z} {k₀ : Z ⟶ Y} (i : k ≫ k₀ ≅ 𝟙 Y)
    (hη : IsCompatiblePair (η ▷ k)) : IsCompatiblePair η := by
  rw [isCompatiblePair_iff] at hη ⊢
  rw [show (Hom.square (f ≫ k)).symm = _ from BicatSquare.paste_symm (Hom.square f) (Hom.square k),
    show (Hom.square (g ≫ k)).symm = _ from
      BicatSquare.paste_symm (Hom.square g) (Hom.square k)] at hη
  exact hη.of_comp_right (rightIso i)

/-- The associator of composition is compatible. -/
instance associator (f : W ⟶ X) (g : X ⟶ Y) (k : Y ⟶ Z) : IsCompatiblePair (α_ f g k).hom :=
  ⟨BicatSquare.isCompatible_paste_assoc (Hom.square f) (Hom.square g) (Hom.square k)⟩

/-- The left unitor of composition is compatible. -/
instance leftUnitor (f : X ⟶ Y) : IsCompatiblePair (λ_ f).hom :=
  ⟨BicatSquare.isCompatible_id_paste (Hom.square f)⟩

/-- The right unitor of composition is compatible. -/
instance rightUnitor (f : X ⟶ Y) : IsCompatiblePair (ρ_ f).hom :=
  ⟨BicatSquare.isCompatible_paste_id (Hom.square f)⟩

end IsCompatiblePair

section

variable [SymmetricMonoidalBicategory C] {X' Y' Z' W' : ArrowPair C}

open SymmetricMonoidalBicategoryData

/-- Tensor products of compatible pairs are compatible. -/
instance IsCompatiblePair.tensor₂ {f' g' : X' ⟶ Y'} (η : f ⟶ g) (θ : f' ⟶ g')
    [hη : IsCompatiblePair η] [hθ : IsCompatiblePair θ] :
    IsCompatiblePair (tensorHom₂ η θ) := by
  rw [isCompatiblePair_iff] at hη hθ ⊢
  have h := hη.tensor hθ
  rw [← BicatSquare.tensor_symm, ← BicatSquare.tensor_symm] at h
  exact h

/-- Tensor products of compatible isomorphisms are compatible. -/
instance IsCompatiblePair.tensor_iso {f' g' : X' ⟶ Y'} (e : f ≅ g) (e' : f' ≅ g')
    [IsCompatiblePair e.hom] [IsCompatiblePair e'.hom] :
    IsCompatiblePair (tensorIso e e').hom :=
  IsCompatiblePair.tensor₂ e.hom e'.hom

/-- A tensor product of invertible 2-cells is invertible. -/
instance isIso_tensorHom₂ {B : Type*} [Bicategory B] [SymmetricMonoidalBicategoryData B]
    {a a' b b' : B} {p p' : a ⟶ a'} {q q' : b ⟶ b'} (η : p ⟶ p') (θ : q ⟶ q') [IsIso η]
    [IsIso θ] : IsIso (tensorHom₂ η θ) :=
  (tensorIso (asIso η) (asIso θ)).isIso_hom

/-- The comparison of tensor products of identities is compatible. -/
instance IsCompatiblePair.tensor_id (X X' : ArrowPair C) :
    IsCompatiblePair (tensorId X X').hom :=
  ⟨BicatSquare.isCompatible_tensor_id X.hom X'.hom⟩

/-- The tensorator is compatible. -/
instance IsCompatiblePair.tensor_mapComp (f : X ⟶ Y) (f' : X' ⟶ Y') (g : Y ⟶ Z) (g' : Y' ⟶ Z') :
    IsCompatiblePair (tensor.mapComp (f ×ₘ f') (g ×ₘ g')).hom :=
  ⟨BicatSquare.isCompatible_tensor_paste (Hom.square f) (Hom.square g) (Hom.square f')
    (Hom.square g')⟩

/-- The 2-cell of a tensor product of squares with another square, on the left. -/
theorem tensor_tensor_left_hom {a a' b b' c c' d d' x x' y y' : C} {u : a ⟶ b} {v : a' ⟶ b'}
    {p : a ⟶ a'} {q : b ⟶ b'} {u' : c ⟶ d} {v' : c' ⟶ d'} {p' : c ⟶ c'} {q' : d ⟶ d'}
    {u'' : x ⟶ y} {v'' : x' ⟶ y'} {p'' : x ⟶ x'} {q'' : y ⟶ y'} (s : BicatSquare u v p q)
    (t : BicatSquare u' v' p' q') (r : BicatSquare u'' v'' p'' q'') :
    (BicatSquare.tensor (BicatSquare.tensor s t) r).hom =
      (tensorComp (tensorHom p p') p'' (tensorHom v v') v'' ≪≫
          tensorIso (tensorComp p p' v v') (Iso.refl _)).hom ≫
        tensorHom₂ (tensorHom₂ s.hom t.hom) r.hom ≫
        (tensorComp (tensorHom u u') u'' (tensorHom q q') q'' ≪≫
          tensorIso (tensorComp u u' q q') (Iso.refl _)).inv := by
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Category.assoc]
  change _ ≫ tensor.map₂ _ ≫ _ = _ ≫ tensor.map₂ _ ≫ tensor.map₂ _ ≫ tensor.map₂ _ ≫ _
  congr 1
  rw [← tensor.map₂_comp_assoc, ← tensor.map₂_comp_assoc]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- The 2-cell of a square tensored with a tensor product of squares. -/
theorem tensor_tensor_right_hom {a a' b b' c c' d d' x x' y y' : C} {u : a ⟶ b} {v : a' ⟶ b'}
    {p : a ⟶ a'} {q : b ⟶ b'} {u' : c ⟶ d} {v' : c' ⟶ d'} {p' : c ⟶ c'} {q' : d ⟶ d'}
    {u'' : x ⟶ y} {v'' : x' ⟶ y'} {p'' : x ⟶ x'} {q'' : y ⟶ y'} (s : BicatSquare u v p q)
    (t : BicatSquare u' v' p' q') (r : BicatSquare u'' v'' p'' q'') :
    (BicatSquare.tensor s (BicatSquare.tensor t r)).hom =
      (tensorComp p (tensorHom p' p'') v (tensorHom v' v'') ≪≫
          tensorIso (Iso.refl _) (tensorComp p' p'' v' v'')).hom ≫
        tensorHom₂ s.hom (tensorHom₂ t.hom r.hom) ≫
        (tensorComp u (tensorHom u' u'') q (tensorHom q' q'') ≪≫
          tensorIso (Iso.refl _) (tensorComp u' u'' q' q'')).inv := by
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Category.assoc]
  change _ ≫ tensor.map₂ _ ≫ _ = _ ≫ tensor.map₂ _ ≫ tensor.map₂ _ ≫ tensor.map₂ _ ≫ _
  congr 1
  rw [← tensor.map₂_comp_assoc, ← tensor.map₂_comp_assoc]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- The squares of the associator are compatible. -/
instance IsCompatiblePair.associator_nat {X'' Y'' : ArrowPair C} (f : X ⟶ Y) (f' : X' ⟶ Y')
    (f'' : X'' ⟶ Y'') : IsCompatiblePair (associatorNat f f' f'').hom := by
  have h : BicatSquare.IsNatural _ _ _ _ :=
    SymmetricMonoidalBicategory.isTransformation.associatorNat_natural (Hom.square f).hom
      (Hom.square f').hom (Hom.square f'').hom
  rw [SymmetricMonoidalBicategory.isTransformation.associatorNat_comp',
    SymmetricMonoidalBicategory.isTransformation.associatorNat_comp'] at h
  have h' := h.of_changeSides
  refine ⟨BicatSquare.IsNatural.isCompatible_paste
    (T := BicatSquare.tensor (BicatSquare.tensor (Hom.square f) (Hom.square f')) (Hom.square f''))
    (T' := BicatSquare.tensor (Hom.square f) (BicatSquare.tensor (Hom.square f') (Hom.square f'')))
    ?_⟩
  rw [tensor_tensor_left_hom, tensor_tensor_right_hom]
  exact h'

/-- The squares of the left unitor are compatible. -/
instance IsCompatiblePair.leftUnitor_nat (f : X ⟶ Y) :
    IsCompatiblePair (leftUnitorNat f).hom := by
  have h : BicatSquare.IsNatural _ _ _ _ :=
    SymmetricMonoidalBicategory.isTransformation.leftUnitorNat_natural (Hom.square f).hom
  rw [SymmetricMonoidalBicategory.isTransformation.leftUnitorNat_comp',
    SymmetricMonoidalBicategory.isTransformation.leftUnitorNat_comp'] at h
  have h' := h.of_changeSides
  refine ⟨BicatSquare.IsNatural.isCompatible_paste
    (T := BicatSquare.tensor (BicatSquare.id (𝟙 (unit : C))) (Hom.square f))
    (T' := Hom.square f) ?_⟩
  simp only [Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id] at h'
  have e : (BicatSquare.tensor (BicatSquare.id (𝟙 (unit : C))) (Hom.square f)).hom =
      (compTensorLeft unit X.hom (Hom.right f)).hom ≫
        tensorHom₂ (𝟙 (𝟙 unit)) (Hom.square f).hom ≫
        (compTensorLeft unit (Hom.left f) Y.hom).inv := by
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Category.assoc]
    change _ ≫ tensor.map₂ _ ≫ _ = _ ≫ tensor.map₂ _ ≫ tensor.map₂ _ ≫ tensor.map₂ _ ≫ _
    congr 1
    rw [← tensor.map₂_comp_assoc, ← tensor.map₂_comp_assoc]
    congr 2
    exact Prod.ext (by simp [unitors_equal]) (by simp)
  rw [e]
  exact h'

/-- The squares of the right unitor are compatible. -/
instance IsCompatiblePair.rightUnitor_nat (f : X ⟶ Y) :
    IsCompatiblePair (rightUnitorNat f).hom := by
  have h : BicatSquare.IsNatural _ _ _ _ :=
    SymmetricMonoidalBicategory.isTransformation.rightUnitorNat_natural (Hom.square f).hom
  rw [SymmetricMonoidalBicategory.isTransformation.rightUnitorNat_comp',
    SymmetricMonoidalBicategory.isTransformation.rightUnitorNat_comp'] at h
  have h' := h.of_changeSides
  refine ⟨BicatSquare.IsNatural.isCompatible_paste
    (T := Hom.square f)
    (T' := BicatSquare.tensor (Hom.square f) (BicatSquare.id (𝟙 (unit : C)))) ?_⟩
  simp only [Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id] at h'
  have e : (BicatSquare.tensor (Hom.square f) (BicatSquare.id (𝟙 (unit : C)))).hom =
      (compTensorRight X.hom (Hom.right f) unit).hom ≫
        tensorHom₂ (Hom.square f).hom (𝟙 (𝟙 unit)) ≫
        (compTensorRight (Hom.left f) Y.hom unit).inv := by
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Category.assoc]
    change _ ≫ tensor.map₂ _ ≫ _ = _ ≫ tensor.map₂ _ ≫ tensor.map₂ _ ≫ tensor.map₂ _ ≫ _
    congr 1
    rw [← tensor.map₂_comp_assoc, ← tensor.map₂_comp_assoc]
    congr 2
    exact Prod.ext (by simp) (by simp [unitors_equal])
  rw [e]
  exact h'

/-- The squares of the braiding are compatible. -/
instance IsCompatiblePair.braiding_nat (f : X ⟶ Y) (f' : X' ⟶ Y') :
    IsCompatiblePair (braidingNat f f').hom := by
  have h : BicatSquare.IsNatural _ _ _ _ :=
    SymmetricMonoidalBicategory.isTransformation.braidingNat_natural (Hom.square f).hom
      (Hom.square f').hom
  rw [SymmetricMonoidalBicategory.isTransformation.braidingNat_comp',
    SymmetricMonoidalBicategory.isTransformation.braidingNat_comp'] at h
  exact ⟨BicatSquare.IsNatural.isCompatible_paste
    (T := BicatSquare.tensor (Hom.square f) (Hom.square f'))
    (T' := BicatSquare.tensor (Hom.square f') (Hom.square f)) h.of_changeSides⟩

/-- The pentagonator is compatible. -/
instance IsCompatiblePair.pentagonator_cell (X Y Z W : ArrowPair C) :
    IsCompatiblePair (pentagonator X Y Z W).hom :=
  ⟨SymmetricMonoidalBicategory.isModification.pentagonator_natural X.hom Y.hom Z.hom W.hom⟩

/-- The middle unit cell is compatible. -/
instance IsCompatiblePair.middleUnit_cell (X Y : ArrowPair C) :
    IsCompatiblePair (middleUnit X Y).hom :=
  ⟨SymmetricMonoidalBicategory.isModification.middleUnit_natural X.hom Y.hom⟩

/-- The hexagonator `R` is compatible. -/
instance IsCompatiblePair.hexagonatorForward_cell (X Y Z : ArrowPair C) :
    IsCompatiblePair (hexagonatorForward X Y Z).hom :=
  ⟨SymmetricMonoidalBicategory.isModification.hexagonatorForward_natural X.hom Y.hom Z.hom⟩

/-- The syllepsis is compatible. -/
instance IsCompatiblePair.syllepsis_cell (X Y : ArrowPair C) :
    IsCompatiblePair (syllepsis X Y).hom :=
  ⟨SymmetricMonoidalBicategory.isModification.syllepsis_natural X.hom Y.hom⟩

end

end ArrowPair

end Canon
