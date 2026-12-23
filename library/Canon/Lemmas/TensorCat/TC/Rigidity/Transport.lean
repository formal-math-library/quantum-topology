/-
Equivalences between categories of 1-morphisms that preserve some composites form a pseudofunctor.
-/
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Coherence from an object that detects cells

Let `B` and `H` be bicategories, `o` a map from the objects of `B` to those of `H`, and suppose
given equivalences from the categories of 1-morphisms of `B` to those of `H`.  Such equivalences
need not be part of a pseudofunctor, even if they preserve composites up to isomorphism: nothing
says that these isomorphisms are compatible with the associators.

They can be chosen so if `B` has an object `t` that *detects cells*: for all 1-morphisms `f` and `g`
from `a` to `b`, the cells from `f` to `g` are the natural transformations from `n ↦ n ≫ f` to
`n ↦ n ≫ g`, where `n` runs through the category of 1-morphisms from `t` to `a`.  Then it is enough
to know, for every `f`, the comparison of the composites `n ≫ f` with such an `n`, naturally in `n`
and in `f`: all other comparisons are defined by composing with the 1-morphisms `n`, and the laws of
a pseudofunctor are checked in the same way.

## Main definitions

* `TensorCat.LabelTransport.DetectsCells t`: the object `t` detects cells.
* `TensorCat.LabelTransport.HomComparison t o`: equivalences between the categories of 1-morphisms,
  with natural comparisons of the composites whose first 1-morphism starts at `t`.
* `TensorCat.LabelTransport.HomComparison.pseudofunctor`: if `t` detects cells, the equivalences are
  part of a pseudofunctor.
-/

open CategoryTheory Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace TensorCat.LabelTransport

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {H : Type u₂} [Bicategory.{w₂, v₂} H]

/-- An object `t` of a bicategory *detects cells* if the cells between two 1-morphisms `f` and `g`
are the natural transformations between the functors that compose the 1-morphisms out of `t` with
`f` and with `g`. -/
structure DetectsCells (t : B) : Prop where
  full (a b : B) : (postcomposing t a b).Full
  faithful (a b : B) : (postcomposing t a b).Faithful

/-- Equivalences from the categories of 1-morphisms of a bicategory to those of another one, with
natural comparisons of the composites whose first 1-morphism starts at the object `t`. -/
structure HomComparison (t : B) (o : B → H) where
  /-- The functors. -/
  functor (a b : B) : (a ⟶ b) ⥤ (o a ⟶ o b)
  isEquivalence (a b : B) : (functor a b).IsEquivalence
  /-- Composites go to composites. -/
  comp {a b : B} (n : t ⟶ a) (f : a ⟶ b) :
    (functor t a).obj n ≫ (functor a b).obj f ≅ (functor t b).obj (n ≫ f)
  comp_naturality_left {a b : B} {n n' : t ⟶ a} (φ : n ⟶ n') (f : a ⟶ b) :
    (functor t a).map φ ▷ (functor a b).obj f ≫ (comp n' f).hom =
      (comp n f).hom ≫ (functor t b).map (φ ▷ f)
  comp_naturality_right {a b : B} (n : t ⟶ a) {f f' : a ⟶ b} (η : f ⟶ f') :
    (functor t a).obj n ◁ (functor a b).map η ≫ (comp n f').hom =
      (comp n f).hom ≫ (functor t b).map (n ◁ η)

namespace HomComparison

variable {t : B} {o : B → H} (F : HomComparison t o)

attribute [local instance] isEquivalence

attribute [reassoc] comp_naturality_left comp_naturality_right

/-- The image of a 1-morphism. -/
abbrev img {a b : B} (f : a ⟶ b) : o a ⟶ o b :=
  (F.functor a b).obj f

/-- The image of a cell. -/
abbrev img₂ {a b : B} {f g : a ⟶ b} (η : f ⟶ g) : F.img f ⟶ F.img g :=
  (F.functor a b).map η

/-- Cells agree when their composites with the images of the 1-morphisms out of `t` agree. -/
theorem hom_ext (ht : DetectsCells t) {a b : B} {p q : o a ⟶ o b} {x y : p ⟶ q}
    (h : ∀ n : t ⟶ a, F.img n ◁ x = F.img n ◁ y) : x = y := by
  have := ht.faithful a b
  let e := (F.functor a b).objObjPreimageIso p
  let e' := (F.functor a b).objObjPreimageIso q
  have key : (F.functor a b).preimage (e.hom ≫ x ≫ e'.inv) =
      (F.functor a b).preimage (e.hom ≫ y ≫ e'.inv) := by
    refine (postcomposing t a b).map_injective (NatTrans.ext (funext fun n => ?_))
    refine (F.functor t b).map_injective ((cancel_epi (F.comp n _).hom).1 ?_)
    refine (F.comp_naturality_right n _).symm.trans (Eq.trans ?_ (F.comp_naturality_right n _))
    simp [h n]
  simpa using congrArg (F.functor a b).map key

/-- Natural cells between composites with the images of the 1-morphisms out of `t` come from a
cell. -/
theorem exists_whiskerLeft_eq (ht : DetectsCells t) {a b : B} {p q : o a ⟶ o b}
    (ψ : ∀ n : t ⟶ a, F.img n ≫ p ⟶ F.img n ≫ q)
    (hψ : ∀ {n n' : t ⟶ a} (φ : n ⟶ n'), F.img₂ φ ▷ p ≫ ψ n' = ψ n ≫ F.img₂ φ ▷ q) :
    ∃ x : p ⟶ q, ∀ n, F.img n ◁ x = ψ n := by
  have := ht.full a b
  let f := (F.functor a b).objPreimage p
  let g := (F.functor a b).objPreimage q
  let e : F.img f ≅ p := (F.functor a b).objObjPreimageIso p
  let e' : F.img g ≅ q := (F.functor a b).objObjPreimageIso q
  have hθ (n : t ⟶ a) : ∃ θ : n ≫ f ⟶ n ≫ g, F.img₂ θ =
      (F.comp n f).inv ≫ F.img n ◁ e.hom ≫ ψ n ≫ F.img n ◁ e'.inv ≫ (F.comp n g).hom :=
    (F.functor t b).map_surjective _
  choose θ hθ using hθ
  have hn {n n' : t ⟶ a} (φ : n ⟶ n') : φ ▷ f ≫ θ n' = θ n ≫ φ ▷ g := by
    refine (F.functor t b).map_injective ?_
    have h₁ : F.img₂ (φ ▷ f) ≫ (F.comp n' f).inv = (F.comp n f).inv ≫ F.img₂ φ ▷ F.img f := by
      rw [Iso.comp_inv_eq, Category.assoc, F.comp_naturality_left, Iso.inv_hom_id_assoc]
    rw [Functor.map_comp, Functor.map_comp]
    refine (congrArg (_ ≫ ·) (hθ n')).trans (Eq.trans ?_ (congrArg (· ≫ _) (hθ n)).symm)
    simp only [Category.assoc]
    rw [reassoc_of% h₁, ← F.comp_naturality_left, ← whisker_exchange_assoc, reassoc_of% (hψ φ),
      whisker_exchange_assoc]
  obtain ⟨y, hy⟩ := (postcomposing t a b).map_surjective
    ({ app := θ, naturality := fun _ _ φ => hn φ } :
      (postcomposing t a b).obj f ⟶ (postcomposing t a b).obj g)
  refine ⟨e.inv ≫ F.img₂ y ≫ e'.hom, fun n => ?_⟩
  have h₂ : F.img n ◁ F.img₂ y = F.img n ◁ e.hom ≫ ψ n ≫ F.img n ◁ e'.inv := by
    rw [← cancel_mono (F.comp n g).hom, F.comp_naturality_right,
      show n ◁ y = θ n from congrArg (fun α => NatTrans.app α n) hy]
    refine (congrArg (_ ≫ ·) (hθ n)).trans ?_
    simp
  rw [whiskerLeft_comp, whiskerLeft_comp, h₂]
  simp [← whiskerLeft_comp_assoc, ← whiskerLeft_comp]

/-- Natural invertible cells between composites with the images of the 1-morphisms out of `t` come
from an invertible cell. -/
theorem exists_iso (ht : DetectsCells t) {a b : B} {p q : o a ⟶ o b}
    (ψ : ∀ n : t ⟶ a, F.img n ≫ p ≅ F.img n ≫ q)
    (hψ : ∀ {n n' : t ⟶ a} (φ : n ⟶ n'), F.img₂ φ ▷ p ≫ (ψ n').hom = (ψ n).hom ≫ F.img₂ φ ▷ q) :
    ∃ x : p ≅ q, ∀ n, F.img n ◁ x.hom = (ψ n).hom := by
  obtain ⟨x, hx⟩ := F.exists_whiskerLeft_eq ht (fun n => (ψ n).hom) hψ
  obtain ⟨y, hy⟩ := F.exists_whiskerLeft_eq ht (fun n => (ψ n).inv) fun {n n'} φ => by
    rw [Iso.comp_inv_eq, Category.assoc, hψ φ, Iso.inv_hom_id_assoc]
  exact ⟨⟨x, y, F.hom_ext ht fun n => by simp [hx, hy], F.hom_ext ht fun n => by simp [hx, hy]⟩, hx⟩

/-- The inverse comparison of composites is natural in the first 1-morphism. -/
@[reassoc]
theorem comp_inv_naturality_left {a b : B} {n n' : t ⟶ a} (φ : n ⟶ n') (f : a ⟶ b) :
    F.img₂ (φ ▷ f) ≫ (F.comp n' f).inv = (F.comp n f).inv ≫ F.img₂ φ ▷ F.img f := by
  rw [Iso.comp_inv_eq, Category.assoc, F.comp_naturality_left, Iso.inv_hom_id_assoc]

/-- The inverse comparison of composites is natural in the second 1-morphism. -/
@[reassoc]
theorem comp_inv_naturality_right {a b : B} (n : t ⟶ a) {f f' : a ⟶ b} (η : f ⟶ f') :
    F.img₂ (n ◁ η) ≫ (F.comp n f').inv = (F.comp n f).inv ≫ F.img n ◁ F.img₂ η := by
  rw [Iso.comp_inv_eq, Category.assoc, F.comp_naturality_right, Iso.inv_hom_id_assoc]

variable (ht : DetectsCells t)

include ht in
/-- The comparison of a composite that is determined by composition with the 1-morphisms out of
`t`. -/
theorem exists_mapComp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    ∃ x : F.img (f ≫ g) ≅ F.img f ≫ F.img g, ∀ n : t ⟶ a, F.img n ◁ x.hom =
      (F.comp n (f ≫ g)).hom ≫ F.img₂ (α_ n f g).inv ≫ (F.comp (n ≫ f) g).inv ≫
        (F.comp n f).inv ▷ F.img g ≫ (α_ (F.img n) (F.img f) (F.img g)).hom := by
  refine F.exists_iso ht (fun n => F.comp n (f ≫ g) ≪≫ (F.functor t c).mapIso (α_ n f g).symm ≪≫
    (F.comp (n ≫ f) g).symm ≪≫ whiskerRightIso (F.comp n f).symm (F.img g) ≪≫
      α_ (F.img n) (F.img f) (F.img g)) fun {n n'} φ => ?_
  have h₃ : F.img₂ (φ ▷ (f ≫ g)) ≫ F.img₂ (α_ n' f g).inv =
      F.img₂ (α_ n f g).inv ≫ F.img₂ (φ ▷ f ▷ g) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    simp
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc]
  rw [F.comp_naturality_left_assoc, reassoc_of% h₃, F.comp_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc, F.comp_inv_naturality_left, comp_whiskerRight_assoc,
    associator_naturality_left]

include ht in
/-- The comparison of an identity that is determined by composition with the 1-morphisms out of
`t`. -/
theorem exists_mapId (a : B) :
    ∃ x : F.img (𝟙 a) ≅ 𝟙 (o a), ∀ n : t ⟶ a, F.img n ◁ x.hom =
      (F.comp n (𝟙 a)).hom ≫ F.img₂ (ρ_ n).hom ≫ (ρ_ (F.img n)).inv := by
  refine F.exists_iso ht (fun n => F.comp n (𝟙 a) ≪≫ (F.functor t a).mapIso (ρ_ n) ≪≫
    (ρ_ (F.img n)).symm) fun {n n'} φ => ?_
  have h₃ : F.img₂ (φ ▷ 𝟙 a) ≫ F.img₂ (ρ_ n').hom = F.img₂ (ρ_ n).hom ≫ F.img₂ φ := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    simp
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [F.comp_naturality_left_assoc, reassoc_of% h₃]
  simp

/-- The comparison of a composite. -/
noncomputable def mapComp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    F.img (f ≫ g) ≅ F.img f ≫ F.img g :=
  (F.exists_mapComp ht f g).choose

/-- The comparison of an identity. -/
noncomputable def mapId (a : B) : F.img (𝟙 a) ≅ 𝟙 (o a) :=
  (F.exists_mapId ht a).choose

/-- The comparison of a composite, composed with the image of a 1-morphism out of `t`. -/
@[reassoc]
theorem whiskerLeft_mapComp {a b c : B} (n : t ⟶ a) (f : a ⟶ b) (g : b ⟶ c) :
    F.img n ◁ (F.mapComp ht f g).hom =
      (F.comp n (f ≫ g)).hom ≫ F.img₂ (α_ n f g).inv ≫ (F.comp (n ≫ f) g).inv ≫
        (F.comp n f).inv ▷ F.img g ≫ (α_ (F.img n) (F.img f) (F.img g)).hom :=
  (F.exists_mapComp ht f g).choose_spec n

/-- The comparison of an identity, composed with the image of a 1-morphism out of `t`. -/
@[reassoc]
theorem whiskerLeft_mapId {a : B} (n : t ⟶ a) :
    F.img n ◁ (F.mapId ht a).hom =
      (F.comp n (𝟙 a)).hom ≫ F.img₂ (ρ_ n).hom ≫ (ρ_ (F.img n)).inv :=
  (F.exists_mapId ht a).choose_spec n

/-- The comparison of a composite is natural in the second 1-morphism. -/
theorem mapComp_naturality_right {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    F.img₂ (f ◁ η) ≫ (F.mapComp ht f h).hom = (F.mapComp ht f g).hom ≫ F.img f ◁ F.img₂ η := by
  refine F.hom_ext ht fun n => ?_
  have h₁ : F.img₂ (n ◁ f ◁ η) ≫ F.img₂ (α_ n f h).inv =
      F.img₂ (α_ n f g).inv ≫ F.img₂ ((n ≫ f) ◁ η) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    simp
  rw [whiskerLeft_comp, whiskerLeft_comp, whiskerLeft_mapComp, whiskerLeft_mapComp,
    F.comp_naturality_right_assoc, reassoc_of% h₁, F.comp_inv_naturality_right_assoc]
  simp only [Category.assoc]
  rw [whisker_exchange_assoc, associator_naturality_right]

/-- The comparison of a composite is natural in the first 1-morphism. -/
theorem mapComp_naturality_left {a b c : B} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    F.img₂ (η ▷ h) ≫ (F.mapComp ht g h).hom = (F.mapComp ht f h).hom ≫ F.img₂ η ▷ F.img h := by
  refine F.hom_ext ht fun n => ?_
  have h₁ : F.img₂ (n ◁ η ▷ h) ≫ F.img₂ (α_ n g h).inv =
      F.img₂ (α_ n f h).inv ≫ F.img₂ ((n ◁ η) ▷ h) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    simp
  rw [whiskerLeft_comp, whiskerLeft_comp, whiskerLeft_mapComp, whiskerLeft_mapComp,
    F.comp_naturality_right_assoc, reassoc_of% h₁, F.comp_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc, F.comp_inv_naturality_right]
  simp

/-- The comparisons of composites are compatible with the associators. -/
theorem mapComp_associator {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    F.img₂ (α_ f g h).hom ≫ (F.mapComp ht f (g ≫ h)).hom ≫ F.img f ◁ (F.mapComp ht g h).hom =
      (F.mapComp ht (f ≫ g) h).hom ≫ (F.mapComp ht f g).hom ▷ F.img h ≫
        (α_ (F.img f) (F.img g) (F.img h)).hom := by
  refine F.hom_ext ht fun n => ?_
  have h₁ : F.img₂ (n ◁ (α_ f g h).hom) ≫ F.img₂ (α_ n f (g ≫ h)).inv ≫
      F.img₂ (α_ (n ≫ f) g h).inv =
        F.img₂ (α_ n (f ≫ g) h).inv ≫ F.img₂ ((α_ n f g).inv ▷ h) := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
    simp
  have h₂ : F.img n ◁ (F.mapComp ht f (g ≫ h)).hom ≫
      F.img n ◁ F.img f ◁ (F.mapComp ht g h).hom =
        (F.comp n (f ≫ g ≫ h)).hom ≫ F.img₂ (α_ n f (g ≫ h)).inv ≫ F.img₂ (α_ (n ≫ f) g h).inv ≫
          (F.comp ((n ≫ f) ≫ g) h).inv ≫ (F.comp (n ≫ f) g).inv ▷ F.img h ≫
            (α_ (F.img (n ≫ f)) (F.img g) (F.img h)).hom ≫
              (F.comp n f).inv ▷ (F.img g ≫ F.img h) ≫
                (α_ (F.img n) (F.img f) (F.img g ≫ F.img h)).hom := by
    rw [whiskerLeft_mapComp]
    simp only [Category.assoc]
    rw [← associator_naturality_right, ← whisker_exchange_assoc, whiskerLeft_mapComp]
    simp
  have h₃ : F.img n ◁ (F.mapComp ht f g).hom ▷ F.img h =
      (α_ (F.img n) (F.img (f ≫ g)) (F.img h)).inv ≫
        (F.img n ◁ (F.mapComp ht f g).hom) ▷ F.img h ≫
          (α_ (F.img n) (F.img f ≫ F.img g) (F.img h)).hom := by
    simp
  simp only [whiskerLeft_comp]
  rw [h₂, F.comp_naturality_right_assoc, reassoc_of% h₁, h₃, whiskerLeft_mapComp,
    whiskerLeft_mapComp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight]
  rw [← comp_whiskerRight_assoc (F.comp n (f ≫ g)).inv, Iso.inv_hom_id, id_whiskerRight,
    Category.id_comp, ← F.comp_inv_naturality_left_assoc]
  simp

/-- The comparisons of composites and of identities are compatible with the left unitors. -/
theorem mapComp_leftUnitor {a b : B} (f : a ⟶ b) :
    F.img₂ (λ_ f).hom = (F.mapComp ht (𝟙 a) f).hom ≫ (F.mapId ht a).hom ▷ F.img f ≫
      (λ_ (F.img f)).hom := by
  refine F.hom_ext ht fun n => ?_
  have h₁ : F.img₂ (n ◁ (λ_ f).hom) = F.img₂ (α_ n (𝟙 a) f).inv ≫ F.img₂ ((ρ_ n).hom ▷ f) := by
    rw [← Functor.map_comp]
    simp
  have h₃ : F.img n ◁ (F.mapId ht a).hom ▷ F.img f =
      (α_ (F.img n) (F.img (𝟙 a)) (F.img f)).inv ≫ (F.img n ◁ (F.mapId ht a).hom) ▷ F.img f ≫
        (α_ (F.img n) (𝟙 (o a)) (F.img f)).hom := by
    simp
  rw [← cancel_mono (F.comp n f).hom]
  refine (F.comp_naturality_right n (λ_ f).hom).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
  simp only [whiskerLeft_comp]
  rw [h₃, whiskerLeft_mapComp, whiskerLeft_mapId]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight]
  rw [← comp_whiskerRight_assoc (F.comp n (𝟙 a)).inv, Iso.inv_hom_id, id_whiskerRight,
    Category.id_comp, ← F.comp_inv_naturality_left_assoc]
  simp

/-- The comparisons of composites and of identities are compatible with the right unitors. -/
theorem mapComp_rightUnitor {a b : B} (f : a ⟶ b) :
    F.img₂ (ρ_ f).hom = (F.mapComp ht f (𝟙 b)).hom ≫ F.img f ◁ (F.mapId ht b).hom ≫
      (ρ_ (F.img f)).hom := by
  refine F.hom_ext ht fun n => ?_
  have h₁ : F.img₂ (n ◁ (ρ_ f).hom) = F.img₂ (α_ n f (𝟙 b)).inv ≫ F.img₂ (ρ_ (n ≫ f)).hom := by
    rw [← Functor.map_comp]
    simp
  rw [← cancel_mono (F.comp n f).hom]
  refine (F.comp_naturality_right n (ρ_ f).hom).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
  simp only [whiskerLeft_comp]
  rw [whiskerLeft_mapComp]
  simp only [Category.assoc]
  rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc, whiskerLeft_mapId]
  simp

/-- Equivalences between the categories of 1-morphisms, with natural comparisons of the composites
whose first 1-morphism starts at an object that detects cells, are part of a pseudofunctor. -/
noncomputable def pseudofunctor : B ⥤ᵖ H where
  obj := o
  map f := F.img f
  map₂ η := F.img₂ η
  map₂_id _ := Functor.map_id _ _
  map₂_comp _ _ := Functor.map_comp _ _ _
  mapId a := F.mapId ht a
  mapComp f g := F.mapComp ht f g
  map₂_whisker_left f g h η := by
    rw [← Category.assoc, Iso.eq_comp_inv, F.mapComp_naturality_right]
  map₂_whisker_right η h := by
    rw [← Category.assoc, Iso.eq_comp_inv, F.mapComp_naturality_left]
  map₂_associator f g h := by
    have := F.mapComp_associator ht f g h
    simp only [← Category.assoc]
    rw [Iso.eq_comp_inv, ← whiskerLeftIso_inv, Iso.eq_comp_inv]
    simpa using this
  map₂_left_unitor f := F.mapComp_leftUnitor ht f
  map₂_right_unitor f := F.mapComp_rightUnitor ht f

end HomComparison

end TensorCat.LabelTransport
