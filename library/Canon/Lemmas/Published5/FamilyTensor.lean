/-
The tensor product of families of objects of categories indexed by a group.
-/
import Canon.Lemmas.Published5.IdempotentUnit
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Data.Finite.Prod

/-!
# Tensor products of families

Let `M g` be additive categories indexed by the elements of a finite monoid `G`, with functors
`M g × M h → M (g h)`, additive in each variable and associative up to isomorphisms that satisfy the
pentagon. Then families `X` of objects `X g` of `M g` have a tensor product, with
`(X ⊗ Y) m = ⨁ X g ⊗ Y h` over all `g`, `h` with `g h = m`.

* `Published5.FamilyTensor M`: the functors and their associativity isomorphisms.
* `Published5.FamilyTensor.tensorObj`: the tensor product of families.
-/

noncomputable section

namespace Published5

open CategoryTheory CategoryTheory.Limits

universe t v u

section Biproduct

variable {C D J : Type*} [Category C] [Preadditive C] [Category D] [Preadditive D] [Finite J]
  {F : C ⥤ D} [F.Additive] {f : J → C} [HasBiproduct f]

/-- The morphism from the image of a direct sum under an additive functor with given restrictions
to the summands. -/
def mapBiproductDesc {W : D} (φ : ∀ j, F.obj (f j) ⟶ W) : F.obj (⨁ f) ⟶ W :=
  letI := Fintype.ofFinite J
  ∑ j, F.map (biproduct.π f j) ≫ φ j

@[reassoc (attr := simp)]
theorem map_ι_mapBiproductDesc {W : D} (φ : ∀ j, F.obj (f j) ⟶ W) (j : J) :
    F.map (biproduct.ι f j) ≫ mapBiproductDesc φ = φ j := by
  rw [mapBiproductDesc, Preadditive.comp_sum, Finset.sum_eq_single j]
  · rw [← F.map_comp_assoc, biproduct.ι_π_self, F.map_id, Category.id_comp]
  · intro i _ hi
    rw [← F.map_comp_assoc, biproduct.ι_π_ne _ hi.symm, F.map_zero, zero_comp]
  · exact fun h => absurd (@Finset.mem_univ J (Fintype.ofFinite J) j) h

/-- Morphisms from the image of a direct sum under an additive functor are determined by their
restrictions to the summands. -/
theorem hom_ext_mapBiproduct {W : D} {φ ψ : F.obj (⨁ f) ⟶ W}
    (h : ∀ j, F.map (biproduct.ι f j) ≫ φ = F.map (biproduct.ι f j) ≫ ψ) : φ = ψ := by
  have total : mapBiproductDesc (F := 𝟭 C) (biproduct.ι f) = 𝟙 (⨁ f) :=
    biproduct.hom_ext' _ _ fun j =>
      (map_ι_mapBiproductDesc (F := 𝟭 C) _ j).trans (Category.comp_id _).symm
  rw [← Category.id_comp φ, ← Category.id_comp ψ, ← F.map_id, ← total, mapBiproductDesc,
    F.map_sum, Preadditive.sum_comp, Preadditive.sum_comp]
  simp only [F.map_comp, Category.assoc, h]

end Biproduct

/-- Functors `M g × M h → M (g h)`, additive in each variable, with associativity isomorphisms that
satisfy the pentagon. -/
structure FamilyTensor {G : Type t} [Mul G] (M : G → Type u) [∀ g, Category.{v} (M g)]
    [∀ g, Preadditive (M g)] where
  /-- The functors. -/
  mul {g h m : G} (p : g * h = m) : M g ⥤ M h ⥤ M m
  /-- They are additive in the second variable. -/
  additive_right {g h m : G} (p : g * h = m) (x : M g) : ((mul p).obj x).Additive
  /-- They are additive in the first variable. -/
  additive_left {g h m : G} (p : g * h = m) (y : M h) : ((mul p).flip.obj y).Additive
  /-- The associativity isomorphisms. -/
  assoc {f g h a b m : G} (p : f * g = a) (q : a * h = m) (p' : g * h = b) (q' : f * b = m)
      (x : M f) (y : M g) (z : M h) :
    ((mul q).obj (((mul p).obj x).obj y)).obj z ≅ ((mul q').obj x).obj (((mul p').obj y).obj z)
  /-- They are natural in the first object. -/
  assoc_left {f g h a b m : G} (p : f * g = a) (q : a * h = m) (p' : g * h = b) (q' : f * b = m)
      {x x' : M f} (φ : x ⟶ x') (y : M g) (z : M h) :
    ((mul q).map (((mul p).map φ).app y)).app z ≫ (assoc p q p' q' x' y z).hom =
      (assoc p q p' q' x y z).hom ≫ ((mul q').map φ).app (((mul p').obj y).obj z)
  /-- They are natural in the second object. -/
  assoc_middle {f g h a b m : G} (p : f * g = a) (q : a * h = m) (p' : g * h = b) (q' : f * b = m)
      (x : M f) {y y' : M g} (φ : y ⟶ y') (z : M h) :
    ((mul q).map (((mul p).obj x).map φ)).app z ≫ (assoc p q p' q' x y' z).hom =
      (assoc p q p' q' x y z).hom ≫ ((mul q').obj x).map (((mul p').map φ).app z)
  /-- They are natural in the third object. -/
  assoc_right {f g h a b m : G} (p : f * g = a) (q : a * h = m) (p' : g * h = b) (q' : f * b = m)
      (x : M f) (y : M g) {z z' : M h} (φ : z ⟶ z') :
    ((mul q).obj (((mul p).obj x).obj y)).map φ ≫ (assoc p q p' q' x y z').hom =
      (assoc p q p' q' x y z).hom ≫ ((mul q').obj x).map (((mul p').obj y).map φ)
  /-- The pentagon. -/
  pentagon {f g h l a b c d e m : G} (p₁ : f * g = a) (p₂ : g * h = b) (p₃ : h * l = c)
      (p₄ : a * h = d) (p₅ : f * b = d) (p₆ : b * l = e) (p₇ : g * c = e) (p₈ : d * l = m)
      (p₉ : a * c = m) (p₁₀ : f * e = m) (w : M f) (x : M g) (y : M h) (z : M l) :
    ((mul p₈).map (assoc p₁ p₄ p₂ p₅ w x y).hom).app z ≫
        (assoc p₅ p₈ p₆ p₁₀ w (((mul p₂).obj x).obj y) z).hom ≫
          ((mul p₁₀).obj w).map (assoc p₂ p₆ p₃ p₇ x y z).hom =
      (assoc p₄ p₈ p₃ p₉ (((mul p₁).obj w).obj x) y z).hom ≫
        (assoc p₁ p₉ p₇ p₁₀ w x (((mul p₃).obj y).obj z)).hom

namespace FamilyTensor

attribute [reassoc] assoc_left assoc_middle assoc_right pentagon

variable {G : Type t} [Mul G] {M : G → Type u} [∀ g, Category.{v} (M g)]
  [∀ g, Preadditive (M g)] (T : FamilyTensor M)

instance additive_mul_obj {g h m : G} (p : g * h = m) (x : M g) : ((T.mul p).obj x).Additive :=
  T.additive_right p x

instance additive_flip_mul_obj {g h m : G} (p : g * h = m) (y : M h) :
    ((T.mul p).flip.obj y).Additive :=
  T.additive_left p y

variable [Finite G] [∀ g, HasFiniteBiproducts (M g)]

/-- The tensor product of families: `(X ⊗ Y) m` is the direct sum of the `X g ⊗ Y h` over all `g`
and `h` with `g h = m`. -/
def tensorObj (X Y : ∀ g, M g) : ∀ g, M g := fun m =>
  ⨁ fun p : { p : G × G // p.1 * p.2 = m } => ((T.mul p.2).obj (X p.1.1)).obj (Y p.1.2)

/-- The inclusion of a summand of the tensor product. -/
def inj (X Y : ∀ g, M g) {g h m : G} (p : g * h = m) :
    ((T.mul p).obj (X g)).obj (Y h) ⟶ T.tensorObj X Y m :=
  biproduct.ι (fun p : { p : G × G // p.1 * p.2 = m } =>
    ((T.mul p.2).obj (X p.1.1)).obj (Y p.1.2)) ⟨(g, h), p⟩

variable {T}

theorem hom_ext {X Y : ∀ g, M g} {m : G} {W : M m} {φ ψ : T.tensorObj X Y m ⟶ W}
    (h : ∀ (g h : G) (p : g * h = m), T.inj X Y p ≫ φ = T.inj X Y p ≫ ψ) : φ = ψ :=
  biproduct.hom_ext' _ _ fun p => h p.1.1 p.1.2 p.2

/-- The morphism from a tensor product with given restrictions to the summands. -/
def desc {X Y : ∀ g, M g} {m : G} {W : M m}
    (φ : ∀ (g h : G) (p : g * h = m), ((T.mul p).obj (X g)).obj (Y h) ⟶ W) :
    T.tensorObj X Y m ⟶ W :=
  biproduct.desc fun p => φ p.1.1 p.1.2 p.2

@[reassoc (attr := simp)]
theorem inj_desc {X Y : ∀ g, M g} {m : G} {W : M m}
    (φ : ∀ (g h : G) (p : g * h = m), ((T.mul p).obj (X g)).obj (Y h) ⟶ W) {g h : G}
    (p : g * h = m) : T.inj X Y p ≫ desc φ = φ g h p :=
  biproduct.ι_desc _ _

theorem family_ext {X Y Z : ∀ g, M g} {φ ψ : T.tensorObj X Y ⟶ Z}
    (h : ∀ (g h m : G) (p : g * h = m), T.inj X Y p ≫ φ m = T.inj X Y p ≫ ψ m) : φ = ψ :=
  funext fun m => hom_ext fun g h' p => h g h' m p

variable (T) in
/-- The tensor product of a family with a morphism of families. -/
def whiskerLeft (X : ∀ g, M g) {Y Y' : ∀ g, M g} (φ : Y ⟶ Y') :
    T.tensorObj X Y ⟶ T.tensorObj X Y' :=
  fun _ => desc fun g h p => ((T.mul p).obj (X g)).map (φ h) ≫ T.inj X Y' p

variable (T) in
/-- The tensor product of a morphism of families with a family. -/
def whiskerRight {X X' : ∀ g, M g} (φ : X ⟶ X') (Y : ∀ g, M g) :
    T.tensorObj X Y ⟶ T.tensorObj X' Y :=
  fun _ => desc fun g h p => ((T.mul p).map (φ g)).app (Y h) ≫ T.inj X' Y p

@[reassoc]
theorem inj_whiskerLeft (X : ∀ g, M g) {Y Y' : ∀ g, M g} (φ : Y ⟶ Y') {g h m : G}
    (p : g * h = m) :
    T.inj X Y p ≫ T.whiskerLeft X φ m = ((T.mul p).obj (X g)).map (φ h) ≫ T.inj X Y' p :=
  inj_desc _ p

@[reassoc]
theorem inj_whiskerRight {X X' : ∀ g, M g} (φ : X ⟶ X') (Y : ∀ g, M g) {g h m : G}
    (p : g * h = m) :
    T.inj X Y p ≫ T.whiskerRight φ Y m = ((T.mul p).map (φ g)).app (Y h) ≫ T.inj X' Y p :=
  inj_desc _ p

theorem whiskerLeft_id (X Y : ∀ g, M g) : T.whiskerLeft X (𝟙 Y) = 𝟙 (T.tensorObj X Y) :=
  family_ext fun g h m p => by
    rw [inj_whiskerLeft]
    exact ((congrArg (· ≫ _) (((T.mul p).obj (X g)).map_id (Y h))).trans
      (Category.id_comp _)).trans (Category.comp_id _).symm

theorem whiskerRight_id (X Y : ∀ g, M g) : T.whiskerRight (𝟙 X) Y = 𝟙 (T.tensorObj X Y) :=
  family_ext fun g h m p => by
    rw [inj_whiskerRight]
    exact ((congrArg (fun f => f.app (Y h) ≫ _) ((T.mul p).map_id (X g))).trans
      (Category.id_comp _)).trans (Category.comp_id _).symm

theorem whiskerLeft_comp (X : ∀ g, M g) {Y Y' Y'' : ∀ g, M g} (φ : Y ⟶ Y') (ψ : Y' ⟶ Y'') :
    T.whiskerLeft X (φ ≫ ψ) = T.whiskerLeft X φ ≫ T.whiskerLeft X ψ :=
  family_ext fun g h m p => by
    rw [Pi.comp_apply, inj_whiskerLeft, inj_whiskerLeft_assoc, inj_whiskerLeft, Pi.comp_apply,
      Functor.map_comp, Category.assoc]

theorem whiskerRight_comp {X X' X'' : ∀ g, M g} (φ : X ⟶ X') (ψ : X' ⟶ X'') (Y : ∀ g, M g) :
    T.whiskerRight (φ ≫ ψ) Y = T.whiskerRight φ Y ≫ T.whiskerRight ψ Y :=
  family_ext fun g h m p => by
    rw [Pi.comp_apply, inj_whiskerRight, inj_whiskerRight_assoc, inj_whiskerRight, Pi.comp_apply,
      Functor.map_comp, NatTrans.comp_app, Category.assoc]

theorem whisker_exchange {X X' Y Y' : ∀ g, M g} (φ : X ⟶ X') (ψ : Y ⟶ Y') :
    T.whiskerLeft X ψ ≫ T.whiskerRight φ Y' = T.whiskerRight φ Y ≫ T.whiskerLeft X' ψ :=
  family_ext fun g h m p => by
    rw [Pi.comp_apply, Pi.comp_apply, inj_whiskerLeft_assoc, inj_whiskerRight_assoc,
      inj_whiskerRight, inj_whiskerLeft, NatTrans.naturality_assoc]

variable (T) in
/-- The tensor product of families, as a functor of two variables. -/
def tensor : (∀ g, M g) ⥤ (∀ g, M g) ⥤ ∀ g, M g where
  obj X :=
    { obj := T.tensorObj X
      map := T.whiskerLeft X
      map_id := whiskerLeft_id X
      map_comp := whiskerLeft_comp X }
  map φ :=
    { app := T.whiskerRight φ
      naturality := fun _ _ ψ => whisker_exchange φ ψ }
  map_id X := NatTrans.ext <| funext (whiskerRight_id X)
  map_comp φ ψ := NatTrans.ext <| funext (whiskerRight_comp φ ψ)

end FamilyTensor

namespace FamilyTensor

variable {G : Type t} [Semigroup G] [Finite G] {M : G → Type u} [∀ g, Category.{v} (M g)]
  [∀ g, Preadditive (M g)] [∀ g, HasFiniteBiproducts (M g)] {T : FamilyTensor M}

/-- The morphism from `(X ⊗ Y) a ⊗ z` with given restrictions to the summands. -/
def descLeft {X Y : ∀ g, M g} {a h m : G} (q : a * h = m) (z : M h) {W : M m}
    (φ : ∀ (f g : G) (p : f * g = a),
      ((T.mul q).obj (((T.mul p).obj (X f)).obj (Y g))).obj z ⟶ W) :
    ((T.mul q).obj (T.tensorObj X Y a)).obj z ⟶ W :=
  mapBiproductDesc (F := (T.mul q).flip.obj z) fun p => φ p.1.1 p.1.2 p.2

/-- The morphism from `x ⊗ (Y ⊗ Z) b` with given restrictions to the summands. -/
def descRight {Y Z : ∀ g, M g} {f b m : G} (q : f * b = m) (x : M f) {W : M m}
    (φ : ∀ (g h : G) (p : g * h = b),
      ((T.mul q).obj x).obj (((T.mul p).obj (Y g)).obj (Z h)) ⟶ W) :
    ((T.mul q).obj x).obj (T.tensorObj Y Z b) ⟶ W :=
  mapBiproductDesc (F := (T.mul q).obj x) fun p => φ p.1.1 p.1.2 p.2

theorem map_inj_descLeft {X Y : ∀ g, M g} {f g a h m : G} (p : f * g = a) (q : a * h = m)
    (z : M h) {W : M m} (φ : ∀ (f g : G) (p : f * g = a),
      ((T.mul q).obj (((T.mul p).obj (X f)).obj (Y g))).obj z ⟶ W) :
    ((T.mul q).map (T.inj X Y p)).app z ≫ descLeft q z φ = φ f g p :=
  map_ι_mapBiproductDesc (F := (T.mul q).flip.obj z) _
    (⟨(f, g), p⟩ : { p : G × G // p.1 * p.2 = a })

theorem map_inj_descRight {Y Z : ∀ g, M g} {f g h b m : G} (p : g * h = b) (q : f * b = m)
    (x : M f) {W : M m} (φ : ∀ (g h : G) (p : g * h = b),
      ((T.mul q).obj x).obj (((T.mul p).obj (Y g)).obj (Z h)) ⟶ W) :
    ((T.mul q).obj x).map (T.inj Y Z p) ≫ descRight q x φ = φ g h p :=
  map_ι_mapBiproductDesc (F := (T.mul q).obj x) _
    (⟨(g, h), p⟩ : { p : G × G // p.1 * p.2 = b })

variable (T) in
/-- The inclusion of a summand of `(X ⊗ Y) ⊗ Z`. -/
def injLeft (X Y Z : ∀ g, M g) {f g h a m : G} (p : f * g = a) (q : a * h = m) :
    ((T.mul q).obj (((T.mul p).obj (X f)).obj (Y g))).obj (Z h) ⟶
      T.tensorObj (T.tensorObj X Y) Z m :=
  ((T.mul q).map (T.inj X Y p)).app (Z h) ≫ T.inj (T.tensorObj X Y) Z q

variable (T) in
/-- The inclusion of a summand of `X ⊗ (Y ⊗ Z)`. -/
def injRight (X Y Z : ∀ g, M g) {f g h b m : G} (p : g * h = b) (q : f * b = m) :
    ((T.mul q).obj (X f)).obj (((T.mul p).obj (Y g)).obj (Z h)) ⟶
      T.tensorObj X (T.tensorObj Y Z) m :=
  ((T.mul q).obj (X f)).map (T.inj Y Z p) ≫ T.inj X (T.tensorObj Y Z) q

theorem hom_ext_left {X Y Z : ∀ g, M g} {m : G} {W : M m}
    {φ ψ : T.tensorObj (T.tensorObj X Y) Z m ⟶ W}
    (h : ∀ {f g h a : G} (p : f * g = a) (q : a * h = m),
      T.injLeft X Y Z p q ≫ φ = T.injLeft X Y Z p q ≫ ψ) : φ = ψ :=
  hom_ext fun _ g q => hom_ext_mapBiproduct (F := (T.mul q).flip.obj (Z g)) fun p =>
    (Category.assoc _ _ _).symm.trans ((h p.2 q).trans (Category.assoc _ _ _))

theorem hom_ext_right {X Y Z : ∀ g, M g} {m : G} {W : M m}
    {φ ψ : T.tensorObj X (T.tensorObj Y Z) m ⟶ W}
    (h : ∀ {f g h b : G} (p : g * h = b) (q : f * b = m),
      T.injRight X Y Z p q ≫ φ = T.injRight X Y Z p q ≫ ψ) : φ = ψ :=
  hom_ext fun f _ q => hom_ext_mapBiproduct (F := (T.mul q).obj (X f)) fun p =>
    (Category.assoc _ _ _).symm.trans ((h p.2 q).trans (Category.assoc _ _ _))

variable (T) in
/-- The associativity morphism of families. -/
def assocHom (X Y Z : ∀ g, M g) :
    T.tensorObj (T.tensorObj X Y) Z ⟶ T.tensorObj X (T.tensorObj Y Z) := fun _ =>
  desc fun _ h q => descLeft q (Z h) fun f g p =>
    (T.assoc p q rfl (by rw [← mul_assoc, p, q]) (X f) (Y g) (Z h)).hom ≫ T.injRight X Y Z rfl _

variable (T) in
/-- The inverse associativity morphism of families. -/
def assocInv (X Y Z : ∀ g, M g) :
    T.tensorObj X (T.tensorObj Y Z) ⟶ T.tensorObj (T.tensorObj X Y) Z := fun _ =>
  desc fun f _ q => descRight q (X f) fun g h p =>
    (T.assoc rfl (by rw [mul_assoc, p, q]) p q (X f) (Y g) (Z h)).inv ≫ T.injLeft X Y Z rfl _

@[reassoc]
theorem injLeft_assocHom (X Y Z : ∀ g, M g) {f g h a b m : G} (p : f * g = a) (q : a * h = m)
    (p' : g * h = b) (q' : f * b = m) :
    T.injLeft X Y Z p q ≫ T.assocHom X Y Z m =
      (T.assoc p q p' q' (X f) (Y g) (Z h)).hom ≫ T.injRight X Y Z p' q' := by
  subst p'
  rw [injLeft, Category.assoc, assocHom, inj_desc, map_inj_descLeft]

@[reassoc]
theorem map_inj_assocHom (X Y Z : ∀ g, M g) {f g h a b m : G} (p : f * g = a) (q : a * h = m)
    (p' : g * h = b) (q' : f * b = m) :
    ((T.mul q).map (T.inj X Y p)).app (Z h) ≫ T.inj (T.tensorObj X Y) Z q ≫ T.assocHom X Y Z m =
      (T.assoc p q p' q' (X f) (Y g) (Z h)).hom ≫ T.injRight X Y Z p' q' :=
  (Category.assoc _ _ _).symm.trans (injLeft_assocHom X Y Z p q p' q')

@[reassoc]
theorem injRight_assocInv (X Y Z : ∀ g, M g) {f g h a b m : G} (p : f * g = a) (q : a * h = m)
    (p' : g * h = b) (q' : f * b = m) :
    T.injRight X Y Z p' q' ≫ T.assocInv X Y Z m =
      (T.assoc p q p' q' (X f) (Y g) (Z h)).inv ≫ T.injLeft X Y Z p q := by
  subst p
  rw [injRight, Category.assoc, assocInv, inj_desc, map_inj_descRight]

variable (T) in
/-- The associativity constraint of families: on the summand `(X f ⊗ Y g) ⊗ Z h` it is the given
isomorphism with `X f ⊗ (Y g ⊗ Z h)`. -/
def assocIso (X Y Z : ∀ g, M g) :
    T.tensorObj (T.tensorObj X Y) Z ≅ T.tensorObj X (T.tensorObj Y Z) where
  hom := T.assocHom X Y Z
  inv := T.assocInv X Y Z
  hom_inv_id := funext fun m => hom_ext_left fun p q => by
    rw [Pi.comp_apply, injLeft_assocHom_assoc X Y Z p q rfl (by rw [← mul_assoc, p, q]),
      injRight_assocInv X Y Z p q, Iso.hom_inv_id_assoc]
    exact (Category.comp_id _).symm
  inv_hom_id := funext fun m => hom_ext_right fun p q => by
    rw [Pi.comp_apply, injRight_assocInv_assoc X Y Z rfl (by rw [mul_assoc, p, q]) p q,
      injLeft_assocHom X Y Z _ _ p q, Iso.inv_hom_id_assoc]
    exact (Category.comp_id _).symm

section Naturality

variable {X X' Y Y' Z Z' : ∀ g, M g} {f g h a b m : G}

@[reassoc]
theorem injLeft_whiskerRight (φ : T.tensorObj X Y ⟶ X') (Z : ∀ g, M g) (p : f * g = a)
    (q : a * h = m) :
    T.injLeft X Y Z p q ≫ T.whiskerRight φ Z m =
      ((T.mul q).map (T.inj X Y p ≫ φ a)).app (Z h) ≫ T.inj X' Z q := by
  rw [injLeft, Category.assoc, inj_whiskerRight, Functor.map_comp, NatTrans.comp_app,
    Category.assoc]

@[reassoc]
theorem injRight_whiskerLeft (X : ∀ g, M g) (φ : T.tensorObj Y Z ⟶ Y') (p : g * h = b)
    (q : f * b = m) :
    T.injRight X Y Z p q ≫ T.whiskerLeft X φ m =
      ((T.mul q).obj (X f)).map (T.inj Y Z p ≫ φ b) ≫ T.inj X Y' q := by
  rw [injRight, Category.assoc, inj_whiskerLeft, Functor.map_comp, Category.assoc]

@[reassoc]
theorem injLeft_whiskerLeft (X Y : ∀ g, M g) (φ : Z ⟶ Z') (p : f * g = a) (q : a * h = m) :
    T.injLeft X Y Z p q ≫ T.whiskerLeft (T.tensorObj X Y) φ m =
      ((T.mul q).obj (((T.mul p).obj (X f)).obj (Y g))).map (φ h) ≫ T.injLeft X Y Z' p q := by
  rw [injLeft, injLeft, Category.assoc, inj_whiskerLeft, NatTrans.naturality_assoc]

@[reassoc]
theorem injRight_whiskerRight (φ : X ⟶ X') (Y Z : ∀ g, M g) (p : g * h = b) (q : f * b = m) :
    T.injRight X Y Z p q ≫ T.whiskerRight φ (T.tensorObj Y Z) m =
      ((T.mul q).map (φ f)).app (((T.mul p).obj (Y g)).obj (Z h)) ≫ T.injRight X' Y Z p q := by
  rw [injRight, injRight, Category.assoc, inj_whiskerRight, NatTrans.naturality_assoc]

theorem assocHom_left (φ : X ⟶ X') (Y Z : ∀ g, M g) :
    T.whiskerRight (T.whiskerRight φ Y) Z ≫ T.assocHom X' Y Z =
      T.assocHom X Y Z ≫ T.whiskerRight φ (T.tensorObj Y Z) :=
  funext fun m => hom_ext_left fun {f g h a} p q => by
    have q' : f * (g * h) = m := by rw [← mul_assoc, p, q]
    rw [Pi.comp_apply, Pi.comp_apply, injLeft_whiskerRight_assoc, inj_whiskerRight,
      Functor.map_comp, NatTrans.comp_app, Category.assoc, injLeft_assocHom_assoc X Y Z p q rfl q',
      injRight_whiskerRight, map_inj_assocHom X' Y Z p q rfl q', T.assoc_left_assoc]

theorem assocHom_middle (X : ∀ g, M g) (φ : Y ⟶ Y') (Z : ∀ g, M g) :
    T.whiskerRight (T.whiskerLeft X φ) Z ≫ T.assocHom X Y' Z =
      T.assocHom X Y Z ≫ T.whiskerLeft X (T.whiskerRight φ Z) :=
  funext fun m => hom_ext_left fun {f g h a} p q => by
    have q' : f * (g * h) = m := by rw [← mul_assoc, p, q]
    rw [Pi.comp_apply, Pi.comp_apply, injLeft_whiskerRight_assoc, inj_whiskerLeft,
      Functor.map_comp, NatTrans.comp_app, Category.assoc, injLeft_assocHom_assoc X Y Z p q rfl q',
      injRight_whiskerLeft, inj_whiskerRight, Functor.map_comp, Category.assoc,
      map_inj_assocHom X Y' Z p q rfl q', T.assoc_middle_assoc, injRight]

theorem assocHom_right (X Y : ∀ g, M g) (φ : Z ⟶ Z') :
    T.whiskerLeft (T.tensorObj X Y) φ ≫ T.assocHom X Y Z' =
      T.assocHom X Y Z ≫ T.whiskerLeft X (T.whiskerLeft Y φ) :=
  funext fun m => hom_ext_left fun {f g h a} p q => by
    have q' : f * (g * h) = m := by rw [← mul_assoc, p, q]
    rw [Pi.comp_apply, Pi.comp_apply, injLeft_whiskerLeft_assoc,
      injLeft_assocHom X Y Z' p q rfl q', injLeft_assocHom_assoc X Y Z p q rfl q',
      injRight_whiskerLeft, inj_whiskerLeft, Functor.map_comp, Category.assoc,
      T.assoc_right_assoc, injRight]

end Naturality

section Pentagon

variable {W X Y Z : ∀ g, M g}

theorem hom_ext_left_left {m : G} {V : M m}
    {φ ψ : T.tensorObj (T.tensorObj (T.tensorObj W X) Y) Z m ⟶ V}
    (h : ∀ {f g h l a d : G} (p : f * g = a) (q : a * h = d) (r : d * l = m),
      ((T.mul r).map (T.injLeft W X Y p q)).app (Z l) ≫ T.inj _ Z r ≫ φ =
        ((T.mul r).map (T.injLeft W X Y p q)).app (Z l) ≫ T.inj _ Z r ≫ ψ) : φ = ψ :=
  hom_ext fun _ l r => hom_ext_mapBiproduct (F := (T.mul r).flip.obj (Z l)) fun q =>
    hom_ext_mapBiproduct (F := (T.mul q.2).flip.obj (Y q.1.2) ⋙ (T.mul r).flip.obj (Z l))
      fun p => by
        have e := h p.2 q.2 r
        rw [injLeft, Functor.map_comp, NatTrans.comp_app, Category.assoc, Category.assoc] at e
        exact e

@[reassoc]
theorem map_inj_injRight {f g a h l c m : G} (p : f * g = a) (q : h * l = c) (r : a * c = m) :
    ((T.mul r).map (T.inj W X p)).app (((T.mul q).obj (Y h)).obj (Z l)) ≫
        T.injRight (T.tensorObj W X) Y Z q r =
      ((T.mul r).obj (((T.mul p).obj (W f)).obj (X g))).map (T.inj Y Z q) ≫
        ((T.mul r).map (T.inj W X p)).app (T.tensorObj Y Z c) ≫
          T.inj (T.tensorObj W X) (T.tensorObj Y Z) r := by
  rw [injRight, NatTrans.naturality_assoc]

theorem assocHom_pentagon (W X Y Z : ∀ g, M g) :
    T.whiskerRight (T.assocHom W X Y) Z ≫ T.assocHom W (T.tensorObj X Y) Z ≫
        T.whiskerLeft W (T.assocHom X Y Z) =
      T.assocHom (T.tensorObj W X) Y Z ≫ T.assocHom W X (T.tensorObj Y Z) :=
  funext fun m => hom_ext_left_left fun {f g h l a d} p q r => by
    have p₁ : f * (g * h) = d := by rw [← mul_assoc, p, q]
    have p₂ : g * h * l = g * (h * l) := mul_assoc g h l
    have p₃ : f * (g * (h * l)) = m := by rw [← p₂, ← mul_assoc, p₁, r]
    have p₄ : a * (h * l) = m := by rw [← mul_assoc, q, r]
    rw [Pi.comp_apply, Pi.comp_apply, Pi.comp_apply, inj_whiskerRight_assoc,
      ← NatTrans.comp_app_assoc, ← Functor.map_comp, injLeft_assocHom W X Y p q rfl p₁, injRight]
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
    rw [map_inj_assocHom_assoc W (T.tensorObj X Y) Z p₁ r p₂ p₃, injRight_whiskerLeft,
      T.assoc_middle_assoc, ← Functor.map_comp_assoc, map_inj_assocHom X Y Z rfl p₂ rfl rfl,
      injLeft]
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
    rw [map_inj_assocHom_assoc (T.tensorObj W X) Y Z q r rfl p₄, T.assoc_left_assoc,
      map_inj_injRight_assoc, map_inj_assocHom W X (T.tensorObj Y Z) p p₄ rfl p₃,
      T.assoc_right_assoc, injRight, injRight, Functor.map_comp, Category.assoc,
      T.pentagon_assoc p rfl rfl q p₁ p₂ rfl r p₄ p₃]

end Pentagon

end FamilyTensor

end Published5

end
