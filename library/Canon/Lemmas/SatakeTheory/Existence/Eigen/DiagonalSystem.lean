import Canon.Lemmas.SatakeTheory.Existence.DinaturalFamily
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Coends of a monoidal functor of three variables

Let a category `D` have an associative product, such as the convolution of sheaves over one label.
Let `r` be a functor from a monoidal category `C` to `D` with associative products, and let a
monoidal functor `G (A, U, W)` on `C × Cᵒᵖ × C` have arrows `G (A, U, U) ⟶ r A` that make `r A` the
coend of `G (A, -, -)`.  When `U` has a dual `U'` and `G (1, U', 1)` is isomorphic to `G (U, 1, 1)`,
an arrow `G (1, 1, U) ⟶ r U` generates: multiplication with it is an isomorphism from the product of
`r A` and `G (1, 1, U)` to `r (A ⊗ U)`.

Original citation: Mac Lane, Categories for the Working Mathematician.
See more: Loregian, Coend calculus, arXiv:1501.02503, Definitions 1.1.4, 1.1.6 (arXiv v5).

## Main definitions and results

* `SatakeTheory.AssocProduct D`: an associative product, which need not have a unit.
* `SatakeTheory.DiagonalSystem t C`: the functors `r` and `G` with their products.
* `SatakeTheory.DiagonalSystem.generator`: the arrow `G (1, 1, U) ⟶ r U`.
* `SatakeTheory.DiagonalSystem.isIso_generator`: it generates.
-/

universe v v₁ u u₁

open CategoryTheory Opposite MonoidalCategory

namespace SatakeTheory

/-- An associative product on a category, which need not have a unit. -/
structure AssocProduct (D : Type u) [Category.{v} D] where
  /-- The product of two objects. -/
  obj : D → D → D
  /-- The product of two maps. -/
  map {x x' y y' : D} (f : x ⟶ x') (g : y ⟶ y') : obj x y ⟶ obj x' y'
  map_id (x y : D) : map (𝟙 x) (𝟙 y) = 𝟙 (obj x y)
  map_comp {x x' x'' y y' y'' : D} (f : x ⟶ x') (f' : x' ⟶ x'') (g : y ⟶ y') (g' : y' ⟶ y'') :
    map f g ≫ map f' g' = map (f ≫ f') (g ≫ g')
  /-- Three factors. -/
  assoc (x y z : D) : obj (obj x y) z ≅ obj x (obj y z)
  assoc_natural {x x' y y' z z' : D} (f : x ⟶ x') (g : y ⟶ y') (h : z ⟶ z') :
    map (map f g) h ≫ (assoc x' y' z').hom = (assoc x y z).hom ≫ map f (map g h)

attribute [simp] AssocProduct.map_id
attribute [reassoc (attr := simp)] AssocProduct.map_comp
attribute [reassoc] AssocProduct.assoc_natural

variable {D : Type u} [Category.{v} D] (t : AssocProduct D)

instance {x x' y y' : D} (f : x ⟶ x') (g : y ⟶ y') [IsIso f] [IsIso g] : IsIso (t.map f g) :=
  ⟨t.map (inv f) (inv g), by simp, by simp⟩

/-- A map between sums of isomorphic objects is invertible. -/
theorem isIso_of_sums {Λ : Type*} {F F' : Λ → D} {S S' : D} {i : ∀ l, F l ⟶ S} {j : ∀ l, F' l ⟶ S'}
    (hi : ∀ (z : D) (φ : ∀ l, F l ⟶ z), ∃! ψ : S ⟶ z, ∀ l, i l ≫ ψ = φ l)
    (hj : ∀ (z : D) (φ : ∀ l, F' l ⟶ z), ∃! ψ : S' ⟶ z, ∀ l, j l ≫ ψ = φ l)
    (e : ∀ l, F l ≅ F' l) (d : S ⟶ S') (h : ∀ l, i l ≫ d = (e l).hom ≫ j l) : IsIso d := by
  obtain ⟨d', hd', -⟩ := hj S fun l => (e l).inv ≫ i l
  refine ⟨d', (hi S i).unique (fun l => ?_) fun l => Category.comp_id _,
    (hj S' j).unique (fun l => ?_) fun l => Category.comp_id _⟩
  · rw [reassoc_of% h, hd', Iso.hom_inv_id_assoc]
  · rw [reassoc_of% hd', h, Iso.inv_hom_id_assoc]

/-- A functor with products of its values, and a monoidal functor of three variables, the second
one contravariant, with arrows from its values at the diagonals of the last two. -/
structure DiagonalSystem (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] where
  /-- The functor. -/
  image : C ⥤ D
  /-- Products of its values. -/
  mul (A B : C) : t.obj (image.obj A) (image.obj B) ⟶ image.obj (A ⊗ B)
  mul_natural {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B') :
    t.map (image.map f) (image.map g) ≫ mul A' B' = mul A B ≫ image.map (f ⊗ₘ g)
  mul_assoc (A B B' : C) : t.map (mul A B) (𝟙 _) ≫ mul (A ⊗ B) B' ≫ image.map (α_ A B B').hom =
    (t.assoc _ _ _).hom ≫ t.map (𝟙 _) (mul B B') ≫ mul A (B ⊗ B')
  /-- The values of the monoidal functor. -/
  obj (A U W : C) : D
  /-- The maps of its values. -/
  map {A A' U U' W W' : C} (f : A ⟶ A') (g : U' ⟶ U) (h : W ⟶ W') : obj A U W ⟶ obj A' U' W'
  map_id (A U W : C) : map (𝟙 A) (𝟙 U) (𝟙 W) = 𝟙 (obj A U W)
  map_comp {A A' A'' U U' U'' W W' W'' : C} (f : A ⟶ A') (f' : A' ⟶ A'') (g : U' ⟶ U)
    (g' : U'' ⟶ U') (h : W ⟶ W') (h' : W' ⟶ W'') :
    map f g h ≫ map f' g' h' = map (f ≫ f') (g' ≫ g) (h ≫ h')
  /-- The product of two values. -/
  prod (A U W A' U' W' : C) : t.obj (obj A U W) (obj A' U' W') ≅ obj (A ⊗ A') (U ⊗ U') (W ⊗ W')
  prod_natural {A A' U U' W W' B B' X X' Y Y' : C} (f : A ⟶ A') (g : U' ⟶ U) (h : W ⟶ W')
    (f' : B ⟶ B') (g' : X' ⟶ X) (h' : Y ⟶ Y') :
    t.map (map f g h) (map f' g' h') ≫ (prod A' U' W' B' X' Y').hom =
      (prod A U W B X Y).hom ≫ map (f ⊗ₘ f') (g ⊗ₘ g') (h ⊗ₘ h')
  prod_assoc (A U W A' U' W' A'' U'' W'' : C) :
    t.map (prod A U W A' U' W').hom (𝟙 (obj A'' U'' W'')) ≫ (prod _ _ _ _ _ _).hom ≫
        map (α_ A A' A'').hom (α_ U U' U'').inv (α_ W W' W'').hom =
      (t.assoc _ _ _).hom ≫ t.map (𝟙 _) (prod A' U' W' A'' U'' W'').hom ≫ (prod _ _ _ _ _ _).hom
  /-- The arrows. -/
  incl (A U : C) : obj A U U ⟶ image.obj A
  map_incl {A B U V W : C} (f : A ⟶ B) (g : W ⟶ U) (h : V ⟶ W) :
    map f g h ≫ incl B W = map (𝟙 A) (𝟙 U) (h ≫ g) ≫ incl A U ≫ image.map f
  incl_mul (A B U W : C) : t.map (incl A U) (incl B W) ≫ mul A B =
    (prod A U U B W W).hom ≫ incl (A ⊗ B) (U ⊗ W)

namespace DiagonalSystem

attribute [simp] map_id
attribute [reassoc (attr := simp)] map_comp
attribute [reassoc] prod_assoc incl_mul

variable {t} {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] (s : DiagonalSystem t C)

section Sums

variable {Λ : Type*} (V : Λ → C)

/-- The values of the functor, and their products with any object, are sums over given objects. -/
structure IsDiagonalSum : Prop where
  existsUnique (A : C) (z : D) (φ : ∀ l, s.obj A (V l) (V l) ⟶ z) :
    ∃! ψ : s.image.obj A ⟶ z, ∀ l, s.incl A (V l) ≫ ψ = φ l
  existsUnique_obj (A : C) (y z : D) (φ : ∀ l, t.obj (s.obj A (V l) (V l)) y ⟶ z) :
    ∃! ψ : t.obj (s.image.obj A) y ⟶ z, ∀ l, t.map (s.incl A (V l)) (𝟙 y) ≫ ψ = φ l

variable {s V} (hs : s.IsDiagonalSum V)
include hs

theorem IsDiagonalSum.hom_ext {A : C} {y z : D} {f g : t.obj (s.image.obj A) y ⟶ z}
    (h : ∀ l, t.map (s.incl A (V l)) (𝟙 y) ≫ f = t.map (s.incl A (V l)) (𝟙 y) ≫ g) : f = g :=
  (hs.existsUnique_obj A y z _).unique h fun _ => rfl

/-- **Products with the values at the unit** are the values of the functor. -/
theorem isIso_incl_unit (A B : C) :
    IsIso (t.map (𝟙 (s.image.obj A)) (s.incl B (𝟙_ C)) ≫ s.mul A B) := by
  refine isIso_of_sums (hs.existsUnique_obj A _) (hs.existsUnique (A ⊗ B))
    (fun l => s.prod A (V l) (V l) B (𝟙_ C) (𝟙_ C) ≪≫
      ⟨s.map (𝟙 _) (ρ_ (V l)).inv (ρ_ (V l)).hom, s.map (𝟙 _) (ρ_ (V l)).hom (ρ_ (V l)).inv,
        by simp, by simp⟩) _ fun l => ?_
  simp [s.incl_mul, s.map_incl]

end Sums

@[reassoc]
theorem map_prod_hom {A A' U U' W W' : C} (f : A ⟶ A') (g : U' ⟶ U) (h : W ⟶ W') (B X Y : C) :
    t.map (s.map f g h) (𝟙 _) ≫ (s.prod A' U' W' B X Y).hom =
      (s.prod A U W B X Y).hom ≫ s.map (f ▷ B) (g ▷ X) (h ▷ Y) := by
  simpa using s.prod_natural f g h (𝟙 B) (𝟙 X) (𝟙 Y)

@[reassoc]
theorem prod_inv_map {A A' U U' W W' : C} (f : A ⟶ A') (g : U' ⟶ U) (h : W ⟶ W') (B X Y : C) :
    (s.prod A U W B X Y).inv ≫ t.map (s.map f g h) (𝟙 _) =
      s.map (f ▷ B) (g ▷ X) (h ▷ Y) ≫ (s.prod A' U' W' B X Y).inv := by
  rw [Iso.inv_comp_eq, ← s.map_prod_hom_assoc, Iso.hom_inv_id, Category.comp_id]

/-- An arrow of the contravariant variable moves to the covariant one. -/
@[reassoc]
theorem map_prod_inv_incl {A A' B U R V V' X Y : C} (f : A' ⟶ A ⊗ B) (w : V' ⟶ V) (g : V ⊗ U ⟶ X)
    (h : Y ⟶ V' ⊗ R) :
    s.map f (w ▷ U ≫ g) h ≫ (s.prod A V' V' B U R).inv ≫ t.map (s.incl A V') (𝟙 _) =
      s.map f g (h ≫ w ▷ R) ≫ (s.prod A V V B U R).inv ≫ t.map (s.incl A V) (𝟙 _) := by
  have h₁ := s.prod_inv_map (𝟙 A) w (𝟙 V') B U R
  have h₂ := s.prod_inv_map (𝟙 A) (𝟙 V) w B U R
  have h₃ : s.map (𝟙 A) w (𝟙 V') ≫ s.incl A V' = s.map (𝟙 A) (𝟙 V) w ≫ s.incl A V := by
    simp [s.map_incl]
  have h₄ : s.map f (w ▷ U ≫ g) h = s.map f g h ≫ s.map (𝟙 A ▷ B) (w ▷ U) (𝟙 V' ▷ R) := by simp
  have h₅ : s.map f g (h ≫ w ▷ R) = s.map f g h ≫ s.map (𝟙 A ▷ B) (𝟙 V ▷ U) (w ▷ R) := by simp
  rw [h₄, h₅, Category.assoc, Category.assoc, ← reassoc_of% h₁, ← reassoc_of% h₂]
  simp [h₃]

section Additive

variable [Preadditive C] [MonoidalPreadditive C] [Preadditive D]

/-- The monoidal functor with its first variable fixed. -/
@[simps]
def slice (A : C) : Cᵒᵖ × C ⥤ D where
  obj X := s.obj A X.1.unop X.2
  map f := s.map (𝟙 A) f.1.unop f.2
  map_id X := s.map_id _ _ _
  map_comp f g := by simp

variable {s} {Λ : Type*} {V : Λ → C} (hs : s.IsDiagonalSum V) (ha : ∀ A, IsBiadditive (s.slice A))
  (hV : ∀ W : C, ∃ (n : ℕ) (v : Fin n → Λ) (j : ∀ i, V (v i) ⟶ W) (q : ∀ i, W ⟶ V (v i)),
    ∑ i, q i ≫ j i = 𝟙 W)

include hs ha hV

open scoped CategoryTheory.Prod in
/-- **Maps out of a product with a value of the functor** are the maps out of the values on the
diagonals that agree along all arrows. -/
theorem exists_map_of_dinatural (A B U R : C) {z : D}
    (φ : ∀ W, t.obj (s.obj A W W) (s.obj B U R) ⟶ z)
    (hφ : ∀ {W W' : C} (f : W ⟶ W'), t.map (s.map (𝟙 A) f (𝟙 W)) (𝟙 _) ≫ φ W =
      t.map (s.map (𝟙 A) (𝟙 W') f) (𝟙 _) ≫ φ W') :
    ∃ ψ : t.obj (s.image.obj A) (s.obj B U R) ⟶ z,
      ∀ W, t.map (s.incl A W) (𝟙 _) ≫ ψ = φ W := by
  obtain ⟨ψ, hψ, -⟩ := hs.existsUnique_obj A _ z fun l => φ (V l)
  refine ⟨ψ, fun W => ?_⟩
  obtain ⟨n, v, j, q, h⟩ := hV W
  have key : ∀ {X Y : C} (a : W ⟶ X) (b : Y ⟶ W), t.map (s.map (𝟙 A) a b) (𝟙 _) ≫ φ W =
      t.map (s.map (𝟙 A) (𝟙 X) (b ≫ a)) (𝟙 _) ≫ φ X := fun {X Y} a b => by
    have := t.map (s.map (𝟙 A) (𝟙 X) b) (𝟙 (s.obj B U R)) ≫= hφ a
    simpa using this
  have key' : ∀ {X Y : C} (a : W ⟶ X) (b : Y ⟶ W), t.map (s.map (𝟙 A) a b) (𝟙 _) ≫
      t.map (s.incl A W) (𝟙 _) ≫ ψ =
        t.map (s.map (𝟙 A) (𝟙 X) (b ≫ a)) (𝟙 _) ≫ t.map (s.incl A X) (𝟙 (s.obj B U R)) ≫ ψ := by
    intro X Y a b
    simp [s.map_incl]
  rw [← cancel_epi (s.prod A W W B U R).inv]
  have hs₁ : ∀ Z : C, ∑ i, (q i ▷ Z) ≫ (j i ▷ Z) = 𝟙 (W ⊗ Z) := fun Z => by
    simp_rw [← comp_whiskerRight]
    rw [← sum_whiskerRight, h, id_whiskerRight]
  refine (ha (A ⊗ B)).hom_ext (hs₁ R) (hs₁ U) fun i' i => ?_
  change s.map (𝟙 (A ⊗ B)) (q i' ▷ U) (j i ▷ R) ≫ _ = s.map (𝟙 (A ⊗ B)) (q i' ▷ U) (j i ▷ R) ≫ _
  have e := s.prod_inv_map (𝟙 A) (q i') (j i) B U R
  rw [id_whiskerRight] at e
  rw [← reassoc_of% e, ← reassoc_of% e, key, key', hψ]

end Additive

section Dual

variable {s} {U U' : C} [ExactPairing U' U] (θ : s.obj (𝟙_ C) U' (𝟙_ C) ≅ s.obj U (𝟙_ C) (𝟙_ C))

/-- The arrow to a value of the functor from the value at the third variable. -/
def generator : s.obj (𝟙_ C) (𝟙_ C) U ⟶ s.image.obj U :=
  s.map (λ_ (𝟙_ C)).inv (ε_ U' U) (ρ_ U).inv ≫ (s.prod (𝟙_ C) U U (𝟙_ C) U' (𝟙_ C)).inv ≫
    t.map (s.incl (𝟙_ C) U) (θ.hom ≫ s.incl U (𝟙_ C)) ≫ s.mul (𝟙_ C) U ≫ s.image.map (λ_ U).hom

variable {Λ : Type*} {V : Λ → C} (hs : s.IsDiagonalSum V)

/-- The products of the generator with the values on the diagonals. -/
theorem incl_generator (A W : C) : t.map (s.incl A W) (generator θ) ≫ s.mul A U =
    (s.prod A W W (𝟙_ C) (𝟙_ C) U).hom ≫ s.map (𝟙 _) ((α_ W U U').hom ≫ W ◁ ε_ U' U)
      (W ◁ (ρ_ U).inv ≫ (α_ W U (𝟙_ C)).inv) ≫ (s.prod A (W ⊗ U) (W ⊗ U) (𝟙_ C) U' (𝟙_ C)).inv ≫
        t.map (s.incl A (W ⊗ U)) (𝟙 _) ≫ t.map (𝟙 _) (θ.hom ≫ s.incl U (𝟙_ C)) ≫ s.mul A U := by
  have h₁ : t.map (𝟙 (s.image.obj A)) (s.image.map (λ_ U).hom) ≫ s.mul A U =
      s.mul A (𝟙_ C ⊗ U) ≫ s.image.map (A ◁ (λ_ U).hom) := by
    rw [← s.image.map_id, s.mul_natural, id_tensorHom]
  have h₂ : s.mul (A ⊗ 𝟙_ C) U ≫ s.image.map (α_ A (𝟙_ C) U).hom ≫ s.image.map (A ◁ (λ_ U).hom) =
      t.map (s.image.map (ρ_ A).hom) (𝟙 _) ≫ s.mul A U := by
    rw [← s.image.map_id, s.mul_natural, tensorHom_id, ← s.image.map_comp, triangle]
  have h₃ := t.map (t.map (s.incl A W) (s.incl (𝟙_ C) U)) (θ.hom ≫ s.incl U (𝟙_ C)) ≫=
    (s.mul_assoc A (𝟙_ C) U).symm
  rw [t.assoc_natural_assoc] at h₃
  simp only [t.map_comp_assoc, Category.comp_id, s.incl_mul] at h₃
  rw [← Iso.eq_inv_comp] at h₃
  have h₄ : t.map (s.incl A W) (generator θ) ≫ s.mul A U =
      t.map (𝟙 _) (s.map (λ_ (𝟙_ C)).inv (ε_ U' U) (ρ_ U).inv) ≫
        t.map (𝟙 _) (s.prod (𝟙_ C) U U (𝟙_ C) U' (𝟙_ C)).inv ≫
          t.map (s.incl A W) (t.map (s.incl (𝟙_ C) U) (θ.hom ≫ s.incl U (𝟙_ C)) ≫ s.mul (𝟙_ C) U) ≫
            t.map (𝟙 _) (s.image.map (λ_ U).hom) ≫ s.mul A U := by
    simp [generator]
  have h₅ : t.map (s.prod A W W (𝟙_ C) U U).hom (𝟙 (s.obj (𝟙_ C) U' (𝟙_ C))) =
      (t.assoc _ _ _).hom ≫ t.map (𝟙 _) (s.prod (𝟙_ C) U U (𝟙_ C) U' (𝟙_ C)).hom ≫
        (s.prod _ _ _ _ _ _).hom ≫ s.map (α_ A (𝟙_ C) (𝟙_ C)).inv (α_ W U U').hom
          (α_ W U (𝟙_ C)).inv ≫ (s.prod _ _ _ _ _ _).inv := by
    rw [← s.prod_assoc_assoc]
    simp
  have h₆ : t.map ((s.prod A W W (𝟙_ C) U U).hom ≫ s.incl (A ⊗ 𝟙_ C) (W ⊗ U))
      (θ.hom ≫ s.incl U (𝟙_ C)) ≫ t.map (s.image.map (ρ_ A).hom) (𝟙 _) =
        t.map (s.prod A W W (𝟙_ C) U U).hom (𝟙 _) ≫ t.map (s.map (ρ_ A).hom (𝟙 _) (𝟙 _)) (𝟙 _) ≫
          t.map (s.incl A (W ⊗ U)) (𝟙 _) ≫ t.map (𝟙 _) (θ.hom ≫ s.incl U (𝟙_ C)) := by
    simp [s.map_incl]
  have h₇ := s.prod_natural (𝟙 A) (𝟙 W) (𝟙 W) (λ_ (𝟙_ C)).inv (ε_ U' U) (ρ_ U).inv
  rw [s.map_id] at h₇
  rw [h₄, h₁, reassoc_of% h₃, h₂, reassoc_of% h₆, h₅]
  have h₈ : t.map (𝟙 (s.obj A W W)) (s.prod (𝟙_ C) U U (𝟙_ C) U' (𝟙_ C)).inv ≫
      t.map (𝟙 (s.obj A W W)) (s.prod (𝟙_ C) U U (𝟙_ C) U' (𝟙_ C)).hom = 𝟙 _ := by simp
  simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% h₈, reassoc_of% h₇,
    s.prod_inv_map_assoc, s.map_comp_assoc]
  refine congrArg (_ ≫ ·) (congrArg (· ≫ _) ?_)
  have h₉ : (𝟙 A ⊗ₘ (λ_ (𝟙_ C)).inv) ≫ (α_ A (𝟙_ C) (𝟙_ C)).inv ≫ (ρ_ A).hom ▷ 𝟙_ C = 𝟙 _ := by
    monoidal
  rw [h₉]
  simp

/-- The generator is kept by products with the value at the unit. -/
theorem exists_unit_generator :
    ∃ e : t.obj (s.obj (𝟙_ C) (𝟙_ C) (𝟙_ C)) (s.obj (𝟙_ C) (𝟙_ C) U) ≅ s.obj (𝟙_ C) (𝟙_ C) U,
      t.map (s.incl (𝟙_ C) (𝟙_ C)) (generator θ) ≫ s.mul (𝟙_ C) U ≫ s.image.map (λ_ U).hom =
        e.hom ≫ generator θ := by
  refine ⟨s.prod _ _ _ _ _ _ ≪≫ ⟨s.map (λ_ _).hom (λ_ _).inv (λ_ U).hom,
    s.map (λ_ _).inv (λ_ _).hom (λ_ U).inv, by simp, by simp⟩, ?_⟩
  have h₁ : (α_ (𝟙_ C) U U').hom ≫ 𝟙_ C ◁ ε_ U' U = (λ_ U).hom ▷ U' ≫ ε_ U' U ≫ (λ_ _).inv := by
    monoidal
  have h₂ : (𝟙_ C ◁ (ρ_ U).inv ≫ (α_ (𝟙_ C) U (𝟙_ C)).inv) ≫ (λ_ U).hom ▷ 𝟙_ C =
      (λ_ U).hom ≫ (ρ_ U).inv := by
    monoidal
  rw [reassoc_of% incl_generator θ, h₁, s.map_prod_inv_incl_assoc, h₂]
  simp [generator]

variable [Preadditive C] [MonoidalPreadditive C] [Preadditive D]
  (ha : ∀ A, IsBiadditive (s.slice A)) (hV : ∀ W : C, ∃ (n : ℕ) (v : Fin n → Λ)
    (j : ∀ i, V (v i) ⟶ W) (q : ∀ i, W ⟶ V (v i)), ∑ i, q i ≫ j i = 𝟙 W)

include hs ha hV in
/-- **Values at the third variable generate** the values of the functor. -/
theorem isIso_generator (A : C) :
    IsIso (t.map (𝟙 (s.image.obj A)) (generator θ) ≫ s.mul A U) := by
  let N := t.map (𝟙 (s.image.obj A)) (θ.hom ≫ s.incl U (𝟙_ C)) ≫ s.mul A U
  have hN : IsIso N := by
    have := isIso_incl_unit hs A U
    have e : N = t.map (𝟙 _) θ.hom ≫ t.map (𝟙 _) (s.incl U (𝟙_ C)) ≫ s.mul A U := by simp [N]
    rw [e]
    infer_instance
  -- the inverse on the diagonals
  let φ : ∀ W, t.obj (s.obj A W W) (s.obj (𝟙_ C) U' (𝟙_ C)) ⟶
      t.obj (s.image.obj A) (s.obj (𝟙_ C) (𝟙_ C) U) := fun W =>
    (s.prod _ _ _ _ _ _).hom ≫ s.map (𝟙 _) (ρ_ (W ⊗ U')).hom (W ◁ η_ U' U ≫ (α_ W U' U).inv) ≫
      (s.prod A (W ⊗ U') (W ⊗ U') (𝟙_ C) (𝟙_ C) U).inv ≫ t.map (s.incl A (W ⊗ U')) (𝟙 _)
  obtain ⟨ψ, hψ⟩ := exists_map_of_dinatural hs ha hV A (𝟙_ C) U' (𝟙_ C) φ fun {W W'} f => by
    have e₁ : (ρ_ (W ⊗ U')).hom ≫ f ▷ U' = (f ▷ U') ▷ 𝟙_ C ≫ (ρ_ (W' ⊗ U')).hom := by simp
    have e₂ : (W ◁ η_ U' U ≫ (α_ W U' U).inv) ≫ (f ▷ U') ▷ U =
        f ▷ 𝟙_ C ≫ W' ◁ η_ U' U ≫ (α_ W' U' U).inv := by
      rw [← whisker_exchange_assoc]
      simp
    simp only [φ, s.map_prod_hom_assoc, s.map_comp_assoc, id_whiskerRight, Category.id_comp, e₁,
      s.map_prod_inv_incl, e₂]
    simp
  have hg : ∀ W, t.map (s.incl A W) (𝟙 _) ≫ t.map (𝟙 (s.image.obj A)) (generator θ) ≫ s.mul A U =
      (s.prod A W W (𝟙_ C) (𝟙_ C) U).hom ≫ s.map (𝟙 _) ((α_ W U U').hom ≫ W ◁ ε_ U' U)
        (W ◁ (ρ_ U).inv ≫ (α_ W U (𝟙_ C)).inv) ≫ (s.prod _ _ _ _ _ _).inv ≫
          t.map (s.incl A (W ⊗ U)) (𝟙 _) ≫ N := fun W => by
    rw [t.map_comp_assoc, Category.comp_id, Category.id_comp, incl_generator θ]
  have h₁ : (t.map (𝟙 (s.image.obj A)) (generator θ) ≫ s.mul A U) ≫ inv N ≫ ψ = 𝟙 _ := by
    refine hs.hom_ext fun l => ?_
    rw [Category.assoc, reassoc_of% hg, IsIso.hom_inv_id_assoc, hψ]
    have e₁ : (ρ_ ((V l ⊗ U) ⊗ U')).hom ≫ (α_ (V l) U U').hom ≫ V l ◁ ε_ U' U =
        ((α_ (V l) U U').hom ≫ V l ◁ ε_ U' U ≫ (ρ_ (V l)).hom) ▷ 𝟙_ C ≫ 𝟙 _ := by
      monoidal
    have e₂ : ((V l ◁ (ρ_ U).inv ≫ (α_ (V l) U (𝟙_ C)).inv) ≫ (V l ⊗ U) ◁ η_ U' U ≫
        (α_ (V l ⊗ U) U' U).inv) ≫ ((α_ (V l) U U').hom ≫ V l ◁ ε_ U' U ≫ (ρ_ (V l)).hom) ▷ U =
          V l ◁ ((ρ_ U).inv ≫ (U ◁ η_ U' U ≫ (α_ U U' U).inv ≫ ε_ U' U ▷ U) ≫ (λ_ U).hom) := by
      monoidal
    rw [ExactPairing.coevaluation_evaluation] at e₂
    simp only [φ, Iso.inv_hom_id_assoc, s.map_comp_assoc, e₁, s.map_prod_inv_incl, e₂]
    simp
  have h₂ : ψ ≫ t.map (𝟙 (s.image.obj A)) (generator θ) ≫ s.mul A U = N := by
    refine hs.hom_ext fun l => ?_
    rw [reassoc_of% hψ]
    simp only [φ, Category.assoc, hg]
    have e₁ : (V l ◁ η_ U' U ≫ (α_ (V l) U' U).inv) ≫ (V l ⊗ U') ◁ (ρ_ U).inv ≫
        (α_ (V l ⊗ U') U (𝟙_ C)).inv =
          𝟙 _ ≫ ((ρ_ (V l)).inv ≫ V l ◁ η_ U' U ≫ (α_ (V l) U' U).inv) ▷ 𝟙_ C := by
      monoidal
    have e₂ : ((ρ_ (V l)).inv ≫ V l ◁ η_ U' U ≫ (α_ (V l) U' U).inv) ▷ U' ≫
        ((α_ (V l ⊗ U') U U').hom ≫ (V l ⊗ U') ◁ ε_ U' U) ≫ (ρ_ (V l ⊗ U')).hom =
          V l ◁ ((λ_ U').inv ≫ (η_ U' U ▷ U' ≫ (α_ U' U U').hom ≫ U' ◁ ε_ U' U) ≫ (ρ_ U').hom) := by
      monoidal
    rw [ExactPairing.evaluation_coevaluation] at e₂
    simp only [Iso.inv_hom_id_assoc, s.map_comp_assoc, e₁, ← s.map_prod_inv_incl_assoc, e₂]
    simp
  exact ⟨inv N ≫ ψ, h₁, by rw [Category.assoc, h₂, IsIso.inv_hom_id]⟩

end Dual

end DiagonalSystem

end SatakeTheory
