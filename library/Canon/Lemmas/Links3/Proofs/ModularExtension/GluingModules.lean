import Canon.Lemmas.FurtherTheorems.RelativeProduct.PairingAlgebra
import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.Braided

/-!
# The pairing algebra by its free modules

Let `L` be a commutative algebra in a braided category `Q` and `S`, `T` monoidal functors from a
braided category `B` to `Q` with images that centralize each other, the first one braided. If the
free `L`-modules on `S b` and `T b` agree monoidally, then a morphism `x ⊗ y ⟶ 𝟙` of `B` gives one
from `S x ⊗ T y` to `L`, and `L` is the pairing algebra of `B` as soon as all morphisms to `L` arise
in this way and generate it.

* `homAlgebra`: the module maps from a free module to the algebra.
* `correspond`: the morphism to the algebra that is given by a morphism of `B`.
* `isPairingAlgebra_of_natIso`: the criterion.
-/

namespace Published3.Links.GluingAlgebra

open CategoryTheory MonoidalCategory Canon Canon.FreeModule Canon.CentralAlgebra
open FurtherTheorems (IsPairingAlgebra)
open Functor.LaxMonoidal (ε μ)
open Functor.OplaxMonoidal (η δ)

universe v u v' u'

section HomAlgebra

open scoped MonObj

variable {Q : Type u} [Category.{v} Q] [MonoidalCategory Q] [BraidedCategory Q] (L : Q) [MonObj L]

/-- The module maps from the free module on `X` to the algebra are the morphisms from `X` to it. -/
def homAlgebra (X : Q) :
    ((free (centralOf L)).obj X ⟶ (free (centralOf L)).obj (𝟙_ Q)) ≃ (X ⟶ L) :=
  (homEquiv ((free (centralOf L)).obj X) ((free (centralOf L)).obj (𝟙_ Q))).trans
    (λ_ L).homToEquiv

/-- Precomposition with a morphism of generators. -/
theorem homAlgebra_map_comp {X Y : Q} (f : X ⟶ Y)
    (u : (free (centralOf L)).obj Y ⟶ (free (centralOf L)).obj (𝟙_ Q)) :
    homAlgebra L X ((free (centralOf L)).map f ≫ u) = f ≫ homAlgebra L Y u := by
  have h (w : Y ⊗ L ⟶ 𝟙_ Q ⊗ L) : ((ρ_ X).inv ≫ X ◁ η[L] ≫ f ▷ L ≫ w) ≫ (λ_ L).hom =
      f ≫ ((ρ_ Y).inv ≫ Y ◁ η[L] ≫ w) ≫ (λ_ L).hom := by
    rw [whisker_exchange_assoc]
    simp
  exact h u.map

/-- The identity of the unit module is the unit of the algebra. -/
theorem homAlgebra_id : homAlgebra L (𝟙_ Q) (𝟙 ((free (centralOf L)).obj (𝟙_ Q))) = η[L] := by
  have h : ((ρ_ (𝟙_ Q)).inv ≫ 𝟙_ Q ◁ η[L] ≫ 𝟙 (𝟙_ Q ⊗ L)) ≫ (λ_ L).hom = η[L] := by
    rw [Category.comp_id, Category.assoc, leftUnitor_naturality, ← unitors_inv_equal]
    simp
  exact h

variable [IsCommMonObj L]

/-- The product of two module maps to the algebra is the product of morphisms to the algebra. -/
theorem homAlgebra_tensorHom {X Y : Q}
    (u : (free (centralOf L)).obj X ⟶ (free (centralOf L)).obj (𝟙_ Q))
    (v : (free (centralOf L)).obj Y ⟶ (free (centralOf L)).obj (𝟙_ Q)) :
    homAlgebra L (X ⊗ Y) (Functor.OplaxMonoidal.δ (free (centralOf L)) X Y ≫ (u ⊗ₘ v) ≫
        Functor.LaxMonoidal.μ (free (centralOf L)) (𝟙_ Q) (𝟙_ Q) ≫
          (free (centralOf L)).map (λ_ (𝟙_ Q)).hom) =
      (homAlgebra L X u ⊗ₘ homAlgebra L Y v) ≫ μ[L] := by
  obtain ⟨u, rfl⟩ := (homAlgebra L X).symm.surjective u
  obtain ⟨v, rfl⟩ := (homAlgebra L Y).symm.surjective v
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← Equiv.eq_symm_apply]
  let u' : (⟨X⟩ : FreeModule (centralOf L)) ⟶ ⟨𝟙_ Q⟩ := extend (u ≫ (λ_ L).inv)
  let v' : (⟨Y⟩ : FreeModule (centralOf L)) ⟶ ⟨𝟙_ Q⟩ := extend (v ≫ (λ_ L).inv)
  have h : (whiskerRightHom u' Y ≫ whiskerLeftHom (𝟙_ Q) v') ≫
      (λ_ (⟨𝟙_ Q⟩ : FreeModule (centralOf L))).hom =
        extend (X := ⟨X ⊗ Y⟩) (Y := ⟨𝟙_ Q⟩) (((u ⊗ₘ v) ≫ μ[L]) ≫ (λ_ L).inv) := by
    simp only [u', v']
    rw [whiskerRightHom_extend, extend_comp, extend_comp]
    congr 1
    change (((u ≫ (λ_ L).inv) ▷ Y ≫ ((α_ (𝟙_ Q) L Y).hom ≫ 𝟙_ Q ◁ (β_ Y L).inv) ≫
      (α_ _ _ _).inv) ≫ (α_ _ Y L).hom ≫ 𝟙_ Q ◁ ((v ≫ (λ_ L).inv) ▷ L ≫ (α_ _ L L).hom ≫
        𝟙_ Q ◁ μ[L]) ≫ (α_ _ _ L).inv) ≫ (λ_ (𝟙_ Q)).hom ▷ L = ((u ⊗ₘ v) ≫ μ[L]) ≫ (λ_ L).inv
    calc _ = u ▷ Y ≫ ((β_ Y L).inv ≫ v ▷ L) ≫ μ[L] ≫ (λ_ L).inv := by monoidal
      _ = _ := by
        rw [← BraidedCategory.braiding_inv_naturality_right, tensorHom_def]
        simp only [Category.assoc]
        rw [reassoc_of% IsCommMonObj.mul_comm' L]
  refine Eq.trans ?_ h
  exact (Category.id_comp _).trans (congrArg (_ ≫ ·) (Category.id_comp _))

end HomAlgebra

section FreeModule

variable {Q : Type u} [Category.{v} Q] [MonoidalCategory Q] [BraidedCategory Q] (L : Q) [MonObj L]
  [IsCommMonObj L]

/-- The middle two of four free modules cross. -/
def crossing (a b c d : FreeModule (centralOf L)) : (a ⊗ b) ⊗ (c ⊗ d) ⟶ (a ⊗ c) ⊗ (b ⊗ d) :=
  (α_ a b (c ⊗ d)).hom ≫ a ◁ (α_ b c d).inv ≫ a ◁ (braid b c).hom ▷ d ≫ a ◁ (α_ c b d).hom ≫
    (α_ a c (b ⊗ d)).inv

/-- Morphisms of free modules slide through two inverse crossings. -/
theorem crossing_slide (a c : FreeModule (centralOf L)) {b b' d d' : FreeModule (centralOf L)}
    (h : (braid b c).hom ≫ (braid c b).hom = 𝟙 (b ⊗ c)) (f : b ⟶ b') (g : d ⟶ d') :
    crossing L a b c d ≫ (a ⊗ c) ◁ (f ⊗ₘ g) ≫ crossing L a c b' d' = (a ◁ f ⊗ₘ c ◁ g) := by
  calc _ = 𝟙 _ ⊗≫ a ◁ (braid b c).hom ▷ d ⊗≫ a ◁ c ◁ f ▷ d ⊗≫
        a ◁ ((c ⊗ b') ◁ g ≫ (braid c b').hom ▷ d') ⊗≫ 𝟙 _ := by
        rw [tensorHom_def]
        simp only [crossing]
        monoidal
    _ = 𝟙 _ ⊗≫ a ◁ ((braid b c).hom ≫ c ◁ f ≫ (braid c b').hom) ▷ d ⊗≫
        a ◁ (b' ⊗ c) ◁ g ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        monoidal
    _ = _ := by
        rw [braid_naturality_right, reassoc_of% h, tensorHom_def]
        monoidal

/-- Sliding through two crossings, followed by products of the factors. -/
theorem crossing_comp {a c b d b' d' e k k' r u w : FreeModule (centralOf L)}
    (h : (braid b c).hom ≫ (braid c b).hom = 𝟙 (b ⊗ c)) {f : b ⟶ b'} {g : d ⟶ d'} (m₁ : a ⊗ c ⟶ e)
    {m₂ : b ⊗ d ⟶ k} {m₂' : b' ⊗ d' ⟶ k'} {t : k ⟶ k'} (ht : m₂ ≫ t = (f ⊗ₘ g) ≫ m₂')
    {n : e ⊗ k' ⟶ r} {p : a ⊗ b' ⟶ u} {q : c ⊗ d' ⟶ w} {s : u ⊗ w ⟶ r}
    (hs : crossing L a c b' d' ≫ (p ⊗ₘ q) ≫ s = (m₁ ⊗ₘ m₂') ≫ n) :
    crossing L a b c d ≫ (m₁ ⊗ₘ m₂) ≫ e ◁ t ≫ n = ((a ◁ f ≫ p) ⊗ₘ (c ◁ g ≫ q)) ≫ s := by
  calc _ = crossing L a b c d ≫ (m₁ ⊗ₘ (m₂ ≫ t)) ≫ n := by
        rw [tensorHom_comp_whiskerLeft_assoc]
    _ = (crossing L a b c d ≫ (a ⊗ c) ◁ (f ⊗ₘ g) ≫ crossing L a c b' d') ≫ (p ⊗ₘ q) ≫ s := by
        rw [ht, Category.assoc, Category.assoc, hs, whiskerLeft_comp_tensorHom_assoc]
    _ = _ := by
        rw [crossing_slide L a c h, tensorHom_comp_tensorHom_assoc]

/-- The free module functor preserves whiskering on the left. -/
theorem free_map_whiskerLeft (X : Q) {Y Z : Q} (f : Y ⟶ Z) :
    (free (centralOf L)).map (X ◁ f) = (free (centralOf L)).obj X ◁ (free (centralOf L)).map f :=
  ((Category.id_comp _).symm.trans
    (Functor.LaxMonoidal.μ_natural_right (free (centralOf L)) X f).symm).trans (Category.comp_id _)

/-- The free module functor preserves whiskering on the right. -/
theorem free_map_whiskerRight {X Y : Q} (f : X ⟶ Y) (Z : Q) :
    (free (centralOf L)).map (f ▷ Z) = (free (centralOf L)).map f ▷ (free (centralOf L)).obj Z :=
  ((Category.id_comp _).symm.trans
    (Functor.LaxMonoidal.μ_natural_left (free (centralOf L)) f Z).symm).trans (Category.comp_id _)

/-- The crossing of free modules is that of their generators. -/
theorem free_map_tensorμ (A B C D : Q) :
    (free (centralOf L)).map (tensorμ A B C D) = crossing L ⟨A⟩ ⟨B⟩ ⟨C⟩ ⟨D⟩ := by
  simp only [tensorμ, Functor.map_comp, free_map_whiskerLeft, free_map_whiskerRight]
  rfl

variable {B : Type u'} [Category.{v'} B] [MonoidalCategory B] [BraidedCategory B]
  {S T : B ⥤ Q} [S.Braided] [T.Monoidal]
  (θ : S ⋙ free (centralOf L) ≅ T ⋙ free (centralOf L))

/-- The free module on `S x ⊗ T y` is that on `S (x ⊗ y)`. -/
def combine (x y : B) :
    (free (centralOf L)).obj (S.obj x ⊗ T.obj y) ⟶ (free (centralOf L)).obj (S.obj (x ⊗ y)) :=
  (free (centralOf L)).obj (S.obj x) ◁ θ.inv.app y ≫ (free (centralOf L)).map (μ S x y)

variable [NatTrans.IsMonoidal θ.hom]

/-- The inverse of a monoidal comparison is compatible with tensor products. -/
theorem map_μ_comp_inv (y y' : B) :
    (free (centralOf L)).map (μ T y y') ≫ θ.inv.app (y ⊗ y') =
      (θ.inv.app y ⊗ₘ θ.inv.app y') ≫ (free (centralOf L)).map (μ S y y') := by
  have h := NatTrans.IsMonoidal.tensor (τ := θ.inv) y y'
  rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ] at h
  exact ((Category.id_comp _).symm.trans (Category.assoc _ _ _).symm).trans (h.trans
    (congrArg _ (Category.id_comp _)))

/-- The free module functor preserves tensor products of morphisms. -/
theorem free_map_tensorHom {X X' Y Y' : Q} (f : X ⟶ X') (g : Y ⟶ Y') :
    (free (centralOf L)).map (f ⊗ₘ g) = (free (centralOf L)).map f ⊗ₘ (free (centralOf L)).map g :=
  ((Category.id_comp _).symm.trans
    (Functor.LaxMonoidal.μ_natural (free (centralOf L)) f g).symm).trans (Category.comp_id _)

/-- The identification of free modules is compatible with tensor products. -/
theorem combine_tensor (h : ∀ x y, (β_ (T.obj y) (S.obj x)).hom ≫ (β_ (S.obj x) (T.obj y)).hom =
    𝟙 _) (x y x' y' : B) :
    (free (centralOf L)).map (tensorμ (S.obj x) (T.obj y) (S.obj x') (T.obj y') ≫
        (μ S x x' ⊗ₘ μ T y y')) ≫ combine L θ (x ⊗ x') (y ⊗ y') ≫
          (free (centralOf L)).map (S.map (tensorμ x x' y y')) =
      (combine L θ x y ⊗ₘ combine L θ x' y') ≫
        (free (centralOf L)).map (μ S (x ⊗ y) (x' ⊗ y')) := by
  have hb : (braid ((free (centralOf L)).obj (T.obj y)) ((free (centralOf L)).obj (S.obj x'))).hom ≫
      (braid ((free (centralOf L)).obj (S.obj x')) ((free (centralOf L)).obj (T.obj y))).hom =
        𝟙 _ :=
    ((free (centralOf L)).map_comp _ _).symm.trans
      ((congrArg _ (h x' y)).trans ((free (centralOf L)).map_id _))
  have hs := congrArg (free (centralOf L)).map (tensorμ_comp_μ_tensorHom_μ_comp_μ S x x' y y')
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, free_map_tensorμ, free_map_tensorHom,
    free_map_tensorHom] at hs
  have key := crossing_comp L hb _ (map_μ_comp_inv L θ y y') hs
  rw [Functor.map_comp (free (centralOf L)) (μ S (x ⊗ x') (y ⊗ y'))] at key
  rw [Functor.map_comp, free_map_tensorμ, free_map_tensorHom]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ _ ≫ ·) (Category.assoc _ _ _)).trans key)

/-- The morphism to the algebra that is given by a morphism of `B`. -/
def correspond {x y : B} (f : x ⊗ y ⟶ 𝟙_ B) : S.obj x ⊗ T.obj y ⟶ L :=
  homAlgebra L (S.obj x ⊗ T.obj y) (combine L θ x y ≫ (free (centralOf L)).map (S.map f ≫ η S))

omit [T.Monoidal] [NatTrans.IsMonoidal θ.hom] in
/-- The identification of free modules is natural. -/
theorem combine_natural {x x' y y' : B} (a : x ⟶ x') (b : y ⟶ y') :
    (free (centralOf L)).map (S.map a ⊗ₘ T.map b) ≫ combine L θ x' y' =
      combine L θ x y ≫ (free (centralOf L)).map (S.map (a ⊗ₘ b)) := by
  have h1 : (free (centralOf L)).map (T.map b) ≫ θ.inv.app y' =
      θ.inv.app y ≫ (free (centralOf L)).map (S.map b) := θ.inv.naturality b
  have h2 : ((free (centralOf L)).map (S.map a) ⊗ₘ (free (centralOf L)).map (T.map b)) ≫
      (free (centralOf L)).obj (S.obj x') ◁ θ.inv.app y' =
        (free (centralOf L)).obj (S.obj x) ◁ θ.inv.app y ≫
          ((free (centralOf L)).map (S.map a) ⊗ₘ (free (centralOf L)).map (S.map b)) := by
    rw [tensorHom_comp_whiskerLeft, h1]
    exact (whiskerLeft_comp_tensorHom _ _ _).symm
  have h3 : (free (centralOf L)).map (S.map a ⊗ₘ S.map b) ≫ (free (centralOf L)).map (μ S x' y') =
      (free (centralOf L)).map (μ S x y) ≫ (free (centralOf L)).map (S.map (a ⊗ₘ b)) := by
    rw [← Functor.map_comp, ← Functor.map_comp, Functor.LaxMonoidal.μ_natural]
  rw [free_map_tensorHom] at h3 ⊢
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h2).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) h3).trans (Category.assoc _ _ _).symm)))

omit [T.Monoidal] [NatTrans.IsMonoidal θ.hom] in
/-- The morphisms to the algebra are natural. -/
theorem correspond_natural {x x' y y' : B} (a : x ⟶ x') (b : y ⟶ y') (f : x' ⊗ y' ⟶ 𝟙_ B) :
    correspond L θ ((a ⊗ₘ b) ≫ f) = (S.map a ⊗ₘ T.map b) ≫ correspond L θ f := by
  rw [correspond, correspond, ← homAlgebra_map_comp, reassoc_of% combine_natural L θ a b]
  simp

/-- The unit of `B` gives the unit of the algebra. -/
theorem correspond_unit :
    (λ_ (𝟙_ Q)).inv ≫ (ε S ⊗ₘ ε T) ≫ correspond L θ (λ_ (𝟙_ B)).hom = MonObj.one := by
  have h1 : (free (centralOf L)).map (ε T) ≫ θ.inv.app (𝟙_ B) = (free (centralOf L)).map (ε S) := by
    have h := NatTrans.IsMonoidal.unit (τ := θ.inv)
    rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε] at h
    exact (congrArg (· ≫ _) (Category.id_comp _).symm).trans (h.trans (Category.id_comp _))
  have h2 : ((free (centralOf L)).map (ε S) ⊗ₘ (free (centralOf L)).map (ε T)) ≫
      (free (centralOf L)).obj (S.obj (𝟙_ B)) ◁ θ.inv.app (𝟙_ B) =
        ((free (centralOf L)).map (ε S) ⊗ₘ (free (centralOf L)).map (ε S)) := by
    rw [tensorHom_comp_whiskerLeft, h1]
  have h3 : (free (centralOf L)).map (ε S ⊗ₘ ε T) ≫ combine L θ (𝟙_ B) (𝟙_ B) =
      (free (centralOf L)).map ((ε S ⊗ₘ ε S) ≫ μ S (𝟙_ B) (𝟙_ B)) := by
    rw [free_map_tensorHom, Functor.map_comp, free_map_tensorHom]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h2)
  rw [correspond, ← homAlgebra_map_comp, ← homAlgebra_map_comp, ← homAlgebra_id, reassoc_of% h3,
    ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_id]
  congr 2
  rw [tensorHom_def']
  simp only [Category.assoc]
  rw [← Functor.LaxMonoidal.left_unitality_assoc]
  simp

/-- Products of morphisms of `B` give products in the algebra. -/
theorem correspond_tensor (h : ∀ x y, (β_ (T.obj y) (S.obj x)).hom ≫ (β_ (S.obj x) (T.obj y)).hom =
    𝟙 _) {x x' y y' : B} (f : x ⊗ y ⟶ 𝟙_ B) (g : x' ⊗ y' ⟶ 𝟙_ B) :
    tensorμ (S.obj x) (T.obj y) (S.obj x') (T.obj y') ≫ (μ S x x' ⊗ₘ μ T y y') ≫
        correspond L θ (tensorμ x x' y y' ≫ (f ⊗ₘ g) ≫ (λ_ (𝟙_ B)).hom) =
      (correspond L θ f ⊗ₘ correspond L θ g) ≫ MonObj.mul := by
  have h1 : (free (centralOf L)).map (tensorμ (S.obj x) (T.obj y) (S.obj x') (T.obj y') ≫
      (μ S x x' ⊗ₘ μ T y y')) ≫ combine L θ (x ⊗ x') (y ⊗ y') ≫
        (free (centralOf L)).map (S.map (tensorμ x x' y y')) =
      δ (free (centralOf L)) _ _ ≫ (combine L θ x y ⊗ₘ combine L θ x' y') ≫
        μ (free (centralOf L)) _ _ ≫ (free (centralOf L)).map (μ S (x ⊗ y) (x' ⊗ y')) :=
    (combine_tensor L θ h x y x' y').trans ((Category.id_comp _).trans
      (congrArg (_ ≫ ·) (Category.id_comp _))).symm
  rw [correspond, correspond, correspond, ← homAlgebra_tensorHom, ← homAlgebra_map_comp,
    ← homAlgebra_map_comp]
  congr 1
  rw [← tensorHom_comp_tensorHom_assoc, Functor.LaxMonoidal.μ_natural_assoc]
  simp only [Functor.map_comp, Category.assoc] at h1 ⊢
  rw [reassoc_of% h1]
  simp only [← Functor.map_comp]
  congr 4
  rw [← Functor.LaxMonoidal.μ_natural_assoc, ← tensorHom_comp_tensorHom_assoc, tensorHom_def (η S),
    Category.assoc, leftUnitor_naturality, Functor.LaxMonoidal.left_unitality]
  simp

omit [T.Monoidal] [NatTrans.IsMonoidal θ.hom] in
/-- Every morphism to the algebra is given by exactly one morphism of `B`, if this holds for the
images of `S`. -/
theorem bijective_correspond (hS : ∀ z : B, Function.Bijective
    fun f : z ⟶ 𝟙_ B => S.map f ≫ η S ≫ MonObj.one (X := L)) (x y : B) :
    Function.Bijective fun f : x ⊗ y ⟶ 𝟙_ B => correspond L θ f := by
  have h1 : IsIso ((free (centralOf L)).obj (S.obj x) ◁ θ.inv.app y) := inferInstance
  have h2 : IsIso ((free (centralOf L)).map (μ S x y)) := inferInstance
  have : IsIso (combine L θ x y) := IsIso.comp_isIso' h1 h2
  have hf (f : x ⊗ y ⟶ 𝟙_ B) : homAlgebra L (S.obj (x ⊗ y))
      ((free (centralOf L)).map (S.map f ≫ η S)) = S.map f ≫ η S ≫ MonObj.one (X := L) := by
    rw [← Category.comp_id ((free (centralOf L)).map _), homAlgebra_map_comp, homAlgebra_id,
      Category.assoc]
  refine ⟨fun f g h => (hS _).1 ?_, fun g => ?_⟩
  · have h1 := (cancel_epi (combine L θ x y)).1 ((homAlgebra L _).injective h)
    change S.map f ≫ η S ≫ _ = S.map g ≫ η S ≫ _
    rw [← hf, ← hf, h1]
  · obtain ⟨f, h⟩ := (hS (x ⊗ y)).2
      (homAlgebra L _ (inv (combine L θ x y) ≫ (homAlgebra L _).symm g))
    refine ⟨f, ?_⟩
    have h1 := (homAlgebra L _).injective ((hf f).trans h)
    change homAlgebra L _ _ = g
    rw [h1, IsIso.hom_inv_id_assoc, Equiv.apply_symm_apply]

include θ in
/-- An algebra over which the values of `S` and `T` agree is the pairing algebra. -/
theorem isPairingAlgebra_of_natIso
    (h : ∀ x y, (β_ (T.obj y) (S.obj x)).hom ≫ (β_ (S.obj x) (T.obj y)).hom = 𝟙 _)
    (hS : ∀ z : B, Function.Bijective fun f : z ⟶ 𝟙_ B => S.map f ≫ η S ≫ MonObj.one (X := L))
    (hL : ∀ {Z : Q} (u v : L ⟶ Z),
      (∀ (x y : B) (g : S.obj x ⊗ T.obj y ⟶ L), g ≫ u = g ≫ v) → u = v) :
    IsPairingAlgebra (S.prod T ⋙ tensor Q) L := by
  refine ⟨fun x y => Equiv.ofBijective _ (bijective_correspond L θ hS x y),
    fun a b f => correspond_natural L θ a b f, ?_, fun f g => ?_, fun u v huv => hL u v ?_⟩
  · rw [Functor.LaxMonoidal.comp_ε, Category.assoc]
    exact correspond_unit L θ
  · rw [Functor.LaxMonoidal.comp_μ, Category.assoc]
    exact correspond_tensor L θ h f g
  · intro x y g
    obtain ⟨f, rfl⟩ := (bijective_correspond L θ hS x y).2 g
    exact huv x y f

end FreeModule

end Published3.Links.GluingAlgebra
