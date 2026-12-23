/-
Words of letters whose values in two homomorphisms correspond.
-/
import Canon.Lemmas.StatementNotions.Functional.Evaluation
import Canon.Lemmas.StatementNotions.Functional.Moves
import Canon.Lemmas.StatementNotions.Functional.Unions

/-!
# Systems of corresponding words

Two symmetric monoidal homomorphisms to linear categories are compared by words of letters: each
word has a value in both, and the morphisms from the two values to the values of 1-cells out of the
unit object correspond.  The correspondences respect morphisms of letters, changes of brackets and
exchanges in a first factor, and unions.

## Main definitions

* `StatementNotions.Functional.WordSystem`: a system of corresponding words.

## Main results

* `StatementNotions.Functional.WordSystem.along_mul`: products, under 1-cells to a pseudomonoid, of
  corresponding morphisms correspond.
-/

open CategoryTheory Bicategory CategoryTheory.FinSemisimpleLinCat
  CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

universe w₁ v₁ u₁ w v u t v₂ u₂

noncomputable section

namespace StatementNotions.Functional

variable {B : SymMonBicat.{w₁, v₁, u₁}} {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}

section

variable (Z : SymmetricMonoidalHomomorphism B V.toSymMonBicat) {a b c : B.carrier}

/-- The exterior product of two isomorphisms. -/
abbrev extIso {x x' : (linear Z).obj a} {y y' : (linear Z).obj b} (f : x ≅ x') (g : y ≅ y') :
    ext Z x y ≅ ext Z x' y' :=
  (tensorFunctor Z a b).functor.mapIso (V.pureIso f g)

/-- The image of an exterior product under a 1-cell of the first factor, with a given value. -/
def extWithin (s : a ⟶ b) {x : (linear Z).obj a} {x' : (linear Z).obj b}
    (κ : (image (linear Z) s).functor.obj x ≅ x') (y : (linear Z).obj c) :
    (image (linear Z) (B.monoidal.tensorHom s (𝟙 c))).functor.obj (ext Z x y) ≅ ext Z x' y :=
  extMap Z s (𝟙 c) x y ≪≫ extIso Z κ (unitIso Z y)

end

/-- Words of letters with values in two homomorphisms that correspond. -/
structure WordSystem (Z Z₀ : SymmetricMonoidalHomomorphism B V.toSymMonBicat)
    {d : B.monoidal.tensorUnit.unit ⟶
      B.monoidal.tensorObj B.monoidal.tensorUnit.unit B.monoidal.tensorUnit.unit}
    (θ : ext Z (generator Z) (generator Z) ≅ point (linear Z) (generator Z) d)
    (θ₀ : ext Z₀ (generator Z₀) (generator Z₀) ≅ point (linear Z₀) (generator Z₀) d)
    {c : B.carrier} {S : Type u₂} [Category.{v₂} S] (L : S ⥤ (linear Z).obj c)
    (L₀ : S ⥤ (linear Z₀).obj c) where
  /-- The words with the given values. -/
  Word (a : B.carrier) : (linear Z).obj a → (linear Z₀).obj a → Type t
  /-- The correspondence of the values. -/
  corr {a : B.carrier} {x : (linear Z).obj a} {x₀ : (linear Z₀).obj a} : Word a x x₀ →
    Correspondence (linear Z) (linear Z₀) (generator Z) (generator Z₀) x x₀
  /-- The word of one letter. -/
  letter (X : S) : Word c (L.obj X) (L₀.obj X)
  /-- The product of two words. -/
  mul {a b : B.carrier} {x : (linear Z).obj a} {x₀ : (linear Z₀).obj a} {y : (linear Z).obj b}
    {y₀ : (linear Z₀).obj b} : Word a x x₀ → Word b y y₀ →
      Word (B.monoidal.tensorObj a b) (ext Z x y) (ext Z₀ x₀ y₀)
  carries_letter {X Y : S} (g : X ⟶ Y) {a : B.carrier} {x : (linear Z).obj a}
    {x₀ : (linear Z₀).obj a} (w : Word a x x₀) : (corr (mul (letter X) w)).Carries
      (corr (mul (letter Y) w)) (extHom Z (L.map g) (𝟙 x)) (extHom Z₀ (L₀.map g) (𝟙 x₀))
  moves_assoc {a b c e : B.carrier} {x : (linear Z).obj a} {x₀ : (linear Z₀).obj a}
    {y : (linear Z).obj b} {y₀ : (linear Z₀).obj b} {z : (linear Z).obj c} {z₀ : (linear Z₀).obj c}
    {r : (linear Z).obj e} {r₀ : (linear Z₀).obj e} (w : Word a x x₀) (w' : Word b y y₀)
    (w'' : Word c z z₀) (v : Word e r r₀) : (corr (mul (mul (mul w w') w'') v)).Moves
      (corr (mul (mul w (mul w' w'')) v)) (B.monoidal.tensorHom (B.monoidal.assocApp a b c) (𝟙 e))
        (extWithin Z _ (extAssoc Z x y z) r) (extWithin Z₀ _ (extAssoc Z₀ x₀ y₀ z₀) r₀)
  moves_braid {a b e : B.carrier} {x : (linear Z).obj a} {x₀ : (linear Z₀).obj a}
    {y : (linear Z).obj b} {y₀ : (linear Z₀).obj b} {r : (linear Z).obj e} {r₀ : (linear Z₀).obj e}
    (w : Word a x x₀) (w' : Word b y y₀) (v : Word e r r₀) : (corr (mul (mul w w') v)).Moves
      (corr (mul (mul w' w) v))
        (B.monoidal.tensorHom (B.symmetric.braiding.bApp a b) (𝟙 e))
          (extWithin Z _ (extBraid Z x y) r) (extWithin Z₀ _ (extBraid Z₀ x₀ y₀) r₀)
  union_eq {a b : B.carrier} {x : (linear Z).obj a} {x₀ : (linear Z₀).obj a} {y : (linear Z).obj b}
    {y₀ : (linear Z₀).obj b} (w : Word a x x₀) (v : Word b y y₀)
    {f : B.monoidal.tensorUnit.unit ⟶ a} {g : B.monoidal.tensorUnit.unit ⟶ b}
    (φ : x ⟶ point (linear Z) (generator Z) f) (ψ : y ⟶ point (linear Z) (generator Z) g) :
    (corr (mul w v)).equiv (union d f g) (extHom Z φ ψ ≫ (unionValue Z θ f g).hom) =
      extHom Z₀ ((corr w).equiv f φ) ((corr v).equiv g ψ) ≫ (unionValue Z₀ θ₀ f g).hom

variable {Z Z₀ : SymmetricMonoidalHomomorphism B V.toSymMonBicat} {P : BalancedPseudomonoid B}
  {d : B.monoidal.tensorUnit.unit ⟶
    B.monoidal.tensorObj B.monoidal.tensorUnit.unit B.monoidal.tensorUnit.unit}
  {θ : ext Z (generator Z) (generator Z) ≅ point (linear Z) (generator Z) d}
  {θ₀ : ext Z₀ (generator Z₀) (generator Z₀) ≅ point (linear Z₀) (generator Z₀) d}
  {c : B.carrier} {S : Type u₂} [Category.{v₂} S] {L : S ⥤ (linear Z).obj c}
  {L₀ : S ⥤ (linear Z₀).obj c} (W : WordSystem.{w₁, v₁, u₁, w, v, u, t} Z Z₀ θ θ₀ L L₀)

/-- Products of corresponding morphisms to values correspond. -/
theorem WordSystem.along_mul {a b : B.carrier} {x : (linear Z).obj a} {x₀ : (linear Z₀).obj a}
    {y : (linear Z).obj b} {y₀ : (linear Z₀).obj b} (w : W.Word a x x₀) (v : W.Word b y y₀)
    {h : a ⟶ P.carrier} {l : b ⟶ P.carrier} [IsLeftAdjoint h] [IsLeftAdjoint l]
    [IsLeftAdjoint (prod P h l)] {f g : B.monoidal.tensorUnit.unit ⟶ P.carrier}
    (φ : (image (linear Z) h).functor.obj x ⟶ point (linear Z) (generator Z) f)
    (ψ : (image (linear Z) l).functor.obj y ⟶ point (linear Z) (generator Z) g) :
    ((W.corr (W.mul w v)).along (prod P h l)).equiv (union d f g ≫ P.mul)
        ((prodValue Z P h l x y).hom ≫ (image (linear Z) P.mul).functor.map (extHom Z φ ψ) ≫
          (mulUnion Z P θ f g).hom) =
      (prodValue Z₀ P h l x₀ y₀).hom ≫ (image (linear Z₀) P.mul).functor.map
        (extHom Z₀ (((W.corr w).along h).equiv f φ) (((W.corr v).along l).equiv g ψ)) ≫
          (mulUnion Z₀ P θ₀ f g).hom := by
  obtain ⟨f', φ', η, rfl⟩ := exists_factor (linear Z) _ (Adjunction.ofIsLeftAdjoint h) φ
  obtain ⟨g', ψ', ξ, rfl⟩ := exists_factor (linear Z) _ (Adjunction.ofIsLeftAdjoint l) ψ
  have h₁ := map_extHom_mulUnion Z P θ η ξ φ' ψ'
  have h₂ := map_extHom_mulUnion Z₀ P θ₀ η ξ ((W.corr w).equiv f' φ') ((W.corr v).equiv g' ψ')
  have h₃ := ((W.corr w).along h).equiv_cell η
    ((image (linear Z) h).functor.map φ' ≫ (pointComp (linear Z) (generator Z) f' h).inv)
  have h₄ := ((W.corr v).along l).equiv_cell ξ
    ((image (linear Z) l).functor.map ψ' ≫ (pointComp (linear Z) (generator Z) g' l).inv)
  rw [Correspondence.push_map, Category.assoc, Category.assoc] at h₃ h₄
  rw [h₁, h₃, h₄, h₂, ← Category.assoc, Correspondence.equiv_cell, Correspondence.push_map,
    W.union_eq, Category.assoc]

end StatementNotions.Functional
