/-
The values of unions of 1-cells.
-/
import Canon.Lemmas.StatementNotions.Functional.Products

/-!
# Values of unions

Let `Z` be a symmetric monoidal homomorphism to linear categories, `d : o ⟶ o ⊗ o` a 1-cell of its
source and `p` an object of `Z o` whose exterior square is the value of `d`.  Two 1-cells out of
`o` have a union after `d`, and its value is the exterior product of the values.

## Main definitions

* `StatementNotions.Functional.union`, `unionValue`: the union and its value.

## Main results

* `StatementNotions.Functional.map_extHom_mulUnion`: the product of two morphisms to values.
-/

open CategoryTheory Bicategory CategoryTheory.FinSemisimpleLinCat
  CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

universe w₁ v₁ u₁ w v u

noncomputable section

namespace StatementNotions.Functional

variable {B : SymMonBicat.{w₁, v₁, u₁}} {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  (Z : SymmetricMonoidalHomomorphism B V.toSymMonBicat) (P : BalancedPseudomonoid B)
  {o a b c a' b' : B.carrier}

/-- The union of two 1-cells, after a diagonal. -/
abbrev union (d : o ⟶ B.monoidal.tensorObj o o) (f : o ⟶ a) (g : o ⟶ b) :
    o ⟶ B.monoidal.tensorObj a b :=
  d ≫ B.monoidal.tensorHom f g

variable {d : o ⟶ B.monoidal.tensorObj o o} {p : (linear Z).obj o}
  (θ : ext Z p p ≅ point (linear Z) p d)

/-- The value of a union is the exterior product of the values. -/
def unionValue (f : o ⟶ a) (g : o ⟶ b) :
    ext Z (point (linear Z) p f) (point (linear Z) p g) ≅ point (linear Z) p (union d f g) :=
  (extMap Z f g p p).symm ≪≫ (image (linear Z) (B.monoidal.tensorHom f g)).functor.mapIso θ ≪≫
    (pointComp (linear Z) p d (B.monoidal.tensorHom f g)).symm

/-- The value of a union respects 2-cells. -/
@[reassoc]
theorem extHom_unionValue {f f' : o ⟶ a} {g g' : o ⟶ b} (η : f ⟶ f') (ξ : g ⟶ g') :
    extHom Z (cell (linear Z) p η) (cell (linear Z) p ξ) ≫ (unionValue Z θ f' g').hom =
      (unionValue Z θ f g).hom ≫ cell (linear Z) p (d ◁ B.monoidal.tensor.map₂ (η ×ₘ ξ)) := by
  have h₁ := cell_extMap Z η ξ p p
  have h₂ : extHom Z (cell (linear Z) p η) (cell (linear Z) p ξ) ≫ (extMap Z f' g' p p).inv =
      (extMap Z f g p p).inv ≫ cell (linear Z) (ext Z p p) (B.monoidal.tensor.map₂ (η ×ₘ ξ)) := by
    rw [Iso.comp_inv_eq, Category.assoc, h₁, Iso.inv_hom_id_assoc]
  simp only [unionValue, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, cell_whiskerLeft,
    Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% h₂, map_cell_assoc]

/-- The 2-cell from a union with 1-cells behind it to the union of the composites. -/
def unionComp (d : o ⟶ B.monoidal.tensorObj o o) (f : o ⟶ a) (g : o ⟶ b) (h : a ⟶ P.carrier)
    (l : b ⟶ P.carrier) : union d f g ≫ prod P h l ⟶ union d (f ≫ h) (g ≫ l) ≫ P.mul :=
  let t : B.monoidal.tensorHom f g ≫ B.monoidal.tensorHom h l ≅
    B.monoidal.tensorHom (f ≫ h) (g ≫ l) := tensorator B.monoidal.tensor f h g l
  (α_ _ _ _).inv ≫ ((α_ _ _ _).hom ≫ d ◁ t.hom) ▷ P.mul

theorem prodValue_unionValue (f : o ⟶ a) (g : o ⟶ b) (h : a ⟶ P.carrier) (l : b ⟶ P.carrier) :
    (prodValue Z P h l (point (linear Z) p f) (point (linear Z) p g)).hom ≫
        (image (linear Z) P.mul).functor.map (extHom Z (pointComp (linear Z) p f h).inv
          (pointComp (linear Z) p g l).inv ≫ (unionValue Z θ (f ≫ h) (g ≫ l)).hom) ≫
          (pointComp (linear Z) p (union d (f ≫ h) (g ≫ l)) P.mul).inv =
      (image (linear Z) (prod P h l)).functor.map (unionValue Z θ f g).hom ≫
        (pointComp (linear Z) p (union d f g) (prod P h l)).inv ≫
          cell (linear Z) p (unionComp P d f g h l) := by
  let T := B.monoidal.tensorHom f g
  let T' := B.monoidal.tensorHom h l
  let t : T ≫ T' ≅ B.monoidal.tensorHom (f ≫ h) (g ≫ l) := tensorator B.monoidal.tensor f h g l
  have h₁ : (extMap Z h l (point (linear Z) p f) (point (linear Z) p g)).hom ≫
      extHom Z (pointComp (linear Z) p f h).inv (pointComp (linear Z) p g l).inv =
      (image (linear Z) T').functor.map (extMap Z f g p p).inv ≫
        (pointComp (linear Z) (ext Z p p) T T').inv ≫ cell (linear Z) (ext Z p p) t.hom ≫
          (extMap Z (f ≫ h) (g ≫ l) p p).hom := by
    have h₂ := extMap_comp Z f h g l p p
    have h₃ : extHom Z (pointComp (linear Z) p f h).hom (pointComp (linear Z) p g l).hom ≫
        extHom Z (pointComp (linear Z) p f h).inv (pointComp (linear Z) p g l).inv = 𝟙 _ := by
      rw [← extHom_comp, Iso.hom_inv_id, Iso.hom_inv_id, extHom_id]
    have h₄ := congrArg (· ≫ extHom Z (pointComp (linear Z) p f h).inv
      (pointComp (linear Z) p g l).inv) h₂
    simp only [Category.assoc, h₃, Category.comp_id] at h₄
    rw [← h₄]
    simp [T, T', ← Functor.map_comp_assoc]
  have h₂ : (image (linear Z) T').functor.map ((image (linear Z) T).functor.map θ.hom) ≫
      (pointComp (linear Z) (point (linear Z) p d) T T').inv ≫ cell (linear Z) _ t.hom =
        (pointComp (linear Z) (ext Z p p) T T').inv ≫ cell (linear Z) (ext Z p p) t.hom ≫
          (image (linear Z) (B.monoidal.tensorHom (f ≫ h) (g ≫ l))).functor.map θ.hom := by
    rw [← map_cell, Iso.eq_inv_comp, ← map_pointComp_assoc, Iso.hom_inv_id_assoc]
  simp only [unionComp, unionValue, cell_comp, cell_whiskerLeft, cell_whiskerRight,
    cell_associator_hom, cell_associator_inv, prodValue, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Category.assoc, Iso.inv_hom_id_assoc, map_pointComp_assoc]
  refine congrArg (_ ≫ ·) ?_
  simp only [← Functor.map_comp_assoc]
  refine congrArg (fun t => (image (linear Z) P.mul).functor.map t ≫ _) ?_
  rw [reassoc_of% h₁, Iso.hom_inv_id_assoc]
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
  simp only [← Functor.map_comp_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [Functor.map_comp, Category.assoc]
  exact congrArg (_ ≫ ·) (by simpa using congrArg (· ≫ _) h₂.symm)

/-- The product of the values of two 1-cells, as a value. -/
def mulUnion (f : o ⟶ P.carrier) (g : o ⟶ P.carrier) : (image (linear Z) P.mul).functor.obj
    (ext Z (point (linear Z) p f) (point (linear Z) p g)) ≅
      point (linear Z) p (union d f g ≫ P.mul) :=
  (image (linear Z) P.mul).functor.mapIso (unionValue Z θ f g) ≪≫
    (pointComp (linear Z) p (union d f g) P.mul).symm

/-- The product of two morphisms to values, through the value of a union. -/
theorem map_extHom_mulUnion {f : o ⟶ a} {g : o ⟶ b} {h : a ⟶ P.carrier} {l : b ⟶ P.carrier}
    {f' g' : o ⟶ P.carrier} (η : f ≫ h ⟶ f') (ξ : g ≫ l ⟶ g') {x : (linear Z).obj a}
    {y : (linear Z).obj b} (φ : x ⟶ point (linear Z) p f) (ψ : y ⟶ point (linear Z) p g) :
    (prodValue Z P h l x y).hom ≫ (image (linear Z) P.mul).functor.map
        (extHom Z ((image (linear Z) h).functor.map φ ≫ (pointComp (linear Z) p f h).inv ≫
          cell (linear Z) p η) ((image (linear Z) l).functor.map ψ ≫
            (pointComp (linear Z) p g l).inv ≫ cell (linear Z) p ξ)) ≫ (mulUnion Z P θ f' g').hom =
      (image (linear Z) (prod P h l)).functor.map (extHom Z φ ψ ≫ (unionValue Z θ f g).hom) ≫
        (pointComp (linear Z) p (union d f g) (prod P h l)).inv ≫
          cell (linear Z) p (unionComp P d f g h l ≫
            (d ◁ B.monoidal.tensor.map₂ (η ×ₘ ξ)) ▷ P.mul) := by
  have h₁ := prodValue_unionValue Z P θ f g h l
  have h₂ := map_prodValue Z P h l φ ψ
  have h₃ := extHom_unionValue Z θ η ξ
  rw [extHom_comp, extHom_comp, cell_comp,
    Functor.map_comp (image (linear Z) (prod P h l)).functor, Category.assoc, ← reassoc_of% h₁,
    reassoc_of% h₂]
  simp only [mulUnion, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.map_comp,
    Category.assoc, cell_whiskerRight, Iso.inv_hom_id_assoc]
  simp only [← Functor.map_comp_assoc, h₃]

end StatementNotions.Functional
