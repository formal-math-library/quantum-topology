/-
Commuting actions and the endomorphisms given by the points of an algebra.
-/
import Canon.Lemmas.TensorCat.Gauging.Monodromy

/-!
# Commuting actions and points

Two commuting right actions `a` of `A` and `b` of `B` on an object `M` make one action of the
algebra `A ⊗ B`.  A point `e : 𝟙 ⟶ B` of an algebra acting on `M` gives an endomorphism of `M`;
this carries products of points to composites.

## Main definitions

* `TensorCat.Gauging.pairAct a b`: the action of `A ⊗ B`.
* `TensorCat.Gauging.evalAt c e`: the endomorphism of a point.
* `TensorCat.Gauging.mulPoint e q`: a point multiplied into a morphism with values in an algebra.
-/

open CategoryTheory MonoidalCategory BraidedCategory MonObj

universe v u

namespace TensorCat.Gauging

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Point

variable {B : C} [MonObj B] {M : C}

/-- The endomorphism of `M` by which a point of `B` acts. -/
def evalAt (c : M ⊗ B ⟶ M) (e : 𝟙_ C ⟶ B) : M ⟶ M :=
  (ρ_ M).inv ≫ M ◁ e ≫ c

/-- A point of `B` multiplied on the left into a morphism with values in `B`. -/
def mulPoint {X : C} (e : 𝟙_ C ⟶ B) (q : X ⟶ B) : X ⟶ B :=
  (λ_ X).inv ≫ (e ⊗ₘ q) ≫ μ[B]

variable {c : M ⊗ B ⟶ M}

/-- The unit point acts as the identity. -/
theorem evalAt_one (hc : IsRightAction c) : evalAt c η[B] = 𝟙 M := by
  rw [evalAt, hc.act_one, Iso.inv_hom_id]

/-- Acting by a point and then by `q` is acting by their product. -/
theorem evalAt_whiskerRight_act (hc : IsRightAction c) {X : C} (e : 𝟙_ C ⟶ B) (q : X ⟶ B) :
    evalAt c e ▷ X ≫ M ◁ q ≫ c = M ◁ mulPoint e q ≫ c := by
  have h1 : c ▷ B ≫ c = (α_ M B B).hom ≫ M ◁ μ[B] ≫ c := by
    rw [hc.act_mul, Iso.hom_inv_id_assoc]
  calc
    _ = (ρ_ M).inv ▷ X ≫ (M ◁ e) ▷ X ≫ (c ▷ X ≫ M ◁ q) ≫ c := by
      simp [evalAt]
    _ = (ρ_ M).inv ▷ X ≫ (M ◁ e) ▷ X ≫ (M ⊗ B) ◁ q ≫ c ▷ B ≫ c := by
      rw [← whisker_exchange]; simp only [Category.assoc]
    _ = M ◁ ((λ_ X).inv ≫ (e ▷ X ≫ B ◁ q) ≫ μ[B]) ≫ c := by
      rw [h1]
      monoidal
    _ = _ := by rw [← tensorHom_def]; rfl

/-- The endomorphisms of two points compose to that of their product. -/
theorem evalAt_comp_evalAt (hc : IsRightAction c) (e f : 𝟙_ C ⟶ B) :
    evalAt c e ≫ evalAt c f = evalAt c (mulPoint e f) := by
  have h := evalAt_whiskerRight_act hc e f
  conv_lhs => arg 2; rw [evalAt]
  rw [rightUnitor_inv_naturality_assoc, h]
  rfl

omit [MonObj B] in
/-- The endomorphisms of points commute with morphisms that commute with the actions. -/
theorem evalAt_naturality {N : C} {d : N ⊗ B ⟶ N} {f : M ⟶ N} (hf : c ≫ f = f ▷ B ≫ d)
    (e : 𝟙_ C ⟶ B) : evalAt c e ≫ f = f ≫ evalAt d e := by
  rw [evalAt, evalAt, Category.assoc, Category.assoc, hf, whisker_exchange_assoc,
    rightUnitor_inv_naturality_assoc]

end Point

section Pair

variable [BraidedCategory C] {A B M : C}

/-- The action of `A ⊗ B` made of an action of `A` and an action of `B`. -/
def pairAct (a : M ⊗ A ⟶ M) (b : M ⊗ B ⟶ M) : M ⊗ (A ⊗ B) ⟶ M :=
  (α_ M A B).inv ≫ a ▷ B ≫ b

omit [BraidedCategory C] in
/-- A morphism that commutes with two actions commutes with their pair. -/
theorem pairAct_naturality {N : C} {a : M ⊗ A ⟶ M} {b : M ⊗ B ⟶ M} {a' : N ⊗ A ⟶ N}
    {b' : N ⊗ B ⟶ N} {f : M ⟶ N} (ha : a ≫ f = f ▷ A ≫ a') (hb : b ≫ f = f ▷ B ≫ b') :
    pairAct a b ≫ f = f ▷ (A ⊗ B) ≫ pairAct a' b' := by
  simp only [pairAct, Category.assoc]
  rw [hb, ← comp_whiskerRight_assoc, ha, comp_whiskerRight_assoc,
    ← associator_inv_naturality_left_assoc]

variable [MonObj A] [MonObj B] {a : M ⊗ A ⟶ M} {b : M ⊗ B ⟶ M}

omit [BraidedCategory C] [MonObj A] in
/-- An action of `A`, by the first inclusion into `A ⊗ B`, through the pair. -/
theorem whiskerLeft_inl_pairAct (hb : IsRightAction b) :
    M ◁ ((ρ_ A).inv ≫ A ◁ η[B]) ≫ pairAct a b = a := by
  calc
    _ = (ρ_ (M ⊗ A)).inv ≫ ((M ⊗ A) ◁ η[B] ≫ a ▷ B) ≫ b := by
      rw [pairAct]; monoidal
    _ = (ρ_ (M ⊗ A)).inv ≫ a ▷ 𝟙_ C ≫ M ◁ η[B] ≫ b := by
      rw [whisker_exchange]; simp only [Category.assoc]
    _ = _ := by rw [hb.act_one]; simp

omit [BraidedCategory C] [MonObj B] in
/-- An action of `B`, by the second inclusion into `A ⊗ B`, through the pair. -/
theorem whiskerLeft_inr_pairAct (ha : IsRightAction a) :
    M ◁ ((λ_ B).inv ≫ η[A] ▷ B) ≫ pairAct a b = b := by
  calc
    _ = (ρ_ M).inv ▷ B ≫ (M ◁ η[A] ≫ a) ▷ B ≫ b := by
      rw [pairAct]; monoidal
    _ = _ := by rw [ha.act_one]; simp

omit [BraidedCategory C] in
/-- The unit of `A ⊗ B` acts as the identity through the pair. -/
theorem pairAct_one (ha : IsRightAction a) (hb : IsRightAction b) :
    M ◁ ((λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[B])) ≫ pairAct a b = (ρ_ M).hom := by
  calc
    _ = M ◁ η[B] ≫ (M ◁ ((λ_ B).inv ≫ η[A] ▷ B) ≫ pairAct a b) := by
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, tensorHom_def']
      congr 2
      rw [leftUnitor_inv_naturality_assoc]
    _ = _ := by rw [whiskerLeft_inr_pairAct ha, hb.act_one]

/-- Two actions that commute make an action of the tensor product algebra. -/
theorem pairAct_mul (ha : IsRightAction a) (hb : IsRightAction b)
    (hab : b ▷ A ≫ a = ((α_ M B A).hom ≫ M ◁ (β_ B A).hom ≫ (α_ M A B).inv) ≫ a ▷ B ≫ b) :
    M ◁ (tensorμ A B A B ≫ (μ[A] ⊗ₘ μ[B])) ≫ pairAct a b =
      (α_ M (A ⊗ B) (A ⊗ B)).inv ≫ pairAct a b ▷ (A ⊗ B) ≫ pairAct a b := by
  have hR : (α_ M (A ⊗ B) (A ⊗ B)).inv ≫ pairAct a b ▷ (A ⊗ B) ≫ pairAct a b =
      (α_ M (A ⊗ B) (A ⊗ B)).inv ≫ (α_ M A B).inv ▷ (A ⊗ B) ≫
        (α_ ((M ⊗ A) ⊗ B) A B).inv ≫ ((a ▷ B) ▷ A) ▷ B ≫ (b ▷ A ≫ a) ▷ B ≫ b := by
    rw [pairAct]; monoidal
  have hL : M ◁ (tensorμ A B A B ≫ (μ[A] ⊗ₘ μ[B])) ≫ pairAct a b =
      M ◁ tensorμ A B A B ≫ (α_ M (A ⊗ A) (B ⊗ B)).inv ≫
        ((α_ M A A).inv ▷ (B ⊗ B) ≫ (a ▷ A) ▷ (B ⊗ B) ≫ a ▷ (B ⊗ B)) ≫
          (α_ M B B).inv ≫ b ▷ B ≫ b := by
    calc
      _ = M ◁ tensorμ A B A B ≫ (α_ M (A ⊗ A) (B ⊗ B)).inv ≫
            (M ◁ μ[A]) ▷ (B ⊗ B) ≫ ((M ⊗ A) ◁ μ[B] ≫ a ▷ B) ≫ b := by
        rw [pairAct, tensorHom_def]; monoidal
      _ = M ◁ tensorμ A B A B ≫ (α_ M (A ⊗ A) (B ⊗ B)).inv ≫
            (M ◁ μ[A] ≫ a) ▷ (B ⊗ B) ≫ M ◁ μ[B] ≫ b := by
        rw [whisker_exchange]; simp only [comp_whiskerRight, Category.assoc]
      _ = _ := by
        rw [ha.act_mul, hb.act_mul]; simp only [comp_whiskerRight, Category.assoc]
  rw [hL, hR, hab]
  have h2 : ((a ▷ B) ▷ A) ▷ B ≫ ((α_ M B A).hom ≫ M ◁ (β_ B A).hom) ▷ B =
      ((α_ (M ⊗ A) B A).hom ≫ (M ⊗ A) ◁ (β_ B A).hom) ▷ B ≫ (a ▷ (A ⊗ B)) ▷ B := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, associator_naturality_left_assoc,
      ← whisker_exchange, Category.assoc]
  symm
  calc
    _ = (α_ M (A ⊗ B) (A ⊗ B)).inv ≫ (α_ M A B).inv ▷ (A ⊗ B) ≫ (α_ ((M ⊗ A) ⊗ B) A B).inv ≫
          (((a ▷ B) ▷ A) ▷ B ≫ ((α_ M B A).hom ≫ M ◁ (β_ B A).hom) ▷ B) ≫
            (α_ M A B).inv ▷ B ≫ (a ▷ B) ▷ B ≫ b ▷ B ≫ b := by
      simp only [comp_whiskerRight, Category.assoc]
    _ = _ := by
      rw [h2, tensorμ]
      monoidal

end Pair

end TensorCat.Gauging
