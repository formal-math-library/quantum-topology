/-
The pairing of two states of a triangle in every order of its corners.
-/
import Canon.Lemmas.StateSum.Resolution
import Canon.Lemmas.StateSum.Rotation

/-!
# States of a triangle in every order of its corners

The pairing of two states of a triangle under the trace does not change when they are turned into
states for another order of the corners.

## Main results

* `StateSum.EdgeObjects.tr_toOrder_comp`: the pairing of two states in any order.
* `StateSum.tr_eqToHom_comp`: the pairing along identifications of the objects.
-/

open CategoryTheory MonoidalCategory

universe u u₁ v₁ w

namespace StateSum

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k}

namespace EdgeObjects

variable {V : Type w} (O : EdgeObjects tr V)
  (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))

include hcyc

theorem tr_swapFirst_comp {x y z : V} (h : x ≠ y) (t t' : O.TriState y x z) :
    tr (O.obj x z) ((O.swapFirst h t).1 ≫ (O.swapFirst h t').2) =
      tr (O.obj y z) (t'.1 ≫ t.2) :=
  ((O.dual x y h).tr_comp_bendR hcyc _ _).trans (by rw [swapFirst, TraceDual.symm_bendR_unbendR])

theorem tr_swapLast_comp {x y z : V} (h : y ≠ z) (t t' : O.TriState x z y) :
    tr (O.obj x z) ((O.swapLast h t).1 ≫ (O.swapLast h t').2) =
      tr (O.obj x y) (t'.1 ≫ t.2) :=
  ((O.dual y z h).tr_comp_bendL hcyc _ _).trans (by rw [swapLast, TraceDual.symm_bendL_unbendL])

/-- Two states that have a symmetric pairing keep it in every order of the corners. -/
theorem tr_toOrder_comp [LinearOrder V] (t t' : ∀ x y z, x < y → y < z → O.TriState x y z)
    {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {δ : k}
    (h : ∀ a b c (ha : a < b) (hb : b < c), ({a, b, c} : Set V) = {x, y, z} →
      tr (O.obj a c) ((t a b c ha hb).1 ≫ (t' a b c ha hb).2) = δ ∧
        tr (O.obj a c) ((t' a b c ha hb).1 ≫ (t a b c ha hb).2) = δ) :
    tr (O.obj x z) ((O.toOrder t x y z hxy hxz hyz).1 ≫ (O.toOrder t' x y z hxy hxz hyz).2) =
      δ := by
  unfold toOrder
  split_ifs
  · exact (h _ _ _ _ _ rfl).1
  · rw [O.tr_swapLast_comp hcyc]
    exact (h _ _ _ _ _ (by ext; simp; tauto)).2
  · rw [O.tr_swapLast_comp hcyc, O.tr_swapFirst_comp hcyc]
    exact (h _ _ _ _ _ (by ext; simp; tauto)).1
  · rw [O.tr_swapFirst_comp hcyc]
    exact (h _ _ _ _ _ (by ext; simp; tauto)).2
  · rw [O.tr_swapFirst_comp hcyc, O.tr_swapLast_comp hcyc]
    exact (h _ _ _ _ _ (by ext; simp; tauto)).1
  · rw [O.tr_swapFirst_comp hcyc, O.tr_swapLast_comp hcyc, O.tr_swapFirst_comp hcyc]
    exact (h _ _ _ _ _ (by ext; simp; tauto)).2

end EdgeObjects

theorem tr_eqToHom_comp {a b c a' b' c' : C} (ha : a' = a) (hb : b' = b) (hc : c' = c)
    (x : b ⟶ a ⊗ c) (y : a ⊗ c ⟶ b) :
    tr b' ((eqToHom hb ≫ x ≫ (eqToHom ha.symm ⊗ₘ eqToHom hc.symm)) ≫
      (eqToHom ha ⊗ₘ eqToHom hc) ≫ y ≫ eqToHom hb.symm) = tr b (x ≫ y) := by
  subst ha hb hc
  simp

end StateSum
