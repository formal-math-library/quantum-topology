/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.CategoryTheory.Shift.ShiftedHom

/-!
# Cup products with the classes of a closed subset

Let `t : O ⟶ K` be the restriction of the constant sheaf to a closed subset, so that the maps
`O ⟶ K⟦a⟧` are the classes of degree `a` on the subset. The cup product of such a class `y` with a
class `z` of a complex `N` on the subset is `y` followed by the map `K ⟶ N⟦i⟧` that extends `z`.

A class `γ` from `O` to the direct image of `O₀` restricts classes to a fibre, and restriction
respects cup products.

## Main definitions

* `SatakeTheory.IsClassCup`: a class is the cup product of two given ones.
* `SatakeTheory.IsFibreClass`: a class is the restriction of another to a fibre.

## Main results

* `SatakeTheory.IsClassCup.comp`: cup products are natural in the complex.
* `SatakeTheory.IsClassCup.comp_eq`: cup products restrict to a fibre.
-/

noncomputable section

open CategoryTheory

namespace SatakeTheory

variable {D : Type*} [Category* D] [HasShift D ℤ] {O K N N' : D} {t : O ⟶ K} {a i j : ℤ}

/-- The class `z'` is the cup product of `y`, a class on the closed subset with constant sheaf
`t : O ⟶ K`, with the class `z` of a complex `N` on it: `z` extends to `K`, and `z'` is `y` followed
by the extension. -/
def IsClassCup (t : O ⟶ K) (y : ShiftedHom O K a) (z : ShiftedHom O N i) (z' : ShiftedHom O N j)
    (h : i + a = j) : Prop :=
  ∃ g : ShiftedHom K N i, t ≫ g = z ∧ y.comp g h = z'

section

variable {y : ShiftedHom O K a} {z : ShiftedHom O N i} {z' z₁' z₂' : ShiftedHom O N j}
  {h : i + a = j}

/-- Cup products are unique where extensions are. -/
theorem IsClassCup.eq (H₁ : IsClassCup t y z z₁' h) (H₂ : IsClassCup t y z z₂' h)
    (ht : Function.Injective fun g : ShiftedHom K N i => t ≫ g) : z₁' = z₂' := by
  obtain ⟨g₁, h₁, rfl⟩ := H₁
  obtain ⟨g₂, h₂, rfl⟩ := H₂
  rw [ht (h₁.trans h₂.symm)]

/-- **Cup products are natural in the complex.** -/
theorem IsClassCup.comp (H : IsClassCup t y z z' h) {m l n : ℤ} (x : ShiftedHom N N' m)
    (hl : m + i = l) (hn : m + j = n) :
    IsClassCup t y (z.comp x hl) (z'.comp x hn) (by rw [← hl, ← hn, ← h, add_assoc]) := by
  obtain ⟨g, rfl, rfl⟩ := H
  refine ⟨g.comp x hl, ?_, ?_⟩
  · simp only [ShiftedHom.comp, Category.assoc]
  · exact (ShiftedHom.comp_assoc y g x h hl (by rw [← hn, ← h, add_assoc])).symm

end

section Fibre

variable {D₀ : Type*} [Category* D₀] [HasShift D₀ ℤ] (J : D₀ ⥤ D) [J.CommShift ℤ] {O₀ K₀ N₀ : D₀}
  {t₀ : O₀ ⟶ K₀} {e : ℤ} {γ : ShiftedHom O (J.obj O₀) e}

/-- The class `y₀` on a closed subset with constant sheaf `t₀ : O₀ ⟶ K₀` is the restriction of `y`
along the direct image `J` from a fibre with class `γ`: the restriction `r : K ⟶ J K₀⟦e⟧` carries
`y` to it. -/
def IsFibreClass (γ : ShiftedHom O (J.obj O₀) e) (t : O ⟶ K) (t₀ : O₀ ⟶ K₀) (y : ShiftedHom O K a)
    (y₀ : ShiftedHom O₀ K₀ a) : Prop :=
  ∃ r : ShiftedHom K (J.obj K₀) e, t ≫ r = γ ≫ (J.map t₀)⟦e⟧' ∧
    y.comp r rfl = γ.comp (y₀.map J) (add_comm a e)

variable {J} {y : ShiftedHom O K a} {y₀ : ShiftedHom O₀ K₀ a} {z : ShiftedHom O N i}
  {z' : ShiftedHom O N j} {z₀ : ShiftedHom O₀ N₀ i} {z₀' : ShiftedHom O₀ N₀ j} {h : i + a = j}
  {x : ShiftedHom N (J.obj N₀) e}

/-- **Cup products restrict to a fibre**: when `z₀` is the restriction of `z`, the product of `y₀`
with `z₀` is that of the product of `y` with `z`. -/
theorem IsClassCup.comp_eq (H : IsClassCup t y z z' h) (H₀ : IsClassCup t₀ y₀ z₀ z₀' h)
    (hy : IsFibreClass J γ t t₀ y y₀) {l m : ℤ} {hl : e + i = l} (hm : e + j = m)
    (hz : z.comp x hl = γ.comp (z₀.map J) (by rw [← hl, add_comm]))
    (ht : Function.Injective fun g : ShiftedHom K (J.obj N₀) l => t ≫ g) :
    z'.comp x hm = γ.comp (z₀'.map J) (by rw [← hm, add_comm]) := by
  obtain ⟨g, rfl, rfl⟩ := H
  obtain ⟨g₀, rfl, rfl⟩ := H₀
  obtain ⟨r, hr, hy⟩ := hy
  have hl' : i + e = l := by rw [← hl, add_comm]
  have key : g.comp x hl = r.comp (g₀.map J) hl' := ht <|
    calc t ≫ g.comp x hl = ShiftedHom.comp (t ≫ g) x hl := by
          simp only [ShiftedHom.comp, Category.assoc]
      _ = ShiftedHom.comp (t ≫ r) (g₀.map J) hl' := by
          rw [hz, hr]
          simp only [ShiftedHom.comp, ShiftedHom.map, Functor.map_comp, Category.assoc]
      _ = t ≫ r.comp (g₀.map J) hl' := by simp only [ShiftedHom.comp, Category.assoc]
  rw [ShiftedHom.comp_assoc y g x h hl (by omega), key,
    ← ShiftedHom.comp_assoc y r (g₀.map J) rfl hl' (by omega), hy, ShiftedHom.map_comp,
    ShiftedHom.comp_assoc γ (y₀.map J) (g₀.map J) (add_comm a e) h (by omega)]

end Fibre

end SatakeTheory

end
