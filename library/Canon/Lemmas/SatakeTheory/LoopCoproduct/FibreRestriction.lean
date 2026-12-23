/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.LoopCoproduct.Cup

/-!
# Classes carried from one fibre to another

When the classes on a closed subset of a family restrict bijectively to two of its fibres, every
class on the first fibre goes to one on the second. If this holds for a smaller closed subset too,
the class on the first fibre restricts to zero on the smaller subset when that on the second does.

## Main definitions

* `SatakeTheory.RestrictsBijectively`

## Main results

* `SatakeTheory.IsFibreClass.comp_restriction`
* `SatakeTheory.RestrictsBijectively.exists_isFibreClass`
* `SatakeTheory.RestrictsBijectively.comp_eq_zero`
-/

noncomputable section

open CategoryTheory

namespace SatakeTheory

section Fibre

variable {D D₀ : Type*} [Category* D] [HasShift D ℤ] [Category* D₀] [HasShift D₀ ℤ] (J : D₀ ⥤ D)
  [J.CommShift ℤ] {O K K' : D} {O₀ K₀ K₀' : D₀} {e : ℤ} (γ : ShiftedHom O (J.obj O₀) e)

/-- The classes on a closed subset with constant sheaf `t` restrict bijectively to the fibre with
class `γ`, on which its constant sheaf is `t₀`. -/
def RestrictsBijectively (t : O ⟶ K) (t₀ : O₀ ⟶ K₀) : Prop :=
  ∃ r : ShiftedHom K (J.obj K₀) e, t ≫ r = γ ≫ (J.map t₀)⟦e⟧' ∧
    ∀ a : ℤ, (Function.Bijective fun y : ShiftedHom O K a => y.comp r rfl) ∧
      Function.Bijective fun y₀ : ShiftedHom O₀ K₀ a => γ.comp (y₀.map J) (add_comm a e)

variable {J γ} {t : O ⟶ K} {t₀ : O₀ ⟶ K₀} {t' : O ⟶ K'} {t₀' : O₀ ⟶ K₀'} {ρ : K ⟶ K'}
  {ρ₀ : K₀ ⟶ K₀'} (h : t ≫ ρ = t') (h₀ : t₀ ≫ ρ₀ = t₀')
  (ht : Function.Injective fun g : ShiftedHom K (J.obj K₀') e => t ≫ g) {a : ℤ}
  {y : ShiftedHom O K a} {y₀ : ShiftedHom O₀ K₀ a}

include h h₀ ht in
/-- **Restriction to a fibre commutes with restriction to a smaller closed subset.** -/
theorem IsFibreClass.comp_restriction (H : IsFibreClass J γ t t₀ y y₀)
    {r' : ShiftedHom K' (J.obj K₀') e} (hr' : t' ≫ r' = γ ≫ (J.map t₀')⟦e⟧' ) :
    ShiftedHom.comp (y ≫ ρ⟦a⟧' : ShiftedHom O K' a) r' rfl =
      γ.comp (ShiftedHom.map (Y := K₀') (a := a) (y₀ ≫ ρ₀⟦a⟧' ) J) (add_comm a e) := by
  obtain ⟨r, hr, hy⟩ := H
  have key : ρ ≫ r' = r ≫ (J.map ρ₀)⟦e⟧' := ht <| by
    change t ≫ ρ ≫ r' = t ≫ r ≫ (J.map ρ₀)⟦e⟧'
    rw [← Category.assoc, h, hr', ← Category.assoc, hr, Category.assoc, ← Functor.map_comp,
      ← J.map_comp, h₀]
  have h₁ : ShiftedHom.comp (y ≫ ρ⟦a⟧' : ShiftedHom O K' a) r' rfl =
      y.comp (r ≫ (J.map ρ₀)⟦e⟧' : ShiftedHom K (J.obj K₀') e) rfl := by
    rw [← key]
    simp only [ShiftedHom.comp, Functor.map_comp, Category.assoc]
  have h₂ : y.comp (r ≫ (J.map ρ₀)⟦e⟧' : ShiftedHom K (J.obj K₀') e) rfl =
      (y.comp r rfl : ShiftedHom O (J.obj K₀) (e + a)) ≫ (J.map ρ₀)⟦e + a⟧' := by
    rw [← ShiftedHom.comp_mk₀ r 0 rfl, ← ShiftedHom.comp_mk₀ _ 0 rfl]
    exact (ShiftedHom.comp_assoc _ _ _ _ _ (by omega)).symm
  have h₃ : (γ.comp (y₀.map J) (add_comm a e) : ShiftedHom O (J.obj K₀) (e + a)) ≫
      (J.map ρ₀)⟦e + a⟧' =
        γ.comp (ShiftedHom.map (Y := K₀') (a := a) (y₀ ≫ ρ₀⟦a⟧' ) J) (add_comm a e) := by
    rw [← ShiftedHom.comp_mk₀ _ 0 rfl, ← ShiftedHom.comp_mk₀ y₀ 0 rfl, ShiftedHom.map_comp,
      ShiftedHom.map_mk₀]
    exact ShiftedHom.comp_assoc _ _ _ _ _ (by omega)
  rw [h₁, h₂, hy, h₃]

/-- **Classes go from one fibre to another.** -/
theorem RestrictsBijectively.exists_isFibreClass {D₁ : Type*} [Category* D₁] [HasShift D₁ ℤ]
    {J₁ : D₁ ⥤ D} [J₁.CommShift ℤ] {O₁ K₁ : D₁} {e₁ : ℤ} {γ₁ : ShiftedHom O (J₁.obj O₁) e₁}
    {t₁ : O₁ ⟶ K₁} (H : RestrictsBijectively J γ t t₀) (H₁ : RestrictsBijectively J₁ γ₁ t t₁)
    (y₀ : ShiftedHom O₀ K₀ a) : ∃ (y : ShiftedHom O K a) (y₁ : ShiftedHom O₁ K₁ a),
      IsFibreClass J γ t t₀ y y₀ ∧ IsFibreClass J₁ γ₁ t t₁ y y₁ := by
  obtain ⟨r, hr, b⟩ := H
  obtain ⟨r₁, hr₁, b₁⟩ := H₁
  obtain ⟨y, hy⟩ := (b a).1.2 (γ.comp (y₀.map J) (add_comm a e))
  obtain ⟨y₁, hy₁⟩ := (b₁ a).2.2 (y.comp r₁ rfl)
  exact ⟨y, y₁, ⟨r, hr, hy⟩, ⟨r₁, hr₁, hy₁.symm⟩⟩

end Fibre

section Classes

variable {D D₀ D₁ : Type*} [Category* D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Category* D₀] [HasShift D₀ ℤ] [Preadditive D₀]
  [Category* D₁] [HasShift D₁ ℤ] [Preadditive D₁]
  {J₀ : D₀ ⥤ D} [J₀.CommShift ℤ] [J₀.Additive] {J₁ : D₁ ⥤ D} [J₁.CommShift ℤ] [J₁.Additive]
  {O K K' : D} {O₀ K₀ K₀' : D₀} {O₁ K₁ K₁' : D₁} {e₀ e₁ : ℤ} {γ₀ : ShiftedHom O (J₀.obj O₀) e₀}
  {γ₁ : ShiftedHom O (J₁.obj O₁) e₁} {t : O ⟶ K} {t₀ : O₀ ⟶ K₀} {t₁ : O₁ ⟶ K₁} {t' : O ⟶ K'}
  {t₀' : O₀ ⟶ K₀'} {t₁' : O₁ ⟶ K₁'} {ρ : K ⟶ K'} {ρ₀ : K₀ ⟶ K₀'} {ρ₁ : K₁ ⟶ K₁'} {a : ℤ}

/-- A class on a fibre restricts to zero on a smaller closed subset when the class on another fibre
does. -/
theorem RestrictsBijectively.comp_eq_zero (H₀ : RestrictsBijectively J₀ γ₀ t' t₀')
    (H₁ : RestrictsBijectively J₁ γ₁ t' t₁') (h : t ≫ ρ = t') (h₀ : t₀ ≫ ρ₀ = t₀')
    (h₁ : t₁ ≫ ρ₁ = t₁')
    (ht₀ : Function.Injective fun g : ShiftedHom K (J₀.obj K₀') e₀ => t ≫ g)
    (ht₁ : Function.Injective fun g : ShiftedHom K (J₁.obj K₁') e₁ => t ≫ g)
    {y : ShiftedHom O K a} {y₀ : ShiftedHom O₀ K₀ a} {y₁ : ShiftedHom O₁ K₁ a}
    (hy₀ : IsFibreClass J₀ γ₀ t t₀ y y₀) (hy₁ : IsFibreClass J₁ γ₁ t t₁ y y₁)
    (h₂ : y₁ ≫ ρ₁⟦a⟧' = 0) : y₀ ≫ ρ₀⟦a⟧' = 0 := by
  obtain ⟨r₀, hr₀, b₀⟩ := H₀
  obtain ⟨r₁, hr₁, b₁⟩ := H₁
  have h₃ : (y ≫ ρ⟦a⟧' : ShiftedHom O K' a) = 0 := (b₁ a).1.1 <| by
    change ShiftedHom.comp (y ≫ ρ⟦a⟧' : ShiftedHom O K' a) r₁ rfl = ShiftedHom.comp 0 r₁ rfl
    rw [IsFibreClass.comp_restriction h h₁ ht₁ hy₁ hr₁, h₂, ShiftedHom.map_zero,
      ShiftedHom.comp_zero, ShiftedHom.zero_comp]
  refine (b₀ a).2.1 ?_
  change γ₀.comp (ShiftedHom.map (Y := K₀') (a := a) (y₀ ≫ ρ₀⟦a⟧' ) J₀) (add_comm a e₀) =
    γ₀.comp (ShiftedHom.map 0 J₀) (add_comm a e₀)
  rw [← IsFibreClass.comp_restriction h h₀ ht₀ hy₀ hr₀, h₃, ShiftedHom.map_zero,
    ShiftedHom.comp_zero, ShiftedHom.zero_comp]

end Classes

end SatakeTheory

end
