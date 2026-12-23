import Mathlib.CategoryTheory.Center.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# The centre of a category and exterior products

Let `κ` be the coefficient in the second factor of a product, with left adjoint `l`, an exterior
product with a fixed object.  Endomorphisms of the identity that `κ` respects act on exterior
products through the first factor.  Those that the coefficient in the first factor respects act
through the fixed object.

## Main results

* `MainEquivalence.app_comp_leftAdjoint_map`: the action through the first factor.
* `MainEquivalence.app_comp_map_ne_zero`: the action through the second factor.
-/

open CategoryTheory Limits

namespace MainEquivalence

variable {C C₁ : Type*} [Category* C] [Category* C₁] {l : C₁ ⥤ C} {t : CatCenter C}

section Adjoint

variable {κ : C ⥤ C₁} (adj : l ⊣ κ) {t₁ : CatCenter C₁}
  (h : ∀ M, κ.map (t.app M) = t₁.app (κ.obj M))

include adj h

/-- Endomorphisms of the identity that a right adjoint respects are those of the left adjoint. -/
theorem leftAdjoint_map_app (M : C₁) : l.map (t₁.app M) = t.app (l.obj M) := by
  refine (adj.homEquiv M _).injective ?_
  rw [adj.homEquiv_unit, adj.homEquiv_unit, h]
  exact (adj.unit.naturality (t₁.app M)).symm.trans (t₁.naturality (adj.unit.app M)).symm

variable {k : Type*} [Semiring k] [Preadditive C] [Preadditive C₁] [Linear k C] [Linear k C₁]
  [κ.Linear k]

/-- **Endomorphisms of the identity that a linear right adjoint respects** act on the values of the
left adjoint at a map as on the map. -/
theorem app_comp_leftAdjoint_map {A B : C₁} {x : A ⟶ B} {c : k} (hx : t₁.app A ≫ x = c • x) :
    t.app (l.obj A) ≫ l.map x = c • l.map x := by
  rw [← leftAdjoint_map_app adj h, ← l.map_comp, hx]
  refine (adj.homEquiv _ _).injective ?_
  rw [adj.homEquiv_unit, adj.homEquiv_unit, κ.map_smul, Linear.comp_smul, adj.unit_naturality,
    adj.unit_naturality, Linear.smul_comp]

end Adjoint

/-- The action of endomorphisms of the identity on isomorphic maps. -/
theorem app_comp_eq_smul_of_iso {k : Type*} [Semiring k] [Preadditive C] [Linear k C]
    {A B A' B' : C} (a : A ≅ A') (b : B ≅ B') {f : A ⟶ B} {f' : A' ⟶ B'}
    (hf : f ≫ b.hom = a.hom ≫ f') {c : k} (h : t.app A ≫ f = c • f) : t.app A' ≫ f' = c • f' := by
  have e : a.hom ≫ t.app A' = t.app A ≫ a.hom := t.naturality a.hom
  rw [← cancel_epi a.hom, reassoc_of% e, ← hf, reassoc_of% h, Linear.smul_comp, hf,
    Linear.comp_smul]

variable {C₂ P : Type*} [Category* C₂] [Category* P] [HasZeroMorphisms C] [HasZeroMorphisms C₁]
  [HasZeroMorphisms C₂] [HasZeroMorphisms P] {κ : C ⥤ C₂} {v : C₁ ⥤ P} {w : P ⥤ C₂}
  [l.PreservesZeroMorphisms] [v.PreservesZeroMorphisms] [w.PreservesZeroMorphisms]

/-- **Endomorphisms of the identity that the coefficient in the first factor respects** do not kill
exterior products if they do not kill the multiples of the second factor.  Here `x` is a map whose
coefficient has a direct summand. -/
theorem app_comp_map_ne_zero (m : l ⋙ κ ≅ v ⋙ w) {t₂ : CatCenter C₂}
    (h : ∀ M, κ.map (t.app M) = t₂.app (κ.obj M)) {O : P} (hO : t₂.app (w.obj O) ≠ 0) {V Y : C₁}
    {x : V ⟶ Y} {u : O ⟶ v.obj V} {r : v.obj Y ⟶ O} (hr : u ≫ v.map x ≫ r = 𝟙 O) :
    t.app (l.obj V) ≫ l.map x ≠ 0 := by
  intro h₀
  have h₁ : t₂.app (w.obj (v.obj V)) ≫ w.map (v.map x) = 0 := by
    have e {a : V ⟶ Y} : κ.map (l.map a) ≫ m.hom.app Y = m.hom.app V ≫ w.map (v.map a) :=
      m.hom.naturality a
    have e' : t₂.app (κ.obj (l.obj V)) ≫ m.hom.app V = m.hom.app V ≫ t₂.app (w.obj (v.obj V)) :=
      (t₂.naturality (m.hom.app V)).symm
    rw [← cancel_epi (m.hom.app V), ← reassoc_of% e', ← e, ← h, ← κ.map_comp_assoc, h₀,
      ← l.map_zero V Y, e, v.map_zero, w.map_zero, comp_zero]
  refine hO ?_
  have h₂ : w.map u ≫ w.map (v.map x) ≫ w.map r = 𝟙 _ := by
    rw [← w.map_comp, ← w.map_comp, hr, w.map_id]
  have h₃ : t₂.app (w.obj O) ≫ w.map u = w.map u ≫ t₂.app (w.obj (v.obj V)) :=
    (t₂.naturality (w.map u)).symm
  rw [← Category.comp_id (t₂.app (w.obj O)), ← h₂, reassoc_of% h₃, reassoc_of% h₁, zero_comp,
    comp_zero]

end MainEquivalence
