import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.NaturalNilpotence
import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Iterates of a transformation of endofunctors

Let `t : P ⟶ Q` be a transformation of endofunctors with right adjoints `R'` and `R`.  It gives
natural maps `u` to the values of `R'` on those of `Q`, and the conjugate `R ⟶ R'`.  If the iterates
of `u` vanish on an object `y`, then the iterates of the conjugate vanish on the morphisms from `y`,
provided that `Q` commutes with `u`.  Functors that commute with `u` keep these objects.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.iterateMap`: the morphism between the iterates of two endofunctors.
* `SatakeTheory.CoarseFunctor.CommutesWith`: functors that commute with maps from the identity, with
  `SatakeTheory.CoarseFunctor.CommutesWith.toIterate_obj_eq_zero`.
* `SatakeTheory.CoarseFunctor.comp_iterateMap_conjugateEquiv_eq_zero`: the conjugate.
-/

universe v u

open CategoryTheory Limits

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {C : Type u} [Category.{v} C]

/-- The morphism between the iterates of two endofunctors on an object. -/
def iterateMap {P Q : C ⥤ C} (t : P ⟶ Q) (y : C) : ∀ n, iterateObj P y n ⟶ iterateObj Q y n
  | 0 => 𝟙 y
  | n + 1 => P.map (iterateMap t y n) ≫ t.app (iterateObj Q y n)

/-- A functor commutes with the maps from objects to their images under an endofunctor. -/
def CommutesWith {F : C ⥤ C} (u : 𝟭 C ⟶ F) (S : C ⥤ C) : Prop :=
  ∀ y, ∃ κ : S.obj (F.obj y) ⟶ F.obj (S.obj y), S.map (u.app y) ≫ κ = u.app (S.obj y)

namespace CommutesWith

variable {F S : C ⥤ C} {u : 𝟭 C ⟶ F}

theorem exists_map_comp (hS : CommutesWith u S) {y z w : C} {f : y ⟶ z} {κ : S.obj z ⟶ w}
    {g : S.obj y ⟶ w} (h : S.map f ≫ κ = g) :
    ∃ κ' : S.obj (F.obj z) ⟶ F.obj w, S.map (f ≫ u.app z) ≫ κ' = g ≫ u.app w := by
  obtain ⟨κ', hκ'⟩ := hS z
  refine ⟨κ' ≫ F.map κ, ?_⟩
  have e : κ ≫ u.app w = u.app (S.obj z) ≫ F.map κ := u.naturality κ
  rw [← h, Category.assoc, e, S.map_comp, Category.assoc, reassoc_of% hκ']

theorem exists_map_toIterate_comp (hS : CommutesWith u S) (y : C) (n : ℕ) :
    ∃ κ : S.obj (iterateObj F y n) ⟶ iterateObj F (S.obj y) n,
      S.map (toIterate u y n) ≫ κ = toIterate u (S.obj y) n := by
  induction n with
  | zero => exact ⟨𝟙 (S.obj y), (Category.comp_id _).trans (S.map_id y)⟩
  | succ n ih => exact hS.exists_map_comp ih.choose_spec

variable {P Q R' : C ⥤ C} (adj' : P ⊣ R') {t : P ⟶ Q}

/-- Functors that commute with `P` and `Q` commute with the maps given by `P ⟶ Q`. -/
theorem of_iso (a : S ⋙ P ⟶ P ⋙ S) (b : S ⋙ Q ≅ Q ⋙ S)
    (h : S.whiskerLeft t ≫ b.hom = a ≫ Functor.whiskerRight t S) :
    CommutesWith (adj'.unit ≫ Functor.whiskerRight t R') S := fun y => by
  refine ⟨adj'.homEquiv _ _ (a.app _ ≫ S.map (adj'.counit.app (Q.obj y)) ≫ b.inv.app y), ?_⟩
  have h₁ : t.app (S.obj y) ≫ b.hom.app y = a.app y ≫ S.map (t.app y) := congr(($h).app y)
  have h₂ : P.map (adj'.unit.app y ≫ R'.map (t.app y)) ≫ adj'.counit.app (Q.obj y) = t.app y := by
    simp
  have h₃ := a.naturality (adj'.unit.app y ≫ R'.map (t.app y))
  dsimp only [Functor.comp_map, Functor.comp_obj] at h₃
  refine (adj'.homEquiv_naturality_left _ _).symm.trans (Eq.trans (congrArg _ ?_)
    (adj'.homEquiv_unit (f := t.app (S.obj y))))
  refine ((reassoc_of% h₃) _).trans ?_
  rw [← S.map_comp_assoc, h₂, ← reassoc_of% h₁, b.hom_inv_id_app]
  exact Category.comp_id _

/-- **Functors that commute with the maps** keep the objects on which their iterates vanish. -/
theorem toIterate_obj_eq_zero [HasZeroMorphisms C] [S.PreservesZeroMorphisms]
    (hS : CommutesWith u S) {y : C} {n : ℕ} (h : toIterate u y n = 0) :
    toIterate u (S.obj y) n = 0 := by
  obtain ⟨κ, hκ⟩ := hS.exists_map_toIterate_comp y n
  rw [← hκ, h, S.map_zero, zero_comp]

end CommutesWith

variable [HasZeroMorphisms C] {P Q R R' : C ⥤ C} (adj : Q ⊣ R) (adj' : P ⊣ R') {t : P ⟶ Q}

theorem comp_map_conjugateEquiv_eq_zero {y' y x x' : C} {a : y' ⟶ y} {f : y ⟶ R.obj x} {s : x ⟶ x'}
    (h : (P.map a ≫ t.app y) ≫ (adj.homEquiv _ _).symm f ≫ s = 0) :
    a ≫ f ≫ R.map s ≫ (conjugateEquiv adj adj' t).app x' = 0 := by
  have := adj'.isRightAdjoint
  have := adj'.isLeftAdjoint
  refine (adj'.homEquiv _ _).symm.injective ?_
  rw [adj'.homEquiv_counit, adj'.homEquiv_counit, P.map_zero, zero_comp, ← h, adj.homEquiv_counit]
  simp

theorem map_comp_app_eq_zero {y z : C} {g : y ⟶ z}
    (h : g ≫ (adj'.unit ≫ Functor.whiskerRight t R').app z = 0) : P.map g ≫ t.app z = 0 := by
  have := adj'.isRightAdjoint
  refine (adj'.homEquiv _ _).injective ?_
  rw [adj'.homEquiv_naturality_left, adj'.homEquiv_unit, adj'.homEquiv_unit, R'.map_zero, comp_zero]
  exact h

/-- **Iterates of the conjugate** of a transformation vanish on the morphisms from an object if the
iterates of the map to the composite vanish on this object. -/
theorem comp_iterateMap_conjugateEquiv_eq_zero
    (hQ : CommutesWith (adj'.unit ≫ Functor.whiskerRight t R') Q) {y' y x : C} {g : y' ⟶ y} {n : ℕ}
    (hg : g ≫ toIterate (adj'.unit ≫ Functor.whiskerRight t R') y n = 0)
    (f : y ⟶ iterateObj R x n) : g ≫ f ≫ iterateMap (conjugateEquiv adj adj' t) x n = 0 := by
  induction n generalizing y' y with
  | zero =>
    have h : g = 0 := (Category.comp_id g).symm.trans hg
    rw [h, zero_comp]
  | succ n ih =>
    obtain ⟨κ, hκ⟩ := hQ.exists_map_toIterate_comp y n
    refine comp_map_conjugateEquiv_eq_zero adj adj' (ih ?_ _)
    have h := map_comp_app_eq_zero adj' ((Category.assoc _ _ _).trans hg)
    rw [← hκ, Category.assoc, ← t.naturality_assoc, ← P.map_comp_assoc, reassoc_of% h, zero_comp]

end SatakeTheory.CoarseFunctor
