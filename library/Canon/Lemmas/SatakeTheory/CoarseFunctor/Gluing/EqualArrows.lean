import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.CategoryTheory.EqToHom

/-!
# Equal arrows between equal objects

Pullbacks of sheaves along a composite are equal, but not by definition, to the iterated pullbacks.
So two arrows of sheaves are often equal only as objects of the category of arrows.

## Main results

* `SatakeTheory.CoarseFunctor.mk_map_congr`: equal functors have equal values on equal arrows.
* `SatakeTheory.CoarseFunctor.eq_map_eqToIso_comp`: equal arrows out of values of equal functors.
* `SatakeTheory.CoarseFunctor.exists_couniversal_comp`: couniversal arrows from a composite functor.
-/

open CategoryTheory

namespace SatakeTheory.CoarseFunctor

variable {C D : Type*} [Category* C] [Category* D]

/-- Equal functors have equal values on equal arrows. -/
theorem mk_map_congr {F F' : C ⥤ D} (h : F = F') {A B A' B' : C} {f : A ⟶ B} {f' : A' ⟶ B'}
    (hf : Arrow.mk f = Arrow.mk f') : Arrow.mk (F.map f) = Arrow.mk (F'.map f') := by
  subst h
  exact congrArg F.mapArrow.obj hf

/-- Composition with the isomorphism of equal objects does not change an arrow. -/
theorem mk_eqToHom_comp {A A' B : C} (h : A' = A) (m : A ⟶ B) :
    Arrow.mk (eqToHom h ≫ m) = Arrow.mk m := by
  subst h
  simp

/-- Conjugation with the isomorphism of equal functors does not change an arrow. -/
theorem mk_conjugate_eqToIso {F F' : C ⥤ D} (h : F = F') {K G : C} (φ : F'.obj K ⟶ F'.obj G) :
    Arrow.mk ((eqToIso h).hom.app K ≫ φ ≫ (eqToIso h).inv.app G) = Arrow.mk φ := by
  subst h
  simp

/-- Equal arrows out of the values of equal functors. -/
theorem eq_map_eqToIso_comp {E : Type*} [Category* E] {F F' : C ⥤ D} (H : D ⥤ E) (h : F = F')
    {K : C} {Q : E} {p : H.obj (F.obj K) ⟶ Q} {q : H.obj (F'.obj K) ⟶ Q}
    (hp : Arrow.mk p = Arrow.mk q) : p = H.map ((eqToIso h).hom.app K) ≫ q := by
  subst h
  simpa using Arrow.mk_injective _ _ hp

/-- Couniversal arrows from two functors give one from a functor equal to their composite. -/
theorem exists_couniversal_comp {E : Type*} [Category* E] {F : C ⥤ D} {F' : D ⥤ E} {H : C ⥤ E}
    (h : H = F ⋙ F') {V : C} {M : D} {N : E} {v : F.obj V ⟶ M}
    (hv : ∀ Z, Function.Bijective fun g : Z ⟶ V => F.map g ≫ v) {u : F'.obj M ⟶ N}
    (hu : ∀ Z, Function.Bijective fun g : Z ⟶ M => F'.map g ≫ u) :
    ∃ v' : H.obj V ⟶ F'.obj M, Arrow.mk v' = Arrow.mk (F'.map v) ∧
      ∀ Z, Function.Bijective fun g : Z ⟶ V => H.map g ≫ v' ≫ u := by
  subst h
  exact ⟨F'.map v, rfl, fun Z => by simpa [Function.comp_def] using (hu _).comp (hv Z)⟩

/-- Maps from values of equal functors, compatible with a zigzag. -/
theorem exists_value_of_eq {E : Type*} [Category* E] {F : C ⥤ D} {y : D ⥤ E} {L : C ⥤ E}
    (h : F ⋙ y = L) {M M₁ M₂ : C} {i : M₁ ⟶ M} {p : M₁ ⟶ M₂} {N Q : E} {κ : y.obj (F.obj M) ⟶ Q}
    {κ₀ : L.obj M ⟶ Q} (hκ : Arrow.mk κ = Arrow.mk κ₀) {m : N ⟶ Q} {κ₂ : L.obj M₂ ⟶ N}
    (hκ₂ : L.map p ≫ κ₂ ≫ m = L.map i ≫ κ₀) :
    ∃ κ' : y.obj (F.obj M₂) ⟶ N, Arrow.mk κ' = Arrow.mk κ₂ ∧
      y.map (F.map p) ≫ κ' ≫ m = y.map (F.map i) ≫ κ := by
  subst h
  obtain rfl := Arrow.mk_injective _ _ hκ
  exact ⟨κ₂, rfl, hκ₂⟩

end SatakeTheory.CoarseFunctor
