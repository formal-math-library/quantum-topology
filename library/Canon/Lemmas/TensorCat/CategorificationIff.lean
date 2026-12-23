/-
A categorification, in terms of its three conditions.
-/
import Canon.TensorCat.Categorification
import Canon.Lemmas.Grothendieck.SimpleClasses

/-!
# The parts of a categorification

* `TensorCat.IsCategorification.isMultifusion`, `.isSemisimple`, `.image_eq`,
  `TensorCat.IsCategorification.finite`: the parts of a categorification, and the finiteness
  of its distinguished set.
* `TensorCat.isCategorification_iff_isSemisimple`: a categorification is a semisimple
  multitensor category with finitely many classes of simple objects.
* `TensorCat.IsSemisimpleCategorification.isCategorification`: of finite rank, a semisimple
  categorification is a categorification.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w x v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {R : Type x} [Ring R] {S : Set R} {i : R ≃+* GrothendieckRing C}

/-- The category of a categorification is a multifusion category. -/
theorem IsCategorification.isMultifusion (h : IsCategorification k C S i) :
    IsMultifusion k C :=
  h.2.2.1

/-- The category of a categorification is semisimple. -/
theorem IsCategorification.isSemisimple (h : IsCategorification k C S i) : IsSemisimple C :=
  h.2.1

/-- The isomorphism of a categorification maps the distinguished set onto the set of classes
of simple objects. -/
theorem IsCategorification.image_eq (h : IsCategorification k C S i) :
    i '' S = GrothendieckRing.simpleClasses C :=
  h.2.2.2

/-- The distinguished set of a categorification is finite. -/
theorem IsCategorification.finite (h : IsCategorification k C S i) : S.Finite := by
  have := h.isMultifusion
  have hfin : (i '' S).Finite := h.image_eq ▸ GrothendieckRing.finite_simpleClasses k C
  exact hfin.of_finite_image i.injective.injOn

/-- A categorification of `(R, S)` over `k` is a semisimple multitensor category over `k`
with a ring isomorphism from `R` to its Grothendieck ring that maps `S`, a finite set, onto
the set of classes of simple objects. -/
theorem isCategorification_iff_isSemisimple :
    IsCategorification k C S i ↔ S.Finite ∧
      IsMultitensor k C ∧ IsSemisimple C ∧ i '' S = GrothendieckRing.simpleClasses C :=
  ⟨fun h => ⟨h.finite, h.1, h.2.1, h.2.2.2⟩,
    fun ⟨hS, hm, hs, h⟩ =>
      ⟨hm, hs, isMultifusion_of_finite_simpleClasses k C (h ▸ hS.image i), h⟩⟩

/-- For a finite distinguished set a semisimple categorification is a categorification. -/
theorem IsSemisimpleCategorification.isCategorification
    (h : IsSemisimpleCategorification k C S i) (hS : S.Finite) : IsCategorification k C S i :=
  isCategorification_iff_isSemisimple.2 ⟨hS, h.1.toIsMultitensor, h.2.1, h.2.2⟩

end TensorCat
