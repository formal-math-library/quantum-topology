import Canon.Lemmas.SSet.FunctorComplexVertex
import Canon.Lemmas.SSet.NerveZeroVertex
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.Order.ULift

/-!
# Diagrams of abelian groups supported on a set of points

For a set `s` of points of a partial order `P`, `ModuleCat.supportedDiagram s : P ⥤ ModuleCat ℤ`
is the diagram with value `ℤ` at the points of `s`, the zero group elsewhere, and the zero map
between distinct points. Its value at `p` is a zero object exactly when `p ∉ s`.

The nerve of the small category `AsSmall (ModuleCat ℤ)` of abelian groups is a pointed
∞-category; a functor `F : K ⥤ D` between small categories names a vertex of
`Fun(N(K), N(D))` whose value at `k` is the vertex of `F.obj k`, and this value is a zero
vertex exactly when `F.obj k` is a zero object. `SSet.supportedGridVertex s` is the vertex of
`Fun(N(ℤ × ℤ), N(Ab))` of the diagram supported on a set `s` of points of the grid.
-/

universe w v u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory

namespace ModuleCat

variable {P : Type u} (s : P → Prop)

/-- The subgroup of `ℤ` that is all of `ℤ` when `s p` holds and zero otherwise. -/
def supportSubmodule (p : P) : Submodule ℤ ℤ where
  carrier := {n | ¬ s p → n = 0}
  add_mem' ha hb h := by rw [ha h, hb h, add_zero]
  zero_mem' _ := rfl
  smul_mem' c _ ha h := by rw [ha h, smul_zero]

variable [PartialOrder P]

open Classical in
/-- The diagram of abelian groups on a partial order `P` with value `ℤ` at the points of `s`, the
zero group at the other points, and the zero map between distinct points. -/
noncomputable def supportedDiagram : P ⥤ ModuleCat.{0} ℤ where
  obj p := ModuleCat.of ℤ (supportSubmodule s p)
  map {p q} _ := ModuleCat.ofHom
    { toFun := fun n => ⟨if p = q then n.1 else 0, by
        split_ifs with h
        · subst h; exact n.2
        · exact zero_mem _⟩
      map_add' := fun a b => by
        apply Subtype.ext
        change (if p = q then ((a + b : supportSubmodule s p) : ℤ) else 0) =
          (if p = q then (a : ℤ) else 0) + (if p = q then (b : ℤ) else 0)
        split_ifs <;> simp
      map_smul' := fun c a => by
        apply Subtype.ext
        change (if p = q then ((c • a : supportSubmodule s p) : ℤ) else 0) =
          c • (if p = q then (a : ℤ) else 0)
        split_ifs <;> simp }
  map_id p := by
    ext n
    change (if p = p then (n : ℤ) else 0) = n
    rw [if_pos rfl]
  map_comp {p q r} f g := by
    ext n
    change (if p = r then (n : ℤ) else 0) = if q = r then (if p = q then (n : ℤ) else 0) else 0
    by_cases hpr : p = r
    · subst hpr
      have hpq : p = q := le_antisymm (leOfHom f) (leOfHom g)
      subst hpq
      simp
    · by_cases hqr : q = r
      · subst hqr
        rw [if_neg hpr, if_pos rfl]
      · rw [if_neg hpr, if_neg hqr]

/-- The value of the supported diagram at `p` is a zero object exactly when `p` is outside `s`. -/
theorem isZero_supportedDiagram_obj_iff (p : P) :
    IsZero ((supportedDiagram s).obj p) ↔ ¬ s p := by
  rw [ModuleCat.isZero_iff_subsingleton]
  constructor
  · intro h hp
    have h1 : (1 : ℤ) ∈ supportSubmodule s p := fun hn => absurd hp hn
    have := congrArg Subtype.val (@Subsingleton.elim _ h (⟨1, h1⟩ : supportSubmodule s p) 0)
    exact one_ne_zero this
  · intro hp
    exact ⟨fun a b => Subtype.ext ((a.2 hp).trans (b.2 hp).symm)⟩

end ModuleCat

namespace CategoryTheory.AsSmall

/-- An object of the small copy of a category is a zero object exactly when the object it comes
from is. -/
theorem isZero_up_obj_iff {D : Type u} [Category.{v} D] (X : D) :
    IsZero ((AsSmall.up : D ⥤ AsSmall.{w} D).obj X) ↔ IsZero X :=
  ⟨IsZero.of_full_of_faithful_of_isZero (AsSmall.equiv : D ≌ AsSmall.{w} D).functor X,
    IsZero.of_full_of_faithful_of_isZero (AsSmall.equiv : D ≌ AsSmall.{w} D).inverse _⟩

end CategoryTheory.AsSmall

namespace SSet

section NerveMap

variable {K D : Type u} [Category.{v} K] [Category.{v} D]

/-- The value at `k` of the vertex of `Fun(N(K), N(D))` named by a functor `F` is the vertex of
`F.obj k`. -/
theorem evalAt_app_diagramVertex_nerveMap (F : K ⥤ D) (k : K) :
    (evalAt (nerve D) (nerveEquiv.symm k : (nerve K) _⦋0⦌)).app _ (diagramVertex (nerveMap F)) =
      (nerveEquiv.symm (F.obj k) : (nerve D) _⦋0⦌) :=
  (evalAt_app_diagramVertex (nerveMap F) (nerveEquiv.symm k : (nerve K) _⦋0⦌)).trans
    (nerveMap_app_mk₀ F k)

/-- The value at `k` of the vertex of `Fun(N(K), N(D))` named by a functor `F` is a zero vertex
exactly when `F.obj k` is a zero object. -/
theorem isZeroVertex_evalAt_diagramVertex_nerveMap_iff (F : K ⥤ D) (k : K) :
    IsZeroVertex (nerve D) ((evalAt (nerve D) (nerveEquiv.symm k : (nerve K) _⦋0⦌)).app _
      (diagramVertex (nerveMap F))) ↔ IsZero (F.obj k) := by
  rw [evalAt_app_diagramVertex_nerveMap, isZeroVertex_nerve_iff_isZero]

end NerveMap

/-- The diagram `ℤ × ℤ ⥤ Ab` with value `ℤ` at the points of `s`, zero elsewhere and zero maps
between distinct points, as a functor between small categories. -/
noncomputable def supportedGridDiagram (s : ℤ × ℤ → Prop) :
    ULift.{1} (ℤ × ℤ) ⥤ AsSmall.{1} (ModuleCat.{0} ℤ) :=
  ModuleCat.supportedDiagram (fun p : ULift.{1} (ℤ × ℤ) => s p.down) ⋙ AsSmall.up

/-- The value of the grid diagram supported on `s` at `p` is a zero object exactly when `p` is
outside `s`. -/
theorem isZero_supportedGridDiagram_obj_iff (s : ℤ × ℤ → Prop) (p : ℤ × ℤ) :
    IsZero ((supportedGridDiagram s).obj ⟨p⟩) ↔ ¬ s p :=
  (AsSmall.isZero_up_obj_iff _).trans (ModuleCat.isZero_supportedDiagram_obj_iff _ _)

/-- The vertex of `Fun(N(ℤ × ℤ), N(Ab))` of the grid diagram supported on `s`. -/
noncomputable def supportedGridVertex (s : ℤ × ℤ → Prop) :
    ((ihom (nerve (ULift.{1} (ℤ × ℤ)))).obj (nerve (AsSmall.{1} (ModuleCat.{0} ℤ)))) _⦋0⦌ :=
  diagramVertex (nerveMap (supportedGridDiagram s))

/-- The value at `p` of the grid diagram supported on `s` is a zero vertex of `N(Ab)` exactly
when `p` is outside `s`. -/
theorem isZeroVertex_evalAt_supportedGridVertex_iff (s : ℤ × ℤ → Prop) (p : ℤ × ℤ) :
    IsZeroVertex (nerve (AsSmall.{1} (ModuleCat.{0} ℤ)))
      ((evalAt (nerve (AsSmall.{1} (ModuleCat.{0} ℤ)))
        (nerveEquiv.symm ⟨p⟩ : (nerve (ULift.{1} (ℤ × ℤ))) _⦋0⦌)).app _
          (supportedGridVertex s)) ↔ ¬ s p :=
  (isZeroVertex_evalAt_diagramVertex_nerveMap_iff _ _).trans
    (isZero_supportedGridDiagram_obj_iff s p)

end SSet
