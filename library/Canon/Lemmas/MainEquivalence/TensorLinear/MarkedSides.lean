import Canon.InfinityCat.FinPointed
import Canon.InfinityCat.FullSubcomplex

/-!
# Simplicial sets over a category with two sides

A functor from a category to the category with two objects `0 ⟶ 1` cuts the category, and each
simplicial set over it, into two sides.  Over the first side there is a point, which is dropped on
the second one.

## Main definitions

* `SatakeTheory.MainEquivalence.sidePart`: the sides of a simplicial set.
* `SatakeTheory.MainEquivalence.markChain`: the point.
-/

universe w

open CategoryTheory SSet Simplicial InfinityCat

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- The part of a simplicial set over a category with two sides. -/
abbrev sidePart {Z : SSet.{w}} {D : Type w} [Category.{0} D] (χ : D ⥤ Fin 2) (t : Z ⟶ nerve D)
    (i : Fin 2) : Z.Subcomplex :=
  InfinityCat.fullSubcomplex Z {v | χ.obj (nerveEquiv (t.app _ v)) = i}

/-- A point that is dropped. -/
abbrev markChain : ComposableArrows FinPtd.{w} 1 :=
  .mk₁ (fun _ => none : FinPtd.of 1 ⟶ FinPtd.of 0)

/-- The image of the point under an arrow. -/
abbrev markMap {a b : Fin 2} (f : a ⟶ b) :
    Fin (markChain.{w}.obj a).card → Option (Fin (markChain.{w}.obj b).card) :=
  markChain.map f

/-- The point stays at the start and is dropped at the end. -/
theorem markMap_cases {a b : Fin 2} (f : a ⟶ b) (i : Fin (markChain.{w}.obj a).card) :
    (b = 0 → ∃ j, markMap f i = some j) ∧ (b = 1 → markMap f i = none) := by
  match a, b, f, i with
  | 0, 0, f, i =>
    obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
    exact ⟨fun _ => ⟨i, congrFun (markChain.map_id 0) i⟩, nofun⟩
  | 0, 1, f, i => exact ⟨nofun, fun _ => Option.eq_none_iff_forall_not_mem.2 fun j => Fin.elim0 j⟩
  | 1, 0, f, i => exact absurd (leOfHom f) (by decide)
  | 1, 1, f, i => exact Fin.elim0 i

end SatakeTheory.MainEquivalence
