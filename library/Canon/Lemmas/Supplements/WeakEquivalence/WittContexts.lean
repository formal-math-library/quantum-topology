/-
Strings of Witt equivalences are finite semisimple up to completion.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.WittContextUnits
import Canon.Lemmas.Supplements.WeakEquivalence.Completion
import Canon.Lemmas.ShortProofs.HigherFusion.WittStrings

/-!
# Completions of strings of Witt equivalences

* `Supplements.isPresemisimple_wittContext`: the linear Gray category of a string of Witt
  equivalences is finite semisimple up to completion.
* `Supplements.isPresemisimple_of_isMultifusion`: so is a multifusion 2-category.
-/

universe w u

open CategoryTheory HigherFusion ShortProofs.HigherFusion

namespace Supplements

/-- The linear Gray category of a string of Witt equivalences is finite semisimple up to completion:
any one object generates. -/
theorem isPresemisimple_wittContext {k : Type w} [Field k] {n : ℕ} (X : WittContext.{w, u} k n) :
    IsPresemisimple X.1.toGrayCat where
  isFiniteSemisimple i j x y := ((X.2.2.1 i j).2 x y).2.1
  hasAdjoints {i j x y} f := ((X.2.2.1 i j).2 x y).2.2 f
  exists_generates i j :=
    let ⟨x⟩ := (X.2.2.1 i j).1
    ⟨1, fun _ => x, fun y =>
      let ⟨m, _, f, g, s, r, h⟩ := WittInvertible.generates_single
        (HigherFusion.WittContext.invertibleContext X)
        x (HigherFusion.WittContext.not_isZero X x) y
      ⟨m, fun _ => 0, f, g, s, r, h⟩⟩

/-- A multifusion 2-category is finite semisimple up to completion. -/
theorem isPresemisimple_of_isMultifusion {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {D : LinearGrayCat.{u, u} k (Fin 1)} (hD : D.IsMultifusion) : IsPresemisimple D where
  isFiniteSemisimple i j x y := by
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    exact hD.isFiniteSemisimpleTwoCategory.isFiniteSemisimple x y
  hasAdjoints {i j _ _} f := by
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    exact hD.isFiniteSemisimpleTwoCategory.hasAdjoints f
  exists_generates i j := by
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    obtain ⟨a, ha⟩ := hD.isFiniteSemisimpleTwoCategory.exists_forall_retract
    exact ⟨1, fun _ => a, fun y =>
      let ⟨r, l, η, ε, h⟩ := ha y
      ⟨1, fun _ => 0, fun _ => _, fun _ => _, fun _ => η, fun _ => ε,
        (Fin.sum_univ_one _).trans h⟩⟩

end Supplements
