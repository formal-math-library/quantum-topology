import Canon.Lemmas.FusionFieldTheory.LaxCoslice.SegalLevels
import Canon.Lemmas.HigherCat.LoopingCell
import Canon.Lemmas.HigherCat.LoopingSlice
import Canon.Lemmas.HigherCat.UnderlyingSegalNUple

/-!
# Maps of double deloopings

A 3-uple Segal space that is contractible at the multi-indices with a zero among the first two
entries is determined by its double looping.  So a map of such spaces is a levelwise weak
equivalence when its double looping is one.

## Main results

* `Supplements.isWeakEquivalence_app_of_iteratedLooping`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace Supplements

variable {F F' : NUpleSimplicialSpace.{u} 3} {t : F ⟶ F'}

/-- **Maps of double deloopings.**  A map of 3-uple Segal spaces, contractible at the multi-indices
with a zero among the first two entries, is a levelwise weak equivalence when its double looping is
one. -/
theorem isWeakEquivalence_app_of_iteratedLooping (hF : IsNUpleSegal F) (hF' : IsNUpleSegal F')
    (h : ∀ c, c 0 = ⦋0⦌ ∨ c 1 = ⦋0⦌ → IsWeakEquivalence (toUnit (F.obj (op c))))
    (h' : ∀ c, c 0 = ⦋0⦌ ∨ c 1 = ⦋0⦌ → IsWeakEquivalence (toUnit (F'.obj (op c)))) (x : F.Obj)
    (ht : ∀ K, IsWeakEquivalence ((iteratedLoopingMap (n := 1) 2 t (x := x) rfl).app K))
    (c : Fin 3 → SimplexCategory) : IsWeakEquivalence (t.app (op c)) := by
  have z (L : Fin 3 → SimplexCategory) (i : Fin 3) (hi : i.val < 2) (h : L i = ⦋0⦌) :
      L 0 = ⦋0⦌ ∨ L 1 = ⦋0⦌ := by
    obtain rfl | rfl := (by decide : ∀ i : Fin 3, i.val < 2 → i = 0 ∨ i = 1) i hi
    exacts [.inl h, .inr h]
  have e (a : SimplexCategory) : IsWeakEquivalence (t.app (op (loopIndex (n := 1) 2 fun _ => a))) :=
    (isWeakEquivalence_toCell (n := 1) 2 F x (fun K => IsNUpleSegal.kanComplex_obj hF 0 K.unop)
      (fun L i hi hL _ => h L (z L i hi hL)) fun _ => a).of_comp_left <| by
        rw [← iteratedLoopingMap_app_comp_toCell (n := 1) 2 t rfl]
        exact (ht _).comp (isWeakEquivalence_toCell (n := 1) 2 F' (objMap t x)
          (fun K => IsNUpleSegal.kanComplex_obj hF' 0 K.unop)
          (fun L i hi hL _ => h' L (z L i hi hL)) _)
  have s (i : Fin 3) (hi : i.val < 2) (c d : Fin 3 → SimplexCategory)
      (hd : ∀ j, (sliceFunctor i c).obj ⦋1⦌ j = d j) (h₁ : IsWeakEquivalence (t.app (op d))) :
      IsWeakEquivalence (t.app (op c)) := by
    obtain rfl := funext hd
    rw [show c = (sliceFunctor i c).obj (c i) from funext fun j => by
      by_cases hj : j = i <;> simp [sliceFunctor, hj]]
    have h₀ := z ((sliceFunctor i c).obj ⦋0⦌) i hi (by simp [sliceFunctor])
    refine FusionFieldTheory.isWeakEquivalence_app_of_isSegalSpace
      (Functor.whiskerLeft (sliceFunctor i c).op t) (hF i c) (hF' i c) ?_ h₁ (c i).len
    refine (h' _ h₀).of_comp_right ?_
    rw [toUnit_unique (_ ≫ toUnit _) (toUnit _)]
    exact h _ h₀
  exact s 0 (by decide) c _ (fun j => by fin_cases j <;> rfl) (s 1 (by decide) ![⦋1⦌, c 1, c 2] _
    (fun j => by fin_cases j <;> rfl) (e (c 2)))

end Supplements
