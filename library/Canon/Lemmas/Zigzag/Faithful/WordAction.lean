/-
Words of equivalences satisfying the braid relations.
-/
import Canon.Lemmas.Braid.Basic
import Canon.Zigzag.TwistFunctor
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.GroupTheory.Perm.Basic

/-!
# Words of equivalences satisfying the braid relations

Composition with an equivalence permutes the isomorphism classes of endofunctors. If equivalences
satisfy far commutation and the braid relation up to isomorphism, these permutations satisfy
Artin's relations, so words of the same braid act by isomorphic functors.

## Main results

* `ZigzagAlgebra.nonempty_wordFunctor_iso_of_relations`: equal braids act by isomorphic functors.
-/

universe v w

open CategoryTheory

noncomputable section

namespace ZigzagAlgebra

variable {C : Type v} [Category.{w} C]

/-- Composition with an equivalence, as a permutation of the classes of endofunctors. -/
def compPerm (e : C ≌ C) : Equiv.Perm (Quotient (isIsomorphicSetoid (C ⥤ C))) where
  toFun := Quotient.map (· ⋙ e.functor) fun _ _ ⟨α⟩ => ⟨Functor.isoWhiskerRight α _⟩
  invFun := Quotient.map (· ⋙ e.inverse) fun _ _ ⟨α⟩ => ⟨Functor.isoWhiskerRight α _⟩
  left_inv := Quotient.ind fun G => Quotient.sound
    ⟨Functor.associator G _ _ ≪≫ Functor.isoWhiskerLeft G e.unitIso.symm ≪≫ G.rightUnitor⟩
  right_inv := Quotient.ind fun G => Quotient.sound
    ⟨Functor.associator G _ _ ≪≫ Functor.isoWhiskerLeft G e.counitIso ≪≫ G.rightUnitor⟩

/-- Equivalences satisfying the braid relations up to isomorphism: words of the same braid act by
isomorphic functors. -/
theorem nonempty_wordFunctor_iso_of_relations {n : ℕ} (E : Fin n → (C ≌ C))
    (hcomm : ∀ i j : Fin n, (i : ℕ) + 2 ≤ j →
      Nonempty ((E i).functor ⋙ (E j).functor ≅ (E j).functor ⋙ (E i).functor))
    (hbraid : ∀ i j : Fin n, (i : ℕ) + 1 = j →
      Nonempty ((E i).functor ⋙ (E j).functor ⋙ (E i).functor ≅
        (E j).functor ⋙ (E i).functor ⋙ (E j).functor))
    (p q : List (Fin n × Bool))
    (h : Braid.BraidGroup.mk (n + 1) (FreeGroup.mk p) =
      Braid.BraidGroup.mk (n + 1) (FreeGroup.mk q)) :
    Nonempty (wordFunctor E p ≅ wordFunctor E q) := by
  let f : Fin (n + 1 - 1) → Equiv.Perm (Quotient (isIsomorphicSetoid (C ⥤ C))) :=
    fun i => compPerm (E i)
  let φ := Braid.BraidGroup.lift f
    (fun i j hij => Equiv.ext (Quotient.ind fun G => Quotient.sound
      ((hcomm i j hij).map fun α => Functor.associator G _ _ ≪≫
        Functor.isoWhiskerLeft G α.symm ≪≫ (Functor.associator G _ _).symm)))
    fun i j hij => Equiv.ext (Quotient.ind fun G => Quotient.sound
      ((hbraid i j hij).map fun α => Functor.associator _ _ _ ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft G α ≪≫ (Functor.associator _ _ _).symm ≪≫
          (Functor.associator _ _ _).symm))
  have hφ : ∀ w : List (Fin n × Bool), FreeGroup.lift f (FreeGroup.mk w) ⟦𝟭 C⟧ =
      ⟦wordFunctor E w⟧ := by
    intro w
    induction w with
    | nil => rfl
    | cons x w ih =>
      obtain ⟨i, b⟩ := x
      have hc : (FreeGroup.mk ((i, b) :: w) : FreeGroup (Fin (n + 1 - 1))) =
          FreeGroup.mk [(i, b)] * FreeGroup.mk w :=
        (FreeGroup.mul_mk (L₁ := [(i, b)]) (L₂ := w)).symm
      rw [hc, map_mul, Equiv.Perm.mul_apply]
      refine (congrArg (FreeGroup.lift f (FreeGroup.mk [(i, b)])) ih).trans ?_
      cases b
      · rfl
      · rfl
  exact Quotient.exact ((hφ p).symm.trans
    ((congrArg (fun σ : Equiv.Perm _ => σ ⟦𝟭 C⟧) (congrArg φ h)).trans (hφ q)))

end ZigzagAlgebra
