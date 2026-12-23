/-
The morphisms of Blanchet's category.
-/
import Canon.Lemmas.Homfly.SUNSkein.YoungHom
import Canon.SkeinStructure.NegligibleSkein

/-!
# The morphisms of Blanchet's category

An object of Blanchet's category `H^{(N,K,a)}` is a row of oriented points with an idempotent `p`
of the framed HOMFLY-PT skein category.  The morphisms from `p` to `q` are the `p f q`, where `f` is
a combination of tangles, up to the negligible ones.

## Main results

* `SkeinStructure.NegligibleSkeinCategory.exists_hom`: the morphisms.
-/

open CategoryTheory

universe w

namespace SkeinStructure.NegligibleSkeinCategory

variable (k : Type w) [Field k] (N : ℕ) (a s : kˣ)

/-- **The morphisms of `H^{(N,K,a)}`.**  Let `P X` be the row of points and the idempotent that
define the object `X`.  Every morphism `f` of the skein category between the rows of `X` and `Y`
gives the morphism `p f q` from `X` to `Y`.  All morphisms arise so, and `f` gives zero exactly when
`p f q` is negligible: all its composites with morphisms in the opposite direction have quantum
trace zero. -/
theorem exists_hom (K : ℕ) :
    ∃ (P : NegligibleSkeinCategory k N a s K → completedSkein k N a s)
      (T : ∀ X Y, ((P X).X ⟶ (P Y).X) →ₗ[k] (X ⟶ Y)),
      (∀ X, (proj k N a s).obj (P X) = (forget a s).obj X) ∧
      (∀ X Y, Function.Surjective (T X Y)) ∧
      (∀ X Y f, T X Y f = 0 ↔ ∀ g : (P Y).X ⟶ (P X).X, TensorCat.ribbonTrace
        (Homfly.SkeinCategory.twist a _ _ _) ((P X).p ≫ f ≫ (P Y).p ≫ g) = 0) ∧
      (∀ X, T X X (𝟙 _) = 𝟙 _) ∧
      ∀ X Y Z f g, T X Y f ≫ T Y Z g = T X Z (f ≫ (P Y).p ≫ g) := by
  have hP (X : NegligibleSkeinCategory k N a s K) :
      ∃ P, (proj k N a s).obj P = (forget a s).obj X := by
    obtain ⟨⟨P⟩, hX⟩ := X
    exact ⟨P, rfl⟩
  choose P hP using hP
  have hFa : (forget (k := k) (N := N) (K := K) a s).Additive := ⟨rfl⟩
  have hFl : (forget (k := k) (N := N) (K := K) a s).Linear k := ⟨fun _ _ => rfl⟩
  obtain ⟨T, h⟩ := Supplements.exists_hom_negligibleCompletion (negligibleSkeinIdeal k N a s)
    (fun _ => Iff.rfl) (forget a s) (hF := inferInstanceAs (labelledObjects k N a s K).ι.Full)
    (hF' := inferInstanceAs (labelledObjects k N a s K).ι.Faithful) (hFa := hFa) (hFl := hFl)
    id P fun X => eqToIso (hP X).symm
  exact ⟨P, T, hP, h⟩

end SkeinStructure.NegligibleSkeinCategory
