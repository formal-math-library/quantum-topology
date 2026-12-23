import Canon.Lemmas.HigherCat.HomotopyPullback
import Canon.Lemmas.HigherCat.SegalComposition

/-!
# Homotopy fibre products along a homotopy pullback square

Along a homotopy pullback square of Kan complexes the homotopy fibre products over the two bases
agree.

## Main results

* `TangleGeneral.isWeakEquivalence_hoPullback_map_of_isHomotopyPullback`
-/

universe u

open CategoryTheory Simplicial HigherCat HomotopicalAlgebra SSet.modelCategoryQuillen

namespace TangleGeneral

variable {X A X' B I : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex A] [SSet.KanComplex X']
  [SSet.KanComplex B] [SSet.KanComplex I] {α : X ⟶ X'} {e : X ⟶ A} {e' : X' ⟶ B} {g : A ⟶ B}

/-- A homotopy pullback square induces weak equivalences of the homotopy fibre products with
anything mapping to its first base. -/
theorem isWeakEquivalence_hoPullback_map_of_isHomotopyPullback
    (h : IsHomotopyPullback α e e' g) {m : I ⟶ A} {m' : I ⟶ B} (hm : m ≫ g = 𝟙 I ≫ m') :
    IsWeakEquivalence (hoPullback.map α (𝟙 I) g h.w.symm hm) := by
  obtain rfl : m' = m ≫ g := by rw [hm, Category.id_comp]
  have := fibration_hoPullback_snd e (𝟙 A)
  have := fibration_hoPullback_snd e' g
  have := kanComplex_hoPullback e (𝟙 A)
  have := kanComplex_hoPullback e' g
  let Ψ : hoPullback e (𝟙 A) ⟶ hoPullback e' g :=
    hoPullback.map α (𝟙 A) g h.w.symm (by simp)
  have hΨ : IsWeakEquivalence Ψ := by
    refine (isWeakEquivalence_hoPullback_lift_id e).of_comp_left ?_
    have l : hoPullback.lift (a := 𝟙 X) (b := e) (f := e) (g := 𝟙 A) (by simp) ≫ Ψ =
        hoPullback.lift h.w := by
      rw [hoPullback.lift_map]
      exact hoPullback.lift_congr _ (Category.id_comp _) (Category.comp_id _)
    rw [l]
    exact h.isWeakEquivalence_lift
  refine isWeakEquivalence_of_isPullback_of_isPullback hΨ
    ((hoPullback.map_snd _ _ _ _ _).trans (Category.comp_id _))
    (isPullback_hoPullback_map_snd_of_eq m e' g (g' := m ≫ g) (by simp))
    (isPullback_hoPullback_map_snd_of_eq m e (𝟙 A) (g' := m) (by simp)) ?_ ?_
  · exact hoPullback.hom_ext (by simp [Ψ]) (by simp [Ψ]) (by simp [Ψ])
  · simp

end TangleGeneral
