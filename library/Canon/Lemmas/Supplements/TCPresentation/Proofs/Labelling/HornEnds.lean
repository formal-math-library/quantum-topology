/-
Source and target of multi-simplicial spaces as Kan fibrations, tested on horns.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.HomFamilies

/-!
# Source and target as Kan fibrations

Source and target fibre a multi-simplicial space if families with given ends extend from horns to
simplices.

## Main definitions and results

* `Supplements.HornEnds.firstEnd`, `Supplements.HornEnds.later`: maps of multi-indices.
* `Supplements.HornEnds.hasFibrantEnds_of_horn`: source and target of a multi-simplicial space.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open ComparisonTheorems.TCPresentation Canon Canon.MultiSimplicialSpace

namespace Supplements.HornEnds

open SSet.modelCategoryQuillen in
/-- Kan fibrations are tested on horns. -/
theorem fibration_of_horn {X Z : SSet.{u}} {p : X ⟶ Z} (h : ∀ {N : ℕ} {i : Fin (N + 2)}
    {f : (Λ[N + 1, i] : SSet.{u}) ⟶ X} {t : (Δ[N + 1] : SSet.{u}) ⟶ Z},
      f ≫ p = Λ[N + 1, i].ι ≫ t → ∃ l, Λ[N + 1, i].ι ≫ l = f ∧ l ≫ p = t) : Fibration p := by
  rw [fibration_iff]
  intro A B j hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨N, ⟨i⟩⟩ := hj
  exact ⟨fun {f t} sq => let ⟨l, h₁, h₂⟩ := h sq.w; ⟨⟨⟨l, h₁, h₂⟩⟩⟩⟩

variable {n : ℕ}

/-- The maps of multi-indices that pick the ends in the first direction. -/
abbrev firstEnd (k : MultiSimplex n) (ε : Fin 2) :
    (MultiSimplex.cons n).obj (⦋0⦌, k) ⟶ (MultiSimplex.cons n).obj (⦋1⦌, k) :=
  (MultiSimplex.cons n).map (X := (⦋0⦌, k)) (Y := (⦋1⦌, k)) (SimplexCategory.δ ε, 𝟙 k)

/-- A map of multi-indices in all directions but the first. -/
abbrev later {k k' : MultiSimplex n} (a : SimplexCategory) (w : k' ⟶ k) :
    (MultiSimplex.cons n).obj (a, k') ⟶ (MultiSimplex.cons n).obj (a, k) :=
  (MultiSimplex.cons n).map (X := (a, k')) (Y := (a, k)) (𝟙 a, w)

/-- The map of multi-indices of the degeneracies in the first direction. -/
abbrev firstDegeneracy (k : MultiSimplex n) :
    (MultiSimplex.cons n).obj (⦋1⦌, k) ⟶ (MultiSimplex.cons n).obj (⦋0⦌, k) :=
  (MultiSimplex.cons n).map (X := (⦋1⦌, k)) (Y := (⦋0⦌, k)) (SimplexCategory.σ 0, 𝟙 k)

/-- The ends of a degenerate simplex. -/
theorem firstEnd_comp_firstDegeneracy (k : MultiSimplex n) (ε : Fin 2) :
    firstEnd k ε ≫ firstDegeneracy k = 𝟙 _ :=
  ((MultiSimplex.cons n).map_comp _ _).symm.trans ((congrArg (MultiSimplex.cons n).map
    (Prod.ext (SimplexCategory.isTerminalZero.hom_ext _ _) (Category.comp_id _))).trans
      ((MultiSimplex.cons n).map_id _))

/-- Source and target fibre a multi-simplicial space if horns with given ends extend. -/
theorem hasFibrantEnds_of_horn {X : MultiSimplicialSpace.{u} (n + 1)}
    (h : ∀ (k : MultiSimplex n) {N : ℕ} {i : Fin (N + 2)}
      (f : (Λ[N + 1, i] : SSet.{u}) ⟶ X.obj (op ((MultiSimplex.cons n).obj (⦋1⦌, k))))
      (t : Fin 2 → ((Δ[N + 1] : SSet.{u}) ⟶ X.obj (op ((MultiSimplex.cons n).obj (⦋0⦌, k))))),
      (∀ ε, f ≫ X.map (firstEnd k ε).op = Λ[N + 1, i].ι ≫ t ε) →
        ∃ l, Λ[N + 1, i].ι ≫ l = f ∧ ∀ ε, l ≫ X.map (firstEnd k ε).op = t ε) :
    HasFibrantEnds X := by
  intro k
  refine fibration_of_horn fun {N i f t} w => ?_
  obtain ⟨l, hl, hl'⟩ := h k.unop f (fun ε => t ≫ ![snd _ _, fst _ _] ε) fun ε => by
    refine Eq.trans ?_ ((congrArg (· ≫ ![snd _ _, fst _ _] ε) w).trans (Category.assoc _ _ _))
    fin_cases ε
    · exact (congrArg (f ≫ ·) (CartesianMonoidalCategory.lift_snd _ _).symm).trans
        (Category.assoc _ _ _).symm
    · exact (congrArg (f ≫ ·) (CartesianMonoidalCategory.lift_fst _ _).symm).trans
        (Category.assoc _ _ _).symm
  refine ⟨l, hl, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (l ≫ ·)
      (CartesianMonoidalCategory.lift_fst _ _)).trans (hl' 1))
  · exact (Category.assoc _ _ _).trans ((congrArg (l ≫ ·)
      (CartesianMonoidalCategory.lift_snd _ _)).trans (hl' 0))

end Supplements.HornEnds
