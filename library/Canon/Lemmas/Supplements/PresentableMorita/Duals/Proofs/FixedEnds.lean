import Canon.Lemmas.Supplements.PresentableMorita.Duals.PointFamily
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.PointArrows
import Canon.Lemmas.FurtherNotions.SelfModule.ChangeOfAlgebra

/-!
# Points of arrows, with and without fixed ends

The points of the objects of a Morita category are unique.  So the points of an arrow are the same
whether or not the points of its ends are fixed.

## Main result

* `Supplements.isEquivalence_forgetEnds`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat
open Supplements.FamilyBicat

noncomputable section

namespace Supplements

variable {Ψ Φ : SimplicialObject SSet.{u}} (π : Ψ ⟶ Φ) {a b : Ψ _⦋0⦌ _⦋0⦌}
  (M : (arrowsBetween Φ ((π.app (op ⦋0⦌)).app _ a) ((π.app (op ⦋0⦌)).app _ b) : SSet.{u}) _⦋0⦌)

/-- The points of an arrow, without fixed points of its ends. -/
def forgetEnds : pointsOver π a b M ⟶ (fibre (π.app (op ⦋1⦌)) M.1 : SSet.{u}) :=
  SSet.Subcomplex.lift ((fibre (arrowsMap π a b) M).ι ≫ (arrowsBetween Ψ a b).ι)
    (range_le_fibre _ _ _ (by
      have h : arrowsMap π a b ≫ (arrowsBetween Φ _ _).ι =
          (arrowsBetween Ψ a b).ι ≫ π.app (op ⦋1⦌) := SSet.Subcomplex.lift_ι _ _
      rw [Category.assoc, ← h, ← Category.assoc, fibre_ι_comp, SSet.const_comp]
      rfl))

/-- **The points of an arrow do not depend on fixed points of its ends.** -/
theorem isEquivalence_forgetEnds (hρ : IsCoCartesianFibration (relEnds π))
    (h₀ : (MorphismProperty.monomorphisms SSet.{u}).rlp (π.app (op ⦋0⦌)))
    [SSet.Quasicategory (Φ _⦋1⦌)] (hπ : IsIsofibration (π.app (op ⦋1⦌))) :
    IsEquivalence (forgetEnds π M) := by
  have hr := rlp_relEnds_fst h₀
  have := SSet.quasicategory_of_rlp hr
  have hρi := isIsofibration_of_isCoCartesianFibration hρ
  have := SSet.ChainColimit.quasicategory_stdSimplex.{u} 0
  obtain ⟨j, hj, sq⟩ := isPullback_arrowsMap (π := π) a b
  have sq₁ := (isPullback_fibre_const (arrowsMap π a b) M).paste_horiz sq
  have h₁ := IsCartesianSquare.of_isPullback sq₁ hρi
  have := hπ.1
  have hr' := FurtherNotions.isEquivalence_of_rlp hr
  have h₂ : IsCartesianSquare (𝟙 (Ψ _⦋1⦌)) (relEnds π) (π.app (op ⦋1⦌)) (pullback.fst _ _) :=
    IsCartesianSquare.of_isEquivalence (by rw [relEnds_fst, Category.id_comp])
      (isEquivalence_of_isIso _) hr'
  have h₃ := (h₂.paste_iff sq₁.w).1 h₁
  have h₄ := IsCartesianSquare.of_isPullback (isPullback_fibre_const (π.app (op ⦋1⦌)) M.1) hπ
  have hι : forgetEnds π M ≫ (fibre (π.app (op ⦋1⦌)) M.1).ι =
      (fibre (arrowsMap π a b) M).ι ≫ (arrowsBetween Ψ a b).ι := SSet.Subcomplex.lift_ι _ _
  have := (isCoCartesianFibration_arrowsMap hρ a b).1
  have : SSet.Quasicategory (pointsOver π a b M) := quasicategory_fibre _ _
  have : SSet.Quasicategory (fibre (π.app (op ⦋1⦌)) M.1 : SSet.{u}) :=
    have := hπ.2.2.1
    quasicategory_fibre _ _
  refine ((h₄.paste_iff (c := forgetEnds π M) (d := SSet.stdSimplex.isTerminalObj₀.from _)
    (k := 𝟙 _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)).2 ?_).isEquivalence
      (isEquivalence_of_isIso _)
  rw [hι, Category.id_comp]
  rw [Category.comp_id, Category.assoc, hj, SSet.const_comp] at h₃
  exact h₃

end Supplements

end
