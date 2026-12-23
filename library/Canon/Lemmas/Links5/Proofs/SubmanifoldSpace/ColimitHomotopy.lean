import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.CategoryTheory.Monoidal.Limits.Preserves

/-!
# Homotopies of maps of colimits of sequences

The product with an interval commutes with colimits. So homotopies of maps of sequences that commute
with the steps give a homotopy of the maps of the colimits.

## Main definitions

* `Links5.SubmanifoldSpace.colimHomotopy`: the homotopy of maps of colimits.
-/

open CategoryTheory Limits MonoidalCategory Simplicial

noncomputable section

namespace Links5.SubmanifoldSpace

variable {A B A' B' : ℕ ⥤ SSet.{0}} (H : A ⋙ tensorRight Δ[1] ⟶ B)

/-- The homotopy of maps of colimits given by a homotopy of maps of sequences. -/
def colimHomotopy : colimit A ⊗ Δ[1] ⟶ colimit B :=
  (preservesColimitIso (tensorRight Δ[1]) A).hom ≫ colimMap H

/-- The homotopy on a stage of the colimit. -/
theorem ι_colimHomotopy (q : ℕ) :
    colimit.ι A q ▷ Δ[1] ≫ colimHomotopy H = H.app q ≫ colimit.ι B q :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ colimMap _)
    (ι_preservesColimitIso_hom (tensorRight Δ[1]) _ q)).trans (ι_colimMap _ q))

variable {H}

/-- The homotopy begins where the homotopies of the stages begin. -/
theorem ι₀_colimHomotopy {φ : A ⟶ B} (h : ∀ q, SSet.ι₀ ≫ H.app q = φ.app q) :
    SSet.ι₀ ≫ colimHomotopy H = colimMap φ :=
  colimit.hom_ext fun q => (congrArg (SSet.ι₀ ≫ ·) (ι_colimHomotopy H q)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ colimit.ι B q) (h q)).trans
      (ι_colimMap φ q).symm))

/-- The homotopy ends where the homotopies of the stages end. -/
theorem ι₁_colimHomotopy {φ : A ⟶ B} (h : ∀ q, SSet.ι₁ ≫ H.app q = φ.app q) :
    SSet.ι₁ ≫ colimHomotopy H = colimMap φ :=
  colimit.hom_ext fun q => (congrArg (SSet.ι₁ ≫ ·) (ι_colimHomotopy H q)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ colimit.ι B q) (h q)).trans
      (ι_colimMap φ q).symm))

/-- Homotopies that commute with maps of sequences commute with the maps of colimits. -/
theorem colimMap_colimHomotopy {H' : A' ⋙ tensorRight Δ[1] ⟶ B'} {a : A ⟶ A'} {b : B ⟶ B'}
    (h : ∀ q, a.app q ▷ Δ[1] ≫ H'.app q = H.app q ≫ b.app q) :
    colimMap a ▷ Δ[1] ≫ colimHomotopy H' = colimHomotopy H ≫ colimMap b := by
  refine (isColimitOfPreserves (tensorRight Δ[1]) (colimit.isColimit _)).hom_ext fun q => ?_
  change colimit.ι A q ▷ Δ[1] ≫ _ ≫ _ = colimit.ι A q ▷ Δ[1] ≫ _ ≫ _
  rw [← comp_whiskerRight_assoc, ι_colimMap, comp_whiskerRight_assoc, ι_colimHomotopy,
    ← Category.assoc, h, Category.assoc, ← Category.assoc _ (colimHomotopy H), ι_colimHomotopy,
    Category.assoc, ι_colimMap]

end Links5.SubmanifoldSpace
