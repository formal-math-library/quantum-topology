import Canon.Lemmas.StringNet.GappedBoundary.VacuumState
import Canon.Published3.StringNet.BoundaryVacuum

/-!
# The vacuum of a lattice with boundary

The vacuum state of the Levin–Wen model with a gapped boundary that a proof uses is the official
one.
-/

universe w v u v₂ u₂

noncomputable section

open CategoryTheory MonoidalCategory TensorCat StringNet

namespace Published3.Links.BoundaryVacuum

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] {V W E : Type*} (L : SurfaceLattice V W E)

/-- The two vacuum states of a lattice with boundary are equal. -/
theorem vacuum_eq (m : SimpleClass M) : L.vacuum k C m = boundaryVacuum k C L m := by
  have hv (split : Bool) {u : C} (i : u ≅ 𝟙_ C) :
      SurfaceLattice.unitorSpin (k := k) split i i i = unitSpin k i split := by
    cases split <;> rfl
  have hw (split : Bool) {u : C} (i : u ≅ 𝟙_ C) (m : M) :
      SurfaceLattice.unitorBoundarySpin (k := k) m split i = unitBoundarySpin k i m split := by
    cases split <;> rfl
  simp only [SurfaceLattice.vacuum, hv, hw]
  rfl

end Published3.Links.BoundaryVacuum
