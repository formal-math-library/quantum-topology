/-
Representations of the group of units of a finite field: a fusion category with a simple
object that is not isomorphic to its dual, and with two distinct isomorphic unit objects.
-/
import Canon.Lemmas.TensorCat.FDRep
import Canon.Lemmas.TensorCat.SignRep
import Canon.Lemmas.TensorCat.VecTwin

/-!
# Models for tests of classes of simple objects

For a finite field `K` the finite-dimensional representations over `K` of its group of
units `Kˣ` form a fusion category, since the order of `Kˣ` is not zero in `K`. It contains
the line on which a unit `u` acts by `u` and the line on which it acts by `u⁻¹`
(`TensorCat.unitsLine K`, `TensorCat.unitsInvLine K`), which are dual to each other and not
isomorphic when `K` has more than three elements.

For any group `G`, `TensorCat.fdRepTwin K G` is the trivial representation on the twin of
the ground field: it is isomorphic to the unit object of `FDRep K G` and different from it.

## Main results

* `TensorCat.fdRep_units_isFusion`: `FDRep K Kˣ` is a fusion category for a finite field `K`.
* `TensorCat.fdRepTwin_simple`, `TensorCat.fdRepTwin_nonempty_iso_unit`,
  `TensorCat.fdRepTwin_ne_unit`: the twin of the unit representation is simple, isomorphic to
  the unit object and not equal to it.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe u

variable (K : Type u) [Field K]

/-- The finite-dimensional representations, over a finite field, of its group of units form a
fusion category: the order of the group is not zero in the field. -/
theorem fdRep_units_isFusion [Finite K] : IsFusion K (FDRep K Kˣ) :=
  have : NeZero ((Nat.card Kˣ : ℕ) : K) := ⟨natCard_units_ne_zero K⟩
  fdRep_isFusion K Kˣ

section Twin

variable (G : Type u) [Group G]

/-- The trivial representation of a group on the twin of the ground field. -/
noncomputable def fdRepTwin : FDRep K G :=
  Action.trivial G (fgModuleCatTwin K)

/-- The trivial representation on the twin of the ground field is isomorphic to the unit
representation. -/
theorem fdRepTwin_nonempty_iso_unit : Nonempty (fdRepTwin K G ≅ 𝟙_ (FDRep K G)) := by
  obtain ⟨e⟩ := fgModuleCatTwin_nonempty_iso_unit K
  refine ⟨Action.mkIso e (fun g => ?_)⟩
  rw [Action.tensorUnit_ρ]
  change 𝟙 _ ≫ e.hom = e.hom ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

/-- The trivial representation on the twin of the ground field is simple. -/
theorem fdRepTwin_simple : Simple (fdRepTwin K G) :=
  have := fdRep_simple_unit K G
  Simple.of_iso (fdRepTwin_nonempty_iso_unit K G).some

/-- The trivial representation on the twin of the ground field is not the unit
representation: the underlying vector spaces differ. -/
theorem fdRepTwin_ne_unit : fdRepTwin K G ≠ 𝟙_ (FDRep K G) := fun h =>
  fgModuleCatTwin_ne_unit K (congrArg Action.V h)

end Twin

end TensorCat
