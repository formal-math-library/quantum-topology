/-
Nondegeneracy read on equivalences from the sylleptic centre.
-/
import Canon.HigherFusion.FusionTwo.Nondegenerate
import Canon.Lemmas.Supplements.FusionTwo.LineEquivalence
import Canon.Lemmas.Supplements.FusionTwo.LinearCentre

/-!
# Nondegeneracy and equivalences from the centre

Nondegeneracy asks for a linear equivalence from `2Vect` to the sylleptic centre that carries the
line to the unit. An equivalence from the centre to `2Vect` that carries the unit to a line will do
as well.

* `HigherFusion.isNondegenerate_iff_exists_line`: this comparison.
-/

universe x w v u

open CategoryTheory Bicategory

namespace HigherFusion

variable {k : Type x} [Field k] [IsAlgClosed k] {B : Type u} [Bicategory.{w, v} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
  {MB : MonoidalBicategory B}
  {Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
    MB.tensorUnit MB.twoUnitors}

/-- A braided monoidal 2-category is nondegenerate when it is linear and some linear equivalence
from its sylleptic centre to `2Vect` carries the unit object to a line. -/
theorem isNondegenerate_iff_exists_line : IsNondegenerate k Br ↔ MB.IsLinear k ∧
    ∃ (F : SyllepticCentre Br ⥤ᵖ GradedTwoVect k PUnit.{1}) (u : SyllepticCentre Br),
      IsLinearBiequivalence k F ∧ Supplements.SyllepticCentre.IsUnitObject u ∧
        Nonempty (Unique (F.obj u).ι) := by
  refine ⟨fun ⟨hB, I, u, hI, hu, ⟨e⟩⟩ => ⟨hB, ?_⟩, fun ⟨hB, F, u, hF, hu, ⟨_⟩⟩ => ⟨hB, ?_⟩⟩
  · have := hB.toLocallyLinear
    have := Supplements.locallyLinear_syllepticCentre (k := k) (Br := Br)
    obtain ⟨F, hF⟩ := hI.exists_inverse
    have hL : Simple (𝟙 (GradedTwoVect.unitObj k PUnit.{1})) :=
      @GradedTwoVect.simple_id_of_unique k _ _ _ (inferInstanceAs (Unique Unit))
    have h := (simple_id_obj_iff hF.isEquivalence.isBiequivalence).2
      ((FurtherNotions.Presemisimple.simple_id_iff_of_equivalent
        ⟨e.hom, e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩).1
          ((simple_id_obj_iff hI.isEquivalence.isBiequivalence).2 hL))
    exact ⟨F, u, hF, hu,
      Fintype.card_eq_one_iff_nonempty_unique.1 (GradedTwoVect.card_of_simple_id _ h)⟩
  · obtain ⟨I, hI⟩ := hF.exists_inverse
    exact ⟨I, u, hI, hu, nonempty_equivalence_line hI.isEquivalence.isBiequivalence
      ((simple_id_obj_iff hF.isEquivalence.isBiequivalence).1
        (GradedTwoVect.simple_id_of_unique _))⟩

end HigherFusion
