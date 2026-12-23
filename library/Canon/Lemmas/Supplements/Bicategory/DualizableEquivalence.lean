import Canon.Lemmas.Bicategory.HomotopyCategoryMonoidal
import Canon.Lemmas.Bicategory.MapDualPair

/-!
# Full dualizability is invariant under equivalence

Let `x` and `y` be equivalent objects of a monoidal bicategory. The evaluation and the coevaluation
of a dual pair with left object `x`, composed with the equivalence, form a dual pair with left
object `y`: in the homotopy category this is the transport of an exact pairing along an isomorphism.
So `y` is fully dualizable when `x` is.

## Main results

* `Supplements.DualPairs.nonempty_cusps_of_equivalence`: the cusp 2-cells of the composites.
* `Supplements.DualPairs.isFullyDualizableObject_of_equivalence`,
  `Supplements.DualPairs.isFullyDualizableObject_iff_of_equivalence`
-/

open CategoryTheory CategoryTheory.Bicategory

universe w v u

namespace Supplements.DualPairs

variable {B : Type u} [Bicategory.{w, v} B] {M : MonoidalBicategory B}

/-- The evaluation and the coevaluation of a dual pair, composed with an equivalence from its left
object to `y`, have cusp 2-cells at `y` and at the right object. -/
theorem nonempty_cusps_of_equivalence (P : M.DualPair) {y : B} (e : P.left ≌ y) :
    Nonempty (M.leftCuspPath (M.tensorHom e.inv (𝟙 P.right) ≫ P.ev)
      (P.coev ≫ M.tensorHom (𝟙 P.right) e.hom) ≅ 𝟙 y) ∧
    Nonempty (M.rightCuspPath (M.tensorHom e.inv (𝟙 P.right) ≫ P.ev)
      (P.coev ≫ M.tensorHom (𝟙 P.right) e.hom) ≅ 𝟙 P.right) := by
  let := Ho.monoidalCategory M
  let := Ho.exactPairing P
  let i : (⟨y⟩ : Ho B) ≅ ⟨P.left⟩ := Ho.isoMk e.inv e.hom e.counit e.unit.symm
  let := exactPairingCongrRight (X := (⟨P.right⟩ : Ho B)) i
  constructor <;> refine Ho.nonempty_iso_of_homMk_eq ?_
  · have h := ExactPairing.coevaluation_evaluation (⟨P.right⟩ : Ho B) ⟨y⟩
    rw [← cancel_epi (MonoidalCategoryStruct.rightUnitor (⟨y⟩ : Ho B)).inv,
      ← cancel_mono (MonoidalCategoryStruct.leftUnitor (⟨y⟩ : Ho B)).hom] at h
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id] at h
    exact h
  · have h := ExactPairing.evaluation_coevaluation (⟨P.right⟩ : Ho B) ⟨y⟩
    rw [← cancel_epi (MonoidalCategoryStruct.leftUnitor (⟨P.right⟩ : Ho B)).inv,
      ← cancel_mono (MonoidalCategoryStruct.rightUnitor (⟨P.right⟩ : Ho B)).hom] at h
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id] at h
    exact h

/-- The tensor product of two equivalences has all adjoints. -/
theorem hasAllAdjoints_tensorHom {a b c d : B} (e : a ≌ b) (f : c ≌ d) :
    HasAllAdjoints (M.tensorHom e.hom f.hom) :=
  HasAllAdjoints.hom (Bicategory.Equivalence.mkOfAdjointifyCounit
    (f := M.tensorHom e.hom f.hom) (g := M.tensorHom e.inv f.inv)
    ((M.tensorIdIso a c).symm ≪≫ M.tensorHomIso e.unit f.unit ≪≫
      (tensorator M.tensor e.hom e.inv f.hom f.inv).symm)
    (tensorator M.tensor e.inv e.hom f.inv f.hom ≪≫ M.tensorHomIso e.counit f.counit ≪≫
      M.tensorIdIso b d))

/-- An object equivalent to a fully dualizable object is fully dualizable. -/
theorem isFullyDualizableObject_of_equivalence {x y : B} (e : x ≌ y)
    (hx : M.IsFullyDualizableObject x) : M.IsFullyDualizableObject y := by
  obtain ⟨P, rfl, hev, hcoev⟩ := hx
  obtain ⟨⟨i⟩, ⟨j⟩⟩ := nonempty_cusps_of_equivalence P e
  exact ⟨⟨y, P.right, _, _, i, j⟩, rfl,
    (hasAllAdjoints_tensorHom e.symm (Bicategory.Equivalence.id P.right)).comp hev,
    hcoev.comp (hasAllAdjoints_tensorHom (Bicategory.Equivalence.id P.right) e)⟩

/-- Of two equivalent objects, one is fully dualizable exactly when the other is. -/
theorem isFullyDualizableObject_iff_of_equivalence {x y : B} (e : x ≌ y) :
    M.IsFullyDualizableObject x ↔ M.IsFullyDualizableObject y :=
  ⟨isFullyDualizableObject_of_equivalence e, isFullyDualizableObject_of_equivalence e.symm⟩

end Supplements.DualPairs
