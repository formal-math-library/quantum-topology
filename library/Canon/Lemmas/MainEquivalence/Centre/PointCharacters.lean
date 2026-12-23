import Canon.MainEquivalence.PinnedCentre
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# The points of a diagonalisable group

The points of the diagonalisable group with the characters `A` over an algebraically closed field
are the characters of `A`. If `A` is finite, an element of `A` that is trivial at all points is
zero.

## Main results

* `SatakeTheory.MainEquivalence.exists_pointCharacter_eq`: points with given values.
* `SatakeTheory.MainEquivalence.eq_zero_of_pointCharacter_eq_one`: the points separate characters.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LanglandsStatement
open scoped MonObj

namespace SatakeTheory.MainEquivalence

variable {k A : Type u} [Field k] [AddCommGroup A]

theorem val_pointCharacter (χ : A)
    (z : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ hopfGroup k (AddMonoidAlgebra k A)) :
    (pointCharacter χ z : k) = algHomEquivSpec.symm
      (toUnit ((Spec (.of k)).asOver (Spec (.of k))) ≫ z) (AddMonoidAlgebra.single χ 1) :=
  rfl

theorem pointCharacter_add (χ χ' : A) :
    pointCharacter (k := k) (χ + χ') = pointCharacter χ * pointCharacter χ' := by
  ext z
  rw [MonoidHom.mul_apply, Units.val_mul, val_pointCharacter, val_pointCharacter,
    val_pointCharacter, ← map_mul, AddMonoidAlgebra.single_mul_single, one_mul]

/-- The terminal object of schemes over a field is the spectrum of the field. -/
instance isIso_toUnit_spec : IsIso (toUnit ((Spec (.of k)).asOver (Spec (CommRingCat.of k)))) := by
  have e := Over.w (toUnit ((Spec (.of k)).asOver (Spec (CommRingCat.of k))))
  have h : ((Spec (.of k)).asOver (Spec (CommRingCat.of k))).hom = 𝟙 _ :=
    (congrArg Spec.map (CommRingCat.hom_ext Algebra.algebraMap_self)).trans (Spec.map_id _)
  have e' : (Over.forget _).map (toUnit ((Spec (.of k)).asOver (Spec (CommRingCat.of k)))) = 𝟙 _ :=
    (Category.comp_id _).symm.trans (e.trans h)
  have : IsIso ((Over.forget _).map (toUnit ((Spec (.of k)).asOver (Spec (CommRingCat.of k))))) := by
    rw [e']
    exact IsIso.id _
  exact isIso_of_reflects_iso _ (Over.forget _)

/-- The points are the characters of the character group. -/
theorem exists_pointCharacter_eq (f : Multiplicative A →* kˣ) :
    ∃ z, ∀ χ : A, pointCharacter χ z = f (.ofAdd χ) := by
  let g := AddMonoidAlgebra.lift k k A ((Units.coeHom k).comp f)
  refine ⟨inv (toUnit ((Spec (.of k)).asOver (Spec (CommRingCat.of k)))) ≫ algHomEquivSpec g,
    fun χ => Units.ext ?_⟩
  rw [val_pointCharacter, IsIso.hom_inv_id_assoc, Equiv.symm_apply_apply]
  simp [g]

/-- A character that is trivial at all points is zero. -/
theorem eq_zero_of_pointCharacter_eq_one [IsAlgClosed k] [CharZero k] [Finite A] {χ : A}
    (h : pointCharacter (k := k) χ = 1) : χ = 0 := by
  by_contra hχ
  obtain ⟨f, hf⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Multiplicative A) k
    (a := .ofAdd χ) hχ
  obtain ⟨z, hz⟩ := exists_pointCharacter_eq f
  exact hf ((hz χ).symm.trans (DFunLike.congr_fun h z))

end SatakeTheory.MainEquivalence

end
