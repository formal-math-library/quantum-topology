import Canon.Other.Proofs.Lemmas.Category.Center.Projector
import Canon.Other.Proofs.Lemmas.Category.Splitting.FamilyCongr

/-!
# The duals of a splitting family

When the members of a finite splitting family are isomorphic to their double duals, their duals
form a splitting family.

## Main results

* `Canon.IsSplittingFamily.rightDual`
-/

open CategoryTheory MonoidalCategory

namespace Canon

variable {k : Type*} [Field k] {C : Type*} [Category C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  {ι : Type*} {s : ι → C}

/-- The duals of the members of a finite splitting family form a splitting family. -/
theorem IsSplittingFamily.rightDual [Finite ι] (h : IsSplittingFamily k s)
    (ψ : ∀ i, s i ≅ (((s i)ᘁ)ᘁ : C)) : IsSplittingFamily k fun i => ((s i)ᘁ : C) := by
  choose σ hσ using h.exists_rightDual_iso
  have hinj : Function.Injective σ := fun i j hij =>
    h.eq_of_rightDual_iso ψ ((hσ i).some ≪≫ eqToIso (congrArg s hij) ≪≫ (hσ j).some.symm)
  exact h.of_equiv_iso (Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj))
    fun i => (hσ i).some.symm

end Canon
