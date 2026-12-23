import Canon.Other.Proofs.Lemmas.Category.NegligibleQuotient.HopfLink
import Canon.Other.Proofs.Lemmas.Category.NegligibleQuotient.Spherical
import Canon.Other.Proofs.Lemmas.Category.Splitting.FamilyCongr
import Canon.Other.Proofs.Lemmas.Category.Pivotal.UnitTrace
import Canon.Other.Proofs.QuantumInvariant.StateSum.FusionCategory

/-!
# The quotient of a ribbon category as a finite semisimple spherical category

With the pivotal structure of its own twist, the quotient of a ribbon category by negligible
morphisms is finite semisimple spherical as soon as a finite family splits it.

## Main results

* `Canon.NegligibleQuotient.isFiniteSemisimpleSpherical_of_isSplittingFamily`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.NegligibleQuotient

universe w v u i

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C]

/-- The quotient of a ribbon category, with the pivotal structure of its twist, is finite
semisimple spherical when a finite family splits it. -/
theorem isFiniteSemisimpleSpherical_of_isSplittingFamily [IsAdditiveSpherical k C] {ι : Type i}
    [Fintype ι] {s : ι → NegligibleQuotient C} (hs : IsSplittingFamily k s) :
    letI : PivotalCategory (NegligibleQuotient C) := RibbonCategory.pivotalCategory
    IsFiniteSemisimpleSpherical k (NegligibleQuotient C) :=
  letI : PivotalCategory (NegligibleQuotient C) := RibbonCategory.pivotalCategory
  { trace_eq := (RibbonCategory.isSpherical (C := NegligibleQuotient C)).trace_eq
    finiteDimensional := (isAdditiveSpherical (k := k) (C := C)).finiteDimensional
    unit_bijective := (isAdditiveSpherical (k := k) (C := C)).unit_bijective
    nondegenerate := by
      rintro ⟨X⟩ ⟨Y⟩ ⟨f⟩ h
      show (functor C).map f = (functor C).map 0
      rw [map_eq_map_iff, sub_zero]
      intro g
      have h' := (catTrace_map (g ≫ f)).symm.trans
        ((congrArg catTrace ((functor C).map_comp g f)).trans (h ((functor C).map g)))
      refine eq_zero_of_isNegligible_unit ?_
      have := (map_eq_map_iff (catTrace (g ≫ f)) 0).1 h'
      rwa [sub_zero] at this
    exists_completeSimpleFamily := by
      classical
      exact ⟨_, _, (hs.of_equiv_iso (Fintype.equivFin ι).symm
        fun _ => Iso.refl _).isCompleteSimpleFamily k⟩ }

end Canon.NegligibleQuotient

end
