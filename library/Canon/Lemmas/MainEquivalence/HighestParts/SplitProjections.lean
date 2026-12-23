import Canon.Lemmas.MainEquivalence.Groups.Product
import Canon.Lemmas.MainEquivalence.Torus.Reductive
import Canon.Lemmas.TensorCat.SemisimpleSplitEpi
import Canon.MainEquivalence.HighestPart

/-!
# Projections of graded representations

The graded representations of a reductive group are semisimple, so maps to an irreducible one split.

## Main result

* `MainEquivalence.isSplitEpi_of_ne_zero`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory HopfAlgebra FDComod
open scoped TensorProduct

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {ψ : H →ₐc[k] AddMonoidAlgebra k ℤ}

/-- **Maps of graded representations** to an irreducible one split. -/
theorem isSplitEpi_of_ne_zero (hH : IsReductive k H)
    {V W : (levelRepresentations ψ).FullSubcategory} [Simple W.obj] {f : V ⟶ W} (hf : f ≠ 0) :
    IsSplitEpi f := by
  obtain ⟨hG, _⟩ := isReductive_tensorProduct hH (isReductive_addMonoidAlgebra k ℤ)
  have : Algebra.FiniteType k (AddMonoidAlgebra k ℤ) := finiteType_addMonoidAlgebra k ℤ
  have : Algebra.FiniteType k (H ⊗[k] AddMonoidAlgebra k ℤ) :=
    .trans (S := H) inferInstance inferInstance
  have : TensorCat.IsSemisimple (FDComod.{u, u} k (H ⊗[k] AddMonoidAlgebra k ℤ)) :=
    ⟨fun N => (hG.isActSemisimple N).isSemisimpleObject⟩
  have : Epi f.hom := epi_of_nonzero_to_simple fun h => hf (ObjectProperty.hom_ext _ h)
  have := TensorCat.IsSemisimple.isSplitEpi_of_epi f.hom
  exact ⟨⟨⟨ObjectProperty.homMk (section_ f.hom), ObjectProperty.hom_ext _ (IsSplitEpi.id f.hom)⟩⟩⟩

end MainEquivalence

end
