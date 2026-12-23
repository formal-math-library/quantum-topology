import Canon.Lemmas.MainEquivalence.Comparison.Proofs.CompactObjects
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.FactorFunctors
import Canon.Lemmas.MainEquivalence.TensorLinear.Proofs.LeftAdjointTensor

/-!
# Langlands functors after their left adjoints

A Langlands functor after its left adjoint is the tensor product with the value of the structure
sheaf.  This holds for the left adjoint of another Langlands functor, too.

## Main results

* `SatakeTheory.MainEquivalence.LanglandsDatum.CompactFunctor.nonempty_comp_functor_iso`
* `SatakeTheory.MainEquivalence.LanglandsDatum.nonempty_comp_functor_iso`
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry.Prestack HopfAlgebra SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.MainEquivalence.LanglandsDatum

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H Hd : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)}

/-- **A Langlands functor after the left adjoint of another** is a tensor product. -/
theorem CompactFunctor.nonempty_comp_functor_iso {D : LanglandsDatum X P Pd} (C : D.CompactFunctor)
    (hG : IsReductive k H) (hGd : IsReductive k Hd) : Nonempty (D.e ⋙ C.functor ≅
      Tori.tensorClass (sheafClass (C.functor.obj D.vacuum).as.as)) :=
  nonempty_leftAdjoint_comp_langlands_iso hG hGd D.isClassifyingStack D.isSatakeMap
    (isCompactlyCorepresented_of_isVacuumCoefficient hG D.isVacuumCoefficient)
    C.hasLanglandsLaws D.hasLanglandsLaws D.adj ⟨Iso.refl _⟩

/-- **A Langlands functor after its left adjoint** is the tensor product with the value of the
structure sheaf. -/
theorem nonempty_comp_functor_iso (hG : IsReductive k H) (hGd : IsReductive k Hd)
    (D : LanglandsDatum X P Pd) : Nonempty (D.e ⋙ D.functor ≅
      Tori.tensorClass (sheafClass (D.functor.obj D.vacuum).as.as)) :=
  (D.vacuumFunctor hG).nonempty_comp_functor_iso hG hGd

end SatakeTheory.MainEquivalence.LanglandsDatum

end
