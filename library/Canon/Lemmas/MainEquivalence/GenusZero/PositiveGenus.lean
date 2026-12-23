import Canon.Lemmas.MainEquivalence.GenusZero.IrreducibleSystems
import Canon.Lemmas.MainEquivalence.Groups.Adjoint

/-!
# The genus of a curve with irreducible local systems

## Main result

* `SatakeTheory.MainEquivalence.one_le_curveGenus`: a curve with an irreducible local system of the
  dual of a simply connected group has positive genus.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands HopfAlgebra MainEquivalence

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)}
  {A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))}

/-- **In genus zero** the dual of a simply connected group has no irreducible local systems. -/
theorem one_le_curveGenus (hGd : IsReductive k Hd) (hdual : P.IsDual Pd)
    (hP : AddSubgroup.closure P.toBorelTorus.positiveCoroots = ⊤)
    (hA : Function.Bijective (algebraMap k A.toBunPoint.algebra))
    (hne : P.toBorelTorus.simpleRoots.Nonempty) (hA' : A.IsIrreducible) : 1 ≤ curveGenus X := by
  have := isKilling_of_closure_positiveCoroots hGd hdual hP
  obtain ⟨ι, _, R, b, -, hR, hRd⟩ := hdual
  obtain ⟨i, hi, -⟩ := hR.image_support.ge hne.some_mem
  refine Nat.one_le_iff_ne_zero.2 fun hX => ?_
  have := subsingleton_pointDerivation_of_isIrreducible hGd hX hA hA'
  exact (Pd.rootVector_ne_zero_iff _).2 (hRd.image_support.le ⟨i, hi, rfl⟩) (Subsingleton.elim _ _)

end SatakeTheory.MainEquivalence

end
