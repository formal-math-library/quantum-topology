import Canon.Lemmas.MainEquivalence.CasselmanShalika.DualRepresentations

/-!
# Values of highest weights of the dual group

The highest weight of an irreducible representation of the dual group takes the largest value of all
its weights at each highest weight of the group.

## Main result

* `HopfAlgebra.Pinning.IsDual.apply_le_of_isHighestWeight`
-/

noncomputable section

universe u

open CategoryTheory RootPairing Set

namespace HopfAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {A : Type u} [CommRing A]
  [HopfAlgebra k A] [ConnectedSpace (PrimeSpectrum A)] {H X : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {P : Pinning k H X}

/-- **The highest weight of an irreducible representation of the dual group** takes the largest
value of all its weights at the highest weight of an irreducible representation of the group. -/
theorem Pinning.IsDual.apply_le_of_isHighestWeight {Pd : Pinning k A (Module.Dual ℤ X)}
    (hd : P.IsDual Pd) (hH : IsReductive k H) (hA : IsReductive k A) {W : FDComod.{u, u} k H}
    [Simple W] {ψ : X} (hW : P.IsHighestWeight W ψ) {V : FDComod.{u, u} k A} [Simple V]
    {μ ν : Module.Dual ℤ X} (hV : Pd.IsHighestWeight V μ)
    (hν : FDComod.weightSpace Pd.torus V ν ≠ ⊥) : ν ψ ≤ μ ψ := by
  have := hH.1
  have := hA.1
  have : Algebra.FiniteType k H := inferInstance
  have : Algebra.FiniteType k A := inferInstance
  obtain ⟨ι, _, R, b, hev, hR, hRd⟩ := hd
  have h := (SatakeCategory.weightSpace_of_isHighestWeight hH hR hW).2.2
  have key : ∀ x ∈ AddSubmonoid.closure (R.flip.root '' b.flip.support), 0 ≤ x ψ := fun x hx => by
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      exact (h ⟨i, hi⟩).trans_eq (hev ψ _)
    | zero => exact le_rfl
    | add x y _ _ hx hy => exact add_nonneg hx hy
  exact sub_nonneg.1 (key _ ((SatakeCategory.weightSpace_of_isHighestWeight hA hRd hV).2.1 ν hν))

end HopfAlgebra
