import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.FunctionScalars
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.AffineDetermined

/-!
# Functions on the spectrum of an algebra

The endomorphisms of the structure sheaf of the spectrum of an ordinary algebra are its elements.

* `SatakeTheory.MainEquivalence.exists_functionAt_eq`
* `SatakeTheory.MainEquivalence.nonempty_functions`
-/

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry InfinityCat DerivedGeometry.Prestack
  SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- The spectrum of an algebra has a strongly initial dg point over its resolution. -/
theorem exists_isOverResolution {S : Prestack k} {z : S.points _⦋0⦌} (hz : IsStronglyInitial z)
    {R : CommAlgCat.{u} k} (hR : S.proj.app _ z =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ R)) :
    ∃ w : (dgPoints S : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial w ∧ IsOverResolution w R := by
  obtain ⟨w, hw, hwR⟩ := Tori.exists_dgPoint_of_isStronglyInitial hz hR
  exact ⟨w, hw, hwR.trans (algebraVertex_algebraOf
    ((resolvedPoints k).app (op ⦋0⦌) (nerveEquiv.symm R)))⟩

/-- The functions on the spectrum of an algebra are given by their values. -/
theorem exists_functionAt_eq {S : Prestack k} {w : (dgPoints S : SSet.{u + 1}) _⦋0⦌}
    (hw : IsStronglyInitial w) {R : CommAlgCat.{u} k} (h : IsOverResolution w R) :
    ∃ φ : R ≃ₐ[k] End (unitObject S), ∀ r, functionAt h (φ r) = r := by
  let φ : End (unitObject S) ≃ₐ[k] R := AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective
    (functionAt h) (bijective_functionAt hw h)) fun r => by
      refine (congrArg (functionAt h) (Algebra.algebraMap_eq_smul_one r)).trans ?_
      rw [functionAt_smul, map_one, Algebra.algebraMap_eq_smul_one]
  exact ⟨φ.symm, φ.apply_symm_apply⟩

/-- **The functions on the spectrum** of an algebra. -/
theorem nonempty_functions {S : Prestack k} {z : S.points _⦋0⦌} (hz : IsStronglyInitial z)
    {R : CommAlgCat.{u} k} (hR : S.proj.app _ z =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ R)) :
    Nonempty (R ≃ₐ[k] End (unitObject S)) := by
  obtain ⟨w, hw, h⟩ := exists_isOverResolution hz hR
  obtain ⟨φ, -⟩ := exists_functionAt_eq hw h
  exact ⟨φ⟩

end SatakeTheory.MainEquivalence
