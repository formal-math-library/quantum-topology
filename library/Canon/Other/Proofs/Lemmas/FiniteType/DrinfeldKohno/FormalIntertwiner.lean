import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.FormalData

/-!
# The formal monodromy and the braiding by the R-matrix

For the standard Casimir tensor the formal monodromy on the tensor powers of a module is
isomorphic to the braiding by the R-matrix on those of every deformation: the twist that
trivialises `U_ℏ` and gauges its R-matrix to `exp (ℏt/2)` compares the tensor squares.

## Main results

* `Canon.FiniteType.KZ.exists_intertwiner_formal`
-/

noncomputable section

open scoped TensorProduct
open CategoryTheory

namespace Canon.FiniteType.KZ

open EnvelopingPower WeightRepresentation QuantumGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] endAlgebra endAlgebra_isScalarTower

variable {I : Type} [DecidableEq I] [Fintype I] {D : CartanDatum I} {V : Type} [AddCommGroup V]
  [Module ℂ V] [LieRingModule (D.lieAlgebra ℂ) V]
  [LieModule ℂ (D.lieAlgebra ℂ) V] [FiniteDimensional ℂ V] {n : ℕ}

/-- The formal monodromy of the standard Casimir tensor is isomorphic to the representation of the
braiding by the R-matrix on the tensor power of every deformation. -/
theorem exists_intertwiner_formal (hD : D.IsFiniteType) (hg : Finset.univ.gcd D.d = 1)
    {t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ} (ht : IsStandardCasimir D t)
    {ρ : BraidGroup n →*
      (Module.End (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V)))ˣ}
    (hρ : IsFormalMonodromy t ρ)
    {W : WeightRepresentation D.weightLattice (formalExp (1 / 2 : ℂ))}
    (hW : IsQuantumDeformation V W)
    {b : BraidedCategory (WeightRepresentation D.weightLattice (formalExp (1 / 2 : ℂ)))}
    (hb : ∀ W W', IsRMatrixBraiding (fun μ ν => formalExp ((D.weightForm μ ν : ℂ) / 2))
      (b.braiding W W').hom) :
    ∃ e : (PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V)) ≃ₗ[PowerSeries ℂ]
        ⨂[PowerSeries ℂ] _ : Fin n, W.space,
      ∀ (i : Fin (n - 1)) (p p' : Fin n) (h : p ≠ p'), (p : ℕ) = i → (p' : ℕ) = i + 1 →
        e.toLinearMap ∘ₗ (ρ (BraidGroup.σ i) :
            Module.End (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V))) =
          pairMap (b.braiding W W).hom.toLinearMap h ∘ₗ e.toLinearMap := by
  have htq := ht.isQuasitriangularTensor hD
  obtain ⟨d, τ, F, R, E, Φ, h⟩ := ht.exists_isFormalData hD
  exact exists_intertwiner_deformation hD htq hρ τ h.parameter h.val_E h.val_Φ h.cocycle h.exchange
    (h.comp_squareAction hD hg htq rfl (fun _ _ => rfl) (hb _ _)) hW

end Canon.FiniteType.KZ

end
