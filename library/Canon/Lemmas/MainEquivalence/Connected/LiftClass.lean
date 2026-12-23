/-
The classes of the differences of the lifts of a derivation.
-/
import Canon.Lemmas.MainEquivalence.Connected.AdjointKilling
import Canon.Lemmas.MainEquivalence.Connected.DerivationClasses
import Canon.Lemmas.MainEquivalence.Connected.PoleClass
import Canon.Lemmas.MainEquivalence.Higgs.Derivations

/-!
# Differences of lifts as classes of derivations

If a derivation of the constants lifts to the charts of a torsor on a curve, and the lifts differ
over the overlap by a section of the adjoint bundle, the class of this section at the poles of the
coordinate is that of a derivation of the lattices of the adjoint bundle.

## Main result

* `ClassicalLanglands.BunG.TwoChartTorsor.IsLiftDifference.poleClass_mem`
-/

noncomputable section

open AlgebraicSet CurveField HopfAlgebra Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H K F : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {C : TwoChartCurve k} [Field K] [IsAlgClosed K] [Algebra k K]
  {T : TwoChartTorsor H C K} {d : ℕ} {e : Basis (Fin d) k (adjointComodule k H)} [Field F]
  [Algebra K F] [Algebra k F] [IsScalarTower k K F] {ψ : K ⊗[k] C.A →ₐ[K] F}
  [IsCurveField K F] [IsDedekindDomain (K ⊗[k] C.A₀)] [IsDedekindDomain (K ⊗[k] C.A₁)]

/-- **The class of the difference is that of a derivation.** -/
theorem IsLiftDifference.poleClass_mem (hψ : TwoChartCurve.IsFunctionField ψ) {D : K →ₗ[k] K}
    {v : T.P.rows (adjointCoeff e)}
    (hv : IsLiftDifference (Hom.id T) D (AffineTorsor.rowsEquivVertical e T.P v)) :
    poleClass (T.lattice ψ (adjointCoeff e)) (ψ (C.coord K)) (T.toFibre ψ _ v) ∈
      derivationClasses (T.lattice ψ (adjointCoeff e)) := by
  have hc := (FDComod.isComatrix_coeff (adjointComodule k H) e).transpose_antipode
  obtain ⟨δ, E, hE, h⟩ := hv.exists_derivation_fibre hψ hc
  refine ⟨poleAdele _ _ (T.toFibre ψ _ v), ⟨δ, E, hE, fun x u hu ↦ ?_⟩, rfl⟩
  rw [Submodule.subtype_apply]
  by_cases hx : ψ (C.coord K) ∈ x.ring
  · rw [poleAdele_of_mem _ _ _ hx, zero_lie, add_zero]
    exact (h x).1 hx u hu
  · rw [poleAdele_of_notMem _ _ _ hx, ← adjointAction_eq_lie hc]
    exact (h x).2 hx u hu

end ClassicalLanglands.BunG.TwoChartTorsor
