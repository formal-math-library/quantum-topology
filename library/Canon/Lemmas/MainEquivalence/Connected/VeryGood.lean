/-
Torsors under a semisimple group with few deformations that are not derivations.
-/
import Canon.Lemmas.MainEquivalence.Connected.AdjointKilling
import Canon.Lemmas.MainEquivalence.Connected.DerivationClasses
import Canon.Lemmas.MainEquivalence.CurveBundle.LieSections

/-!
# Infinitesimal automorphisms of general torsors

On a curve of genus at least two, a torsor under a semisimple group has no infinitesimal
automorphisms if there are no more of them than directions in which its class is not moved by the
derivations of the field.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.H0_eq_bot`.
-/

noncomputable section

open AlgebraicSet CurveField HopfAlgebra Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H K F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {C : TwoChartCurve k} [Field K] [Algebra k K] [Field F] [Algebra K F] [Algebra k F]
  [IsScalarTower k K F] {d : ℕ} {e : Basis (Fin d) k (adjointComodule k H)}
  {T : TwoChartTorsor H C K} {ψ : K ⊗[k] C.A →ₐ[K] F}
  [IsAlgClosed k] [IsAlgClosed K] [IsDedekindDomain (K ⊗[k] C.A₀)]
  [IsDedekindDomain (K ⊗[k] C.A₁)]

/-- **A torsor with few deformations that are not derivations has no infinitesimal automorphisms**,
if the group is semisimple and the genus at least two. -/
theorem H0_eq_bot [CharZero k] [LieAlgebra.IsKilling k (PointDerivation k H)]
    (hψ : TwoChartCurve.IsFunctionField ψ)
    (hdet : (Matrix.of (FDComod.coeff (adjointComodule k H) e)).det = 1) (hg : 2 ≤ genus K F)
    (h : finrank K (H1 (T.lattice ψ (adjointCoeff e)) ⧸
      derivationClasses (T.lattice ψ (adjointCoeff e))) ≤
      finrank K (H0 (T.lattice ψ (adjointCoeff e)))) :
    H0 (T.lattice ψ (adjointCoeff e)) = ⊥ := by
  have := hψ.isCurveField
  have := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hc := FDComod.isComatrix_coeff (adjointComodule k H) e
  have hL := T.isLatticeFamily_lattice hψ hc.transpose_antipode
  have := isKilling_fibre (T := T) (ψ := ψ) (e := e)
  have : FiniteDimensional F (T.Fibre ψ (adjointCoeff e)) := .of_basis hL.exists_generic.choose
  have hlie (x : Place K F) (v) (hv : v ∈ T.lattice ψ (adjointCoeff e) x) (w)
      (hw : w ∈ T.lattice ψ (adjointCoeff e) x) : ⁅v, w⁆ ∈ T.lattice ψ (adjointCoeff e) x :=
    lie_mem_lattice hv hw
  obtain ⟨D, hDL, hD, h1, h2⟩ := exists_orthogonal_derivationClasses hL hlie
    fun x v hv w hw => killingForm_mem_ring hL (hlie x) hv hw
  exact CurveField.H0_eq_bot hL (isSelfDual_lattice hψ hdet)
    (LieAlgebra.IsKilling.killingForm_nondegenerate F _) ⟨LieModule.traceForm_comm F _ _⟩
    (LieModule.traceForm_lieInvariant F _ _) hlie hDL h1 h2 (hD.trans_le h) hg

end ClassicalLanglands.BunG.TwoChartTorsor
