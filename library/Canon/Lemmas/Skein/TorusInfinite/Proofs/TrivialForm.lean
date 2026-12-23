import Canon.Lemmas.QuantumGroup.ReductiveDatumExamples
import Canon.Lemmas.ReshetikhinTuraev.Proofs.SkeinFunctional
import Canon.Lemmas.Skein.TorusInfinite.Proofs.Reduction
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# A skein module of infinite rank

For a torus and the form zero the skein module of the product of the sphere and the circle is of
infinite rank. So the finiteness of the skein modules of `Rep_q(G)` fails for data whose form is
degenerate.

## Main results

* `QuantumGroup.TorusInfinite.exists_not_finiteDimensional`.
-/

open TensorProduct
open scoped LaurentPolynomial

namespace QuantumGroup.TorusInfinite

/-- The data of the multiplicative group with the form zero, where `q` is its own root. -/
def datum (q : ℤ[T;T⁻¹]ˣ) : RibbonDatum (ReductiveDatum.torus ℤ) ℤ[T;T⁻¹] q where
  denom := 1
  denom_ne_zero := one_ne_zero
  form := 0
  form_symm _ _ := rfl
  form_root _ i := i.elim0
  qRoot := q
  qRoot_zpow := zpow_one q
  parity := 0
  parity_root _ := rfl

/-- **The finiteness of skein modules fails for degenerate forms**: for the multiplicative group
with the form zero there is a closed oriented manifold whose skein module is of infinite rank. -/
theorem exists_not_finiteDimensional : ∃ (q : ℤ[T;T⁻¹]ˣ)
    (D : RibbonDatum (ReductiveDatum.torus ℤ) ℤ[T;T⁻¹] q)
    (hD : (D.qRoot : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1) (M : BordismB.ClosedOrientedManifold 3),
      ¬ FiniteDimensional (FractionRing ℤ[T;T⁻¹]) (FractionRing ℤ[T;T⁻¹] ⊗[ℤ[T;T⁻¹]]
        RibbonSkein.skeinModule ℤ[T;T⁻¹] (D.laurentRibbon hD).twist M.orientation) := by
  obtain ⟨M, _, ψ, hψ⟩ := exists_product
  let K := AlgebraicClosure (FractionRing ℤ[T;T⁻¹])
  have h : Function.Injective (algebraMap ℤ[T;T⁻¹] K) := by
    rw [IsScalarTower.algebraMap_eq _ (FractionRing ℤ[T;T⁻¹]) K]
    exact (algebraMap (FractionRing ℤ[T;T⁻¹]) K).injective.comp (IsFractionRing.injective _ _)
  have : FaithfulSMul ℤ[T;T⁻¹] K := (faithfulSMul_iff_algebraMap_injective _ _).2 h
  have : CharZero K := charZero_of_injective_ringHom
    (f := (algebraMap ℤ[T;T⁻¹] K).comp Polynomial.toLaurent) (h.comp Polynomial.toLaurent_injective)
  exact ⟨(LaurentPolynomial.isUnit_T 1).unit, datum _, rfl, M,
    not_finiteDimensional_of_forms rfl ψ hψ rfl rfl K fun n _ _ _ =>
      ReshetikhinTuraev.exists_skeinModule_functional K _ (n : K) M⟩

end QuantumGroup.TorusInfinite
