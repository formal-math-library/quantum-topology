import Canon.Other.Proofs.FiniteType.KZMonodromy
import Canon.Other.Proofs.FiniteType.StandardCasimir
import Canon.Other.Proofs.QuantumGroup.FormalParameter
import Canon.Other.Proofs.QuantumGroup.WeightForm
import Canon.Other.Proofs.QuantumGroup.WeightRepresentation.Braiding
import Canon.Other.Proofs.QuantumGroup.WeightRepresentation.Deformation
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.Intertwiner
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.FormalIntertwiner
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.FormalSpace
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.StandardTensor
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.ComplexTaylor
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.DeformationCriterion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.Existence
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Proof of the Drinfeld–Kohno theorem
-/

open scoped TensorProduct
open CategoryTheory

noncomputable section

namespace Canon.FiniteType

open FiniteType.KZ WeightRepresentation QuantumGroup

/-- The Drinfeld–Kohno theorem: the monodromy of the Knizhnik–Zamolodchikov equations on the
tensor powers of a module is the representation by the R-matrix of the quantum group.

Route: the two monodromy representations exist by `exists_isMonodromy` and
`exists_isFormalMonodromy`, the deformations by `exists_isQuantumDeformation_exp` and
`exists_isQuantumDeformation_formal`, the braidings by `exists_braidedCategory_exp` and
`exists_braidedCategory_formalExp_weightForm`. For a formal parameter the monodromy is conjugate
to the braid operators of the associator `kzSeries` (`KZ.exists_intertwiner_deformation`); the
trivialisation of the quantum group with a twist gauging its R-matrix to `exp (ℏt/2)` is
`IsStandardCasimir.exists_twistData`, and it compares the braiding with these operators
(`EnvelopingTrivialisation.tensorComparison`, `WeightRepresentation.braiding_value`); deformations
are unique by `IsQuantumDeformation.nonempty_iso`. Departure: for a complex parameter, where the
source continues analytically from the formal case, each sector of a tensor power is put into
singular vectors behind a first factor of big highest weight, and equal traces of all words, which
follow from the formal case, give the isomorphism (`KZ.exists_intertwiner_complex`). -/
theorem drinfeld_kohno_proved {I : Type} [Fintype I] [DecidableEq I] (D : CartanDatum I)
    (hD : D.IsSimple) (hd : Finset.univ.gcd D.d = 1) :
    ∃ t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ,
      IsStandardCasimir D t ∧
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        [LieRingModule (D.lieAlgebra ℂ) V]
        [LieModule ℂ (D.lieAlgebra ℂ) V] (n : ℕ), 1 ≤ n →
      (∀ ℏ : ℂ, (∀ r : ℚ, ℏ ≠ Real.pi * Complex.I * r) →
        (∃ ρ : BraidGroup n →* (Module.End ℂ (⨂[ℂ] _ : Fin n, V))ˣ, IsMonodromy t ℏ ρ) ∧
        (∃ W : WeightRepresentation D.weightLattice
            (Units.mk0 (Complex.exp (ℏ / 2)) (Complex.exp_ne_zero _)),
          IsQuantumDeformation V W) ∧
        (∃ b : BraidedCategory (WeightRepresentation D.weightLattice
            (Units.mk0 (Complex.exp (ℏ / 2)) (Complex.exp_ne_zero _))),
          ∀ W W', IsRMatrixBraiding (fun μ ν => Units.mk0
            (Complex.exp (ℏ / 2 * D.weightForm μ ν)) (Complex.exp_ne_zero _))
              (b.braiding W W').hom) ∧
        ∀ (ρ : BraidGroup n →* (Module.End ℂ (⨂[ℂ] _ : Fin n, V))ˣ), IsMonodromy t ℏ ρ →
        ∀ (W : WeightRepresentation D.weightLattice
            (Units.mk0 (Complex.exp (ℏ / 2)) (Complex.exp_ne_zero _))),
          IsQuantumDeformation V W →
        ∀ (b : BraidedCategory (WeightRepresentation D.weightLattice
            (Units.mk0 (Complex.exp (ℏ / 2)) (Complex.exp_ne_zero _)))),
          (∀ W W', IsRMatrixBraiding (fun μ ν => Units.mk0
            (Complex.exp (ℏ / 2 * D.weightForm μ ν)) (Complex.exp_ne_zero _))
              (b.braiding W W').hom) →
        ∃ e : (⨂[ℂ] _ : Fin n, V) ≃ₗ[ℂ] ⨂[ℂ] _ : Fin n, W.space,
          ∀ (i : Fin (n - 1)) (p p' : Fin n) (h : p ≠ p'), (p : ℕ) = i → (p' : ℕ) = i + 1 →
            e.toLinearMap ∘ₗ (ρ (BraidGroup.σ i) : Module.End ℂ (⨂[ℂ] _ : Fin n, V)) =
              pairMap (b.braiding W W).hom.toLinearMap h ∘ₗ e.toLinearMap) ∧
      (∃ ρ : BraidGroup n →*
          (Module.End (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V)))ˣ,
        IsFormalMonodromy t ρ) ∧
      (∃ W : WeightRepresentation D.weightLattice (formalExp (1 / 2 : ℂ)),
        IsQuantumDeformation V W) ∧
      (∃ b : BraidedCategory (WeightRepresentation D.weightLattice (formalExp (1 / 2 : ℂ))),
        ∀ W W', IsRMatrixBraiding (fun μ ν => formalExp ((D.weightForm μ ν : ℂ) / 2))
          (b.braiding W W').hom) ∧
      ∀ (ρ : BraidGroup n →*
          (Module.End (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V)))ˣ),
        IsFormalMonodromy t ρ →
      ∀ (W : WeightRepresentation D.weightLattice (formalExp (1 / 2 : ℂ))),
        IsQuantumDeformation V W →
      ∀ (b : BraidedCategory (WeightRepresentation D.weightLattice (formalExp (1 / 2 : ℂ)))),
        (∀ W W', IsRMatrixBraiding (fun μ ν => formalExp ((D.weightForm μ ν : ℂ) / 2))
          (b.braiding W W').hom) →
      ∃ e : (PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V)) ≃ₗ[PowerSeries ℂ]
          ⨂[PowerSeries ℂ] _ : Fin n, W.space,
        ∀ (i : Fin (n - 1)) (p p' : Fin n) (h : p ≠ p'), (p : ℕ) = i → (p' : ℕ) = i + 1 →
          e.toLinearMap ∘ₗ (ρ (BraidGroup.σ i) :
              Module.End (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V))) =
            pairMap (b.braiding W W).hom.toLinearMap h ∘ₗ e.toLinearMap := by
  obtain ⟨t, ht⟩ := exists_isStandardCasimir hD.1
  have htq := ht.isQuasitriangularTensor hD.1
  refine ⟨t, ht, fun V _ _ _ _ _ n hn => ⟨fun ℏ hℏ => ⟨exists_isMonodromy htq n ℏ,
    exists_isQuantumDeformation_exp V hD.1 hℏ, exists_braidedCategory_exp hD.1 hd hℏ,
    fun ρ hρ W hW b hb => ?_⟩, exists_isFormalMonodromy htq n,
    exists_isQuantumDeformation_formal V hD.1,
    exists_braidedCategory_formalExp_weightForm hD.1 hd,
    fun ρ hρ W hW b hb => exists_intertwiner_formal hD.1 hd ht hρ hW hb⟩⟩
  exact exists_intertwiner_complex hD.1 hd ht hℏ hn hρ hW b hb

end Canon.FiniteType

end
