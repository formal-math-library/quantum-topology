/-
The entries of a handle, with an average on one of its loops.
-/
import Canon.Lemmas.StatementNotions.SmallHopf.HandleFunctional
import Canon.Lemmas.StatementNotions.SmallHopf.PointFunctionalAction

/-!
# Averages on a handle

An average on the loop `b` of a handle is invariant under the small quantum group.  So the action of
an element on the entries of the loop `a` is a conjugation of the matrix of the handle.

* `StatementNotions.SmallHopf.lTensor_handleMatrix_eq_conjMap`.
-/

open Coalgebra TensorProduct QuantumGroup ChainFactorization
open ChainFactorization.ClassicalCharacterVariety
open FurtherTheory.CharacterVariety ShortProofs.CharacterVariety.Model
open ShortProofs.CharacterVariety.Vacuum (loopEntries)

noncomputable section

namespace StatementNotions.SmallHopf

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}
  {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}

/-- The matrix of a handle is invariant. -/
theorem isInvariantMatrix_handleMatrix (i : Fin g) (V : FreeLusztigRep G ℂ q) :
    IsInvariantMatrix V.obj.ρ (moduliAlgebra.action D g) (handleMatrix D g i V) := by
  obtain ⟨f, hf⟩ := exists_endo_twistSqInv D V
  exact ((((isInvariantMatrix_const fun h => hf ▸ f.hom.2.1 h).mul _ _
    (isInvariantMatrix_loopMatrix _ _)).mul _ _ (isInvariantMatrix_loopMatrix _ _)).mul _ _
      (isInvariantMatrix_loopMatrix _ _)).mul _ _ (isInvariantMatrix_loopMatrix _ _)

variable [hq : Fact (G.IsFrobeniusOrder q)]

/-- **A handle with an averaged loop**: the action on the entries of the other loop is a conjugation
of the matrix of the handle. -/
theorem lTensor_handleMatrix_eq_conjMap (hFr : IsFrobeniusMap D g Fr) {t : G.smallSubalgebra q}
    (hl : Hopf.IsLeftIntegral ℂ (Ideal.Quotient.mk (kernel G q) t))
    (hr : Hopf.IsRightIntegral ℂ (Ideal.Quotient.mk (kernel G q) t)) {i : Fin g}
    {ψ : moduliAlgebra D g →ₗ[ℂ] ClassicalFunctions G}
    (hψ : IsAverage Fr (Ideal.Quotient.mk (kernel G q) t) (.inl i) ψ)
    {α τ τ' : moduliAlgebra D g →ₗ[ℂ] FramedRing (ClassicalFunctions G) g}
    (hτ : ∀ x ∈ loopEntries D g (.b i), ∀ y ∈ loopEntries D g (.a i),
      τ (x * y) = (invertedPoint G g (.inl i)).hom (ψ x) * α y)
    (hτ' : ∀ x ∈ loopEntries D g (.b i), ∀ y ∈ loopEntries D g (.a i),
      τ' (x * y) = (invertedPoint G g (.inl i)).hom (ψ x) *
        α ((moduliAlgebra.action D g).act (t : RestrictedUq _ ℂ q) y))
    (V : FreeLusztigRep G ℂ q) :
    τ'.lTensor _ (handleMatrix D g i V) =
      (conjMap (rep V) (Ideal.Quotient.mk _ t)).rTensor _
        (τ.lTensor _ (handleMatrix D g i V)) := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  let a := (moduliAlgebra.action D g).act (t : RestrictedUq G.latticeDatum ℂ q)
  have h1 (u : moduliAlgebra D g) (hu : u ∈ loopEntries D g (.b i) * loopEntries D g (.a i)) :
      τ' u = τ (a u) := by
    induction hu using Submodule.mul_induction_on' with
    | mem_mul_mem x hx y hy =>
      rw [hτ' x hx y hy, act_coe_mul, map_sum, ← sum_counit_smul_act_coe, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hτ _ (act_mem_loopEntries _ hx) _ (act_mem_loopEntries _ hy),
        hψ.apply_act hFr hl hr _ (s := .inl i) hx, map_smul, map_smul, mul_smul_comm,
        smul_mul_assoc]
    | add x _ y _ hx hy => rw [map_add, map_add, map_add, hx, hy]
  have h2 : (conjMap (rep V) (Ideal.Quotient.mk _ t)).rTensor _
      (τ.lTensor _ (handleMatrix D g i V)) =
        τ.lTensor _ (a.lTensor _ (handleMatrix D g i V)) := by
    rw [isInvariantMatrix_handleMatrix i V, ← conjMap_coe]
    exact LinearMap.congr_fun ((LinearMap.rTensor_comp_lTensor _ _ _).trans
      (LinearMap.lTensor_comp_rTensor _ _ _).symm) _
  rw [h2, ← sum_tmul_entriesOf (Module.finBasis ℂ _) (handleMatrix D g i V)]
  simp only [map_sum, LinearMap.lTensor_tmul, h1 _ (entriesOf_handleMatrix_mem i V _)]

end StatementNotions.SmallHopf
