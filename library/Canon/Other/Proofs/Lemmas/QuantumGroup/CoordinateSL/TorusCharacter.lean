import Canon.Other.Proofs.Lemmas.HopfAlgebra.ComoduleCharacter
import Canon.Other.Proofs.Lemmas.QuantumGroup.VectorComodule
import Canon.Other.Proofs.QuantumGroup.CoordinateSL.Weight

/-!
# Characters of comodules of the quantum SL(n)

The restriction of the character of a comodule to the diagonal torus lists the dimensions of the
weight spaces, as scalars. It is additive on biproducts and multiplicative on tensor products,
and in characteristic zero a weight is exactly a point of its support.

## Main definitions

* `Canon.CoordinateSL.torusTrace V`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct

namespace Canon.CoordinateSL

universe u

variable {k : Type u} [Field k] {n : ℕ} {q : kˣ}

/-- The character of a comodule restricted to the diagonal torus. -/
def torusTrace (V : QuantumSLComodule n q) : AddMonoidAlgebra k (Fin (n - 1) → ℤ) :=
  torusCharacter n q (FDComodule.character V)

/-- The functional taking the coefficient of `μ` in the torus character. -/
def torusCoefficient (μ : Fin (n - 1) → ℤ) : CoordinateSL n q →ₗ[k] k :=
  Finsupp.lapply μ ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv (R := k) (S := k)
    (M := Fin (n - 1) → ℤ)).toLinearMap ∘ₗ (torusCharacter n q).toLinearMap

/-- The coefficient at a weight is the trace of the projection on that weight space. -/
theorem coeff_torusTrace (V : QuantumSLComodule n q) (μ : Fin (n - 1) → ℤ) :
    (torusTrace V).coeff μ = LinearMap.trace k V (weightProjection V μ) :=
  FDComodule.apply_character V (torusCoefficient μ)

/-- The torus character respects comultiplication. -/
theorem map_torusCharacter_comul (x : CoordinateSL n q) :
    Algebra.TensorProduct.map (torusCharacter n q) (torusCharacter n q) (comul n q x) =
      Coalgebra.comul (R := k) (torusCharacter n q x) :=
  AlgHom.congr_fun
    (φ₁ := (Algebra.TensorProduct.map (torusCharacter n q) (torusCharacter n q)).comp (comul n q))
    (φ₂ := (Bialgebra.comulAlgHom k _).comp (torusCharacter n q))
    (algHom_ext fun i j => by
      rcases eq_or_ne i j with rfl | h
      · simp [comul_gen, torusCharacter_gen, TensorProduct.ite_tmul, Finset.sum_ite_eq]
      · simp [comul_gen, torusCharacter_gen, TensorProduct.ite_tmul, Finset.sum_ite_eq, h]) x

/-- The projection on a weight space is idempotent. -/
theorem isIdempotentElem_weightProjection (V : QuantumSLComodule n q) (μ : Fin (n - 1) → ℤ) :
    IsIdempotentElem (weightProjection V μ) := by
  classical
  refine (FDComodule.act_comp (torusCoefficient μ) (torusCoefficient μ) V).trans
    (congrArg (fun f => FDComodule.act f V) (LinearMap.ext fun x => ?_))
  let c : AddMonoidAlgebra k (Fin (n - 1) → ℤ) →ₗ[k] k :=
    Finsupp.lapply μ ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv (R := k) (S := k)
      (M := Fin (n - 1) → ℤ)).toLinearMap
  show LinearMap.mul' k k (TensorProduct.map (c ∘ₗ (torusCharacter n q).toLinearMap)
    (c ∘ₗ (torusCharacter n q).toLinearMap) (comul n q x)) = c (torusCharacter n q x)
  rw [TensorProduct.map_comp, LinearMap.comp_apply]
  have h := map_torusCharacter_comul (q := q) x
  rw [show TensorProduct.map (torusCharacter n q).toLinearMap (torusCharacter n q).toLinearMap
    (comul n q x) = Coalgebra.comul (R := k) (torusCharacter n q x) from h]
  generalize torusCharacter n q x = p
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single a r =>
    rw [AddMonoidAlgebra.comul_single]
    by_cases h : a = μ <;> simp [c, h]

/-- In characteristic zero a weight is a point of the support of the torus trace. -/
theorem isWeight_iff [CharZero k] (V : QuantumSLComodule n q) (μ : Fin (n - 1) → ℤ) :
    IsWeight V μ ↔ (torusTrace V).coeff μ ≠ 0 := by
  rw [coeff_torusTrace, IsWeight]
  exact (LinearMap.IsIdempotentElem.trace_eq_zero_iff
    (isIdempotentElem_weightProjection V μ)).not.symm

/-- Isomorphic comodules have the same torus trace. -/
theorem torusTrace_congr {V W : QuantumSLComodule n q} (e : V ≅ W) :
    torusTrace V = torusTrace W :=
  congrArg (torusCharacter n q) (FDComodule.character_congr e)

/-- The torus trace is additive on biproducts. -/
theorem torusTrace_biproduct {J : Type} [Fintype J] (F : J → QuantumSLComodule n q)
    [HasBiproduct F] : torusTrace (⨁ F) = ∑ j, torusTrace (F j) :=
  (congrArg (torusCharacter n q) (FDComodule.character_biproduct F)).trans (map_sum _ _ _)

/-- The torus trace is multiplicative. -/
theorem torusTrace_tensor (V W : QuantumSLComodule n q) :
    torusTrace (V ⊗ W) = torusTrace V * torusTrace W :=
  (congrArg (torusCharacter n q) (FDComodule.character_tensor V W)).trans (map_mul _ _ _)

/-- The torus trace of the vector comodule is the sum of the exponentials of the coordinates. -/
theorem torusTrace_vectorComodule :
    torusTrace (vectorComodule n q) =
      ∑ i, AddMonoidAlgebra.single (coordinateWeight i) (1 : k) := by
  classical
  rw [torusTrace, FDComodule.character_eq (V := vectorComodule n q) (Pi.basisFun k (Fin n)),
    map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  show torusCharacter n q (TensorProduct.lid k _ (((Pi.basisFun k (Fin n)).coord i).rTensor _
    (vectorCoact n q (Pi.basisFun k (Fin n) i)))) = _
  rw [vectorCoact_basis]
  simp only [map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj.symm]) (by simp)]
  simp [torusCharacter_gen]

end Canon.CoordinateSL

end
