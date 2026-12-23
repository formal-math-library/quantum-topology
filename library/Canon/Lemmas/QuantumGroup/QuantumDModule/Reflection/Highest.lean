import Canon.Lemmas.FurtherTheory.QuantumDModule.QuantumDeterminant
import Canon.Lemmas.QuantumGroup.QuantumDModule.Reflection.EntryMatrix
import Canon.Lemmas.QuantumGroup.QuantumDModule.SlNDefiningRep
import Canon.Lemmas.QuantumGroup.QuantumDModule.SlNUnique
import Canon.QuantumGroup.QuantumDModule.Operators

/-!
# Highest weight vectors in the powers of the defining representation

The powers of the defining representation of `U_t(sl₂)` have highest weight vectors of all weights
`n ≥ 0`, and the monodromy acts on them by a scalar.

## Main results

* `QuantumGroup.SlN.exists_highest_tensorPower`: the highest weight vectors.
* `QuantumGroup.SlN.entryMatrix_monodromy_apply`: the first column of the monodromy on them.
-/

open TensorProduct Hopf Hopf.RibbonCompletion

noncomputable section

namespace QuantumGroup.SlN

universe u

variable {k : Type u} [Field k] {m : ℕ} {q : kˣ} (hgen : ∀ r : ℕ, 0 < r → q ^ r ≠ 1)

include hgen in
/-- A product of highest weight vectors is a highest weight vector. -/
theorem IsHighestVector.tensor {V W : Hopf.FDRep k (Algebra m (q ^ (m + 1)))} {x y : Fin m → ℤ}
    {v : V.V} {w : W.V} (hv : IsHighestVector m q V x v) (hw : IsHighestVector m q W y w) :
    IsHighestVector m q (V.tensor W) (x + y) (v ⊗ₜ[k] w) := by
  refine ⟨(isWeightVector_iff _ _ _).2 (Uq.tmul_mem_torusWeightSpace (isTorusForm_torusForm hgen)
    ((isWeightVector_iff _ _ _).1 hv.1) ((isWeightVector_iff _ _ _).1 hw.1)), fun i => ?_⟩
  have e := FurtherTheory.tensor_apply_of_comul V W (Uq.comul_E (k := k) (q := q ^ (m + 1))
      (R := (CartanDatum.typeA m).weightDatum) i) v w
  refine e.trans ?_
  have h₁ : V.ρ (Uq.E k (q ^ (m + 1)) (CartanDatum.typeA m).weightDatum i) v = 0 := hv.2 i
  have h₂ : W.ρ (Uq.E k (q ^ (m + 1)) (CartanDatum.typeA m).weightDatum i) w = 0 := hw.2 i
  rw [h₁, h₂, zero_tmul, tmul_zero, add_zero]

/-- Over a field a product of two vectors that are not zero is not zero. -/
private theorem tmul_ne_zero_of_field {E F : Type*} [AddCommGroup E] [Module k E] [AddCommGroup F]
    [Module k F] {v : E} {w : F} (hv : v ≠ 0) (hw : w ≠ 0) : v ⊗ₜ[k] w ≠ 0 := fun h => by
  refine hv ((Module.forall_dual_apply_eq_zero_iff k v).1 fun f => by_contra fun hf => hw ?_)
  refine (Module.forall_dual_apply_eq_zero_iff k w).1 fun g => ?_
  have e := congrArg (fun z => LinearMap.mul' k k (TensorProduct.map f g z)) h
  simpa [hf] using e

include hgen in
/-- The powers of the defining representation of `sl₂` have highest weight vectors of all weights
`n ≥ 0`. -/
theorem exists_highest_tensorPower (hq : (q ^ (1 + 1)) ^ 2 ≠ 1) (n : ℕ) :
    ∃ v : (tensorPower (definingRep 1 q hq) n).V, v ≠ 0 ∧
      IsHighestVector 1 q (tensorPower (definingRep 1 q hq) n) (fun _ => n) v := by
  induction n with
  | zero =>
    have hw : (1 : k) ∈ Uq.torusWeightSpace (torusForm 1 q)
        (Hopf.trivialRep k (Uq k (q ^ (1 + 1)) (CartanDatum.typeA 1).weightDatum)) 0 :=
      Uq.mem_torusWeightSpace.2 fun μ => by
        simp [(isTorusForm_torusForm hgen).zero_right, Uq.counit_apply]
    have hE : ∀ i, Coalgebra.counit (R := k)
      (Uq.E k (q ^ (1 + 1)) (CartanDatum.typeA 1).weightDatum i) = 0 := Uq.counit_E
    exact ⟨(1 : k), one_ne_zero (α := k), (isWeightVector_iff (FDRep.trivial k _) 0 (1 : k)).2 hw,
      fun i => (congrArg (· • (1 : k)) (hE i)).trans (zero_smul k (1 : k))⟩
  | succ n ih =>
    obtain ⟨v, hv, hv'⟩ := ih
    have hw : ((fun _ => (n : ℤ)) + fun i : Fin 1 => if (i : ℕ) = 0 then 1 else 0) =
        fun _ => ((n + 1 : ℕ) : ℤ) := by
      funext i
      simp
    exact ⟨v ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k), tmul_ne_zero_of_field hv
      (Pi.single_ne_zero_iff.2 one_ne_zero),
      hw ▸ hv'.tensor hgen (isHighestVector_definingRep (k := k) hq)⟩

/-- The entries of an element of `End E ⊗ X` on a module over `X`. -/
theorem entryMatrix_apply_apply {E M X ι : Type*} [AddCommGroup E] [Module k E] [AddCommGroup M]
    [Module k M] [Ring X] [_root_.Algebra k X] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k E) (φ : X →ₐ[k] Module.End k M) (t : Module.End k E ⊗[k] X) (i j : ι)
    (w : M) : φ (entryMatrix b X t i j) w =
      TensorProduct.lid k M ((b.coord i).rTensor M (actOn k E X φ t (b j ⊗ₜ[k] w))) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, Matrix.add_apply, LinearMap.add_apply, hp, hq]
  | tmul f x =>
    rw [entryMatrix_tmul, map_smul, LinearMap.smul_apply]
    rfl

/-- The form of two weights of `sl₂`. -/
private theorem form_slTwo (x y : Fin 1 → ℤ) : form 1 x y = x 0 * y 0 := by
  simp [form, CartanDatum.scaledWeightForm, dotProduct, Matrix.mulVec, CartanDatum.typeA,
    CartanDatum.ofSymm, Matrix.adjugate_fin_one]

section Monodromy

variable {𝓡 : RibbonCompletion k (Algebra 1 (q ^ (1 + 1)))} [𝓡.LOperators] (h : IsStandard 1 q 𝓡)
  (hq : (q ^ (1 + 1)) ^ 2 ≠ 1)

/-- The monodromy on a product of highest weight vectors. -/
theorem monodromy_apply_highest {M : Hopf.FDRep k (Algebra 1 (q ^ (1 + 1)))} (hM : 𝓡.category M)
    {n : ℕ} {v : M.V} (hv : IsHighestVector 1 q M (fun _ => n) v) :
    actOn k _ _ M.ρ (𝓡.monodromy (definingRep 1 q hq) (category_definingRep h hq))
        ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] v) =
      ((q ^ (1 + 1) : kˣ) : k) ^ n • ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] v) := by
  let V := definingRep (k := k) 1 q hq
  let e₀ : V.V := (Pi.single 0 1 : Fin 2 → k)
  have hV : 𝓡.category V := category_definingRep h hq
  have he : IsHighestVector 1 q V (fun i => if (i : ℕ) = 0 then 1 else 0) e₀ :=
    isHighestVector_definingRep hq
  have h₁ : (𝓡.rMatrix V M hV hM).val (e₀ ⊗ₜ[k] v) = ((q ^ n : kˣ) : k) • (e₀ ⊗ₜ[k] v) := by
    rw [((h.2.1 V M hV hM) e₀ v).1 _ he, hv.1, form_slTwo, tmul_smul]
    simp
  have h₂ : (𝓡.rMatrixSwap V M hV hM).val (e₀ ⊗ₜ[k] v) = ((q ^ n : kˣ) : k) • (e₀ ⊗ₜ[k] v) := by
    change TensorProduct.comm k M.V V.V ((𝓡.rMatrix M V hM hV).val (v ⊗ₜ[k] e₀)) = _
    rw [((h.2.1 M V hM hV) v e₀).1 _ hv, he.1, form_slTwo, tmul_smul, map_smul,
      TensorProduct.comm_tmul]
    simp
  rw [monodromy, map_mul, LOperators.actOn_lMinus _ _ _ hM, LOperators.actOn_lPlus _ _ _ hM,
    Module.End.mul_apply]
  refine (congrArg _ h₁).trans ?_
  rw [map_smul]
  refine (congrArg _ h₂).trans ?_
  rw [smul_smul, ← Units.val_mul, ← Units.val_pow_eq_pow_val, ← pow_mul, ← pow_add, add_mul,
    one_mul]
  rfl

/-- The entries of the monodromy on a highest weight vector. -/
theorem entryMatrix_monodromy_apply {M : Hopf.FDRep k (Algebra 1 (q ^ (1 + 1)))}
    (hM : 𝓡.category M) {n : ℕ} {v : M.V} (hv : IsHighestVector 1 q M (fun _ => n) v) (i : Fin 2) :
    M.ρ (entryMatrix (Pi.basisFun k (Fin 2)) _
        (𝓡.monodromy (definingRep 1 q hq) (category_definingRep h hq)) i 0) v =
      if i = 0 then ((q ^ (1 + 1) : kˣ) : k) ^ n • v else 0 := by
  refine (entryMatrix_apply_apply _ M.ρ _ i 0 v).trans ?_
  rw [Pi.basisFun_apply]
  refine (congrArg _ (congrArg _ (monodromy_apply_highest h hq hM hv))).trans ?_
  rw [map_smul, map_smul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, Module.Basis.coord_apply,
    Pi.basisFun_repr]
  fin_cases i <;> simp

end Monodromy

end QuantumGroup.SlN

end
