import Canon.Lemmas.FurtherTheory.QuantumDModule.QuantumDeterminant
import Canon.Lemmas.QuantumGroup.QuantumDModule.Reflection.EntryMatrix
import Canon.Lemmas.QuantumGroup.QuantumDModule.Reflection.Ladder

/-!
# The reflection equation of `SL₂` by entries

With the entries of the R-matrix of the defining representation of `U_t(sl₂)` the reflection equation
of a matrix becomes relations between its entries.

## Main results

* `QuantumGroup.repr_rMatrix_definingRep`, `QuantumGroup.repr_rMatrixSwap_definingRep`: the entries
  of `R₁₂` and `R₂₁`.
* `QuantumGroup.isLadder_of_reflection`: the relations between the entries.
* `QuantumGroup.isLadder_of_isFusionFamily`: a fusion family has them.
-/

open TensorProduct Hopf Hopf.RibbonCompletion QuantumGroup.SlN

noncomputable section

namespace QuantumGroup

universe u

variable {k : Type u} [Field k] {q : kˣ} (hq : (q ^ (1 + 1)) ^ 2 ≠ 1)
  {𝓡 : RibbonCompletion k (Algebra 1 (q ^ (1 + 1)))} (h : IsStandard 1 q 𝓡)

/-- The basis of the products of the basis vectors of the defining representation. -/
abbrev slTwoBasis (k : Type u) [Field k] :
    Module.Basis (Fin 2 × Fin 2) k ((Fin 2 → k) ⊗[k] (Fin 2 → k)) :=
  (Pi.basisFun k (Fin 2)).tensorProduct (Pi.basisFun k (Fin 2))

/-- The entries of the R-matrix of the defining representation, up to the factor `q⁻¹`. -/
def slTwoEntry (t : k) (i j : Fin 2 × Fin 2) : k :=
  (if i = j then if j.1 = j.2 then t else 1 else 0) +
    if i = j.swap ∧ j.2 < j.1 then t - t⁻¹ else 0

/-- The R-matrix of the defining representation by entries. -/
theorem repr_rMatrix_definingRep (i j : Fin 2 × Fin 2) :
    (slTwoBasis k).repr ((𝓡.rMatrix (definingRep 1 q hq) (definingRep 1 q hq)
      (category_definingRep h hq) (category_definingRep h hq)).val (slTwoBasis k j)) i =
    ((q⁻¹ : kˣ) : k) * slTwoEntry ((q ^ (1 + 1) : kˣ) : k) i j := by
  have e : (𝓡.rMatrix (definingRep 1 q hq) (definingRep 1 q hq)
      (category_definingRep h hq) (category_definingRep h hq)).val (slTwoBasis k j) =
      ((q⁻¹ : kˣ) : k) • ((if j.1 = j.2 then ((q ^ (1 + 1) : kˣ) : k) else 1) • slTwoBasis k j +
        (if j.2 < j.1 then ((q ^ (1 + 1) : kˣ) : k) - ((q ^ (1 + 1) : kˣ) : k)⁻¹ else 0) •
          slTwoBasis k j.swap) := by
    refine (TensorProduct.comm k (Fin 2 → k) (Fin 2 → k)).injective ?_
    refine (LinearMap.congr_fun (braiding_definingRep h hq) (slTwoBasis k j)).trans ?_
    have := TypeAVector.vectorBraiding_apply (Pi.basisFun k (Fin 2)) ((q⁻¹ : kˣ) : k)
      ((q ^ (1 + 1) : kˣ) : k) j.1 j.2
    rw [Module.Basis.tensorProduct_apply', Module.Basis.tensorProduct_apply', Prod.fst_swap,
      Prod.snd_swap]
    refine this.trans ?_
    rw [map_smul, map_add, map_smul, map_smul, TensorProduct.comm_tmul, TensorProduct.comm_tmul]
  refine (congrArg (fun v => (slTwoBasis k).repr v i) e).trans ?_
  simp only [map_smul, map_add, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.add_apply,
    Finsupp.single_apply, smul_eq_mul, slTwoEntry]
  congr 2
  · simp only [eq_comm (a := j), mul_ite, mul_one, mul_zero]
  · by_cases h₁ : i = j.swap <;> by_cases h₂ : j.2 < j.1 <;> simp [h₁, h₂, eq_comm (a := j.swap)]

/-- The matrix of `R₂₁` on the defining representation by entries. -/
theorem repr_rMatrixSwap_definingRep (i j : Fin 2 × Fin 2) :
    (slTwoBasis k).repr ((𝓡.rMatrixSwap (definingRep 1 q hq) (definingRep 1 q hq)
      (category_definingRep h hq) (category_definingRep h hq)).val (slTwoBasis k j)) i =
    ((q⁻¹ : kˣ) : k) * slTwoEntry ((q ^ (1 + 1) : kˣ) : k) i.swap j.swap := by
  rw [← repr_rMatrix_definingRep hq h]
  have e : ∀ x, (slTwoBasis k).repr (TensorProduct.comm k (Fin 2 → k) (Fin 2 → k) x) i =
      (slTwoBasis k).repr x i.swap := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
    | tmul v w =>
      obtain ⟨i, i'⟩ := i
      rw [TensorProduct.comm_tmul, Prod.swap_prod_mk, Module.Basis.tensorProduct_repr_tmul_apply,
        Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  have e' : (TensorProduct.comm k (Fin 2 → k) (Fin 2 → k)).symm (slTwoBasis k j) =
      slTwoBasis k j.swap := by
    rw [Module.Basis.tensorProduct_apply', Module.Basis.tensorProduct_apply']
    rfl
  exact (e _).trans (congrArg (fun v => (slTwoBasis k).repr ((𝓡.rMatrix (definingRep 1 q hq)
    (definingRep 1 q hq) (category_definingRep h hq) (category_definingRep h hq)).val v) i.swap) e')

section Relations

variable {X : Type*} [Ring X] [_root_.Algebra k X] {α : Module.End k (Fin 2 → k) ⊗[k] X}
  {R S : Module.End k ((Fin 2 → k) ⊗[k] (Fin 2 → k))} {r t : k} (hr : r ≠ 0)
  (hR : ∀ i j, (slTwoBasis k).repr (R (slTwoBasis k j)) i = r * slTwoEntry t i j)
  (hS : ∀ i j, (slTwoBasis k).repr (S (slTwoBasis k j)) i = r * slTwoEntry t i.swap j.swap)

include hr hR hS

/-- **The entries of a matrix with the reflection equation and determinant `1`** generate as the
reflection equation algebra does. -/
theorem isLadder_of_reflection (ht : t ≠ 0) (hα : S ⊗ₜ[k] (1 : X) * firstLeg k _ _ X α *
        R ⊗ₜ[k] 1 * secondLeg k _ _ X α =
      secondLeg k _ _ X α * S ⊗ₜ[k] 1 * firstLeg k _ _ X α * R ⊗ₜ[k] 1)
    (hdet : entryMatrix (Pi.basisFun k (Fin 2)) X α 1 1 *
        entryMatrix (Pi.basisFun k (Fin 2)) X α 0 0 -
      t ^ 2 • (entryMatrix (Pi.basisFun k (Fin 2)) X α 1 0 *
        entryMatrix (Pi.basisFun k (Fin 2)) X α 0 1) = 1) :
    IsLadder (t ^ 2) (entryMatrix (Pi.basisFun k (Fin 2)) X α 0 0)
      (entryMatrix (Pi.basisFun k (Fin 2)) X α 0 1) (entryMatrix (Pi.basisFun k (Fin 2)) X α 1 0)
      (entryMatrix (Pi.basisFun k (Fin 2)) X α 1 1 +
        (t ^ 2)⁻¹ • entryMatrix (Pi.basisFun k (Fin 2)) X α 0 0) := by
  have key := fun I J => congrFun (congrFun (congrArg (entryMatrix (slTwoBasis k) X) hα) I) J
  simp only [map_mul, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    entryMatrix_firstLeg, entryMatrix_secondLeg, entryMatrix_tmul, hR, hS] at key
  have h₁ := key (0, 0) (0, 1)
  have h₂ := key (0, 1) (0, 0)
  have h₃ := key (0, 1) (0, 1)
  have h₄ := key (0, 1) (1, 0)
  have h₅ := key (0, 1) (1, 1)
  have h₆ := key (1, 1) (0, 1)
  clear key hα hR hS
  simp [slTwoEntry] at h₁ h₂ h₃ h₄ h₅ h₆
  set a := entryMatrix (Pi.basisFun k (Fin 2)) X α 0 0
  set b := entryMatrix (Pi.basisFun k (Fin 2)) X α 0 1
  set c := entryMatrix (Pi.basisFun k (Fin 2)) X α 1 0
  set d := entryMatrix (Pi.basisFun k (Fin 2)) X α 1 1
  have e₁ : a * b = (t ^ 2)⁻¹ • (b * a) := by
    linear_combination (norm := (match_scalars <;> field_simp <;> ring)) (r * t)⁻¹ ^ 2 • h₁
  have e₂ : a * c = t ^ 2 • (c * a) := by
    linear_combination (norm := (match_scalars <;> field_simp <;> ring)) r⁻¹ ^ 2 • h₂
  have e₃ : a * d = d * a := by
    linear_combination (norm := (match_scalars <;> field_simp <;> ring)) r⁻¹ ^ 2 • h₃
  have e₄ : b * c = c * b + (1 - (t ^ 2)⁻¹) • (d * a - a * a) := by
    linear_combination (norm := (match_scalars <;> field_simp <;> ring)) (r⁻¹ ^ 2 * t⁻¹) • h₄
  have e₅ : d * b = b * d + (1 - (t ^ 2)⁻¹) • (a * b) := by
    linear_combination (norm := (match_scalars <;> field_simp <;> ring)) -(r⁻¹ ^ 2 * t⁻¹) • h₅
  have e₆ : d * c = c * d - (1 - (t ^ 2)⁻¹) • (c * a) := by
    linear_combination (norm := (match_scalars <;> field_simp <;> ring)) -(r⁻¹ ^ 2 * t⁻¹) • h₆
  refine ⟨e₁, e₂, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm]
  · rw [e₃]
  · linear_combination (norm := (match_scalars <;> field_simp <;> ring)) e₅ + e₁
  · linear_combination (norm := (match_scalars <;> field_simp <;> ring)) e₆ + (t ^ 2)⁻¹ • e₂
  · linear_combination (norm := (match_scalars <;> field_simp <;> ring)) e₄ - e₃ - (t ^ 2)⁻¹ • hdet
  · linear_combination (norm := (match_scalars <;> field_simp <;> ring))
      -(t ^ 2)⁻¹ • e₃ - (t ^ 2)⁻¹ • hdet

end Relations

/-- The entries of a matrix at the standard basis. -/
theorem entryMatrix_basisFun {X : Type*} [Ring X] [_root_.Algebra k X]
    (s : Module.End k (Fin 2 → k) ⊗[k] X) (i j : Fin 2) :
    entryMatrix (Pi.basisFun k (Fin 2)) X s i j = entry X (FurtherTheory.matrixEntry i j) s := by
  rw [entryMatrix_apply, Pi.basisFun_apply]
  rfl

/-- **The entries of a fusion family** at the defining representation. -/
theorem isLadder_of_isFusionFamily {X : Type*} [Ring X] [_root_.Algebra k X]
    {c : ∀ W, 𝓡.category W → Module.End k W.V ⊗[k] X} (hc : 𝓡.IsFusionFamily c) :
    let x := entryMatrix (Pi.basisFun k (Fin 2)) X
      (c (definingRep 1 q hq) (category_definingRep h hq))
    IsLadder (((q ^ (1 + 1) : kˣ) : k) ^ 2) (x 0 0) (x 0 1) (x 1 0)
      (x 1 1 + (((q ^ (1 + 1) : kˣ) : k) ^ 2)⁻¹ • x 0 0) := by
  refine isLadder_of_reflection (Units.ne_zero q⁻¹) (repr_rMatrix_definingRep hq h)
    (repr_rMatrixSwap_definingRep hq h) (Units.ne_zero _) (hc.reflection _ _ _ _) ?_
  have e := entryMatrix_basisFun (X := X) (c (definingRep 1 q hq) (category_definingRep h hq))
  exact (congrArg₂ (· - ·) (congrArg₂ (· * ·) (e 1 1) (e 0 0))
    (congrArg (_ • ·) (congrArg₂ (· * ·) (e 1 0) (e 0 1)))).trans
      (FurtherTheory.quantum_det hq h hc)

end QuantumGroup

end
