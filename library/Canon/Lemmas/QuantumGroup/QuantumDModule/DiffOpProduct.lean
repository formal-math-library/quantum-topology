/-
The product of the reflection equation algebra inside Jordan's algebra of differential operators.
-/
import Canon.Lemmas.Hopf.Drinfeld
import Canon.Lemmas.QuantumGroup.QuantumDModule.DiffOpFamily
import Canon.Lemmas.QuantumGroup.QuantumDModule.OfRibbonElement

/-!
# The product of the reflection equation algebra in `D_U`

Let the R-matrix `R = ∑ rᵢ⁺ ⊗ rᵢ⁻` lie in `U ⊗ U`.  The product of the subalgebra `A` of Jordan's
algebra `D_U` comes from the product `c_{f,v} c_{g,w} = c_{f ⊗ g, v ⊗ w}` of the restricted dual of
`U` by the cocycle `R₁₃ R₂₃` of `U ⊗ U`.

## Main result

* `Hopf.RibbonCompletion.DiffOp.coefficient_mul_coefficient`: the product of two matrix coefficients
  in `D_U`.
-/

open TensorProduct

noncomputable section

namespace Hopf

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U]

/-- `∑ pᵢ pⱼ ⊗ S(qⱼ) qᵢ = 1` for a universal R-matrix `R = ∑ pᵢ ⊗ qᵢ`. -/
theorem IsUniversalRMatrix.sum_mul_mul {R : U ⊗[k] U} (hR : IsUniversalRMatrix k R) {ι : Type*}
    {s : Finset ι} {p q : ι → U} (h : R = ∑ i ∈ s, p i ⊗ₜ[k] q i) :
    ∑ j ∈ s, (1 ⊗ₜ[k] HopfAlgebra.antipode k (q j)) * R * (p j ⊗ₜ[k] 1) = 1 := by
  have e := hR.antipodeMulSnd_leg13_mul_leg12
  conv_lhs at e => rw [h]
  rw [← e, h]
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum, leg13_tmul, leg12_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, antipodeMulSnd_tmul]

/-- `R = ∑ S(pᵢ) ⊗ S(qᵢ)` for a universal R-matrix `R = ∑ pᵢ ⊗ qᵢ`. -/
theorem IsUniversalRMatrix.eq_sum_antipode {R : U ⊗[k] U} (hR : IsUniversalRMatrix k R) {ι : Type*}
    {s : Finset ι} {p q : ι → U} (h : R = ∑ i ∈ s, p i ⊗ₜ[k] q i) :
    R = ∑ i ∈ s, HopfAlgebra.antipode k (p i) ⊗ₜ[k] HopfAlgebra.antipode k (q i) := by
  conv_lhs => rw [← hR.map_antipode, h, map_sum]
  simp only [TensorProduct.map_tmul]

namespace RibbonCompletion.DiffOp

open OfRibbonElement

section Entries

variable {V W X : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [Ring X]
  [Algebra k X]

/-- The product of two entries is an entry of the product of the two legs. -/
theorem entry_mul_entry_eq (f : Module.Dual k V) (g : Module.Dual k W) (v : V) (w : W)
    (s : Module.End k V ⊗[k] X) (t : Module.End k W ⊗[k] X) :
    entry X (f ∘ₗ LinearMap.applyₗ v) s * entry X (g ∘ₗ LinearMap.applyₗ w) t =
      entry X (TensorProduct.dualDistrib k V W (f ⊗ₜ[k] g) ∘ₗ LinearMap.applyₗ (v ⊗ₜ[k] w))
        (firstLeg k V W X s * secondLeg k V W X t) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, add_mul, ha, hb]
  | tmul a x =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, mul_add, ha, hb]
    | tmul b y =>
      simp [entry, firstLeg, secondLeg, smul_smul, mul_comm, Module.endTensorEndAlgHom_apply]

/-- An entry of a matrix multiplied by operators on both sides. -/
theorem entry_mul_mul (f : Module.Dual k V) (v : V) (S T : Module.End k V)
    (s : Module.End k V ⊗[k] X) :
    entry X (f ∘ₗ LinearMap.applyₗ v) (S ⊗ₜ[k] 1 * s * T ⊗ₜ[k] 1) =
      entry X ((f ∘ₗ S) ∘ₗ LinearMap.applyₗ (T v)) s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, mul_add, add_mul, ha, hb]
  | tmul a x => simp [entry]

/-- An operator on the second factor commutes with a first leg. -/
theorem lTensor_tmul_one_mul_firstLeg (b : Module.End k W) (s : Module.End k V ⊗[k] X) :
    LinearMap.lTensor V b ⊗ₜ[k] 1 * firstLeg k V W X s =
      firstLeg k V W X s * LinearMap.lTensor V b ⊗ₜ[k] 1 := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz => simp only [map_add, mul_add, add_mul, hy, hz]
  | tmul e x =>
    rw [firstLeg_tmul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one]
    exact congrArg (· ⊗ₜ[k] x) (TensorProduct.ext' fun v w => by simp)

/-- An operator on the first factor commutes with a second leg. -/
theorem rTensor_tmul_one_mul_secondLeg (b : Module.End k V) (s : Module.End k W ⊗[k] X) :
    LinearMap.rTensor W b ⊗ₜ[k] 1 * secondLeg k V W X s =
      secondLeg k V W X s * LinearMap.rTensor W b ⊗ₜ[k] 1 := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz => simp only [map_add, mul_add, add_mul, hy, hz]
  | tmul e x =>
    rw [secondLeg_tmul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one]
    exact congrArg (· ⊗ₜ[k] x) (TensorProduct.ext' fun v w => by simp)

end Entries

variable {R : U ⊗[k] U} {ν : U} (hν : IsRibbonElement k R ν) [(ofRibbonElement hν).LOperators]
  {ι : Type*} {s : Finset ι} {p q : ι → U}

/-- The product `A₁ A₂` of the canonical matrices of two modules, for `R = ∑ pᵢ ⊗ qᵢ`. -/
theorem firstLeg_mul_secondLeg_matA (hR : R = ∑ i ∈ s, p i ⊗ₜ[k] q i) (V W : FDRep k U) :
    firstLeg k V.V W.V _ (matA (ofRibbonElement hν) V trivial) *
      secondLeg k V.V W.V _ (matA (ofRibbonElement hν) W trivial) =
        ∑ j ∈ s, ∑ i ∈ s,
          TensorProduct.map (V.ρ (HopfAlgebra.antipode k (p i)))
            (W.ρ (HopfAlgebra.antipode k (q i * q j))) ⊗ₜ[k] 1 *
          matA (ofRibbonElement hν) (V.tensor W) trivial *
          LinearMap.rTensor W.V (V.ρ (p j)) ⊗ₜ[k] 1 := by
  let T : U ⊗[k] U →ₐ[k] Module.End k (V.V ⊗[k] W.V) ⊗[k] (ofRibbonElement hν).DiffOp :=
    Algebra.TensorProduct.includeLeft.comp (FDRep.tensorAction V W)
  have hT : ∀ b c, T (b ⊗ₜ[k] c) = TensorProduct.map (V.ρ b) (W.ρ c) ⊗ₜ[k] 1 := fun _ _ => rfl
  have hl : ∀ b, T (1 ⊗ₜ[k] b) = LinearMap.lTensor V.V (W.ρ b) ⊗ₜ[k] 1 := fun b => by
    rw [hT, map_one]
    rfl
  have hr : ∀ b, T (b ⊗ₜ[k] 1) = LinearMap.rTensor W.V (V.ρ b) ⊗ₜ[k] 1 := fun b => by
    rw [hT, map_one]
    rfl
  have h : firstLeg k V.V W.V _ (matA (ofRibbonElement hν) V trivial) * T R *
      secondLeg k V.V W.V _ (matA (ofRibbonElement hν) W trivial) =
        T R * matA (ofRibbonElement hν) (V.tensor W) trivial :=
    (isFusionFamily_matA (ofRibbonElement hν)).fusion V W trivial trivial
  have e : ∀ j, T (1 ⊗ₜ[k] HopfAlgebra.antipode k (q j)) *
      (T R * matA (ofRibbonElement hν) (V.tensor W) trivial) * T (p j ⊗ₜ[k] 1) =
        firstLeg k V.V W.V _ (matA (ofRibbonElement hν) V trivial) *
          T ((1 ⊗ₜ[k] HopfAlgebra.antipode k (q j)) * R * (p j ⊗ₜ[k] 1)) *
            secondLeg k V.V W.V _ (matA (ofRibbonElement hν) W trivial) := fun j => by
    rw [← h, map_mul, map_mul, hl, hr, mul_assoc, mul_assoc _ _ (_ ⊗ₜ[k] 1),
      ← rTensor_tmul_one_mul_secondLeg]
    simp only [← mul_assoc]
    rw [lTensor_tmul_one_mul_firstLeg]
  have h₁ := (hν.sum_mul_mul hR)
  apply_fun fun x => firstLeg k V.V W.V _ (matA (ofRibbonElement hν) V trivial) * T x *
    secondLeg k V.V W.V _ (matA (ofRibbonElement hν) W trivial) at h₁
  simp only [map_one, mul_one] at h₁
  rw [← h₁, map_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← e, congrArg T (hν.eq_sum_antipode hR), map_sum, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, hr, hT,
    ← HopfAlgebra.antipode_mul_antidistrib]

/-- **The product of `A` in `D_U`.**  For `R = ∑ pᵢ ⊗ qᵢ` in `U ⊗ U` let `a V f v` be the matrix
coefficient of the form `f` and the vector `v` of the module `V`, as an element of `D_U`.  Then
`a V f v * a W g w` is the product of the coefficients in the restricted dual of `U` after the
cocycle `R₁₃ R₂₃ = ∑ (pᵢ ⊗ pⱼ) ⊗ (qᵢ qⱼ ⊗ 1)` of `U ⊗ U`, where `y ⊗ z` takes the coefficient of `f`
and `v` to that of `f ∘ S(y)` and `z v`. -/
theorem coefficient_mul_coefficient (hR : R = ∑ i ∈ s, p i ⊗ₜ[k] q i) (V W : FDRep k U)
    (f : Module.Dual k V.V) (v : V.V) (g : Module.Dual k W.V) (w : W.V) :
    let a (V : FDRep k U) (f : Module.Dual k V.V) (v : V.V) : (ofRibbonElement hν).DiffOp :=
      entry _ (f ∘ₗ LinearMap.applyₗ v) (matA _ V trivial)
    a V f v * a W g w = ∑ i ∈ s, ∑ j ∈ s, a (V.tensor W)
      (TensorProduct.dualDistrib k V.V W.V ((f ∘ₗ V.ρ (HopfAlgebra.antipode k (p i))) ⊗ₜ[k]
        (g ∘ₗ W.ρ (HopfAlgebra.antipode k (q i * q j))))) (V.ρ (p j) v ⊗ₜ[k] w) := by
  intro a
  refine (entry_mul_entry_eq f g v w _ _).trans ?_
  rw [firstLeg_mul_secondLeg_matA hν hR, Finset.sum_comm]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [entry_mul_mul]
  refine congrArg (fun F => entry _ (F ∘ₗ LinearMap.applyₗ _) _) (TensorProduct.ext' fun x y => ?_)
  simp

end RibbonCompletion.DiffOp

end Hopf
