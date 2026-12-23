/-
The values of the matrix of a handle under averages of its loop b.
-/
import Canon.Lemmas.StatementNotions.SmallHopf.DragLoop
import Canon.Lemmas.StatementNotions.SmallHopf.HandleFormula
import Canon.Lemmas.StatementNotions.SmallHopf.HandleFunctional

/-!
# The values of a handle

Let a linear map on the entries of a handle be the product of an average over the small quantum
group on the entries of `b i` and a linear map `α` on those of `a i`.  On an object `L` on which the
averages are scalars `φ y`, the matrix of the handle goes to `α` of the product of the entry of the
inverse of `a i` at `φ` and the matrix of `a i`.  An endomorphism that kills all averages kills the
value of the matrix of the handle.

* `StatementNotions.SmallHopf.apply_entriesOf_handleMatrix`: the value on `L`.
* `StatementNotions.SmallHopf.mul_lTensor_handleMatrix_eq_zero`: the value where the averages vanish.
-/

open TensorProduct QuantumGroup ChainFactorization
open ChainFactorization.ClassicalCharacterVariety
open ShortProofs.CharacterVariety.Model ShortProofs.CharacterVariety.Vacuum

noncomputable section

namespace StatementNotions.SmallHopf

section Matrices

variable {k E F A B : Type*} [Field k] [Ring E] [Algebra k E] [FiniteDimensional k E] [Ring F]
  [Algebra k F] [Ring A] [Algebra k A] [Ring B] [Algebra k B] (d : E →ₗ[k] F →ₗ[k] F)
  {S S' : Submodule k A} {τ β α : A →ₗ[k] B} (h : ∀ x ∈ S, ∀ y ∈ S', τ (x * y) = β x * α y)
  {X : E ⊗[k] A} (hX : ∀ ξ, entriesOf X ξ ∈ S) {Y Z : F ⊗[k] A}
  (hYZ : ∀ ξ η, entriesOf Y ξ * entriesOf Z η ∈ S')

include h hX hYZ

/-- A linear map that is multiplicative on products, on matrices under a bilinear map. -/
theorem lTensor_map_lift_mul {ι : Type*} [Fintype ι] (c : Module.Basis ι k F) :
    τ.lTensor F (TensorProduct.map (TensorProduct.lift d) (LinearMap.mul' k A)
        (TensorProduct.tensorTensorTensorComm k _ _ _ _ (X ⊗ₜ[k] Y)) * Z) =
      ∑ i, ∑ j, TensorProduct.map (d.flip (c i)) β X *
        c j ⊗ₜ[k] α (entriesOf Y (c.coord i) * entriesOf Z (c.coord j)) := by
  let e := Module.finBasis k E
  conv_lhs => rw [← sum_tmul_entriesOf e X, ← sum_tmul_entriesOf c Y, ← sum_tmul_entriesOf c Z]
  conv_rhs => 
    enter [2, i, 2, j, 1]
    rw [← sum_tmul_entriesOf e X]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum, Finset.sum_mul,
    Finset.mul_sum, TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
    TensorProduct.lift.tmul, LinearMap.mul'_apply, Algebra.TensorProduct.tmul_mul_tmul,
    LinearMap.lTensor_tmul, LinearMap.flip_apply, mul_assoc, h _ (hX _) _ (hYZ _ _)]
  exact Finset.sum_comm

/-- The case of a bilinear map with scalar values. -/
theorem apply_entriesOf_map_lift_mul [FiniteDimensional k F] {φ : Module.Dual k F}
    (hφ : ∀ y, TensorProduct.map (d.flip y) β X = φ y • 1) (ξ : Module.Dual k F) :
    τ (entriesOf (TensorProduct.map (TensorProduct.lift d) (LinearMap.mul' k A)
        (TensorProduct.tensorTensorTensorComm k _ _ _ _ (X ⊗ₜ[k] Y)) * Z) ξ) =
      α (entriesOf Y φ * entriesOf Z ξ) := by
  let c := Module.finBasis k F
  have hc (η : Module.Dual k F) : η = ∑ i, η (c i) • c.coord i :=
    c.ext fun j => by simp
  rw [← entriesOf_lTensor_apply, lTensor_map_lift_mul d h hX hYZ c]
  conv_rhs => rw [hc φ, hc ξ]
  simp only [hφ, map_sum, LinearMap.sum_apply, smul_mul_assoc, one_mul, map_smul,
    LinearMap.smul_apply, entriesOf_tmul, Finset.sum_mul, Finset.mul_sum, mul_smul_comm, smul_smul,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [mul_comm]

/-- The case of a bilinear map with values that a map kills. -/
theorem mul_lTensor_map_lift_mul_eq_zero [FiniteDimensional k F] {f : F}
    (hf : ∀ y, f ⊗ₜ[k] 1 * TensorProduct.map (d.flip y) β X = 0) :
    f ⊗ₜ[k] 1 * τ.lTensor F (TensorProduct.map (TensorProduct.lift d) (LinearMap.mul' k A)
        (TensorProduct.tensorTensorTensorComm k _ _ _ _ (X ⊗ₜ[k] Y)) * Z) = 0 := by
  rw [lTensor_map_lift_mul d h hX hYZ (Module.finBasis k F)]
  simp only [Finset.mul_sum, ← mul_assoc, hf, zero_mul, Finset.sum_const_zero]
end Matrices

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}
  {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}

/-- The products of entries of the inverse of `a i` and of `a i` are entries of `a i`. -/
theorem entriesOf_inv_mul_mem (i : Fin g) (V : FreeLusztigRep G ℂ q)
    (ξ η : Module.Dual ℂ (Module.End ℂ V.obj.V)) :
    entriesOf (loopMatrix D g (.aInv i) V) ξ * entriesOf (loopMatrix D g (.a i) V) η ∈
      loopEntries D g (.a i) :=
  loopEntries_mul_self_le ⟨i, .inl rfl⟩ (Submodule.mul_mem_mul
    (entrySpan_le_loopEntries _ _ (entrySpan_loopMatrix_inv_le ⟨i, .inl rfl⟩ V ⟨ξ, rfl⟩))
    (entrySpan_le_loopEntries _ _ ⟨η, rfl⟩))

variable [hq : Fact (G.IsFrobeniusOrder q)]

/-- The values of an average of the loop `b i` on `V* ⊗ V`. -/
theorem map_map_drag {t : SmallHopf G q} (ht : HopfAlgebra.antipode ℂ t = t) {i : Fin g}
    {ψ : moduliAlgebra D g →ₗ[ℂ] ClassicalFunctions G} (hψ : IsAverage Fr t (.inl i) ψ)
    (V : FreeLusztigRep G ℂ q) (y : Module.End ℂ V.obj.V) :
    Algebra.TensorProduct.map (AlgHom.id ℂ _) Fr (TensorProduct.map ((drag D V).flip y)
        ((invertedPoint G g (.inl i)).hom.toLinearMap ∘ₗ ψ)
        (loopMatrix D g (.b i) (ModuliGenerators.tensorObj (dualObj V) V))) =
      ((drag D V).flip (conjMap (rep V) t y)).rTensor _
        (loopMatrix D g (.b i) (ModuliGenerators.tensorObj (dualObj V) V)) := by
  rw [← map_rTensor_drag_of_isAverage ht hψ]
  exact TensorProduct.map_map LinearMap.id Fr.toLinearMap ((drag D V).flip y)
    ((invertedPoint G g (.inl i)).hom.toLinearMap ∘ₗ ψ) _

omit hq in
/-- Matrices are equal when they are so with entries in the moduli algebra. -/
theorem map_injective_of_isFrobeniusMap (hFr : IsFrobeniusMap D g Fr) (E : Type*) [Ring E]
    [Algebra ℂ E] : Function.Injective (Algebra.TensorProduct.map (AlgHom.id ℂ E) Fr) :=
  Module.Flat.lTensor_preserves_injective_linearMap (M := E) Fr.toLinearMap
    (injective_of_isFrobeniusMap hFr)

/-- **The value of a handle** on an object on which the averages are scalars. -/
theorem apply_entriesOf_handleMatrix (hθ : IsDoubleBraidingTwist D) (hFr : IsFrobeniusMap D g Fr)
    {t : SmallHopf G q} (ht : HopfAlgebra.antipode ℂ t = t) {i : Fin g}
    {ψ : moduliAlgebra D g →ₗ[ℂ] ClassicalFunctions G} (hψ : IsAverage Fr t (.inl i) ψ)
    {α τ : moduliAlgebra D g →ₗ[ℂ] FramedRing (ClassicalFunctions G) g}
    (hτ : ∀ x ∈ loopEntries D g (.b i), ∀ y ∈ loopEntries D g (.a i),
      τ (x * y) = (invertedPoint G g (.inl i)).hom (ψ x) * α y)
    {L : FreeLusztigRep G ℂ q} {φ : Module.Dual ℂ (Module.End ℂ L.obj.V)}
    (hφ : ∀ y, conjMap (rep L) t y = φ y • 1) (ξ : Module.Dual ℂ (Module.End ℂ L.obj.V)) :
    τ (entriesOf (handleMatrix D g i L) ξ) =
      α (entriesOf (loopMatrix D g (.aInv i) L) φ * entriesOf (loopMatrix D g (.a i) L) ξ) := by
  have : Module.Finite ℂ L.obj.V := L.property.1
  have : Module.Finite ℂ (ModuliGenerators.tensorObj (dualObj L) L).obj.V :=
    (ModuliGenerators.tensorObj (dualObj L) L).property.1
  have hY (y : Module.End ℂ L.obj.V) : TensorProduct.map ((drag D L).flip y)
      ((invertedPoint G g (.inl i)).hom.toLinearMap ∘ₗ ψ)
      (loopMatrix D g (.b i) (ModuliGenerators.tensorObj (dualObj L) L)) = φ y • 1 := by
    refine map_injective_of_isFrobeniusMap hFr _ ?_
    rw [map_map_drag ht hψ, hφ, map_smul, LinearMap.rTensor_smul, LinearMap.smul_apply,
      rTensor_drag_one_loopMatrix, map_smul, map_one]
  rw [handleMatrix_eq D hθ]
  exact apply_entriesOf_map_lift_mul (drag D L)
    (β := (invertedPoint G g (.inl i)).hom.toLinearMap ∘ₗ ψ) hτ
    (fun ξ => entrySpan_le_loopEntries _ _ ⟨ξ, rfl⟩)
    (entriesOf_inv_mul_mem i L) hY ξ

/-- **The value of a handle** vanishes where the averages do. -/
theorem mul_lTensor_handleMatrix_eq_zero (hθ : IsDoubleBraidingTwist D)
    (hFr : IsFrobeniusMap D g Fr) {t : SmallHopf G q} (ht : HopfAlgebra.antipode ℂ t = t)
    {i : Fin g} {ψ : moduliAlgebra D g →ₗ[ℂ] ClassicalFunctions G}
    (hψ : IsAverage Fr t (.inl i) ψ)
    {α τ : moduliAlgebra D g →ₗ[ℂ] FramedRing (ClassicalFunctions G) g}
    (hτ : ∀ x ∈ loopEntries D g (.b i), ∀ y ∈ loopEntries D g (.a i),
      τ (x * y) = (invertedPoint G g (.inl i)).hom (ψ x) * α y)
    {V : FreeLusztigRep G ℂ q} {f : V ⟶ V} (hf : ∀ y, f.hom.1 * conjMap (rep V) t y = 0) :
    f.hom.1 ⊗ₜ[ℂ] 1 * τ.lTensor _ (handleMatrix D g i V) = 0 := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  have : Module.Finite ℂ (ModuliGenerators.tensorObj (dualObj V) V).obj.V :=
    (ModuliGenerators.tensorObj (dualObj V) V).property.1
  have hY (y : Module.End ℂ V.obj.V) : f.hom.1 ⊗ₜ[ℂ] 1 * TensorProduct.map ((drag D V).flip y)
      ((invertedPoint G g (.inl i)).hom.toLinearMap ∘ₗ ψ)
      (loopMatrix D g (.b i) (ModuliGenerators.tensorObj (dualObj V) V)) = 0 := by
    refine map_injective_of_isFrobeniusMap hFr _ ?_
    rw [map_mul, map_map_drag ht hψ, Algebra.TensorProduct.map_tmul, map_one, map_zero]
    refine (mul_rTensor_drag_loopMatrix i f _).trans ?_
    rw [hf, map_zero, LinearMap.rTensor_zero, LinearMap.zero_apply]
  rw [handleMatrix_eq D hθ]
  exact mul_lTensor_map_lift_mul_eq_zero (drag D V)
    (β := (invertedPoint G g (.inl i)).hom.toLinearMap ∘ₗ ψ) hτ
    (fun ξ => entrySpan_le_loopEntries _ _ ⟨ξ, rfl⟩)
    (entriesOf_inv_mul_mem i V) hY

end StatementNotions.SmallHopf
