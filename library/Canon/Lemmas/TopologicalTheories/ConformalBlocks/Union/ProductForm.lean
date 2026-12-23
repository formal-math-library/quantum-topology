/-
Products of forms on the states at the points of a disjoint union.
-/
import Canon.TopologicalTheories.ConformalBlocks.VacuaFunctor
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Pushforward

/-!
# Products of forms on a disjoint union

When the further points of a curve on a disjoint union are numbered from those in the two
summands, the states at its points are the tensor product of the states at the points of the two
summands, and a pair of forms gives the product form.  The operators of the connection split as
sums over the summands, and products respect propagation of vacua.

## Main definitions and results

* `FarTopology.ConformalBlocks.splitIndex`: the points of the two summands.
* `FarTopology.ConformalBlocks.productForm`: the product of two forms.
* `FarTopology.ConformalBlocks.splitTensor_connectionOperator`: the operators split.
* `FarTopology.ConformalBlocks.IsPropagation.productForm`: products respect propagation.
-/

open Function BordismB CFT LieAlgebra
open scoped TensorProduct

noncomputable section

namespace FarTopology.ConformalBlocks

variable {S T : MarkedSurface} {m₁ m₂ n : ℕ}

variable (S T) in
/-- The marked points of a disjoint union are those of the two surfaces. -/
def markedSumEquiv : S.points ⊕ T.points ≃ (S.union T).points where
  toFun := Sum.elim (MarkedSurface.sumInl S T) (MarkedSurface.sumInr S T)
  invFun
    | ⟨Sum.inl a, h⟩ => Sum.inl ⟨a, Finset.inl_mem_disjSum.1 h⟩
    | ⟨Sum.inr b, h⟩ => Sum.inr ⟨b, Finset.inr_mem_disjSum.1 h⟩
  left_inv := by rintro (a | b) <;> rfl
  right_inv := by rintro ⟨a | b, h⟩ <;> rfl

variable (S T) in
/-- The points of two curves as the points of a curve on the union, the further points numbered
by `v`. -/
def splitIndex (v : Fin m₁ ⊕ Fin m₂ ≃ Fin n) :
    PointIndex S m₁ ⊕ PointIndex T m₂ ≃ PointIndex (S.union T) n :=
  (Equiv.sumSumSumComm _ _ _ _).trans ((markedSumEquiv S T).sumCongr v)

/-- The numbers of the further points in the first summand. -/
def leftEmb (v : Fin m₁ ⊕ Fin m₂ ≃ Fin n) : Fin m₁ ↪ Fin n :=
  Embedding.inl.trans v.toEmbedding

/-- The numbers of the further points in the second summand. -/
def rightEmb (v : Fin m₁ ⊕ Fin m₂ ≃ Fin n) : Fin m₂ ↪ Fin n :=
  Embedding.inr.trans v.toEmbedding

/-- The points of the first summand among those of the union. -/
theorem splitIndex_inl (v : Fin m₁ ⊕ Fin m₂ ≃ Fin n) (i : PointIndex S m₁) :
    splitIndex S T v (.inl i) = i.map (MarkedSurface.sumInl S T) (leftEmb v) := by
  cases i <;> rfl

/-- The points of the second summand among those of the union. -/
theorem splitIndex_inr (v : Fin m₁ ⊕ Fin m₂ ≃ Fin n) (i : PointIndex T m₂) :
    splitIndex S T v (.inr i) = i.map (MarkedSurface.sumInr S T) (rightEmb v) := by
  cases i <;> rfl

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {l : (S.union T).points → Weight N K}
  {l₁ : S.points → Weight N K} {l₂ : T.points → Weight N K}

/-- The weights at the points of the first summand. -/
theorem pointWeight_splitIndex_inl (hl₁ : ∀ p, l (MarkedSurface.sumInl S T p) = l₁ p)
    (v : Fin m₁ ⊕ Fin m₂ ≃ Fin n) (i : PointIndex S m₁) :
    pointWeight hN l (splitIndex S T v (.inl i)) = pointWeight hN l₁ i := by
  rcases i with p | k
  · exact hl₁ p
  · rfl

/-- The weights at the points of the second summand. -/
theorem pointWeight_splitIndex_inr (hl₂ : ∀ p, l (MarkedSurface.sumInr S T p) = l₂ p)
    (v : Fin m₁ ⊕ Fin m₂ ≃ Fin n) (i : PointIndex T m₂) :
    pointWeight hN l (splitIndex S T v (.inr i)) = pointWeight hN l₂ i := by
  rcases i with p | k
  · exact hl₂ p
  · rfl

variable (hN) (hl₁ : ∀ p, l (MarkedSurface.sumInl S T p) = l₁ p)
  (hl₂ : ∀ p, l (MarkedSurface.sumInr S T p) = l₂ p) (v : Fin m₁ ⊕ Fin m₂ ≃ Fin n)

/-- The states at the points of a union as a tensor product over the two summands. -/
def splitTensor :
    StateSpace hN l n ≃ₗ[ℂ] StateSpace hN l₁ m₁ ⊗[ℂ] StateSpace hN l₂ m₂ :=
  (PiTensorProduct.reindex ℂ (fun i => slModule hN (pointWeight hN l i))
      (splitIndex S T v).symm).trans
    ((PiTensorProduct.tmulEquivDep ℂ fun i =>
        slModule hN (pointWeight hN l (splitIndex S T v i))).symm.trans
      (TensorProduct.congr
        (PiTensorProduct.congr fun i => moduleCast hN (pointWeight_splitIndex_inl hl₁ v i))
        (PiTensorProduct.congr fun i => moduleCast hN (pointWeight_splitIndex_inr hl₂ v i))))

/-- The splitting of a pure tensor. -/
theorem splitTensor_tprod (w : ∀ i, slModule hN (pointWeight hN l i)) :
    splitTensor hN hl₁ hl₂ v (PiTensorProduct.tprod ℂ w) =
      PiTensorProduct.tprod ℂ (fun i =>
          moduleCast hN (pointWeight_splitIndex_inl hl₁ v i) (w (splitIndex S T v (.inl i)))) ⊗ₜ
        PiTensorProduct.tprod ℂ (fun i =>
          moduleCast hN (pointWeight_splitIndex_inr hl₂ v i) (w (splitIndex S T v (.inr i)))) := by
  rw [splitTensor, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    PiTensorProduct.reindex_tprod]
  refine (congrArg _ (PiTensorProduct.tmulEquivDep_symm_apply (R := ℂ) _ (fun i => w (splitIndex S T v i)))).trans ?_
  rw [TensorProduct.congr_tmul]
  exact congrArg₂ (· ⊗ₜ ·) (PiTensorProduct.congr_tprod _ _) (PiTensorProduct.congr_tprod _ _)

/-- **The product of forms** on the states of the two summands, as a form on those of the
union. -/
def productForm :
    Module.Dual ℂ (StateSpace hN l₁ m₁) ⊗[ℂ] Module.Dual ℂ (StateSpace hN l₂ m₂) →ₗ[ℂ]
      Module.Dual ℂ (StateSpace hN l n) :=
  (splitTensor hN hl₁ hl₂ v).toLinearMap.dualMap ∘ₗ TensorProduct.dualDistrib ℂ _ _

/-- The value of a product on a pure tensor is the product of the values. -/
theorem productForm_tprod (Φ : Module.Dual ℂ (StateSpace hN l₁ m₁))
    (Ψ : Module.Dual ℂ (StateSpace hN l₂ m₂)) (w : ∀ i, slModule hN (pointWeight hN l i)) :
    productForm hN hl₁ hl₂ v (Φ ⊗ₜ Ψ) (PiTensorProduct.tprod ℂ w) =
      Φ (PiTensorProduct.tprod ℂ fun i =>
          moduleCast hN (pointWeight_splitIndex_inl hl₁ v i) (w (splitIndex S T v (.inl i)))) *
        Ψ (PiTensorProduct.tprod ℂ fun i =>
          moduleCast hN (pointWeight_splitIndex_inr hl₂ v i) (w (splitIndex S T v (.inr i)))) := by
  simp only [productForm, LinearMap.comp_apply, LinearMap.dualMap_apply, LinearEquiv.coe_coe]
  rw [splitTensor_tprod, TensorProduct.dualDistrib_apply]

/-- The splitting turns an operator at one point of the first summand into that operator. -/
theorem splitTensor_update_inl [DecidableEq (PointIndex S m₁)]
    [DecidableEq (PointIndex (S.union T) n)] (F : ∀ w : Weight N K, Module.End ℂ (slModule hN w))
    (i : PointIndex S m₁) (x : StateSpace hN l n) :
    splitTensor hN hl₁ hl₂ v (PiTensorProduct.map (Function.update (fun _ => LinearMap.id)
        (splitIndex S T v (.inl i)) (F _)) x) =
      LinearMap.rTensor _ (PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i (F _)))
        (splitTensor hN hl₁ hl₂ v x) := by
  refine LinearMap.congr_fun (f := (splitTensor hN hl₁ hl₂ v).toLinearMap ∘ₗ _)
    (g := LinearMap.rTensor _ _ ∘ₗ (splitTensor hN hl₁ hl₂ v).toLinearMap) ?_ x
  refine PiTensorProduct.ext (MultilinearMap.ext fun w => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    PiTensorProduct.map_tprod, splitTensor_tprod, LinearMap.rTensor_tmul]
  refine congrArg₂ (fun a b => PiTensorProduct.tprod ℂ a ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ b)
    (funext fun k => ?_) (funext fun k => ?_)
  · rcases eq_or_ne k i with rfl | hk
    · simp only [Function.update_self]
      exact moduleCast_natural F _ _
    · simp [hk]
  · simp

/-- The splitting turns an operator at one point of the second summand into that operator. -/
theorem splitTensor_update_inr [DecidableEq (PointIndex T m₂)]
    [DecidableEq (PointIndex (S.union T) n)] (F : ∀ w : Weight N K, Module.End ℂ (slModule hN w))
    (i : PointIndex T m₂) (x : StateSpace hN l n) :
    splitTensor hN hl₁ hl₂ v (PiTensorProduct.map (Function.update (fun _ => LinearMap.id)
        (splitIndex S T v (.inr i)) (F _)) x) =
      LinearMap.lTensor _ (PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i (F _)))
        (splitTensor hN hl₁ hl₂ v x) := by
  refine LinearMap.congr_fun (f := (splitTensor hN hl₁ hl₂ v).toLinearMap ∘ₗ _)
    (g := LinearMap.lTensor _ _ ∘ₗ (splitTensor hN hl₁ hl₂ v).toLinearMap) ?_ x
  refine PiTensorProduct.ext (MultilinearMap.ext fun w => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    PiTensorProduct.map_tprod, splitTensor_tprod, LinearMap.lTensor_tmul]
  refine congrArg₂ (fun a b => PiTensorProduct.tprod ℂ a ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ b)
    (funext fun k => ?_) (funext fun k => ?_)
  · simp
  · rcases eq_or_ne k i with rfl | hk
    · simp only [Function.update_self]
      exact moduleCast_natural F _ _
    · simp [hk]

/-- **The operators of the connection split** into those of the two summands. -/
theorem splitTensor_connectionOperator (ℓ σ : PointIndex (S.union T) n → LaurentSeries ℂ)
    (x : StateSpace hN l n) :
    splitTensor hN hl₁ hl₂ v (connectionOperator hN l ℓ σ x) =
      (LinearMap.rTensor (StateSpace hN l₂ m₂) (connectionOperator hN l₁
          (fun i => ℓ (i.map (MarkedSurface.sumInl S T) (leftEmb v)))
          (fun i => σ (i.map (MarkedSurface.sumInl S T) (leftEmb v)))) +
        LinearMap.lTensor (StateSpace hN l₁ m₁) (connectionOperator hN l₂
          (fun i => ℓ (i.map (MarkedSurface.sumInr S T) (rightEmb v)))
          (fun i => σ (i.map (MarkedSurface.sumInr S T) (rightEmb v)))))
        (splitTensor hN hl₁ hl₂ v x) := by
  let := Classical.decEq (PointIndex S m₁)
  let := Classical.decEq (PointIndex T m₂)
  let := Classical.decEq (PointIndex (S.union T) n)
  have hsum : ∑ i, (σ i * ℓ i).coeff (-1) =
      (∑ i, (σ (splitIndex S T v (.inl i)) * ℓ (splitIndex S T v (.inl i))).coeff (-1)) +
        ∑ i, (σ (splitIndex S T v (.inr i)) * ℓ (splitIndex S T v (.inr i))).coeff (-1) := by
    rw [← (splitIndex S T v).sum_comp fun i => (σ i * ℓ i).coeff (-1), Fintype.sum_sum_type]
  have hop : splitTensor hN hl₁ hl₂ v (motionOperator hN l ℓ x) =
      LinearMap.rTensor (StateSpace hN l₂ m₂) (motionOperator hN l₁ fun i => ℓ (splitIndex S T v (.inl i)))
          (splitTensor hN hl₁ hl₂ v x) +
        LinearMap.lTensor (StateSpace hN l₁ m₁) (motionOperator hN l₂ fun i => ℓ (splitIndex S T v (.inr i)))
          (splitTensor hN hl₁ hl₂ v x) := by
    have e₁ := fun i => splitTensor_update_inl hN hl₁ hl₂ v
      (fun w => fieldOperator hN w (ℓ (splitIndex S T v (.inl i)))) i x
    have e₂ := fun i => splitTensor_update_inr hN hl₁ hl₂ v
      (fun w => fieldOperator hN w (ℓ (splitIndex S T v (.inr i)))) i x
    simp only [motionOperator, LinearMap.sum_apply, map_sum]
    rw [← (splitIndex S T v).sum_comp, Fintype.sum_sum_type]
    simp only [← LinearMap.coe_rTensorHom, ← LinearMap.coe_lTensorHom, map_sum,
      LinearMap.sum_apply]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => e₁ i)
      (Finset.sum_congr rfl fun i _ => e₂ i)
  simp only [← splitIndex_inl, ← splitIndex_inr]
  simp only [connectionOperator, LinearMap.add_apply, map_add, LinearMap.smul_apply, map_smul,
    LinearMap.id_apply, LinearMap.rTensor_add, LinearMap.lTensor_add, LinearMap.rTensor_smul,
    LinearMap.lTensor_smul, LinearMap.rTensor_id, LinearMap.lTensor_id, hsum, hop, mul_add,
    add_smul]
  abel

/-- The derivative of a product of two families of forms. -/
theorem hasDerivAt_dualDistrib {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂]
    [Module ℂ V₂] {Φ₁ : ℝ → Module.Dual ℂ V₁} {Φ₂ : ℝ → Module.Dual ℂ V₂} {t : ℝ}
    {O₁ : Module.End ℂ V₁} {O₂ : Module.End ℂ V₂}
    (h₁ : ∀ x, HasDerivAt (fun τ => Φ₁ τ x) (Φ₁ t (O₁ x)) t)
    (h₂ : ∀ y, HasDerivAt (fun τ => Φ₂ τ y) (Φ₂ t (O₂ y)) t) (z : V₁ ⊗[ℂ] V₂) :
    HasDerivAt (fun τ => TensorProduct.dualDistrib ℂ V₁ V₂ (Φ₁ τ ⊗ₜ Φ₂ τ) z)
      (TensorProduct.dualDistrib ℂ V₁ V₂ (Φ₁ t ⊗ₜ Φ₂ t)
        ((LinearMap.rTensor V₂ O₁ + LinearMap.lTensor V₁ O₂) z)) t := by
  induction z with
  | zero => simpa using hasDerivAt_const t (0 : ℂ)
  | tmul x y =>
    simp only [TensorProduct.dualDistrib_apply, LinearMap.add_apply, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, map_add]
    exact (h₁ x).mul (h₂ y)
  | add a b ha hb =>
    simp only [map_add]
    exact ha.add hb

variable {hN}

/-- **Products respect propagation of vacua.** -/
theorem IsPropagation.productForm {n' m₁' m₂' : ℕ} {v' : Fin m₁' ⊕ Fin m₂' ≃ Fin n'}
    {j : Fin n ↪ Fin n'} {j₁ : Fin m₁ ↪ Fin m₁'} {j₂ : Fin m₂ ↪ Fin m₂'}
    (hj₁ : ∀ k, v' (.inl (j₁ k)) = j (v (.inl k))) (hj₂ : ∀ k, v' (.inr (j₂ k)) = j (v (.inr k)))
    {Φ : Module.Dual ℂ (StateSpace hN l₁ m₁)} {Φ' : Module.Dual ℂ (StateSpace hN l₁ m₁')}
    {Ψ : Module.Dual ℂ (StateSpace hN l₂ m₂)} {Ψ' : Module.Dual ℂ (StateSpace hN l₂ m₂')}
    (hΦ : IsPropagation hN j₁ l₁ Φ Φ') (hΨ : IsPropagation hN j₂ l₂ Ψ Ψ') :
    IsPropagation hN j l (ConformalBlocks.productForm hN hl₁ hl₂ v (Φ ⊗ₜ Ψ))
      (ConformalBlocks.productForm hN hl₁ hl₂ v' (Φ' ⊗ₜ Ψ')) := by
  intro w w' hp hk hnew
  rw [productForm_tprod, productForm_tprod]
  refine congrArg₂ (· * ·) (hΦ _ _ (fun p => ?_) (fun k => ?_) fun k hk' => ?_)
    (hΨ _ _ (fun p => ?_) (fun k => ?_) fun k hk' => ?_)
  · exact congrArg (moduleCast hN (hl₁ p)) (hp (MarkedSurface.sumInl S T p))
  · show w' (.inr (v' (.inl (j₁ k)))) = w (.inr (v (.inl k)))
    rw [hj₁ k]
    exact hk _
  · refine hnew (v' (.inl k)) ?_
    rintro ⟨i, hi⟩
    obtain ⟨i | i, rfl⟩ := v.surjective i
    · exact hk' ⟨i, Sum.inl_injective (v'.injective ((hj₁ i).trans hi))⟩
    · exact Sum.inr_ne_inl (v'.injective ((hj₂ i).trans hi))
  · exact congrArg (moduleCast hN (hl₂ p)) (hp (MarkedSurface.sumInr S T p))
  · show w' (.inr (v' (.inr (j₂ k)))) = w (.inr (v (.inr k)))
    rw [hj₂ k]
    exact hk _
  · refine hnew (v' (.inr k)) ?_
    rintro ⟨i, hi⟩
    obtain ⟨i | i, rfl⟩ := v.surjective i
    · exact Sum.inl_ne_inr (v'.injective ((hj₁ i).trans hi))
    · exact hk' ⟨i, Sum.inr_injective (v'.injective ((hj₂ i).trans hi))⟩

end FarTopology.ConformalBlocks

end
