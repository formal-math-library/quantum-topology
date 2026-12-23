/-
The r-form of the quantized coordinate ring of `SL_n`.
-/
import Canon.Lemmas.QuantumMatrix.RMatrix
import Canon.Lemmas.Comodule.RForm
import Mathlib.RingTheory.Bialgebra.Convolution

/-!
# The r-form of `O_q(SL_n)`

Over a field, for a scalar `c` with `c ^ n * q = 1`, the matrix coefficients `φ i j` of the vector
representation `QuantumGroup.OqSL.rRep` satisfy, in the opposite of the convolution algebra of
linear forms, the relations of `O_q(SL_n)`: the quadratic ones because the relation
`QuantumGroup.OqSL.rtt` is carried to them by each `φ k l`, and `det = 1` because the matrix is
triangular and the product of its diagonal characters is the counit. The resulting homomorphism
`b ↦ r(-, b)` with `r(-, x i j) = φ i j` is the r-form `QuantumGroup.OqSL.rForm`.

* `QuantumGroup.isQMatrix_of_rMat`: a matrix with `R X₁ X₂ = X₂ X₁ R` is a quantum matrix.
* `FDComod.comul_hitL`, `FDComod.comul_hitR`: the translates of an element are computed
  inside its comultiplication.
* `QuantumGroup.OqSL.rForm`, `QuantumGroup.OqSL.rForm_form_x`.
-/

open scoped TensorProduct Coalgebra

open FDComod MulOpposite WithConv

universe u v

namespace FDComod

open Coalgebra (comul counit coassoc_symm_apply lTensor_counit_comul rTensor_counit_comul)

variable {k : Type u} {A : Type v} [Field k] [AddCommMonoid A] [Module k A] [Coalgebra k A]

/-- `∑ a₁ ⊗ (a₂)₁ φ((a₂)₂)` is the comultiplication of `∑ a₁ φ(a₂)`. -/
theorem comul_hitL (φ : A →ₗ[k] k) (a : A) :
    comul (hitL a φ) = ((TensorProduct.rid k A).toLinearMap ∘ₗ φ.lTensor A ∘ₗ comul).lTensor A
      (comul a) := by
  have h : ∀ t : A ⊗[k] A, comul (TensorProduct.rid k A (φ.lTensor A t)) =
      ((TensorProduct.rid k A).toLinearMap ∘ₗ φ.lTensor A).lTensor A
        (TensorProduct.assoc k A A A ((comul (R := k)).rTensor A t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, LinearMap.rTensor_tmul]
      generalize (comul x : A ⊗[k] A) = s
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul u w => simp
      | add s₁ s₂ h₁ h₂ => simp only [smul_add, h₁, h₂, TensorProduct.add_tmul, map_add]
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  rw [hitL_apply, h, Coalgebra.coassoc_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  rfl

/-- `∑ φ((a₁)₁) (a₁)₂ ⊗ a₂` is the comultiplication of `∑ φ(a₁) a₂`. -/
theorem comul_hitR (φ : A →ₗ[k] k) (a : A) :
    comul (hitR a φ) = ((TensorProduct.lid k A).toLinearMap ∘ₗ φ.rTensor A ∘ₗ comul).rTensor A
      (comul a) := by
  have h : ∀ t : A ⊗[k] A, comul (TensorProduct.lid k A (φ.rTensor A t)) =
      ((TensorProduct.lid k A).toLinearMap ∘ₗ φ.rTensor A).rTensor A
        ((TensorProduct.assoc k A A A).symm ((comul (R := k)).lTensor A t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, LinearMap.lTensor_tmul]
      generalize (comul y : A ⊗[k] A) = s
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul u w => simp [TensorProduct.smul_tmul']
      | add s₁ s₂ h₁ h₂ => simp only [smul_add, h₁, h₂, TensorProduct.tmul_add, map_add]
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  rw [hitR_apply, h, coassoc_symm_apply, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  rfl

/-- A form applied to a right translate is a convolution product. -/
theorem apply_hitL (φ ψ : A →ₗ[k] k) (a : A) :
    ψ (hitL a φ) = (toConv ψ * toConv φ) a := by
  rw [hitL_apply, LinearMap.convMul_apply]
  generalize (comul a : A ⊗[k] A) = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [mul_comm]
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- A form applied to a left translate is a convolution product. -/
theorem apply_hitR (φ ψ : A →ₗ[k] k) (a : A) :
    ψ (hitR a φ) = (toConv φ * toConv ψ) a := by
  rw [hitR_apply, LinearMap.convMul_apply]
  generalize (comul a : A ⊗[k] A) = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- Right translates compose by convolution. -/
theorem hitL_hitL (φ ψ : WithConv (A →ₗ[k] k)) (a : A) :
    hitL (hitL a φ.ofConv) ψ.ofConv = hitL a (ψ * φ).ofConv := by
  rw [hitL_apply (hitL a φ.ofConv), comul_hitL, ← LinearMap.comp_apply,
    ← LinearMap.lTensor_comp]
  have e : ψ.ofConv ∘ₗ ((TensorProduct.rid k A).toLinearMap ∘ₗ φ.ofConv.lTensor A ∘ₗ comul) =
      (ψ * φ).ofConv := LinearMap.ext fun b => apply_hitL φ.ofConv ψ.ofConv b
  rw [e]
  rfl

/-- Left translates compose by convolution. -/
theorem hitR_hitR (φ ψ : WithConv (A →ₗ[k] k)) (a : A) :
    hitR (hitR a φ.ofConv) ψ.ofConv = hitR a (φ * ψ).ofConv := by
  rw [hitR_apply (hitR a φ.ofConv), comul_hitR, ← LinearMap.comp_apply,
    ← LinearMap.rTensor_comp]
  have e : ψ.ofConv ∘ₗ ((TensorProduct.lid k A).toLinearMap ∘ₗ φ.ofConv.rTensor A ∘ₗ comul) =
      (φ * ψ).ofConv := LinearMap.ext fun b => apply_hitR φ.ofConv ψ.ofConv b
  rw [e]
  rfl

/-- Left and right translates commute. -/
theorem hitR_hitL (φ ψ : A →ₗ[k] k) (a : A) :
    hitR (hitL a φ) ψ = hitL (hitR a ψ) φ := by
  rw [hitR_apply (hitL a φ), comul_hitL]
  have h : ∀ t : A ⊗[k] A,
      TensorProduct.lid k A (ψ.rTensor A
        (((TensorProduct.rid k A).toLinearMap ∘ₗ φ.lTensor A ∘ₗ comul).lTensor A t)) =
      hitL (TensorProduct.lid k A (ψ.rTensor A t)) φ := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp [hitL_apply]
    | tmul x y => simp [hitL_apply]
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂, hitL_apply]
  exact h _

/-- The counit translates trivially from the right. -/
theorem hitL_counit (a : A) : hitL a (counit : A →ₗ[k] k) = a := by
  rw [hitL_apply, lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]

/-- The counit translates trivially from the left. -/
theorem hitR_counit (a : A) : hitR a (counit : A →ₗ[k] k) = a := by
  rw [hitR_apply, rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]

end FDComod

namespace QuantumGroup

variable {R : Type u} [CommRing R] {n : ℕ}

/-- A matrix that satisfies the relation `R X₁ X₂ = X₂ X₁ R` for the R-matrix `rMat q c`, `c`
invertible, is a quantum matrix. -/
theorem isQMatrix_of_rMat {B : Type v} [Ring B] [Algebra R B] (q : Rˣ) {c : R} (hc : IsUnit c)
    {X : Fin n → Fin n → B}
    (h : ∀ p r m j, ∑ s, ∑ i, rMat q c p s m i • (X s r * X i j) =
      ∑ s, ∑ i, rMat q c s r i j • (X m i * X p s)) : IsQMatrix q X := by
  have hL : ∀ p r m j, ∑ s, ∑ i, rMat q c p s m i • (X s r * X i j) =
      (c * if m = p then (q : R) else 1) • (X p r * X m j) +
        if p < m then (c * ((q : R) - (↑q⁻¹ : R))) • (X m r * X p j) else 0 := by
    intro p r m j
    simp only [rMat_apply, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul]
    congr 1
    · rw [Finset.sum_eq_single p, Finset.sum_eq_single m]
      · rw [if_pos ⟨rfl, rfl⟩]
      · exact fun i _ hi => if_neg fun hh => hi hh.2.symm
      · exact fun hm => absurd (Finset.mem_univ m) hm
      · exact fun s _ hs => Finset.sum_eq_zero fun i _ => if_neg fun hh => hs hh.1.symm
      · exact fun hp => absurd (Finset.mem_univ p) hp
    · rw [Finset.sum_eq_single m, Finset.sum_eq_single p]
      · simp
      · exact fun i _ hi => if_neg fun hh => hi hh.1.1.symm
      · exact fun hp => absurd (Finset.mem_univ p) hp
      · exact fun s _ hs => Finset.sum_eq_zero fun i _ => if_neg fun hh => hs hh.1.2.symm
      · exact fun hm => absurd (Finset.mem_univ m) hm
  have hR : ∀ p r m j, ∑ s, ∑ i, rMat q c s r i j • (X m i * X p s) =
      (c * if j = r then (q : R) else 1) • (X m j * X p r) +
        if j < r then (c * ((q : R) - (↑q⁻¹ : R))) • (X m r * X p j) else 0 := by
    intro p r m j
    simp only [rMat_apply, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul]
    congr 1
    · rw [Finset.sum_eq_single r, Finset.sum_eq_single j]
      · rw [if_pos ⟨rfl, rfl⟩]
      · exact fun i _ hi => if_neg fun hh => hi hh.2
      · exact fun hj => absurd (Finset.mem_univ j) hj
      · exact fun s _ hs => Finset.sum_eq_zero fun i _ => if_neg fun hh => hs hh.1
      · exact fun hr => absurd (Finset.mem_univ r) hr
    · rw [Finset.sum_eq_single j, Finset.sum_eq_single r]
      · simp
      · exact fun i _ hi => if_neg fun hh => hi hh.1.2
      · exact fun hr => absurd (Finset.mem_univ r) hr
      · exact fun s _ hs => Finset.sum_eq_zero fun i _ => if_neg fun hh => hs hh.1.1
      · exact fun hj => absurd (Finset.mem_univ j) hj
  have key : ∀ p r m j, _ := fun p r m j =>
    (hL p r m j).symm.trans ((h p r m j).trans (hR p r m j))
  refine ⟨fun i k l hkl => ?_, fun i j k hij => ?_, fun i j k l hij hkl => ?_,
    fun i j k l hij hkl => ?_⟩
  · have e := key i k i l
    rw [if_pos rfl, if_neg (lt_irrefl i), if_neg hkl.ne', if_neg hkl.not_gt, add_zero,
      add_zero, mul_one, mul_smul] at e
    exact (hc.smul_left_cancel.1 e).symm
  · have e := key j k i k
    rw [if_pos rfl, if_neg hij.ne, if_neg hij.not_gt, if_neg (lt_irrefl k), add_zero,
      add_zero, mul_one, mul_smul] at e
    exact hc.smul_left_cancel.1 e
  · have e := key j k i l
    rw [if_neg hkl.ne', if_neg hij.ne, if_neg hij.not_gt, if_neg hkl.not_gt, add_zero,
      add_zero, mul_one] at e
    exact (hc.smul_left_cancel.1 e).symm
  · have e := key j l i k
    rw [if_neg hij.ne, if_neg hkl.ne, if_neg hij.not_gt, if_pos hkl, add_zero, mul_one,
      mul_smul c, ← smul_add] at e
    rw [hc.smul_left_cancel.1 e, add_assoc, ← add_smul]
    rw [show ((q : R) - (↑q⁻¹ : R)) + ((↑q⁻¹ : R) - q) = 0 by ring, zero_smul, add_zero]

/-- A permutation of `Fin n` that moves no element down is the identity. -/
theorem perm_eq_one_of_forall_ge (σ : Equiv.Perm (Fin n)) (h : ∀ i, i ≤ σ i) : σ = 1 :=
  inv_eq_one.1 (perm_eq_one_of_forall_le σ⁻¹ fun i => by
    simpa using h (σ⁻¹ i))

namespace OqSL

variable {k : Type u} [Field k] {q : kˣ} {c : k} (hc : c ^ n * (q : k) = 1)

/-- The matrix `φ i j` of forms of the vector representation, in the opposite convolution
algebra. -/
noncomputable def rConv (i j : Fin n) : (WithConv ((OqSL k q n).1 →ₗ[k] k))ᵐᵒᵖ :=
  op (toConv (rCoeff q hc i j))

/-- A coefficient of the vector representation on a product. -/
theorem rCoeff_mul (i j : Fin n) (a b : (OqSL k q n).1) :
    rCoeff q hc i j (a * b) = ∑ p, rCoeff q hc i p a * rCoeff q hc p j b := by
  simp only [rCoeff_apply, map_mul, Matrix.mul_apply]

/-- The forms of the vector representation form a quantum matrix. -/
theorem isQMatrix_rConv : IsQMatrix q (rConv hc : Fin n → Fin n → _) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have hc0 : IsUnit c := by
    refine IsUnit.mk0 c fun h => ?_
    rw [h, zero_pow hn.ne', zero_mul] at hc
    exact zero_ne_one hc
  refine isQMatrix_of_rMat q hc0 fun p r m j => ?_
  apply MulOpposite.unop_injective
  apply WithConv.ofConv_injective
  ext a
  have h := congrArg (rCoeff q hc m j) (rtt_coeff q hc p r a)
  simp only [map_sum, rCoeff_mul, rCoeff_apply q hc _ _ (x _ _), rRep_x] at h
  simp only [Finset.unop_sum, MulOpposite.unop_smul, MulOpposite.unop_mul, rConv,
    MulOpposite.unop_op, ofConv_sum, ofConv_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  calc
    _ = ∑ s, ∑ i, rMat q c p s m i * rCoeff q hc i j
        (TensorProduct.rid k _ ((rCoeff q hc s r).lTensor _ (Coalgebra.comul a))) :=
      Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ =>
        congrArg (rMat q c p s m i * ·)
          (FDComod.apply_hitL (rCoeff q hc s r) (rCoeff q hc i j) a).symm
    _ = ∑ s, ∑ i, rCoeff q hc m i
        (TensorProduct.lid k _ ((rCoeff q hc p s).rTensor _ (Coalgebra.comul a))) *
          rMat q c s r i j := h
    _ = _ := Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by
      rw [mul_comm]
      exact congrArg (rMat q c s r i j * ·)
        (FDComod.apply_hitR (rCoeff q hc p s) (rCoeff q hc m i) a)

/-- The form `φ i j` vanishes for `i < j`. -/
theorem rConv_of_lt {i j : Fin n} (h : i < j) : rConv hc i j = 0 := by
  apply MulOpposite.unop_injective
  apply WithConv.ofConv_injective
  exact LinearMap.ext fun a => rRep_apply_of_lt q hc a h

/-- A convolution product of characters with diagonal values on the generators has diagonal
values, their products. -/
theorem prod_char_x (L : List (WithConv ((OqSL k q n).1 →ₐ[k] k)))
    (w : WithConv ((OqSL k q n).1 →ₐ[k] k) → Fin n → k)
    (hw : ∀ f ∈ L, ∀ s t, f.ofConv (x s t) = if s = t then w f s else 0) (s t : Fin n) :
    L.prod.ofConv (x s t) = if s = t then (L.map (w · s)).prod else 0 := by
  induction L generalizing s t with
  | nil =>
    rw [List.prod_nil, List.map_nil, List.prod_nil]
    exact coalgebra_counit_x s t
  | cons f L ih =>
    rw [List.prod_cons, AlgHom.convMul_apply, coalgebra_comul_x]
    simp only [map_sum, Algebra.TensorProduct.lift_tmul, hw f List.mem_cons_self,
      ih fun g hg => hw g (List.mem_cons_of_mem _ hg), ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, List.map_cons, List.prod_cons, mul_ite, mul_zero]
    split_ifs with h
    · rw [h]
    · rfl

/-- The diagonal characters of the vector representation convolve to the counit. -/
theorem prod_rChar_reverse :
    ((List.ofFn fun j => toConv (rChar q hc j)).reverse).prod =
      (1 : WithConv ((OqSL k q n).1 →ₐ[k] k)) := by
  apply WithConv.ofConv_injective
  apply OqSL.hom_ext
  intro s t
  rw [prod_char_x _ (fun f s => f.ofConv (x s s))]
  · rw [List.map_reverse, List.prod_reverse, List.map_ofFn, List.prod_ofFn]
    simp only [Function.comp_apply, rChar_x, if_true]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_ite_eq' Finset.univ s fun _ => (q : k), if_pos (Finset.mem_univ s), hc]
    exact (coalgebra_counit_x s t).symm
  · intro f hf s t
    rw [List.mem_reverse, List.mem_ofFn] at hf
    obtain ⟨j, rfl⟩ := hf
    split_ifs with h
    · rw [h]
    · rw [WithConv.ofConv_toConv, rChar_x, if_neg h]

/-- The quantum determinant of the forms of the vector representation is the counit. -/
theorem qdet_rConv : qdet q (rConv hc : Fin n → Fin n → _) = 1 := by
  unfold qdet
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · rw [Equiv.Perm.coe_one, inversions_id, pow_zero, one_smul]
    let Ψ : WithConv ((OqSL k q n).1 →ₐ[k] k) →* WithConv ((OqSL k q n).1 →ₗ[k] k) :=
      { toFun := fun f => toConv f.ofConv.toLinearMap
        map_one' := AlgHom.toLinearMap_convOne
        map_mul' := AlgHom.toLinearMap_convMul }
    have e : (List.ofFn fun i : Fin n => rConv hc (id i) i) =
        List.map op (List.map Ψ (List.ofFn fun j => toConv (rChar q hc j))) := by
      rw [List.map_ofFn, List.map_ofFn]
      rfl
    rw [e, ← MulOpposite.unop_inj, MulOpposite.unop_list_prod, List.map_map,
      show (unop ∘ op : WithConv ((OqSL k q n).1 →ₗ[k] k) → _) = id from rfl, List.map_id,
      ← List.map_reverse, ← map_list_prod, prod_rChar_reverse, map_one, MulOpposite.unop_one]
  · intro σ _ hσ
    have h1 : ∃ i, σ i < i := by
      by_contra hcon
      exact hσ (perm_eq_one_of_forall_ge σ fun i => not_lt.1 fun hi => hcon ⟨i, hi⟩)
    obtain ⟨i, hi⟩ := h1
    rw [List.prod_eq_zero, smul_zero]
    rw [List.mem_ofFn]
    exact ⟨i, rConv_of_lt hc hi⟩
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The homomorphism `b ↦ r(-, b)` with `r(-, x i j) = φ i j`. -/
noncomputable def rPair :
    (OqSL k q n).1 →ₐ[k] (WithConv ((OqSL k q n).1 →ₗ[k] k))ᵐᵒᵖ :=
  lift (rConv hc) fun _ _ h => rel_iff.2 ⟨isQMatrix_rConv hc, qdet_rConv hc⟩ h

theorem rPair_x (i j : Fin n) : rPair hc (x i j) = rConv hc i j :=
  lift_x _ _ i j

/-- The linear map underlying `rPair`. -/
noncomputable def rPairLin :
    (OqSL k q n).1 →ₗ[k] (OqSL k q n).1 →ₗ[k] k :=
  (WithConv.linearEquiv k ((OqSL k q n).1 →ₗ[k] k)).toLinearMap ∘ₗ
    (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ (rPair hc).toLinearMap

theorem rPairLin_x (i j : Fin n) : rPairLin hc (x i j) = rCoeff q hc i j :=
  congrArg (fun f => f.unop.ofConv) (rPair_x hc i j)

theorem rPairLin_mul (b b' : (OqSL k q n).1) :
    rPairLin hc (b * b') = (toConv (rPairLin hc b') * toConv (rPairLin hc b)).ofConv :=
  congrArg (fun f => f.unop.ofConv) (map_mul (rPair hc) b b')

theorem rPairLin_algebraMap (t : k) :
    rPairLin hc (algebraMap k (OqSL k q n).1 t) = t • Coalgebra.counit := by
  refine LinearMap.ext fun a => ?_
  rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
  congr 1
  exact (congrArg (fun f => f.unop.ofConv a) (map_one (rPair hc))).trans
    (LinearMap.convOne_apply a)

/-- The value of the r-form at `1` is the counit. -/
theorem rPairLin_apply_one (b : (OqSL k q n).1) : rPairLin hc b 1 = Coalgebra.counit b := by
  have h : b ∈ Algebra.adjoin k
      (Set.range fun p : Fin n × Fin n => (x p.1 p.2 : (OqSL k q n).1)) := by
    rw [adjoin_range_x]
    exact Algebra.mem_top
  induction h using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨p, rfl⟩ := ha
    rw [rPairLin_x, rCoeff_apply, map_one, coalgebra_counit_x, Matrix.one_apply]
  | algebraMap t =>
    rw [rPairLin_algebraMap]
    simp
  | add a b _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | mul a b _ _ ha hb =>
    rw [rPairLin_mul, LinearMap.convMul_apply, Bialgebra.comul_one,
      Algebra.TensorProduct.one_def]
    simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, ha, hb,
      Bialgebra.counit_mul]
    exact mul_comm _ _

/-- The first law of the r-form. -/
theorem rPairLin_apply_mul (a a' b : (OqSL k q n).1) :
    rPairLin hc b (a * a') = LinearMap.mul' k k (TensorProduct.map
      (LinearMap.applyₗ a ∘ₗ rPairLin hc) (LinearMap.applyₗ a' ∘ₗ rPairLin hc)
      (Coalgebra.comul b)) := by
  have h : b ∈ Algebra.adjoin k
      (Set.range fun p : Fin n × Fin n => (x p.1 p.2 : (OqSL k q n).1)) := by
    rw [adjoin_range_x]
    exact Algebra.mem_top
  induction h using Algebra.adjoin_induction generalizing a a' with
  | mem b hb =>
    obtain ⟨p, rfl⟩ := hb
    simp only [coalgebra_comul_x, map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply,
      LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, rPairLin_x, rCoeff_mul]
  | algebraMap t =>
    rw [rPairLin_algebraMap, Algebra.algebraMap_eq_smul_one]
    simp only [map_smul, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
      TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.comp_apply,
      LinearMap.applyₗ_apply_apply, LinearMap.smul_apply, smul_eq_mul, Bialgebra.counit_mul]
    have h1 : ∀ a, rPairLin hc 1 a = Coalgebra.counit a := fun a => by
      simpa using LinearMap.congr_fun (rPairLin_algebraMap hc 1) a
    rw [h1, h1]
  | add b b' _ _ hb hb' => simp only [map_add, LinearMap.add_apply, hb, hb']
  | mul b b' _ _ hb hb' =>
    let Ra := ℛ k a
    let Ra' := ℛ k a'
    let Rb := ℛ k b
    let Rb' := ℛ k b'
    rw [rPairLin_mul, LinearMap.convMul_apply, Bialgebra.comul_mul, Bialgebra.comul_mul,
      ← Ra.eq, ← Ra'.eq, ← Rb.eq, ← Rb'.eq, Finset.sum_mul_sum, Finset.sum_mul_sum]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, map_sum,
      TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.comp_apply,
      LinearMap.applyₗ_apply_apply, hb, hb', rPairLin_mul, Ra.convMul_apply, Ra'.convMul_apply,
      ← Rb.eq, ← Rb'.eq, Finset.mul_sum, Finset.sum_mul]
    calc
      _ = ∑ t ∈ Ra.index ×ˢ (Ra'.index ×ˢ (Rb.index ×ˢ Rb'.index)),
          rPairLin hc (Rb'.left t.2.2.2) (Ra.left t.1) *
            rPairLin hc (Rb'.right t.2.2.2) (Ra'.left t.2.1) *
          (rPairLin hc (Rb.left t.2.2.1) (Ra.right t.1) *
            rPairLin hc (Rb.right t.2.2.1) (Ra'.right t.2.1)) := by
        simp only [Finset.sum_product]
      _ = ∑ t ∈ Rb.index ×ˢ (Rb'.index ×ˢ (Ra'.index ×ˢ Ra.index)),
          rPairLin hc (Rb'.left t.2.1) (Ra.left t.2.2.2) *
            rPairLin hc (Rb.left t.1) (Ra.right t.2.2.2) *
          (rPairLin hc (Rb'.right t.2.1) (Ra'.left t.2.2.1) *
            rPairLin hc (Rb.right t.1) (Ra'.right t.2.2.1)) := by
        refine Finset.sum_nbij' (fun t => (t.2.2.1, t.2.2.2, t.2.1, t.1))
          (fun t => (t.2.2.2, t.2.2.1, t.1, t.2.1)) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
          fun t _ => by ring
        · intro t ht
          simp only [Finset.mem_product] at ht ⊢
          tauto
        · intro t ht
          simp only [Finset.mem_product] at ht ⊢
          tauto
      _ = _ := by simp only [Finset.sum_product]

/-- The third law of the r-form. -/
theorem rPairLin_exchange (a b : (OqSL k q n).1) :
    LinearMap.mul' k _ (TensorProduct.map LinearMap.id (hitL a ∘ₗ rPairLin hc)
      (Coalgebra.comul b)) =
    LinearMap.mul' k _ (TensorProduct.map (hitR a ∘ₗ rPairLin hc) LinearMap.id
      (Coalgebra.comul b)) := by
  have h : b ∈ Algebra.adjoin k
      (Set.range fun p : Fin n × Fin n => (x p.1 p.2 : (OqSL k q n).1)) := by
    rw [adjoin_range_x]
    exact Algebra.mem_top
  induction h using Algebra.adjoin_induction generalizing a with
  | mem b hb =>
    obtain ⟨p, rfl⟩ := hb
    simp only [coalgebra_comul_x, map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply,
      LinearMap.comp_apply, LinearMap.id_apply, rPairLin_x, hitL_apply, hitR_apply]
    exact rtt_coeff q hc p.1 p.2 a
  | algebraMap t =>
    have h1 : rPairLin hc 1 = Coalgebra.counit := by
      simpa using rPairLin_algebraMap hc 1
    rw [Algebra.algebraMap_eq_smul_one]
    simp only [map_smul, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
      TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.comp_apply, LinearMap.id_apply, h1,
      FDComod.hitL_counit, FDComod.hitR_counit, one_mul, mul_one]
  | add b b' _ _ hb hb' => simp only [map_add, hb, hb']
  | mul b b' _ _ hb hb' =>
    let Rb := ℛ k b
    let Rb' := ℛ k b'
    rw [Bialgebra.comul_mul, ← Rb.eq, ← Rb'.eq, Finset.sum_mul_sum]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, map_sum, TensorProduct.map_tmul,
      LinearMap.mul'_apply, LinearMap.comp_apply, LinearMap.id_apply, rPairLin_mul]
    simp only [← Rb.eq, map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply,
      LinearMap.comp_apply, LinearMap.id_apply] at hb
    simp only [← Rb'.eq, map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply,
      LinearMap.comp_apply, LinearMap.id_apply] at hb'
    calc
      _ = ∑ i ∈ Rb.index, Rb.left i * ∑ j ∈ Rb'.index, Rb'.left j *
          hitL (hitL a (rPairLin hc (Rb.right i))) (rPairLin hc (Rb'.right j)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc]
        exact congrArg (Rb.left i * Rb'.left j * ·) (FDComod.hitL_hitL _ _ a).symm
      _ = ∑ j ∈ Rb'.index, (∑ i ∈ Rb.index, Rb.left i *
          hitL (hitR a (rPairLin hc (Rb'.left j))) (rPairLin hc (Rb.right i))) * Rb'.right j := by
        simp only [hb', Finset.mul_sum, Finset.sum_mul, FDComod.hitR_hitL, mul_assoc]
        exact Finset.sum_comm
      _ = _ := by
        simp only [hb, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc]
        exact congrArg (· * (Rb.right i * Rb'.right j)) (FDComod.hitR_hitR _ _ a)

/-- **The r-form of `O_q(SL_n)`** for a scalar `c` with `c ^ n * q = 1`: `r(-, x i j)` is the
matrix coefficient `φ i j` of the vector representation. -/
noncomputable def rForm : RForm k (OqSL k q n).1 where
  pair := rPair hc
  apply_mul := rPairLin_apply_mul hc
  apply_one := rPairLin_apply_one hc
  exchange := rPairLin_exchange hc

theorem rForm_form_x (i j : Fin n) : (rForm hc).form (x i j) = rCoeff q hc i j :=
  rPairLin_x hc i j

end OqSL

end QuantumGroup
