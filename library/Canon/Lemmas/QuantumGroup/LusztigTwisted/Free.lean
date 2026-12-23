/-
The twisted product of the tensor square of the free algebra `'f` and the comultiplication `r`.
-/
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Canon.QuantumGroup.LusztigFreeComul
import Canon.Lemmas.QuantumGroup.LusztigForm
import Canon.Lemmas.QuantumGroup.LusztigComul
import Canon.Lemmas.Crystal.LusztigString

/-!
# The comultiplication `r` of the free algebra `'f` is multiplicative and coassociative

The tensor square `'f ⊗ 'f` of the free algebra on the `θ_i` of a Cartan datum carries the
twisted product `(x₁ ⊗ x₂)(y₁ ⊗ y₂) = q^(-|x₂|·|y₁|) x₁ y₁ ⊗ x₂ y₂`, built here on the basis of
monomials.  Lusztig's map `r : 'f → 'f ⊗ 'f` is multiplicative for it, it respects the weights,
it is coassociative, and the constant term is a counit on both sides.

## Main definitions

* `QuantumGroup.LusztigFree.pairingWord C u v`: the pairing `|u| · |v|` of the weights of two
  words.
* `QuantumGroup.LusztigFree.twistedMul C`: the twisted product of `'f ⊗ 'f`.

## Main statements

* `QuantumGroup.LusztigFree.comul_mul`: `r (x y) = r (x) r (y)` for the twisted product.
* `QuantumGroup.LusztigFree.comul_word_mem_span`: `r` of a monomial is a combination of tensors
  of monomials whose weights add up to the weight of the monomial.
* `QuantumGroup.LusztigFree.comul_coassoc`: `r` is coassociative.
* `QuantumGroup.LusztigFree.lid_map_algebraMapInv_comul`,
  `QuantumGroup.LusztigFree.rid_map_algebraMapInv_comul`: the constant term is a counit.
-/

namespace QuantumGroup

namespace LusztigFree

open FreeAlgebra

open TensorProduct

variable {I : Type*} (C : CartanDatum I)

/-! ### The counit -/

/-- The constant term is a counit on the left: `(ε ⊗ 1) r (x) = x`. -/
theorem lid_map_algebraMapInv_comul (x : FreeAlgebra (RatFunc ℚ) I) :
    TensorProduct.lid (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I)
      (TensorProduct.map
        (FreeAlgebra.algebraMapInv : FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] RatFunc ℚ).toLinearMap
        LinearMap.id (comul C x)) = x := by
  have h1 : ∀ (i : I) (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I),
      TensorProduct.lid (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I)
        (TensorProduct.map
          (FreeAlgebra.algebraMapInv :
            FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] RatFunc ℚ).toLinearMap LinearMap.id
          (TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) LinearMap.id t)) =
        0 := by
    intro i t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x₁ x₂ => simp [algebraMapInv_ι_mul]
    | add a b ha hb => simp only [map_add, ha, hb, add_zero]
  have h2 : ∀ (i : I) (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I),
      TensorProduct.lid (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I)
        (TensorProduct.map
          (FreeAlgebra.algebraMapInv :
            FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] RatFunc ℚ).toLinearMap LinearMap.id
          (TensorProduct.map (twist C i).toLinearMap
            (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) t)) =
        ι (RatFunc ℚ) i * TensorProduct.lid (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I)
          (TensorProduct.map
            (FreeAlgebra.algebraMapInv :
              FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] RatFunc ℚ).toLinearMap LinearMap.id t) := by
    intro i t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x₁ x₂ => simp [algebraMapInv_twist]
    | add a b ha hb => simp only [map_add, ha, hb, mul_add]
  induction x using induction_word with
  | hw w =>
    induction w with
    | nil => simp [word_nil, comul_one]
    | cons i w ih => rw [word_cons, comul_ι_mul, map_add, map_add, h1, h2, ih, zero_add]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul c a ha => simp only [map_smul, ha]

/-- The constant term is a counit on the right: `(1 ⊗ ε) r (x) = x`. -/
theorem rid_map_algebraMapInv_comul (x : FreeAlgebra (RatFunc ℚ) I) :
    TensorProduct.rid (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I)
      (TensorProduct.map LinearMap.id
        (FreeAlgebra.algebraMapInv : FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] RatFunc ℚ).toLinearMap
        (comul C x)) = x := by
  have h1 : ∀ (i : I) (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I),
      TensorProduct.rid (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I)
        (TensorProduct.map LinearMap.id
          (FreeAlgebra.algebraMapInv :
            FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] RatFunc ℚ).toLinearMap
          (TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) LinearMap.id t)) =
        ι (RatFunc ℚ) i * TensorProduct.rid (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I)
          (TensorProduct.map LinearMap.id
            (FreeAlgebra.algebraMapInv :
              FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] RatFunc ℚ).toLinearMap t) := by
    intro i t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x₁ x₂ => simp
    | add a b ha hb => simp only [map_add, ha, hb, mul_add]
  have h2 : ∀ (i : I) (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I),
      TensorProduct.rid (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I)
        (TensorProduct.map LinearMap.id
          (FreeAlgebra.algebraMapInv :
            FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] RatFunc ℚ).toLinearMap
          (TensorProduct.map (twist C i).toLinearMap
            (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) t)) = 0 := by
    intro i t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x₁ x₂ => simp [algebraMapInv_ι_mul]
    | add a b ha hb => simp only [map_add, ha, hb, add_zero]
  induction x using induction_word with
  | hw w =>
    induction w with
    | nil => simp [word_nil, comul_one]
    | cons i w ih => rw [word_cons, comul_ι_mul, map_add, map_add, h1, h2, ih, add_zero]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul c a ha => simp only [map_smul, ha]

/-! ### The twisted product -/

/-- The pairing `|u| · |v|` of the weights of two words: the sum of `a · b` over the letters `a`
of `u` and `b` of `v`. -/
def pairingWord (u v : List I) : ℤ :=
  (u.map fun a => (v.map fun b => C.pairing a b).sum).sum

/-- The pairing of weights is additive in the first word. -/
theorem pairingWord_append_left (u u' v : List I) :
    pairingWord C (u ++ u') v = pairingWord C u v + pairingWord C u' v := by
  simp [pairingWord]

/-- The pairing of weights is additive in the second word. -/
theorem pairingWord_append_right (u v v' : List I) :
    pairingWord C u (v ++ v') = pairingWord C u v + pairingWord C u v' := by
  induction u with
  | nil => simp [pairingWord]
  | cons a u ih =>
    simp only [pairingWord, List.map_cons, List.sum_cons, List.map_append, List.sum_append] at ih ⊢
    rw [ih]
    ring

/-- The pairing of weights with the empty word vanishes. -/
theorem pairingWord_nil_left (v : List I) : pairingWord C [] v = 0 := by
  simp [pairingWord]

/-- The pairing of weights with the empty word vanishes. -/
theorem pairingWord_nil_right (u : List I) : pairingWord C u [] = 0 := by
  simp [pairingWord]

/-- The pairing of words is the bilinear extension of the pairing of the Cartan datum to
`ℕ[I]`, evaluated at the weights: `|u| · |v| = ∑ a b, |u|_a |v|_b (a · b)`. -/
theorem pairingWord_eq_sum_weight (u v : List I) :
    pairingWord C u v = (weight u).sum fun a m => (weight v).sum fun b n =>
      (m : ℤ) * (n : ℤ) * C.pairing a b := by
  have hv : ∀ (a : I) (v : List I), pairingWord C [a] v =
      (weight v).sum fun b n => (n : ℤ) * C.pairing a b := by
    intro a v
    induction v with
    | nil => simp [pairingWord, weight]
    | cons b v ih =>
      have h : pairingWord C [a] (b :: v) = C.pairing a b + pairingWord C [a] v := by
        simp [pairingWord]
      rw [h, ih, weight_cons, Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring),
        Finsupp.sum_single_index (by simp)]
      simp
  induction u with
  | nil => simp [pairingWord, weight]
  | cons a u ih =>
    have h : pairingWord C (a :: u) v = pairingWord C [a] v + pairingWord C u v := by
      simp [pairingWord]
    rw [h, ih, hv, weight_cons, Finsupp.sum_add_index' (by simp)
      (by intros; simp only [Finsupp.sum, ← Finset.sum_add_distrib]; congr 1; ext; push_cast; ring),
      Finsupp.sum_single_index (by simp)]
    simp

/-- `τ_i` multiplies the monomial of a word `w` by `q^(-i·|w|)`. -/
theorem twist_word_pairingWord (i : I) (w : List I) :
    twist C i (word w) = ((RatFunc.X : RatFunc ℚ) ^ (-pairingWord C [i] w)) • word w := by
  induction w with
  | nil => simp [word_nil, pairingWord_nil_right]
  | cons j w ih =>
    have h : pairingWord C [i] (j :: w) = C.pairing i j + pairingWord C [i] w := by
      simp [pairingWord]
    rw [word_cons, map_mul, twist_ι, ih, smul_mul_smul_comm, h, neg_add,
      zpow_add₀ RatFunc.X_ne_zero]

/-- The twisted product of rule (3.1) on `'f ⊗ 'f`: the bilinear map given on monomials by
`(θ_u₁ ⊗ θ_u₂) (θ_v₁ ⊗ θ_v₂) = q^(-|u₂|·|v₁|) θ_u₁ θ_v₁ ⊗ θ_u₂ θ_v₂`. -/
noncomputable def twistedMul :
    FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ]
      FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ]
        FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I :=
  ((FreeAlgebra.basisFreeMonoid (RatFunc ℚ) I).tensorProduct
    (FreeAlgebra.basisFreeMonoid (RatFunc ℚ) I)).constr (RatFunc ℚ) fun p =>
      ((FreeAlgebra.basisFreeMonoid (RatFunc ℚ) I).tensorProduct
        (FreeAlgebra.basisFreeMonoid (RatFunc ℚ) I)).constr (RatFunc ℚ) fun p' =>
          ((RatFunc.X : RatFunc ℚ) ^
              (-pairingWord C (FreeMonoid.toList p.2) (FreeMonoid.toList p'.1))) •
            ((word (FreeMonoid.toList p.1) * word (FreeMonoid.toList p'.1)) ⊗ₜ[RatFunc ℚ]
              (word (FreeMonoid.toList p.2) * word (FreeMonoid.toList p'.2)))

/-- Rule (3.1) on monomials:
`(θ_u₁ ⊗ θ_u₂) (θ_v₁ ⊗ θ_v₂) = q^(-|u₂|·|v₁|) θ_u₁ θ_v₁ ⊗ θ_u₂ θ_v₂`. -/
theorem twistedMul_word (u₁ u₂ v₁ v₂ : List I) :
    twistedMul C (word u₁ ⊗ₜ[RatFunc ℚ] word u₂) (word v₁ ⊗ₜ[RatFunc ℚ] word v₂) =
      ((RatFunc.X : RatFunc ℚ) ^ (-pairingWord C u₂ v₁)) •
        ((word u₁ * word v₁) ⊗ₜ[RatFunc ℚ] (word u₂ * word v₂)) := by
  have h : ∀ u v : List I, word u ⊗ₜ[RatFunc ℚ] word v =
      ((FreeAlgebra.basisFreeMonoid (RatFunc ℚ) I).tensorProduct
        (FreeAlgebra.basisFreeMonoid (RatFunc ℚ) I)) (FreeMonoid.ofList u, FreeMonoid.ofList v) := by
    intro u v
    rw [Module.Basis.tensorProduct_apply, basisFreeMonoid_eq_word, basisFreeMonoid_eq_word]
    rfl
  rw [h u₁ u₂, h v₁ v₂]
  unfold twistedMul
  rw [Module.Basis.constr_basis, Module.Basis.constr_basis]
  rfl

/-- Induction principle: a property of tensors in `'f ⊗ 'f` that holds for tensors of monomials
and is stable under sums and scalar multiples holds everywhere. -/
theorem tensor_induction_word
    {P : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I → Prop}
    (hw : ∀ u v : List I, P (word u ⊗ₜ[RatFunc ℚ] word v))
    (hadd : ∀ s t, P s → P t → P (s + t)) (hsmul : ∀ (a : RatFunc ℚ) s, P s → P (a • s))
    (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I) : P t := by
  induction t using TensorProduct.induction_on with
  | zero => simpa using hsmul 0 _ (hw [] [])
  | tmul x y =>
    induction x using induction_word with
    | hw u =>
      induction y using induction_word with
      | hw v => exact hw u v
      | hadd y y' hy hy' => rw [TensorProduct.tmul_add]; exact hadd _ _ hy hy'
      | hsmul a y hy => rw [TensorProduct.tmul_smul]; exact hsmul a _ hy
    | hadd x x' hx hx' => rw [TensorProduct.add_tmul]; exact hadd _ _ hx hx'
    | hsmul a x hx => rw [← TensorProduct.smul_tmul']; exact hsmul a _ hx
  | add s t hs ht => exact hadd s t hs ht

/-- `1 ⊗ 1` is a left unit for the twisted product. -/
theorem twistedMul_one_left
    (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I) :
    twistedMul C ((1 : FreeAlgebra (RatFunc ℚ) I) ⊗ₜ[RatFunc ℚ] 1) t = t := by
  induction t using tensor_induction_word with
  | hw u v =>
    have h := twistedMul_word C [] [] u v
    rw [word_nil, pairingWord_nil_left, neg_zero, zpow_zero, one_smul, one_mul, one_mul] at h
    exact h
  | hadd s t hs ht => rw [map_add, hs, ht]
  | hsmul a s hs => rw [map_smul, hs]

/-- The twisted product is associative. -/
theorem twistedMul_assoc
    (s t u : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I) :
    twistedMul C (twistedMul C s t) u = twistedMul C s (twistedMul C t u) := by
  induction s using tensor_induction_word with
  | hw a₁ a₂ =>
    induction t using tensor_induction_word with
    | hw b₁ b₂ =>
      induction u using tensor_induction_word with
      | hw c₁ c₂ =>
        rw [twistedMul_word, twistedMul_word, map_smul, LinearMap.smul_apply, map_smul,
          ← word_append, ← word_append, ← word_append, ← word_append, twistedMul_word,
          twistedMul_word, smul_smul, smul_smul, ← zpow_add₀ RatFunc.X_ne_zero,
          ← zpow_add₀ RatFunc.X_ne_zero, pairingWord_append_left, pairingWord_append_right,
          word_append, word_append, word_append, word_append, mul_assoc, mul_assoc]
        congr 2
        ring
      | hadd u u' hu hu' => simp only [map_add, hu, hu']
      | hsmul a u hu => simp only [map_smul, hu]
    | hadd t t' ht ht' => simp only [map_add, LinearMap.add_apply, ht, ht']
    | hsmul a t ht => simp only [map_smul, LinearMap.smul_apply, ht]
  | hadd s s' hs hs' => simp only [map_add, LinearMap.add_apply, hs, hs']
  | hsmul a s hs => simp only [map_smul, LinearMap.smul_apply, hs]

/-- Left multiplication by `θ_i ⊗ 1` for the twisted product is `x₁ ⊗ x₂ ↦ θ_i x₁ ⊗ x₂`. -/
theorem twistedMul_ι_tmul_one (i : I)
    (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I) :
    twistedMul C (ι (RatFunc ℚ) i ⊗ₜ[RatFunc ℚ] 1) t =
      TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) LinearMap.id t := by
  induction t using tensor_induction_word with
  | hw u v =>
    have h := twistedMul_word C [i] [] u v
    rw [word_nil, pairingWord_nil_left, neg_zero, zpow_zero, one_smul, one_mul, word_cons,
      word_nil, mul_one] at h
    rw [h, TensorProduct.map_tmul, LinearMap.mulLeft_apply, LinearMap.id_apply]
  | hadd s t hs ht => rw [map_add, hs, ht, map_add]
  | hsmul a s hs => rw [map_smul, hs, map_smul]

/-- Left multiplication by `1 ⊗ θ_i` for the twisted product is
`x₁ ⊗ x₂ ↦ τ_i (x₁) ⊗ θ_i x₂`. -/
theorem twistedMul_one_tmul_ι (i : I)
    (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I) :
    twistedMul C (1 ⊗ₜ[RatFunc ℚ] ι (RatFunc ℚ) i) t =
      TensorProduct.map (twist C i).toLinearMap
        (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) t := by
  induction t using tensor_induction_word with
  | hw u v =>
    have h := twistedMul_word C [] [i] u v
    rw [word_nil, one_mul, word_cons, word_nil, mul_one] at h
    rw [h, TensorProduct.map_tmul, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply,
      twist_word_pairingWord, TensorProduct.smul_tmul']
  | hadd s t hs ht => rw [map_add, hs, ht, map_add]
  | hsmul a s hs => rw [map_smul, hs, map_smul]

/-! ### Multiplicativity and weights -/

/-- The defining rule of `r` in the words of the source:
`r (θ_i x) = (θ_i ⊗ 1 + 1 ⊗ θ_i) r (x)` for the twisted product. -/
theorem comul_ι_mul_eq_twistedMul (i : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    comul C (ι (RatFunc ℚ) i * x) =
      twistedMul C (ι (RatFunc ℚ) i ⊗ₜ[RatFunc ℚ] 1 + 1 ⊗ₜ[RatFunc ℚ] ι (RatFunc ℚ) i)
        (comul C x) := by
  rw [map_add, LinearMap.add_apply, twistedMul_ι_tmul_one, twistedMul_one_tmul_ι, comul_ι_mul]

/-- `r` is multiplicative for the twisted product: `r (x y) = r (x) r (y)`. -/
theorem comul_mul (x y : FreeAlgebra (RatFunc ℚ) I) :
    comul C (x * y) = twistedMul C (comul C x) (comul C y) := by
  induction x using induction_word with
  | hw w =>
    induction w with
    | nil => rw [word_nil, one_mul, comul_one, twistedMul_one_left]
    | cons i w ih =>
      rw [word_cons, mul_assoc, comul_ι_mul_eq_twistedMul, ih, comul_ι_mul_eq_twistedMul,
        twistedMul_assoc]
  | hadd a b ha hb => simp only [add_mul, map_add, ha, hb, LinearMap.add_apply]
  | hsmul c a ha => simp only [smul_mul_assoc, map_smul, ha, LinearMap.smul_apply]

/-- `r` respects the grading by `ℕ[I]`: the image of a monomial of weight `ν` is a combination
of tensors `θ_u ⊗ θ_v` of monomials with `|u| + |v| = ν`. -/
theorem comul_word_mem_span (w : List I) :
    comul C (word w) ∈ Submodule.span (RatFunc ℚ)
      {t | ∃ u v : List I, weight u + weight v = weight w ∧
        t = word u ⊗ₜ[RatFunc ℚ] word v} := by
  induction w with
  | nil =>
    refine Submodule.subset_span ⟨[], [], by simp [weight], ?_⟩
    rw [word_nil, comul_one]
  | cons i w ih =>
    rw [word_cons, comul_ι_mul]
    refine Submodule.add_mem _ ?_ ?_
    · refine Submodule.span_induction (p := fun t _ =>
        TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) LinearMap.id t ∈
          Submodule.span (RatFunc ℚ) {t | ∃ u v : List I, weight u + weight v = weight (i :: w) ∧
            t = word u ⊗ₜ[RatFunc ℚ] word v}) ?_ ?_ ?_ ?_ ih
      · rintro _ ⟨u, v, huv, rfl⟩
        refine Submodule.subset_span ⟨i :: u, v, ?_, ?_⟩
        · rw [weight_cons, weight_cons, add_assoc, huv]
        · rw [TensorProduct.map_tmul, LinearMap.mulLeft_apply, LinearMap.id_apply, word_cons]
      · rw [map_zero]; exact Submodule.zero_mem _
      · intro s t _ _ hs ht; rw [map_add]; exact Submodule.add_mem _ hs ht
      · intro a s _ hs; rw [map_smul]; exact Submodule.smul_mem _ a hs
    · refine Submodule.span_induction (p := fun t _ =>
        TensorProduct.map (twist C i).toLinearMap
            (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) t ∈
          Submodule.span (RatFunc ℚ) {t | ∃ u v : List I, weight u + weight v = weight (i :: w) ∧
            t = word u ⊗ₜ[RatFunc ℚ] word v}) ?_ ?_ ?_ ?_ ih
      · rintro _ ⟨u, v, huv, rfl⟩
        rw [TensorProduct.map_tmul, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, twist_word_pairingWord,
          ← TensorProduct.smul_tmul', ← word_cons]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, i :: v, ?_, rfl⟩)
        rw [weight_cons, weight_cons, add_left_comm, huv]
      · rw [map_zero]; exact Submodule.zero_mem _
      · intro s t _ _ hs ht; rw [map_add]; exact Submodule.add_mem _ hs ht
      · intro a s _ hs; rw [map_smul]; exact Submodule.smul_mem _ a hs

/-! ### Coassociativity -/

/-- The twists commute. -/
theorem twist_twist_comm (i j : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    twist C i (twist C j x) = twist C j (twist C i x) := by
  have h : (twist C i).comp (twist C j) = (twist C j).comp (twist C i) := by
    ext k
    simp [twist_ι, smul_smul, mul_comm]
  exact congrArg (fun f => f x) h

/-- `r` commutes with the twists: `r (τ_i x) = (τ_i ⊗ τ_i) r (x)`. -/
theorem comul_twist (i : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    comul C (twist C i x) =
      TensorProduct.map (twist C i).toLinearMap (twist C i).toLinearMap (comul C x) := by
  have h1 : ∀ (j : I) (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I),
      TensorProduct.map (twist C i).toLinearMap (twist C i).toLinearMap
        (TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) j)) LinearMap.id t) =
      ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) •
        TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) j)) LinearMap.id
          (TensorProduct.map (twist C i).toLinearMap (twist C i).toLinearMap t) := by
    intro j t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x₁ x₂ => simp [twist_ι, TensorProduct.smul_tmul']
    | add a b ha hb => simp only [map_add, ha, hb, smul_add]
  have h2 : ∀ (j : I) (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I),
      TensorProduct.map (twist C i).toLinearMap (twist C i).toLinearMap
        (TensorProduct.map (twist C j).toLinearMap
          (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) j)) t) =
      ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) •
        TensorProduct.map (twist C j).toLinearMap
          (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) j))
          (TensorProduct.map (twist C i).toLinearMap (twist C i).toLinearMap t) := by
    intro j t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x₁ x₂ => simp [twist_ι, twist_twist_comm C i j, TensorProduct.tmul_smul]
    | add a b ha hb => simp only [map_add, ha, hb, smul_add]
  induction x using induction_word with
  | hw w =>
    induction w with
    | nil => simp [word_nil, comul_one]
    | cons j w ih =>
      rw [word_cons, map_mul, twist_ι, smul_mul_assoc, map_smul, comul_ι_mul, ih, comul_ι_mul,
        map_add, h1, h2, smul_add]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul c a ha => simp only [map_smul, ha]

/-- `r` is coassociative: `(r ⊗ 1) r (x)` and `(1 ⊗ r) r (x)` agree in `'f ⊗ 'f ⊗ 'f`. -/
theorem comul_coassoc (x : FreeAlgebra (RatFunc ℚ) I) :
    TensorProduct.assoc (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I) (FreeAlgebra (RatFunc ℚ) I)
        (FreeAlgebra (RatFunc ℚ) I)
        (TensorProduct.map (comul C) LinearMap.id (comul C x)) =
      TensorProduct.map LinearMap.id (comul C) (comul C x) := by
  -- the three ways in which `θ_i` multiplies a tensor of `'f ⊗ ('f ⊗ 'f)` from the left
  have hA : ∀ (i : I) (s : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I)
      (y : FreeAlgebra (RatFunc ℚ) I),
      TensorProduct.assoc (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I) (FreeAlgebra (RatFunc ℚ) I)
        (FreeAlgebra (RatFunc ℚ) I)
        (TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) LinearMap.id s
          ⊗ₜ[RatFunc ℚ] y) =
      TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) LinearMap.id
        (TensorProduct.assoc (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I) (FreeAlgebra (RatFunc ℚ) I)
          (FreeAlgebra (RatFunc ℚ) I) (s ⊗ₜ[RatFunc ℚ] y)) := by
    intro i s y
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
  have hB : ∀ (i : I) (s : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I)
      (y : FreeAlgebra (RatFunc ℚ) I),
      TensorProduct.assoc (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I) (FreeAlgebra (RatFunc ℚ) I)
        (FreeAlgebra (RatFunc ℚ) I)
        (TensorProduct.map (twist C i).toLinearMap
          (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) s ⊗ₜ[RatFunc ℚ] y) =
      TensorProduct.map (twist C i).toLinearMap
        (TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) LinearMap.id)
        (TensorProduct.assoc (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I) (FreeAlgebra (RatFunc ℚ) I)
          (FreeAlgebra (RatFunc ℚ) I) (s ⊗ₜ[RatFunc ℚ] y)) := by
    intro i s y
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
  have hC : ∀ (i : I) (s : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I)
      (y : FreeAlgebra (RatFunc ℚ) I),
      TensorProduct.assoc (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I) (FreeAlgebra (RatFunc ℚ) I)
        (FreeAlgebra (RatFunc ℚ) I)
        (TensorProduct.map (twist C i).toLinearMap (twist C i).toLinearMap s
          ⊗ₜ[RatFunc ℚ] (ι (RatFunc ℚ) i * y)) =
      TensorProduct.map (twist C i).toLinearMap
        (TensorProduct.map (twist C i).toLinearMap
          (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)))
        (TensorProduct.assoc (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I) (FreeAlgebra (RatFunc ℚ) I)
          (FreeAlgebra (RatFunc ℚ) I) (s ⊗ₜ[RatFunc ℚ] y)) := by
    intro i s y
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
  have h1 : ∀ (i : I) (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I),
      TensorProduct.assoc (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I) (FreeAlgebra (RatFunc ℚ) I)
        (FreeAlgebra (RatFunc ℚ) I)
        (TensorProduct.map (comul C) LinearMap.id
          (TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) LinearMap.id t)) =
      TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) LinearMap.id
          (TensorProduct.assoc (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I)
            (FreeAlgebra (RatFunc ℚ) I) (FreeAlgebra (RatFunc ℚ) I)
            (TensorProduct.map (comul C) LinearMap.id t)) +
        TensorProduct.map (twist C i).toLinearMap
          (TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) LinearMap.id)
          (TensorProduct.assoc (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I)
            (FreeAlgebra (RatFunc ℚ) I) (FreeAlgebra (RatFunc ℚ) I)
            (TensorProduct.map (comul C) LinearMap.id t)) := by
    intro i t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.mulLeft_apply, LinearMap.id_apply,
        comul_ι_mul, TensorProduct.add_tmul, map_add, hA, hB]
    | add a b ha hb => simp only [map_add, ha, hb]; abel
  have h2 : ∀ (i : I) (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I),
      TensorProduct.assoc (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I) (FreeAlgebra (RatFunc ℚ) I)
        (FreeAlgebra (RatFunc ℚ) I)
        (TensorProduct.map (comul C) LinearMap.id
          (TensorProduct.map (twist C i).toLinearMap
            (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) t)) =
      TensorProduct.map (twist C i).toLinearMap
        (TensorProduct.map (twist C i).toLinearMap
          (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)))
        (TensorProduct.assoc (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I)
          (FreeAlgebra (RatFunc ℚ) I) (FreeAlgebra (RatFunc ℚ) I)
          (TensorProduct.map (comul C) LinearMap.id t)) := by
    intro i t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.mulLeft_apply, LinearMap.id_apply,
        AlgHom.toLinearMap_apply, comul_twist, hC]
    | add a b ha hb => simp only [map_add, ha, hb]
  have h3 : ∀ (i : I) (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I),
      TensorProduct.map LinearMap.id (comul C)
        (TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) LinearMap.id t) =
      TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) LinearMap.id
        (TensorProduct.map LinearMap.id (comul C) t) := by
    intro i t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => simp only [map_add, ha, hb]
  have h4 : ∀ (i : I) (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I),
      TensorProduct.map LinearMap.id (comul C)
        (TensorProduct.map (twist C i).toLinearMap
          (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) t) =
      TensorProduct.map (twist C i).toLinearMap
          (TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) LinearMap.id)
          (TensorProduct.map LinearMap.id (comul C) t) +
        TensorProduct.map (twist C i).toLinearMap
          (TensorProduct.map (twist C i).toLinearMap
            (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)))
          (TensorProduct.map LinearMap.id (comul C) t) := by
    intro i t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.mulLeft_apply, LinearMap.id_apply,
        AlgHom.toLinearMap_apply, comul_ι_mul, TensorProduct.tmul_add]
    | add a b ha hb => simp only [map_add, ha, hb]; abel
  induction x using induction_word with
  | hw w =>
    induction w with
    | nil => simp [word_nil, comul_one]
    | cons i w ih =>
      rw [word_cons, comul_ι_mul, map_add, map_add, map_add, h1, h2, h3, h4, ih]
      abel
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul c a ha => simp only [map_smul, ha]

end LusztigFree

end QuantumGroup
