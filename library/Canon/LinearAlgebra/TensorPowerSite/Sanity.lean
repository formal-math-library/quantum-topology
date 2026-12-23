import Canon.LinearAlgebra.TensorPowerSite
import Canon.Lemmas.YangBaxter.SiteOperator
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Tactic.FinCases

/-!
# Tests for operators on two neighbouring factors of a tensor power

Values of `TensorPower.adjacentOperator` on pure tensors, which determine it; its compatibility
with sums, scalar multiples and products; the comparison with `YangBaxter.adjacentSite` for
finite free modules, with the commutation of operators on disjoint pairs of factors and the braid
relation for a solution of the Yang–Baxter equation; and explicit values on tensor powers of
`ℚ²` showing that the position and the order of the two factors matter.
-/

namespace TensorPower

namespace AdjacentOperatorSanity

open scoped TensorProduct

open PiTensorProduct

section Semiring

variable {ι : Type*} [DecidableEq ι] {k : Type*} [CommSemiring k] {W : Type*} [AddCommMonoid W]
  [Module k W]

/-- The splitting of a pure tensor: the two marked entries, then the others. -/
theorem pairSplit_tprod (i j : ι) (h : i ≠ j) (f : ι → W) :
    PiTensorProduct.pairSplit k W i j h (tprod k f) =
      (f i ⊗ₜ[k] f j) ⊗ₜ[k] tprod k (fun a : {a : ι // a ≠ i ∧ a ≠ j} => f a) := by
  unfold PiTensorProduct.pairSplit
  simp only [LinearEquiv.trans_apply, reindex_tprod, tmulEquiv_symm_apply, TensorProduct.congr_tmul,
    subsingletonEquiv_apply_tprod, LinearEquiv.refl_apply, Equiv.symm_symm]
  rfl

/-- The splitting read backwards puts two vectors at the marked places of a pure tensor. -/
theorem pairSplit_symm_update (i j : ι) (h : i ≠ j) (x y : W) (f : ι → W) :
    (PiTensorProduct.pairSplit k W i j h).symm
        ((x ⊗ₜ[k] y) ⊗ₜ[k] tprod k (fun a : {a : ι // a ≠ i ∧ a ≠ j} => f a)) =
      tprod k (Function.update (Function.update f i x) j y) := by
  rw [LinearEquiv.symm_apply_eq, pairSplit_tprod]
  congr 2
  · simp [h]
  · simp
  · funext a
    simp [a.2.1, a.2.2]

/-- The value on a pure tensor: apply `X` to the tensor of the entries `i` and `i + 1` and put
the result back at these two places. The second map `g` is any linear map that puts a pure
tensor `x ⊗ y` at the two places. -/
theorem adjacentOperator_tprod (n : ℕ) (i : Fin (n - 1)) (a b : Fin n) (ha : (a : ℕ) = i)
    (hb : (b : ℕ) = i + 1) (X : Module.End k (W ⊗[k] W)) (f : Fin n → W)
    (g : W ⊗[k] W →ₗ[k] ⨂[k]^n W)
    (hg : ∀ x y, g (x ⊗ₜ[k] y) = tprod k (Function.update (Function.update f a x) b y)) :
    adjacentOperator k W n i X (tprod k f) = g (X (f a ⊗ₜ[k] f b)) := by
  have hi : i.val + 1 < n := Nat.add_lt_of_lt_sub i.isLt
  have ha' : a = ⟨i.val, Nat.lt_of_succ_lt hi⟩ := Fin.ext ha
  have hb' : b = ⟨i.val + 1, hi⟩ := Fin.ext hb
  subst ha' hb'
  have key : g = (PiTensorProduct.pairSplit k W (⟨i.val, Nat.lt_of_succ_lt hi⟩ : Fin n)
      ⟨i.val + 1, hi⟩ (by simp [Fin.ext_iff])).symm.toLinearMap ∘ₗ
        (TensorProduct.mk k (W ⊗[k] W) _).flip (tprod k fun c : {c : Fin n //
          c ≠ ⟨i.val, Nat.lt_of_succ_lt hi⟩ ∧ c ≠ ⟨i.val + 1, hi⟩} => f c) := by
    refine TensorProduct.ext' fun x y => ?_
    rw [hg]
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearMap.flip_apply,
      TensorProduct.mk_apply]
    rw [pairSplit_symm_update]
  rw [key]
  simp only [adjacentOperator, LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, LinearEquiv.symm_symm, pairSplit_tprod, TensorProduct.map_tmul,
    LinearMap.id_coe, id_eq, LinearMap.flip_apply, TensorProduct.mk_apply]

/-- The linear map that puts a tensor of two vectors at two marked places `a ≠ b` of a pure
tensor, keeping the other entries. -/
noncomputable def putPair (a b : ι) (h : a ≠ b) (f : ι → W) : W ⊗[k] W →ₗ[k] ⨂[k] _ : ι, W :=
  (PiTensorProduct.pairSplit k W a b h).symm.toLinearMap ∘ₗ
    (TensorProduct.mk k (W ⊗[k] W) _).flip (tprod k fun c : {c : ι // c ≠ a ∧ c ≠ b} => f c)

theorem putPair_tmul (a b : ι) (h : a ≠ b) (f : ι → W) (x y : W) :
    putPair (k := k) a b h f (x ⊗ₜ[k] y) =
      tprod k (Function.update (Function.update f a x) b y) := by
  simp only [putPair, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearMap.flip_apply, TensorProduct.mk_apply]
  rw [pairSplit_symm_update]

/-- A tensor product of two maps acts on the entries `i` and `i + 1` of a pure tensor. -/
theorem adjacentOperator_map_tprod (n : ℕ) (i : Fin (n - 1)) (a b : Fin n) (ha : (a : ℕ) = i)
    (hb : (b : ℕ) = i + 1) (A B : Module.End k W) (f : Fin n → W) :
    adjacentOperator k W n i (TensorProduct.map A B) (tprod k f) =
      tprod k (Function.update (Function.update f a (A (f a))) b (B (f b))) := by
  have hab : a ≠ b := fun h => by rw [h] at ha; omega
  rw [adjacentOperator_tprod n i a b ha hb _ f (putPair a b hab f) (putPair_tmul a b hab f),
    TensorProduct.map_tmul, putPair_tmul]

/-- The exchange of the two factors of `W ⊗ W` exchanges the entries `i` and `i + 1`. -/
theorem adjacentOperator_comm_tprod (n : ℕ) (i : Fin (n - 1)) (a b : Fin n) (ha : (a : ℕ) = i)
    (hb : (b : ℕ) = i + 1) (f : Fin n → W) :
    adjacentOperator k W n i (TensorProduct.comm k W W).toLinearMap (tprod k f) =
      tprod k (f ∘ Equiv.swap a b) := by
  have hab : a ≠ b := fun h => by rw [h] at ha; omega
  rw [adjacentOperator_tprod n i a b ha hb _ f (putPair a b hab f) (putPair_tmul a b hab f),
    LinearEquiv.coe_coe, TensorProduct.comm_tmul, putPair_tmul]
  congr 1
  funext c
  by_cases hca : c = a
  · subst hca
    simp [hab]
  · by_cases hcb : c = b
    · subst hcb
      simp
    · simp [hca, hcb, Equiv.swap_apply_of_ne_of_ne]

/-- The identity of `W ⊗ W` gives the identity of the tensor power. -/
theorem adjacentOperator_one (n : ℕ) (i : Fin (n - 1)) :
    adjacentOperator k W n i 1 = 1 := by
  simp [adjacentOperator, Module.End.one_eq_id]

/-- Products go to products. -/
theorem adjacentOperator_mul (n : ℕ) (i : Fin (n - 1)) (X Y : Module.End k (W ⊗[k] W)) :
    adjacentOperator k W n i (X * Y) = adjacentOperator k W n i X * adjacentOperator k W n i Y := by
  simp only [adjacentOperator, Module.End.mul_eq_comp, ← LinearEquiv.conj_comp]
  congr 1
  ext
  simp

/-- Sums go to sums. -/
theorem adjacentOperator_add (n : ℕ) (i : Fin (n - 1)) (X Y : Module.End k (W ⊗[k] W)) :
    adjacentOperator k W n i (X + Y) = adjacentOperator k W n i X + adjacentOperator k W n i Y := by
  simp only [adjacentOperator, TensorProduct.map_add_left, map_add]

/-- Scalar multiples go to scalar multiples. -/
theorem adjacentOperator_smul (n : ℕ) (i : Fin (n - 1)) (c : k) (X : Module.End k (W ⊗[k] W)) :
    adjacentOperator k W n i (c • X) = c • adjacentOperator k W n i X := by
  simp only [adjacentOperator, TensorProduct.map_smul_left, map_smul]

end Semiring

section Ring

variable {k : Type*} [CommRing k] {W : Type*} [AddCommGroup W] [Module k W] [Module.Free k W]
  [Module.Finite k W]

/-- For a finite free module the operator is the value of the homomorphism of algebras
`YangBaxter.adjacentSite`, which is built from the identification of `End (W ⊗ W)` with
`End W ⊗ End W`. -/
theorem adjacentOperator_eq_adjacentSite (n : ℕ) (i : Fin (n - 1))
    (X : Module.End k (W ⊗[k] W)) :
    adjacentOperator k W n i X = YangBaxter.adjacentSite k W n i X := by
  induction X using YangBaxter.end_tensor_induction with
  | hmap A B =>
    refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
    have hi : i.val + 1 < n := Nat.add_lt_of_lt_sub i.isLt
    simp only [LinearMap.compMultilinearMap_apply]
    rw [adjacentOperator_map_tprod n i ⟨i.val, Nat.lt_of_succ_lt hi⟩ ⟨i.val + 1, hi⟩ rfl rfl]
    unfold YangBaxter.adjacentSite
    rw [YangBaxter.twoSite_map_tprod, Function.update_comm (by simp [Fin.ext_iff])]
  | hadd X Y hX hY => rw [adjacentOperator_add, map_add, hX, hY]

/-- Operators on two pairs of neighbouring factors that are disjoint commute. -/
theorem adjacentOperator_commute (n : ℕ) (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val)
    (X Y : Module.End k (W ⊗[k] W)) :
    Commute (adjacentOperator k W n i X) (adjacentOperator k W n j Y) := by
  rw [adjacentOperator_eq_adjacentSite, adjacentOperator_eq_adjacentSite]
  exact YangBaxter.adjacentSite_commute h X Y

/-- A solution `X` of the Yang–Baxter equation `X₁₂ X₂₃ X₁₂ = X₂₃ X₁₂ X₂₃` on `W ⊗ W ⊗ W`
satisfies the braid relation at the positions `i` and `i + 1` of the tensor power. -/
theorem adjacentOperator_braid (n : ℕ) (i j : Fin (n - 1)) (h : j.val = i.val + 1)
    (X : Module.End k (W ⊗[k] W))
    (hX : LinearMap.rTensor W X ∘ₗ YangBaxter.lTensorAssoc k W X ∘ₗ LinearMap.rTensor W X =
      YangBaxter.lTensorAssoc k W X ∘ₗ LinearMap.rTensor W X ∘ₗ YangBaxter.lTensorAssoc k W X) :
    adjacentOperator k W n i X * adjacentOperator k W n j X * adjacentOperator k W n i X =
      adjacentOperator k W n j X * adjacentOperator k W n i X * adjacentOperator k W n j X := by
  simp only [adjacentOperator_eq_adjacentSite]
  exact YangBaxter.adjacentSite_braid h X hX

end Ring

section Examples

/-- The linear form on a tensor power of `ℚ²` that multiplies chosen coordinates of the entries
of a pure tensor. -/
noncomputable def coordProd (n : ℕ) (c : Fin n → Fin 2) : (⨂[ℚ]^n (Fin 2 → ℚ)) →ₗ[ℚ] ℚ :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℚ (Fin n) ℚ).compLinearMap
    fun i => (LinearMap.proj (c i) : (Fin 2 → ℚ) →ₗ[ℚ] ℚ))

theorem coordProd_tprod (n : ℕ) (c : Fin n → Fin 2) (f : Fin n → Fin 2 → ℚ) :
    coordProd n c (tprod ℚ f) = ∏ i, f i (c i) := by
  simp [coordProd]

/-- On the third tensor power of `ℚ²` the exchange at the position `1` exchanges the last two
entries of a pure tensor. -/
theorem adjacentOperator_comm_three (u v w : Fin 2 → ℚ) :
    adjacentOperator ℚ (Fin 2 → ℚ) 3 1 (TensorProduct.comm ℚ (Fin 2 → ℚ) (Fin 2 → ℚ)).toLinearMap
        (tprod ℚ ![u, v, w]) = tprod ℚ ![u, w, v] := by
  rw [adjacentOperator_comm_tprod 3 1 1 2 rfl rfl]
  congr 1
  funext c
  fin_cases c <;> rfl

/-- On the third tensor power of `ℚ²` the exchange at the position `0` exchanges the first two
entries of a pure tensor and keeps the last one, which is not next to the first. -/
theorem adjacentOperator_comm_three_zero (u v w : Fin 2 → ℚ) :
    adjacentOperator ℚ (Fin 2 → ℚ) 3 0 (TensorProduct.comm ℚ (Fin 2 → ℚ) (Fin 2 → ℚ)).toLinearMap
        (tprod ℚ ![u, v, w]) = tprod ℚ ![v, u, w] := by
  rw [adjacentOperator_comm_tprod 3 0 0 1 rfl rfl]
  congr 1
  funext c
  fin_cases c <;> rfl

/-- The position matters: the exchanges at the positions `0` and `1` of the third tensor power of
`ℚ²` differ on `e₀ ⊗ e₁ ⊗ e₁`. -/
theorem adjacentOperator_position_ne :
    adjacentOperator ℚ (Fin 2 → ℚ) 3 0 (TensorProduct.comm ℚ (Fin 2 → ℚ) (Fin 2 → ℚ)).toLinearMap
        (tprod ℚ ![Pi.single 0 1, Pi.single 1 1, Pi.single 1 1]) ≠
      adjacentOperator ℚ (Fin 2 → ℚ) 3 1
        (TensorProduct.comm ℚ (Fin 2 → ℚ) (Fin 2 → ℚ)).toLinearMap
        (tprod ℚ ![Pi.single 0 1, Pi.single 1 1, Pi.single 1 1]) := by
  rw [adjacentOperator_comm_three, adjacentOperator_comm_tprod 3 0 0 1 rfl rfl]
  have hs : (![Pi.single 0 1, Pi.single 1 1, Pi.single 1 1] ∘ Equiv.swap (0 : Fin 3) 1 :
      Fin 3 → Fin 2 → ℚ) = ![Pi.single 1 1, Pi.single 0 1, Pi.single 1 1] := by
    funext c
    fin_cases c <;> rfl
  rw [hs]
  intro h
  have h2 := congrArg (coordProd 3 ![1, 0, 1]) h
  rw [coordProd_tprod, coordProd_tprod] at h2
  simp [Fin.prod_univ_three] at h2

/-- The order of the two factors matters: on `e₁ ⊗ e₀` in the second tensor power of `ℚ²`, the
projection `x ↦ x₀ e₀` acting on the first factor gives zero, and acting on the second factor it
gives the non-zero vector `e₁ ⊗ e₀` back. -/
theorem adjacentOperator_factor_order :
    adjacentOperator ℚ (Fin 2 → ℚ) 2 0
        (TensorProduct.map ((LinearMap.proj 0 : (Fin 2 → ℚ) →ₗ[ℚ] ℚ).smulRight (Pi.single 0 1))
          LinearMap.id)
        (tprod ℚ ![Pi.single 1 1, Pi.single 0 1]) = 0 ∧
      adjacentOperator ℚ (Fin 2 → ℚ) 2 0
        (TensorProduct.map LinearMap.id
          ((LinearMap.proj 0 : (Fin 2 → ℚ) →ₗ[ℚ] ℚ).smulRight (Pi.single 0 1)))
        (tprod ℚ ![Pi.single 1 1, Pi.single 0 1]) ≠ 0 := by
  constructor
  · rw [adjacentOperator_map_tprod 2 0 0 1 rfl rfl]
    refine MultilinearMap.map_coord_zero _ 0 ?_
    simp
  · rw [adjacentOperator_map_tprod 2 0 0 1 rfl rfl]
    intro h
    have h2 := congrArg (coordProd 2 ![1, 0]) h
    rw [coordProd_tprod] at h2
    simp [Fin.prod_univ_two] at h2

end Examples

end AdjacentOperatorSanity

end TensorPower
