/-
The operator of a braid word on a tensor product of different modules.
-/
import Canon.Lemmas.Braid.LabelledExponent
import Canon.Lemmas.QuantumInvariant.ColouredMarkovTrace
import Canon.Lemmas.QuantumInvariant.HighestWeightUnique

/-!
# Braid words on a tensor product of different modules

Let every strand of a braid word carry a label, and let `T a`, for a label `a`, be a matrix from
one space to another.  If `T b ⊗ T a` carries a matrix `Y` to the matrix `X` after `T a ⊗ T b`, up
to a power of a unit `t` that depends on the two labels, then the tensor product of the matrices of
the strands carries the operator of the word for `Y` to the operator for `X`, up to the power of `t`
given by the weighted exponent sum of the word.

## Main results

* `QuantumInvariant.wordOp_mul_slotPow`.
-/

open scoped Kronecker

namespace QuantumInvariant

open IsLinkValue SiteMatrix

variable {K : Type*} [Field K] {α β γ : Type*} [Fintype α] [Fintype β] {m : ℕ}

/-- The tensor product of a family of matrices, one for each slot. -/
def slotPow (T : Fin m → Matrix α β K) : Matrix (Fin m → α) (Fin m → β) K :=
  Matrix.of fun f g => ∏ j, T j (f j) (g j)

omit [Fintype α] in
/-- The tensor product of the products of two families of matrices. -/
theorem slotPow_mul_slotPow (A : Fin m → Matrix α β K) (B : Fin m → Matrix β γ K) :
    slotPow A * slotPow B = slotPow fun j => A j * B j := by
  ext f g
  change ∑ k : Fin m → β, (∏ j, A j (f j) (k j)) * ∏ j, B j (k j) (g j) =
    ∏ j, ∑ b, A j (f j) b * B j b (g j)
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.prod_mul_distrib.symm

variable [DecidableEq α] [DecidableEq β]

omit [Fintype α] in
/-- The tensor product of a family of diagonal matrices. -/
theorem slotPow_diagonal (δ : Fin m → α → K) :
    slotPow (fun j => Matrix.diagonal (δ j)) = Matrix.diagonal fun f => ∏ j, δ j (f j) := by
  ext f g
  change ∏ j, Matrix.diagonal (δ j) (f j) (g j) = _
  rw [Matrix.diagonal_apply]
  split_ifs with h
  · subst h
    exact Finset.prod_congr rfl fun j _ => Matrix.diagonal_apply_eq (δ j) (f j)
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.diagonal_apply_ne (δ j) hj)

/-- A matrix on two neighbouring slots and the tensor product of a family of matrices. -/
theorem siteOp_mul_slotPow (T : Fin m → Matrix α β K) {X : Matrix (α × α) (α × α) K}
    {Y : Matrix (β × β) (β × β) K} (i : Fin (m - 1)) {u : K}
    (h : X * (T (fstSlot i) ⊗ₖ T (sndSlot i)) = u • ((T (sndSlot i) ⊗ₖ T (fstSlot i)) * Y)) :
    siteOp i X * slotPow T = u • (slotPow (T ∘ Braid.BraidGroup.adjSwap m i) * siteOp i Y) := by
  have hne : fstSlot i ≠ sndSlot i := fun h => (Nat.lt_succ_self i.val).ne (congrArg Fin.val h)
  have hs1 : Braid.BraidGroup.adjSwap m i (fstSlot i) = sndSlot i := Equiv.swap_apply_left _ _
  have hs2 : Braid.BraidGroup.adjSwap m i (sndSlot i) = fstSlot i := Equiv.swap_apply_right _ _
  ext f g
  have hl : (siteOp i X * slotPow T : Matrix (Fin m → α) (Fin m → β) K) f g =
      (X * (T (fstSlot i) ⊗ₖ T (sndSlot i))) (f (fstSlot i), f (sndSlot i))
          (g (fstSlot i), g (sndSlot i)) *
        ∏ j ∈ (Finset.univ.erase (fstSlot i)).erase (sndSlot i), T j (f j) (g j) := by
    refine (siteOp_mulVec_apply i X (fun k => slotPow T k g) f (p := fstSlot i) (p' := sndSlot i)
      rfl rfl).trans ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    have h3 := prod_update_update (fun j a => T j a (g j)) f hne q.1 q.2
    simp only [slotPow, Matrix.of_apply, Matrix.kroneckerMap_apply]
    rw [h3]
    ring
  have hr : (slotPow (T ∘ Braid.BraidGroup.adjSwap m i) * siteOp i Y :
      Matrix (Fin m → α) (Fin m → β) K) f g =
      ((T (sndSlot i) ⊗ₖ T (fstSlot i)) * Y) (f (fstSlot i), f (sndSlot i))
          (g (fstSlot i), g (sndSlot i)) *
        ∏ j ∈ (Finset.univ.erase (fstSlot i)).erase (sndSlot i), T j (f j) (g j) := by
    have h1 : (slotPow (T ∘ Braid.BraidGroup.adjSwap m i) * siteOp i Y :
        Matrix (Fin m → α) (Fin m → β) K) f g =
        (siteOp i Y.transpose).mulVec
          (fun k => slotPow (T ∘ Braid.BraidGroup.adjSwap m i) f k) g := by
      rw [← siteOp_transpose]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [h1, siteOp_mulVec_apply i Y.transpose _ g (p := fstSlot i) (p' := sndSlot i) rfl rfl,
      Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    have h3 := prod_update_update (fun j b => (T ∘ Braid.BraidGroup.adjSwap m i) j (f j) b) g hne
      q.1 q.2
    have h4 : ∏ j ∈ (Finset.univ.erase (fstSlot i)).erase (sndSlot i),
        (T ∘ Braid.BraidGroup.adjSwap m i) j (f j) (g j) =
        ∏ j ∈ (Finset.univ.erase (fstSlot i)).erase (sndSlot i), T j (f j) (g j) :=
      Finset.prod_congr rfl fun j hj => by
        rw [Finset.mem_erase, Finset.mem_erase] at hj
        rw [Function.comp_apply, show Braid.BraidGroup.adjSwap m i j = j from
          Equiv.swap_apply_of_ne_of_ne hj.2.1 hj.1]
    simp only [slotPow, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply]
    rw [h3, h4, Function.comp_apply, Function.comp_apply, hs1, hs2]
    ring
  rw [hl, Matrix.smul_apply, hr, h, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

omit [Fintype α] in
/-- The same relation for the inverse matrices. -/
theorem inv_mul_of_mul_eq_smul {ε δ : Type*} [Fintype ε] [DecidableEq ε] [Fintype δ]
    [DecidableEq δ] {P Q : Matrix ε δ K} {X : Matrix ε ε K} {Y : Matrix δ δ K}
    (hX : IsUnit X.det) (hY : IsUnit Y.det) {u : Kˣ} (h : X * P = (u : K) • (Q * Y)) :
    X⁻¹ * Q = ((u⁻¹ : Kˣ) : K) • (P * Y⁻¹) := by
  have h1 : X⁻¹ * (X * P) * Y⁻¹ = X⁻¹ * ((u : K) • (Q * Y)) * Y⁻¹ := by rw [h]
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hX, Matrix.one_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_assoc X⁻¹, Matrix.mul_assoc Q, Matrix.mul_nonsing_inv _ hY,
    Matrix.mul_one] at h1
  rw [h1, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

/-- **The operator of a braid word and a tensor product of matrices.** -/
theorem wordOp_mul_slotPow {Λ : Type*} (T : Λ → Matrix α β K) {X : Matrix (α × α) (α × α) K}
    {Y : Matrix (β × β) (β × β) K} (hX : IsUnit X.det) (hY : IsUnit Y.det) (t : Kˣ)
    (φ : Λ → Λ → ℤ)
    (h : ∀ a b, X * (T a ⊗ₖ T b) = ((t ^ φ a b : Kˣ) : K) • ((T b ⊗ₖ T a) * Y))
    (w : List (Fin (m - 1) × Bool)) (lab : Fin m → Λ) :
    wordOp X w * slotPow (T ∘ lab) = ((t ^ Braid.weightedExponent φ w lab : Kˣ) : K) •
      (slotPow (T ∘ lab ∘ ⇑(Braid.strandPerm w)⁻¹) * wordOp Y w) := by
  induction w generalizing lab with
  | nil =>
    change (1 : Matrix (Fin m → α) (Fin m → α) K) * slotPow (T ∘ lab) =
      ((t ^ (0 : ℤ) : Kˣ) : K) • (slotPow (T ∘ lab) * (1 : Matrix (Fin m → β) (Fin m → β) K))
    rw [Matrix.one_mul, Matrix.mul_one, zpow_zero, Units.val_one, one_smul]
  | cons l w ih =>
    obtain ⟨i, b⟩ := l
    set z : ℤ := if b then φ (lab (fstSlot i)) (lab (sndSlot i))
      else -φ (lab (sndSlot i)) (lab (fstSlot i)) with hz
    have hl : (if b then X else X⁻¹) * (T (lab (fstSlot i)) ⊗ₖ T (lab (sndSlot i))) =
        ((t ^ z : Kˣ) : K) • ((T (lab (sndSlot i)) ⊗ₖ T (lab (fstSlot i))) *
          if b then Y else Y⁻¹) := by
      cases b
      · simp only [Bool.false_eq_true, if_false, hz, zpow_neg]
        exact inv_mul_of_mul_eq_smul hX hY (h _ _)
      · simp only [if_true, hz]
        exact h _ _
    have hp : (lab ∘ ⇑(Braid.BraidGroup.adjSwap m i)) ∘ ⇑(Braid.strandPerm w)⁻¹ =
        lab ∘ ⇑(Braid.strandPerm ((i, b) :: w))⁻¹ := by
      funext k
      rw [Braid.strandPerm_cons, mul_inv_rev, Braid.BraidGroup.adjSwap, Equiv.swap_inv]
      rfl
    change wordOp X w * siteOp i (if b then X else X⁻¹) * slotPow (T ∘ lab) =
      ((t ^ (z + Braid.weightedExponent φ w (lab ∘ Braid.BraidGroup.adjSwap m i)) : Kˣ) : K) •
        (slotPow _ * (wordOp Y w * siteOp i (if b then Y else Y⁻¹)))
    rw [Matrix.mul_assoc, siteOp_mul_slotPow (T ∘ lab) i hl, Matrix.mul_smul, ← Matrix.mul_assoc,
      Function.comp_assoc, ih, Matrix.smul_mul, smul_smul, ← Units.val_mul, ← zpow_add,
      Matrix.mul_assoc, ← hp]

end QuantumInvariant
