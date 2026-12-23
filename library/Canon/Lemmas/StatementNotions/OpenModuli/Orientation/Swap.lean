/-
The product in determinant lines is commutative up to sign.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Product

/-!
# Exchanging factors in determinant lines

The two summands of a direct sum of complexes can be exchanged in a product of elements of their
determinant lines, at the cost of a sign that depends on their Euler characteristics.

## Main statements

* `StatementNotions.OpenModuli.IsProduct.swap`.
-/

open DetCohomology Matrix Equiv

namespace StatementNotions.OpenModuli

universe u v

variable {R : Type u} [CommRing R]

open TwoTerm.Hom in
/-- The determinant of an isomorphism of two-term complexes. -/
theorem det_of_mul_eq_one {n₀ n₁ : ℕ} {c d : Matrix (Fin n₁) (Fin n₀) R}
    {f₀ g₀ : Matrix (Fin n₀) (Fin n₀) R} {f₁ g₁ : Matrix (Fin n₁) (Fin n₁) R}
    (h : d * f₀ = f₁ * c) (h₀ : f₀ * g₀ = 1) (h₁ : f₁ * g₁ = 1) :
    TwoTerm.Hom.det (C := ⟨n₀, n₁, c⟩) (D := ⟨n₀, n₁, d⟩) ⟨f₀, f₁, h⟩ = f₀.det * g₁.det := by
  have h₀' : g₀ * f₀ = 1 := mul_eq_one_comm.1 h₀
  have h₁' : g₁ * f₁ = 1 := mul_eq_one_comm.1 h₁
  let s : Splitting (C := ⟨n₀, n₁, c⟩) (D := ⟨n₀, n₁, d⟩) ⟨f₀, f₁, h⟩ :=
    { u := 0
      v := g₁
      inv := fromBlocks g₀ 0 (-(f₁ * c * g₀)) f₁
      section_eq := by simp [h₁]
      block_mul_inv := by
        simp [block, fromBlocks_multiply, h₀, h₁', ← Matrix.mul_assoc]
      inv_mul_block := by
        simp [block, fromBlocks_multiply, h₀', h₁, Matrix.mul_assoc] }
  rw [det_eq s, blockDet, dif_pos rfl, numberedDet_self]
  simp [block, s, sign, (Nat.even_mul_succ_self n₁).neg_one_pow]

variable {M₀ M₁ N₀ N₁ P₀ P₁ : Type v} [AddCommGroup M₀] [AddCommGroup M₁] [AddCommGroup N₀]
  [AddCommGroup N₁] [AddCommGroup P₀] [AddCommGroup P₁] [Module R M₀] [Module R M₁]
  [Module R N₀] [Module R N₁] [Module R P₀] [Module R P₁]
  {d' : N₀ →ₗ[R] N₁} {d : M₀ →ₗ[R] M₁} {d'' : P₀ →ₗ[R] P₁}

/-- Renumbering the bases of a resolution multiplies the values of the elements of a determinant
line by the signs of the permutations. -/
theorem detLine_apply_perm (ω : detLine d) {a b : Res d} (σ₀ : Fin b.1.cx.rk₀ ≃ Fin a.1.cx.rk₀)
    (σ₁ : Fin b.1.cx.rk₁ ≃ Fin a.1.cx.rk₁) (h₀ : a.1.cx.rk₀ = b.1.cx.rk₀)
    (h₁ : a.1.cx.rk₁ = b.1.cx.rk₁) (hd : b.1.cx.d = a.1.cx.d.submatrix σ₁ σ₀)
    (hψ₀ : ∀ x, b.1.ψ₀ (x ∘ σ₀) = a.1.ψ₀ x) (hψ₁ : ∀ y, b.1.ψ₁ (y ∘ σ₁) = a.1.ψ₁ y) :
    ω.1 b = ((Perm.sign (σ₀.trans (finCongr h₀)) : ℤ) : R) *
      ((Perm.sign (σ₁.trans (finCongr h₁)) : ℤ) : R) * ω.1 a := by
  obtain ⟨⟨⟨n₀, n₁, D⟩, ψ₀, ψ₁, hc⟩, hb⟩ := b
  obtain ⟨⟨⟨m₀, m₁, E⟩, χ₀, χ₁, hc'⟩, ha⟩ := a
  dsimp only at σ₀ σ₁ h₀ h₁ hd hψ₀ hψ₁
  subst h₀ h₁
  have hσ : ∀ {n : ℕ} (σ : Perm (Fin n)) (x : Fin n → R),
      (1 : Matrix (Fin n) (Fin n) R).submatrix σ id *ᵥ x = x ∘ σ := fun σ x => by
    ext i
    simp [mulVec, one_apply, dotProduct]
  have hdet : ∀ {n : ℕ} (σ : Perm (Fin n)),
      ((1 : Matrix (Fin n) (Fin n) R).submatrix σ id).det = ((Perm.sign σ : ℤ) : R) := fun σ => by
    rw [det_permute, det_one, mul_one]
  have hmul : ∀ {n : ℕ} (σ : Perm (Fin n)), (1 : Matrix (Fin n) (Fin n) R).submatrix σ id *
      (1 : Matrix (Fin n) (Fin n) R).submatrix σ.symm id = 1 := fun σ => by
    refine mulVec_injective (funext fun x => ?_)
    rw [← mulVec_mulVec, hσ, hσ, one_mulVec]
    ext i
    simp
  have hcomm : D * (1 : Matrix (Fin m₀) (Fin m₀) R).submatrix σ₀ id =
      (1 : Matrix (Fin m₁) (Fin m₁) R).submatrix σ₁ id * E := by
    refine mulVec_injective (funext fun x => ?_)
    rw [← mulVec_mulVec, ← mulVec_mulVec, hσ, hσ, hd]
    ext i
    simp only [mulVec, dotProduct, submatrix_apply, Function.comp_apply]
    exact σ₀.sum_comp fun j => E (σ₁ i) j * x j
  refine (ω.2 ⟨⟨⟨m₀, m₁, E⟩, χ₀, χ₁, hc'⟩, ha⟩ _
    (⟨_, _, hcomm⟩ : TwoTerm.Hom ⟨m₀, m₁, E⟩ ⟨m₀, m₁, D⟩) 0
    ⟨fun x => ?_, fun y => ?_⟩).trans ?_
  · rw [hσ]
    simpa using hψ₀ x
  · rw [hσ]
    simpa using hψ₁ y
  · rw [det_of_mul_eq_one hcomm (hmul σ₀) (hmul σ₁), hdet, hdet, Perm.sign_symm]
    rfl

/-- The exchange of two blocks of sizes `p` and `q`. -/
def swapSum (p q : ℕ) : Fin (p + q) ≃ Fin (q + p) :=
  finSumFinEquiv.symm.trans ((sumComm _ _).trans finSumFinEquiv)

theorem sign_swapSum (p q : ℕ) (h : q + p = p + q) :
    Perm.sign ((swapSum p q).trans (finCongr h)) = (-1) ^ (p * q) := by
  have h' : 0 + p + q = p + q := by omega
  rw [← sign_swapBlocks h' (by omega)]
  congr 1
  refine Equiv.ext fun i => ?_
  obtain ⟨x | x, rfl⟩ := finSumFinEquiv.surjective i
  · have hx : (numbering₃ h').symm (Fin.castAdd q x) = .inl (.inr x) := by
      rw [Equiv.symm_apply_eq]
      ext
      simp [numbering₃, numbering₂]
    rw [finSumFinEquiv_apply_left, swapBlocks, Equiv.trans_apply, Equiv.trans_apply, hx]
    ext
    simp [swap₂₃, swapSum, numbering₃, numbering₂, Nat.add_comm]
  · have hx : (numbering₃ h').symm (Fin.natAdd p x) = .inr x := by
      rw [Equiv.symm_apply_eq]
      ext
      simp [numbering₃, numbering₂]
    rw [finSumFinEquiv_apply_right, swapBlocks, Equiv.trans_apply, Equiv.trans_apply, hx]
    ext
    simp [swap₂₃, swapSum, numbering₃, numbering₂]

theorem splitVec_comp_swapSum {p q : ℕ} (x : Fin (q + p) → R) :
    splitVec R p q (x ∘ swapSum p q) = (splitVec R q p x).swap := by
  ext i <;> simp [splitVec, swapSum]

/-- The summands of a direct sum can be exchanged in a product, up to sign. -/
theorem IsProduct.swap {α₁ : Square d' d} {β₁ : Square d d''} {α₂ : Square d'' d}
    {β₂ : Square d d'} (h₁ : IsShortExact α₁ β₁) (h₂ : IsShortExact α₂ β₂)
    (e₁ : α₁.comp β₂ = Square.id d') (e₂ : α₂.comp β₁ = Square.id d'') (a : Res d')
    (b : Res d'') {ω' : detLine d'} {ω'' : detLine d''} {ω : detLine d}
    (h : IsProduct α₁ β₁ ω' ω'' ω) : IsProduct α₂ β₂ ω'' ω'
      (((-1) ^ ((a.1.cx.rk₀ + a.1.cx.rk₁) * (b.1.cx.rk₀ + b.1.cx.rk₁)) : R) • ω) := by
  have e₁₀ : ∀ x, β₂.φ₀ (α₁.φ₀ x) = x := LinearMap.congr_fun (congrArg Square.φ₀ e₁)
  have e₁₁ : ∀ x, β₂.φ₁ (α₁.φ₁ x) = x := LinearMap.congr_fun (congrArg Square.φ₁ e₁)
  have e₂₀ : ∀ x, β₁.φ₀ (α₂.φ₀ x) = x := LinearMap.congr_fun (congrArg Square.φ₀ e₂)
  have e₂₁ : ∀ x, β₁.φ₁ (α₂.φ₁ x) = x := LinearMap.congr_fun (congrArg Square.φ₁ e₂)
  let A : Adapted α₁ β₁ a.1 b.1 :=
    { e := 0
      g₀ := α₂.φ₀.comp b.1.ψ₀
      g₁ := α₂.φ₁.comp b.1.ψ₁
      proj₀ := fun x => e₂₀ _
      proj₁ := fun x => e₂₁ _
      comm' := fun x => by simp [α₂.comm, b.1.comm] }
  let B : Adapted α₂ β₂ b.1 a.1 :=
    { e := 0
      g₀ := α₁.φ₀.comp a.1.ψ₀
      g₁ := α₁.φ₁.comp a.1.ψ₁
      proj₀ := fun x => e₁₀ _
      proj₁ := fun x => e₁₁ _
      comm' := fun x => by simp [α₁.comm, a.1.comm] }
  refine isProduct_of_eq h₂ B (B.isQuis h₂ b.2 a.2) ?_
  have key := detLine_apply_perm ω (a := ⟨A.approx, A.isQuis h₁ a.2 b.2⟩)
    (b := ⟨B.approx, B.isQuis h₂ b.2 a.2⟩) (swapSum _ _) (swapSum _ _) (Nat.add_comm _ _)
    (Nat.add_comm _ _) ?_ ?_ ?_
  · change _ * ω.1 _ = _
    rw [key, h a b A, sign_swapSum, sign_swapSum]
    simp only [TwoTerm.Hom.extSign, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
      Int.cast_pow, Int.cast_neg, Int.cast_one, add_mul, mul_add, pow_add, Nat.mul_comm b.1.cx.rk₀,
      Nat.mul_comm b.1.cx.rk₁]
    have sq : ∀ n : ℕ, (-1 : R) ^ n * (-1) ^ n = 1 := fun n => by rw [← mul_pow]; simp
    have hu := sq (a.1.cx.rk₀ * b.1.cx.rk₀)
    have hw := sq (a.1.cx.rk₁ * b.1.cx.rk₀)
    have hz := sq (a.1.cx.rk₁ * b.1.cx.rk₁)
    generalize (-1 : R) ^ (a.1.cx.rk₀ * b.1.cx.rk₀) = u at *
    generalize (-1 : R) ^ (a.1.cx.rk₁ * b.1.cx.rk₀) = w at *
    generalize (-1 : R) ^ (a.1.cx.rk₁ * b.1.cx.rk₁) = z at *
    generalize (-1 : R) ^ (a.1.cx.rk₀ * b.1.cx.rk₁) = v
    linear_combination (v * z * ω'.1 a * ω''.1 b) * (w * w * z * z * hu + z * z * hw + hz)
  · ext i j
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;>
      obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j <;> simp [A, B, swapSum]
  · intro x
    simp [A, B, splitVec_comp_swapSum, add_comm]
  · intro x
    simp [A, B, splitVec_comp_swapSum, add_comm]

end StatementNotions.OpenModuli
