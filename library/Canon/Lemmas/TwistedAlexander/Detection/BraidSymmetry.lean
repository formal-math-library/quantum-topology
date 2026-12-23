/-
The symmetry of the twisted Fox determinant of a closed braid.
-/
import Canon.Lemmas.Braid.ArtinReverse
import Canon.Lemmas.TwistedAlexander.Detection.DeficiencyOneRegular
import Canon.Lemmas.TwistedAlexander.Detection.SquierForm
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The symmetry of the Fox determinant of a closed braid

Let `θ` be the automorphism of a braid word on `m + 1` strands, `ρ` a representation of the free
group with `ρ ∘ θ = ρ` that takes inverses to conjugate transposes, and `μ` the determinant of the
Fox Jacobian at `ρ` of the relators `x_k⁻¹ θ(x_k)`, `k < m`, without the blocks of `x_m`.  Then
`μ` is associated to its conjugate.  Indeed, in the basis `g_k = x_0 ⋯ x_k` the Jacobian of `θ`
has the last row of blocks of the identity and keeps the form of Squier, so the determinant `μ'`
of its upper left part less the identity is symmetric; and
`μ * det (ρ g_m - 1)` is associated to `μ' * det (ρ x_m - 1)`.

## Main results

* `TwistedAlexanderB.Detection.associated_star_det_artinRelator`: the symmetry.
* `TwistedAlexanderB.Detection.associated_invert_det_artinRelator`: at the monomial matrices of a
  homomorphism onto the integers and one to a finite group.
-/

noncomputable section

open Matrix Gauge.SplittingTorsion LaurentPolynomial
open scoped LaurentPolynomial

namespace TwistedAlexanderB.Detection

/-! ### The basis of the products `x_0 ⋯ x_k` -/

/-- The word of `x_k` in the basis `g_k = x_0 ⋯ x_k`. -/
def prefixInvHom (N : ℕ) : FreeGroup (Fin N) →* FreeGroup (Fin N) :=
  FreeGroup.lift fun k =>
    (if k.val = 0 then 1 else FreeGroup.of ⟨k.val - 1, by omega⟩)⁻¹ * FreeGroup.of k

theorem prefixInvHom_initialProd {N : ℕ} (k : ℕ) (hk : k < N) :
    prefixInvHom N (Braid.initialProd N (k + 1)) = FreeGroup.of ⟨k, hk⟩ := by
  induction k with
  | zero => simp [Braid.initialProd_succ_of_lt hk, prefixInvHom]
  | succ k ih =>
    rw [Braid.initialProd_succ_of_lt hk, map_mul, ih (by omega)]
    simp [prefixInvHom]

/-- The substitution of `g_k = x_0 ⋯ x_k` for the generator `k`. -/
def prefixEquiv (N : ℕ) : FreeGroup (Fin N) ≃* FreeGroup (Fin N) :=
  MonoidHom.toMulEquiv (FreeGroup.lift fun k : Fin N => Braid.initialProd N (k.val + 1))
    (prefixInvHom N)
    (FreeGroup.ext_hom _ _ fun k => by simp [prefixInvHom_initialProd k.val k.isLt])
    (FreeGroup.ext_hom _ _ fun k => by
      rcases Nat.eq_zero_or_pos k.val with h | h
      · have e₀ : Braid.initialProd N 1 = FreeGroup.of k := by
          rw [show 1 = k.val + 1 by omega, Braid.initialProd_succ_val, h,
            Braid.initialProd_zero, one_mul]
        simp [prefixInvHom, h, e₀]
      · have e₁ : Braid.initialProd N k.val =
            Braid.initialProd N (k.val - 1) * FreeGroup.of ⟨k.val - 1, by omega⟩ := by
          rw [← Braid.initialProd_succ_val ⟨k.val - 1, by omega⟩]
          exact congrArg _ (Nat.sub_add_cancel h).symm
        simp [prefixInvHom, h.ne', Braid.initialProd_succ_val, e₁, mul_assoc])

@[simp]
theorem prefixEquiv_of {N : ℕ} (k : Fin N) :
    prefixEquiv N (FreeGroup.of k) = Braid.initialProd N (k.val + 1) := by
  simp [prefixEquiv]

/-- A braid fixes the product of all generators. -/
theorem artinWordEquiv_initialProd {N : ℕ} (w : List (Fin (N - 1) × Bool)) :
    Braid.artinWordEquiv w (Braid.initialProd N N) = Braid.initialProd N N := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    obtain ⟨i, b⟩ := c
    have h : (⟨i.val, by omega⟩ : Fin N).val + 2 ≤ N := by have := i.isLt; simp only; omega
    have hinv := Braid.artinInvHom_initialProd (a := (⟨i.val, by omega⟩ : Fin N))
      (b := ⟨i.val + 1, by omega⟩) rfl (Or.inr h)
    have hfix : Braid.artinLetterEquiv (i, b) (Braid.initialProd N N) = Braid.initialProd N N := by
      cases b
      · exact hinv
      · exact (Braid.artinLetterEquiv (i, false)).symm_apply_eq.2 hinv.symm
    rw [Braid.artinWordEquiv_cons, hfix, ih]

variable {m : ℕ} (w : List (Fin (m + 1 - 1) × Bool))

/-- The automorphism of a braid word in the basis `g`. -/
def prefixAut : FreeGroup (Fin (m + 1)) →* FreeGroup (Fin (m + 1)) :=
  (prefixEquiv (m + 1)).symm.toMonoidHom.comp
    ((Braid.artinWordEquiv w).toMonoidHom.comp (prefixEquiv (m + 1)).toMonoidHom)

theorem prefixEquiv_comp_prefixAut :
    (prefixEquiv (m + 1)).toMonoidHom.comp (prefixAut w) =
      (Braid.artinWordEquiv w).toMonoidHom.comp (prefixEquiv (m + 1)).toMonoidHom :=
  MonoidHom.ext fun g => by simp [prefixAut]

theorem prefixAut_of_last :
    prefixAut w (.of (Fin.last m)) = .of (Fin.last m) := by
  simp only [prefixAut, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, prefixEquiv_of,
    Fin.val_last, artinWordEquiv_initialProd]
  rw [MulEquiv.symm_apply_eq, prefixEquiv_of, Fin.val_last]

/-! ### An invariant form -/

section

variable {R : Type*} [CommRing R] [IsDomain R] [StarRing R]
  {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]

/-- If `[M, c; 0, 1]` keeps a form that is nondegenerate together with its lower right block,
then `det (M - 1)` is associated to its conjugate. -/
theorem associated_star_det_sub_one (J W : Matrix (p ⊕ q) (p ⊕ q) R)
    (h₂₁ : J.toBlocks₂₁ = 0) (h₂₂ : J.toBlocks₂₂ = 1) (hJW : J * W * Jᴴ = W)
    (hW : W.det ≠ 0) (hD : W.toBlocks₂₂.det ≠ 0) :
    Associated (star (J.toBlocks₁₁ - 1).det) (J.toBlocks₁₁ - 1).det := by
  have hJd : IsUnit J.det := by
    refine isUnit_iff_exists_inv.2 ⟨star J.det, mul_right_cancel₀ hW ?_⟩
    have := congrArg Matrix.det hJW
    rw [det_mul, det_mul, det_conjTranspose] at this
    linear_combination this
  have hJ : J = fromBlocks J.toBlocks₁₁ J.toBlocks₁₂ 0 1 := by
    rw [← h₂₁, ← h₂₂, fromBlocks_toBlocks]
  set M := J.toBlocks₁₁
  have hM : IsUnit M.det := by
    rw [hJ, det_fromBlocks_zero₂₁, det_one, mul_one] at hJd
    exact hJd
  set Z := adjugate W with hZ
  have hJZ : Jᴴ * Z = Z * J⁻¹ := by
    have h₁ : W * Jᴴ = J⁻¹ * W := by
      conv_rhs => rw [← hJW]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ hJd, Matrix.one_mul]
    have h₂ : Z * (W * Jᴴ) * Z = Z * (J⁻¹ * W) * Z := by rw [h₁]
    rw [← Matrix.mul_assoc Z W, adjugate_mul, Matrix.mul_assoc Z (J⁻¹ * W),
      Matrix.mul_assoc J⁻¹ W, mul_adjugate] at h₂
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one] at h₂
    exact Matrix.ext fun i j => mul_left_cancel₀ hW (by simpa using congrFun₂ h₂ i j)
  have hJZJ : Jᴴ * Z * J = Z := by
    rw [hJZ, Matrix.mul_assoc, nonsing_inv_mul _ hJd, Matrix.mul_one]
  set K := Z.toBlocks₁₁ with hK
  have hMK : Mᴴ * K * M = K := by
    have h := congrArg toBlocks₁₁ hJZJ
    rw [hJ, ← fromBlocks_toBlocks Z, fromBlocks_conjTranspose, conjTranspose_zero,
      fromBlocks_multiply, fromBlocks_multiply] at h
    simpa [toBlocks_fromBlocks₁₁] using h
  have hKd : K.det ≠ 0 := by
    have h := mul_adjugate W
    rw [← hZ, ← fromBlocks_toBlocks W, ← fromBlocks_toBlocks Z, fromBlocks_multiply,
      fromBlocks_toBlocks W, ← fromBlocks_one, fromBlocks_smul] at h
    have hA := congrArg toBlocks₁₁ h
    have hd := congrArg toBlocks₂₁ h
    simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₁, smul_zero, ← hK] at hA hd
    set D := W.toBlocks₂₂
    have hd' : D.det • Z.toBlocks₂₁ = -(adjugate D * (W.toBlocks₂₁ * K)) := by
      have := congrArg (adjugate D * ·) hd
      simp only [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc (adjugate D) D,
        adjugate_mul, Matrix.smul_mul, Matrix.one_mul] at this
      exact eq_neg_of_add_eq_zero_right this
    have hS : (D.det • W.toBlocks₁₁ - W.toBlocks₁₂ * adjugate D * W.toBlocks₂₁) * K =
        (D.det * W.det) • (1 : Matrix p p R) := by
      rw [← smul_smul, ← hA, smul_add, ← Matrix.mul_smul W.toBlocks₁₂, hd', Matrix.sub_mul, Matrix.mul_neg,
        Matrix.smul_mul, sub_eq_add_neg]
      simp only [Matrix.mul_assoc]
    intro h0
    have := congrArg Matrix.det hS
    rw [det_mul, h0, mul_zero, det_smul, det_one, mul_one] at this
    exact pow_ne_zero _ (mul_ne_zero hD hW) this.symm
  have key : Mᴴ * K * (M - 1) = -((M - 1)ᴴ * K) := by
    rw [Matrix.mul_sub, hMK, Matrix.mul_one, conjTranspose_sub, conjTranspose_one, Matrix.sub_mul,
      Matrix.one_mul, neg_sub]
  have hdet := congrArg Matrix.det key
  rw [det_mul, det_mul, det_neg, det_mul, det_conjTranspose, det_conjTranspose] at hdet
  have h : star M.det * (M - 1).det = (-1) ^ Fintype.card p * star (M - 1).det := by
    refine mul_right_cancel₀ hKd ?_
    linear_combination hdet
  exact (associated_unit_mul_left _ _ ((isUnit_one.neg).pow _)).symm.trans
    (h ▸ associated_unit_mul_left _ _ hM.star)

omit [IsDomain R] [StarRing R] in
/-- If `C = [C₁₁, 0; C₂₁, C₂₂]` is invertible and carries `X`, which kills `v`, to a matrix `Y`
with vanishing lower blocks, then their upper left blocks have determinants proportional as
the last blocks of `C * v` and `v`. -/
theorem associated_det_mul_det_of_conj (X Y C : Matrix (p ⊕ q) (p ⊕ q) R)
    (v : Matrix (p ⊕ q) q R) (hXY : C * X = Y * C) (h₂₁ : Y.toBlocks₂₁ = 0)
    (h₂₂ : Y.toBlocks₂₂ = 0) (hC₁₂ : C.toBlocks₁₂ = 0) (hC : IsUnit C.det) (hv : X * v = 0) :
    Associated (X.toBlocks₁₁.det * (C * v).toRows₂.det) (Y.toBlocks₁₁.det * v.toRows₂.det) := by
  set Q : Matrix (p ⊕ q) (p ⊕ q) R := fromBlocks 0 0 0 1
  set A := X + Q * C with hA
  set B := Y + C * Q with hB
  have hdet : A.det = B.det := by
    refine hC.mul_left_cancel ?_
    rw [← det_mul, mul_comm C.det B.det, ← det_mul, hA, hB, Matrix.mul_add, Matrix.add_mul, hXY,
      Matrix.mul_assoc]
  have hC' : IsUnit C.toBlocks₂₂.det := by
    rw [← fromBlocks_toBlocks C, hC₁₂, det_fromBlocks_zero₁₂] at hC
    exact isUnit_of_mul_isUnit_right hC
  have hBdet : B.det = Y.toBlocks₁₁.det * C.toBlocks₂₂.det := by
    rw [hB, ← fromBlocks_toBlocks Y, ← fromBlocks_toBlocks C, hC₁₂, h₂₁, h₂₂]
    simp [Q, fromBlocks_multiply, fromBlocks_add, det_fromBlocks_zero₂₁]
  have hAdet : A.det * v.toRows₂.det = X.toBlocks₁₁.det * (C * v).toRows₂.det := by
    have hv' := hv
    rw [← fromBlocks_toBlocks X, ← fromRows_toRows v, fromBlocks_mul_fromRows,
      ← fromRows_zero, fromRows_inj.eq_iff] at hv'
    have hCv : (C * v).toRows₂ =
        C.toBlocks₂₁ * v.toRows₁ + C.toBlocks₂₂ * v.toRows₂ := by
      conv_lhs => rw [← fromBlocks_toBlocks C, ← fromRows_toRows v, fromBlocks_mul_fromRows,
        toRows₂_fromRows]
    have hT : A * fromBlocks 1 v.toRows₁ 0 v.toRows₂ = fromBlocks X.toBlocks₁₁ 0
        (X.toBlocks₂₁ + C.toBlocks₂₁) (C * v).toRows₂ := by
      conv_lhs => rw [hA, ← fromBlocks_toBlocks X, ← fromBlocks_toBlocks C]
      simp only [Q, fromBlocks_multiply, fromBlocks_add, Matrix.zero_mul, Matrix.one_mul,
        Matrix.mul_one, Matrix.mul_zero, zero_add, add_zero, hv'.1, hCv]
      congr 1
      rw [Matrix.add_mul, Matrix.add_mul, add_add_add_comm, hv'.2, zero_add]
    have := congrArg Matrix.det hT
    rwa [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one, one_mul] at this
  rw [← hAdet, hdet, hBdet, mul_right_comm]
  exact associated_mul_unit_left _ _ hC'

end

/-! ### The form in the basis of the products -/

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- The blocks of the generators before the last one, and of the last one. -/
def lastBlockEquiv : (Fin m × n) ⊕ n ≃ Fin (m + 1) × n where
  toFun := Sum.elim (fun p => (p.1.castSucc, p.2)) fun a => (Fin.last m, a)
  invFun p := Fin.lastCases (Sum.inr p.2) (fun k => Sum.inl (k, p.2)) p.1
  left_inv := by rintro (⟨k, a⟩ | a) <;> simp
  right_inv := by
    rintro ⟨i, a⟩
    induction i using Fin.lastCases <;> simp

/-- The upper left part of the Jacobian of an endomorphism less the identity. -/
def jacobianMinor (ρ : FreeGroup (Fin (m + 1)) →* Matrix n n R)
    (f : FreeGroup (Fin (m + 1)) →* FreeGroup (Fin (m + 1))) :
    Matrix (Fin m × n) (Fin m × n) R :=
  ((autJacobian ρ f).submatrix lastBlockEquiv lastBlockEquiv).toBlocks₁₁ - 1

/-- The words `x_k⁻¹ f(x_k)`, `k < m`, have the minor of the Jacobian of `f` up to a unit. -/
theorem associated_det_foxJacobian_inv_mul (ρ : FreeGroup (Fin (m + 1)) →* Matrix n n R)
    (f : FreeGroup (Fin (m + 1)) →* FreeGroup (Fin (m + 1))) :
    Associated ((foxJacobian ρ fun k : Fin m => (FreeGroup.of k.castSucc)⁻¹ *
      f (.of k.castSucc)).submatrix id (Prod.map Fin.castSucc id)).det
      (jacobianMinor ρ f).det := by
  set D := comp (Fin m) (Fin m) n n R (Matrix.diagonal fun k : Fin m => ρ (.of k.castSucc)⁻¹)
  have hD : IsUnit D.det := by
    refine isUnit_det_of_left_inverse (B := comp (Fin m) (Fin m) n n R
      (Matrix.diagonal fun k : Fin m => ρ (.of k.castSucc))) ?_
    change compRingEquiv (Fin m) n R _ * compRingEquiv (Fin m) n R _ = 1
    rw [← map_mul, diagonal_mul_diagonal]
    simp only [← map_mul, mul_inv_cancel, map_one, diagonal_one]
  have h : ((foxJacobian ρ fun k : Fin m => (FreeGroup.of k.castSucc)⁻¹ *
      f (.of k.castSucc)).submatrix id (Prod.map Fin.castSucc id)) = D * jacobianMinor ρ f := by
    refine toBlocksEquiv.injective (Matrix.ext fun k i => ?_)
    rw [map_mul, show toBlocksEquiv D = Matrix.diagonal fun k : Fin m => ρ (.of k.castSucc)⁻¹
      from rfl, diagonal_mul, jacobianMinor, map_sub, map_one, Matrix.sub_apply]
    change foxBlock ρ ((FreeGroup.of k.castSucc)⁻¹ * f (.of k.castSucc)) i.castSucc =
      _ * (foxBlock ρ (f (.of k.castSucc)) i.castSucc - _)
    rw [foxBlock_mul, foxBlock_inv, foxBlock_of, Matrix.one_apply, mul_sub, neg_add_eq_sub]
    simp only [Fin.castSucc_inj, eq_comm (a := i)]
  rw [h, det_mul]
  exact associated_unit_mul_left _ _ hD

theorem isUnit_det_autJacobian_prefixEquiv (ρ : FreeGroup (Fin (m + 1)) →* Matrix n n R) :
    IsUnit (autJacobian ρ (prefixEquiv (m + 1)).toMonoidHom).det := by
  refine isUnit_det_of_left_inverse (B := autJacobian
    (ρ.comp (prefixEquiv (m + 1)).toMonoidHom) (prefixEquiv (m + 1)).symm.toMonoidHom) ?_
  rw [← autJacobian_comp, show (prefixEquiv (m + 1)).toMonoidHom.comp
    (prefixEquiv (m + 1)).symm.toMonoidHom = MonoidHom.id _ from MonoidHom.ext fun g => by simp,
    autJacobian_id]

/-- The change of basis carries the Jacobian of the braid to that in the basis `g`. -/
theorem autJacobian_prefixAut_mul (ρ : FreeGroup (Fin (m + 1)) →* Matrix n n R)
    (hθ : ρ.comp (Braid.artinWordEquiv w).toMonoidHom = ρ) :
    autJacobian (ρ.comp (prefixEquiv (m + 1)).toMonoidHom) (prefixAut w) *
        autJacobian ρ (prefixEquiv (m + 1)).toMonoidHom =
      autJacobian ρ (prefixEquiv (m + 1)).toMonoidHom *
        autJacobian ρ (Braid.artinWordEquiv w).toMonoidHom := by
  rw [← autJacobian_comp, prefixEquiv_comp_prefixAut, autJacobian_comp, hθ]

theorem autJacobian_prefixAut_last (ρ : FreeGroup (Fin (m + 1)) →* Matrix n n R) (a : n) :
    autJacobian ρ (prefixAut w) (Fin.last m, a) =
      fun q => if q = (Fin.last m, a) then 1 else 0 := by
  funext q
  simp [autJacobian, foxJacobian, prefixAut_of_last]

variable {N : ℕ}

/-- The derivatives of `x_0 ⋯ x_{k-1}` at later generators vanish. -/
theorem fox_initialProd_eq_zero (ρ : FreeGroup (Fin N) →* Matrix n n R) :
    ∀ k (i : Fin N), k ≤ i.val → ∀ a c, fox ρ (Braid.initialProd N k) a (i, c) = 0 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro i hi a c
    have hkN : k < N := by omega
    have hne : i ≠ ⟨k, hkN⟩ := Fin.ne_of_val_ne (by simp only; omega)
    simp [Braid.initialProd_succ_of_lt hkN, fox_mul, Matrix.mul_apply, ih i (by omega), hne]

/-- The two minors. -/
theorem associated_det_minor_mul [IsDomain R] (ρ : FreeGroup (Fin (m + 1)) →* Matrix n n R)
    (hθ : ρ.comp (Braid.artinWordEquiv w).toMonoidHom = ρ) :
    Associated
      ((jacobianMinor ρ (Braid.artinWordEquiv w).toMonoidHom).det *
        (ρ (Braid.initialProd (m + 1) (m + 1)) - 1).det)
      ((jacobianMinor (ρ.comp (prefixEquiv (m + 1)).toMonoidHom) (prefixAut w)).det *
        (ρ (.of (Fin.last m)) - 1).det) := by
  set e := (prefixEquiv (m + 1)).toMonoidHom
  set C := autJacobian ρ e
  set J := autJacobian ρ (Braid.artinWordEquiv w).toMonoidHom
  set J' := autJacobian (ρ.comp e) (prefixAut w)
  set E := lastBlockEquiv (m := m) (n := n)
  set v := (foxColumn ρ).submatrix E id
  have hJv : J * foxColumn ρ = foxColumn ρ := by
    have h := foxJacobian_mul_foxColumn ρ ((Braid.artinWordEquiv w).toMonoidHom ∘ FreeGroup.of)
    rwa [show FreeGroup.lift ((Braid.artinWordEquiv w).toMonoidHom ∘ FreeGroup.of) =
      (Braid.artinWordEquiv w).toMonoidHom from FreeGroup.ext_hom _ _ fun i => by simp, hθ] at h
  have hCv : (C.submatrix E E * v).toRows₂ = ρ (Braid.initialProd (m + 1) (m + 1)) - 1 := by
    rw [submatrix_mul_equiv]
    ext a b
    have h := congrFun₂ (foxJacobian_mul_foxColumn ρ (e ∘ FreeGroup.of)) (Fin.last m, a) b
    refine h.trans ?_
    simp [foxColumn, e]
  have hX : (J.submatrix E E - 1).toBlocks₁₁ =
      jacobianMinor ρ (Braid.artinWordEquiv w).toMonoidHom := by
    ext a b
    simp [toBlocks₁₁, jacobianMinor, J, E, Matrix.one_apply]
  have hY : (J'.submatrix E E - 1).toBlocks₁₁ = jacobianMinor (ρ.comp e) (prefixAut w) := by
    ext a b
    simp [toBlocks₁₁, jacobianMinor, J', E, Matrix.one_apply]
  have hv₂ : v.toRows₂ = ρ (.of (Fin.last m)) - 1 := rfl
  have key := associated_det_mul_det_of_conj (J.submatrix E E - 1) (J'.submatrix E E - 1)
    (C.submatrix E E) v ?_ ?_ ?_ ?_ ?_ ?_
  · rwa [hX, hY, hCv, hv₂] at key
  · rw [Matrix.mul_sub, Matrix.sub_mul, submatrix_mul_equiv, submatrix_mul_equiv,
      autJacobian_prefixAut_mul w ρ hθ, Matrix.mul_one, Matrix.one_mul]
  · ext a ⟨i, c⟩
    simp [toBlocks₂₁, J', E, lastBlockEquiv, autJacobian_prefixAut_last, Fin.castSucc_ne_last]
  · ext a c
    simp [toBlocks₂₂, J', E, lastBlockEquiv, autJacobian_prefixAut_last, Matrix.one_apply, eq_comm]
  · ext ⟨k, a⟩ c
    simp [toBlocks₁₂, C, e, E, lastBlockEquiv, autJacobian, foxJacobian,
      fox_initialProd_eq_zero ρ (k.val + 1) (Fin.last m) k.isLt]
  · rw [det_submatrix_equiv_self]
    exact isUnit_det_autJacobian_prefixEquiv ρ
  · rw [Matrix.sub_mul, submatrix_mul_equiv, hJv, Matrix.one_mul, sub_self]

variable [StarRing R]

/-- The value of the form on the derivatives of `x_0 ⋯ x_{k-1}`. -/
theorem fox_initialProd_mul_squierForm (ρ : FreeGroup (Fin N) →* Matrix n n R) (hρ : IsUnitary ρ)
    (k : ℕ) (hk : k ≤ N) :
    fox ρ (Braid.initialProd N k) * squierForm ρ * (fox ρ (Braid.initialProd N k))ᴴ =
      1 - ρ (Braid.initialProd N k)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkN : k < N := hk
    set P := Braid.initialProd N k with hP
    set i₀ : Fin N := ⟨k, hkN⟩ with hi₀
    set F := fox ρ P
    set G : Matrix n (Fin N × n) R := generatorRow i₀
    have h₁ : G * squierForm ρ * Fᴴ = 0 := by
      ext a b
      simp only [G, generatorRow_mul, Matrix.mul_apply, Matrix.zero_apply, submatrix_apply, id_eq,
        conjTranspose_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      rcases lt_or_ge x.1 i₀ with h | h
      · rw [show squierForm ρ (i₀, a) x = squierBlock ρ i₀ x.1 a x.2 from rfl, squierBlock_gt ρ h,
          Matrix.zero_apply, zero_mul]
      · rw [show F b x = 0 from fox_initialProd_eq_zero ρ k x.1 h b x.2, star_zero, mul_zero]
    have h₂ : G * squierForm ρ * Gᴴ = 1 - ρ (.of i₀)⁻¹ := by
      rw [← squierBlock_self]
      ext a b
      simp only [G, generatorRow_mul, Matrix.mul_apply, submatrix_apply, id_eq,
        conjTranspose_apply, generatorRow_apply, apply_ite (star : R → R), star_one, star_zero,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rfl
    have h₃ : F * squierForm ρ * Gᴴ = (ρ P - 1) * (ρ (.of i₀)⁻¹ - 1) := by
      have hs : ∀ i, foxBlock ρ P i * squierBlock ρ i i₀ =
          foxBlock ρ P i * (ρ (.of i) - 1) * (ρ (.of i₀)⁻¹ - 1) := fun i => by
        rcases lt_or_ge i i₀ with h | h
        · rw [squierBlock_lt ρ h]
          noncomm_ring
        · have h0 : foxBlock ρ P i = 0 := Matrix.ext fun a c => fox_initialProd_eq_zero ρ k i h a c
          simp [h0]
      rw [← sum_foxBlock_mul ρ P, Finset.sum_mul, ← Finset.sum_congr rfl fun i _ => hs i]
      ext a b
      simp only [G, Matrix.mul_apply, Matrix.sum_apply, conjTranspose_apply, generatorRow_apply,
        apply_ite (star : R → R), star_one, star_zero, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [Fintype.sum_prod_type]
      rfl
    have hf : fox ρ (Braid.initialProd N (k + 1)) = F + ρ P * G := by
      rw [Braid.initialProd_succ_of_lt hkN, fox_mul, fox_of]
    have hih : F * squierForm ρ * Fᴴ = 1 - ρ P⁻¹ := ih hkN.le
    rw [hf, conjTranspose_add, conjTranspose_mul, hρ, Braid.initialProd_succ_of_lt hkN,
      _root_.mul_inv_rev, _root_.map_mul]
    calc (F + ρ P * G) * squierForm ρ * (Fᴴ + Gᴴ * ρ P⁻¹)
        = F * squierForm ρ * Fᴴ + F * squierForm ρ * Gᴴ * ρ P⁻¹ +
            ρ P * (G * squierForm ρ * Fᴴ) + ρ P * (G * squierForm ρ * Gᴴ) * ρ P⁻¹ := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
          abel
      _ = _ := by
          rw [h₁, h₂, h₃, hih]
          simp only [← hP, ← hi₀, Matrix.mul_zero, add_zero, Matrix.mul_sub, Matrix.sub_mul,
            Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
          abel

theorem det_one_sub_inv_ne_zero {G : Type*} [Group G]
    {ρ : G →* Matrix n n R} (hρ : IsUnitary ρ) {g : G} (h : (1 - ρ g).det ≠ 0) :
    (1 - ρ g⁻¹).det ≠ 0 := by
  rwa [← hρ g, ← conjTranspose_one, ← conjTranspose_sub, det_conjTranspose, star_ne_zero]

omit [StarRing R] in
theorem det_squierForm (ρ : FreeGroup (Fin N) →* Matrix n n R) :
    (squierForm ρ).det = ∏ i, (1 - ρ (.of i)⁻¹).det := by
  have h : (squierForm ρ).BlockTriangular Prod.fst := fun p q hpq => by
    change squierBlock ρ p.1 q.1 p.2 q.2 = 0
    rw [squierBlock_gt ρ hpq, Matrix.zero_apply]
  rw [h.det_fintype]
  refine Finset.prod_congr rfl fun i _ => ?_
  let E : n ≃ {p : Fin N × n // p.1 = i} :=
    ⟨fun a => ⟨(i, a), rfl⟩, fun p => p.1.2, fun _ => rfl, fun p => Subtype.ext (by
      obtain ⟨⟨j, a⟩, rfl⟩ := p; rfl)⟩
  rw [← det_submatrix_equiv_self E, ← squierBlock_self]
  rfl

/-- The minor in the basis `g` is symmetric. -/
theorem associated_star_det_jacobianMinor [IsDomain R]
    (ρ : FreeGroup (Fin (m + 1)) →* Matrix n n R) (hρ : IsUnitary ρ)
    (hθ : ρ.comp (Braid.artinWordEquiv w).toMonoidHom = ρ)
    (hx : ∀ i, (1 - ρ (.of i)).det ≠ 0)
    (hg : (1 - ρ (Braid.initialProd (m + 1) (m + 1))).det ≠ 0) :
    Associated
      (star (jacobianMinor (ρ.comp (prefixEquiv (m + 1)).toMonoidHom) (prefixAut w)).det)
      (jacobianMinor (ρ.comp (prefixEquiv (m + 1)).toMonoidHom) (prefixAut w)).det := by
  set e := (prefixEquiv (m + 1)).toMonoidHom
  set θ := (Braid.artinWordEquiv w).toMonoidHom
  set C := autJacobian ρ e
  set J' := autJacobian (ρ.comp e) (prefixAut w)
  set W := C * squierForm ρ * Cᴴ
  set E := lastBlockEquiv (m := m) (n := n)
  have hC : IsUnit C.det := isUnit_det_autJacobian_prefixEquiv ρ
  have hJC : J' * C = C * autJacobian ρ θ := autJacobian_prefixAut_mul w ρ hθ
  have hinv : J' * W * J'ᴴ = W := by
    calc J' * W * J'ᴴ = J' * C * squierForm ρ * (J' * C)ᴴ := by
          simp only [W, conjTranspose_mul, Matrix.mul_assoc]
      _ = C * (autJacobian ρ θ * squierForm ρ * (autJacobian ρ θ)ᴴ) * Cᴴ := by
          simp only [hJC, conjTranspose_mul, Matrix.mul_assoc]
      _ = W := by rw [autJacobian_mul_squierForm w ρ hρ, hθ]
  refine associated_star_det_sub_one (J'.submatrix E E) (W.submatrix E E) ?_ ?_ ?_ ?_ ?_
  · ext a ⟨i, c⟩
    simp [toBlocks₂₁, J', E, lastBlockEquiv, autJacobian_prefixAut_last, Fin.castSucc_ne_last]
  · ext a c
    simp [toBlocks₂₂, J', E, lastBlockEquiv, autJacobian_prefixAut_last, Matrix.one_apply, eq_comm]
  · rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, hinv]
  · rw [det_submatrix_equiv_self]
    simp only [W, det_mul, det_conjTranspose, det_squierForm]
    exact mul_ne_zero (mul_ne_zero hC.ne_zero
      (Finset.prod_ne_zero_iff.2 fun i _ => det_one_sub_inv_ne_zero hρ (hx i))) hC.star.ne_zero
  · have hrow : ∀ a q, C (Fin.last m, a) q =
        fox ρ (Braid.initialProd (m + 1) (m + 1)) a q := fun a q => by
      simp [C, e, autJacobian, foxJacobian]
    have hblock : (W.submatrix E E).toBlocks₂₂ =
        fox ρ (Braid.initialProd (m + 1) (m + 1)) * squierForm ρ *
          (fox ρ (Braid.initialProd (m + 1) (m + 1)))ᴴ := by
      ext a c
      change (C * squierForm ρ * Cᴴ) (Fin.last m, a) (Fin.last m, c) = _
      simp only [Matrix.mul_apply, conjTranspose_apply, hrow]
    rw [hblock, fox_initialProd_mul_squierForm ρ hρ _ le_rfl]
    exact det_one_sub_inv_ne_zero hρ hg

theorem associated_star_det_apply_sub_one {G : Type*} [Group G] {ρ : G →* Matrix n n R}
    (hρ : IsUnitary ρ) (g : G) : Associated (star (ρ g - 1).det) (ρ g - 1).det := by
  have hu : IsUnit (ρ g⁻¹).det :=
    isUnit_det_of_left_inverse (B := ρ g) (by rw [← map_mul, mul_inv_cancel, map_one])
  have h : star (ρ g - 1).det = (-1) ^ Fintype.card n * ((ρ g⁻¹).det * (ρ g - 1).det) := by
    rw [← det_conjTranspose, ← det_mul, ← det_neg, conjTranspose_sub, hρ, conjTranspose_one,
      Matrix.mul_sub, ← map_mul, inv_mul_cancel, map_one, Matrix.mul_one, neg_sub]
  rw [h]
  exact (associated_unit_mul_left _ _ ((isUnit_one.neg).pow _)).trans
    (associated_unit_mul_left _ _ hu)

/-- **The symmetry of the Fox determinant of a closed braid.** -/
theorem associated_star_det_artinRelator [IsDomain R]
    (ρ : FreeGroup (Fin (m + 1)) →* Matrix n n R) (hρ : IsUnitary ρ)
    (hθ : ρ.comp (Braid.artinWordEquiv w).toMonoidHom = ρ)
    (hx : ∀ i, (1 - ρ (.of i)).det ≠ 0)
    (hg : (1 - ρ (Braid.initialProd (m + 1) (m + 1))).det ≠ 0) :
    let μ := ((foxJacobian ρ fun k : Fin m => Braid.artinRelator w k.castSucc).submatrix id
      (Prod.map Fin.castSucc id)).det
    Associated (star μ) μ := by
  intro μ
  have hμ : Associated μ (jacobianMinor ρ (Braid.artinWordEquiv w).toMonoidHom).det :=
    associated_det_foxJacobian_inv_mul ρ (Braid.artinWordEquiv w).toMonoidHom
  have hstar : ∀ {a b : R}, Associated a b → Associated (star a) (star b) := fun h =>
    h.map (starRingEnd R)
  have key : ∀ {a b c d : R}, Associated (a * b) (c * d) → Associated (star b) b →
      Associated (star c) c → Associated (star d) d → b ≠ 0 → Associated (star a) a := by
    intro a b c d h hb hc hd hb0
    have h₁ : Associated (star a * star b) (star c * star d) := by
      simpa only [star_mul'] using hstar h
    exact Associated.of_mul_right ((h₁.trans (hc.mul_mul hd)).trans h.symm) hb
      (star_ne_zero.2 hb0)
  refine ((hstar hμ).trans (key (associated_det_minor_mul w ρ hθ)
    (associated_star_det_apply_sub_one hρ _) (associated_star_det_jacobianMinor w ρ hρ hθ hx hg)
    (associated_star_det_apply_sub_one hρ _) ?_)).trans hμ.symm
  rw [← neg_sub, det_neg]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hg

omit [StarRing R]

/-- **The symmetry at monomial matrices.**  For a group generated by the generators of a braid,
on which the braid acts trivially, with all their classes equal to the same unit. -/
theorem associated_invert_det_artinRelator {π G : Type} [Group π] [Group G] [Fintype G]
    [DecidableEq G] (φ : π →* Multiplicative ℤ) (α : π →* G) {m : ℕ}
    (w : List (Fin m × Bool)) (q : FreeGroup (Fin (m + 1)) →* π) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hrel : ∀ k, q (Braid.artinRelator (n := m + 1) w k) = 1)
    (hval : ∀ i, φ (q (.of i)) = Multiplicative.ofAdd ε) :
    let μ := ((foxJacobian ((regularMatrix φ α).comp q)
      fun k : Fin m => Braid.artinRelator (n := m + 1) w k.castSucc).submatrix id
      (Prod.map Fin.castSucc id)).det
    Associated (invert μ) μ := by
  let _ : StarRing ℤ[T;T⁻¹] :=
    { star := invert
      star_involutive := fun x => invert.symm_apply_apply x
      star_mul := fun x y => by rw [map_mul, mul_comm]
      star_add := map_add invert }
  have hρ : IsUnitary ((regularMatrix φ α).comp q) := fun g => by
    change (((regularMatrix φ α) (q g)).map invert)ᵀ = _
    rw [MonoidHom.comp_apply, map_inv]
    refine (left_inv_eq_right_inv (a := regularMatrix φ α (q g)) ?_ ?_).symm
    · rw [← map_mul, inv_mul_cancel, map_one]
    · rw [← Matrix.transpose_transpose (regularMatrix φ α (q g)), ← Matrix.transpose_mul,
        Matrix.transpose_transpose, map_invert_mul_transpose, Matrix.transpose_one]
  have hθ : q.comp (Braid.artinWordEquiv (n := m + 1) w).toMonoidHom = q :=
    FreeGroup.ext_hom _ _ fun k => by
      have h := hrel k
      rw [Braid.artinRelator, map_mul, map_inv, inv_mul_eq_one] at h
      exact h.symm
  have hprod : ∀ k ≤ m + 1,
      (φ (q (Braid.initialProd (m + 1) k))).toAdd = k * ε := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      rw [Braid.initialProd_succ_of_lt hk, map_mul, map_mul, toAdd_mul, ih (by omega), hval,
        toAdd_ofAdd]
      push_cast
      ring
  have hε0 : ε ≠ 0 := by omega
  have hne : ∀ g, (φ (q g)).toAdd ≠ 0 →
      (1 - ((regularMatrix φ α).comp q) g).det ≠ 0 := fun g hg => by
    rw [← neg_sub, det_neg]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      (det_regularMatrix_sub_one_ne_zero φ α fun h => hg (by rw [h, toAdd_one]))
  refine associated_star_det_artinRelator w _ hρ (by rw [MonoidHom.comp_assoc, hθ])
    (fun i => hne _ (by rwa [hval, toAdd_ofAdd])) (hne _ ?_)
  rw [hprod _ le_rfl]
  exact mul_ne_zero (by omega) hε0

end TwistedAlexanderB.Detection

end
