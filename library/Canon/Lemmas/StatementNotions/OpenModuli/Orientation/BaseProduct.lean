/-
The product of determinant lines in terms of bases of the cohomology.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Bases

/-!
# Products in determinant lines in terms of bases

A short exact sequence of two-term complexes gives a long exact sequence of cohomology groups.  At
bases adapted to the long exact sequence, the product of two elements of determinant lines is the
product of their values, up to a sign that depends on the numbers of elements of the bases.

## Main statements

* `StatementNotions.OpenModuli.IsProduct.apply_basisApprox`
-/

open DetCohomology Module LinearMap Matrix

namespace StatementNotions.OpenModuli

universe u v

variable {R : Type u} [CommRing R]

/-- The matrix that sends the last `r` of `q + r` basis vectors to the first `r` of `r + s`. -/
def cornerMatrix (R : Type u) [CommRing R] (q r s : ℕ) : Matrix (Fin (r + s)) (Fin (q + r)) R :=
  of fun i j => if j.1 = q + i.1 then 1 else 0

theorem extension_cornerMatrix (p q r s t : ℕ) :
    (fromBlocks (0 : Matrix (Fin (r + s)) (Fin p) R) (cornerMatrix R q r s) 0
      (0 : Matrix (Fin t) (Fin (q + r)) R)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
        of fun i j => if j.1 = p + q + i.1 then 1 else 0 := by
  ext i j
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      have : ¬ j.1 = p + q + i.1 := by omega
      simp [this]
    | right j =>
      have : p + j.1 = p + q + i.1 ↔ j.1 = q + i.1 := by omega
      simp [cornerMatrix, this]
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      have : ¬ j.1 = p + q + (r + s + i.1) := by omega
      simp [this]
    | right j =>
      have : ¬ p + j.1 = p + q + (r + s + i.1) := by omega
      simp [this]

theorem insert_section (p q r s t : ℕ) :
    (of fun (i : Fin (r + s + t)) (j : Fin (s + t)) => if i.1 = r + j.1 then (1 : R) else 0) *
        (of fun (i : Fin (s + t)) (j : Fin (r + s + t)) => if j.1 = r + i.1 then (1 : R) else 0) -
      (of fun (i : Fin (r + s + t)) (j : Fin (p + (q + r))) =>
          if j.1 = p + q + i.1 then (1 : R) else 0) *
        (of fun (i : Fin (p + (q + r))) (j : Fin (r + s + t)) =>
          if i.1 = p + q + j.1 then (-1 : R) else 0) = 1 := by
  ext i j
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [of_apply]
  by_cases hi : i.1 < r
  · rw [Finset.sum_eq_zero fun k _ => by rw [if_neg (by omega), zero_mul], zero_sub,
      Finset.sum_eq_single (⟨p + q + i.1, by omega⟩ : Fin (p + (q + r)))
        (fun k _ hk => by rw [if_neg fun h => hk (Fin.ext h), zero_mul])
        fun h => (h (Finset.mem_univ _)).elim, if_pos rfl, one_mul, Matrix.one_apply]
    by_cases hij : i = j
    · rw [if_pos hij, if_pos (congrArg (p + q + Fin.val ·) hij), neg_neg]
    · rw [if_neg hij, if_neg (fun h => hij (Fin.ext (by simpa using h))), neg_zero]
  · rw [Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin (p + (q + r)))) ) fun k _ => by
        rw [if_neg (by omega), zero_mul], sub_zero,
      Finset.sum_eq_single (⟨i.1 - r, by omega⟩ : Fin (s + t))
        (fun k _ hk => by rw [if_neg fun h => hk (Fin.ext (by simp only; omega)), zero_mul])
        fun h => (h (Finset.mem_univ _)).elim, if_pos (by simp only; omega), one_mul,
      Matrix.one_apply]
    exact if_congr (by rw [Fin.ext_iff]; simp only; omega) rfl rfl

/-- The inclusion of the complex with zero differential in the extension along a corner matrix. -/
def insertCorner (p q r s t : ℕ) : TwoTerm.Hom (⟨p + q, s + t, 0⟩ : TwoTerm R)
    (TwoTerm.extension ⟨p, r + s, 0⟩ ⟨q + r, t, 0⟩ (cornerMatrix R q r s)) where
  f₀ := of fun i j => if i.1 = j.1 then 1 else 0
  f₁ := of fun i j => if i.1 = r + j.1 then 1 else 0
  comm := by
    rw [Matrix.mul_zero]
    ext i j
    rw [show (TwoTerm.extension ⟨p, r + s, 0⟩ ⟨q + r, t, 0⟩ (cornerMatrix R q r s)).d = _ from
      extension_cornerMatrix p q r s t, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hj : j.1 < p + q := j.2
    simp only [of_apply]
    by_cases hk : k.1 = j.1
    · rw [if_neg (by omega), zero_mul]
    · rw [if_neg hk, mul_zero]

theorem splitVec_insertCorner₀_left (p q r s t : ℕ) (i : Fin p) :
    splitVec R p (q + r) ((insertCorner p q r s t).f₀ *ᵥ Pi.single (Fin.castAdd q i) 1) =
      (Pi.single i 1, 0) := by
  ext j <;> simp [splitVec, insertCorner, Pi.single_apply, Fin.ext_iff]
  omega

theorem splitVec_insertCorner₀_right (p q r s t : ℕ) (i : Fin q) :
    splitVec R p (q + r) ((insertCorner p q r s t).f₀ *ᵥ Pi.single (Fin.natAdd p i) 1) =
      (0, Pi.single (Fin.castAdd r i) 1) := by
  ext j <;> simp [splitVec, insertCorner, Pi.single_apply, Fin.ext_iff]
  omega

theorem splitVec_insertCorner₁_left (p q r s t : ℕ) (i : Fin s) :
    splitVec R (r + s) t ((insertCorner p q r s t).f₁ *ᵥ Pi.single (Fin.castAdd t i) 1) =
      (Pi.single (Fin.natAdd r i) 1, 0) := by
  ext j <;> simp [splitVec, insertCorner, Pi.single_apply, Fin.ext_iff]
  omega

theorem splitVec_insertCorner₁_right (p q r s t : ℕ) (i : Fin t) :
    splitVec R (r + s) t ((insertCorner p q r s t).f₁ *ᵥ Pi.single (Fin.natAdd s i) 1) =
      (0, Pi.single i 1) := by
  ext j
  · simp [splitVec, insertCorner]
    omega
  · simp [splitVec, insertCorner, Pi.single_apply, ← Fin.ext_iff, add_assoc]

theorem det_insertCorner (p q r s t : ℕ) :
    (insertCorner (R := R) p q r s t).det = (-1) ^ (r * (s + t + 1)) := by
  have hN : p + (q + r) + (s + t) = p + q + (r + s + t) := by omega
  let g : Fin (p + q + (r + s + t)) → R := fun i => if p + q ≤ i.1 ∧ i.1 < p + q + r then -1 else 1
  have hg : ∀ i, g i * g i = 1 := fun i => by
    by_cases hi : p + q ≤ i.1 ∧ i.1 < p + q + r <;> simp [g, hi]
  let e₁ : Fin (p + (q + r)) ⊕ Fin (s + t) ≃ Fin (p + q + (r + s + t)) := numbering₂ hN
  let e₂ : Fin (p + q) ⊕ Fin (r + s + t) ≃ Fin (p + q + (r + s + t)) := numbering₂ rfl
  have v₁ : ∀ i, (e₁ (.inl i)).1 = i.1 := fun i => rfl
  have v₂ : ∀ i, (e₁ (.inr i)).1 = p + (q + r) + i.1 := fun i => rfl
  have v₃ : ∀ i, (e₂ (.inl i)).1 = i.1 := fun i => rfl
  have v₄ : ∀ i, (e₂ (.inr i)).1 = p + q + i.1 := fun i => rfl
  let u : Matrix (Fin (p + (q + r))) (Fin (r + s + t)) R :=
    of fun i j => if i.1 = p + q + j.1 then -1 else 0
  let v : Matrix (Fin (s + t)) (Fin (r + s + t)) R :=
    of fun i j => if j.1 = r + i.1 then 1 else 0
  have hM : fromBlocks (of fun i j => if i.1 = j.1 then 1 else 0) u 0 v =
      (diagonal g).submatrix e₁ e₂ := by
    ext i j
    rw [submatrix_apply, diagonal_apply]
    simp only [Fin.ext_iff]
    rcases i with i | i <;> rcases j with j | j
    · rw [v₁, v₃, fromBlocks_apply₁₁, of_apply]
      refine if_ctx_congr Iff.rfl (fun h => ?_) fun _ => rfl
      exact (if_neg (by rw [v₁]; omega)).symm
    · rw [v₁, v₄, fromBlocks_apply₁₂]
      refine if_ctx_congr Iff.rfl (fun h => ?_) fun _ => rfl
      exact (if_pos (by rw [v₁]; omega)).symm
    · rw [v₂, v₃, fromBlocks_apply₂₁, if_neg (by omega)]
      rfl
    · rw [v₂, v₄, fromBlocks_apply₂₂]
      refine if_ctx_congr (by omega) (fun h => ?_) fun _ => rfl
      exact (if_neg (by rw [v₂]; omega)).symm
  have hb : (insertCorner (R := R) p q r s t).block u v = (diagonal g).submatrix e₁ e₂ := hM
  let σ : TwoTerm.Hom.Splitting (insertCorner (R := R) p q r s t) :=
    { u := u
      v := v
      inv := (diagonal g).submatrix e₂ e₁
      section_eq := by
        rw [show (TwoTerm.extension ⟨p, r + s, 0⟩ ⟨q + r, t, 0⟩ (cornerMatrix R q r s)).d = _ from
          extension_cornerMatrix p q r s t]
        exact insert_section p q r s t
      block_mul_inv := by
        rw [hb, submatrix_mul_equiv, diagonal_mul_diagonal]
        simp [hg]
      inv_mul_block := by
        rw [hb, submatrix_mul_equiv, diagonal_mul_diagonal]
        simp [hg] }
  rw [TwoTerm.Hom.det_eq σ, TwoTerm.Hom.blockDet, dif_pos hN]
  have : numberedDet (numbering₂ hN) (numbering₂ rfl)
      ((insertCorner (R := R) p q r s t).block σ.u σ.v) = (-1) ^ r := by
    change (((insertCorner (R := R) p q r s t).block u v).submatrix e₁.symm e₂.symm).det = _
    rw [hb, submatrix_submatrix, Equiv.self_comp_symm, Equiv.self_comp_symm, submatrix_id_id,
      det_diagonal, Fin.prod_univ_add, Fin.prod_univ_add (a := r + s), Fin.prod_univ_add (a := r)]
    have a₁ : ∀ i : Fin (p + q), g (Fin.castAdd (r + s + t) i) = 1 := fun i =>
      if_neg (by simp only [Fin.val_castAdd]; omega)
    have a₂ : ∀ i : Fin r, g (Fin.natAdd (p + q) (Fin.castAdd t (Fin.castAdd s i))) = -1 := fun i =>
      if_pos (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)
    have a₃ : ∀ i : Fin s, g (Fin.natAdd (p + q) (Fin.castAdd t (Fin.natAdd r i))) = 1 := fun i =>
      if_neg (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)
    have a₄ : ∀ i : Fin t, g (Fin.natAdd (p + q) (Fin.natAdd (r + s) i)) = 1 := fun i =>
      if_neg (by simp only [Fin.val_natAdd]; omega)
    simp only [a₁, a₂, a₃, a₄, Finset.prod_const_one, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, one_mul, mul_one]
  rw [this, TwoTerm.Hom.sign, ← pow_add,
    show (s + t) * (r + s + t + 1) + r = r * (s + t + 1) + (s + t) * (s + t + 1) by ring, pow_add,
    (Nat.even_mul_succ_self (s + t)).neg_one_pow, mul_one]

variable {M₀ M₁ N₀ N₁ P₀ P₁ : Type v} [AddCommGroup M₀] [AddCommGroup M₁] [AddCommGroup N₀]
  [AddCommGroup N₁] [AddCommGroup P₀] [AddCommGroup P₁] [Module R M₀] [Module R M₁]
  [Module R N₀] [Module R N₁] [Module R P₀] [Module R P₁]
  {d' : N₀ →ₗ[R] N₁} {d : M₀ →ₗ[R] M₁} {d'' : P₀ →ₗ[R] P₁} {α : Square d' d} {β : Square d d''}
  {ω' : detLine d'} {ω'' : detLine d''} {ω : detLine d} {p q r s t : ℕ}

/-- The value of a product at bases adapted to the long exact sequence of cohomology groups. -/
theorem IsProduct.apply_basisApprox (hω : IsProduct α β ω' ω'' ω) (h : IsShortExact α β)
    {a : Basis (Fin p) R (ker d')} {b : Basis (Fin (q + r)) R (ker d'')}
    {c : Basis (Fin (p + q)) R (ker d)} {m : Fin r → M₀} {v' : Fin (r + s) → N₁} {v'' : Fin t → P₁}
    {v : Fin (s + t) → M₁} (h' : (basisApprox a v').IsQuis) (h'' : (basisApprox b v'').IsQuis)
    (hv : (basisApprox c v).IsQuis) (ha : ∀ i, (c (Fin.castAdd q i) : M₀) = α.φ₀ (a i))
    (hb : ∀ i, β.φ₀ (c (Fin.natAdd p i)) = b (Fin.castAdd r i))
    (hm : ∀ i, β.φ₀ (m i) = b (Fin.natAdd q i))
    (hd : ∀ i, d (m i) = α.φ₁ (v' (Fin.castAdd s i)))
    (hα : ∀ i, v (Fin.castAdd t i) = α.φ₁ (v' (Fin.natAdd r i)))
    (hβ : ∀ i, β.φ₁ (v (Fin.natAdd s i)) = v'' i) :
    ω.1 ⟨basisApprox c v, hv⟩ =
      (-1) ^ (q * (r + s) + s * t) *
        (ω'.1 ⟨basisApprox a v', h'⟩ * ω''.1 ⟨basisApprox b v'', h''⟩) := by
  have k₀ : β.φ₀.comp (ofColumns (R := R) (Fin.append (fun i => (c (Fin.natAdd p i) : M₀)) m)) =
      (basisApprox b v'').ψ₀ := ext_single fun i => by
    induction i using Fin.addCases with
    | left i => simp [ofColumns_single, hb]
    | right i => simp [ofColumns_single, hm]
  have k₁ : β.φ₁.comp (ofColumns (R := R) fun i => v (Fin.natAdd s i)) = (basisApprox b v'').ψ₁ :=
    ext_single fun i => by simp [ofColumns_single, hβ]
  have k₂ : d.comp (ofColumns (R := R) (Fin.append (fun i => (c (Fin.natAdd p i) : M₀)) m)) =
      (α.φ₁.comp (ofColumns v')).comp (cornerMatrix R q r s).mulVecLin := ext_single fun i => by
    induction i using Fin.addCases with
    | left i =>
      have h₀ : (cornerMatrix R q r s).mulVecLin (Pi.single (Fin.castAdd r i) 1) = 0 := by
        ext j
        simp only [mulVecLin_apply, mulVec_single_one, col_apply, cornerMatrix, of_apply]
        exact if_neg (by simp only [Fin.val_castAdd]; omega)
      rw [LinearMap.comp_apply, LinearMap.comp_apply, h₀, map_zero, ofColumns_single,
        Fin.append_left]
      exact (c (Fin.natAdd p i)).2
    | right i =>
      have h₀ : (cornerMatrix R q r s).mulVecLin (Pi.single (Fin.natAdd q i) 1) =
          Pi.single (Fin.castAdd s i) 1 := by
        ext j
        simp only [mulVecLin_apply, mulVec_single_one, col_apply, cornerMatrix, of_apply,
          Pi.single_apply, Fin.ext_iff]
        exact if_congr (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega) rfl rfl
      rw [LinearMap.comp_apply, LinearMap.comp_apply, h₀, ofColumns_single, Fin.append_right, hd,
        LinearMap.comp_apply, ofColumns_single]
  let A : Adapted α β (basisApprox a v') (basisApprox b v'') :=
    { e := cornerMatrix R q r s
      g₀ := ofColumns (Fin.append (fun i => (c (Fin.natAdd p i) : M₀)) m)
      g₁ := ofColumns fun i => v (Fin.natAdd s i)
      proj₀ := LinearMap.congr_fun k₀
      proj₁ := LinearMap.congr_fun k₁
      comm' := fun x => by
        rw [zero_mulVec, map_zero, add_zero]
        exact LinearMap.congr_fun k₂ x }
  have hA := A.isQuis h h' h''
  have e₀ : ∀ x, A.approx.ψ₀ x = α.φ₀ ((basisApprox a v').ψ₀ (splitVec R p (q + r) x).1) +
      A.g₀ (splitVec R p (q + r) x).2 := fun _ => rfl
  have e₁ : ∀ x, A.approx.ψ₁ x = α.φ₁ ((basisApprox a v').ψ₁ (splitVec R (r + s) t x).1) +
      A.g₁ (splitVec R (r + s) t x).2 := fun _ => rfl
  have hf₀ : A.approx.ψ₀.comp (insertCorner p q r s t).f₀.mulVecLin = (basisApprox c v).ψ₀ :=
    ext_single fun i => by
      rw [LinearMap.comp_apply, e₀, mulVecLin_apply]
      induction i using Fin.addCases with
      | left i =>
        rw [splitVec_insertCorner₀_left]
        simp [ha]
      | right i =>
        rw [splitVec_insertCorner₀_right]
        simp [A, ofColumns_single]
  have hf₁ : A.approx.ψ₁.comp (insertCorner p q r s t).f₁.mulVecLin = (basisApprox c v).ψ₁ :=
    ext_single fun i => by
      rw [LinearMap.comp_apply, e₁, mulVecLin_apply]
      induction i using Fin.addCases with
      | left i =>
        rw [splitVec_insertCorner₁_left]
        simp [ofColumns_single, hα]
      | right i =>
        rw [splitVec_insertCorner₁_right]
        simp [A, ofColumns_single]
  have key := ω.2 ⟨_, hv⟩ ⟨_, hA⟩ (insertCorner p q r s t) 0
    ⟨fun x => (LinearMap.congr_fun hf₀ x).trans (add_zero _).symm,
      fun y => (LinearMap.congr_fun hf₁ y).trans (by rw [LinearMap.zero_apply, map_zero, add_zero])⟩
  rw [det_insertCorner, hω ⟨_, h'⟩ ⟨_, h''⟩ A hA, TwoTerm.Hom.extSign] at key
  have h₁ : (-1 : R) ^ (r * (s + t + 1)) * (-1) ^ (r * (s + t + 1)) = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  have h₂ : (-1 : R) ^ (r * (s + t + 1)) * (-1) ^ ((r + s) * (q + r + t)) =
      (-1) ^ (q * (r + s) + s * t) := by
    rw [← pow_add, show r * (s + t + 1) + (r + s) * (q + r + t) =
      q * (r + s) + s * t + r * (r + 1) + 2 * (r * (s + t)) by ring, pow_add, pow_add,
      (Nat.even_mul_succ_self r).neg_one_pow, (even_two_mul _).neg_one_pow, mul_one, mul_one]
  calc
    _ = (-1) ^ (r * (s + t + 1)) * ((-1) ^ (r * (s + t + 1)) * ω.1 ⟨basisApprox c v, hv⟩) := by
      rw [← mul_assoc, h₁, one_mul]
    _ = _ := by rw [← key, ← mul_assoc, h₂]

end StatementNotions.OpenModuli
