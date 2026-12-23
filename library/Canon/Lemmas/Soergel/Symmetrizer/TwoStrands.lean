import Canon.Lemmas.Soergel.ThetaCone
import Canon.Lemmas.Soergel.BfunContraction

/-!
# The bimodule of a crossing kills the symmetrizer on its two strands

The symmetrizer on the two strands of the `i`-th crossing is the mapping cone
`Soergel.psiZeroCone` of the chain map `ψ₀ : F_i⁻¹(-2) → F_i`, a complex `R → B_i → B_i → R`.
This file names its four components (`Soergel.symSrcR`, `Soergel.symSrcB`, `Soergel.symTgtB`,
`Soergel.symTgtR`), writes its differential and its bigrading in them, and gives the contracting
homotopy `Soergel.symHtpy`: in the basis `1 ⊗ 1`, `x ⊗ 1` of `B_i` over the right factor, with
coefficient maps `κ₀`, `κ₁`, it sends `(r, b, b', r')` to `(-κ₁ b, 1 ⊗ κ₁ b', 1 ⊗ r', 0)`. This
homotopy is linear for the right action and for the left action of the polynomials that are
symmetric in the two variables of the crossing, so it induces a contraction of the tensor product
with `B_i`:

* `Soergel.contractible_soergel_tensor_psiZeroCone`: `B_i ⊗ (R → B_i → B_i → R)` is contractible.
-/

open TensorProduct

noncomputable section

namespace Soergel

open BimoduleComplex Crossing

section TwoStrands

variable (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))

/-- The map `g ↦ 1 ⊗ g` is linear for the multiplication by invariant polynomials in the left
factor. -/
theorem inclRight_invariant_mul {s : MvPolynomial (Fin n) k} (hs : s ∈ invariants k n i)
    (g : MvPolynomial (Fin n) k) :
    inclRight k n i (s * g) = (s ⊗ₜ[invariants k n i] 1) * inclRight k n i g := by
  rw [inclRight_apply, inclRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    tmul_invariant_mul k n i s hs, mul_one]

/-- The image of a polynomial `c` under the map `1 ↦ x_lo ⊗ 1 - 1 ⊗ x_hi`, in the basis `1 ⊗ 1`,
`x_lo ⊗ 1` over the right factor. -/
theorem unitMap_eq_inclRight (c : MvPolynomial (Fin n) k) :
    unitMap k n i c = (MvPolynomial.X (lo n i) ⊗ₜ[invariants k n i] 1) * inclRight k n i c -
      inclRight k n i (MvPolynomial.X (hi n i) * c) := by
  rw [unitMap_apply, tmul_one_mul_unitElement, unitElement, mul_sub, inclRight_apply,
    inclRight_apply, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, one_mul, mul_one, one_mul,
    mul_comm c]

/-- Every element of `R ⊗ R` over the invariants in the basis `1 ⊗ 1`, `x_lo ⊗ 1` over the right
factor. -/
theorem eq_inclRight_kappaZero_add
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    t = inclRight k n i (kappaZero k n i t) +
      (MvPolynomial.X (lo n i) ⊗ₜ[invariants k n i] 1) * inclRight k n i (kappaOne k n i t) := by
  rw [inclRight_apply, inclRight_apply]
  exact eq_one_tmul_kappaZero_add k n i t

/-- The component of an element of the symmetrizer in its first term `R`. -/
def symSrcR : (psiZeroCone k n i).carrier →ₗ[k] MvPolynomial (Fin n) k :=
  negFst k n i ∘ₗ (unshift (negativeEH k n i) 2 0).toLinearMap ∘ₗ mcone.fst

/-- The component of an element of the symmetrizer in its second term `B_i`. -/
def symSrcB : (psiZeroCone k n i).carrier →ₗ[k]
    MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k :=
  negSnd k n i ∘ₗ (unshift (negativeEH k n i) 2 0).toLinearMap ∘ₗ mcone.fst

/-- The component of an element of the symmetrizer in its third term `B_i`. -/
def symTgtB : (psiZeroCone k n i).carrier →ₗ[k]
    MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k :=
  posFst k n i ∘ₗ mcone.snd

/-- The component of an element of the symmetrizer in its last term `R`. -/
def symTgtR : (psiZeroCone k n i).carrier →ₗ[k] MvPolynomial (Fin n) k :=
  posSnd k n i ∘ₗ mcone.snd

/-- An element of the symmetrizer is determined by its four components. -/
theorem sym_ext {u v : (psiZeroCone k n i).carrier}
    (h1 : symSrcR k n i u = symSrcR k n i v) (h2 : symSrcB k n i u = symSrcB k n i v)
    (h3 : symTgtB k n i u = symTgtB k n i v) (h4 : symTgtR k n i u = symTgtR k n i v) : u = v :=
  mcone.ext ((unshift (negativeEH k n i) 2 0).injective (neg_ext k n i h1 h2))
    (pos_ext k n i h3 h4)

theorem symSrcR_xl (j : Fin n) (u : (psiZeroCone k n i).carrier) :
    symSrcR k n i ((psiZeroCone k n i).xl j u) = MvPolynomial.X j * symSrcR k n i u :=
  rfl

theorem symSrcB_xl (j : Fin n) (u : (psiZeroCone k n i).carrier) :
    symSrcB k n i ((psiZeroCone k n i).xl j u) =
      (MvPolynomial.X j ⊗ₜ[invariants k n i] 1) * symSrcB k n i u := rfl

theorem symTgtB_xl (j : Fin n) (u : (psiZeroCone k n i).carrier) :
    symTgtB k n i ((psiZeroCone k n i).xl j u) =
      (MvPolynomial.X j ⊗ₜ[invariants k n i] 1) * symTgtB k n i u := rfl

theorem symTgtR_xl (j : Fin n) (u : (psiZeroCone k n i).carrier) :
    symTgtR k n i ((psiZeroCone k n i).xl j u) = MvPolynomial.X j * symTgtR k n i u :=
  rfl

theorem symSrcR_xr (j : Fin n) (u : (psiZeroCone k n i).carrier) :
    symSrcR k n i ((psiZeroCone k n i).xr j u) = MvPolynomial.X j * symSrcR k n i u :=
  rfl

theorem symSrcB_xr (j : Fin n) (u : (psiZeroCone k n i).carrier) :
    symSrcB k n i ((psiZeroCone k n i).xr j u) =
      (1 ⊗ₜ[invariants k n i] MvPolynomial.X j) * symSrcB k n i u := rfl

theorem symTgtB_xr (j : Fin n) (u : (psiZeroCone k n i).carrier) :
    symTgtB k n i ((psiZeroCone k n i).xr j u) =
      (1 ⊗ₜ[invariants k n i] MvPolynomial.X j) * symTgtB k n i u := rfl

theorem symTgtR_xr (j : Fin n) (u : (psiZeroCone k n i).carrier) :
    symTgtR k n i ((psiZeroCone k n i).xr j u) = MvPolynomial.X j * symTgtR k n i u :=
  rfl

/-- The differential of the symmetrizer has no component in the first term. -/
theorem symSrcR_d (u : (psiZeroCone k n i).carrier) :
    symSrcR k n i ((psiZeroCone k n i).d u) = 0 := by
  change negFst k n i (unshift (negativeEH k n i) 2 0
    (mcone.fst ((mcone (psiZero k n i) _).d u))) = 0
  rw [mcone.fst_d, map_neg, unshift_d, map_neg, map_smul, negFst_d, smul_zero, neg_zero]

/-- The differential of the symmetrizer from the first term to the second. -/
theorem symSrcB_d (u : (psiZeroCone k n i).carrier) :
    symSrcB k n i ((psiZeroCone k n i).d u) = -unitMap k n i (symSrcR k n i u) := by
  change negSnd k n i (unshift (negativeEH k n i) 2 0
    (mcone.fst ((mcone (psiZero k n i) _).d u))) = _
  rw [mcone.fst_d, map_neg, unshift_d, map_neg, map_smul, negSnd_d, Int.negOnePow_zero,
    Units.val_one, Int.cast_one, one_smul]
  rfl

/-- The differential of the symmetrizer from the second term to the third. -/
theorem symTgtB_d (u : (psiZeroCone k n i).carrier) :
    symTgtB k n i ((psiZeroCone k n i).d u) =
      xi k n i (lo n i) * symSrcB k n i u := by
  change posFst k n i (mcone.snd ((mcone (psiZero k n i) _).d u)) = _
  rw [mcone.snd_d, map_add, posFst_d, add_zero, posFst_psiZero]
  rfl

/-- The differential of the symmetrizer from the third term to the last. -/
theorem symTgtR_d (u : (psiZeroCone k n i).carrier) :
    symTgtR k n i ((psiZeroCone k n i).d u) = mulMap k n i (symTgtB k n i u) := by
  change posSnd k n i (mcone.snd ((mcone (psiZero k n i) _).d u)) = _
  rw [mcone.snd_d, map_add, posSnd_d, posSnd_psiZero, zero_add]
  rfl

/-- The bigraded parts of the symmetrizer in terms of the four components: the terms `R`, `B_i`,
`B_i`, `R` sit in the homological degrees `-2`, `-1`, `0`, `1`. -/
theorem mem_psiZeroCone_piece_iff (p q : ℤ)
    (u : (psiZeroCone k n i).carrier) :
    u ∈ (psiZeroCone k n i).piece p q ↔
      symSrcR k n i u ∈ (if q = -2 then polyPiece k n (p - 3) else ⊥) ∧
        symSrcB k n i u ∈ (if q = -1 then soergelPiece k n i (p - 1) else ⊥) ∧
        symTgtB k n i u ∈ (if q = 0 then soergelPiece k n i (p + 1) else ⊥) ∧
        symTgtR k n i u ∈ (if q = 1 then polyPiece k n (p + 1) else ⊥) := by
  have e1 : q + 1 - 0 = -1 ↔ q = -2 := ⟨fun h => by omega, fun h => by omega⟩
  have e2 : q + 1 - 0 = 0 ↔ q = -1 := ⟨fun h => by omega, fun h => by omega⟩
  rw [mcone.mem_piece_iff, mem_shift_piece_iff, mem_negativeEH_piece_iff,
    mem_positiveEH_piece_iff]
  simp only [e1, e2, show p - 2 - 1 = p - 3 by ring, show p - 2 + 1 = p - 1 by ring]
  exact and_assoc

/-- The contracting homotopy of the symmetrizer as a complex of modules over the invariant
polynomials on the left and over all polynomials on the right: in the basis `1 ⊗ 1`, `x_lo ⊗ 1`
of `B_i` over the right factor, with coefficient maps `κ₀`, `κ₁`, it sends the four components
`(r, b, b', r')` to `(-κ₁ b, 1 ⊗ κ₁ b', 1 ⊗ r', 0)`. -/
def symHtpy : (psiZeroCone k n i).carrier →ₗ[k] (psiZeroCone k n i).carrier :=
  (mcone.inl : ((negativeEH k n i).shift 2 0).carrier →ₗ[k]
        (psiZeroCone k n i).carrier) ∘ₗ
      (unshift (negativeEH k n i) 2 0).symm.toLinearMap ∘ₗ
      (negInr k n i ∘ₗ inclRight k n i ∘ₗ kappaOne k n i ∘ₗ symTgtB k n i -
        negInl k n i ∘ₗ kappaOne k n i ∘ₗ symSrcB k n i) +
    (mcone.inr : (positiveEH k n i).carrier →ₗ[k] (psiZeroCone k n i).carrier) ∘ₗ
      posInl k n i ∘ₗ inclRight k n i ∘ₗ symTgtR k n i

theorem symSrcR_symHtpy (u : (psiZeroCone k n i).carrier) :
    symSrcR k n i (symHtpy k n i u) = -kappaOne k n i (symSrcB k n i u) := by
  simp only [symHtpy, symSrcR, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    map_add, map_sub, mcone.fst_inl, mcone.fst_inr, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, negFst_negInl, negFst_negInr, map_zero, zero_sub, add_zero]

theorem symSrcB_symHtpy (u : (psiZeroCone k n i).carrier) :
    symSrcB k n i (symHtpy k n i u) = inclRight k n i (kappaOne k n i (symTgtB k n i u)) := by
  simp only [symHtpy, symSrcB, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    map_add, map_sub, mcone.fst_inl, mcone.fst_inr, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, negSnd_negInl, negSnd_negInr, map_zero, sub_zero, add_zero]

theorem symTgtB_symHtpy (u : (psiZeroCone k n i).carrier) :
    symTgtB k n i (symHtpy k n i u) = inclRight k n i (symTgtR k n i u) := by
  simp only [symHtpy, symTgtB, LinearMap.add_apply, LinearMap.comp_apply, map_add,
    mcone.snd_inl, mcone.snd_inr, posFst_posInl, map_zero, zero_add]

theorem symTgtR_symHtpy (u : (psiZeroCone k n i).carrier) :
    symTgtR k n i (symHtpy k n i u) = 0 := by
  simp only [symHtpy, symTgtR, LinearMap.add_apply, LinearMap.comp_apply, map_add,
    mcone.snd_inl, mcone.snd_inr, posSnd_posInl, map_zero, zero_add]

/-- **The symmetrizer on two strands is killed by the bimodule of its crossing.** The tensor
product of `B_i` with the mapping cone of the chain map `q F(σ_i⁻¹) → F(σ_i)` is contractible. -/
theorem contractible_soergel_tensor_psiZeroCone :
    Contractible ((soergel k n i).tensor (psiZeroCone k n i)) := by
  have hlo := eps_left (k := k) (lo_ne_hi n i)
  have hhi := eps_right (k := k) (lo_ne_hi n i)
  refine contractible_soergel_tensor_of_symmetric_contraction i (symHtpy k n i)
    (fun a b u hu => ?_) (fun p u => ?_) (fun p hp hp' u => ?_) (fun u => ?_) (fun u => ?_)
    (fun u => ?_)
  · rw [mem_psiZeroCone_piece_iff] at hu ⊢
    obtain ⟨-, h2, h3, h4⟩ := hu
    rw [symSrcR_symHtpy, symSrcB_symHtpy, symTgtB_symHtpy, symTgtR_symHtpy]
    refine ⟨?_, ?_, ?_, zero_mem _⟩
    · by_cases hb : b = -1
      · subst hb
        rw [if_pos rfl] at h2
        rw [if_pos (by norm_num)]
        have h := kappaOne_mem k n i h2
        rw [show a - 1 - 2 = a - 3 by ring] at h
        exact neg_mem h
      · rw [if_neg hb, Submodule.mem_bot] at h2
        rw [h2, map_zero, neg_zero]
        exact zero_mem _
    · by_cases hb : b = 0
      · subst hb
        rw [if_pos rfl] at h3
        rw [if_pos (by norm_num)]
        have h := kappaOne_mem k n i h3
        rw [show a + 1 - 2 = a - 1 by ring] at h
        exact inclRight_mem k n i h
      · rw [if_neg hb, Submodule.mem_bot] at h3
        rw [h3, map_zero, map_zero]
        exact zero_mem _
    · by_cases hb : b = 1
      · subst hb
        rw [if_pos rfl] at h4
        rw [if_pos (by norm_num)]
        exact inclRight_mem k n i h4
      · rw [if_neg hb, Submodule.mem_bot] at h4
        rw [h4, map_zero]
        exact zero_mem _
  · refine sym_ext k n i ?_ ?_ ?_ ?_
    · rw [symSrcR_symHtpy, symSrcB_xr, symSrcR_xr, symSrcR_symHtpy, kappaOne_one_tmul_mul,
        mul_neg]
    · rw [symSrcB_symHtpy, symTgtB_xr, symSrcB_xr, symSrcB_symHtpy, kappaOne_one_tmul_mul,
        inclRight_X_mul]
    · rw [symTgtB_symHtpy, symTgtR_xr, symTgtB_xr, symTgtB_symHtpy, inclRight_X_mul]
    · rw [symTgtR_symHtpy, symTgtR_xr, symTgtR_symHtpy, mul_zero]
  · have hinv := X_mem_invariants k n i p hp hp'
    refine sym_ext k n i ?_ ?_ ?_ ?_
    · rw [symSrcR_symHtpy, symSrcB_xl, symSrcR_xl, symSrcR_symHtpy, kappaOne_X_tmul_one_mul,
        eps_of_ne hp hp', zero_smul, add_zero, mul_neg]
    · rw [symSrcB_symHtpy, symTgtB_xl, symSrcB_xl, symSrcB_symHtpy, kappaOne_X_tmul_one_mul,
        eps_of_ne hp hp', zero_smul, add_zero, inclRight_invariant_mul k n i hinv]
    · rw [symTgtB_symHtpy, symTgtR_xl, symTgtB_xl, symTgtB_symHtpy,
        inclRight_invariant_mul k n i hinv]
    · rw [symTgtR_symHtpy, symTgtR_xl, symTgtR_symHtpy, mul_zero]
  · have hinv := X_add_X_mem_invariants k n i
    refine sym_ext k n i ?_ ?_ ?_ ?_
    · simp only [map_add, symSrcR_symHtpy, symSrcB_xl, symSrcR_xl, kappaOne_X_tmul_one_mul, hlo,
        hhi, one_smul, neg_smul]
      ring
    · simp only [map_add, symSrcB_symHtpy, symTgtB_xl, symSrcB_xl]
      rw [← add_mul, ← TensorProduct.add_tmul, ← inclRight_invariant_mul k n i hinv, ← map_add]
      congr 1
      rw [kappaOne_X_tmul_one_mul, kappaOne_X_tmul_one_mul, hlo, hhi, one_smul, neg_smul,
        one_smul]
      ring
    · simp only [map_add, symTgtB_symHtpy, symTgtR_xl, symTgtB_xl]
      rw [← add_mul, ← TensorProduct.add_tmul, ← inclRight_invariant_mul k n i hinv, ← map_add,
        add_mul]
    · simp only [map_add, symTgtR_symHtpy, symTgtR_xl, mul_zero]
  · have hinv := X_mul_X_mem_invariants k n i
    have e : ∀ t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k,
        (MvPolynomial.X (lo n i) ⊗ₜ[invariants k n i] 1) *
          ((MvPolynomial.X (hi n i) ⊗ₜ[invariants k n i] 1) * t) =
        ((MvPolynomial.X (lo n i) * MvPolynomial.X (hi n i)) ⊗ₜ[invariants k n i] 1) * t :=
      fun t => by rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    refine sym_ext k n i ?_ ?_ ?_ ?_
    · rw [symSrcR_symHtpy, symSrcB_xl, symSrcB_xl, symSrcR_xl, symSrcR_xl, symSrcR_symHtpy, e,
        tmul_one_eq_one_tmul k n i _ hinv, kappaOne_one_tmul_mul]
      ring
    · rw [symSrcB_symHtpy, symTgtB_xl, symTgtB_xl, symSrcB_xl, symSrcB_xl, symSrcB_symHtpy, e,
        e, tmul_one_eq_one_tmul k n i _ hinv, kappaOne_one_tmul_mul,
        inclRight_invariant_mul k n i hinv, tmul_one_eq_one_tmul k n i _ hinv]
    · rw [symTgtB_symHtpy, symTgtR_xl, symTgtR_xl, symTgtB_xl, symTgtB_xl, symTgtB_symHtpy, e,
        ← mul_assoc, inclRight_invariant_mul k n i hinv]
    · rw [symTgtR_symHtpy, symTgtR_xl, symTgtR_xl, symTgtR_symHtpy, mul_zero, mul_zero]
  · refine sym_ext k n i ?_ ?_ ?_ ?_
    · rw [map_add, symSrcR_d, symSrcR_symHtpy, symSrcB_d, map_neg, neg_neg, kappaOne_unitMap,
        zero_add]
    · rw [map_add, symSrcB_d, symSrcR_symHtpy, symSrcB_symHtpy, symTgtB_d, kappaOne_xi_mul,
        map_neg, neg_neg, unitMap_eq_inclRight, map_add]
      conv_rhs => rw [eq_inclRight_kappaZero_add k n i (symSrcB k n i u)]
      abel
    · rw [map_add, symTgtB_d, symSrcB_symHtpy, symTgtB_symHtpy, symTgtR_d, mulMap_eq_kappa,
        map_add, xi, sub_mul, ← inclRight_X_mul]
      conv_rhs => rw [eq_inclRight_kappaZero_add k n i (symTgtB k n i u)]
      abel
    · rw [map_add, symTgtR_d, symTgtB_symHtpy, symTgtR_symHtpy, inclRight_apply, mulMap_tmul,
        one_mul, add_zero]

end TwoStrands

end Soergel
