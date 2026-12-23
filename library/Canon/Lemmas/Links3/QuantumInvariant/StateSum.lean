/-
The traces of braid words, as traces of matrices: the order of the strands and the quantum traces.
-/
import Canon.Lemmas.Braid.Garside
import Canon.Lemmas.QuantumInvariant.TorusKnot.Decomposition
import Canon.Lemmas.QuantumInvariant.TorusKnot.TensorPowerRep
import Canon.Lemmas.RootSystem.WeylCharacterValue

/-!
# Traces of braid words as traces of matrices

The trace of a braid word in a matrix, after a tensor power, does not change when the order of the
strands is reversed, and for a module of a quantum group at a generic parameter `K_{2ρ}` may be
replaced by `K_{-2ρ}`.

## Main results

* `QuantumInvariant.trace_wordOp_swap`: the order of the strands may be reversed.
* `QuantumGroup.trace_K_neg_twoRho_mul_eq`: the two quantum traces of an endomorphism of a module.
* `Braid.mk_flip`: reversing the order of the strands conjugates a braid by the half twist.
-/

open TensorProduct

noncomputable section

namespace Braid

/-- Reversing the order of the strands of a braid word conjugates its braid by the half twist. -/
theorem mk_flip {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    BraidGroup.mk n (FreeGroup.mk (w.map fun x => (x.1.rev, x.2))) =
      garside n * BraidGroup.mk n (FreeGroup.mk w) * (garside n)⁻¹ := by
  have h : (BraidGroup.mk n).comp (FreeGroup.map Fin.rev) =
      (MulAut.conj (garside n)).toMonoidHom.comp (BraidGroup.mk n) := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    simp only [MonoidHom.comp_apply, FreeGroup.map.of, BraidGroup.mk_of, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply, garside_mul_σ, mul_inv_cancel_right]
  have h1 := DFunLike.congr_fun h (FreeGroup.mk w)
  rw [MonoidHom.comp_apply, FreeGroup.map.mk] at h1
  exact h1

end Braid

namespace QuantumInvariant

open IsLinkValue

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

omit [Fintype ι] in
/-- Exchanging the two factors of a matrix on neighbouring slots reverses the order of the
slots. -/
theorem siteOp_swap (i : Fin (n - 1)) (X : Matrix (ι × ι) (ι × ι) K) :
    siteOp i (X.submatrix Prod.swap Prod.swap) =
      (siteOp i.rev X).submatrix (fun f => f ∘ Fin.rev) (fun f => f ∘ Fin.rev) := by
  have hi := i.isLt
  have h1 : (Fin.rev ⟨i.rev.val, by omega⟩ : Fin n) = ⟨i.val.succ, by omega⟩ := by
    ext; simp only [Fin.val_rev]; omega
  have h2 : (Fin.rev ⟨i.rev.val.succ, by omega⟩ : Fin n) = ⟨i.val, by omega⟩ := by
    ext; simp only [Fin.val_rev]; omega
  ext f g
  have h3 : (∀ j : Fin n, j.val ≠ i.val → j.val ≠ i.val.succ → f j = g j) ↔
      ∀ j : Fin n, j.val ≠ i.rev.val → j.val ≠ i.rev.val.succ → f j.rev = g j.rev := by
    constructor
    · intro h j hj hj'
      refine h _ ?_ ?_ <;> simp only [Fin.val_rev] at hj hj' ⊢ <;> omega
    · intro h j hj hj'
      have := h j.rev (by simp only [Fin.val_rev]; omega) (by simp only [Fin.val_rev]; omega)
      rwa [Fin.rev_rev] at this
  simp only [siteOp, Matrix.submatrix_apply, Matrix.of_apply, Function.comp_apply, h1, h2,
    Prod.swap_prod_mk, h3]

/-- Exchanging the two factors in the matrix of a braid word reverses the order of the slots. -/
theorem wordOp_swap (c : Matrix (ι × ι) (ι × ι) K) (w : List (Fin (n - 1) × Bool)) :
    wordOp (c.submatrix Prod.swap Prod.swap) w =
      (wordOp c (w.map fun x => (x.1.rev, x.2))).submatrix (fun f => f ∘ Fin.rev)
        (fun f => f ∘ Fin.rev) := by
  let e : (Fin n → ι) ≃ (Fin n → ι) := Fin.revPerm.arrowCongr (Equiv.refl ι)
  have he : (fun f : Fin n → ι => f ∘ Fin.rev) = e := rfl
  have hinv : (c.submatrix Prod.swap Prod.swap)⁻¹ = c⁻¹.submatrix Prod.swap Prod.swap :=
    Matrix.inv_submatrix_equiv c (Equiv.prodComm ι ι) (Equiv.prodComm ι ι)
  rw [he]
  induction w with
  | nil => exact (Matrix.submatrix_one_equiv e).symm
  | cons x w ih =>
    rw [List.map_cons, wordOp, wordOp, ih, ← Matrix.submatrix_mul_equiv _ _ _ e, ← he]
    congr 1
    rw [← siteOp_swap]
    cases x.2
    · exact congrArg _ hinv
    · rfl

/-- **The order of the strands may be reversed.**  The trace of a braid word after a tensor power
does not change when the two factors of the braiding are exchanged and the order of the strands is
reversed. -/
theorem trace_wordOp_swap (G : Matrix ι ι K) (c : Matrix (ι × ι) (ι × ι) K)
    (w : List (Fin (n - 1) × Bool)) :
    (powOp G * wordOp (c.submatrix Prod.swap Prod.swap) w).trace =
      (powOp G * wordOp c (w.map fun x : Fin (n - 1) × Bool => (x.1.rev, x.2))).trace := by
  let e : (Fin n → ι) ≃ (Fin n → ι) := Fin.revPerm.arrowCongr (Equiv.refl ι)
  have he : (fun f : Fin n → ι => f ∘ Fin.rev) = e := rfl
  have hG : (powOp G : Matrix (Fin n → ι) (Fin n → ι) K) = (powOp G).submatrix e e := by
    ext f g
    exact Fintype.prod_equiv Fin.revPerm _ _ fun j => by
      rw [← he]
      simp
  rw [wordOp_swap, he, hG, Matrix.submatrix_mul_equiv, ← hG]
  exact Fintype.sum_equiv e _ _ fun f => rfl

end QuantumInvariant

namespace QuantumGroup

open QuantumInvariant IsLinkValue

section QuantumTrace

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {K : Type*} [Field K]
  {s : Kˣ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K}

/-- **The two quantum traces agree.**  For an endomorphism `Z` of a finite-dimensional module that
is the sum of its weight spaces, at a parameter that is not a root of unity, the traces of
`K_{-2ρ} Z` and of `K_{2ρ} Z` are equal. -/
theorem trace_K_neg_twoRho_mul_eq (h2 : (2 : K) ≠ 0) (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hW : ⨆ μ, weightVectors C s ρ μ = ⊤)
    {Z : Matrix ι ι K} (hZ : ∀ u, Commute Z (ρ u)) :
    Matrix.trace (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) * Z) =
      Matrix.trace (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) C.twoRho) * Z) := by
  have key : ∀ γ : I →₀ ℤ,
      Matrix.trace (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) γ) * Z) =
        ∑ᶠ μ, singularTrace C s ρ μ Z * ∑ᶠ ν : I → ℤ, ((C.weylCharacter μ).coeff ν : K) *
          (((s ^ C.index) ^ C.weight ν γ : Kˣ) : K) := by
    intro γ
    rw [trace_mul_eq_finsum_singularTrace h2 hC hq hW hZ
      (y := fun ν => (((s ^ C.index) ^ C.weight ν γ : Kˣ) : K)) fun ν x hx => ?_]
    · refine finsum_congr fun μ => ?_
      congr 1
      rw [Finsupp.sum, finsum_eq_sum_of_support_subset (s := (C.weylCharacter μ).coeff.support)]
      intro ν hν
      rw [Finset.mem_coe, Finsupp.mem_support_iff]
      intro h0
      exact hν (by simp only; rw [h0, Int.cast_zero, zero_mul])
    · have h : C.weight ν γ = C.form γ ν := by
        rw [CartanDatum.weight_apply, Finsupp.sum_fintype _ _ (fun i => by rw [zero_mul])]
        rfl
      rw [K_mulVec_of_mem_weightVectors hx γ, h]
      rfl
  rw [key, key]
  exact finsum_congr fun μ => by
    rw [CartanDatum.finsum_coeff_weylCharacter_neg_twoRho C (s ^ C.index) hC μ]

/-- The quantum trace of a braid word for a sum of simple modules may be taken with `K_{2ρ}`. -/
theorem trace_powOp_K_twoRho_mul_wordOp (h2 : (2 : K) ≠ 0)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hW : ⨆ μ, weightVectors C s ρ μ = ⊤)
    {w₀ : List I} (hw₀ : C.IsLongestWord w₀) {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) C.twoRho)) *
      wordOp (braiding C s ρ ρ w₀) w).trace = wordTrace C s ρ w₀ w := by
  have hbr := isBraiding_braiding_of_iSup_weightVectors hq hW hw₀
  have h := trace_K_neg_twoRho_mul_eq h2 hw₀.isFiniteType hq (iSup_weightVectors_tensorPowRep hW n)
    fun u => (isIntertwiner_wordOp hbr.1 hbr.2.1 hbr.2.2.1 w).commute_tensorPowRep u
  rw [tensorPowRep_K, tensorPowRep_K] at h
  exact h.symm

end QuantumTrace

end QuantumGroup

end
