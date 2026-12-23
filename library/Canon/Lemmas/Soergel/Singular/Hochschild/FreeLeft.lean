import Canon.Lemmas.Soergel.Singular.Hochschild.FreeRight

/-!
# Extending to all strands and restricting back on the left

A complex over `R^μ` on the left, extended to all strands of a cable and restricted back, is the sum
of copies of itself, shifted by the degrees of the monomials of `Soergel.blockBasis`. So its
termwise Hochschild homology is the product of theirs.

## Main results

* `Soergel.Singular.nonempty_termwiseHomology_blockBothSides_tensor_equiv`.
-/

open MvPolynomial

noncomputable section

namespace Soergel

namespace GradedBimoduleComplex

variable {k : Type} [CommRing k] {ι κ κ' : Type} {wl : ι → ℤ} {wm : κ → ℤ} {wm' : κ' → ℤ}

/-- The action of the restricted right ring is that of the substituted polynomial. -/
theorem restrictRight_rightAct (M : GradedBimoduleComplex k wl wm) (p : κ' → MvPolynomial κ k)
    (hp : IsHomogeneousFamily wm wm' p) (f : MvPolynomial κ' k) (m : M.carrier) :
    (M.restrictRight p hp).rightAct f m = M.rightAct (aeval p f) m := by
  have h : varAct (V := M.carrier) (fun i ↦ M.rightAct (p i)) (M.restrictRight p hp).xr_comm =
      M.rightAct.comp (aeval p) :=
    algHom_ext fun i ↦ (varAct_X _ _ i).trans (congrArg M.rightAct (aeval_X p i)).symm
  exact congrFun (congrArg DFunLike.coe (AlgHom.congr_fun h f)) m

end GradedBimoduleComplex

namespace Singular

open GradedBimoduleComplex Braid

variable {k : Type} [CommRing k] {n N : ℕ} {μ : Fin n → ℕ} {hN : ∑ a, μ a = N} {κ : Type}
  {wr : κ → ℤ} (X : GradedBimoduleComplex k (colourWeight μ) wr)

variable (hN) in
/-- The copy of a complex at a monomial of the basis, with the monomial on the left. -/
def leftCopyInj (e : blockExponents (cableBlock μ hN)) :
    X.carrier →ₗ[k] ((blockBothSides k μ hN).tensor X).carrier :=
  tmulₗ (blockBothSides k μ hN) X (blockElt k μ hN (monomialOf e.1))

theorem isBimodHom_leftCopyInj (e : blockExponents (cableBlock μ hN)) :
    IsBimodHom X ((blockBothSides k μ hN).tensor X) (2 * ∑ b, (e.1 b : ℤ)) 0
      (leftCopyInj hN X e) where
  xl y m := by
    change tmul _ _ (blockElt k μ hN (monomialOf e.1)) (X.xl y m) =
      tmul _ _ ((blockBothSides k μ hN).xl y (blockElt k μ hN (monomialOf e.1))) m
    rw [← xr_tmul, blockBothSides_xl, blockBothSides_xr]
  xr _ _ := rfl
  mem p q m hm := by
    have h : blockElt k μ hN (monomialOf e.1) ∈
        (blockBothSides k μ hN).piece (2 * ∑ b, (e.1 b : ℤ)) 0 := by
      change monomialOf e.1 ∈ (if (0 : ℤ) = 0 then
        weightedHomogeneousSubmodule k (BimoduleComplex.twoWeight N) _ else ⊥)
      rw [if_pos rfl]
      exact monomialOf_mem_polyPiece e.1
    rw [add_comm p, add_comm q]
    exact tmul_mem_piece _ _ h hm

theorem sign_blockElt (f : MvPolynomial (Fin N) k) :
    (blockBothSides k μ hN).sign (blockElt k μ hN f) = blockElt k μ hN f := by
  refine Internal.induction_of_isInternal (polyPiece k N) (isInternal_polyPiece k N)
    (motive := fun f ↦ (blockBothSides k μ hN).sign (blockElt k μ hN f) = blockElt k μ hN f)
    (by simp) (fun a f hf ↦ ?_) (fun x y hx hy ↦ by rw [map_add, map_add, hx, hy]) f
  have h : blockElt k μ hN f ∈ (blockBothSides k μ hN).piece a 0 := by
    change f ∈ (if (0 : ℤ) = 0 then polyPiece k N a else ⊥)
    rwa [if_pos rfl]
  rw [sign_of_mem _ h, Int.negOnePow_zero]
  simp

theorem leftCopyInj_d (e : blockExponents (cableBlock μ hN)) (m : X.carrier) :
    leftCopyInj hN X e (X.d m) = ((blockBothSides k μ hN).tensor X).d (leftCopyInj hN X e m) := by
  change tmul _ _ _ (X.d m) = ((blockBothSides k μ hN).tensor X).d (tmul _ _ _ m)
  rw [tensor_d_tmul, sign_blockElt, show (blockBothSides k μ hN).d _ = 0 from rfl, zero_tmul,
    zero_add]

variable [IsDomain k]

variable (hN) in
/-- The projection to the copy at a monomial on the left. -/
def leftCopyProj (e : blockExponents (cableBlock μ hN)) :
    ((blockBothSides k μ hN).tensor X).carrier →ₗ[k] X.carrier :=
  tensorLift (blockBothSides k μ hN) X
    (X.leftAct.toLinearMap ∘ₗ blockCoeff μ hN e ∘ₗ (blockElt k μ hN).symm.toLinearMap)
    fun y f m ↦ by
      obtain ⟨f, rfl⟩ := (blockElt k μ hN).surjective f
      rw [blockBothSides_xr]
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
        AlgHom.toLinearMap_apply, LinearEquiv.symm_apply_apply]
      rw [← aeval_X (R := k) (cableVar k μ hN) y, blockCoeff_aeval_mul, mul_comm, map_mul,
        leftAct_X]
      rfl

theorem leftCopyProj_tmul (e : blockExponents (cableBlock μ hN)) (f : MvPolynomial (Fin N) k)
    (m : X.carrier) : leftCopyProj hN X e (tmul (blockBothSides k μ hN) X (blockElt k μ hN f) m) =
      X.leftAct (blockCoeff μ hN e f) m := rfl

theorem isBimodHom_leftCopyProj (e : blockExponents (cableBlock μ hN)) :
    IsBimodHom ((blockBothSides k μ hN).tensor X) X (-(2 * ∑ b, (e.1 b : ℤ))) 0
      (leftCopyProj hN X e) where
  xl y t := LinearMap.congr_fun (tensor_ext _ X
    (f := leftCopyProj hN X e ∘ₗ ((blockBothSides k μ hN).tensor X).xl y)
    (g := X.xl y ∘ₗ leftCopyProj hN X e) fun f m ↦ by
      obtain ⟨f, rfl⟩ := (blockElt k μ hN).surjective f
      simp only [LinearMap.coe_comp, Function.comp_apply, tensor_xl_tmul]
      rw [blockBothSides_xl, leftCopyProj_tmul, leftCopyProj_tmul,
        ← aeval_X (R := k) (cableVar k μ hN) y, blockCoeff_aeval_mul, map_mul, leftAct_X]
      rfl) t
  xr i t := LinearMap.congr_fun (tensor_ext _ X
    (f := leftCopyProj hN X e ∘ₗ ((blockBothSides k μ hN).tensor X).xr i)
    (g := X.xr i ∘ₗ leftCopyProj hN X e) fun f m ↦ by
      obtain ⟨f, rfl⟩ := (blockElt k μ hN).surjective f
      exact leftAct_xr X _ i m) t
  mem p q t ht := by
    refine tensor_piece_le (blockBothSides k μ hN) X
      (S := (X.piece (p + -(2 * ∑ b, (e.1 b : ℤ))) (q + 0)).comap (leftCopyProj hN X e)) ?_ ht
    intro a b f m hf hm
    obtain ⟨f, rfl⟩ := (blockElt k μ hN).surjective f
    rw [Submodule.mem_comap, leftCopyProj_tmul]
    change f ∈ (if b = 0 then
      weightedHomogeneousSubmodule k (BimoduleComplex.twoWeight N) a else ⊥) at hf
    by_cases hb : b = 0
    · rw [if_pos hb] at hf
      have := X.leftAct_mem (isWeightedHomogeneous_blockCoeff μ hN e hf) hm
      rwa [show p - a + (a - 2 * ∑ b, (e.1 b : ℤ)) = p + -(2 * ∑ b, (e.1 b : ℤ)) by ring,
        show q - b = q + 0 by omega] at this
    · rw [if_neg hb, Submodule.mem_bot] at hf
      rw [hf, map_zero, map_zero]
      exact zero_mem _

theorem leftCopyProj_d (e : blockExponents (cableBlock μ hN))
    (t : ((blockBothSides k μ hN).tensor X).carrier) :
    leftCopyProj hN X e (((blockBothSides k μ hN).tensor X).d t) = X.d (leftCopyProj hN X e t) :=
  LinearMap.congr_fun (tensor_ext _ X
    (f := leftCopyProj hN X e ∘ₗ ((blockBothSides k μ hN).tensor X).d)
    (g := X.d ∘ₗ leftCopyProj hN X e) fun f m ↦ by
      obtain ⟨f, rfl⟩ := (blockElt k μ hN).surjective f
      simp only [LinearMap.coe_comp, Function.comp_apply, tensor_d_tmul]
      rw [show (blockBothSides k μ hN).d (blockElt k μ hN f) = 0 from rfl, zero_tmul, zero_add,
        sign_blockElt, leftCopyProj_tmul, leftCopyProj_tmul, d_leftAct]) t

set_option maxSynthPendingDepth 3 in
/-- **Extended to the strands and restricted back on the left, a complex over `R^μ` has the product
of the homologies of its shifted copies.** -/
theorem nonempty_termwiseHomology_blockBothSides_tensor_equiv {M : ℕ} (el : Fin M → ColourVar μ)
    (er : Fin M → κ) (l p b : ℤ) :
    Nonempty (((blockBothSides k μ hN).tensor X).termwiseHomology el er l p b ≃ₗ[k]
      ((e : blockExponents (cableBlock μ hN)) →
        X.termwiseHomology el er l (p - 2 * ∑ x, (e.1 x : ℤ)) b)) := by
  classical
  refine nonempty_termwiseHomology_equiv_pi el er _ (leftCopyInj hN X) (leftCopyProj hN X)
    (isBimodHom_leftCopyInj X) (leftCopyInj_d X) (isBimodHom_leftCopyProj X)
    (leftCopyProj_d X) (fun e e' m ↦ ?_) (fun t ↦ ?_) l p b
  · change leftCopyProj hN X e' (tmul _ _ (blockElt k μ hN (monomialOf e.1)) m) = _
    rw [leftCopyProj_tmul, blockCoeff_monomialOf]
    split_ifs <;> simp
  · induction t using tensor_induction with
    | tmul f m =>
      obtain ⟨f, rfl⟩ := (blockElt k μ hN).surjective f
      simp only [leftCopyProj_tmul]
      change ∑ e, tmul (blockBothSides k μ hN) X (blockElt k μ hN (monomialOf e.1))
        (X.leftAct (blockCoeff μ hN e f) m) = _
      simp only [← tmul_rightAct]
      refine (map_sum ((tmulₗ (blockBothSides k μ hN) X).flip m) _ _).symm.trans
        (congrArg (fun f ↦ tmul _ X f m) ?_)
      conv_rhs => rw [← sum_aeval_blockCoeff μ hN f, map_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      exact (restrictRight_rightAct (regularGraded k (BimoduleComplex.twoWeight N))
        (cableVar k μ hN) (cableVar_family k μ hN) _ _).trans
          (regular_rightAct (wl := BimoduleComplex.twoWeight N) _ _)
    | add x y hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy]

end Singular

end Soergel
