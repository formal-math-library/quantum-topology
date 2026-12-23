import Canon.Lemmas.Soergel.Coloured.Free
import Canon.Lemmas.Soergel.Singular.CableModel
import Canon.Lemmas.Soergel.Singular.Hochschild.Functorial
import Canon.Lemmas.Soergel.Singular.Hochschild.Generators

/-!
# Extending to all strands and restricting back to the blocks

The polynomials in the strands of a cable are free over `R^μ` on the monomials of
`Soergel.blockBasis`.  So a complex over `R^μ` on the right, extended to all strands and restricted
back, is the sum of copies of itself shifted by the degrees of these monomials, and its termwise
Hochschild homology is the product of theirs.

## Main definitions

* `Soergel.Singular.cableVarEquiv`: `R^μ` as the polynomials symmetric in the blocks.
* `Soergel.Singular.blockCoeff`: the coordinates over `R^μ`.

## Main results

* `Soergel.Singular.nonempty_termwiseHomology_tensor_blockRegular_equiv`.
-/

open MvPolynomial

noncomputable section

namespace Soergel.Singular

open GradedBimoduleComplex

variable {k : Type} [CommRing k] {n N : ℕ} (μ : Fin n → ℕ) (hN : ∑ a, μ a = N)

/-- The value at `cableVar` of a homogeneous polynomial is homogeneous of the same degree. -/
theorem aeval_cableVar_mem {g : MvPolynomial (ColourVar μ) k} {q : ℤ}
    (hg : g.IsWeightedHomogeneous (colourWeight μ) q) :
    aeval (cableVar k μ hN) g ∈ polyPiece k N q := by
  have : SetLike.GradedMonoid (weightedHomogeneousSubmodule k fun _ : Fin N => (2 : ℤ)) :=
    WeightedHomogeneousSubmodule.gradedMonoid
  exact aeval_mem (𝒜 := weightedHomogeneousSubmodule k fun _ : Fin N => (2 : ℤ))
    (fun y => blockVar_mem_polyPiece (Braid.cableBlock μ hN) (card_cableBlock μ hN) y) hg

variable [IsDomain k]

/-- A polynomial with homogeneous value at `cableVar` is homogeneous. -/
theorem isWeightedHomogeneous_of_aeval_cableVar_mem {g : MvPolynomial (ColourVar μ) k} {q : ℤ}
    (hg : aeval (cableVar k μ hN) g ∈ polyPiece k N q) :
    g.IsWeightedHomogeneous (colourWeight μ) q := by
  let P := weightedHomogeneousSubmodule k (colourWeight μ)
  have hP : DirectSum.IsInternal P := (weightedDecomposition k _).isInternal
  have hcomm : ∀ f, aeval (cableVar k μ hN) (Internal.proj P hP q f) =
      Internal.proj (polyPiece k N) (isInternal_polyPiece k N) q
        (aeval (cableVar k μ hN) f) := by
    refine Internal.induction_of_isInternal P hP (by simp) (fun r f hf => ?_)
      (fun x y hx hy => by simp only [map_add, hx, hy])
    have hf' := aeval_cableVar_mem μ hN ((mem_weightedHomogeneousSubmodule _ _ _ _).1 hf)
    rcases eq_or_ne q r with rfl | h
    · rw [Internal.proj_of_mem P hP hf, Internal.proj_of_mem _ _ hf']
    · rw [Internal.proj_of_mem_ne P hP h hf, Internal.proj_of_mem_ne _ _ h hf', map_zero]
  have h : g = Internal.proj P hP q g :=
    aeval_blockVar_injective (Braid.cableBlock μ hN) (card_cableBlock μ hN)
      ((Internal.proj_of_mem _ (isInternal_polyPiece k N) hg).symm.trans (hcomm g).symm)
  rw [h, ← mem_weightedHomogeneousSubmodule]
  exact Internal.proj_mem P hP q g

/-- `R^μ` is the ring of polynomials symmetric in the blocks. -/
def cableVarEquiv :
    MvPolynomial (ColourVar μ) k ≃ₐ[k] blockInvariants k (Braid.cableBlock μ hN) :=
  AlgEquiv.ofBijective
    ((aeval (cableVar k μ hN)).codRestrict _ fun g => by
      have h : (aeval (cableVar k μ hN)).range ≤ blockInvariants k (Braid.cableBlock μ hN) := by
        rw [← Algebra.adjoin_range_eq_range_aeval]
        exact Algebra.adjoin_le (Set.range_subset_iff.2 (blockVar_mem_blockInvariants _))
      exact h ⟨g, rfl⟩)
    ⟨fun _ _ h => aeval_blockVar_injective _ (card_cableBlock μ hN) (congrArg Subtype.val h),
      fun ⟨_, hf⟩ => (exists_aeval_blockVar_eq _ (card_cableBlock μ hN) hf).imp
        fun _ h => Subtype.ext h⟩

/-- Its value is the value at `cableVar`. -/
@[simp] theorem cableVarEquiv_apply (g : MvPolynomial (ColourVar μ) k) :
    (cableVarEquiv μ hN g).1 = aeval (cableVar k μ hN) g := rfl

/-- A coordinate of a polynomial in the strands in the basis of monomials, in the variables of
`R^μ`. -/
def blockCoeff (e : blockExponents (Braid.cableBlock μ hN)) :
    MvPolynomial (Fin N) k →ₗ[k] MvPolynomial (ColourVar μ) k :=
  (cableVarEquiv μ hN).symm.toLinearMap ∘ₗ
    (Finsupp.lapply e ∘ₗ
      (blockBasis (hasIntervalFibres_cableBlock μ hN)).repr.toLinearMap).restrictScalars k

/-- The coordinate is the coordinate. -/
theorem cableVarEquiv_blockCoeff (e : blockExponents (Braid.cableBlock μ hN))
    (f : MvPolynomial (Fin N) k) : cableVarEquiv μ hN (blockCoeff μ hN e f) =
      (blockBasis (hasIntervalFibres_cableBlock μ hN)).repr f e :=
  (cableVarEquiv μ hN).apply_symm_apply _

/-- A polynomial is the sum of its coordinates times the monomials. -/
theorem sum_aeval_blockCoeff (f : MvPolynomial (Fin N) k) :
    ∑ e, aeval (cableVar k μ hN) (blockCoeff μ hN e f) * monomialOf e.1 = f := by
  conv_rhs => rw [← (blockBasis (hasIntervalFibres_cableBlock μ hN)).sum_repr f]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [blockBasis_apply, Subalgebra.smul_def, smul_eq_mul, ← cableVarEquiv_blockCoeff]
  rfl

/-- The coordinates are linear over `R^μ`. -/
theorem blockCoeff_aeval_mul (e : blockExponents (Braid.cableBlock μ hN))
    (g : MvPolynomial (ColourVar μ) k) (f : MvPolynomial (Fin N) k) :
    blockCoeff μ hN e (aeval (cableVar k μ hN) g * f) = g * blockCoeff μ hN e f := by
  apply (cableVarEquiv μ hN).injective
  rw [map_mul (cableVarEquiv μ hN) g, cableVarEquiv_blockCoeff, cableVarEquiv_blockCoeff,
    ← cableVarEquiv_apply,
    ← smul_eq_mul (a := (cableVarEquiv μ hN g).1), ← Subalgebra.smul_def, map_smul,
    Finsupp.smul_apply, smul_eq_mul]

/-- The coordinates of the monomials of the basis. -/
theorem blockCoeff_monomialOf (e e' : blockExponents (Braid.cableBlock μ hN)) :
    blockCoeff (k := k) μ hN e' (monomialOf e.1) = if e = e' then 1 else 0 := by
  apply (cableVarEquiv μ hN).injective
  rw [cableVarEquiv_blockCoeff, ← blockBasis_apply (k := k) (hasIntervalFibres_cableBlock μ hN) e,
    Module.Basis.repr_self]
  split_ifs with h
  · rw [h, Finsupp.single_eq_same, map_one]
  · rw [Finsupp.single_eq_of_ne (Ne.symm h), map_zero]

/-- The coordinates of a homogeneous polynomial are homogeneous. -/
theorem isWeightedHomogeneous_blockCoeff (e : blockExponents (Braid.cableBlock μ hN)) {p : ℤ}
    {f : MvPolynomial (Fin N) k} (hf : f ∈ polyPiece k N p) :
    (blockCoeff μ hN e f).IsWeightedHomogeneous (colourWeight μ)
      (p - 2 * ∑ b, (e.1 b : ℤ)) := by
  refine isWeightedHomogeneous_of_aeval_cableVar_mem μ hN ?_
  rw [← cableVarEquiv_apply, cableVarEquiv_blockCoeff]
  exact blockBasis_repr_mem (hasIntervalFibres_cableBlock μ hN) hf e

variable {ι : Type} {wl : ι → ℤ} (X : GradedBimoduleComplex k wl (colourWeight μ))

variable (k) in
/-- The polynomials in the strands as a bimodule with the blocks on both sides. -/
abbrev blockBothSides : GradedBimoduleComplex k (colourWeight μ) (colourWeight μ) :=
  (blockRegular k μ hN).restrictRight (cableVar k μ hN) (cableVar_family k μ hN)

variable (k) in
/-- A polynomial in the strands as an element of the bimodule with the blocks on both sides. -/
def blockElt : MvPolynomial (Fin N) k ≃ₗ[k] (blockBothSides k μ hN).carrier :=
  LinearEquiv.refl _ _

omit [IsDomain k] in
/-- A variable of the blocks multiplies on the left. -/
theorem blockBothSides_xl (y : ColourVar μ) (f : MvPolynomial (Fin N) k) :
    (blockBothSides k μ hN).xl y (blockElt k μ hN f) = blockElt k μ hN (cableVar k μ hN y * f) :=
  regular_leftAct (wl := BimoduleComplex.twoWeight N) _ f

omit [IsDomain k] in
/-- A variable of the blocks multiplies on the right. -/
theorem blockBothSides_xr (y : ColourVar μ) (f : MvPolynomial (Fin N) k) :
    (blockBothSides k μ hN).xr y (blockElt k μ hN f) = blockElt k μ hN (cableVar k μ hN y * f) :=
  regular_rightAct (wl := BimoduleComplex.twoWeight N) _ f

/-- The copy of a complex at a monomial of the basis. -/
def copyInj (e : blockExponents (Braid.cableBlock μ hN)) :
    X.carrier →ₗ[k] (X.tensor (blockBothSides k μ hN)).carrier :=
  (tmulₗ X (blockBothSides k μ hN)).flip (blockElt k μ hN (monomialOf e.1))

omit [IsDomain k] in
/-- The copy is a map of bimodules that raises the degree by that of the monomial. -/
theorem isBimodHom_copyInj (e : blockExponents (Braid.cableBlock μ hN)) :
    IsBimodHom X (X.tensor (blockBothSides k μ hN)) (2 * ∑ b, (e.1 b : ℤ)) 0
      (copyInj μ hN X e) where
  xl _ _ := rfl
  xr y m := by
    show tmul _ _ (X.xr y m) (blockElt k μ hN (monomialOf e.1)) =
      tmul X (blockBothSides k μ hN) m
        ((blockBothSides k μ hN).xr y (blockElt k μ hN (monomialOf e.1)))
    rw [xr_tmul, blockBothSides_xl, blockBothSides_xr]
  mem p q m hm := tmul_mem_piece X (blockBothSides k μ hN) hm (by
    show monomialOf e.1 ∈ (if (0 : ℤ) = 0 then
      weightedHomogeneousSubmodule k (BimoduleComplex.twoWeight N) _ else ⊥)
    rw [if_pos rfl]
    exact monomialOf_mem_polyPiece e.1)

omit [IsDomain k] in
/-- The copy commutes with the differential. -/
theorem copyInj_d (e : blockExponents (Braid.cableBlock μ hN)) (m : X.carrier) :
    copyInj μ hN X e (X.d m) = (X.tensor (blockBothSides k μ hN)).d (copyInj μ hN X e m) := by
  show tmul _ _ (X.d m) _ = (X.tensor (blockBothSides k μ hN)).d (tmul _ _ m _)
  rw [tensor_d_tmul]
  exact (add_eq_left.2 (tmul_zero X (blockBothSides k μ hN) _)).symm

/-- The projection to the copy at a monomial. -/
def copyProj (e : blockExponents (Braid.cableBlock μ hN)) :
    (X.tensor (blockBothSides k μ hN)).carrier →ₗ[k] X.carrier :=
  tensorLift X (blockBothSides k μ hN)
    (X.rightAct.toLinearMap ∘ₗ blockCoeff μ hN e ∘ₗ
      (blockElt k μ hN).symm.toLinearMap).flip
    fun y m f => by
      obtain ⟨f, rfl⟩ := (blockElt k μ hN).surjective f
      rw [LinearMap.flip_apply, LinearMap.flip_apply, blockBothSides_xl]
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
        AlgHom.toLinearMap_apply, LinearEquiv.symm_apply_apply]
      rw [← aeval_X (R := k) (cableVar k μ hN) y, blockCoeff_aeval_mul, mul_comm, map_mul,
        rightAct_X]
      rfl

/-- The projection of a pure tensor. -/
theorem copyProj_tmul (e : blockExponents (Braid.cableBlock μ hN)) (m : X.carrier)
    (f : MvPolynomial (Fin N) k) :
    copyProj μ hN X e (tmul X (blockBothSides k μ hN) m (blockElt k μ hN f)) =
      X.rightAct (blockCoeff μ hN e f) m := rfl

/-- The projection is a map of bimodules that lowers the degree by that of the monomial. -/
theorem isBimodHom_copyProj (e : blockExponents (Braid.cableBlock μ hN)) :
    IsBimodHom (X.tensor (blockBothSides k μ hN)) X (-(2 * ∑ b, (e.1 b : ℤ))) 0
      (copyProj μ hN X e) where
  xl i t := LinearMap.congr_fun (tensor_ext X _
    (f := copyProj μ hN X e ∘ₗ (X.tensor (blockBothSides k μ hN)).xl i)
    (g := X.xl i ∘ₗ copyProj μ hN X e) fun m f => by
      obtain ⟨f, rfl⟩ := (blockElt k μ hN).surjective f
      exact rightAct_xl X _ i m) t
  xr y t := LinearMap.congr_fun (tensor_ext X _
    (f := copyProj μ hN X e ∘ₗ (X.tensor (blockBothSides k μ hN)).xr y)
    (g := X.xr y ∘ₗ copyProj μ hN X e) fun m f => by
      obtain ⟨f, rfl⟩ := (blockElt k μ hN).surjective f
      simp only [LinearMap.coe_comp, Function.comp_apply, tensor_xr_tmul]
      rw [blockBothSides_xr, copyProj_tmul, copyProj_tmul,
        ← aeval_X (R := k) (cableVar k μ hN) y, blockCoeff_aeval_mul, map_mul, rightAct_X]
      rfl) t
  mem p q t ht := by
    refine tensor_piece_le X (blockBothSides k μ hN)
      (S := (X.piece (p + -(2 * ∑ b, (e.1 b : ℤ))) (q + 0)).comap (copyProj μ hN X e)) ?_ ht
    intro a b m f hm hf
    obtain ⟨f, rfl⟩ := (blockElt k μ hN).surjective f
    rw [Submodule.mem_comap, copyProj_tmul]
    change f ∈ (if q - b = 0 then
      weightedHomogeneousSubmodule k (BimoduleComplex.twoWeight N) (p - a) else ⊥) at hf
    by_cases hb : q - b = 0
    · rw [if_pos hb] at hf
      have := X.rightAct_mem (isWeightedHomogeneous_blockCoeff μ hN e hf) hm
      rwa [show a + (p - a - 2 * ∑ b, (e.1 b : ℤ)) = p + -(2 * ∑ b, (e.1 b : ℤ)) by ring,
        show b = q + 0 by omega] at this
    · rw [if_neg hb, Submodule.mem_bot] at hf
      rw [hf, map_zero, map_zero]
      exact zero_mem _

/-- The projection commutes with the differential. -/
theorem copyProj_d (e : blockExponents (Braid.cableBlock μ hN))
    (t : (X.tensor (blockBothSides k μ hN)).carrier) :
    copyProj μ hN X e ((X.tensor (blockBothSides k μ hN)).d t) = X.d (copyProj μ hN X e t) :=
  LinearMap.congr_fun (tensor_ext X _
    (f := copyProj μ hN X e ∘ₗ (X.tensor (blockBothSides k μ hN)).d)
    (g := X.d ∘ₗ copyProj μ hN X e) fun m f => by
      obtain ⟨f, rfl⟩ := (blockElt k μ hN).surjective f
      simp only [LinearMap.coe_comp, Function.comp_apply, tensor_d_tmul]
      rw [show (blockBothSides k μ hN).d (blockElt k μ hN f) = 0 from rfl, tmul_zero, add_zero,
        copyProj_tmul, copyProj_tmul, d_rightAct]) t

/-- A copy projects to itself. -/
theorem copyProj_copyInj [DecidableEq (blockExponents (Braid.cableBlock μ hN))]
    (e e' : blockExponents (Braid.cableBlock μ hN)) (m : X.carrier) :
    copyProj μ hN X e' (copyInj μ hN X e m) = if e = e' then m else 0 := by
  change copyProj μ hN X e' (tmul _ _ m (blockElt k μ hN (monomialOf e.1))) = _
  rw [copyProj_tmul, blockCoeff_monomialOf]
  split_ifs <;> simp

/-- The copies span. -/
theorem sum_copyInj_copyProj (t : (X.tensor (blockBothSides k μ hN)).carrier) :
    ∑ e, copyInj μ hN X e (copyProj μ hN X e t) = t := by
  induction t using tensor_induction with
  | tmul m f =>
    obtain ⟨f, rfl⟩ := (blockElt k μ hN).surjective f
    simp only [copyProj_tmul]
    change ∑ e, tmul X (blockBothSides k μ hN) (X.rightAct (blockCoeff μ hN e f) m)
      (blockElt k μ hN (monomialOf e.1)) = _
    simp only [tmul_rightAct]
    refine (map_sum (tmulₗ X (blockBothSides k μ hN) m) _ _).symm.trans (congrArg _ ?_)
    conv_rhs => rw [← sum_aeval_blockCoeff μ hN f, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    exact (restrictLeft_leftAct (regularGraded k (BimoduleComplex.twoWeight N))
      (cableVar k μ hN) (cableVar_family k μ hN) _ _).trans
        (regular_leftAct (wl := BimoduleComplex.twoWeight N) _ _)
  | add x y hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy]

set_option maxSynthPendingDepth 3 in
/-- **Extended to the strands and restricted back, a complex over `R^μ` has the product of the
homologies of its shifted copies.** -/
theorem nonempty_termwiseHomology_tensor_blockRegular_equiv {M : ℕ} (el : Fin M → ι)
    (er : Fin M → ColourVar μ) (l p b : ℤ) :
    Nonempty ((X.tensor (blockBothSides k μ hN)).termwiseHomology el er l p b ≃ₗ[k]
      ((e : blockExponents (Braid.cableBlock μ hN)) →
        X.termwiseHomology el er l (p - 2 * ∑ x, (e.1 x : ℤ)) b)) := by
  classical
  exact nonempty_termwiseHomology_equiv_pi el er _ (copyInj μ hN X) (copyProj μ hN X)
    (isBimodHom_copyInj μ hN X) (copyInj_d μ hN X) (isBimodHom_copyProj μ hN X)
    (copyProj_d μ hN X) (copyProj_copyInj μ hN X) (sum_copyInj_copyProj μ hN X) l p b

end Soergel.Singular
