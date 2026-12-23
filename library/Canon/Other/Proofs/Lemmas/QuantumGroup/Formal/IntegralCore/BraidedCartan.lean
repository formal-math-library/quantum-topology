import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.AdjointConjugation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.AdjointLeg
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.GramMatrix
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.RootWeight

/-!
# The Cartan factor under the adjoint actions of the square

Acting adjointly in one leg on an element of weight `δ`, the exponential Cartan factor of the
R-matrix leaves the element alone and multiplies the other leg by `K δ`.

## Main statements

* `Canon.FormalQuantumGroup.adjointFirst_cartanFactor`, `adjointSecond_cartanFactor_neg`.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} [Fintype I] [DecidableEq I]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} (h : IsStandardData D d w)

include h in
/-- The inverse Gram matrix on the values at the coroots of an element of the root lattice. -/
theorem sum_coroot_mul_gramMatrix_inv (δ : I →₀ ℤ) (j : I) :
    ∑ i, ((D.rootLattice.coroot i δ : ℤ) : k) * (gramMatrix D.a d)⁻¹ i j =
      (δ j : k) * (d j : k) := by
  have hcor : ∀ i, ((D.rootLattice.coroot i δ : ℤ) : k) =
      ∑ l, ((δ l : k) * (d l : k)) * gramMatrix D.a d l i := fun i ↦ by
    induction δ using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, Int.cast_add, hx, hy, Finsupp.coe_add, Pi.add_apply, add_mul,
        Finset.sum_add_distrib]
    | single l m =>
      rw [Finset.sum_eq_single l (fun b _ hb ↦ by simp [Finsupp.single_eq_of_ne hb]) (by simp),
        show Finsupp.single l m = m • Finsupp.single l (1 : ℤ) by simp, map_smul,
        show D.rootLattice.coroot i (Finsupp.single l 1) = D.a i l from
          D.rootLattice.coroot_root i l]
      simp [gramMatrix, mul_assoc, mul_comm (D.a i l : k)]
  simp_rw [hcor, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, ← Matrix.mul_apply,
    Matrix.mul_nonsing_inv _ (isUnit_det_gramMatrix h.isFiniteType d)]
  rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [Matrix.one_apply_ne hb]) (by simp)]
  simp

omit [Algebra ℚ k] in
include h in
/-- The inverse Gram matrix is symmetric. -/
theorem gramMatrix_inv_symm (i j : I) :
    (gramMatrix D.a d)⁻¹ i j = (gramMatrix D.a d)⁻¹ j i := by
  have e : (gramMatrix D.a d).transpose = gramMatrix D.a d := by
    ext a b
    simp only [Matrix.transpose_apply, gramMatrix, Matrix.of_apply]
    have hs := h.symmetric a b
    calc (D.a a b : k) * ↑(d b)⁻¹
        = ((d a : k) * (D.a a b : k)) * ↑(d a)⁻¹ * ↑(d b)⁻¹ := by
          rw [mul_comm (d a : k), mul_assoc (D.a a b : k), Units.mul_inv, mul_one]
      _ = ((d b : k) * ↑(d b)⁻¹) * (D.a b a : k) * ↑(d a)⁻¹ := by rw [hs]; ring
      _ = (D.a b a : k) * ↑(d a)⁻¹ := by rw [Units.mul_inv, one_mul]
  conv_lhs => rw [← e, ← Matrix.transpose_nonsing_inv]
  rfl

omit [DecidableEq I] in
/-- `K γ` placed in a leg is the exponential of its exponent there. -/
theorem rootLeg_K_eq_rootMk {n : ℕ} (l : Fin n) (γ : I →₀ ℤ) :
    rootLeg D.a d l (K D.a d γ) = rootMk D.a d n (HAdic.squareParameter (k := k)
      (expSeries (k := k) (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n ↦ Free I k) l
        (cartanSymbol d γ)))) := by
  rw [K_eq_mk, rootLeg_mk, legSeries, mapAlgHom_expSeries_apply]

omit [DecidableEq I] in
/-- The class of a constant Cartan element in a leg. -/
theorem rootMk_C_cartanSymbol_leg {n : ℕ} (l : Fin n) (γ : I →₀ ℤ) :
    rootMk D.a d n (C (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n ↦ Free I k) l
        (cartanSymbol d γ))) =
      ∑ i, ((γ i : k) * half d i) • rootLeg D.a d l (H D.a d i) := by
  let φ : Free I k →ₐ[k] RootPower D.a d n :=
    (rootMk D.a d n).comp ((constSeries k (⨂[k] _ : Fin n, Free I k)).comp
      (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n ↦ Free I k) l))
  have e : ∀ x, φ x = rootMk D.a d n (C (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin n ↦ Free I k) l x)) := fun _ ↦ rfl
  rw [← e, cartanSymbol, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, e, H, rootLeg_mk, legSeries_C_apply, HAdic.squareParameter_C]

omit [Fintype I] [DecidableEq I] in
/-- The adjoint action of `H i` is the bracket with it. -/
theorem sandwichLeg_rootComul_H [Fintype I] [DecidableEq I] (i : I) (x : RootPower D.a d 1) :
    sandwichLeg h (0 : Fin 1) (h.rootComul (rootLeg D.a d 0 (H D.a d i))) x =
      rootLeg D.a d 0 (H D.a d i) * x - x * rootLeg D.a d 0 (H D.a d i) := by
  rw [sandwichLeg_rootComul_rootLeg]
  refine LinearMap.congr_fun (rootLeg_linearMap_ext (L := rootExtend (h.adjoint (H D.a d i)))
    (L' := LinearMap.mulLeft (PowerSeries k) (rootLeg D.a d 0 (H D.a d i)) -
      LinearMap.mulRight (PowerSeries k) (rootLeg D.a d 0 (H D.a d i))) fun y ↦ ?_) x
  rw [rootExtend_rootLeg, h.adjoint_H, map_sub, map_mul, map_mul]
  rfl

omit [DecidableEq I] in
/-- The exponent of the Cartan factor in the pairs of legs. -/
theorem rootMk_C_cartanExponent (C₀ : Matrix I I k) :
    rootMk D.a d 2 (C (algebraMap ℚ k (1 / 2) • ∑ i, ∑ j, C₀ i j • cartanPair i j)) =
      ∑ i, ∑ j, (algebraMap ℚ k (1 / 2) * C₀ i j) •
        (rootPlace D.a d (singleLeg 0) (rootLeg D.a d 0 (H D.a d i)) *
          rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 (H D.a d j))) := by
  simp only [Finset.smul_sum, smul_smul, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← smul_constant, map_smul]
  congr 1
  rw [rootPlace_rootLeg, rootPlace_rootLeg, H, H, rootLeg_mk, rootLeg_mk, legSeries_C_apply,
    legSeries_C_apply, HAdic.squareParameter_C, HAdic.squareParameter_C, ← map_mul, ← map_mul,
    cartanPair]
  rfl

/-- The Cartan factor acting adjointly in the first leg on weight `δ` multiplies the second by
`K δ`. -/
theorem adjointFirst_cartanFactor {δ : I →₀ ℤ} {x : RootPower D.a d 1}
    (hx : IsRootWeight D d δ x) (v : RootPower D.a d 1) :
    adjointFirst h (rootMk D.a d 2
        (HAdic.squareParameter (k := k) (cartanFactor (gramMatrix D.a d)⁻¹)))
        (rootPlace D.a d (singleLeg 0) x * rootPlace D.a d (singleLeg 1) v) =
      rootPlace D.a d (singleLeg 0) x *
        rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 (K D.a d δ) * v) := by
  have hy : rootMk D.a d 2 (C (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin 2 ↦ Free I k) 1 (cartanSymbol d δ))) =
      rootPlace D.a d (singleLeg 1) (∑ j, ((δ j : k) * half d j) •
        rootLeg D.a d 0 (H D.a d j)) := by
    rw [rootMk_C_cartanSymbol_leg, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [AlgHom.map_smul_of_tower, rootPlace_rootLeg]
    rfl
  rw [cartanFactor, apply_rootMk_expSeries (adjointFirst h)
    (y' := PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ Free I k) 1
      (cartanSymbol d δ)) (x := rootPlace D.a d (singleLeg 0) x)
    (Set.range (rootPlace D.a d (singleLeg (1 : Fin 2)))) (fun z hz ↦ by
      obtain ⟨u, rfl⟩ := hz
      exact ⟨_, ((congrArg (· * _) hy).trans (map_mul _ _ u).symm).symm⟩) (fun z ⟨v, hv⟩ ↦
        ?_) ⟨v, rfl⟩,
    map_mul, rootPlace_rootLeg, rootLeg_K_eq_rootMk]
  · rfl
  · rw [← hv, rootMk_C_cartanExponent, hy, map_sum, LinearMap.sum_apply]
    simp only [map_sum, LinearMap.sum_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show ((δ j : k) * half d j) = algebraMap ℚ k (1 / 2) * ∑ i,
      ((D.rootLattice.coroot i δ : ℤ) : k) * (gramMatrix D.a d)⁻¹ i j by
      rw [sum_coroot_mul_gramMatrix_inv h, half]; ring, Finset.mul_sum, Finset.sum_smul, map_sum,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hterm : adjointFirst h (rootPlace D.a d (singleLeg 0) (rootLeg D.a d 0 (H D.a d i)) *
          rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 (H D.a d j)))
        (rootPlace D.a d (singleLeg 0) x * rootPlace D.a d (singleLeg 1) v) =
        ((D.rootLattice.coroot i δ : ℤ) : k) • (rootPlace D.a d (singleLeg 0) x *
          rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 (H D.a d j) * v)) := by
      rw [map_mul (adjointFirst h), Module.End.mul_apply, adjointFirst_one, ← mul_assoc,
        (commute_rootPlace (show singleLeg (1 : Fin 2) 0 ≠ singleLeg 0 0 by decide) _ x).eq,
        mul_assoc, ← map_mul, adjointFirst_zero, sandwichLeg_rootComul_H, hx i,
        ← algebraMap_smul (PowerSeries k), map_smul, smul_mul_assoc, algebraMap_smul]
    rw [← algebraMap_smul (PowerSeries k) (_ * _), map_smul, LinearMap.smul_apply, hterm,
      algebraMap_smul, smul_smul, ← algebraMap_smul (PowerSeries k) (_ * (_ * _)), map_smul,
      smul_mul_assoc, algebraMap_smul, mul_smul_comm, ← map_mul, mul_right_comm, mul_assoc]

/-- The inverse Cartan factor acting adjointly in the second leg on weight `δ` multiplies the first
by `K (-δ)`. -/
theorem adjointSecond_cartanFactor_neg {δ : I →₀ ℤ} {x : RootPower D.a d 1}
    (hx : IsRootWeight D d δ x) (v : RootPower D.a d 1) :
    adjointSecond h (rootMk D.a d 2
        (HAdic.squareParameter (k := k) (cartanFactor (-(gramMatrix D.a d)⁻¹))))
        (rootPlace D.a d (singleLeg 1) x * rootPlace D.a d (singleLeg 0) v) =
      rootPlace D.a d (singleLeg 1) x *
        rootPlace D.a d (singleLeg 0) (rootLeg D.a d 0 (K D.a d (-δ)) * v) := by
  have hy : rootMk D.a d 2 (C (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin 2 ↦ Free I k) 0 (cartanSymbol d (-δ)))) =
      rootPlace D.a d (singleLeg 0) (∑ i, (((-δ) i : k) * half d i) •
        rootLeg D.a d 0 (H D.a d i)) := by
    rw [rootMk_C_cartanSymbol_leg, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [AlgHom.map_smul_of_tower, rootPlace_rootLeg]
    rfl
  rw [cartanFactor, apply_rootMk_expSeries (adjointSecond h)
    (y' := PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ Free I k) 0
      (cartanSymbol d (-δ))) (x := rootPlace D.a d (singleLeg 1) x)
    (Set.range (rootPlace D.a d (singleLeg (0 : Fin 2)))) (fun z hz ↦ by
      obtain ⟨u, rfl⟩ := hz
      exact ⟨_, ((congrArg (· * _) hy).trans (map_mul _ _ u).symm).symm⟩) (fun z ⟨v, hv⟩ ↦
        ?_) ⟨v, rfl⟩,
    map_mul, rootPlace_rootLeg, rootLeg_K_eq_rootMk]
  · rfl
  · rw [← hv, rootMk_C_cartanExponent, hy, map_sum, LinearMap.sum_apply]
    simp only [map_sum, LinearMap.sum_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show ((((-δ) i : ℤ) : k) * half d i) = algebraMap ℚ k (1 / 2) * ∑ j,
        (-(gramMatrix D.a d)⁻¹) i j * ((D.rootLattice.coroot j δ : ℤ) : k) by
      simp only [Matrix.neg_apply, gramMatrix_inv_symm h i, neg_mul, Finset.sum_neg_distrib]
      simp only [mul_comm ((gramMatrix D.a d)⁻¹ _ i)]
      rw [sum_coroot_mul_gramMatrix_inv h, half]
      push_cast [Finsupp.neg_apply]
      ring,
      Finset.mul_sum, Finset.sum_smul, map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hterm : adjointSecond h (rootPlace D.a d (singleLeg 0) (rootLeg D.a d 0 (H D.a d i)) *
          rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 (H D.a d j)))
        (rootPlace D.a d (singleLeg 1) x * rootPlace D.a d (singleLeg 0) v) =
        ((D.rootLattice.coroot j δ : ℤ) : k) • (rootPlace D.a d (singleLeg 1) x *
          rootPlace D.a d (singleLeg 0) (rootLeg D.a d 0 (H D.a d i) * v)) := by
      rw [map_mul (adjointSecond h), Module.End.mul_apply,
        (commute_rootPlace (show singleLeg (1 : Fin 2) 0 ≠ singleLeg 0 0 by decide) x v).eq,
        adjointSecond_one, sandwichLeg_rootComul_H, hx j, adjointSecond_zero,
        ← algebraMap_smul (PowerSeries k), map_smul, mul_smul_comm, mul_smul_comm,
        algebraMap_smul, ← mul_assoc, ← map_mul,
        (commute_rootPlace (show singleLeg (1 : Fin 2) 0 ≠ singleLeg 0 0 by decide) x _).eq]
    rw [← algebraMap_smul (PowerSeries k) (_ * _), map_smul, LinearMap.smul_apply, hterm,
      algebraMap_smul, smul_smul, ← algebraMap_smul (PowerSeries k) (_ * (_ * _)), map_smul,
      smul_mul_assoc, algebraMap_smul, mul_smul_comm, ← map_mul, mul_assoc]

end Canon.FormalQuantumGroup

end
