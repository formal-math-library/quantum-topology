import Canon.Other.Proofs.Lemmas.LinearAlgebra.GaussSum.Discriminant
import Canon.Other.Proofs.Manifold.IntegralForm
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# Reciprocity of quadratic Gauss sums on a lattice

For a non-singular even symmetric integer matrix `C` and `a ≠ 0`, `N > 0` the quadratic Gauss sum
of `a x C⁻¹ x / N + 2 ψ C⁻¹ x / N` over the dual lattice modulo `N` times the lattice is a multiple
of the sum of `-(ψ + N γ) C⁻¹ (ψ + N γ) / (a N)` over the lattice modulo `a`, by a power of
`N / |a|` and an eighth root of unity fixed by the signature. Both sums sit in the discriminant
group of `2 a N C` as a subgroup and its orthogonal complement.

## Main results

* `Canon.IntegralForm.signature_smul`
* `Canon.sum_expPiI_reciprocity`
-/

noncomputable section

open Finset Matrix Complex
open scoped ComplexConjugate

namespace Canon

variable {n : Type*} [Fintype n] [DecidableEq n]

namespace IntegralForm

omit [DecidableEq n] in
/-- The value of an even form on an integer vector is even. -/
theorem IsEven.even_dotProduct_mulVec {A : Matrix n n ℤ} (h : IsEven A) (v : n → ℤ) :
    Even (v ⬝ᵥ A *ᵥ v) := by
  rw [← ZMod.intCast_eq_zero_iff_even]
  have e : ((v ⬝ᵥ A *ᵥ v : ℤ) : ZMod 2) =
      ∑ p : n × n, (v p.1 : ZMod 2) * (A p.1 p.2 : ZMod 2) * (v p.2 : ZMod 2) := by
    rw [Fintype.sum_prod_type]
    simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  rw [e]
  refine Finset.sum_involution (fun p _ => p.swap) (fun p _ => ?_) (fun p _ hp hswap => hp ?_)
    (fun p _ => Finset.mem_univ _) fun p _ => Prod.swap_swap p
  · rw [Prod.fst_swap, Prod.snd_swap, h.1.apply p.1 p.2]
    ring_nf
    exact mul_eq_zero_of_right _ (by decide)
  · obtain ⟨i, j⟩ := p
    obtain rfl : j = i := congrArg Prod.fst hswap
    rw [(ZMod.intCast_eq_zero_iff_even).2 (h.2 j), mul_zero, zero_mul]

/-- The signature of a multiple of a form is its signature times the sign of the factor. -/
theorem signature_smul (A : Matrix n n ℤ) {c : ℤ} (hc : c ≠ 0) :
    signature (c • A) = c.sign * signature A := by
  have key : ∀ (c : ℝ), 0 < c →
      QuadraticMap.Equivalent (c • realForm A) (realForm A) := fun c hc => by
    refine ⟨{ LinearEquiv.smulOfUnit (Units.mk0 (Real.sqrt c) (by positivity)) with
      map_app' := fun x => ?_ }⟩
    show realForm A (Real.sqrt c • x) = c • realForm A x
    rw [QuadraticMap.map_smul, Real.mul_self_sqrt hc.le]
  have hform : ∀ c : ℤ, realForm (c • A) = (c : ℝ) • realForm A := fun c => by
    rw [realForm, realForm,
      show (c • A).map (Int.cast : ℤ → ℝ) = (c : ℝ) • A.map Int.cast by
        ext i j; show ((c * A i j : ℤ) : ℝ) = _; push_cast; rfl]
    ext x
    simp [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toLinearMap₂'_apply']
  rcases hc.lt_or_gt with hc | hc
  · have e : (c : ℝ) • realForm A = -((-(c : ℝ)) • realForm A) := by module
    have h' := key (-(c : ℝ)) (by simpa using hc)
    rw [signature, signature, hform, e, sigPos_neg, sigNeg_neg,
      h'.sigPos_eq, h'.sigNeg_eq, Int.sign_eq_neg_one_of_neg hc]
    ring
  · have h' := key (c : ℝ) (Int.cast_pos.2 hc)
    rw [signature, signature, hform, h'.sigPos_eq, h'.sigNeg_eq, Int.sign_eq_one_of_pos hc,
      one_mul]

end IntegralForm

/-! ### Sums of periodic functions -/

/-- The sum over the cokernel of a matrix of a periodic function, by a box of a modulus `K` that
kills the cokernel. -/
theorem natAbs_det_mul_sum_box {M : Matrix n n ℤ} (hM : M.det ≠ 0)
    [Fintype (MatrixCokernel M)] {K : ℕ} [NeZero K]
    (hK : ∀ y : n → ℤ, ∃ u, M *ᵥ u = (K : ℤ) • y) (g : MatrixCokernel M → ℂ) :
    (M.det.natAbs : ℂ) * ∑ x : n → ZMod K,
        g (Submodule.Quotient.mk fun i => ((x i).val : ℤ)) =
      (K : ℂ) ^ Fintype.card n * ∑ q, g q := by
  classical
  have hval : ∀ y : n → ℤ, Submodule.Quotient.mk (p := LinearMap.range M.mulVecLin) y =
      Submodule.Quotient.mk fun i => (((y i : ZMod K)).val : ℤ) := fun y => by
    obtain ⟨u, hu⟩ := hK fun i => y i / K
    refine (Submodule.Quotient.eq _).2 (mem_range_mulVecLin.2 ⟨u, hu.trans (funext fun i => ?_)⟩)
    have := Int.emod_add_mul_ediv (y i) K
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ZMod.val_intCast]
    linarith
  let π : (n → ZMod K) →+ MatrixCokernel M :=
    AddMonoidHom.mk' (fun x => Submodule.Quotient.mk fun i => ((x i).val : ℤ)) fun x y => by
      rw [← Submodule.Quotient.mk_add,
        hval ((fun i => ((x i).val : ℤ)) + fun i => ((y i).val : ℤ))]
      refine congrArg Submodule.Quotient.mk (funext fun i => ?_)
      simp
  have hπ : Function.Surjective π := fun q => by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨fun i => (y i : ZMod K), (hval y).symm⟩
  have h := card_mul_sum_comp π hπ g
  rw [← Nat.card_eq_fintype_card (α := MatrixCokernel M), natCard_matrixCokernel hM,
    Fintype.card_pi, prod_const, card_univ, ZMod.card, Nat.cast_pow] at h
  exact h

/-- The sum of a periodic function over a box is that over a smaller box times the index. -/
theorem sum_zmod_box_mul {K t : ℕ} [NeZero K] [NeZero t] (f : (n → ℤ) → ℂ)
    (hf : ∀ y z : n → ℤ, f (y + (K : ℤ) • z) = f y) :
    ∑ x : n → ZMod (t * K), f (fun i => ((x i).val : ℤ)) =
      (t : ℂ) ^ Fintype.card n * ∑ x : n → ZMod K, f (fun i => ((x i).val : ℤ)) := by
  classical
  let π : (n → ZMod (t * K)) →+ (n → ZMod K) :=
    (ZMod.castHom (dvd_mul_left K t) (ZMod K)).toAddMonoidHom.compLeft n
  have hπ : Function.Surjective π := fun y =>
    ⟨fun i => ((y i).val : ZMod (t * K)), funext fun i => by simp [π]⟩
  have hval : ∀ x, f (fun i => ((x i).val : ℤ)) = f (fun i => (((π x) i).val : ℤ)) := fun x => by
    refine Eq.trans ?_ (hf _ fun i => (((x i).val / K : ℕ) : ℤ))
    refine congrArg f (funext fun i => ?_)
    have h : ((π x) i).val = (x i).val % K := by
      show ((ZMod.castHom (dvd_mul_left K t) (ZMod K)) (x i)).val = _
      conv_lhs => rw [← ZMod.natCast_zmod_val (x i)]
      rw [map_natCast, ZMod.val_natCast]
    rw [Pi.add_apply, Pi.smul_apply, h, smul_eq_mul]
    push_cast
    exact (Int.emod_add_mul_ediv _ _).symm
  refine mul_left_cancel₀ (show (Fintype.card (n → ZMod K) : ℂ) ≠ 0 by simp [NeZero.ne]) ?_
  rw [sum_congr rfl fun x _ => hval x,
    card_mul_sum_comp π hπ fun y => f fun i => ((y i).val : ℤ)]
  simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ, mul_pow,
    Nat.cast_mul, Nat.cast_pow]
  ring

/-- A sum over vectors of residues is that over the box of their representatives. -/
theorem sum_zmod_val {K : ℕ} [NeZero K] (f : (n → ℤ) → ℂ) :
    ∑ x : n → ZMod K, f (fun i => ((x i).val : ℤ)) =
      ∑ x : n → Fin K, f (fun i => ((x i : ℕ) : ℤ)) := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne K)
  rfl

/-! ### The pairing of a scaled matrix -/

/-- The pairing of a scaled matrix. -/
theorem dualPairing_smul {C : Matrix n n ℤ} {L : ℤ} (hL : L ≠ 0) (h : C.det ≠ 0)
    (y z : n → ℤ) : dualPairing (L • C) y z = dualPairing C y z / L := by
  have hu := isUnit_det_map h
  have e : ((L • C).map (Int.cast : ℤ → ℚ))⁻¹ = (L : ℚ)⁻¹ • (C.map (Int.cast : ℤ → ℚ))⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [show (L • C).map (Int.cast : ℤ → ℚ) = (L : ℚ) • C.map Int.cast by
        ext i j; show ((L * C i j : ℤ) : ℚ) = _; push_cast; rfl,
      smul_mul, mul_smul_comm, smul_smul, mul_inv_cancel₀ (Int.cast_ne_zero.2 hL), one_smul,
      mul_nonsing_inv _ hu]
  rw [dualPairing, dualPairing, e, smul_mulVec, dotProduct_smul, smul_eq_mul, div_eq_inv_mul]

/-- `|det C|` times any integer vector is in the image of `C`. -/
theorem exists_mulVec_eq_natAbs_det_smul (C : Matrix n n ℤ) (y : n → ℤ) :
    ∃ u, C *ᵥ u = (C.det.natAbs : ℤ) • y := by
  refine ⟨C.det.sign • (C.adjugate *ᵥ y), ?_⟩
  rw [mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, smul_smul,
    Int.sign_mul_self]

/-- The left summand is periodic in `N` times the lattice. -/
theorem expPiI_gaussSum_periodic {C : Matrix n n ℤ} (hC : IntegralForm.IsEven C)
    (h : C.det ≠ 0) (a : ℤ)
    {N : ℕ} (hN : N ≠ 0) (ψ x u : n → ℤ) :
    expPiI (((a : ℚ) * dualPairing C (x + (N : ℤ) • (C *ᵥ u)) (x + (N : ℤ) • (C *ᵥ u)) +
        2 * dualPairing C ψ (x + (N : ℤ) • (C *ᵥ u))) / N) =
      expPiI (((a : ℚ) * dualPairing C x x + 2 * dualPairing C ψ x) / N) := by
  obtain ⟨e, he⟩ := hC.even_dotProduct_mulVec u
  rw [show ((a : ℚ) * dualPairing C (x + (N : ℤ) • (C *ᵥ u)) (x + (N : ℤ) • (C *ᵥ u)) +
        2 * dualPairing C ψ (x + (N : ℤ) • (C *ᵥ u))) / N =
      ((a : ℚ) * dualPairing C x x + 2 * dualPairing C ψ x) / N +
        2 * ((a * (x ⬝ᵥ u) + (N : ℤ) * (a * e) + ψ ⬝ᵥ u : ℤ) : ℚ) by
    rw [dualPairing_add_left, dualPairing_add_right, dualPairing_add_right, dualPairing_add_right,
      dualPairing_comm hC.1 ((N : ℤ) • (C *ᵥ u)) x]
    simp only [dualPairing_smul_right, dualPairing_mulVec_right h, smul_dotProduct, smul_eq_mul]
    rw [dotProduct_comm (C *ᵥ u) u, he]
    push_cast
    field_simp
    ring, AddChar.map_add_eq_mul, expPiI_two_mul, mul_one]

/-! ### Reciprocity -/

namespace Reciprocity

variable (C : Matrix n n ℤ) (a : ℤ) (N : ℕ)

/-- The matrix whose discriminant group holds both sums. -/
private abbrev scaledMatrix : Matrix n n ℤ := (2 * a * (N : ℤ)) • C

/-- The group holding both sums. -/
private abbrev ambient : Type _ := MatrixCokernel ((2 : ℤ) • scaledMatrix C a N)

variable {C a N}

private theorem det_scaledMatrix_ne_zero (h : C.det ≠ 0) (ha : a ≠ 0) (hN : N ≠ 0) :
    (scaledMatrix C a N).det ≠ 0 := by
  rw [scaledMatrix, det_smul]
  exact mul_ne_zero (pow_ne_zero _ (by positivity)) h

variable (hC : IntegralForm.IsEven C) (h : C.det ≠ 0) (ha : a ≠ 0) (hN : N ≠ 0) (ψ : n → ℤ)

/-- The weight of the ambient group. -/
private def weight : ambient C a N → ℂ :=
  discriminantWeight (hC.1.smul _) (det_scaledMatrix_ne_zero h ha hN)

private theorem weight_ne_zero (x : ambient C a N) : weight hC h ha hN x ≠ 0 := fun h0 => by
  have h1 := conj_discriminantWeight_mul (hC.1.smul (2 * a * (N : ℤ)))
    (det_scaledMatrix_ne_zero h ha hN) x
  rw [show discriminantWeight _ _ x = 0 from h0, mul_zero] at h1
  exact zero_ne_one h1

/-- The weight moved to `2 ψ` and normalised there. -/
private def shifted (y : ambient C a N) : ℂ :=
  weight hC h ha hN (y + Submodule.Quotient.mk ((2 : ℤ) • ψ)) /
    weight hC h ha hN (Submodule.Quotient.mk ((2 : ℤ) • ψ))

private theorem weight_mk (y : n → ℤ) : weight hC h ha hN (Submodule.Quotient.mk y) =
    expPiI (dualPairing C y y / (2 * (2 * a * N : ℤ))) := by
  rw [weight, discriminantWeight_mk, dualPairing_smul (by positivity) h, div_div, mul_comm]

private theorem shifted_mk (y : n → ℤ) : shifted hC h ha hN ψ (Submodule.Quotient.mk y) =
    expPiI ((dualPairing C y y + 4 * dualPairing C ψ y) / (2 * (2 * a * N : ℤ))) := by
  rw [shifted, ← Submodule.Quotient.mk_add, div_eq_iff (weight_ne_zero hC h ha hN _), weight_mk,
    weight_mk,
    ← AddChar.map_add_eq_mul]
  congr 1
  simp only [dualPairing_add_left, dualPairing_add_right, dualPairing_smul_left,
    dualPairing_smul_right, Int.cast_ofNat]
  rw [dualPairing_comm hC.1 y ψ]
  ring

private theorem shifted_mk_add (x y : n → ℤ) :
    shifted hC h ha hN ψ (Submodule.Quotient.mk (x + y)) =
      shifted hC h ha hN ψ (Submodule.Quotient.mk x) *
        shifted hC h ha hN ψ (Submodule.Quotient.mk y) *
          expPiI (dualPairing C x y / (2 * a * N : ℤ)) := by
  rw [shifted_mk, shifted_mk, shifted_mk, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  simp only [dualPairing_add_left, dualPairing_add_right]
  rw [dualPairing_comm hC.1 y x]
  ring

private theorem conj_shifted_mul (x : ambient C a N) :
    conj (shifted hC h ha hN ψ x) * shifted hC h ha hN ψ x = 1 := by
  induction x using Submodule.Quotient.induction_on with | H x => ?_
  rw [shifted_mk, conj_expPiI_mul_self]

private theorem shifted_quadratic (x y z : ambient C a N) :
    shifted hC h ha hN ψ (x + y + z) * shifted hC h ha hN ψ x * shifted hC h ha hN ψ y *
        shifted hC h ha hN ψ z =
      shifted hC h ha hN ψ (x + y) * shifted hC h ha hN ψ (x + z) *
        shifted hC h ha hN ψ (y + z) := by
  induction x using Submodule.Quotient.induction_on with | H x => ?_
  induction y using Submodule.Quotient.induction_on with | H y => ?_
  induction z using Submodule.Quotient.induction_on with | H z => ?_
  simp only [← Submodule.Quotient.mk_add]
  rw [shifted_mk_add hC h ha hN ψ (x + y) z, shifted_mk_add hC h ha hN ψ x y,
    shifted_mk_add hC h ha hN ψ x z, shifted_mk_add hC h ha hN ψ y z, dualPairing_add_left,
    add_div, AddChar.map_add_eq_mul]
  ring

/-- Multiplication by `2 a`, from the cokernel of `2 N C`. -/
private def first : MatrixCokernel ((2 * (N : ℤ)) • C) →ₗ[ℤ] ambient C a N :=
  Submodule.mapQ _ _ ((2 * a) • LinearMap.id) (by
    rintro _ ⟨z, rfl⟩
    refine mem_range_mulVecLin.2 ⟨z, ?_⟩
    simp only [LinearMap.smul_apply, LinearMap.id_apply, mulVecLin_apply, scaledMatrix,
      smul_mulVec, smul_smul]
    ring_nf)

omit [DecidableEq n] in
private theorem first_mk (y : n → ℤ) :
    first (C := C) (a := a) (N := N) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk ((2 * a) • y) := rfl

omit [DecidableEq n] in
include ha in
private theorem first_injective : Function.Injective (first (C := C) (a := a) (N := N)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using Submodule.Quotient.induction_on with | H y => ?_
  rw [first_mk, Submodule.Quotient.mk_eq_zero, mem_range_mulVecLin] at hx
  obtain ⟨z, hz⟩ := hx
  refine (Submodule.Quotient.mk_eq_zero _).2 (mem_range_mulVecLin.2 ⟨z, ?_⟩)
  refine smul_right_injective (n → ℤ) (show 2 * a ≠ 0 by positivity) ?_
  show (2 * a) • _ = (2 * a) • _
  rw [← hz]
  simp only [scaledMatrix, smul_mulVec, smul_smul]
  ring_nf

/-- The summand of the left side. -/
private theorem shifted_first (y : n → ℤ) :
    shifted hC h ha hN ψ (first (Submodule.Quotient.mk y)) =
      expPiI (((a : ℚ) * dualPairing C y y + 2 * dualPairing C ψ y) / N) := by
  rw [first_mk, shifted_mk]
  congr 1
  simp only [dualPairing_smul_left, dualPairing_smul_right, Int.cast_mul, Int.cast_ofNat,
    Int.cast_natCast]
  field_simp
  ring

include hN in
/-- The orthogonal complement of the multiples of `2 a` is that of the multiples of `2 N C`. -/
private theorem orth_iff (y : n → ℤ) :
    (∀ g ∈ (first (C := C) (a := a) (N := N)).toAddMonoidHom.range,
        shifted hC h ha hN ψ (Submodule.Quotient.mk y + g) =
          shifted hC h ha hN ψ (Submodule.Quotient.mk y) * shifted hC h ha hN ψ g) ↔
      ∃ v, y = (2 * (N : ℤ)) • (C *ᵥ v) := by
  have hne : ∀ x, shifted hC h ha hN ψ x ≠ 0 := fun x e0 => by
    simpa [e0] using conj_shifted_mul hC h ha hN ψ x
  constructor
  · intro hy
    have hj : ∀ j, ∃ k : ℤ, dualPairing C y (Pi.single j 1) / N = 2 * k := fun j => by
      have h1 := hy _ ⟨Submodule.Quotient.mk (Pi.single j 1), rfl⟩
      rw [LinearMap.toAddMonoidHom_coe, first_mk, ← Submodule.Quotient.mk_add,
        shifted_mk_add] at h1
      have h2 := mul_left_cancel₀ (mul_ne_zero (hne _) (hne _)) (h1.trans (mul_one _).symm)
      rw [expPiI_eq_one_iff, dualPairing_smul_right] at h2
      obtain ⟨k, hk⟩ := h2
      refine ⟨k, hk ▸ ?_⟩
      have ha' : (a : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha
      push_cast
      field_simp
    choose k hk using hj
    refine ⟨k, funext fun i => ?_⟩
    have hv : (C.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ ratVec y = (2 * (N : ℚ)) • ratVec k := by
      funext j
      have := hk j
      rw [dualPairing_comm hC.1, dualPairing, show ratVec (Pi.single j (1 : ℤ)) =
        Pi.single j (1 : ℚ) from funext fun i => by
          rcases eq_or_ne i j with rfl | hij <;> simp [ratVec, *],
        single_one_dotProduct, div_eq_iff (Nat.cast_ne_zero.2 hN)] at this
      rw [this]
      simp [ratVec]
      ring
    have := congrFun (congrArg (C.map (Int.cast : ℤ → ℚ) *ᵥ ·) hv) i
    simp only [mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_map h), one_mulVec, mulVec_smul,
      ← ratVec_mulVec] at this
    simp only [ratVec, Pi.smul_apply, smul_eq_mul] at this ⊢
    exact_mod_cast this
  · rintro ⟨v, rfl⟩ g ⟨x, rfl⟩
    induction x using Submodule.Quotient.induction_on with | H x => ?_
    rw [LinearMap.toAddMonoidHom_coe, first_mk, ← Submodule.Quotient.mk_add, shifted_mk_add]
    rw [show dualPairing C ((2 * (N : ℤ)) • (C *ᵥ v)) ((2 * a) • x) / (2 * a * N : ℤ) =
        2 * ((x ⬝ᵥ v : ℤ) : ℚ) by
      rw [dualPairing_smul_left, dualPairing_smul_right, dualPairing_comm hC.1,
        dualPairing_mulVec_right h]
      have ha' : (a : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha
      push_cast
      field_simp, expPiI_two_mul, mul_one]

/-- The summand of the right side. -/
private def term (C : Matrix n n ℤ) (a : ℤ) (N : ℕ) (ψ v : n → ℤ) : ℂ :=
  expPiI (-dualPairing C (ψ + (N : ℤ) • (C *ᵥ v)) (ψ + (N : ℤ) • (C *ᵥ v)) / ((a : ℚ) * N))

include hC h ha hN in
/-- The right summand is periodic in the modulus `a`. -/
private theorem term_add (v z : n → ℤ) : term C a N ψ (v + a • z) = term C a N ψ v := by
  obtain ⟨e, he⟩ := hC.even_dotProduct_mulVec z
  set w := ψ + (N : ℤ) • (C *ᵥ v) with hw
  have hsplit : ψ + (N : ℤ) • (C *ᵥ (v + a • z)) = w + ((N : ℤ) * a) • (C *ᵥ z) := by
    rw [hw, mulVec_add, mulVec_smul, smul_add, smul_smul, add_assoc]
  rw [term, term, hsplit, ← hw]
  clear_value w
  rw [show -dualPairing C (w + ((N : ℤ) * a) • (C *ᵥ z)) (w + ((N : ℤ) * a) • (C *ᵥ z)) /
        ((a : ℚ) * N) =
      -dualPairing C w w / ((a : ℚ) * N) + 2 * ((-(w ⬝ᵥ z) - (N : ℤ) * a * e : ℤ) : ℚ) by
    rw [dualPairing_add_left, dualPairing_add_right, dualPairing_add_right,
      dualPairing_comm hC.1 (((N : ℤ) * a) • (C *ᵥ z)) w]
    simp only [dualPairing_smul_right, dualPairing_mulVec_right h, smul_dotProduct, smul_eq_mul]
    rw [dotProduct_comm (C *ᵥ z) z, he]
    have ha' : (a : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha
    push_cast
    field_simp
    ring, AddChar.map_add_eq_mul, expPiI_two_mul, mul_one]

private theorem shifted_second (v : n → ℤ) :
    shifted hC h ha hN ψ (Submodule.Quotient.mk ((2 * (N : ℤ)) • (C *ᵥ v))) =
      conj (term C a N ψ v) / weight hC h ha hN (Submodule.Quotient.mk ((2 : ℤ) • ψ)) := by
  rw [shifted, ← Submodule.Quotient.mk_add, add_comm,
    show (2 : ℤ) • ψ + (2 * (N : ℤ)) • (C *ᵥ v) = (2 : ℤ) • (ψ + (N : ℤ) • (C *ᵥ v)) by
      rw [smul_add, smul_smul],
    term, conj_expPiI, weight_mk hC h ha hN ((2 : ℤ) • (_ + _))]
  refine congrArg (expPiI · / _) ?_
  simp only [dualPairing_smul_left, dualPairing_smul_right, Int.cast_mul, Int.cast_ofNat,
    Int.cast_natCast]
  field_simp

private theorem sum_orth [Fintype (ambient C a N)] [NeZero a.natAbs]
    [DecidablePred fun y => ∀ g ∈ (first (C := C) (a := a) (N := N)).toAddMonoidHom.range,
      shifted hC h ha hN ψ (y + g) = shifted hC h ha hN ψ y * shifted hC h ha hN ψ g] :
    ∑ y with (∀ g ∈ (first (C := C) (a := a) (N := N)).toAddMonoidHom.range,
        shifted hC h ha hN ψ (y + g) = shifted hC h ha hN ψ y * shifted hC h ha hN ψ g),
      shifted hC h ha hN ψ y =
      (2 : ℂ) ^ Fintype.card n * conj (∑ v : n → ZMod a.natAbs,
        term C a N ψ fun i => ((v i).val : ℤ)) /
          weight hC h ha hN (Submodule.Quotient.mk ((2 : ℤ) • ψ)) := by
  obtain ⟨s, hsa, hsb⟩ : ∃ s : ℤ, s * a = (a.natAbs : ℤ) ∧ s * (a.natAbs : ℤ) = a :=
    ⟨a.sign, Int.sign_mul_self a, Int.sign_mul_natAbs a⟩
  have hper : ∀ y z : n → ℤ, conj (term C a N ψ (y + (a.natAbs : ℤ) • z)) =
      conj (term C a N ψ y) := fun y z => by
    rw [← hsa, show (s * a) • z = a • (s • z) by rw [smul_smul, mul_comm],
      term_add hC h ha hN]
  have hbox := sum_zmod_box_mul (t := 2) (fun v => conj (term C a N ψ v)) hper
  rw [Nat.cast_ofNat] at hbox
  rw [map_sum, ← hbox, Finset.sum_div]
  let r : (n → ZMod (2 * a.natAbs)) → ambient C a N := fun v =>
    Submodule.Quotient.mk ((2 * (N : ℤ)) • (C *ᵥ fun i => ((v i).val : ℤ)))
  have hr : ∀ v, shifted hC h ha hN ψ (r v) =
      conj (term C a N ψ fun i => ((v i).val : ℤ)) /
        weight hC h ha hN (Submodule.Quotient.mk ((2 : ℤ) • ψ)) := fun v =>
    shifted_second hC h ha hN ψ _
  refine (Finset.sum_nbij r (fun v _ => ?_) ?_ ?_ fun v _ => (hr v).symm).symm
  · exact mem_filter.2 ⟨mem_univ _, (orth_iff hC h ha hN ψ _).2 ⟨_, rfl⟩⟩
  · intro v _ w _ hvw
    obtain ⟨z, hz⟩ := mem_range_mulVecLin.1 ((Submodule.Quotient.eq _).1 hvw)
    have hz' : ((fun i => ((v i).val : ℤ)) - fun i => ((w i).val : ℤ)) = (2 * a) • z := by
      refine injective_mulVecLin h
        (smul_right_injective (n → ℤ) (show (2 * (N : ℤ)) ≠ 0 by positivity) ?_)
      simp only [mulVecLin_apply, mulVec_sub, smul_sub, ← hz, scaledMatrix, smul_mulVec,
        mulVec_smul, smul_smul]
      ring_nf
    funext i
    have hi := congrFun hz' i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
    have : ((2 * a.natAbs : ℕ) : ℤ) ∣ ((v i).val : ℤ) - (w i).val :=
      ⟨s * z i, by rw [hi, Nat.cast_mul, Nat.cast_ofNat]; linear_combination (-2 * z i) * hsb⟩
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub ((w i).val : ℤ) ((v i).val : ℤ) _).2 this
    simpa using this.symm
  · intro y hy
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨v, rfl⟩ := (orth_iff hC h ha hN ψ y).1 (mem_filter.1 hy).2
    refine ⟨fun i => (v i : ZMod (2 * a.natAbs)), mem_univ _, (Submodule.Quotient.eq _).2 ?_⟩
    rw [mem_range_mulVecLin]
    refine ⟨-(s • fun i => v i / ((2 * a.natAbs : ℕ) : ℤ)), ?_⟩
    have hv : (fun i => (((v i : ZMod (2 * a.natAbs))).val : ℤ)) - v =
        -(((2 * a.natAbs : ℕ) : ℤ) • fun i => v i / ((2 * a.natAbs : ℕ) : ℤ)) := funext fun i => by
      have := Int.emod_add_mul_ediv (v i) ((2 * a.natAbs : ℕ) : ℤ)
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, ZMod.val_intCast]
      linarith
    rw [← smul_sub, ← mulVec_sub, hv]
    simp only [scaledMatrix, smul_mulVec, mulVec_neg, mulVec_smul, smul_neg, smul_smul,
      Nat.cast_mul, Nat.cast_ofNat]
    rw [← hsa]
    ring_nf

end Reciprocity

open Reciprocity in
open scoped Classical in
/-- **Reciprocity of Gauss sums on a lattice.** -/
theorem sum_expPiI_reciprocity {C : Matrix n n ℤ} (hC : IntegralForm.IsEven C) (h : C.det ≠ 0)
    {a : ℤ} (ha : a ≠ 0) {N : ℕ} (hN : N ≠ 0) (ψ : n → ℤ) :
    (C.det.natAbs : ℂ) * ∑ x : n → Fin (C.det.natAbs * N), expPiI (((a : ℚ) *
        dualPairing C (fun i => ((x i : ℕ) : ℤ)) (fun i => ((x i : ℕ) : ℤ)) +
        2 * dualPairing C ψ fun i => ((x i : ℕ) : ℤ)) / N) =
      (C.det.natAbs : ℂ) ^ Fintype.card n * (Real.sqrt (C.det.natAbs : ℕ) : ℂ) *
        (Real.sqrt ((N : ℝ) / a.natAbs) : ℂ) ^ Fintype.card n *
        cexp (Real.pi * I / 4 * (a.sign * IntegralForm.signature C : ℤ)) *
        ∑ v : n → Fin a.natAbs,
          expPiI (-dualPairing C (ψ + (N : ℤ) • (C *ᵥ fun i => ((v i : ℕ) : ℤ)))
            (ψ + (N : ℤ) • (C *ᵥ fun i => ((v i : ℕ) : ℤ))) / ((a : ℚ) * N)) := by
  have hdet := det_scaledMatrix_ne_zero h ha hN
  have := finite_matrixCokernel (det_two_smul_ne_zero hdet)
  have : Fintype (ambient C a N) := Fintype.ofFinite _
  have hM : ((2 * (N : ℤ)) • C).det ≠ 0 := by
    rw [det_smul]; exact mul_ne_zero (pow_ne_zero _ (by positivity)) h
  have := finite_matrixCokernel hM
  have : Fintype (MatrixCokernel ((2 * (N : ℤ)) • C)) := Fintype.ofFinite _
  have : NeZero a.natAbs := ⟨Int.natAbs_ne_zero.2 ha⟩
  have : NeZero (C.det.natAbs * N) := ⟨mul_ne_zero (Int.natAbs_ne_zero.2 h) hN⟩
  set δ := C.det.natAbs with hδ
  set e := shifted hC h ha hN ψ with he
  -- the whole group
  have htotal : (∑ x, e x) * weight hC h ha hN (Submodule.Quotient.mk ((2 : ℤ) • ψ)) =
      (Real.sqrt δ : ℂ) * ((2 : ℂ) * (Real.sqrt ((a.natAbs : ℝ) * N) : ℂ)) ^ Fintype.card n *
        cexp (Real.pi * I / 4 * (a.sign * IntegralForm.signature C : ℤ)) := by
    rw [sum_mul]
    refine (sum_congr rfl fun x _ => div_mul_cancel₀ _ (weight_ne_zero hC h ha hN _)).trans ?_
    refine (Equiv.sum_comp (Equiv.addRight (Submodule.Quotient.mk ((2 : ℤ) • ψ)))
      (weight hC h ha hN)).trans ?_
    rw [show ∑ x, weight hC h ha hN x = _ from sum_discriminantWeight _ hdet,
      IntegralForm.signature_smul _ (by positivity), Int.sign_mul, Int.sign_mul,
      Int.sign_eq_one_of_pos (by norm_num : (0 : ℤ) < 2),
      Int.sign_eq_one_of_pos (by positivity : (0 : ℤ) < N), one_mul, mul_one]
    congr 1
    rw [det_smul, scaledMatrix, det_smul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow,
      Int.natAbs_pow, ← hδ, ← mul_assoc, ← mul_pow]
    push_cast [Int.natAbs_mul, Int.natAbs_natCast]
    rw [show ((2 : ℝ) * (2 * a.natAbs * N)) = 2 ^ 2 * (a.natAbs * N) by ring,
      Real.sqrt_mul (by positivity), mul_comm, ← ofReal_ofNat 2, ← ofReal_mul, ← ofReal_pow,
      ← ofReal_mul, ofReal_inj]
    congr 1
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ (2 * Real.sqrt ((a.natAbs : ℝ) * N)) ^ Fintype.card n by
      positivity), ← pow_mul, mul_comm (Fintype.card n), pow_mul, mul_pow 2 (Real.sqrt _) 2,
      Real.sq_sqrt (by positivity), mul_pow]
  -- the subgroup
  let q : MatrixCokernel ((2 * (N : ℤ)) • C) ≃
      (first (C := C) (a := a) (N := N)).toAddMonoidHom.range :=
    Equiv.ofBijective (fun y => ⟨first y, y, rfl⟩)
      ⟨fun p p' hp => first_injective ha (congrArg Subtype.val hp),
        fun ⟨_, y, hy⟩ => ⟨y, Subtype.ext hy⟩⟩
  have : Fintype (first (C := C) (a := a) (N := N)).toAddMonoidHom.range := Fintype.ofFinite _
  have hcard : Fintype.card (first (C := C) (a := a) (N := N)).toAddMonoidHom.range =
      (2 * N) ^ Fintype.card n * δ := by
    rw [← Fintype.card_congr q, ← Nat.card_eq_fintype_card, natCard_matrixCokernel hM, det_smul,
      Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_mul]
    simp [hδ]
  set T := ∑ y, e (first y) with hT
  have hS : (δ : ℂ) * (2 : ℂ) ^ Fintype.card n * ∑ x : n → Fin (δ * N), expPiI (((a : ℚ) *
        dualPairing C (fun i => ((x i : ℕ) : ℤ)) (fun i => ((x i : ℕ) : ℤ)) +
        2 * dualPairing C ψ fun i => ((x i : ℕ) : ℤ)) / N) =
      (δ : ℂ) ^ Fintype.card n * T := by
    have hK : ∀ y : n → ℤ, ∃ u, ((2 * (N : ℤ)) • C) *ᵥ u = ((2 * (δ * N) : ℕ) : ℤ) • y := by
      intro y
      obtain ⟨u, hu⟩ := exists_mulVec_eq_natAbs_det_smul C y
      refine ⟨u, ?_⟩
      rw [smul_mulVec, hu, smul_smul, hδ]
      push_cast
      ring_nf
    have h1 := natAbs_det_mul_sum_box hM hK fun y => e (first y)
    simp only [he, shifted_first] at h1
    have hper : ∀ y z : n → ℤ,
        expPiI (((a : ℚ) * dualPairing C (y + ((δ * N : ℕ) : ℤ) • z) (y + ((δ * N : ℕ) : ℤ) • z) +
          2 * dualPairing C ψ (y + ((δ * N : ℕ) : ℤ) • z)) / N) =
        expPiI (((a : ℚ) * dualPairing C y y + 2 * dualPairing C ψ y) / N) := fun y z => by
      obtain ⟨u, hu⟩ := exists_mulVec_eq_natAbs_det_smul C z
      rw [show ((δ * N : ℕ) : ℤ) • z = (N : ℤ) • (C *ᵥ u) by
        rw [hu, smul_smul, hδ]; push_cast; ring_nf]
      exact expPiI_gaussSum_periodic hC h a hN ψ y u
    rw [sum_zmod_box_mul (t := 2)
        (fun y => expPiI (((a : ℚ) * dualPairing C y y + 2 * dualPairing C ψ y) / N)) hper,
      sum_zmod_val (fun y => expPiI (((a : ℚ) * dualPairing C y y +
        2 * dualPairing C ψ y) / N)), det_smul, Int.natAbs_mul, Int.natAbs_pow,
      Int.natAbs_mul] at h1
    refine mul_left_cancel₀ (show (((2 * N : ℕ) : ℂ)) ^ Fintype.card n ≠ 0 by simp [hN]) ?_
    push_cast at h1 ⊢
    simp only [Int.natAbs_natCast, mul_pow, ← hδ] at h1 ⊢
    linear_combination h1
  -- the relation
  have hsub : ∑ g : (first (C := C) (a := a) (N := N)).toAddMonoidHom.range, conj (e g) =
      conj T := by
    rw [← q.sum_comp, hT, map_sum]
    rfl
  have hmain := sum_mul_sum_conj_of_quadratic e (conj_shifted_mul hC h ha hN ψ)
    (shifted_quadratic hC h ha hN ψ) (first (C := C) (a := a) (N := N)).toAddMonoidHom.range
  rw [hsub, hcard, he, sum_orth, sum_zmod_val (fun v => term C a N ψ v)] at hmain
  change _ = _ * ∑ v : n → Fin a.natAbs, term C a N ψ fun i => ((v i : ℕ) : ℤ)
  set R := ∑ v : n → Fin a.natAbs, term C a N ψ fun i => ((v i : ℕ) : ℤ) with hR
  set W₀ := weight hC h ha hN (Submodule.Quotient.mk ((2 : ℤ) • ψ)) with hW₀def
  set ε := cexp (Real.pi * I / 4 * (a.sign * IntegralForm.signature C : ℤ)) with hε
  have hW₀ : W₀ ≠ 0 := weight_ne_zero hC h ha hN _
  have h3 : ((Real.sqrt δ : ℂ) * ((2 : ℂ) * (Real.sqrt ((a.natAbs : ℝ) * N) : ℂ)) ^
      Fintype.card n * ε) * conj T =
        ((2 * N : ℂ) ^ Fintype.card n * δ) * ((2 : ℂ) ^ Fintype.card n * conj R) := by
    rw [← htotal, mul_comm (∑ x, e x) W₀, mul_assoc, hmain]
    push_cast
    field_simp
  have h4 := congrArg conj h3
  have hεinv : conj ε * ε = 1 := by
    rw [hε, ← Complex.exp_conj, ← Complex.exp_add]
    simp [Complex.conj_ofNat, neg_div]
  simp only [map_mul, map_pow, conj_ofReal, Complex.conj_conj, map_natCast, map_ofNat] at h4
  have hsq : ((Real.sqrt δ : ℂ)) * Real.sqrt δ = (δ : ℂ) := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by positivity), ofReal_natCast]
  have hb0 : (0 : ℝ) < a.natAbs := by exact_mod_cast Int.natAbs_pos.2 ha
  have hsqN : (Real.sqrt ((N : ℝ) / a.natAbs) : ℂ) * Real.sqrt ((a.natAbs : ℝ) * N) = (N : ℂ) := by
    rw [← ofReal_mul, ← Real.sqrt_mul (by positivity),
      show (N : ℝ) / a.natAbs * (a.natAbs * N) = (N : ℝ) ^ 2 by field_simp,
      Real.sqrt_sq (by positivity), ofReal_natCast]
  refine mul_left_cancel₀ (show (2 : ℂ) ^ Fintype.card n * ((Real.sqrt δ : ℂ) *
    (Real.sqrt ((a.natAbs : ℝ) * N) : ℂ) ^ Fintype.card n * (2 : ℂ) ^ Fintype.card n * conj ε) ≠ 0
    from ?_) ?_
  · have h5 : (0 : ℝ) < Real.sqrt δ := Real.sqrt_pos.2 (by exact_mod_cast Int.natAbs_pos.2 h)
    have h6 : (0 : ℝ) < Real.sqrt ((a.natAbs : ℝ) * N) :=
      Real.sqrt_pos.2 (mul_pos hb0 (by positivity))
    have h7 : conj ε ≠ 0 := left_ne_zero_of_mul_eq_one hεinv
    exact mul_ne_zero (pow_ne_zero _ two_ne_zero) (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (ofReal_ne_zero.2 h5.ne') (pow_ne_zero _ (ofReal_ne_zero.2 h6.ne')))
      (pow_ne_zero _ two_ne_zero)) h7)
  · simp only [mul_pow] at h4 ⊢
    have hpow : (Real.sqrt ((N : ℝ) / a.natAbs) : ℂ) ^ Fintype.card n *
        (Real.sqrt ((a.natAbs : ℝ) * N) : ℂ) ^ Fintype.card n = (N : ℂ) ^ Fintype.card n := by
      rw [← mul_pow, hsqN]
    linear_combination ((Real.sqrt δ : ℂ) *
      (Real.sqrt ((a.natAbs : ℝ) * N) : ℂ) ^ Fintype.card n * (2 : ℂ) ^ Fintype.card n *
        conj ε) * hS + (δ : ℂ) ^ Fintype.card n * h4 -
      ((2 : ℂ) ^ Fintype.card n * (δ : ℂ) ^ Fintype.card n * (2 : ℂ) ^ Fintype.card n * R *
        (Real.sqrt δ : ℂ) * Real.sqrt δ * ((Real.sqrt ((N : ℝ) / a.natAbs) : ℂ) ^ Fintype.card n *
        (Real.sqrt ((a.natAbs : ℝ) * N) : ℂ) ^ Fintype.card n)) * hεinv -
      ((2 : ℂ) ^ Fintype.card n * (δ : ℂ) ^ Fintype.card n * (2 : ℂ) ^ Fintype.card n * R *
        (δ : ℂ)) * hpow -
      ((2 : ℂ) ^ Fintype.card n * (δ : ℂ) ^ Fintype.card n * (2 : ℂ) ^ Fintype.card n * R *
        ((Real.sqrt ((N : ℝ) / a.natAbs) : ℂ) ^ Fintype.card n *
        (Real.sqrt ((a.natAbs : ℝ) * N) : ℂ) ^ Fintype.card n)) * hsq

end Canon

end
