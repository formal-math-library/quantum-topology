import Canon.Other.Proofs.Category.FSIndicator
import Canon.Other.Proofs.Lemmas.Category.Modular.Integrality
import Canon.Other.Proofs.Lemmas.Category.Modular.GaussSum
import Canon.Other.Proofs.Lemmas.Category.Modular.Vafa
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# The Frobenius–Schur exponent and the order of the twists

Suppose the indicators of a pre-modular category over the complex numbers are the Gauss-type sums
`ν n X = D⁻¹ ∑ N(i,X;j) d i d j (θ j / θ i) ^ n`. Summed against the dimensions they give a mean of
roots of unity with positive weights, so all indicators are the dimensions exactly when every
twist has `n`-th power `1`: the exponent is the order of the T-matrix.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsFusionCategory ℂ C] [Finite (SimpleClass C)]

/-- A mean, with positive weights, of quotients of numbers on the unit circle equals `1` only if
the numbers are equal. -/
theorem eq_of_sum_mul_div_eq_sq {I : Type*} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 < w i)
    (z : I → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (h : ∑ i, ∑ j, (w i * w j : ℂ) * (z i / z j) = ((∑ i, w i : ℝ) : ℂ) ^ 2) (i j : I) :
    z i = z j := by
  have hzero : ∑ i, ∑ j, w i * w j * (1 - (z i / z j).re) = 0 := by
    have h' := congrArg Complex.re h
    simp only [Complex.re_sum, ← Complex.ofReal_mul, Complex.re_ofReal_mul,
      Complex.ofReal_re, sq, Finset.sum_mul_sum] at h'
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, h', sub_self]
  have hle : ∀ i j, 0 ≤ w i * w j * (1 - (z i / z j).re) := fun i j =>
    mul_nonneg (mul_nonneg (hw i).le (hw j).le) (sub_nonneg.2
      ((Complex.re_le_norm _).trans (by rw [norm_div, hz, hz, div_one])))
  have hij := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hle i j).1
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => hle i j).1 hzero i (Finset.mem_univ i)) j (Finset.mem_univ j)
  have hre : (z i / z j).re = 1 := by
    have := (mul_eq_zero.1 hij).resolve_left (mul_pos (hw i) (hw j)).ne'
    linarith
  have hn : Complex.normSq (z i / z j) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_div, hz, hz, div_one, one_pow]
  rw [Complex.normSq_apply, hre, one_mul, add_eq_left, mul_self_eq_zero] at hn
  have h1 : z i / z j = 1 := Complex.ext hre hn
  exact (div_eq_one_iff_eq fun h0 => by simpa [h0] using hz j).1 h1

section TMatrix

variable {k : Type w} [Field k] [IsAlgClosed k] {D : Type u} [Category.{v} D] [Abelian D]
  [Linear k D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] [RigidCategory D]
  [BraidedCategory D] [RibbonCategory D] [IsFusionCategory k D] [Finite (SimpleClass D)]

/-- The T-matrix has `n`-th power `1` exactly when every twist has. -/
theorem tMatrix_pow_eq_one_iff (n : ℕ) :
    tMatrix k D ^ n = 1 ↔ ∀ s : SimpleClass D, twistScalar k s.rep ^ n = 1 := by
  rw [tMatrix, Matrix.diagonal_pow, ← Matrix.diagonal_one, Matrix.diagonal_eq_diagonal_iff]
  rfl

/-- The T-matrix has finite order. -/
theorem isOfFinOrder_tMatrix [CharZero k] : IsOfFinOrder (tMatrix k D) := by
  refine isOfFinOrder_iff_pow_eq_one.2
    ⟨∏ s : SimpleClass D, orderOf (twistScalar k s.rep),
      Finset.prod_pos fun s _ => (isOfFinOrder_twistScalar s).orderOf_pos,
      (tMatrix_pow_eq_one_iff _).2 fun s =>
        orderOf_dvd_iff_pow_eq_one.1 (Finset.dvd_prod_of_mem _ (Finset.mem_univ s))⟩

end TMatrix

/-- If the indicators are given by the sums over pairs of simple objects, the Frobenius–Schur
exponent is the order of the T-matrix. -/
theorem fsExponent_eq_orderOf_tMatrix_of_formula
    (H : ∀ (X : C) (n : ℕ), sphericalDim ℂ C * fsIndicator ℂ X (n + 1) =
      ∑ i : SimpleClass C, ∑ j : SimpleClass C, qdim ℂ i.rep * qdim ℂ j.rep *
        (multiplicity ℂ (i.rep ⊗ X) j : ℂ) * twistScalar ℂ j.rep ^ (n + 1) *
          (twistScalar ℂ i.rep ^ (n + 1))⁻¹) :
    fsExponent ℂ C = orderOf (tMatrix ℂ C) := by
  classical
  have := simple_unit ℂ (C := C)
  have hD : sphericalDim ℂ C ≠ 0 := sphericalDim_ne_zero
  have hDs : sphericalDim ℂ C = ∑ s : SimpleClass C, qdim ℂ s.rep ^ 2 :=
    sphericalDim_eq_globalDim.trans globalDim_eq_sum_qdim_sq
  have hcond : ∀ (n : ℕ) (X : C),
      fsIndicator ℂ X n • 𝟙 (𝟙_ C) = catDim X ↔ fsIndicator ℂ X n = qdim ℂ X := fun n X => by
    rw [qdim]
    exact ⟨fun h => (endScalar_eq_iff.2 h.symm).symm, fun h => by rw [h, endScalar_smul_id]⟩
  have key : ∀ n : ℕ, 0 < n → ((∀ X : C, Simple X → fsIndicator ℂ X n • 𝟙 (𝟙_ C) = catDim X) ↔
      tMatrix ℂ C ^ n = 1) := by
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
    simp only [hcond, tMatrix_pow_eq_one_iff]
    constructor
    · intro h
      have hsum : ∑ i : SimpleClass C, ∑ j : SimpleClass C, qdim ℂ i.rep ^ 2 *
          qdim ℂ j.rep ^ 2 * (twistScalar ℂ j.rep / twistScalar ℂ i.rep) ^ (n + 1) =
          sphericalDim ℂ C ^ 2 := by
        symm
        calc sphericalDim ℂ C ^ 2
            = ∑ X : SimpleClass C, qdim ℂ X.rep *
              (sphericalDim ℂ C * fsIndicator ℂ X.rep (n + 1)) := by
              rw [sq]
              conv_lhs => arg 2; rw [hDs]
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun X _ => by rw [h _ inferInstance]; ring
          _ = _ := by
              simp only [H, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              calc _ = (∑ X : SimpleClass C,
                    (multiplicity ℂ (i.rep ⊗ X.rep) j : ℂ) * qdim ℂ X.rep) *
                    (qdim ℂ i.rep * qdim ℂ j.rep *
                      (twistScalar ℂ j.rep / twistScalar ℂ i.rep) ^ (n + 1)) := by
                    rw [Finset.sum_mul]
                    exact Finset.sum_congr rfl fun X _ => by rw [div_pow]; ring
                _ = _ := by rw [sum_multiplicity_mul_qdim]; ring
      have hreal : ∀ s : SimpleClass C, ((qdim ℂ s.rep).re : ℂ) = qdim ℂ s.rep := fun s =>
        Complex.conj_eq_iff_re.1 (map_qdim_conj (RingHom.id ℂ) (RingHom.id ℂ)
          (fun W => qdim ℂ W.rep) (fun W => rfl) s)
      have hw : ∀ s : SimpleClass C, 0 < (qdim ℂ s.rep).re ^ 2 := fun s =>
        sq_pos_of_ne_zero fun h0 => qdim_simple_ne_zero (k := ℂ) s.rep
          (by rw [← hreal s, h0, Complex.ofReal_zero])
      intro s
      have e := eq_of_sum_mul_div_eq_sq _ hw (fun s => twistScalar ℂ s.rep ^ (n + 1))
        (fun s => by rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one
          (pow_orderOf_eq_one _) (isOfFinOrder_twistScalar s).orderOf_pos.ne', one_pow])
        (by
          simp only [Complex.ofReal_sum, Complex.ofReal_pow, hreal, ← div_pow, ← hDs]
          rw [Finset.sum_comm, ← hsum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring) s
        (unitClass ℂ C)
      simpa [twistScalar_unitClass] using e
    · intro h X hX
      refine mul_left_cancel₀ hD ?_
      rw [H X n, hDs, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sq, mul_assoc (qdim ℂ i.rep) (qdim ℂ i.rep), ← qdim_tensor,
        qdim_eq_sum_multiplicity (i.rep ⊗ X), Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [h i, h j]; ring
  have hfin : IsOfFinOrder (tMatrix ℂ C) := isOfFinOrder_tMatrix
  refine IsLeast.csInf_eq ⟨⟨hfin.orderOf_pos, (key _ hfin.orderOf_pos).2 (pow_orderOf_eq_one _)⟩,
    fun n hn => orderOf_le_of_pow_eq_one hn.1 ((key n hn.1).1 hn.2)⟩

end Canon
