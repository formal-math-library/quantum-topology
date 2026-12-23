/-
The leading exponents of a Neumann–Zagier datum modulo `4 π²`.
-/
import Canon.KnotResurgence.ComplexVolume
import Canon.Lemmas.FurtherTheory.KnotResurgence.CriticalSolutions.Surjective
import Canon.Lemmas.Supplements.KnotResurgence.RowParity
import Canon.Lemmas.KnotResurgence.VolumeData

/-!
# The leading exponents modulo `4 π²`

The leading exponents over given shapes differ by multiples of `2 π²`, which depend on the periods
of the logarithms of the shapes.  For the exterior of a knot and a loop along its meridian the
periods are integral combinations of the rows of the datum, and by the parity of the rows the
exponents differ by multiples of `4 π²`.

## Main results

* `Supplements.ExponentLattice.exists_sub_eq_of_isLeadingValue`: the difference of two leading
  exponents.
* `Supplements.ExponentLattice.exists_sub_eq_of_isMeridianLoop`: the case of a knot.
-/

noncomputable section

open Finset Complex

open scoped Real Matrix

namespace Supplements.ExponentLattice

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A quadratic form with integral symmetric matrix has the parity of its diagonal. -/
theorem two_dvd_sum_sum_sub {S : Matrix ι ι ℤ} (hS : S.IsSymm) (c : ι → ℤ) :
    2 ∣ ∑ i, ∑ k, c i * c k * S i k - ∑ i, c i * S i i := by
  have h : ∑ p ∈ univ.offDiag, ((c p.1 * c p.2 * S p.1 p.2 : ℤ) : ZMod 2) = 0 := by
    refine sum_involution (fun p _ => p.swap) (fun p _ => ?_) (fun p hp _ h => ?_)
      (fun p hp => ?_) fun p _ => p.swap_swap
    · rw [Prod.fst_swap, Prod.snd_swap, mul_comm (c p.2), hS.apply, ← two_mul]
      exact zero_mul _
    · exact (mem_offDiag.1 hp).2.2 (congrArg Prod.snd h)
    · simpa [eq_comm] using hp
  have h2 : ∑ i, ∑ k, c i * c k * S i k =
      ∑ i, c i * c i * S i i + ∑ p ∈ univ.offDiag, c p.1 * c p.2 * S p.1 p.2 := by
    rw [← sum_product', ← diag_union_offDiag, sum_union (disjoint_diag_offDiag _), sum_diag]
  rw [h2, add_sub_right_comm, ← sum_sub_distrib]
  refine dvd_add (dvd_sum fun i _ => ?_) ?_
  · rw [← sub_mul, ← mul_sub_one]
    exact ((Int.even_mul_pred_self _).two_dvd).mul_right _
  · rw [← Int.cast_sum] at h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h

variable (D : NeumannZagierDatum ι)

/-- If `(A B)` takes every integral value, the integral solutions of the homogeneous equations are
the integral combinations of the rows. -/
theorem exists_eq_mulVec_transpose (hs : ∀ m : ι → ℤ, ∃ k l, D.A *ᵥ k + D.B *ᵥ l = m)
    {a b : ι → ℤ} (h : D.A *ᵥ a + D.B *ᵥ b = 0) :
    ∃ c : ι → ℤ, a = D.Bᵀ *ᵥ c ∧ b = -(D.Aᵀ *ᵥ c) := by
  have key {x y : ι → ℤ} (hxy : D.A *ᵥ x + D.B *ᵥ y = 0) : a ⬝ᵥ y - b ⬝ᵥ x = 0 := by
    have e {x y : ι → ℤ} (hxy : D.A *ᵥ x + D.B *ᵥ y = 0) (i : ι) :
        ∑ j, ((D.A i j : ℂ) * (x j : ℂ) + (D.B i j : ℂ) * (y j : ℂ)) = 0 := by
      have := congrArg (Int.cast : ℤ → ℂ) (congrFun hxy i)
      simpa [Matrix.mulVec, dotProduct, sum_add_distrib] using this
    have := D.sum_symplectic_eq_zero (e h) (e hxy)
    rw [← Int.cast_inj (α := ℂ)]
    simpa [dotProduct, sum_sub_distrib] using this
  choose u v huv using fun i => hs (Pi.single i 1)
  let U : Matrix ι ι ℤ := Matrix.of fun j i => u i j
  let V : Matrix ι ι ℤ := Matrix.of fun j i => v i j
  have hUV (w : ι → ℤ) : D.A *ᵥ (U *ᵥ w) + D.B *ᵥ (V *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec,
      show D.A * U + D.B * V = 1 from ?_, Matrix.one_mulVec]
    ext i j
    have := congrFun (huv j) i
    simpa [U, V, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply]
      using this
  refine ⟨a ᵥ* V - b ᵥ* U, ?_, ?_⟩ <;> rw [Matrix.mulVec_transpose]
  · refine dotProduct_eq _ _ fun e => sub_eq_zero.1 ?_
    have := key (x := -(U *ᵥ (D.B *ᵥ e))) (y := e - V *ᵥ (D.B *ᵥ e)) (by
      rw [Matrix.mulVec_neg, Matrix.mulVec_sub]
      linear_combination (norm := abel) -hUV (D.B *ᵥ e))
    simp only [dotProduct_sub, dotProduct_neg, Matrix.dotProduct_mulVec, Matrix.sub_vecMul,
      sub_dotProduct, Matrix.vecMul_vecMul] at this ⊢
    linear_combination this
  · refine dotProduct_eq _ _ fun e => sub_eq_zero.1 ?_
    have := key (x := e - U *ᵥ (D.A *ᵥ e)) (y := -(V *ᵥ (D.A *ᵥ e))) (by
      rw [Matrix.mulVec_neg, Matrix.mulVec_sub]
      linear_combination (norm := abel) -hUV (D.A *ᵥ e))
    simp only [dotProduct_sub, dotProduct_neg, Matrix.dotProduct_mulVec, Matrix.sub_vecMul,
      sub_dotProduct, Matrix.vecMul_vecMul, neg_dotProduct] at this ⊢
    linear_combination -this

/-- The integral solutions of the homogeneous equations are even for the flattening. -/
theorem two_dvd_of_mulVec_eq_zero (hs : ∀ m : ι → ℤ, ∃ k l, D.A *ᵥ k + D.B *ᵥ l = m)
    (hν : ∀ i, 2 ∣ ∑ j, D.A i j * D.B i j - D.ν i) {a b : ι → ℤ}
    (h : D.A *ᵥ a + D.B *ᵥ b = 0) : 2 ∣ a ⬝ᵥ D.f'' - b ⬝ᵥ D.f - a ⬝ᵥ b := by
  obtain ⟨c, rfl, rfl⟩ := exists_eq_mulVec_transpose D hs h
  have hS : (D.B * D.Aᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, D.mul_transpose_eq]
  have h1 := two_dvd_sum_sum_sub hS c
  have h2 : ∑ i, ∑ k, c i * c k * (D.B * D.Aᵀ) i k = c ⬝ᵥ (D.B * D.Aᵀ) *ᵥ c := by
    simp only [dotProduct, Matrix.mulVec, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  have h3 : 2 ∣ ∑ i, c i * ((D.B * D.Aᵀ) i i - D.ν i) := dvd_sum fun i _ => by
    refine Dvd.dvd.mul_left ?_ _
    simpa [Matrix.mul_apply, mul_comm (D.B i _)] using hν i
  have h4 : c ⬝ᵥ D.A *ᵥ D.f + c ⬝ᵥ D.B *ᵥ D.f'' = ∑ i, c i * D.ν i := by
    rw [← dotProduct_add, D.flattening, dotProduct]
  simp only [mul_sub, sum_sub_distrib] at h3
  rw [h2, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec] at h1
  rw [Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec] at h4
  simp only [Matrix.mulVec_transpose, neg_dotProduct, dotProduct_neg, sub_neg_eq_add] at h1 ⊢
  omega

variable {D}

/-- **Leading exponents over the same shapes**: their difference in terms of the periods of the
logarithms. -/
theorem exists_sub_eq_of_isLeadingValue {m : ℤ} {V V' : ℂ} (h : D.IsLeadingValue m V)
    (h' : D.IsLeadingValue m V') : ∃ a b k : ι → ℤ, D.A *ᵥ a + D.B *ᵥ b = 0 ∧
      V - V' = 2 * π ^ 2 * (a ⬝ᵥ D.f'' - b ⬝ᵥ D.f - a ⬝ᵥ b - 2 * k ⬝ᵥ a : ℤ) := by
  obtain ⟨Z, Z'', hexp, heq, rfl⟩ := h
  obtain ⟨W, W'', hexp', heq', rfl⟩ := h'
  choose a ha using fun j => exp_eq_exp_iff_exists_int.1 ((hexp j).1.trans (hexp' j).1.symm)
  choose b hb using fun j => exp_eq_exp_iff_exists_int.1 ((hexp j).2.trans (hexp' j).2.symm)
  choose k hk using fun j => exp_eq_exp_iff_exists_int.1
    ((hexp' j).2.trans (exp_log (by rw [← (hexp j).2]; exact exp_ne_zero _)).symm)
  have h0 (i : ι) : ∑ j, ((D.A i j : ℂ) * (Z j - W j) + (D.B i j : ℂ) * (Z'' j - W'' j)) = 0 := by
    rw [← sub_eq_zero.2 ((heq i).trans (heq' i).symm), ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  have hs := D.sum_symplectic_eq_zero
    (x := fun j => W j - π * I * D.f j) (y := fun j => W'' j - π * I * D.f'' j)
    (x' := fun j => Z j - W j) (y' := fun j => Z'' j - W'' j) (fun i => ?_) h0
  · refine ⟨a, b, k, funext fun i => ?_, ?_⟩
    · have h1 := h0 i
      simp only [ha, hb, add_sub_cancel_left] at h1
      have h2 : (2 * π * I : ℂ) * ((D.A *ᵥ a + D.B *ᵥ b) i : ℤ) = 0 := by
        rw [← h1]
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, ← sum_add_distrib, Int.cast_sum,
          Int.cast_add, Int.cast_mul, mul_sum]
        exact sum_congr rfl fun j _ => by ring
      exact_mod_cast (mul_eq_zero.1 h2).resolve_left two_pi_I_ne_zero
    · rw [add_sub_add_left_eq_sub, ← sum_sub_distrib, ← add_zero (2 * (π : ℂ) ^ 2 * _),
        ← mul_zero (2⁻¹ : ℂ), ← hs]
      simp only [dotProduct, mul_sum _ _ (2 : ℤ), ← sum_sub_distrib]
      rw [Int.cast_sum, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [ha j, hb j, hk j]
      push_cast
      linear_combination (π : ℂ) ^ 2 * (2 * (a j : ℂ) * b j + 4 * k j * a j + 2 * b j * D.f j -
        2 * a j * D.f'' j) * I_sq
  · have hν := congrArg (Int.cast : ℤ → ℂ) (congrFun D.flattening i)
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Int.cast_add, Int.cast_sum,
      Int.cast_mul] at hν
    rw [← sub_eq_zero.2 (heq' i), ← hν, ← sum_add_distrib, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring

open scoped Manifold in
/-- **The leading exponents of a knot**: for a triangulation of the exterior of a knot and a loop
along its meridian, those over the same shapes differ by multiples of `4 π²`. -/
theorem exists_sub_eq_of_isMeridianLoop
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {N : Knot.Tube K} {T : TuraevViro.GluedTetrahedra ↥N.exterior} {L : T.CuspLoop}
    (hT : T.IsOneCusped) (hL : N.IsMeridianLoop T L) {tet : ι ≃ T.Tet}
    (hD : T.HasNeumannZagierRows tet L D.A D.B D.ν) {m : ℤ} {V V' : ℂ}
    (h : D.IsLeadingValue m V) (h' : D.IsLeadingValue m V') :
    ∃ j : ℤ, V - V' = 4 * π ^ 2 * j := by
  obtain ⟨a, b, k, hab, e⟩ := exists_sub_eq_of_isLeadingValue h h'
  obtain ⟨j, hj⟩ := two_dvd_of_mulVec_eq_zero D
    (FurtherTheory.CriticalSolutions.exists_mulVec_add_mulVec_eq hT hL hD)
    (RowParity.two_dvd_sum_mul_sub hD) hab
  refine ⟨j - k ⬝ᵥ a, ?_⟩
  rw [e, hj]
  push_cast
  ring

end Supplements.ExponentLattice

end
