import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Diagonalisation of unitary matrices

A unitary matrix is unitarily conjugate to a diagonal one with entries of modulus one: for a point
`w` of the circle that is no eigenvalue of `g`, the Cayley transform `i (w + g) (w - g)⁻¹` is
Hermitian, and `g` is diagonal in its eigenbasis.

## Main results

* `Canon.exists_unitary_diagonal`
* `Canon.eq_one_of_unitary_of_trace_eq_card`
-/

open Matrix

namespace Canon

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A unitary matrix is unitarily conjugate to a diagonal one with entries on the circle. -/
theorem exists_unitary_diagonal {g : Matrix ι ι ℂ} (hg : g ∈ unitaryGroup ι ℂ) :
    ∃ (U : unitaryGroup ι ℂ) (d : ι → Circle),
      g = (U : Matrix ι ι ℂ) * diagonal (fun i => (d i : ℂ)) * star (U : Matrix ι ι ℂ) := by
  obtain ⟨w, hw⟩ : ∃ w : Circle, ¬ g.charpoly.IsRoot (w : ℂ) := by
    have hfin : {z : Circle | g.charpoly.IsRoot (z : ℂ)}.Finite :=
      (Polynomial.finite_setOfPred_isRoot g.charpoly_monic.ne_zero).preimage
        Subtype.val_injective.injOn
    have := (Set.Ioo_infinite (zero_lt_one' ℝ)).to_subtype
    have : Infinite Circle := Infinite.of_injective (fun x : Set.Ioo (0 : ℝ) 1 => Circle.exp x)
      fun x y h => Subtype.ext (by
        obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
        have hk0 : k = 0 := by
          have h1 : |(k : ℝ)| * (2 * Real.pi) < 1 := by
            rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, show (k : ℝ) * (2 * Real.pi) = x - y by
              linarith, abs_lt]
            constructor <;> linarith [x.2.1, x.2.2, y.2.1, y.2.2]
          by_contra hne
          have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
          nlinarith [Real.two_le_pi]
        simpa [hk0] using hk)
    exact hfin.exists_notMem
  set M : Matrix ι ι ℂ := (w : ℂ) • 1 - g with hM
  have hdet : IsUnit M.det := by
    rw [isUnit_iff_ne_zero, hM, smul_one_eq_diagonal, ← scalar_apply, ← eval_charpoly]
    exact hw
  have hgg' : star g * g = 1 := mem_unitaryGroup_iff'.1 hg
  set H : Matrix ι ι ℂ := Complex.I • (((w : ℂ) • 1 + g) * M⁻¹) with hHdef
  have hc : ((w : ℂ) • 1 + g) * M = M * ((w : ℂ) • 1 + g) := by
    simp only [hM, mul_sub, add_mul, mul_add, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul,
      mul_one, smul_add, smul_sub]
    abel
  have hHM : H * M = Complex.I • ((w : ℂ) • 1 + g) := by
    rw [hHdef, smul_mul_assoc, mul_assoc, nonsing_inv_mul M hdet, mul_one]
  have hMH : M * H = Complex.I • ((w : ℂ) • 1 + g) := by
    rw [hHdef, mul_smul_comm, ← mul_assoc, ← hc, mul_assoc, mul_nonsing_inv M hdet, mul_one]
  have hherm : H.IsHermitian := by
    refine ((isUnit_iff_isUnit_det M).2 hdet).mul_left_injective ?_
    refine (((isUnit_iff_isUnit_det M).2 hdet).star).mul_right_injective ?_
    have hw1 : star (w : ℂ) * (w : ℂ) = 1 := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe,
        Complex.ofReal_one]
    show star M * (star H * M) = star M * (H * M)
    rw [← mul_assoc, ← star_mul, hHM, hM, star_smul, star_add, star_sub, star_smul, star_one]
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
      one_mul, mul_one, hgg', Complex.star_def, Complex.conj_I, smul_add, smul_sub]
    rw [← Complex.star_def]
    match_scalars <;> first
      | ring1
      | linear_combination (-2 * Complex.I) * hw1
  set V := hherm.eigenvectorUnitary
  refine ⟨V, ?_⟩
  have hD : star (V : Matrix ι ι ℂ) * H * (V : Matrix ι ι ℂ) =
      diagonal (RCLike.ofReal ∘ hherm.eigenvalues) := by
    simpa [Unitary.conjStarAlgAut_apply] using hherm.conjStarAlgAut_star_eigenvectorUnitary
  have hV : star (V : Matrix ι ι ℂ) * V = 1 := mem_unitaryGroup_iff'.1 V.2
  have hV' : (V : Matrix ι ι ℂ) * star (V : Matrix ι ι ℂ) = 1 := mem_unitaryGroup_iff.1 V.2
  set e := hherm.eigenvalues
  have hg' : ∀ i j, (star (V : Matrix ι ι ℂ) * g * (V : Matrix ι ι ℂ)) i j *
      ((e j : ℂ) + Complex.I) =
      if i = j then (w : ℂ) * ((e j : ℂ) - Complex.I) else 0 := by
    intro i j
    have h1 : g * (H + Complex.I • 1) = (w : ℂ) • (H - Complex.I • 1) := by
      rw [hM, sub_mul, smul_mul_assoc, one_mul] at hMH
      have : g * H = (w : ℂ) • H - Complex.I • ((w : ℂ) • 1 + g) := by
        rw [← hMH, sub_sub_cancel]
      rw [mul_add, this, mul_smul_comm, mul_one, smul_add, smul_sub, smul_comm Complex.I]
      abel
    have hk : ∀ X : Matrix ι ι ℂ,
        (V : Matrix ι ι ℂ) * (star (V : Matrix ι ι ℂ) * X) = X := fun X => by
      rw [← mul_assoc, hV', one_mul]
    have h2 : star (V : Matrix ι ι ℂ) * g * (V : Matrix ι ι ℂ) *
        (diagonal (RCLike.ofReal ∘ e) + Complex.I • 1) =
          (w : ℂ) • (diagonal (RCLike.ofReal ∘ e) - Complex.I • 1) := by
      calc _ = star (V : Matrix ι ι ℂ) * (g * (H + Complex.I • 1)) * (V : Matrix ι ι ℂ) := by
            rw [← hD]
            simp only [mul_add, add_mul, mul_assoc, hk, mul_smul_comm, smul_mul_assoc, mul_one]
        _ = _ := by
            rw [h1, ← hD]
            simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, hV]
    have := congrFun (congrFun h2 i) j
    simp only [← diagonal_one, ← diagonal_smul, diagonal_add, diagonal_sub, mul_diagonal,
      Function.comp_apply, Pi.smul_apply, smul_eq_mul, mul_one, diagonal_apply,
      Matrix.smul_apply] at this
    refine this.trans ?_
    split_ifs with h
    · subst h; rfl
    · simp
  have hne : ∀ j, (e j : ℂ) + Complex.I ≠ 0 := fun j h => by
    simpa using congrArg Complex.im h
  have hn : ∀ i, ‖((e i : ℂ) - Complex.I) / ((e i : ℂ) + Complex.I)‖ = 1 := fun i => by
    rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 (hne i)),
      ← Complex.norm_conj ((e i : ℂ) - Complex.I)]
    simp
  let d : ι → Circle := fun i =>
    ⟨((e i : ℂ) - Complex.I) / ((e i : ℂ) + Complex.I), mem_sphere_zero_iff_norm.2 (hn i)⟩
  refine ⟨fun i => w * d i, ?_⟩
  have : star (V : Matrix ι ι ℂ) * g * (V : Matrix ι ι ℂ) = diagonal fun i =>
      (w : ℂ) * (((e i : ℂ) - Complex.I) / ((e i : ℂ) + Complex.I)) := by
    ext i j
    rw [diagonal_apply, ← mul_left_inj' (hne j), hg']
    split_ifs with h
    · subst h; field_simp [hne i]
    · rw [zero_mul]
  show g = (V : Matrix ι ι ℂ) * diagonal (fun i =>
    (w : ℂ) * (((e i : ℂ) - Complex.I) / ((e i : ℂ) + Complex.I))) * star (V : Matrix ι ι ℂ)
  rw [← this]
  simp only [← mul_assoc, hV', one_mul]
  rw [mul_assoc, hV', mul_one]

/-- A unitary matrix whose trace is its size is one. -/
theorem eq_one_of_unitary_of_trace_eq_card {g : Matrix ι ι ℂ} (hg : g ∈ unitaryGroup ι ℂ)
    (ht : g.trace = Fintype.card ι) : g = 1 := by
  obtain ⟨U, d, rfl⟩ := exists_unitary_diagonal hg
  rw [trace_mul_cycle, mem_unitaryGroup_iff'.1 U.2, one_mul, trace_diagonal] at ht
  have hre : ∀ i, ((d i : ℂ)).re = 1 := by
    have hle : ∀ i ∈ Finset.univ, ((d i : ℂ)).re ≤ 1 := fun i _ =>
      (Complex.re_le_norm _).trans_eq (Circle.norm_coe _)
    have hsum : ∑ i, ((d i : ℂ)).re = ∑ _i : ι, (1 : ℝ) := by
      rw [← Complex.re_sum, ht]
      simp
    exact fun i => (Finset.sum_eq_sum_iff_of_le hle).1 hsum i (Finset.mem_univ i)
  have hd : (fun i => ((d i : ℂ))) = 1 := by
    funext i
    refine Complex.ext (by simpa using hre i) ?_
    have := Circle.normSq_coe (d i)
    rw [Complex.normSq_apply, hre i] at this
    simpa using this
  rw [hd, Pi.one_def, diagonal_one, mul_one, mem_unitaryGroup_iff.1 U.2]

end Canon
