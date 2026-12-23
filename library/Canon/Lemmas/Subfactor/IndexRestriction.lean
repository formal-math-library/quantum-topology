import Canon.Lemmas.Subfactor.AlgebraicTower
import Canon.Lemmas.Subfactor.ConditionalExpectation
import Canon.Lemmas.VonNeumann.Trace
import Canon.Subfactor.PimsnerPopa
import Canon.Subfactor.Factor

/-!
# Jones' restriction for a trace-preserving conditional expectation with a Pimsner–Popa basis

Let `N ≤ M` be von Neumann algebras, `τ` a trace of `M`, `E` a `τ`-preserving conditional
expectation of `M` onto `N` and `b` a finite Pimsner–Popa basis for `E` whose index
`∑ b i * star (b i)` is the scalar `c`. Then `c ≥ 4` or `c = 4 cos² (π/n)` for an integer
`n ≥ 3` (`Subfactor.restriction_of_pimsnerPopaBasis`). The proof instantiates the algebraic tower
of `Canon.Lemmas.Subfactor.AlgebraicTower` on the `*`-algebra of elements of `M`.
-/

open scoped ComplexOrder

universe u v

namespace Subfactor

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {N M : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ} {E : (H →L[ℂ] H) → (H →L[ℂ] H)}
variable {ι : Type v} [Fintype ι] {b : ι → H →L[ℂ] H}

/-- The scalar index of a Pimsner–Popa basis on an algebra with a trace is positive. -/
theorem index_pos_of_pimsnerPopaBasis (hτ : M.IsTrace τ)
    (hb : IsQuasiBasis M E b) {c : ℝ}
    (hc : ∑ i, b i * star (b i) = (c : ℂ) • (1 : H →L[ℂ] H)) : 0 < c := by
  have hbM : ∀ i, b i ∈ M := hb.1
  have hsum : τ (∑ i, b i * star (b i)) = ∑ i, τ (star (star (b i)) * star (b i)) := by
    rw [hτ.map_sum _ _ fun i _ => mul_mem (hbM i) (star_mem (hbM i))]
    exact Finset.sum_congr rfl fun i _ => by rw [star_star]
  have hc' : τ (∑ i, b i * star (b i)) = (c : ℂ) := by
    rw [hc, hτ.map_smul _ (one_mem M), hτ.map_one, mul_one]
  have hnn : ∀ i, 0 ≤ τ (star (star (b i)) * star (b i)) := fun i =>
    hτ.star_mul_self_nonneg (star_mem (hbM i))
  have hc0 : (0 : ℂ) ≤ (c : ℂ) := by
    rw [← hc', hsum]
    exact Finset.sum_nonneg fun i _ => hnn i
  have hc0' : 0 ≤ c := Complex.zero_le_real.mp hc0
  rcases hc0'.lt_or_eq with h | h
  · exact h
  · exfalso
    have hz : ∑ i, τ (star (star (b i)) * star (b i)) = 0 := by
      rw [← hsum, hc', ← h, Complex.ofReal_zero]
    have hzi : ∀ i, b i = 0 := by
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnn i).mp hz i (Finset.mem_univ i)
      have h0 := hτ.eq_zero_of_star_mul_self (star_mem (hbM i)) this
      simpa using congrArg star h0
    have h1 : (1 : H →L[ℂ] H) = 0 := by
      rw [← hb.2 1 (one_mem M)]
      exact Finset.sum_eq_zero fun i _ => by rw [hzi i, zero_mul]
    have := hτ.map_one
    rw [h1, hτ.map_zero] at this
    exact zero_ne_one this

/-- The finite-index datum on the `*`-algebra of elements of `M` attached to a trace-preserving
conditional expectation with a Pimsner–Popa basis of scalar index `c`. -/
noncomputable def datumOfPimsnerPopaBasis (hτ : M.IsTrace τ)
    (hE : IsExpectation N M E) (hτE : ∀ x ∈ M, τ (E x) = τ x)
    (hb : IsQuasiBasis M E b) {c : ℝ}
    (hc : ∑ i, b i * star (b i) = (c : ℂ) • (1 : H →L[ℂ] H)) :
    AlgebraicTower.Datum M.toStarSubalgebra ι where
  E :=
    { toFun := fun x => ⟨E x.1, hE.map_mem' x.2⟩
      map_add' := fun x y => Subtype.ext (hE.map_add x.2 y.2)
      map_smul' := fun a x => Subtype.ext (hE.map_smul a x.2) }
  tr :=
    { toFun := fun x => τ x.1
      map_add' := fun x y => hτ.map_add x.2 y.2
      map_smul' := fun a x => hτ.map_smul a x.2 }
  u := fun i => ⟨b i, hb.1 i⟩
  τ := c⁻¹
  τ_pos := inv_pos.mpr (index_pos_of_pimsnerPopaBasis hτ hb hc)
  E_one := Subtype.ext hE.map_one
  E_mul_left := fun x y => Subtype.ext (hE.map_mul_left (hE.map_mem x.2) y.2)
  E_mul_right := fun x y => Subtype.ext (hE.map_mul_right x.2 (hE.map_mem y.2))
  E_star := fun x => Subtype.ext (hE.map_star x.2)
  tr_comm := fun x y => hτ.mul_comm x.2 y.2
  tr_one := hτ.map_one
  tr_pos := fun x => (Complex.nonneg_iff.mp (hτ.star_mul_self_nonneg x.2)).1
  tr_E := fun x => hτE x.1 x.2
  basis := fun x => Subtype.ext (by
    rw [AddSubmonoidClass.coe_finsetSum]
    exact hb.2 x.1 x.2)
  index := Subtype.ext (by
    rw [AddSubmonoidClass.coe_finsetSum, inv_inv]
    exact hc)

/-- **Jones' restriction** for a trace-preserving conditional expectation with a finite
Pimsner–Popa basis of scalar index `c`: `c ≥ 4` or `c = 4 cos² (π/n)` for an integer `n ≥ 3`. -/
theorem restriction_of_pimsnerPopaBasis (hτ : M.IsTrace τ)
    (hE : IsExpectation N M E) (hτE : ∀ x ∈ M, τ (E x) = τ x)
    (hb : IsQuasiBasis M E b) {c : ℝ}
    (hc : ∑ i, b i * star (b i) = (c : ℂ) • (1 : H →L[ℂ] H)) :
    4 ≤ c ∨ ∃ n : ℕ, 3 ≤ n ∧ c = 4 * Real.cos (Real.pi / n) ^ 2 := by
  have hpos := index_pos_of_pimsnerPopaBasis hτ hb hc
  rcases (datumOfPimsnerPopaBasis hτ hE hτE hb hc).restriction with h | ⟨n, hn, h⟩
  · left
    have h' : c⁻¹ ≤ 1 / 4 := h
    rw [inv_le_comm₀ hpos (by norm_num)] at h'
    linarith
  · right
    refine ⟨n, hn, ?_⟩
    have h' : c⁻¹⁻¹ = 4 * Real.cos (Real.pi / n) ^ 2 := h
    rwa [inv_inv] at h'

/-- For `n ≥ 3` the number `4 cos² (π / n)` lies in `[1, 4)`. -/
theorem ofReal_four_mul_cos_sq_mem_Ico {n : ℕ} (hn : 3 ≤ n) :
    ENNReal.ofReal (4 * Real.cos (Real.pi / n) ^ 2) ∈ Set.Ico (1 : ENNReal) 4 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < Real.pi / n := div_pos Real.pi_pos hn0
  have hle : Real.pi / n ≤ Real.pi / 3 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hn3
  have hcos : 1 / 2 ≤ Real.cos (Real.pi / n) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hpos.le (by linarith [Real.pi_pos]) hle
  have hcos1 : Real.cos (Real.pi / n) < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hpos
  constructor
  · rw [show (1 : ENNReal) = ENNReal.ofReal 1 by simp]
    apply ENNReal.ofReal_le_ofReal
    nlinarith
  · rw [show (4 : ENNReal) = ENNReal.ofReal 4 by norm_num]
    rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    nlinarith

end Subfactor
