/-
Discrete groups of Möbius transformations of the upper half-plane: free actions, elements with
a fixed point, and the congruence group of level two.
-/
import Canon.Lemmas.Teichmuller.Moebius
import Mathlib.NumberTheory.ModularForms.ArithmeticSubgroups
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Canon.Lemmas.Teichmuller.Fuchsian.Core

/-!
# Discrete groups of Möbius transformations

Auxiliary facts on discrete subgroups of `SL(2, ℝ)` acting on the upper half-plane, used to
recognise the groups whose quotient is a hyperbolic surface: a discrete group in which only `1`
and `-1` fix a point moves no point to another point near it; an element of a discrete group
that fixes a point has finite order; a matrix that fixes a point is `1`, `-1` or has a trace of
absolute value less than `2`; in the congruence group of level two only `1` and `-1` fix a
point; a matrix a power of which is `1` or `-1` is `1` or `-1` or fixes a point.
-/

open UpperHalfPlane Topology
open scoped MatrixGroups

namespace Teichmuller

/-- A discrete group of Möbius transformations in which only `1` and `-1` fix a point of the
upper half-plane moves no point to another point near it. -/
theorem wandering_of_discrete_of_free (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (hfree : ∀ g ∈ Γ, ∀ z : ℍ, g • z = z → g = 1 ∨ g = -1) (z : ℍ) :
    ∃ U ∈ 𝓝 z, ∀ g : Γ, ∀ u ∈ U, g • u ∈ U → g • u = u := by
  obtain ⟨K, hK, hzK⟩ := exists_compact_mem_nhds z
  have hfin : Set.Finite {γ : Γ | ((γ • ·) '' K ∩ K).Nonempty} :=
    ProperlyDiscontinuousSMul.finite_disjoint_inter_image hK hK
  have hV : ∀ γ : Γ, ∃ V ∈ 𝓝 z, γ • z ≠ z → ∀ u ∈ V, γ • u ∉ V := by
    intro γ
    by_cases hγ : γ • z = z
    · exact ⟨Set.univ, Filter.univ_mem, fun h => absurd hγ h⟩
    · obtain ⟨A, B, hA, hB, hzA, hγB, hAB⟩ := t2_separation (Ne.symm hγ)
      refine ⟨A ∩ (fun u : ℍ => γ • u) ⁻¹' B, ?_, fun _ u hu hγu => ?_⟩
      · exact Filter.inter_mem (hA.mem_nhds hzA)
          ((hB.preimage (continuous_const_smul γ)).mem_nhds hγB)
      · exact Set.disjoint_left.mp hAB hγu.1 hu.2
  choose V hVz hVd using hV
  refine ⟨K ∩ ⋂ γ ∈ hfin.toFinset, V γ, ?_, fun g u hu hgu => ?_⟩
  · exact Filter.inter_mem hzK ((Filter.biInter_finset_mem _).mpr fun γ _ => hVz γ)
  · have hgF : g ∈ hfin.toFinset := by
      rw [Set.Finite.mem_toFinset]
      exact ⟨g • u, ⟨u, hu.1, rfl⟩, hgu.1⟩
    have hfix : g • z = z := by
      by_contra hne
      have h1 : u ∈ V g := Set.mem_iInter₂.mp hu.2 g hgF
      have h2 : g • u ∈ V g := Set.mem_iInter₂.mp hgu.2 g hgF
      exact hVd g hne u h1 h2
    rcases hfree (g : SL(2, ℝ)) g.2 z (by rw [← Subgroup.smul_def]; exact hfix) with h | h
    · rw [Subgroup.smul_def, h, one_smul]
    · rw [Subgroup.smul_def, h, neg_one_smul_eq]

/-- A matrix of `SL(2, ℝ)` that fixes a point of the upper half-plane is `1`, or `-1`, or has a
trace of absolute value less than `2`. -/
theorem sl2_trace_sq_lt_of_fix (g : SL(2, ℝ)) (z : ℍ) (hz : g • z = z) :
    g = 1 ∨ g = -1 ∨ (g 0 0 + g 1 1) ^ 2 < 4 := by
  have him : 0 < z.im := z.im_pos
  have hdet := sl2_det g
  have hfix := congrArg (fun w : ℍ => (w : ℂ)) hz
  simp only [sl2_smul_coe] at hfix
  rw [div_eq_iff (sl2_denom_ne_zero g z)] at hfix
  have hre := congrArg Complex.re hfix
  have him' := congrArg Complex.im hfix
  simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im] at hre him'
  -- `hre : a x + b = x (c x + d) - y (c y)`, `him' : a y = x (c y) + y (c x + d)`
  have h1 : g 0 0 - g 1 1 = 2 * g 1 0 * z.re := by
    have : (g 0 0 - g 1 1 - 2 * g 1 0 * z.re) * z.im = 0 := by
      linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h (ne_of_gt him)
  have h2 : g 0 1 = - g 1 0 * (z.re ^ 2 + z.im ^ 2) := by
    have h3 : g 0 0 = g 1 1 + 2 * g 1 0 * z.re := by linarith
    rw [h3] at hre
    nlinarith
  by_cases hc : g 1 0 = 0
  · have hab : g 0 0 = g 1 1 := by rw [hc] at h1; linarith
    have hb : g 0 1 = 0 := by rw [hc] at h2; simpa using h2
    rw [hc, hab] at hdet
    simp at hdet
    have h11 : g 1 1 = 1 ∨ g 1 1 = -1 := by
      have : (g 1 1 - 1) * (g 1 1 + 1) = 0 := by ring_nf; linarith
      rcases mul_eq_zero.mp this with h | h
      · left; linarith
      · right; linarith
    rcases h11 with h | h
    · left
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hab, hb, hc, h]
    · right; left
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hab, hb, hc, h]
  · right; right
    have hpos : 0 < (g 1 0 * z.im) ^ 2 := by positivity
    have key : (g 0 0 + g 1 1) ^ 2 - 4 = - 4 * (g 1 0 * z.im) ^ 2 := by
      have : (g 0 0 + g 1 1) ^ 2 - 4 = (g 0 0 - g 1 1) ^ 2 + 4 * (g 0 1 * g 1 0) +
          4 * (g 0 0 * g 1 1 - g 0 1 * g 1 0 - 1) := by ring
      rw [this, hdet, h1, h2]
      ring
    linarith

/-- In the congruence group of level two only `1` and `-1` fix a point of the upper half-plane:
the trace of another element with a fixed point would be `0`, and then its determinant would
not be `1` modulo `4`. -/
theorem gammaTwo_free (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma 2) (z : ℍ)
    (hz : Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ • z = z) :
    Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ = 1 ∨
      Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ = -1 := by
  rcases sl2_trace_sq_lt_of_fix _ z hz with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    have ht : (γ 0 0 + γ 1 1) ^ 2 < 4 := by
      have h' : (((γ 0 0 + γ 1 1 : ℤ) : ℝ)) ^ 2 < 4 := by
        simpa using h
      exact_mod_cast h'
    obtain ⟨h00, h01, h10, h11⟩ := CongruenceSubgroup.Gamma_mem.mp hγ
    have d00 : (2 : ℤ) ∣ γ 0 0 - 1 := by
      have := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 (γ 0 0) 2).mp (by simpa using h00.symm)
      simpa using this
    have d11 : (2 : ℤ) ∣ γ 1 1 - 1 := by
      have := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 (γ 1 1) 2).mp (by simpa using h11.symm)
      simpa using this
    have d01 : (2 : ℤ) ∣ γ 0 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h01
    have d10 : (2 : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h10
    have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      have := γ.det_coe
      rwa [Matrix.det_fin_two] at this
    obtain ⟨k, hk⟩ := d00
    obtain ⟨l, hl⟩ := d11
    obtain ⟨b, hb⟩ := d01
    obtain ⟨c, hc⟩ := d10
    have hb1 : -2 < γ 0 0 + γ 1 1 := by nlinarith
    have hb2 : γ 0 0 + γ 1 1 < 2 := by nlinarith
    have hl' : l = -1 - k := by omega
    have h4 : 4 * (k * k + k + b * c) = -2 := by
      have e0 : γ 0 0 = 2 * k + 1 := by omega
      have e1 : γ 1 1 = 2 * l + 1 := by omega
      rw [e0, e1, hb, hc, hl'] at hdet
      linarith
    omega

/-- The square of a matrix of `SL(2, ℝ)` is its trace times the matrix minus the identity. -/
theorem sl2_sq (g : SL(2, ℝ)) :
    (g : Matrix (Fin 2) (Fin 2) ℝ) * (g : Matrix (Fin 2) (Fin 2) ℝ) =
      (g 0 0 + g 1 1) • (g : Matrix (Fin 2) (Fin 2) ℝ) - 1 := by
  have hdet := sl2_det g
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | ring1 | linear_combination hdet | linear_combination (-1 : ℝ) * hdet

/-- The coefficients of the powers of a matrix of `SL(2, ℝ)` of trace `t` in terms of the matrix
and the identity. -/
noncomputable def powCoeff (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | (k + 2) => t * powCoeff t (k + 1) - powCoeff t k

/-- The powers of a matrix of `SL(2, ℝ)` are combinations of the matrix and the identity. -/
theorem sl2_pow_succ (g : SL(2, ℝ)) (k : ℕ) :
    ((g ^ (k + 1) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      powCoeff (g 0 0 + g 1 1) (k + 1) • (g : Matrix (Fin 2) (Fin 2) ℝ) -
        powCoeff (g 0 0 + g 1 1) k • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  induction k with
  | zero => simp [powCoeff]
  | succ k ih =>
    rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih, sub_mul, smul_mul_assoc, sl2_sq,
      smul_mul_assoc, one_mul]
    simp only [powCoeff]
    module

/-- For a trace at least `2` the coefficients of the powers increase by at least `1` at each
step, so they do not vanish. -/
theorem powCoeff_ge (t : ℝ) (ht : 2 ≤ t) (k : ℕ) :
    (k : ℝ) ≤ powCoeff t k ∧ powCoeff t k + 1 ≤ powCoeff t (k + 1) := by
  induction k with
  | zero => simp [powCoeff]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    refine ⟨by push_cast; linarith, ?_⟩
    show powCoeff t (k + 1) + 1 ≤ t * powCoeff t (k + 1) - powCoeff t k
    nlinarith

/-- A matrix of `SL(2, ℝ)` of trace at least `2`, a power of which is `1` or `-1`, is the
identity. -/
theorem sl2_eq_one_of_pow_of_two_le (g : SL(2, ℝ)) (ht : 2 ≤ g 0 0 + g 1 1) (n : ℕ) (hn : n ≠ 0)
    (h : g ^ n = 1 ∨ g ^ n = -1) : g = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hpow := sl2_pow_succ g k
  obtain ⟨hk1, hk2⟩ := powCoeff_ge (g 0 0 + g 1 1) ht k
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hu : 0 < powCoeff (g 0 0 + g 1 1) (k + 1) := by linarith
  -- the entries of the power
  have h01 : ((g ^ (k + 1) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by
    rcases h with h | h <;> rw [h] <;> simp
  have h10 : ((g ^ (k + 1) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by
    rcases h with h | h <;> rw [h] <;> simp
  have h00 : ((g ^ (k + 1) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
      ((g ^ (k + 1) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := by
    rcases h with h | h <;> rw [h] <;> simp
  rw [hpow] at h01 h10 h00
  simp at h01 h10 h00
  have hb : g 0 1 = 0 := by
    rcases h01 with h | h
    · exact absurd h (ne_of_gt hu)
    · exact h
  have hc : g 1 0 = 0 := by
    rcases h10 with h | h
    · exact absurd h (ne_of_gt hu)
    · exact h
  have had : g 0 0 = g 1 1 := by
    rcases h00 with h | h
    · exact h
    · exact absurd h (ne_of_gt hu)
  have hdet := sl2_det g
  rw [hb, had] at hdet
  simp at hdet
  have h11 : g 1 1 = 1 := by
    rw [had] at ht
    nlinarith
  ext i j
  fin_cases i <;> fin_cases j <;> simp [had, hb, hc, h11]

/-- A matrix of `SL(2, ℝ)` whose trace has absolute value at least `2` and a power of which is
`1` or `-1` is `1` or `-1`: it is not of finite order in `PSL(2, ℝ)`. -/
theorem sl2_eq_one_or_neg_one_of_pow (g : SL(2, ℝ)) (ht : 4 ≤ (g 0 0 + g 1 1) ^ 2) (n : ℕ)
    (hn : n ≠ 0) (h : g ^ n = 1 ∨ g ^ n = -1) : g = 1 ∨ g = -1 := by
  by_cases h2 : 2 ≤ g 0 0 + g 1 1
  · exact Or.inl (sl2_eq_one_of_pow_of_two_le g h2 n hn h)
  · right
    have h2' : 2 ≤ (-g) 0 0 + (-g) 1 1 := by
      have e0 : (-g) 0 0 = - g 0 0 := by simp
      have e1 : (-g) 1 1 = - g 1 1 := by simp
      rw [e0, e1]
      nlinarith
    have hneg : (-g) ^ n = 1 ∨ (-g) ^ n = -1 := by
      rw [neg_pow]
      rcases neg_one_pow_eq_or (SL(2, ℝ)) n with h1 | h1 <;> rcases h with h | h <;>
        rw [h1, h] <;> simp
    have := sl2_eq_one_of_pow_of_two_le (-g) h2' n hn hneg
    rw [← this, neg_neg]

/-- A matrix of `SL(2, ℝ)` whose trace has absolute value less than `2` fixes a point of the
upper half-plane. -/
theorem exists_fix_of_trace_sq_lt (g : SL(2, ℝ)) (ht : (g 0 0 + g 1 1) ^ 2 < 4) :
    ∃ z : ℍ, g • z = z := by
  have hdet := sl2_det g
  have hc : g 1 0 ≠ 0 := by
    intro hc
    rw [hc] at hdet
    simp at hdet
    nlinarith [sq_nonneg (g 0 0 - g 1 1)]
  set x : ℝ := (g 0 0 - g 1 1) / (2 * g 1 0) with hx
  set y : ℝ := Real.sqrt (4 - (g 0 0 + g 1 1) ^ 2) / (2 * |g 1 0|) with hy
  have hypos : 0 < y := by
    apply div_pos (Real.sqrt_pos.mpr (by linarith))
    have := abs_pos.mpr hc
    linarith
  have h1 : 2 * g 1 0 * x = g 0 0 - g 1 1 := by
    rw [hx]
    field_simp
  have h2 : 4 * g 1 0 ^ 2 * y ^ 2 = 4 - (g 0 0 + g 1 1) ^ 2 := by
    rw [hy, div_pow, Real.sq_sqrt (by linarith), mul_pow, sq_abs]
    field_simp
    ring
  refine ⟨⟨⟨x, y⟩, hypos⟩, ?_⟩
  apply UpperHalfPlane.ext
  rw [sl2_smul_coe, div_eq_iff (sl2_denom_ne_zero g _)]
  have hcoe : (((⟨⟨x, y⟩, hypos⟩ : ℍ)) : ℂ) = ⟨x, y⟩ := rfl
  rw [hcoe]
  apply Complex.ext
  · simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
    have h4 : 4 * g 1 0 * (x * (g 1 0 * x + g 1 1) - y * (g 1 0 * y) - (g 0 0 * x + g 0 1)) = 0 := by
      linear_combination (2 * g 1 0 * x + (g 0 0 - g 1 1) + 2 * (g 1 1 - g 0 0)) * h1 - h2 +
        4 * hdet
    have h5 := (mul_eq_zero.mp h4).resolve_left (mul_ne_zero (by norm_num) hc)
    linarith
  · simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
    linear_combination (-y) * h1

/-- A matrix of `SL(2, ℝ)` a power of which is `1` or `-1`, that is, an element of finite order
of `PSL(2, ℝ)`, is `1` or `-1` or fixes a point of the upper half-plane. -/
theorem exists_fix_of_pow (g : SL(2, ℝ)) (n : ℕ) (hn : n ≠ 0) (h : g ^ n = 1 ∨ g ^ n = -1) :
    g = 1 ∨ g = -1 ∨ ∃ z : ℍ, g • z = z := by
  by_cases ht : (g 0 0 + g 1 1) ^ 2 < 4
  · exact Or.inr (Or.inr (exists_fix_of_trace_sq_lt g ht))
  · rcases sl2_eq_one_or_neg_one_of_pow g (not_lt.mp ht) n hn h with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)

end Teichmuller
