/-
The minimal index of a factor in the matrices over it.
-/
import Canon.Lemmas.VonNeumann.HyperfiniteUnique.MatrixModel
import Canon.Lemmas.VonNeumann.MinimalIndex

/-!
# The minimal index of a factor in the matrices over it

Let `N ⊆ M` be factors, of any type.  When the relative commutant of `N` in `M` contains `n × n`
matrix units, the index of every conditional expectation of `M` onto `N` is at least `n²`.  When `N`
consists of all elements of `M` that commute with these units, so that `M` is the algebra of
`n × n` matrices over `N`, the average over the units has index `n²`.

## Main results

* `VonNeumannAlgebra.IsMatrixUnitsOf.sq_card_le_minimalIndex`: the bound.
* `VonNeumannAlgebra.IsMatrixUnitsOf.minimalIndex_eq_sq_card`: the value for matrices over a factor.
-/

open scoped InnerProductSpace ENNReal NNReal ComplexOrder

noncomputable section

namespace VonNeumannAlgebra

open Subfactor

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {e : κ → κ → H →L[ℂ] H}

/-- When the squares `a i* a i` add up to a scalar, the squares of the lengths of the `a i v` add
up to this multiple of the square of the length of `v`. -/
theorem sum_norm_sq_eq_mul {ι : Type*} [Fintype ι] {a : ι → H →L[ℂ] H} {c : ℂ}
    (h : ∑ i, star (a i) * a i = c • 1) (v : H) :
    ((∑ i, ‖a i v‖ ^ 2 : ℝ) : ℂ) = c * (‖v‖ : ℂ) ^ 2 := by
  have h1 := congrArg (fun T : H →L[ℂ] H => ⟪v, T v⟫_ℂ) h
  simp only [sum_apply, smul_apply, inner_sum, inner_smul_right] at h1
  rw [Complex.ofReal_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    (h1.trans (congrArg _ (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v)))
  rw [Complex.ofReal_pow]
  refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (a i v)).symm.trans ?_
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
  rfl

namespace IsMatrixUnitsOf

/-- The squares of the lengths of the parts of a vector have the square of its length as sum. -/
theorem sum_norm_sq (he : IsMatrixUnitsOf e 1) (v : H) : ∑ i, ‖e i i v‖ ^ 2 = ‖v‖ ^ 2 := by
  have h := sum_norm_sq_eq_mul (a := fun i => e i i) (c := 1) (by
    simp only [he.star_eq, he.mul_same, he.sum_eq, one_smul]) v
  rw [one_mul] at h
  exact_mod_cast h

/-- **The minimal index is at least `n²`** when the relative commutant has `n × n` matrix units. -/
theorem sq_card_le_minimalIndex (he : IsMatrixUnitsOf e 1) (hM : ∀ i j, e i j ∈ M)
    (hN : ∀ i j, e i j ∈ N.commutant) : (Fintype.card κ : ℝ≥0∞) ^ 2 ≤ minimalIndex N M := by
  refine le_iInf₂ fun E hE => le_iInf fun h => ?_
  have := h.1
  by_cases htop : quasiBasisIndex M E = ⊤
  · exact htop ▸ le_top
  obtain ⟨n, b, r, hb, hr⟩ := exists_basis_of_quasiBasisIndex_ne_top htop
  -- the values of the expectation at the diagonal units
  have hs : ∀ k, ∃ c : ℂ, E (e k k) = c • 1 := fun k =>
    h.2.1 _ (hE.1.map_mem (hM k k)) (mem_commutant_iff.2 fun a ha => by
      rw [← hE.1.map_mul_left ha (hM k k), ← hE.1.map_mul_right (hM k k) ha,
        mem_commutant_iff.1 (hN k k) a ha])
  choose c hc using hs
  -- a unit vector in the image of a diagonal unit
  obtain ⟨w, hw⟩ := exists_ne (0 : H)
  obtain ⟨j, hj⟩ : ∃ j, e j j w ≠ 0 := by
    by_contra! h0
    refine hw ?_
    have h1 := congrArg (fun T : H →L[ℂ] H => T w) he.sum_eq
    simpa [h0] using h1.symm
  set v : H := ((‖e j j w‖⁻¹ : ℝ) : ℂ) • e j j w with hv
  have hv1 : ‖v‖ = 1 := by
    rw [hv, norm_smul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hj)]
  have hvj : e j j v = v := by
    rw [hv, map_smul]
    exact congrArg _ (congrArg (fun T : H →L[ℂ] H => T w) (he.mul_same j j j))
  have hu : ∀ i, ‖e i j v‖ = 1 := fun i => by
    have h1 : ((‖e i j v‖ ^ 2 : ℝ) : ℂ) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow, Complex.ofReal_pow]
      refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (e i j v)).symm.trans
        (Eq.trans ?_ (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v))
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        he.star_eq]
      exact congrArg _ ((congrArg (fun T : H →L[ℂ] H => T v) (he.mul_same j i j)).trans hvj)
    have h2 : ‖e i j v‖ ^ 2 = 1 := by
      rw [hv1, one_pow] at h1
      exact_mod_cast h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
  -- the coefficients of the units in the quasi-basis
  set a : κ → Fin n → H →L[ℂ] H := fun i k => E (star (b k) * e j i) with ha
  have hbm : ∀ i k, star (b k) * e j i ∈ M := fun i k => mul_mem (star_mem (hb.mem k)) (hM j i)
  have haN : ∀ i k, a i k ∈ N := fun i k => hE.1.map_mem (hbm i k)
  have hexp : ∀ i, ∑ k, b k * a i k = e j i := fun i => hb.expansion (hM j i)
  have hpars : ∀ i, ∑ k, star (a i k) * a i k = c i • 1 := fun i => by
    have h1 : ∀ k, star (a i k) * a i k = E (e i j * (b k * a i k)) := fun k => by
      rw [← mul_assoc, hE.1.map_mul_right (mul_mem (hM i j) (hb.mem k)) (haN i k), ha,
        ← hE.1.map_star (hbm i k), star_mul, star_star, he.star_eq]
    rw [Finset.sum_congr rfl fun k _ => h1 k, ← hE.1.map_sum _ fun k _ => mul_mem (hM i j)
      (mul_mem (hb.mem k) (hE.1.le (haN i k))), ← Finset.mul_sum, hexp, he.mul_same, hc]
  -- the weights `p i` and the parts `A i` of the index
  set p : κ → ℝ := fun i => ∑ k, ‖a i k (e i j v)‖ ^ 2 with hp
  set A : κ → ℝ := fun i => ∑ k, ‖e i i (star (b k) v)‖ ^ 2 with hA
  have hpc : ∀ i, (p i : ℂ) = c i := fun i => by
    refine (sum_norm_sq_eq_mul (hpars i) (e i j v)).trans ?_
    rw [hu, Complex.ofReal_one, one_pow, mul_one]
  have hp1 : ∑ i, p i = 1 := by
    have h1 : ((∑ i, p i : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_sum, Finset.sum_congr rfl fun i _ => hpc i]
      have h2 : (∑ i, c i) • (1 : H →L[ℂ] H) = 1 := by
        rw [Finset.sum_smul, Finset.sum_congr rfl fun i _ => (hc i).symm,
          ← hE.1.map_sum _ fun i _ => hM i i, he.sum_eq, hE.1.map_one]
      have h3 := congrArg (fun T : H →L[ℂ] H => ⟪v, T v⟫_ℂ) h2
      simpa [inner_smul_right, inner_self_eq_norm_sq_to_K, hv1] using h3
    exact_mod_cast h1
  have hA1 : ∑ i, A i = r := by
    rw [hA, Finset.sum_comm, Finset.sum_congr rfl fun k _ => he.sum_norm_sq (star (b k) v)]
    have h1 := sum_norm_sq_eq_mul (a := fun k => star (b k)) (c := (r : ℂ))
      (by simpa only [star_star] using hr) v
    rw [hv1, Complex.ofReal_one, one_pow, mul_one] at h1
    exact_mod_cast h1
  have hAp : ∀ i, 1 ≤ p i * A i := fun i => by
    have h1 : ∑ k, ⟪e i i (star (b k) v), a i k (e i j v)⟫_ℂ = 1 := by
      have h2 : ∀ k, ⟪e i i (star (b k) v), a i k (e i j v)⟫_ℂ =
          ⟪v, (b k * a i k) (e i j v)⟫_ℂ := fun k => by
        have h3 : e i i * (a i k * e i j) = a i k * e i j := by
          rw [← mul_assoc, ← mem_commutant_iff.1 (hN i i) _ (haN i k), mul_assoc, he.mul_same]
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          he.star_eq, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
        exact congrArg (fun T : H →L[ℂ] H => ⟪v, b k (T v)⟫_ℂ) h3
      rw [Finset.sum_congr rfl fun k _ => h2 k, ← inner_sum, ← sum_apply, hexp]
      refine (congrArg (fun T : H →L[ℂ] H => ⟪v, T v⟫_ℂ) (he.mul_same j i j)).trans ?_
      rw [hvj, inner_self_eq_norm_sq_to_K, hv1]
      simp
    calc (1 : ℝ) = ‖∑ k, ⟪e i i (star (b k) v), a i k (e i j v)⟫_ℂ‖ ^ 2 := by simp [h1]
      _ ≤ (∑ k, ‖a i k (e i j v)‖ * ‖e i i (star (b k) v)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ =>
            (norm_inner_le_norm _ _).trans_eq (mul_comm _ _))) 2
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hp0 : ∀ i, 0 < p i := fun i => by
    refine (Finset.sum_nonneg fun k _ => by positivity : 0 ≤ p i).lt_of_ne fun h : 0 = p i => ?_
    exact absurd (hAp i) (by rw [← h, zero_mul]; norm_num)
  have hdiv : (Fintype.card κ : ℝ) ^ 2 ≤ r := by
    have h := Finset.sq_sum_div_le_sum_sq_div Finset.univ (fun _ : κ => (1 : ℝ)) (g := p)
      fun i _ => hp0 i
    rw [hp1] at h
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, div_one, one_pow] at h
    exact h.trans (hA1 ▸ Finset.sum_le_sum fun i _ => (div_le_iff₀' (hp0 i)).2 (hAp i))
  rw [quasiBasisIndex_eq hE.1 hb hr]
  exact_mod_cast hdiv

/-- **The minimal index of a factor in the `n × n` matrices over it is `n²`**, for factors of every
type. -/
theorem minimalIndex_eq_sq_card [Nontrivial H] (he : IsMatrixUnitsOf e 1) (hM : ∀ i j, e i j ∈ M)
    (hN : ∀ x, x ∈ N ↔ x ∈ M ∧ ∀ i j, e i j * x = x * e i j) (hf : N.IsFactorB) :
    minimalIndex N M = (Fintype.card κ : ℝ≥0∞) ^ 2 := by
  have hNM : N ≤ M := fun x hx => ((hN x).1 hx).1
  have hfM : M.IsFactorB := fun x hx hx' => hf x
    ((hN x).2 ⟨hx, fun i j => mem_commutant_iff.1 hx' _ (hM i j)⟩)
    (mem_commutant_iff.2 fun y hy => mem_commutant_iff.1 hx' y (hNM hy))
  refine le_antisymm ?_ (he.sq_card_le_minimalIndex hM fun i j => mem_commutant_iff.2 fun x hx =>
    (((hN x).1 hx).2 i j).symm)
  have : Nonempty κ := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact one_ne_zero (α := H →L[ℂ] H) (he.sum_eq.symm.trans (by simp))
  set n : ℝ := (Fintype.card κ : ℝ) with hn
  have hn0 : 0 < n := by
    rw [hn]
    exact_mod_cast Fintype.card_pos
  have hn1 : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn0.ne'
  set S : (H →L[ℂ] H) → H →L[ℂ] H := fun x => ∑ i, ∑ j, e i j * x * e j i with hS
  have hleft : ∀ x k l, e k l * S x = ∑ j, e k j * x * e j l := fun x k l => by
    simp only [hS, Finset.mul_sum, ← mul_assoc, he.mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  have hright : ∀ x k l, S x * e k l = ∑ j, e k j * x * e j l := fun x k l => by
    simp only [hS, Finset.sum_mul, mul_assoc, he.mul, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp
  have hSM : ∀ x ∈ M, S x ∈ M := fun x hx => sum_mem fun i _ => sum_mem fun j _ =>
    mul_mem (mul_mem (hM i j) hx) (hM j i)
  have hSN : ∀ a ∈ N, S a = (n : ℂ) • a := fun a ha => by
    have h1 : ∀ i j, e i j * a * e j i = a * e i i := fun i j => by
      rw [((hN a).1 ha).2, mul_assoc, he.mul_same]
    simp only [hS, h1, Finset.sum_const, Finset.card_univ, ← Finset.smul_sum, ← Finset.mul_sum,
      he.sum_eq, mul_one, hn]
    simp [Nat.cast_smul_eq_nsmul]
  have hE : IsExpectation N M fun x => (n : ℂ)⁻¹ • S x := by
    refine ⟨hNM, fun x hx => (hN _).2 ⟨smul_mem_vonNeumann M _ (hSM x hx), fun k l => ?_⟩,
      fun x _ y _ => ?_, fun c x _ => ?_, fun x _ h0 => ?_, fun a ha x _ b hb => ?_, fun a ha => ?_⟩
    · rw [mul_smul_comm, smul_mul_assoc, hleft, hright]
    · simp only [hS, mul_add, add_mul, Finset.sum_add_distrib, smul_add]
    · simp only [hS, mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum, smul_comm c]
    · refine smul_nonneg (inv_nonneg.2 (Complex.zero_le_real.2 hn0.le))
        (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
      rw [← he.star_eq i j]
      exact star_right_conjugate_nonneg h0 _
    · simp only [hS, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
      calc e i j * (a * x * b * e j i) = e i j * a * x * (b * e j i) := by simp only [mul_assoc]
        _ = a * e i j * x * (e j i * b) := by rw [((hN a).1 ha).2, ((hN b).1 hb).2]
        _ = _ := by simp only [mul_assoc]
    · show (n : ℂ)⁻¹ • S a = a
      rw [hSN a ha, smul_smul, inv_mul_cancel₀ hn1, one_smul]
  have hc : ((√n : ℝ) : ℂ) * ((√n : ℝ) : ℂ) = n := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hn0.le]
  have hb : IsQuasiBasis M (fun x => (n : ℂ)⁻¹ • S x)
      fun p : κ × κ => ((√n : ℝ) : ℂ) • e p.1 p.2 := by
    refine ⟨fun p => smul_mem_vonNeumann M _ (hM _ _), fun x _ => ?_⟩
    have h1 : ∀ p : κ × κ, ((√n : ℝ) : ℂ) • e p.1 p.2 *
        (n : ℂ)⁻¹ • S (star (((√n : ℝ) : ℂ) • e p.1 p.2) * x) = e p.1 p.1 * x * e p.2 p.2 := by
      intro p
      have h2 : S (((√n : ℝ) : ℂ) • e p.2 p.1 * x) = ((√n : ℝ) : ℂ) • S (e p.2 p.1 * x) := by
        simp only [hS, mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum]
      rw [star_smul, he.star_eq, Complex.star_def, Complex.conj_ofReal, h2,
        smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_smul, smul_smul, mul_comm _ (n : ℂ)⁻¹,
        mul_assoc, hc, inv_mul_cancel₀ hn1, one_smul, hleft]
      simp only [← mul_assoc, he.mul, ite_mul, zero_mul]
      simp
    rw [Finset.sum_congr rfl fun p _ => h1 p, Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, he.sum_eq, one_mul, mul_one]
  have hr : ∑ p : κ × κ, (((√n : ℝ) : ℂ) • e p.1 p.2) * star (((√n : ℝ) : ℂ) • e p.1 p.2) =
      (((Fintype.card κ : ℝ≥0) ^ 2 : ℝ≥0) : ℂ) • (1 : H →L[ℂ] H) := by
    have h1 : ∀ p : κ × κ, ((√n : ℝ) : ℂ) • e p.1 p.2 * star (((√n : ℝ) : ℂ) • e p.1 p.2) =
        (n : ℂ) • e p.1 p.1 := fun p => by
      rw [star_smul, he.star_eq, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc,
        mul_smul_comm, smul_smul, hc, he.mul_same]
    rw [Finset.sum_congr rfl fun p _ => h1 p, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, ← Finset.smul_sum, he.sum_eq, hn]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    simp [sq]
  refine (iInf₂_le _ ⟨hE, hb.isNormalOn hE⟩).trans ?_
  rw [kosakiIndex_eq_quasiBasisIndex hf hfM hE, quasiBasisIndex_eq hE hb hr]
  simp

end IsMatrixUnitsOf

end VonNeumannAlgebra

end
