import Canon.Lemmas.Subfactor.CommutantTrace
import Canon.Lemmas.Subfactor.StandardFormBasis
import Canon.Lemmas.VonNeumann.Comparison

/-!
# Orthonormal Pimsner–Popa bases

Let `N ⊆ M` be von Neumann algebras with `N` a factor, `τ` a trace of `M`, and `E` the
conditional expectation of `M` onto `N` that preserves `τ`. If `M` has a finite Pimsner–Popa
basis over `N` with `∑ i, b i * star (b i) = r • 1`, then it has an orthonormal one of length
`n + 1`, where `n ≤ r < n + 1`:

  `E (star (c i) * c j) = 0` for `i ≠ j`, `E (star (c i) * c i) = 1` for `i < n`,

and `E (star (c n) * c n)` is a projection of trace `r - n`
(`VonNeumannAlgebra.IsTrace.exists_isQuasiBasis_orthonormal`). When `r = n` is an integer the
last element vanishes, and the basis has length exactly `n` with `E (star (c i) * c j) = δ`
(`VonNeumannAlgebra.IsTrace.exists_isQuasiBasis_orthonormal_of_natCast`).

The proof is in standard form on `L²(M)`: the commutant `N'` is a factor with the trace
`r⁻¹ ∑ i, ⟪star (b i) Ω, · (star (b i) Ω)⟫`, under which the projection `e` onto the closure of
`N Ω` has trace `r⁻¹`. Comparison of projections in `N'` gives partial isometries
`v 0, …, v (n - 1)`, `w` with `star (v i) * v j = δ e`, `w * e = w` and
`∑ i, v i * star (v i) + w * star w = 1`
(`VonNeumannAlgebra.IsTrace.exists_frame_of_isStarProjection`). Each of them is
`rmul M Ω (star c) * e` for a unique `c` in `M` (`TracialVector.exists_eq_rmul_mul_expProj`),
and these `c` form the basis.
-/

open scoped InnerProductSpace ComplexOrder

open Subfactor

namespace VonNeumannAlgebra

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {P : VonNeumannAlgebra K} {σ : (K →L[ℂ] K) → ℂ}

/-- The trace of a star projection of `P` is nonnegative. -/
theorem IsTrace.nonneg_of_isStarProjection (hσ : P.IsTrace σ) {f : K →L[ℂ] K} (hf : f ∈ P)
    (hff : IsStarProjection f) : 0 ≤ σ f := by
  have h := hσ.star_mul_self_nonneg hf
  rwa [hff.isSelfAdjoint.star_eq, hff.isIdempotentElem.eq] at h

/-- A star projection of `P` of trace zero is zero. -/
theorem IsTrace.eq_zero_of_isStarProjection (hσ : P.IsTrace σ) {f : K →L[ℂ] K} (hf : f ∈ P)
    (hff : IsStarProjection f) (h : σ f = 0) : f = 0 :=
  hσ.eq_zero_of_star_mul_self hf (by rwa [hff.isSelfAdjoint.star_eq, hff.isIdempotentElem.eq])

/-- An operator `v` with `star v * v = e` for a star projection `e` satisfies `v * e = v`. -/
theorem mul_eq_self_of_star_mul_self_eq {v e : K →L[ℂ] K} (hee : IsStarProjection e)
    (h : star v * v = e) : v * e = v := by
  have h1 : star (v * e - v) * (v * e - v) = 0 := by
    have : star (v * e - v) * (v * e - v) =
        e * (star v * v) * e - e * (star v * v) - star v * v * e + star v * v := by
      rw [star_sub, star_mul, hee.isSelfAdjoint.star_eq]
      noncomm_ring
    rw [this, h, hee.isIdempotentElem.eq, hee.isIdempotentElem.eq]
    abel
  exact sub_eq_zero.mp ((CStarRing.star_mul_self_eq_zero_iff _).mp h1)

section family

variable {k : ℕ} {v : Fin k → K →L[ℂ] K} {e : K →L[ℂ] K}

/-- For a family with `star (v i) * v j = δ e`, the complement `1 - ∑ i, v i * star (v i)` kills
every `v i`. -/
theorem one_sub_sum_mul_self (hee : IsStarProjection e)
    (hv : ∀ i j, star (v i) * v j = if i = j then e else 0) (i : Fin k) :
    (1 - ∑ j, v j * star (v j)) * v i = 0 := by
  rw [sub_mul, one_mul, Finset.sum_mul]
  have : ∀ j, v j * star (v j) * v i = if j = i then v i else 0 := fun j => by
    rw [mul_assoc, hv j i]
    split_ifs with hji
    · rw [hji, mul_eq_self_of_star_mul_self_eq hee (by simpa using hv i i)]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_ite_eq' Finset.univ i]
  simp

/-- For a family with `star (v i) * v j = δ e`, the complement `1 - ∑ i, v i * star (v i)` is a
star projection. -/
theorem isStarProjection_one_sub_sum (hee : IsStarProjection e)
    (hv : ∀ i j, star (v i) * v j = if i = j then e else 0) :
    IsStarProjection (1 - ∑ j, v j * star (v j)) := by
  have hsa : star (1 - ∑ j, v j * star (v j)) = 1 - ∑ j, v j * star (v j) := by
    rw [star_sub, star_one, star_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [star_mul, star_star]
  refine ⟨?_, hsa⟩
  show (1 - ∑ j, v j * star (v j)) * (1 - ∑ j, v j * star (v j)) = _
  rw [mul_sub, mul_one, Finset.mul_sum]
  have : ∀ j, (1 - ∑ j, v j * star (v j)) * (v j * star (v j)) = 0 := fun j => by
    rw [← mul_assoc, one_sub_sum_mul_self hee hv j, zero_mul]
  rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_const_zero, sub_zero]

/-- For a family in `P` with `star (v i) * v j = δ e`, the trace of the complement
`1 - ∑ i, v i * star (v i)` is `1 - k * σ e`. -/
theorem IsTrace.map_one_sub_sum (hσ : P.IsTrace σ) (hvP : ∀ i, v i ∈ P)
    (hv : ∀ i j, star (v i) * v j = if i = j then e else 0) :
    σ (1 - ∑ j, v j * star (v j)) = 1 - (k : ℂ) * σ e := by
  have hmem : ∀ j, v j * star (v j) ∈ P := fun j => mul_mem (hvP j) (star_mem (hvP j))
  rw [hσ.map_sub (one_mem P) (sum_mem fun j _ => hmem j), hσ.map_one,
    hσ.map_sum _ _ fun j _ => hmem j]
  have : ∀ j, σ (v j * star (v j)) = σ e := fun j => by
    rw [hσ.mul_comm (hvP j) (star_mem (hvP j)), hv j j, if_pos rfl]
  rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

end family

/-- **Orthogonal copies of a projection.** In a factor `P` with a trace `σ`, let `e` be a star
projection of trace `t`. If `k * t ≤ 1`, there are `v 0, …, v (k - 1)` in `P` with
`star (v i) * v j = e` for `i = j` and `0` otherwise: the projections `v i * star (v i)` are
mutually orthogonal copies of `e`. -/
theorem IsTrace.exists_orthogonal_family (hP : P.IsFactorB) (hσ : P.IsTrace σ)
    {e : K →L[ℂ] K} (he : e ∈ P) (hee : IsStarProjection e) {t : ℝ} (ht : σ e = (t : ℂ))
    (k : ℕ) (hk : (k : ℝ) * t ≤ 1) :
    ∃ v : Fin k → K →L[ℂ] K, (∀ i, v i ∈ P) ∧
      ∀ i j, star (v i) * v j = if i = j then e else 0 := by
  have ht0 : 0 ≤ t := by
    have h := hσ.nonneg_of_isStarProjection he hee
    rw [ht] at h
    exact Complex.zero_le_real.mp h
  induction k with
  | zero => exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    have hk' : ((k : ℝ) + 1) * t ≤ 1 := by exact_mod_cast hk
    obtain ⟨v, hvP, hv⟩ := ih (by nlinarith)
    set q : K →L[ℂ] K := 1 - ∑ j, v j * star (v j) with hq
    have hqP : q ∈ P :=
      sub_mem (one_mem P) (sum_mem fun j _ => mul_mem (hvP j) (star_mem (hvP j)))
    have hqq : IsStarProjection q := isStarProjection_one_sub_sum hee hv
    have hσq : σ q = 1 - (k : ℂ) * σ e := hσ.map_one_sub_sum hvP hv
    obtain ⟨w, hwP, hw, hwe, hqw, hcase⟩ :=
      exists_partialIsometry_comparison P hP he hqP hee hqq
    have hwwe : star w * w = e := by
      rcases hcase with h | h
      · exact h
      · set f : K →L[ℂ] K := star w * w with hf
        have hfP : f ∈ P := mul_mem (star_mem hwP) hwP
        have hff : IsStarProjection f := isStarProjection_star_mul_self_of_partialIsometry hw
        have hfe : f * e = f := by rw [hf, mul_assoc, hwe]
        have hef : e * f = f := by
          have := congrArg star hfe
          rwa [star_mul, hee.isSelfAdjoint.star_eq, hff.isSelfAdjoint.star_eq] at this
        have hg : IsStarProjection (e - f) := by
          refine ⟨?_, ?_⟩
          · show (e - f) * (e - f) = e - f
            rw [mul_sub, sub_mul, sub_mul, hee.isIdempotentElem.eq, hfe, hef,
              hff.isIdempotentElem.eq]
            abel
          · show star (e - f) = e - f
            rw [star_sub, hee.isSelfAdjoint.star_eq, hff.isSelfAdjoint.star_eq]
        have hσf : σ f = 1 - (k : ℂ) * σ e := by
          rw [hf, hσ.mul_comm (star_mem hwP) hwP, h, hσq]
        have hσg : σ (e - f) = ((t - (1 - k * t) : ℝ) : ℂ) := by
          rw [hσ.map_sub he hfP, hσf, ht]
          push_cast
          ring
        have hge := hσ.nonneg_of_isStarProjection (sub_mem he hfP) hg
        rw [hσg] at hge
        have hre : 0 ≤ t - (1 - k * t) := Complex.zero_le_real.mp hge
        have h0 : t - (1 - (k : ℝ) * t) = 0 := le_antisymm (by linarith) hre
        have hzero : e - f = 0 :=
          hσ.eq_zero_of_isStarProjection (sub_mem he hfP) hg (by rw [hσg, h0]; simp)
        exact (sub_eq_zero.mp hzero).symm
    have hvw : ∀ i : Fin k, star (v i) * w = 0 := fun i => by
      have h1 : q * v i = 0 := one_sub_sum_mul_self hee hv i
      have h2 : star (v i) * q = 0 := by
        have := congrArg star h1
        rwa [star_mul, hqq.isSelfAdjoint.star_eq, star_zero] at this
      rw [← hqw, ← mul_assoc, h2, zero_mul]
    have hwv : ∀ i : Fin k, star w * v i = 0 := fun i => by
      have := congrArg star (hvw i)
      rwa [star_mul, star_star, star_zero] at this
    refine ⟨Fin.snoc v w, fun i => ?_, fun i j => ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hwP
      · simpa using hvP i
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · refine Fin.lastCases ?_ (fun j => ?_) j
        · simp [hwwe]
        · simp [hwv j, (Fin.castSucc_lt_last j).ne']
      · refine Fin.lastCases ?_ (fun j => ?_) j
        · simp [hvw i, (Fin.castSucc_lt_last i).ne]
        · simp [hv i j]

/-- **A frame of copies of a projection.** In a factor `P` with a trace `σ`, let `e` be a star
projection of trace `t` with `n * t ≤ 1 < (n + 1) * t`. Then there are `v 0, …, v (n - 1)` and
a partial isometry `w` in `P` with `star (v i) * v j = e` for `i = j` and `0` otherwise,
`star (v i) * w = 0`, `w * e = w` and `∑ i, v i * star (v i) + w * star w = 1`. -/
theorem IsTrace.exists_frame_of_isStarProjection (hP : P.IsFactorB) (hσ : P.IsTrace σ)
    {e : K →L[ℂ] K} (he : e ∈ P) (hee : IsStarProjection e) {t : ℝ} (ht : σ e = (t : ℂ))
    {n : ℕ} (hn : (n : ℝ) * t ≤ 1) (hn' : 1 < ((n : ℝ) + 1) * t) :
    ∃ (v : Fin n → K →L[ℂ] K) (w : K →L[ℂ] K), (∀ i, v i ∈ P) ∧ w ∈ P ∧
      (∀ i j, star (v i) * v j = if i = j then e else 0) ∧ (∀ i, star (v i) * w = 0) ∧
      w * e = w ∧ w * star w * w = w ∧ ∑ i, v i * star (v i) + w * star w = 1 := by
  obtain ⟨v, hvP, hv⟩ := hσ.exists_orthogonal_family hP he hee ht n hn
  set q : K →L[ℂ] K := 1 - ∑ j, v j * star (v j) with hq
  have hqP : q ∈ P :=
    sub_mem (one_mem P) (sum_mem fun j _ => mul_mem (hvP j) (star_mem (hvP j)))
  have hqq : IsStarProjection q := isStarProjection_one_sub_sum hee hv
  have hσq : σ q = 1 - (n : ℂ) * σ e := hσ.map_one_sub_sum hvP hv
  obtain ⟨w, hwP, hw, hwe, hqw, hcase⟩ :=
    exists_partialIsometry_comparison P hP he hqP hee hqq
  have hwq : w * star w = q := by
    rcases hcase with h | h
    · exfalso
      set f : K →L[ℂ] K := w * star w with hf
      have hfP : f ∈ P := mul_mem hwP (star_mem hwP)
      have hfsa : star f = f := by rw [hf, star_mul, star_star]
      have hfid : f * f = f := by
        rw [hf, ← mul_assoc, hw]
      have hqf : q * f = f := by rw [hf, ← mul_assoc, hqw]
      have hfq : f * q = f := by
        have := congrArg star hqf
        rwa [star_mul, hqq.isSelfAdjoint.star_eq, hfsa] at this
      have hg : IsStarProjection (q - f) := by
        refine ⟨?_, ?_⟩
        · show (q - f) * (q - f) = q - f
          have h3 : (q - f) * (q - f) = q * q - q * f - f * q + f * f := by noncomm_ring
          rw [h3, hqq.isIdempotentElem.eq, hfq, hqf, hfid]
          abel
        · show star (q - f) = q - f
          rw [star_sub, hqq.isSelfAdjoint.star_eq, hfsa]
      have hσf : σ f = (t : ℂ) := by
        rw [hf, hσ.mul_comm hwP (star_mem hwP), h, ht]
      have hσg : σ (q - f) = ((1 - n * t - t : ℝ) : ℂ) := by
        rw [hσ.map_sub hqP hfP, hσf, hσq, ht]
        push_cast
        ring
      have hge := hσ.nonneg_of_isStarProjection (sub_mem hqP hfP) hg
      rw [hσg] at hge
      have hre : 0 ≤ 1 - n * t - t := Complex.zero_le_real.mp hge
      linarith
    · exact h
  refine ⟨v, w, hvP, hwP, hv, fun i => ?_, hwe, hw, ?_⟩
  · have h1 : q * v i = 0 := one_sub_sum_mul_self hee hv i
    have h2 : star (v i) * q = 0 := by
      have := congrArg star h1
      rwa [star_mul, hqq.isSelfAdjoint.star_eq, star_zero] at this
    rw [← hqw, ← mul_assoc, h2, zero_mul]
  · rw [hwq, hq]
    abel

end VonNeumannAlgebra

namespace TracialVector

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N M : VonNeumannAlgebra K} {Ω : K} {E : (K →L[ℂ] K) → (K →L[ℂ] K)}

section orthonormal

variable {ι : Type*} [Fintype ι] {b : ι → K →L[ℂ] K}

/-- The functional `∑ i, ⟪star (b i) Ω, · (star (b i) Ω)⟫` of a Pimsner–Popa basis takes the
value `⟪Ω, Ω⟫` at the projection onto the closure of `N Ω`. -/
theorem sum_inner_star_apply_expProj (hE : IsExpectation N M E)
    (hEΩ : ∀ x ∈ M, ⟪Ω, E x Ω⟫_ℂ = ⟪Ω, x Ω⟫_ℂ) (hb : IsQuasiBasis M E b) :
    ∑ i, ⟪star (b i) Ω, expProj N Ω (star (b i) Ω)⟫_ℂ = ⟪Ω, Ω⟫_ℂ := by
  have h1 : ∀ i, ⟪star (b i) Ω, expProj N Ω (star (b i) Ω)⟫_ℂ =
      ⟪Ω, (b i * E (star (b i) * 1)) Ω⟫_ℂ := fun i => by
    rw [expProj_apply_of_isExpectation hE hEΩ (star_mem (hb.mem i)), inner_star_apply, mul_one,
      mul_apply_eq_comp]
  rw [Finset.sum_congr rfl fun i _ => h1 i, ← inner_sum_apply, hb.expansion (one_mem M),
    one_apply_eq_self]

/-- The vectors `v Ω`, with `v` in the commutant of `N`, are bounded for `M` when `M` has a
finite Pimsner–Popa basis over `N`. -/
theorem isBoundedVector_apply_of_mem_commutant (hE : IsExpectation N M E)
    (hEΩ : ∀ x ∈ M, ⟪Ω, E x Ω⟫_ℂ = ⟪Ω, x Ω⟫_ℂ) (hb : IsQuasiBasis M E b) {v : K →L[ℂ] K}
    (hv : v ∈ N.commutant) : IsBoundedVector M Ω (v Ω) := by
  refine ⟨∑ i, ‖b i‖ * (‖v‖ * ‖b i‖), fun x hx => ?_⟩
  have hcomm : ∀ g ∈ N, g * v = v * g := VonNeumannAlgebra.mem_commutant_iff.mp hv
  have h1 : x (v Ω) = ∑ i, b i (v (expProj N Ω (star (b i) (x Ω)))) := by
    conv_lhs => rw [← hb.expansion hx]
    rw [sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmem : star (b i) * x ∈ M := mul_mem (star_mem (hb.mem i)) hx
    rw [mul_apply_eq_comp, ← mul_apply_eq_comp (E (star (b i) * x)) v,
      hcomm _ (hE.map_mem hmem), mul_apply_eq_comp,
      ← expProj_apply_of_isExpectation hE hEΩ hmem, mul_apply_eq_comp]
  rw [h1, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h2 : ‖expProj N Ω (star (b i) (x Ω))‖ ≤ ‖b i‖ * ‖x Ω‖ := by
    have h3 : ‖expProj N Ω‖ ≤ 1 := IsStarProjection.norm_le _ (isStarProjection_expProj N Ω)
    calc ‖expProj N Ω (star (b i) (x Ω))‖ ≤ ‖expProj N Ω‖ * ‖star (b i) (x Ω)‖ :=
          (expProj N Ω).le_opNorm _
      _ ≤ 1 * ‖star (b i) (x Ω)‖ := by gcongr
      _ ≤ ‖b i‖ * ‖x Ω‖ := by
          rw [one_mul]
          exact ((star (b i)).le_opNorm _).trans (by rw [norm_star])
  calc ‖b i (v (expProj N Ω (star (b i) (x Ω))))‖
      ≤ ‖b i‖ * ‖v (expProj N Ω (star (b i) (x Ω)))‖ := (b i).le_opNorm _
    _ ≤ ‖b i‖ * (‖v‖ * ‖expProj N Ω (star (b i) (x Ω))‖) := by
        gcongr
        exact v.le_opNorm _
    _ ≤ ‖b i‖ * (‖v‖ * (‖b i‖ * ‖x Ω‖)) := by gcongr
    _ = ‖b i‖ * (‖v‖ * ‖b i‖) * ‖x Ω‖ := by ring

/-- When `M` has a finite Pimsner–Popa basis over `N`, every operator `v` of the commutant of `N`
that is supported on the closure of `N Ω` is `rmul M Ω (star c) * expProj N Ω` for some `c` in
`M`. -/
theorem exists_eq_rmul_mul_expProj (hcyc : IsCyclic M Ω) (htr : IsTracial M Ω)
    (hE : IsExpectation N M E) (hEΩ : ∀ x ∈ M, ⟪Ω, E x Ω⟫_ℂ = ⟪Ω, x Ω⟫_ℂ)
    (hb : IsQuasiBasis M E b) {v : K →L[ℂ] K} (hv : v ∈ N.commutant)
    (hve : v * expProj N Ω = v) :
    ∃ c ∈ M, v = rmul M Ω (star c) * expProj N Ω := by
  have hbal := htr.isBalanced
  obtain ⟨m, hm, hmv⟩ :=
    (isBoundedVector_apply_of_mem_commutant hE hEΩ hb hv).exists_mem_apply_eq hcyc hbal
  refine ⟨star m, star_mem hm, ?_⟩
  rw [star_star]
  refine eq_of_mul_expProj_of_apply_eq hv
    (mul_mem (commutant_le_commutant hE.le (rmul_mem_commutant hcyc hbal hm))
      (expProj_mem_commutant N Ω)) hve (by rw [mul_assoc, expProj_mul_self]) ?_
  rw [mul_apply_eq_comp, expProj_self, rmul_self hcyc hbal hm, hmv]

/-- The value at `m Ω` of the operator `V * star V`, for `V = rmul M Ω (star c) * e` with `e` the
projection onto the closure of `N Ω`. -/
theorem rmul_mul_expProj_mul_star_apply (hcyc : IsCyclic M Ω) (htr : IsTracial M Ω)
    (hE : IsExpectation N M E) (hEΩ : ∀ x ∈ M, ⟪Ω, E x Ω⟫_ℂ = ⟪Ω, x Ω⟫_ℂ) {c m : K →L[ℂ] K}
    (hc : c ∈ M) (hm : m ∈ M) :
    (rmul M Ω (star c) * expProj N Ω * star (rmul M Ω (star c) * expProj N Ω)) (m Ω) =
      (E (m * c) * star c) Ω := by
  have hbal := htr.isBalanced
  have hmc : m * c ∈ M := mul_mem hm hc
  rw [star_mul, star_expProj, star_rmul hcyc htr (star_mem hc), star_star]
  calc (rmul M Ω (star c) * expProj N Ω * (expProj N Ω * rmul M Ω c)) (m Ω)
      = rmul M Ω (star c) (expProj N Ω (expProj N Ω (rmul M Ω c (m Ω)))) := rfl
    _ = rmul M Ω (star c) (expProj N Ω (expProj N Ω ((m * c) Ω))) := by
        rw [rmul_apply hcyc hbal hc hm]
        rfl
    _ = rmul M Ω (star c) (E (m * c) Ω) := by
        rw [expProj_apply_of_isExpectation hE hEΩ hmc, expProj_apply_of_mem (hE.map_mem hmc)]
    _ = (E (m * c) * star c) Ω := rmul_apply hcyc hbal (star_mem hc) (hE.map_mem' hmc)

/-- The value at `Ω` of `star V * W`, for `V = rmul M Ω (star c) * e` and
`W = rmul M Ω (star d) * e` with `e` the projection onto the closure of `N Ω`. -/
theorem star_rmul_mul_expProj_mul_apply (hcyc : IsCyclic M Ω) (htr : IsTracial M Ω)
    (hE : IsExpectation N M E) (hEΩ : ∀ x ∈ M, ⟪Ω, E x Ω⟫_ℂ = ⟪Ω, x Ω⟫_ℂ) {c d : K →L[ℂ] K}
    (hc : c ∈ M) (hd : d ∈ M) :
    (star (rmul M Ω (star c) * expProj N Ω) * (rmul M Ω (star d) * expProj N Ω)) Ω =
      E (star d * c) Ω := by
  have hbal := htr.isBalanced
  rw [star_mul, star_expProj, star_rmul hcyc htr (star_mem hc), star_star]
  calc (expProj N Ω * rmul M Ω c * (rmul M Ω (star d) * expProj N Ω)) Ω
      = expProj N Ω (rmul M Ω c (rmul M Ω (star d) (expProj N Ω Ω))) := rfl
    _ = expProj N Ω (rmul M Ω c (star d Ω)) := by
        rw [expProj_self, rmul_self hcyc hbal (star_mem hd)]
    _ = expProj N Ω ((star d * c) Ω) := by
        rw [rmul_apply hcyc hbal hc (star_mem hd)]
        rfl
    _ = E (star d * c) Ω :=
        expProj_apply_of_isExpectation hE hEΩ (mul_mem (star_mem hd) hc)

/-- A finite family `b` in `M` whose operators `V i = rmul M Ω (star (b i)) * e`, with `e` the
projection onto the closure of `N Ω`, satisfy `∑ i, V i * star (V i) = 1` is a Pimsner–Popa
basis of `M` over `N`. -/
theorem isQuasiBasis_of_sum_rmul_mul_expProj_mul_star (hcyc : IsCyclic M Ω)
    (htr : IsTracial M Ω) (hE : IsExpectation N M E)
    (hEΩ : ∀ x ∈ M, ⟪Ω, E x Ω⟫_ℂ = ⟪Ω, x Ω⟫_ℂ) (hbM : ∀ i, b i ∈ M)
    (hsum : ∑ i, rmul M Ω (star (b i)) * expProj N Ω *
      star (rmul M Ω (star (b i)) * expProj N Ω) = 1) :
    IsQuasiBasis M E b := by
  refine ⟨hbM, fun x hx => ?_⟩
  have hx' : star x ∈ M := star_mem hx
  have h1 : (∑ i, E (star x * b i) * star (b i)) Ω = star x Ω := by
    have h := congrArg (fun T : K →L[ℂ] K => T (star x Ω)) hsum
    simp only [sum_apply, one_apply_eq_self] at h
    rw [sum_apply, ← h]
    exact Finset.sum_congr rfl fun i _ =>
      (rmul_mul_expProj_mul_star_apply hcyc htr hE hEΩ (hbM i) hx').symm
  have h2 : ∑ i, E (star x * b i) * star (b i) = star x := by
    have hmem : ∑ i, E (star x * b i) * star (b i) - star x ∈ M :=
      sub_mem (sum_mem fun i _ => mul_mem (hE.map_mem' (mul_mem hx' (hbM i)))
        (star_mem (hbM i))) hx'
    exact sub_eq_zero.mp (hcyc.eq_zero_of_mem_of_apply_eq_zero htr hmem
      (by rw [sub_apply, h1, sub_self]))
  have h3 := congrArg star h2
  rw [star_sum, star_star] at h3
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h3
  rw [star_mul, star_star, ← hE.map_star (mul_mem hx' (hbM i)), star_mul, star_star]

/-- **Orthonormal Pimsner–Popa bases, in standard form.** Let `N ⊆ M` be von Neumann algebras
in standard form, with `N` a factor, and suppose that `M` has a finite Pimsner–Popa basis over
`N` with `∑ i, b i * star (b i) = r • 1`. Then, for the integer `n` with `n ≤ r < n + 1`, there
is a Pimsner–Popa basis `c 0, …, c n` of length `n + 1` with `E (star (c i) * c j) = 0` for
`i ≠ j`, `E (star (c i) * c i) = 1` for `i < n`, and `E (star (c n) * c n)` a projection whose
value under the vector functional of `Ω` is `r - n`. -/
theorem exists_isQuasiBasis_orthonormal (hN : N.IsFactorB) (hΩ : ‖Ω‖ = 1) (hcyc : IsCyclic M Ω)
    (htr : IsTracial M Ω) (hE : IsExpectation N M E)
    (hEΩ : ∀ x ∈ M, ⟪Ω, E x Ω⟫_ℂ = ⟪Ω, x Ω⟫_ℂ) (hb : IsQuasiBasis M E b) {r : ℝ}
    (hr : ∑ i, b i * star (b i) = (r : ℂ) • (1 : K →L[ℂ] K)) (hr0 : 0 < r) {n : ℕ}
    (hnr : (n : ℝ) ≤ r) (hrn : r < n + 1) :
    ∃ c : Fin (n + 1) → K →L[ℂ] K, IsQuasiBasis M E c ∧
      (∀ i j, i ≠ j → E (star (c i) * c j) = 0) ∧
      (∀ i : Fin n, E (star (c i.castSucc) * c i.castSucc) = 1) ∧
      IsStarProjection (E (star (c (Fin.last n)) * c (Fin.last n))) ∧
      ⟪Ω, E (star (c (Fin.last n)) * c (Fin.last n)) Ω⟫_ℂ = ((r - n : ℝ) : ℂ) := by
  have hee := isStarProjection_expProj N Ω
  have hσ := isTrace_commutant_of_isQuasiBasis hΩ hcyc htr hE hEΩ hb hr hr0
  have hσe : ((r⁻¹ : ℝ) : ℂ) * ∑ i, ⟪star (b i) Ω, expProj N Ω (star (b i) Ω)⟫_ℂ =
      ((r⁻¹ : ℝ) : ℂ) := by
    rw [sum_inner_star_apply_expProj hE hEΩ hb, inner_self_eq_norm_sq_to_K, hΩ]
    simp
  have hn1 : (n : ℝ) * r⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hr0]
    exact hnr
  have hn2 : 1 < ((n : ℝ) + 1) * r⁻¹ := by
    rw [← div_eq_mul_inv, one_lt_div hr0]
    exact hrn
  obtain ⟨v, w, hvP, hwP, hv, hvw, hwe, hw, hsum⟩ :=
    hσ.exists_frame_of_isStarProjection (isFactor_commutant hN) (expProj_mem_commutant N Ω)
      hee hσe hn1 hn2
  have hve : ∀ i, v i * expProj N Ω = v i := fun i =>
    VonNeumannAlgebra.mul_eq_self_of_star_mul_self_eq hee (by simpa using hv i i)
  choose cv hcvM hcv using fun i =>
    exists_eq_rmul_mul_expProj hcyc htr hE hEΩ hb (hvP i) (hve i)
  obtain ⟨cw, hcwM, hcw⟩ := exists_eq_rmul_mul_expProj hcyc htr hE hEΩ hb hwP hwe
  set c : Fin (n + 1) → K →L[ℂ] K := Fin.snoc cv cw with hc
  set V : Fin (n + 1) → K →L[ℂ] K := fun j => rmul M Ω (star (c j)) * expProj N Ω with hV
  have hVc : ∀ i : Fin n, V i.castSucc = v i := fun i => by
    simp only [hV, hc, Fin.snoc_castSucc]
    exact (hcv i).symm
  have hVl : V (Fin.last n) = w := by
    simp only [hV, hc, Fin.snoc_last]
    exact hcw.symm
  have hcM : ∀ j, c j ∈ M := fun j => by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [hc] using hcwM
    · simpa [hc] using hcvM i
  have hsumV : ∑ j, V j * star (V j) = 1 := by
    rw [Fin.sum_univ_castSucc, hVl]
    simp only [hVc]
    exact hsum
  have hquasi : IsQuasiBasis M E c :=
    isQuasiBasis_of_sum_rmul_mul_expProj_mul_star hcyc htr hE hEΩ hcM hsumV
  have hwv : ∀ i, star w * v i = 0 := fun i => by
    have := congrArg star (hvw i)
    rwa [star_mul, star_star, star_zero] at this
  have horth : ∀ i j, i ≠ j → star (V i) * V j = 0 := by
    intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · intro h
        exact absurd rfl h
      · intro _
        rw [hVl, hVc, hwv j]
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · intro _
        rw [hVl, hVc, hvw i]
      · intro h
        rw [hVc, hVc, hv i j, if_neg fun h' => h (by rw [h'])]
  have hkey : ∀ i j, E (star (c j) * c i) Ω = (star (V i) * V j) Ω := fun i j =>
    (star_rmul_mul_expProj_mul_apply hcyc htr hE hEΩ (hcM i) (hcM j)).symm
  have hsep : ∀ a ∈ M, a Ω = 0 → a = 0 := fun a ha h =>
    hcyc.eq_zero_of_mem_of_apply_eq_zero htr ha h
  have hmemE : ∀ i j, E (star (c i) * c j) ∈ N := fun i j =>
    hE.map_mem (mul_mem (star_mem (hcM i)) (hcM j))
  have hone : ∀ i : Fin n, E (star (c i.castSucc) * c i.castSucc) = 1 := fun i => by
    have h1 : E (star (c i.castSucc) * c i.castSucc) Ω = Ω := by
      rw [hkey, hVc, hv i i, if_pos rfl, expProj_self]
    exact sub_eq_zero.mp (hsep _ (sub_mem (hE.le (hmemE _ _)) (one_mem M))
      (by rw [sub_apply, h1, one_apply_eq_self, sub_self]))
  refine ⟨c, hquasi, fun i j hij => ?_, hone, ?_, ?_⟩
  · refine hsep _ (hE.le (hmemE i j)) ?_
    rw [hkey j i, horth j i (Ne.symm hij), zero_apply]
  · have hfΩ : E (star (c (Fin.last n)) * c (Fin.last n)) Ω = (star w * w) Ω := by
      rw [hkey, hVl]
    have hfP : star w * w ∈ N.commutant := mul_mem (star_mem hwP) hwP
    have hff : IsStarProjection (star w * w) :=
      VonNeumannAlgebra.isStarProjection_star_mul_self_of_partialIsometry hw
    have hf'N := hmemE (Fin.last n) (Fin.last n)
    refine ⟨?_, ?_⟩
    · have h1 : (E (star (c (Fin.last n)) * c (Fin.last n)) *
          E (star (c (Fin.last n)) * c (Fin.last n))) Ω =
          E (star (c (Fin.last n)) * c (Fin.last n)) Ω := by
        rw [mul_apply_eq_comp, hfΩ, ← mul_apply_eq_comp,
          VonNeumannAlgebra.mem_commutant_iff.mp hfP _ hf'N, mul_apply_eq_comp, hfΩ,
          ← mul_apply_eq_comp, hff.isIdempotentElem.eq]
      exact sub_eq_zero.mp (hsep _ (sub_mem (mul_mem (hE.le hf'N) (hE.le hf'N)) (hE.le hf'N))
        (by rw [sub_apply, h1, sub_self]))
    · show star (E (star (c (Fin.last n)) * c (Fin.last n))) = _
      rw [← hE.map_star (mul_mem (star_mem (hcM _)) (hcM _)), star_mul, star_star]
  · have hsumc : ∑ j, c j * star (c j) = (r : ℂ) • (1 : K →L[ℂ] K) := by
      rw [hquasi.sum_mul_star_eq hE hb, hr]
    have h1 : ∀ j, ⟪Ω, (c j * star (c j)) Ω⟫_ℂ = ⟪Ω, E (star (c j) * c j) Ω⟫_ℂ := fun j => by
      rw [htr _ (hcM j) _ (star_mem (hcM j)), hEΩ _ (mul_mem (star_mem (hcM j)) (hcM j))]
    have h2 : ⟪Ω, (∑ j, c j * star (c j)) Ω⟫_ℂ = (r : ℂ) := by
      rw [hsumc, smul_apply, one_apply_eq_self, inner_smul_right, inner_self_eq_norm_sq_to_K,
        hΩ]
      simp
    rw [inner_sum_apply, Finset.sum_congr rfl fun j _ => h1 j, Fin.sum_univ_castSucc] at h2
    have h3 : ∀ i : Fin n, ⟪Ω, E (star (c i.castSucc) * c i.castSucc) Ω⟫_ℂ = 1 := fun i => by
      rw [hone i, one_apply_eq_self, inner_self_eq_norm_sq_to_K, hΩ]
      simp
    rw [Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at h2
    push_cast
    rw [← h2]
    ring

end orthonormal

end TracialVector

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M N : VonNeumannAlgebra H}

/-- **Orthonormal Pimsner–Popa bases.** Let `N ⊆ M` be von Neumann algebras with `N` a factor,
`τ` a trace of `M` and `E` the expectation of `M` onto `N` that preserves `τ`, and suppose that
`M` has a finite Pimsner–Popa basis over `N` with `∑ i, b i * star (b i) = r • 1`. Then, for the
integer `n` with `n ≤ r < n + 1`, there is a Pimsner–Popa basis `c 0, …, c n` of length `n + 1`
with `E (star (c i) * c j) = 0` for `i ≠ j`, `E (star (c i) * c i) = 1` for `i < n`, and
`E (star (c n) * c n)` a projection of trace `r - n`. -/
theorem IsTrace.exists_isQuasiBasis_orthonormal {τ : (H →L[ℂ] H) → ℂ}
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hτ : M.IsTrace τ) (hN : N.IsFactorB)
    (hE : IsExpectation N M E) (hEτ : ∀ x ∈ M, τ (E x) = τ x) {ι : Type*} [Fintype ι]
    {b : ι → H →L[ℂ] H} (hb : IsQuasiBasis M E b) {r : ℝ}
    (hr : ∑ i, b i * star (b i) = (r : ℂ) • (1 : H →L[ℂ] H)) {n : ℕ}
    (hnr : (n : ℝ) ≤ r) (hrn : r < n + 1) :
    ∃ c : Fin (n + 1) → H →L[ℂ] H, IsQuasiBasis M E c ∧
      (∀ i j, i ≠ j → E (star (c i) * c j) = 0) ∧
      (∀ i : Fin n, E (star (c i.castSucc) * c i.castSucc) = 1) ∧
      IsStarProjection (E (star (c (Fin.last n)) * c (Fin.last n))) ∧
      τ (E (star (c (Fin.last n)) * c (Fin.last n))) = ((r - n : ℝ) : ℂ) := by
  have hNM := hE.le
  have hH : Nontrivial H := by
    by_contra hH
    rw [not_nontrivial_iff_subsingleton] at hH
    have h1 : (1 : H →L[ℂ] H) = 0 := Subsingleton.elim _ _
    have h2 := hτ.map_one
    rw [h1, hτ.map_zero] at h2
    exact zero_ne_one h2
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one (hb.one_le hE hr)
  obtain ⟨Ξ, hΞ, hf⟩ := hτ.exists_vecSum
  have htr : ∀ a ∈ M, ∀ b ∈ M, vecSum Ξ (a * b) = vecSum Ξ (b * a) := fun a ha b hb => by
    rw [← hΞ _ (mul_mem ha hb), ← hΞ _ (mul_mem hb ha), hτ.mul_comm ha hb]
  have h1 : vecSum Ξ 1 = 1 := by rw [← hΞ 1 (one_mem M), hτ.map_one]
  have hNMK : gnsImage M Ξ N ≤ gnsImage M Ξ M := gnsImage_mono hNM
  have hcyc : TracialVector.IsCyclic (gnsImage M Ξ M) (gnsVec M Ξ) := isCyclic_gnsImage
  have htrK := isTracial_gnsImage htr hf
  have hΩ : ‖gnsVec M Ξ‖ = 1 := norm_gnsVec h1
  have hNK : (gnsImage M Ξ N).IsFactorB := isFactor_gnsImage_of_le htr hf hNM hN
  have hτK := isTrace_gnsImage htr hf h1
  set EK := traceExpectation (gnsImage M Ξ N) (fun x => ⟪gnsVec M Ξ, x (gnsVec M Ξ)⟫_ℂ)
    with hEK
  have hEK' : IsExpectation (gnsImage M Ξ N) (gnsImage M Ξ M) EK :=
    hτK.isExpectation_traceExpectation hNMK
  have hEKΩ : ∀ x ∈ gnsImage M Ξ M,
      ⟪gnsVec M Ξ, EK x (gnsVec M Ξ)⟫_ℂ = ⟪gnsVec M Ξ, x (gnsVec M Ξ)⟫_ℂ := fun x hx =>
    hτK.traceExpectation_trace hNMK hx
  have hint : ∀ y ∈ M, EK (gnsRep M Ξ y) = gnsRep M Ξ (E y) := fun y hy =>
    traceExpectation_gnsRep hΞ htr hf h1 hE hEτ hy
  have hbK : IsQuasiBasis (gnsImage M Ξ M) EK (fun i => gnsRep M Ξ (b i)) :=
    isQuasiBasis_gnsRep hΞ htr hf h1 hE hEτ hb
  have hrK : ∑ i, gnsRep M Ξ (b i) * star (gnsRep M Ξ (b i)) =
      (r : ℂ) • (1 : gnsSpace M Ξ →L[ℂ] gnsSpace M Ξ) := sum_gnsRep_mul_star hb.mem hr
  obtain ⟨cK, hcK, horth, hone, hproj, htrace⟩ :=
    TracialVector.exists_isQuasiBasis_orthonormal hNK hΩ hcyc htrK hEK' hEKΩ hbK hrK hr0
      hnr hrn
  choose c hcM hc using fun j => (mem_gnsImage_self_iff htr hf).mp (hcK.mem j)
  have hinj : ∀ {x y : H →L[ℂ] H}, x ∈ M → y ∈ M → gnsRep M Ξ x = gnsRep M Ξ y → x = y :=
    fun hx hy h => eq_of_gnsRep_eq hf hx hy h
  have hEc : ∀ i j, gnsRep M Ξ (E (star (c i) * c j)) = EK (star (cK i) * cK j) :=
    fun i j => by
      rw [hc i, hc j, ← gnsRep_star, ← gnsRep_mul M Ξ _ (hcM j),
        hint _ (mul_mem (star_mem (hcM i)) (hcM j))]
  have hmemE : ∀ i j, E (star (c i) * c j) ∈ M := fun i j =>
    hE.map_mem' (mul_mem (star_mem (hcM i)) (hcM j))
  refine ⟨c, ⟨hcM, fun x hx => ?_⟩, fun i j hij => ?_, fun i => ?_, ?_, ?_⟩
  · refine hinj (sum_mem fun i _ => mul_mem (hcM i)
      (hE.map_mem' (mul_mem (star_mem (hcM i)) hx))) hx ?_
    rw [gnsRep_sum, ← hcK.expansion (gnsRep_mem_gnsImage hx)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmem : star (c i) * x ∈ M := mul_mem (star_mem (hcM i)) hx
    rw [gnsRep_mul M Ξ _ (hE.map_mem' hmem), ← hint _ hmem, gnsRep_mul M Ξ _ hx, gnsRep_star,
      hc i]
  · refine hinj (hmemE i j) (zero_mem M) ?_
    rw [hEc, horth i j hij, gnsRep_zero]
  · refine hinj (hmemE _ _) (one_mem M) ?_
    rw [hEc, hone i, gnsRep_one]
  · rw [← hEc] at hproj
    refine ⟨hinj (mul_mem (hmemE _ _) (hmemE _ _)) (hmemE _ _) ?_,
      hinj (star_mem (hmemE _ _)) (hmemE _ _) ?_⟩
    · rw [gnsRep_mul M Ξ _ (hmemE _ _)]
      exact hproj.isIdempotentElem
    · rw [gnsRep_star]
      exact hproj.isSelfAdjoint
  · rw [hΞ _ (hmemE _ _), ← inner_gnsVec_gnsRep_gnsVec (hmemE _ _), hEc]
    exact htrace

/-- **Orthonormal Pimsner–Popa bases, integer index.** Let `N ⊆ M` be von Neumann algebras with
`N` a factor, `τ` a trace of `M` and `E` the expectation of `M` onto `N` that preserves `τ`, and
suppose that `M` has a finite Pimsner–Popa basis over `N` with `∑ i, b i * star (b i) = n • 1`
for a natural number `n`. Then there is a Pimsner–Popa basis `c 0, …, c (n - 1)` of length
exactly `n` with `E (star (c i) * c j) = 1` for `i = j` and `0` otherwise. -/
theorem IsTrace.exists_isQuasiBasis_orthonormal_of_natCast {τ : (H →L[ℂ] H) → ℂ}
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hτ : M.IsTrace τ) (hN : N.IsFactorB)
    (hE : IsExpectation N M E) (hEτ : ∀ x ∈ M, τ (E x) = τ x) {ι : Type*} [Fintype ι]
    {b : ι → H →L[ℂ] H} (hb : IsQuasiBasis M E b) {n : ℕ}
    (hr : ∑ i, b i * star (b i) = (n : ℂ) • (1 : H →L[ℂ] H)) :
    ∃ c : Fin n → H →L[ℂ] H, IsQuasiBasis M E c ∧
      ∀ i j, E (star (c i) * c j) = if i = j then 1 else 0 := by
  have hr' : ∑ i, b i * star (b i) = (((n : ℝ) : ℂ)) • (1 : H →L[ℂ] H) := by
    rw [hr, Complex.ofReal_natCast]
  obtain ⟨c, hc, horth, hone, -, htrace⟩ :=
    hτ.exists_isQuasiBasis_orthonormal hN hE hEτ hb hr' le_rfl (lt_add_one _)
  have hlast : c (Fin.last n) = 0 := by
    refine hτ.eq_zero_of_star_mul_self (hc.mem _) ?_
    rw [← hEτ _ (mul_mem (star_mem (hc.mem _)) (hc.mem _)), htrace, sub_self, Complex.ofReal_zero]
  refine ⟨fun i => c i.castSucc, ⟨fun i => hc.mem _, fun x hx => ?_⟩, fun i j => ?_⟩
  · have h := hc.expansion hx
    rwa [Fin.sum_univ_castSucc, hlast, zero_mul, add_zero] at h
  · split_ifs with hij
    · rw [hij]
      exact hone j
    · exact horth _ _ fun h => hij (Fin.castSucc_injective n h)

end VonNeumannAlgebra
