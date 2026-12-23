import Canon.Lemmas.VonNeumann.HyperfiniteUnique.Expectation
import Canon.Lemmas.VonNeumann.HyperfiniteUnique.MatrixModel
import Canon.Lemmas.VonNeumann.HyperfiniteUnique.Tower
import Mathlib.Analysis.Matrix.Spectrum

/-!
# A projection near a matrix algebra is near a projection of that algebra

Part of the proof that two hyperfinite factors of type II₁ are isomorphic (Murray and
von Neumann). Let `M` have a trace sequence `Ξ`, with trace `τ = vecSum Ξ` and trace norm
`‖a‖₂ = ‖ampApply Ξ a‖`, and let `e` be a system of matrix units of `M` with sum `1`, of size `n`.
Let `p` be a projection of `M` whose trace is a multiple of `1 / n`. Then the span `Q` of the
units contains a projection `f` of the same trace with `‖p - f‖₂ ≤ 3 ‖p - y‖₂` for every `y ∈ Q`.

The proof is by linear algebra. Let `h` be the expectation of `p` onto `Q`, the element of `Q`
nearest to `p` in trace norm; its matrix is Hermitian. Diagonalise it with a unitary matrix: this
gives a star-algebra map `Ψ` from the functions on the index set into `Q` with
`τ(Ψ x) = (∑ i, x i) / n` and `τ(Ψ x p) = (∑ i, x i t i) / n`, where `h = Ψ t`. The eigenvalues
`t i` lie in `[0, 1]` and add up to `r = n τ(p)`. Let `S` be a set of `r` indices carrying largest
eigenvalues, and `f = Ψ 1_S`. Then
`n ‖h - f‖₂² = ∑ i ∈ S, (1 - t i)² + ∑ i ∉ S, (t i)² ≤ 4 ∑ i, t i (1 - t i) = 4 n ‖p - h‖₂²`.

## Main definitions

* `VonNeumannAlgebra.IsMatrixUnitsOf.diagHom he U`: the star-algebra map sending a function `x`
  on the index set to the operator with matrix `U * diagonal x * star U`, for a unitary
  matrix `U`.

## Main statements

* `Finset.sum_sub_indicator_sq_le`: the inequality between real numbers displayed above.
* `VonNeumannAlgebra.IsTraceSeq.exists_isStarProjection_near_of_card_mul_eq`: the statement
  above.
* `VonNeumannAlgebra.IsTraceSeq.exists_isStarProjection_near`: the same for units of size `2 ^ k`
  and a projection of trace `2 ^ (-j)`, `j ≤ k`.
-/

open scoped InnerProductSpace

section Real

variable {ι : Type*} [Fintype ι]

/-- For every `r` at most the size of a finite family of real numbers there is a set of `r`
indices carrying `r` largest members of the family. -/
theorem Finset.exists_card_eq_forall_le (t : ι → ℝ) {r : ℕ} (hr : r ≤ Fintype.card ι) :
    ∃ S : Finset ι, S.card = r ∧ ∀ i ∈ S, ∀ j ∉ S, t j ≤ t i := by
  classical
  induction r with
  | zero => exact ⟨∅, rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | succ r ih =>
    obtain ⟨S, hS, htop⟩ := ih (Nat.le_of_succ_le hr)
    have hne : (Sᶜ : Finset ι).Nonempty := by
      rw [← Finset.card_pos, Finset.card_compl, hS]
      omega
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image Sᶜ t hne
    have hjS : j ∉ S := Finset.mem_compl.mp hj
    refine ⟨insert j S, by rw [Finset.card_insert_of_notMem hjS, hS], fun i hi l hl => ?_⟩
    rw [Finset.mem_insert, not_or] at hl
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hmax l (Finset.mem_compl.mpr hl.2)
    · exact htop i hi l hl.2

/-- Let numbers `t i` of `[0, 1]` add up to the size of a set `S` of indices that carries largest
members of the family. Then the squared distance from `t` to the indicator of `S` is at most
`4 * ∑ i, t i * (1 - t i)`. -/
theorem Finset.sum_sub_indicator_sq_le [DecidableEq ι] (S : Finset ι) (t : ι → ℝ)
    (h0 : ∀ i, 0 ≤ t i) (h1 : ∀ i, t i ≤ 1) (hsum : ∑ i, t i = S.card)
    (htop : ∀ i ∈ S, ∀ j ∉ S, t j ≤ t i) :
    ∑ i, (t i - if i ∈ S then 1 else 0) ^ 2 ≤ 4 * ∑ i, t i * (1 - t i) := by
  have hL : ∑ i, (t i - if i ∈ S then 1 else 0) ^ 2 =
      ∑ i ∈ S, (1 - t i) ^ 2 + ∑ i ∈ Sᶜ, t i ^ 2 := by
    rw [← Finset.sum_add_sum_compl S]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [if_pos hi]
      ring
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [if_neg (Finset.mem_compl.mp hi), sub_zero]
  have hR : ∑ i, t i * (1 - t i) = ∑ i ∈ S, t i * (1 - t i) + ∑ i ∈ Sᶜ, t i * (1 - t i) :=
    (Finset.sum_add_sum_compl S _).symm
  have hs : ∑ i ∈ S, (1 - t i) = ∑ i ∈ Sᶜ, t i := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← hsum,
      ← Finset.sum_add_sum_compl S]
    ring
  have ha : 0 ≤ ∑ i ∈ S, t i * (1 - t i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (h0 i) (sub_nonneg.mpr (h1 i))
  have hb : 0 ≤ ∑ i ∈ Sᶜ, t i * (1 - t i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (h0 i) (sub_nonneg.mpr (h1 i))
  have hS1 : ∑ i ∈ S, (1 - t i) ^ 2 ≤ ∑ i ∈ S, (1 - t i) :=
    Finset.sum_le_sum fun i _ => by nlinarith [h0 i, h1 i]
  have hS2 : ∑ i ∈ Sᶜ, t i ^ 2 ≤ ∑ i ∈ Sᶜ, t i :=
    Finset.sum_le_sum fun i _ => by nlinarith [h0 i, h1 i]
  rw [hL, hR]
  by_cases hhalf : ∀ i ∈ S, 1 / 2 ≤ t i
  · have h2 : ∑ i ∈ S, (1 - t i) ≤ 2 * ∑ i ∈ S, t i * (1 - t i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => by nlinarith [hhalf i hi, h1 i]
    linarith
  · obtain ⟨i₀, hi₀, hlt⟩ : ∃ i ∈ S, t i < 1 / 2 := by simpa using hhalf
    have h2 : ∑ i ∈ Sᶜ, t i ≤ 2 * ∑ i ∈ Sᶜ, t i * (1 - t i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := htop i₀ hi₀ j (Finset.mem_compl.mp hj)
      nlinarith [h0 j]
    linarith

end Real

namespace VonNeumannAlgebra

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} {Ξ : lp (fun _ : ℕ => H) 2}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → ι → H →L[ℂ] H}

/-- For projections `p` and `q` of `M`, the trace of `q * p` is the squared trace norm of
`p * q`. -/
theorem IsTraceSeq.vecSum_mul_of_isStarProjection (hΞ : M.IsTraceSeq Ξ)
    {p q : H →L[ℂ] H} (hp : p ∈ M) (hq : q ∈ M) (hpp : IsStarProjection p)
    (hqq : IsStarProjection q) :
    vecSum Ξ (q * p) = ((‖ampApply Ξ (p * q)‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : q * p * (p * q) = q * (p * q) := by
    rw [mul_assoc, ← mul_assoc p p q, hpp.isIdempotentElem.eq]
  rw [← vecSum_star_mul_self, star_mul, hpp.isSelfAdjoint.star_eq, hqq.isSelfAdjoint.star_eq, h1,
    hΞ.mul_comm q hq (p * q) (mul_mem hp hq), mul_assoc, hqq.isIdempotentElem.eq,
    hΞ.mul_comm q hq p hp]

/-- A system of matrix units with sum `1` on a non-zero space has a non-empty index set. -/
theorem IsMatrixUnitsOf.nonempty (he : IsMatrixUnitsOf e 1) (h1 : (1 : H →L[ℂ] H) ≠ 0) :
    Nonempty ι := by
  by_contra hι
  rw [not_nonempty_iff] at hι
  exact h1 (by rw [← he.sum_eq, Finset.univ_eq_empty, Finset.sum_empty])

section Diagonal

/-- The star-algebra map from the functions on the index set to the operators that sends `x` to
the operator whose matrix, relative to a system of matrix units with sum `1`, is
`U * diagonal x * star U`, for a unitary matrix `U`. -/
noncomputable def IsMatrixUnitsOf.diagHom (he : IsMatrixUnitsOf e 1)
    (U : Matrix.unitaryGroup ι ℂ) : (ι → ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) :=
  (he.matrixHom.comp
    (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U : Matrix ι ι ℂ →⋆ₐ[ℂ] Matrix ι ι ℂ)).comp
    { Matrix.diagonalAlgHom ℂ with
      map_star' := fun x => by
        simp [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose] }

/-- The value of `IsMatrixUnitsOf.diagHom`. -/
theorem IsMatrixUnitsOf.diagHom_apply (he : IsMatrixUnitsOf e 1) (U : Matrix.unitaryGroup ι ℂ)
    (x : ι → ℂ) :
    he.diagHom U x = he.matrixHom (U * Matrix.diagonal x * star (U : Matrix ι ι ℂ)) := rfl

/-- The trace of a value of `IsMatrixUnitsOf.diagHom` is the normalised sum of the function. -/
theorem IsMatrixUnitsOf.vecSum_diagHom (he : IsMatrixUnitsOf e 1) (hΞ : M.IsTraceSeq Ξ)
    (hemem : ∀ a b, e a b ∈ M) (U : Matrix.unitaryGroup ι ℂ) (x : ι → ℂ) :
    vecSum Ξ (he.diagHom U x) = (Fintype.card ι : ℂ)⁻¹ * ∑ i, x i := by
  rw [he.diagHom_apply, he.vecSum_matrixHom hΞ hemem, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]

end Diagonal

section Near

/-- Let `Ψ` be a star-algebra map from the functions on a finite set of size `n` into `M` with
`τ(Ψ x) = (∑ i, x i) / n`, and let a projection `p` of `M` satisfy
`τ(Ψ x * p) = (∑ i, x i * t i) / n` for real numbers `t i`, and `n * τ(p) = r`. Then there is a
set `S` of `r` indices with `‖p - Ψ 1_S‖₂ ≤ 3 * ‖p - Ψ t‖₂`. -/
theorem IsTraceSeq.exists_finset_norm_ampApply_sub_le (hΞ : M.IsTraceSeq Ξ) [Nonempty ι]
    (Ψ : (ι → ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (hΨ : ∀ x, Ψ x ∈ M)
    (hτ : ∀ x, vecSum Ξ (Ψ x) = (Fintype.card ι : ℂ)⁻¹ * ∑ i, x i)
    {p : H →L[ℂ] H} (hp : p ∈ M) (hpp : IsStarProjection p) (t : ι → ℝ)
    (hexp : ∀ x, vecSum Ξ (Ψ x * p) = (Fintype.card ι : ℂ)⁻¹ * ∑ i, x i * (t i : ℂ))
    {r : ℕ} (hr : (Fintype.card ι : ℂ) * vecSum Ξ p = r) :
    ∃ S : Finset ι, S.card = r ∧
      ‖ampApply Ξ (p - Ψ (fun i => if i ∈ S then 1 else 0))‖ ≤
        3 * ‖ampApply Ξ (p - Ψ (fun i => (t i : ℂ)))‖ := by
  have hn0 : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hnpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  -- the trace of `p` and the sum of the `t i`
  have hτp : vecSum Ξ p = (Fintype.card ι : ℂ)⁻¹ * ∑ i, (t i : ℂ) := by
    have h := hexp 1
    rw [map_one, one_mul] at h
    simpa using h
  have hsum : ∑ i, t i = r := by
    have h : ((∑ i, t i : ℝ) : ℂ) = (r : ℂ) := by
      rw [← hr, hτp, Complex.ofReal_sum]
      field_simp
    exact_mod_cast h
  -- the numbers `t i` lie in `[0, 1]`
  have hq : ∀ i, IsStarProjection (Ψ (Pi.single i 1)) := fun i =>
    ⟨by rw [IsIdempotentElem, ← map_mul, ← Pi.single_mul, mul_one],
      by rw [IsSelfAdjoint, ← map_star, ← Pi.single_star, star_one]⟩
  have hsingle : ∀ i, ∑ j, (Pi.single i 1 : ι → ℂ) j * (t j : ℂ) = t i := by
    intro i
    simp [Pi.single_apply]
  have ht0 : ∀ i, 0 ≤ t i := by
    intro i
    have h := hΞ.vecSum_mul_of_isStarProjection hp (hΨ _) hpp (hq i)
    rw [hexp, hsingle] at h
    have h' : (t i : ℂ) =
        (((Fintype.card ι : ℝ) * ‖ampApply Ξ (p * Ψ (Pi.single i 1))‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, ← h]
      push_cast
      field_simp
    have h'' : t i = (Fintype.card ι : ℝ) * ‖ampApply Ξ (p * Ψ (Pi.single i 1))‖ ^ 2 := by
      exact_mod_cast h'
    rw [h'']
    positivity
  have ht1 : ∀ i, t i ≤ 1 := by
    intro i
    have h := hΞ.vecSum_mul_of_isStarProjection (sub_mem (one_mem M) hp) (hΨ _) hpp.one_sub
      (hq i)
    rw [mul_sub, mul_one, vecSum_sub, hτ, hexp, hsingle, Finset.sum_pi_single'] at h
    have h' : ((1 - t i : ℝ) : ℂ) =
        (((Fintype.card ι : ℝ) * ‖ampApply Ξ ((1 - p) * Ψ (Pi.single i 1))‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, ← h]
      push_cast
      field_simp
      simp
    have h'' : 1 - t i = (Fintype.card ι : ℝ) * ‖ampApply Ξ ((1 - p) * Ψ (Pi.single i 1))‖ ^ 2 := by
      exact_mod_cast h'
    have h3 : 0 ≤ 1 - t i := by
      rw [h'']
      positivity
    linarith
  -- the squared distance from `p` to `Ψ t`
  set tc : ι → ℂ := fun i => (t i : ℂ) with htc
  have hstar : star tc = tc := by
    ext i
    simp [htc]
  have hh : star (Ψ tc) = Ψ tc := by rw [← map_star, hstar]
  have hph : ‖ampApply Ξ (p - Ψ tc)‖ ^ 2 = (Fintype.card ι : ℝ)⁻¹ * ∑ i, t i * (1 - t i) := by
    have h := vecSum_star_mul_self Ξ (p - Ψ tc)
    rw [star_sub, hpp.isSelfAdjoint.star_eq, hh, sub_mul, mul_sub, mul_sub,
      hpp.isIdempotentElem.eq, ← map_mul, vecSum_sub, vecSum_sub, vecSum_sub,
      hΞ.mul_comm p hp _ (hΨ tc), hexp, hτ, hτp] at h
    have h' : ((‖ampApply Ξ (p - Ψ tc)‖ ^ 2 : ℝ) : ℂ) =
        (((Fintype.card ι : ℝ)⁻¹ * ∑ i, t i * (1 - t i) : ℝ) : ℂ) := by
      rw [← h]
      push_cast
      simp only [htc, Pi.mul_apply, mul_sub, mul_one, Finset.sum_sub_distrib]
      ring
    exact_mod_cast h'
  -- the choice of `S`
  have hrle : r ≤ Fintype.card ι := by
    have h : (r : ℝ) ≤ Fintype.card ι := by
      rw [← hsum]
      calc ∑ i, t i ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ => ht1 i
        _ = Fintype.card ι := by simp
    exact_mod_cast h
  obtain ⟨S, hS, htop⟩ := Finset.exists_card_eq_forall_le t hrle
  refine ⟨S, hS, ?_⟩
  set χ : ι → ℂ := fun i => if i ∈ S then 1 else 0 with hχ
  -- the squared distance from `Ψ t` to `Ψ 1_S`
  have hhf : ‖ampApply Ξ (Ψ tc - Ψ χ)‖ ^ 2 =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, (t i - if i ∈ S then 1 else 0) ^ 2 := by
    have h := vecSum_star_mul_self Ξ (Ψ tc - Ψ χ)
    rw [← map_sub, ← map_star, ← map_mul, hτ] at h
    have h' : ((‖ampApply Ξ (Ψ tc - Ψ χ)‖ ^ 2 : ℝ) : ℂ) =
        (((Fintype.card ι : ℝ)⁻¹ * ∑ i, (t i - if i ∈ S then 1 else 0) ^ 2 : ℝ) : ℂ) := by
      rw [← map_sub, ← h]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.mul_apply, Pi.star_apply, Pi.sub_apply, htc, hχ]
      split_ifs <;> simp [sq]
    exact_mod_cast h'
  have hkey : ‖ampApply Ξ (Ψ tc - Ψ χ)‖ ^ 2 ≤ (2 * ‖ampApply Ξ (p - Ψ tc)‖) ^ 2 := by
    rw [hhf, mul_pow, hph, ← mul_assoc, _root_.mul_comm (2 ^ 2), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hnpos.le)
    have h := S.sum_sub_indicator_sq_le t ht0 ht1 (by rw [hsum, hS]) htop
    norm_num
    exact h
  have hle : ‖ampApply Ξ (Ψ tc - Ψ χ)‖ ≤ 2 * ‖ampApply Ξ (p - Ψ tc)‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hkey
  calc ‖ampApply Ξ (p - Ψ χ)‖ = ‖ampApply Ξ (p - Ψ tc) + ampApply Ξ (Ψ tc - Ψ χ)‖ := by
        rw [← ampApply_add]
        congr 2
        abel
    _ ≤ ‖ampApply Ξ (p - Ψ tc)‖ + ‖ampApply Ξ (Ψ tc - Ψ χ)‖ := norm_add_le _ _
    _ ≤ 3 * ‖ampApply Ξ (p - Ψ tc)‖ := by linarith

/-- Let `e` be a system of matrix units of `M` with sum `1` and `p` a projection of `M` whose
trace is a multiple of the trace of a unit. Then the span of the units contains a projection `f`
of the same trace whose distance from `p` in trace norm is at most three times the distance from
`p` to any given element of the span. -/
theorem IsTraceSeq.exists_isStarProjection_near_of_card_mul_eq (hΞ : M.IsTraceSeq Ξ)
    (he : IsMatrixUnitsOf e 1) (hemem : ∀ a b, e a b ∈ M) {p : H →L[ℂ] H} (hp : p ∈ M)
    (hpp : IsStarProjection p) {r : ℕ} (hr : (Fintype.card ι : ℂ) * vecSum Ξ p = r)
    {y : H →L[ℂ] H} (hy : y ∈ unitsSpan e) :
    ∃ f ∈ unitsSpan e, IsStarProjection f ∧ vecSum Ξ f = vecSum Ξ p ∧
      ‖ampApply Ξ (p - f)‖ ≤ 3 * ‖ampApply Ξ (p - y)‖ := by
  have : Nonempty ι := he.nonempty hΞ.one_ne_zero
  have hn0 : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  -- the expectation of `p` onto the span of the units, and its matrix `A`
  have hD : ∀ a ∈ he.starSubalgebra, a ∈ M := fun a ha =>
    mem_of_mem_unitsSpan hemem (he.mem_starSubalgebra.mp ha)
  obtain ⟨h, hhD, -, htr, hbest⟩ := hΞ.exists_expectation he.starSubalgebra hD hp
  obtain ⟨A, rfl⟩ := he.mem_unitsSpan_iff.mp (he.mem_starSubalgebra.mp hhD)
  have hexpA : ∀ B : Matrix ι ι ℂ,
      vecSum Ξ (he.matrixHom B * p) = (Fintype.card ι : ℂ)⁻¹ * (B * A).trace := by
    intro B
    have hB : he.matrixHom B ∈ he.starSubalgebra :=
      he.mem_starSubalgebra.mpr (he.matrixHom_mem_unitsSpan B)
    rw [hΞ.mul_comm _ (hD _ hB) p hp, ← htr _ hB, ← map_mul, he.vecSum_matrixHom hΞ hemem,
      Matrix.trace_mul_comm]
  have hentry : ∀ a b, A a b = (Fintype.card ι : ℂ) * vecSum Ξ (e b a * p) := by
    intro a b
    have h1 := hexpA (Matrix.single b a 1)
    rw [he.matrixHom_single, one_smul, Matrix.trace_single_mul, one_smul] at h1
    rw [h1, mul_inv_cancel_left₀ hn0]
  have hA : A.IsHermitian := by
    ext a b
    rw [Matrix.conjTranspose_apply, hentry, hentry, star_mul', star_natCast, ← starRingEnd_apply,
      ← vecSum_star, star_mul, he.star_eq, hpp.isSelfAdjoint.star_eq,
      hΞ.mul_comm p hp _ (hemem b a)]
  -- diagonalisation of `A`
  set U := hA.eigenvectorUnitary with hU
  set t := hA.eigenvalues with ht
  set Ψ := he.diagHom U with hΨdef
  have hΨ : ∀ x, Ψ x ∈ unitsSpan e := fun x => he.matrixHom_mem_unitsSpan _
  have hspec : A = U * Matrix.diagonal (fun i => (t i : ℂ)) * star (U : Matrix ι ι ℂ) := by
    have h := hA.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply] at h
  have hexp : ∀ x, vecSum Ξ (Ψ x * p) = (Fintype.card ι : ℂ)⁻¹ * ∑ i, x i * (t i : ℂ) := by
    intro x
    have hmul : (U : Matrix ι ι ℂ) * Matrix.diagonal x * star (U : Matrix ι ι ℂ) *
        (U * Matrix.diagonal (fun i => (t i : ℂ)) * star (U : Matrix ι ι ℂ)) =
        U * Matrix.diagonal (fun i => x i * (t i : ℂ)) * star (U : Matrix ι ι ℂ) := by
      rw [← Matrix.diagonal_mul_diagonal]
      simp only [mul_assoc]
      rw [← mul_assoc (star (U : Matrix ι ι ℂ)) U, Unitary.coe_star_mul_self, one_mul]
    rw [hΨdef, he.diagHom_apply, hexpA]
    conv_lhs => rw [hspec]
    rw [hmul, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
  obtain ⟨S, hS, hle⟩ := hΞ.exists_finset_norm_ampApply_sub_le Ψ
    (fun x => mem_of_mem_unitsSpan hemem (hΨ x)) (he.vecSum_diagHom hΞ hemem U) hp hpp t hexp hr
  have hh : he.matrixHom A = Ψ (fun i => (t i : ℂ)) := by
    rw [hΨdef, he.diagHom_apply, ← hspec]
  have hbest' := hbest y (he.mem_starSubalgebra.mpr hy)
  rw [hh] at hbest'
  refine ⟨Ψ (fun i => if i ∈ S then 1 else 0), hΨ _, ⟨?_, ?_⟩, ?_, hle.trans ?_⟩
  · rw [IsIdempotentElem, ← map_mul]
    congr 1
    ext i
    simp
  · rw [IsSelfAdjoint, ← map_star]
    congr 1
    ext i
    simp [apply_ite]
  · rw [hΨdef, he.vecSum_diagHom hΞ hemem, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one, hS, ← hr]
    field_simp
  · exact mul_le_mul_of_nonneg_left hbest' (by norm_num)

/-- Let `e` be a system of `2 ^ k × 2 ^ k` matrix units of `M` with sum `1` and `p` a projection
of `M` of trace `2 ^ (-j)` with `j ≤ k`. Then the span of the units contains a projection `f` of
the same trace whose distance from `p` in trace norm is at most three times the distance from
`p` to any given element of the span. -/
theorem IsTraceSeq.exists_isStarProjection_near (hΞ : M.IsTraceSeq Ξ) {k : ℕ}
    {e : (Fin k → Bool) → (Fin k → Bool) → H →L[ℂ] H} (he : IsMatrixUnitsOf e 1)
    (hemem : ∀ a b, e a b ∈ M) {p : H →L[ℂ] H} (hp : p ∈ M) (hpp : IsStarProjection p) {j : ℕ}
    (hj : j ≤ k) (hpj : vecSum Ξ p = ((2 : ℂ)⁻¹) ^ j) {y : H →L[ℂ] H} (hy : y ∈ unitsSpan e) :
    ∃ f ∈ unitsSpan e, IsStarProjection f ∧ vecSum Ξ f = vecSum Ξ p ∧
      ‖ampApply Ξ (p - f)‖ ≤ 3 * ‖ampApply Ξ (p - y)‖ := by
  refine hΞ.exists_isStarProjection_near_of_card_mul_eq he hemem hp hpp (r := 2 ^ (k - j)) ?_ hy
  rw [hpj, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, inv_pow]
  push_cast
  rw [pow_sub₀ _ two_ne_zero hj]

end Near

end VonNeumannAlgebra
