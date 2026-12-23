/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.CrossingExactness
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Div

/-!
# Semi-invariant functions on the fibre of a convolution with a crossing

Let a stable subset `F` of the fibre be cut out by functions `α + x β` that are linear in the
coordinate of the first chart, so that they are `y α + β` on the other. Then the first cohomology
of the ideal of `F` on the projective line vanishes in the twists of degree at least `-1`. So the
semi-invariant functions on `F` of degree zero come from `𝒳_2`, and those of degree `-1` are the
combinations of the sections given by the pairs `(β, -α)`.

## Main results

* `OblomkovRozansky.exists_eq_comp_proj13`: the functions of degree zero.
* `OblomkovRozansky.exists_eq_sections`: those of degree `-1`.
-/

noncomputable section

open Matrix MatrixFactorization Polynomial

namespace OblomkovRozansky

variable {n : ℕ} {j : Fin (n - 1)}
  {F : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 3) (configurationSpace n 3).Point}

/-- The evaluation at a point, as a map of coefficients. -/
abbrev evalCoeff (w : (configurationSpace n 2).Point) :
    (configurationSpace n 2).leftInvariants →+* ℂ :=
  (Pi.evalRingHom (fun _ : (configurationSpace n 2).Point => ℂ) w).comp
    (configurationSpace n 2).leftInvariants.val.toRingHom

theorem evalChart_eq_eval_map (P : (configurationSpace n 2).leftInvariants[X])
    (w : (configurationSpace n 2).Point) (x : ℂ) :
    evalChart P w x = (P.map (evalCoeff w)).eval x :=
  (eval_map _ _).symm

theorem evalChart_eq_sum_range (P : (configurationSpace n 2).leftInvariants[X]) {N : ℕ}
    (hN : P.natDegree < N) (w : (configurationSpace n 2).Point) (x : ℂ) :
    evalChart P w x = ∑ d ∈ Finset.range N, (P.coeff d).1 w * x ^ d := by
  rw [evalChart, eval₂_eq_sum_range' _ hN]
  rfl

/-- Two polynomials that agree with inverted variable are constant. -/
theorem eval_eq_coeff_zero_of_eval_inv {A B : ℂ[X]}
    (h : ∀ x : ℂ, x ≠ 0 → A.eval x = B.eval x⁻¹) (x : ℂ) :
    A.eval x = A.coeff 0 ∧ B.eval x = A.coeff 0 := by
  have hA : A.natDegree = 0 := by
    by_contra hne
    set M := B.natDegree
    have heq : Polynomial.X ^ M * A = B.reflect M := by
      refine eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono
        fun x (hx : x ≠ 0) => ?_)
      let _ := invertibleOfNonzero (inv_ne_zero hx)
      have h2 := eval₂_reflect_mul_pow (RingHom.id ℂ) x⁻¹ M B le_rfl
      rw [invOf_eq_inv, inv_inv] at h2
      show (Polynomial.X ^ M * A).eval x = (B.reflect M).eval x
      rw [eval_mul, eval_pow, eval_X, h x hx]
      simp only [eval, inv_pow] at h2 ⊢
      rw [← h2, mul_comm, inv_mul_cancel_right₀ (pow_ne_zero _ hx)]
    have hc := congrArg (Polynomial.coeff · (A.natDegree + M)) heq
    simp only [coeff_X_pow_mul, coeff_reflect] at hc
    rw [revAt_eq_self_of_lt (by omega), coeff_eq_zero_of_natDegree_lt (p := B) (by omega)] at hc
    exact hne (by rw [leadingCoeff_eq_zero.1 hc, natDegree_zero])
  rw [eq_C_of_natDegree_eq_zero hA]
  simp only [eval_C, coeff_C_zero, true_and]
  have hB : B = C (A.coeff 0) := by
    refine eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono
      fun y (hy : y ≠ 0) => ?_)
    show B.eval y = (C (A.coeff 0)).eval y
    rw [← inv_inv y, ← h _ (inv_ne_zero hy), eq_C_of_natDegree_eq_zero hA]
    simp
  rw [hB, eval_C]

/-- The transition between the charts. -/
theorem chartPoint_zero_eq (w : (configurationSpace n 2).Point) {x : ℂ}
    (hs : chartScalar j 1 (chartPoint j 0 w x) ≠ 0) :
    chartPoint j 0 w x =
      middleBorel (chartElement 1 _ (chartPoint_mem_fibreAmbient 0 w x) hs) •
        chartPoint j 1 w x⁻¹ := by
  have hr : chartRatio j 1 (chartPoint j 0 w x) = x⁻¹ := by
    show chartScalar j (Fin.rev 1) _ / chartScalar j 1 _ = _
    rw [show (Fin.rev 1 : Fin 2) = 0 from rfl, (chartScalar_chartPoint 0 w x).1,
      show chartScalar j 1 (chartPoint j 0 w x) = x from (chartScalar_chartPoint 0 w x).2, one_div]
  have h := eq_smul_chartPoint (chartPoint_mem_fibreAmbient 0 w x) hs
  rwa [proj13_chartPoint, hr] at h

/-- The slice through a point of a stable subset lies in it. -/
theorem chartPoint_mem_of_mem (hF : F ≤ fibreAmbient j) {e : Fin 2}
    {z : (configurationSpace n 3).Point} (hz : z ∈ F) (hs : chartScalar j e z ≠ 0) :
    chartPoint j e ((proj13 n).toMorphism.toFun z) (chartRatio j e z) ∈ F := by
  have h := F.smul_mem (middleBorel (chartElement e z (hF hz) hs))⁻¹ hz
  rwa [show (middleBorel (chartElement e z (hF hz) hs))⁻¹ • z = _ from
    inv_smul_eq_iff.2 (eq_smul_chartPoint (hF hz) hs)] at h

/-- A semi-invariant function on the overlap of the charts changes by the power of the coordinate
given by the degree of the twist. -/
theorem apply_chartPoint_zero (c : Fin n → ℤ) {G : (configurationSpace n 3).Point → ℂ}
    (hsemi : ∀ b, ∀ z ∈ F, G (middleBorel b • z) = (borelCharacter c b : ℂ) * G z)
    (w : (configurationSpace n 2).Point) {x : ℂ} (hx : x ≠ 0) (hmem : chartPoint j 0 w x ∈ F) :
    G (chartPoint j 0 w x) = x ^ twistDegree j c * G (chartPoint j 1 w x⁻¹) := by
  have hs : chartScalar j 1 (chartPoint j 0 w x) ≠ 0 := by
    rwa [show chartScalar j 1 (chartPoint j 0 w x) = x from (chartScalar_chartPoint 0 w x).2]
  have heq := chartPoint_zero_eq w hs
  set b := chartElement 1 _ (chartPoint_mem_fibreAmbient 0 w x) hs with hb
  have hmem₁ : chartPoint j 1 w x⁻¹ ∈ F := by
    have := F.smul_mem (middleBorel b)⁻¹ hmem
    rwa [show (middleBorel b)⁻¹ • chartPoint j 0 w x = _ from inv_smul_eq_iff.2 heq] at this
  conv_lhs => rw [heq, hsemi b _ hmem₁]
  congr 1
  rw [borelCharacter_apply]
  show ∏ k, (chartFrame j 1 (chartPoint j 0 w x)).val k k ^ c k = _
  have hne := (leftStrand_lt_rightStrand j).ne
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (rightStrand j)),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hne, Finset.mem_univ (leftStrand j)⟩)]
  simp only [chartFrame_chartPoint_apply_self w hx, if_pos, if_neg hne]
  rw [Finset.prod_eq_one fun k hk => ?_, mul_one, _root_.inv_zpow, twistDegree, zpow_sub₀ hx,
    div_eq_mul_inv]
  rw [Finset.mem_erase, Finset.mem_erase] at hk
  rw [if_neg hk.2.1, if_neg hk.1, _root_.one_zpow]

variable (hF : F ≤ fibreAmbient j)

include hF in
/-- A polynomial that vanishes on `F` in a chart is a combination of functions cutting out `F`. -/
theorem exists_evalChart_eq_sum {ι : Type*} [Fintype ι]
    {g : ι → (configurationSpace n 3).Point → ℂ}
    (hgen : ∀ G ∈ (configurationSpace n 3).leftInvariants, (∀ z ∈ F, G z = 0) →
      ∃ co : ι → (configurationSpace n 3).leftInvariants,
        ∀ z ∈ fibreAmbient j, G z = ∑ i, (co i).1 z * g i z)
    {Ψ : (configurationSpace n 2).leftInvariants[X]}
    (hΨ : ∀ w x, chartPoint j 0 w x ∈ F → evalChart Ψ w x = 0) :
    ∃ Q : ι → (configurationSpace n 2).leftInvariants[X], ∀ w x,
      evalChart Ψ w x = ∑ i, evalChart (Q i) w x * g i (chartPoint j 0 w x) := by
  set D := Ψ.natDegree + 1
  let G : (configurationSpace n 3).leftInvariants := ∑ d ∈ Finset.range D,
    ⟨fun z => (Ψ.coeff d).1 ((proj13 n).toMorphism.toFun z),
      (proj13 n).toMorphism.comp_mem_leftInvariants (Ψ.coeff d).2⟩ *
      ⟨_, chartScalar_mem j 1⟩ ^ d * ⟨_, chartScalar_mem j 0⟩ ^ (D - d)
  have hG : ∀ z, G.1 z = ∑ d ∈ Finset.range D, (Ψ.coeff d).1 ((proj13 n).toMorphism.toFun z) *
      chartScalar j 1 z ^ d * chartScalar j 0 z ^ (D - d) := fun z => by
    simp only [G, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    rfl
  obtain ⟨co, hco⟩ := hgen G.1 G.2 fun z hz => by
    rw [hG]
    by_cases hb : chartScalar j 0 z = 0
    · refine Finset.sum_eq_zero fun d hd => ?_
      rw [hb, zero_pow (by have := Finset.mem_range.1 hd; omega), mul_zero]
    · have h := hΨ _ _ (chartPoint_mem_of_mem hF hz hb)
      rw [evalChart_eq_sum_range Ψ (Nat.lt_succ_self _)] at h
      rw [← mul_zero (chartScalar j 0 z ^ D), ← h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      show _ = _ * (_ * (chartScalar j (Fin.rev 0) z / chartScalar j 0 z) ^ d)
      rw [show D = d + (D - d) by have := Finset.mem_range.1 hd; omega, pow_add, div_pow,
        add_tsub_cancel_left]
      field_simp
      rfl
  choose Q hQ using fun i => exists_evalChart_eq (j := j) 0 (co i).2
  refine ⟨Q, fun w x => ?_⟩
  simp only [← hQ]
  rw [← hco _ (chartPoint_mem_fibreAmbient 0 w x), hG,
    evalChart_eq_sum_range Ψ (Nat.lt_succ_self _)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [proj13_chartPoint, (chartScalar_chartPoint 0 w x).1, one_pow, mul_one,
    show chartScalar j 1 (chartPoint j 0 w x) = x from (chartScalar_chartPoint 0 w x).2]

variable {ι : Type*} [Fintype ι] {g : ι → (configurationSpace n 3).Point → ℂ}
  {α β : ι → (configurationSpace n 2).leftInvariants}

include hF in
/-- Functions on the two charts that agree on the overlap in `F` differ on the first chart from a
function on `𝒳_2` by a combination of the functions cutting out `F`. -/
theorem exists_evalChart_eq_add_sum
    (hgen : ∀ G ∈ (configurationSpace n 3).leftInvariants, (∀ z ∈ F, G z = 0) →
      ∃ co : ι → (configurationSpace n 3).leftInvariants,
        ∀ z ∈ fibreAmbient j, G z = ∑ i, (co i).1 z * g i z)
    (hlin : ∀ i w x, g i (chartPoint j 0 w x) = (α i).1 w + x * (β i).1 w)
    (hlin₁ : ∀ i w y, chartPoint j 1 w y ∈ F → (β i).1 w + y * (α i).1 w = 0)
    {Φ Φ₁ : (configurationSpace n 2).leftInvariants[X]}
    (hΦ : ∀ w x, x ≠ 0 → chartPoint j 0 w x ∈ F → evalChart Φ w x = evalChart Φ₁ w x⁻¹) :
    ∃ a : (configurationSpace n 2).leftInvariants,
      ∃ Q : ι → (configurationSpace n 2).leftInvariants[X],
        (∀ w x, evalChart Φ w x = a.1 w + ∑ i, evalChart (Q i) w x * g i (chartPoint j 0 w x)) ∧
        ∀ w y, chartPoint j 1 w y ∈ F → evalChart Φ₁ w y = a.1 w := by
  set N := Φ₁.natDegree
  obtain ⟨Q, hQ⟩ := exists_evalChart_eq_sum hF hgen
    (Ψ := X * (X ^ N * Φ - Φ₁.reflect N)) fun w x hmem => by
    rw [evalChart, eval₂_mul, eval₂_X]
    rcases eq_or_ne x 0 with rfl | hx
    · rw [zero_mul]
    · let _ := invertibleOfNonzero (inv_ne_zero hx)
      have h2 := eval₂_reflect_mul_pow (evalCoeff w) x⁻¹ N Φ₁ le_rfl
      rw [invOf_eq_inv, inv_inv, inv_pow] at h2
      have h3 : Φ.eval₂ (evalCoeff w) x = Φ₁.eval₂ (evalCoeff w) x⁻¹ := hΦ w x hx hmem
      rw [eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, h3, ← h2]
      field_simp
      ring
  -- the part of the combination polynomial in `x`, and the part polynomial in `x⁻¹`
  let r : ι → (configurationSpace n 2).leftInvariants[X] := fun i => Q i %ₘ X ^ (N + 1)
  have hr : ∀ i, (r i).natDegree ≤ N := fun i => by
    have h := natDegree_modByMonic_lt (Q i)
      (monic_X_pow (R := (configurationSpace n 2).leftInvariants) (N + 1))
    by_cases hone : (X ^ (N + 1) : (configurationSpace n 2).leftInvariants[X]) = 1
    · simp [r, hone]
    · exact Nat.le_of_lt_succ ((h hone).trans_le (natDegree_X_pow_le _))
  let q : ι → (configurationSpace n 2).leftInvariants[X] := fun i => Q i /ₘ X ^ (N + 1)
  set A := Φ - ∑ i, q i * (C (α i) + X * C (β i))
  set B := Φ₁ + ∑ i, (r i).reflect N * (C (β i) + X * C (α i))
  have hC : ∀ w x (s t : (configurationSpace n 2).leftInvariants),
      (C s + X * C t).eval₂ (evalCoeff w) x = s.1 w + x * t.1 w := fun w x s t => by
    simp only [eval₂_add, eval₂_mul, eval₂_X, eval₂_C]
    rfl
  have hAB : ∀ w x, x ≠ 0 → evalChart A w x = evalChart B w x⁻¹ := fun w x hx => by
    let _ := invertibleOfNonzero hx
    let _ := invertibleOfNonzero (inv_ne_zero hx)
    have h1 : (Φ₁.reflect N).eval₂ (evalCoeff w) x =
        x ^ N * Φ₁.eval₂ (evalCoeff w) x⁻¹ := by
      have h := eval₂_reflect_mul_pow (evalCoeff w) x⁻¹ N Φ₁ le_rfl
      rw [invOf_eq_inv, inv_inv, inv_pow] at h
      rw [← h, mul_comm (x ^ N), inv_mul_cancel_right₀ (pow_ne_zero _ hx)]
    have h2 : ∀ i, (Q i).eval₂ (evalCoeff w) x =
        x ^ N * ((r i).reflect N).eval₂ (evalCoeff w) x⁻¹ +
          x ^ (N + 1) * (q i).eval₂ (evalCoeff w) x := fun i => by
      have h := eval₂_reflect_mul_pow (evalCoeff w) x N (r i) (hr i)
      rw [invOf_eq_inv] at h
      rw [mul_comm (x ^ N), h]
      conv_lhs => rw [← modByMonic_add_div (Q i) (X ^ (N + 1))]
      rw [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X]
    have hQwx := hQ w x
    simp only [evalChart, eval₂_mul, eval₂_sub, eval₂_pow, eval₂_X] at hQwx
    rw [h1] at hQwx
    simp only [evalChart, A, B, eval₂_sub, eval₂_add, eval₂_finsetSum]
    simp only [eval₂_mul, hC w]
    have hsum : ∑ i, (Q i).eval₂ (evalCoeff w) x * g i (chartPoint j 0 w x) =
        x ^ (N + 1) * ∑ i, ((r i).reflect N).eval₂ (evalCoeff w) x⁻¹ *
          ((β i).1 w + x⁻¹ * (α i).1 w) +
        x ^ (N + 1) * ∑ i, (q i).eval₂ (evalCoeff w) x * ((α i).1 w + x * (β i).1 w) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, h2, hlin]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
      ring
    rw [hsum] at hQwx
    refine mul_left_cancel₀ (pow_ne_zero (N + 1) hx) ?_
    linear_combination hQwx
  have hconst : ∀ w x, evalChart A w x = (A.coeff 0).1 w ∧
      evalChart B w x = (A.coeff 0).1 w := fun w x => by
    have h := eval_eq_coeff_zero_of_eval_inv (A := A.map (evalCoeff w))
      (B := B.map (evalCoeff w)) (fun y hy => by
        rw [← evalChart_eq_eval_map, ← evalChart_eq_eval_map]
        exact hAB w y hy) x
    rwa [← evalChart_eq_eval_map, ← evalChart_eq_eval_map, coeff_map] at h
  refine ⟨A.coeff 0, q, fun w x => ?_, fun w y hmem => ?_⟩
  · rw [← (hconst w x).1]
    simp only [evalChart, A, eval₂_sub, eval₂_finsetSum, eval₂_mul, hC, hlin, sub_add_cancel]
  · rw [← (hconst w y).2]
    simp only [evalChart, B, eval₂_add, eval₂_finsetSum, eval₂_mul, hC, left_eq_add]
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (hlin₁ i w y hmem)

include hF in
/-- **Semi-invariant functions of degree zero on the fibre come from `𝒳_2`.** -/
theorem exists_eq_comp_proj13 (c : Fin n → ℤ) (hc : twistDegree j c = 0)
    (hgen : ∀ G ∈ (configurationSpace n 3).leftInvariants, (∀ z ∈ F, G z = 0) →
      ∃ co : ι → (configurationSpace n 3).leftInvariants,
        ∀ z ∈ fibreAmbient j, G z = ∑ i, (co i).1 z * g i z)
    (hzero : ∀ i, ∀ z ∈ F, g i z = 0)
    (hlin : ∀ i w x, g i (chartPoint j 0 w x) = (α i).1 w + x * (β i).1 w)
    (hlin₁ : ∀ i w y, chartPoint j 1 w y ∈ F → (β i).1 w + y * (α i).1 w = 0)
    {G : (configurationSpace n 3).Point → ℂ} (hG : G ∈ (configurationSpace n 3).leftInvariants)
    (hsemi : ∀ b, ∀ z ∈ F, G (middleBorel b • z) = (borelCharacter c b : ℂ) * G z) :
    ∃ a ∈ (configurationSpace n 2).leftInvariants, ∀ e z (hz : z ∈ F) (hs : chartScalar j e z ≠ 0),
      G z = (borelCharacter c (chartElement e z (hF hz) hs) : ℂ) *
        a ((proj13 n).toMorphism.toFun z) := by
  obtain ⟨Φ₀, hΦ₀⟩ := exists_evalChart_eq (j := j) 0 hG
  obtain ⟨Φ₁, hΦ₁⟩ := exists_evalChart_eq (j := j) 1 hG
  obtain ⟨a, Q, hQ, ha⟩ := exists_evalChart_eq_add_sum hF hgen hlin hlin₁ (Φ := Φ₀) (Φ₁ := Φ₁)
    fun w x hx hmem => by
      rw [← hΦ₀, ← hΦ₁, apply_chartPoint_zero c hsemi w hx hmem, hc, zpow_zero, one_mul]
  refine ⟨a.1, a.2, fun e z hz hs => ?_⟩
  have hpt := chartPoint_mem_of_mem hF hz hs
  conv_lhs => rw [eq_smul_chartPoint (hF hz) hs, hsemi _ _ hpt]
  congr 1
  rcases Fin.exists_fin_two.1 ⟨e, rfl⟩ with rfl | rfl
  · rw [hΦ₀, hQ, Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (hzero i _ hpt), add_zero]
  · rw [hΦ₁, ha _ _ hpt]

include hF in
/-- **Semi-invariant functions of degree `-1` on the fibre are combinations of sections.** -/
theorem exists_eq_sections (c : Fin n → ℤ) (hc : twistDegree j c = -1)
    (hgen : ∀ G ∈ (configurationSpace n 3).leftInvariants, (∀ z ∈ F, G z = 0) →
      ∃ co : ι → (configurationSpace n 3).leftInvariants,
        ∀ z ∈ fibreAmbient j, G z = ∑ i, (co i).1 z * g i z)
    (hzero : ∀ i, ∀ z ∈ F, g i z = 0)
    (hlin : ∀ i w x, g i (chartPoint j 0 w x) = (α i).1 w + x * (β i).1 w)
    (hlin₁ : ∀ i w y, chartPoint j 1 w y ∈ F → (β i).1 w + y * (α i).1 w = 0)
    {G : (configurationSpace n 3).Point → ℂ} (hG : G ∈ (configurationSpace n 3).leftInvariants)
    (hsemi : ∀ b, ∀ z ∈ F, G (middleBorel b • z) = (borelCharacter c b : ℂ) * G z) :
    ∃ q : ι → (configurationSpace n 2).leftInvariants,
      ∀ e z (hz : z ∈ F) (hs : chartScalar j e z ≠ 0),
        G z = (borelCharacter c (chartElement e z (hF hz) hs) : ℂ) *
          ∑ i, (q i).1 ((proj13 n).toMorphism.toFun z) *
            ![(β i).1 ((proj13 n).toMorphism.toFun z),
              -(α i).1 ((proj13 n).toMorphism.toFun z)] e := by
  obtain ⟨Φ₀, hΦ₀⟩ := exists_evalChart_eq (j := j) 0 hG
  obtain ⟨Φ₁, hΦ₁⟩ := exists_evalChart_eq (j := j) 1 hG
  obtain ⟨a, Q, hQ, ha⟩ := exists_evalChart_eq_add_sum hF hgen hlin hlin₁ (Φ := X * Φ₀) (Φ₁ := Φ₁)
    fun w x hx hmem => by
      rw [evalChart, eval₂_mul, eval₂_X, ← evalChart, ← hΦ₀, ← hΦ₁,
        apply_chartPoint_zero c hsemi w hx hmem, hc, _root_.zpow_neg_one, mul_inv_cancel_left₀ hx]
  simp only [evalChart, eval₂_mul, eval₂_X, hlin] at hQ
  -- the constant is read off at `x = 0`
  have ha₀ : ∀ w, a.1 w = -∑ i, ((Q i).coeff 0).1 w * (α i).1 w := fun w => by
    have h := hQ w 0
    simp only [zero_mul, add_zero, eval₂_at_zero] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  refine ⟨fun i => (Q i).coeff 0, fun e z hz hs => ?_⟩
  have hpt := chartPoint_mem_of_mem hF hz hs
  set w := (proj13 n).toMorphism.toFun z
  set x := chartRatio j e z
  conv_lhs => rw [eq_smul_chartPoint (hF hz) hs, hsemi _ _ hpt]
  congr 1
  rcases Fin.exists_fin_two.1 ⟨e, rfl⟩ with rfl | rfl
  · -- on the first chart the identity is divided by `x`
    have hdiv : Φ₀.map (evalCoeff w) = ∑ i, ((Q i).divX.map (evalCoeff w) * C ((α i).1 w) +
        (Q i).map (evalCoeff w) * C ((β i).1 w)) := by
      refine eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono
        fun x (hx : x ≠ 0) => ?_)
      refine mul_left_cancel₀ hx ?_
      rw [eval_map, hQ, ha₀, neg_add_eq_sub, ← Finset.sum_sub_distrib, eval_finsetSum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hd : (Q i).eval₂ (evalCoeff w) x =
          x * (Q i).divX.eval₂ (evalCoeff w) x + ((Q i).coeff 0).1 w := by
        conv_lhs => rw [← X_mul_divX_add (Q i)]
        rw [eval₂_add, eval₂_mul, eval₂_X, eval₂_C]
        rfl
      simp only [eval_add, eval_mul, eval_map, eval_C, hd]
      ring
    rw [hΦ₀, evalChart_eq_eval_map, hdiv, eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hd : (Q i).eval₂ (evalCoeff w) x =
        x * (Q i).divX.eval₂ (evalCoeff w) x + ((Q i).coeff 0).1 w := by
      conv_lhs => rw [← X_mul_divX_add (Q i)]
      rw [eval₂_add, eval₂_mul, eval₂_X, eval₂_C]
      rfl
    have h := hzero i _ hpt
    rw [hlin] at h
    simp only [eval_add, eval_mul, eval_map, eval_C, hd, Matrix.cons_val_zero]
    linear_combination (Q i).divX.eval₂ (evalCoeff w) x * h
  · rw [hΦ₁, ha _ _ hpt, ha₀, ← Finset.sum_neg_distrib]
    simp [mul_comm]

end OblomkovRozansky
