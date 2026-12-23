/-
Definitions and first lemmas: local degree and the Jacobian determinant.
-/
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Topology.Instances.Matrix

/-!
# Local degree and the Jacobian determinant: definitions and first lemmas

## Main definitions

* `Matrix.IsJoinedOne A`: the matrix `A` is joined to `1` by a path of invertible matrices.

## Main results

* `Matrix.isJoinedOne_of_det_pos`: every real matrix of positive determinant is joined to `1`.
* `ContinuousLinearMap.exists_path_of_det_pos`: the same for continuous linear maps of a
  finite-dimensional real normed space.
-/

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix `A` is the start of a continuous path of invertible real matrices, parametrised
by the real line, which passes through the identity matrix at time `1`. -/
def IsJoinedOne (A : Matrix n n ℝ) : Prop :=
  ∃ γ : ℝ → Matrix n n ℝ, Continuous γ ∧ γ 0 = A ∧ γ 1 = 1 ∧ ∀ t, (γ t).det ≠ 0

theorem isJoinedOne_one : IsJoinedOne (1 : Matrix n n ℝ) :=
  ⟨fun _ => 1, continuous_const, rfl, rfl, fun _ => by simp⟩

theorem IsJoinedOne.mul {A B : Matrix n n ℝ} (hA : IsJoinedOne A) (hB : IsJoinedOne B) :
    IsJoinedOne (A * B) := by
  obtain ⟨γ, hγ, h0, h1, hd⟩ := hA
  obtain ⟨δ, hδ, k0, k1, kd⟩ := hB
  refine ⟨fun t => γ t * δ t, hγ.matrix_mul hδ, by simp only [h0, k0],
    by simp only [h1, k1, mul_one], fun t => ?_⟩
  rw [det_mul]
  exact mul_ne_zero (hd t) (kd t)

/-- Conjugation by an involution preserves the matrices joined to the identity. -/
theorem IsJoinedOne.conj {A R : Matrix n n ℝ} (hA : IsJoinedOne A) (hR : R * R = 1) :
    IsJoinedOne (R * A * R) := by
  obtain ⟨γ, hγ, h0, h1, hd⟩ := hA
  have hdR : R.det ≠ 0 := by
    intro h
    have := congrArg det hR
    rw [det_mul, h, det_one, mul_zero] at this
    exact zero_ne_one this
  refine ⟨fun t => R * γ t * R, (continuous_const.matrix_mul hγ).matrix_mul continuous_const,
    by simp only [h0], by simp only [h1, mul_one, hR], fun t => ?_⟩
  rw [det_mul, det_mul]
  exact mul_ne_zero (mul_ne_zero hdR (hd t)) hdR

theorem isJoinedOne_transvection {i j : n} (hij : i ≠ j) (c : ℝ) :
    IsJoinedOne (transvection i j c) := by
  refine ⟨fun t => transvection i j ((1 - t) * c), ?_, by simp, by simp, fun t => ?_⟩
  · unfold transvection
    refine continuous_const.add (continuous_matrix fun a b => ?_)
    simp only [single_apply]
    split_ifs
    · fun_prop
    · exact continuous_const
  · rw [det_transvection_of_ne _ _ hij]
    exact one_ne_zero

theorem isJoinedOne_diagonal_update {i : n} {d : ℝ} (hd : 0 < d) :
    IsJoinedOne (diagonal (Function.update (1 : n → ℝ) i d)) := by
  refine ⟨fun t => diagonal (Function.update (1 : n → ℝ) i (Real.exp ((1 - t) * Real.log d))),
    ?_, ?_, ?_, fun t => ?_⟩
  · refine Continuous.matrix_diagonal (continuous_pi fun k => ?_)
    by_cases hk : k = i
    · subst hk
      simp only [Function.update_self]
      fun_prop
    · simp only [Function.update_of_ne hk]
      exact continuous_const
  · simp [Real.exp_log hd]
  · simp
  · rw [det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i)]
    simp [Real.exp_ne_zero]

/-- An identity in a ring: if `a * a = 0`, `b * b = 0`, `a * b * a = a` and `b * a * b = b`,
then the square of `(1 - a) * (1 + b) * (1 - a)` is `1 - 2 * (a * b) - 2 * (b * a)`. -/
theorem sq_one_sub_mul_one_add_mul_one_sub {R : Type*} [Ring R] (a b : R) (haa : a * a = 0)
    (hbb : b * b = 0) (haba : a * b * a = a) (hbab : b * a * b = b) :
    (1 - a) * (1 + b) * (1 - a) * ((1 - a) * (1 + b) * (1 - a)) =
      1 - 2 * (a * b) - 2 * (b * a) := by
  have hW : (1 - a) * (1 + b) * (1 - a) = 1 + b - a - a * b - b * a := by
    have e : (1 - a) * (1 + b) * (1 - a) =
        1 + b - a - a * b - a - b * a + a * a + a * b * a := by noncomm_ring
    rw [e, haa, haba]
    abel
  rw [hW]
  have h1 : b * (1 + b - a - a * b - b * a) = -(b * a) := by
    have e : b * (1 + b - a - a * b - b * a) = b + b * b - b * a - b * a * b - b * b * a := by
      noncomm_ring
    rw [e, hbb, hbab]
    simp
  have h2 : a * (1 + b - a - a * b - b * a) = a * b := by
    have e : a * (1 + b - a - a * b - b * a) = a + a * b - a * a - a * a * b - a * b * a := by
      noncomm_ring
    rw [e, haa, haba]
    simp
  have h3 : a * b * (1 + b - a - a * b - b * a) = -a := by
    have e : a * b * (1 + b - a - a * b - b * a) =
        a * b + a * (b * b) - a * b * a - a * (b * a * b) - a * (b * b) * a := by noncomm_ring
    rw [e, hbb, hbab, haba]
    simp
  have h4 : b * a * (1 + b - a - a * b - b * a) = b := by
    have e : b * a * (1 + b - a - a * b - b * a) =
        b * a + b * a * b - b * (a * a) - b * (a * a) * b - b * (a * b * a) := by noncomm_ring
    rw [e, hbab, haa, haba]
    simp
  have e : (1 + b - a - a * b - b * a) * (1 + b - a - a * b - b * a) =
      (1 + b - a - a * b - b * a) + b * (1 + b - a - a * b - b * a) -
        a * (1 + b - a - a * b - b * a) - a * b * (1 + b - a - a * b - b * a) -
        b * a * (1 + b - a - a * b - b * a) := by noncomm_ring
  rw [e, h1, h2, h3, h4]
  noncomm_ring

/-- The sign change of one coordinate, written with a matrix unit. -/
theorem diagonal_update_neg_one (i : n) :
    diagonal (Function.update (1 : n → ℝ) i (-1)) = 1 - 2 * single i i (1 : ℝ) := by
  rw [two_mul]
  ext x y
  by_cases hxy : x = y
  · subst hxy
    by_cases hxi : x = i
    · subst hxi
      simp
    · simp [Function.update_of_ne hxi, Ne.symm hxi]
  · have hn : ¬(i = x ∧ i = y) := fun h => hxy (h.1.symm.trans h.2)
    simp [diagonal_apply_ne _ hxy, one_apply_ne hxy, hn]

/-- The product of the sign changes of two distinct coordinates is a product of six
transvections, so it is joined to the identity. -/
theorem isJoinedOne_diagonal_update_mul_diagonal_update {i j : n} (hij : i ≠ j) :
    IsJoinedOne (diagonal (Function.update (1 : n → ℝ) i (-1)) *
      diagonal (Function.update (1 : n → ℝ) j (-1))) := by
  have hW : IsJoinedOne
      (transvection i j (-1 : ℝ) * transvection j i 1 * transvection i j (-1)) :=
    ((isJoinedOne_transvection hij _).mul (isJoinedOne_transvection hij.symm _)).mul
      (isJoinedOne_transvection hij _)
  have key : transvection i j (-1 : ℝ) * transvection j i 1 * transvection i j (-1) *
      (transvection i j (-1 : ℝ) * transvection j i 1 * transvection i j (-1)) =
      diagonal (Function.update (1 : n → ℝ) i (-1)) *
        diagonal (Function.update (1 : n → ℝ) j (-1)) := by
    have ta : transvection i j (-1 : ℝ) = 1 - single i j (1 : ℝ) := by
      rw [sub_eq_add_neg, single_neg]
      rfl
    have tb : transvection j i (1 : ℝ) = 1 + single j i (1 : ℝ) := rfl
    have hPQ : single i i (1 : ℝ) * single j j (1 : ℝ) = 0 :=
      single_mul_single_of_ne _ _ _ _ hij _
    rw [ta, tb, sq_one_sub_mul_one_add_mul_one_sub (single i j (1 : ℝ)) (single j i (1 : ℝ))
      (by rw [single_mul_single_of_ne _ _ _ _ hij.symm])
      (by rw [single_mul_single_of_ne _ _ _ _ hij])
      (by rw [single_mul_single_same, single_mul_single_same, mul_one, mul_one])
      (by rw [single_mul_single_same, single_mul_single_same, mul_one, mul_one]),
      single_mul_single_same, single_mul_single_same, mul_one, diagonal_update_neg_one,
      diagonal_update_neg_one]
    have e : (1 - 2 * single i i (1 : ℝ)) * (1 - 2 * single j j (1 : ℝ)) =
        1 - 2 * single i i (1 : ℝ) - 2 * single j j (1 : ℝ) +
          2 * (2 * (single i i (1 : ℝ) * single j j (1 : ℝ))) := by noncomm_ring
    rw [e, hPQ]
    simp
  rw [← key]
  exact hW.mul hW

/-- Every real square matrix of positive determinant is joined to the identity matrix by a
continuous path of invertible matrices. -/
theorem isJoinedOne_of_det_pos {M : Matrix n n ℝ} (hM : 0 < M.det) : IsJoinedOne M := by
  classical
  -- the sign change of the coordinate `i`
  let refl : n → Matrix n n ℝ := fun i => diagonal (Function.update (1 : n → ℝ) i (-1))
  have hrefl : ∀ i, refl i * refl i = 1 := by
    intro i
    show diagonal _ * diagonal _ = 1
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext k
    by_cases hk : k = i
    · subst hk
      simp
    · simp [Function.update_of_ne hk]
  have hdet : ∀ i, (refl i).det = -1 := by
    intro i
    show (diagonal _).det = -1
    rw [det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i)]
    simp
  have hpair : ∀ i j, IsJoinedOne (refl i * refl j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [hrefl]
      exact isJoinedOne_one
    · exact isJoinedOne_diagonal_update_mul_diagonal_update hij
  -- the property: positive determinant and joined to `1`, or negative determinant and joined
  -- to `1` after any sign change
  let Q : Matrix n n ℝ → Prop := fun N =>
    (0 < N.det → IsJoinedOne N) ∧ (N.det < 0 → ∀ i, IsJoinedOne (N * refl i))
  have hQmul : ∀ A B : Matrix n n ℝ, A.det ≠ 0 → B.det ≠ 0 → Q A → Q B → Q (A * B) := by
    intro A B hA hB QA QB
    rcases lt_or_gt_of_ne hA with hA' | hA' <;> rcases lt_or_gt_of_ne hB with hB' | hB'
    · refine ⟨fun _ => ?_, fun h => absurd h (by
        rw [det_mul]
        exact not_lt.2 (mul_nonneg_of_nonpos_of_nonpos hA'.le hB'.le))⟩
      have hne : Nonempty n := by
        by_contra hn
        rw [not_nonempty_iff] at hn
        rw [det_isEmpty] at hA'
        exact absurd hA' (by norm_num)
      obtain ⟨i⟩ := hne
      have e : A * B = A * refl i * (refl i * (B * refl i) * refl i) := by
        calc A * B = A * (refl i * refl i) * B * (refl i * refl i) := by
              rw [hrefl, mul_one, mul_one]
          _ = A * refl i * (refl i * (B * refl i) * refl i) := by
              simp only [Matrix.mul_assoc]
      rw [e]
      exact (QA.2 hA' i).mul ((QB.2 hB' i).conj (hrefl i))
    · refine ⟨fun h => absurd h (by
        rw [det_mul]
        exact not_lt.2 (mul_nonpos_of_nonpos_of_nonneg hA'.le hB'.le)), fun _ i => ?_⟩
      have e : A * B * refl i = A * refl i * (refl i * B * refl i) := by
        calc A * B * refl i = A * (refl i * refl i) * B * refl i := by rw [hrefl, mul_one]
          _ = A * refl i * (refl i * B * refl i) := by simp only [Matrix.mul_assoc]
      rw [e]
      exact (QA.2 hA' i).mul ((QB.1 hB').conj (hrefl i))
    · refine ⟨fun h => absurd h (by
        rw [det_mul]
        exact not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hA'.le hB'.le)), fun _ i => ?_⟩
      rw [Matrix.mul_assoc]
      exact (QA.1 hA').mul (QB.2 hB' i)
    · exact ⟨fun _ => (QA.1 hA').mul (QB.1 hB'), fun h => absurd h (by
        rw [det_mul]
        exact not_lt.2 (mul_nonneg hA'.le hB'.le))⟩
  -- a diagonal matrix with a single entry different from `1`
  have hQone : ∀ (i : n) (d : ℝ), d ≠ 0 → Q (diagonal (Function.update (1 : n → ℝ) i d)) := by
    intro i d hd
    have hdd : (diagonal (Function.update (1 : n → ℝ) i d)).det = d := by
      rw [det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i)]
      simp
    rw [show Q (diagonal (Function.update (1 : n → ℝ) i d)) =
      ((0 < (diagonal (Function.update (1 : n → ℝ) i d)).det → IsJoinedOne _) ∧
        ((diagonal (Function.update (1 : n → ℝ) i d)).det < 0 → ∀ j, IsJoinedOne (_ * refl j)))
      from rfl, hdd]
    refine ⟨fun h => isJoinedOne_diagonal_update h, fun h j => ?_⟩
    have e : diagonal (Function.update (1 : n → ℝ) i d) =
        diagonal (Function.update (1 : n → ℝ) i (-d)) * refl i := by
      show _ = diagonal _ * diagonal _
      rw [diagonal_mul_diagonal]
      congr 1
      funext k
      by_cases hk : k = i
      · subst hk
        simp
      · simp [Function.update_of_ne hk]
    rw [e, Matrix.mul_assoc]
    exact (isJoinedOne_diagonal_update (by linarith)).mul (hpair i j)
  have hQ1 : Q (1 : Matrix n n ℝ) :=
    ⟨fun _ => isJoinedOne_one, fun h => absurd h (by rw [det_one]; norm_num)⟩
  -- every invertible diagonal matrix
  have hQdiag : ∀ D : n → ℝ, (∀ i, D i ≠ 0) → Q (diagonal D) := by
    intro D hD
    have step : ∀ s : Finset n, Q (diagonal fun k => if k ∈ s then D k else 1) ∧
        (diagonal fun k => if k ∈ s then D k else 1).det ≠ 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have e : (diagonal fun k : n => if k ∈ (∅ : Finset n) then D k else 1) = 1 := by
          rw [← diagonal_one]
          congr 1
        rw [e]
        exact ⟨hQ1, by simp⟩
      | insert a s ha ih =>
        have e : (diagonal fun k : n => if k ∈ insert a s then D k else 1) =
            diagonal (Function.update (1 : n → ℝ) a (D a)) *
              diagonal fun k => if k ∈ s then D k else 1 := by
          rw [diagonal_mul_diagonal]
          congr 1
          funext k
          by_cases hk : k = a
          · subst hk
            simp [ha]
          · simp [hk]
        have hda : (diagonal (Function.update (1 : n → ℝ) a (D a))).det ≠ 0 := by
          rw [det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ a)]
          simpa using hD a
        rw [e]
        exact ⟨hQmul _ _ hda ih.2 (hQone a (D a) (hD a)) ih.1, by
          rw [det_mul]
          exact mul_ne_zero hda ih.2⟩
    have e : (diagonal fun k : n => if k ∈ (Finset.univ : Finset n) then D k else 1) =
        diagonal D := by
      congr 1
      funext k
      simp
    rw [← e]
    exact (step Finset.univ).1
  refine diagonal_transvection_induction (fun N => IsJoinedOne N) M (fun D hD => ?_)
    (fun t => ?_) fun A B hA hB => hA.mul hB
  · have hpos : 0 < (diagonal D).det := by rw [hD]; exact hM
    refine (hQdiag D fun i hi => ?_).1 hpos
    rw [det_diagonal, Finset.prod_eq_zero (Finset.mem_univ i) hi] at hpos
    exact lt_irrefl _ hpos
  · obtain ⟨i, j, hij, c⟩ := t
    exact isJoinedOne_transvection hij c

end Matrix

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A continuous linear map of positive determinant of a finite-dimensional real normed space
is joined to the identity by a continuous path of invertible continuous linear maps. -/
theorem exists_path_of_det_pos (L : E →L[ℝ] E) (hL : 0 < L.det) :
    ∃ γ : ℝ → E →L[ℝ] E, Continuous γ ∧ γ 0 = L ∧ γ 1 = ContinuousLinearMap.id ℝ E ∧
      ∀ t, (γ t).det ≠ 0 := by
  classical
  let b := Module.finBasis ℝ E
  have hdet : (LinearMap.toMatrix b b (L : E →ₗ[ℝ] E)).det = L.det := LinearMap.det_toMatrix b _
  obtain ⟨γ, hγ, h0, h1, hd⟩ := Matrix.isJoinedOne_of_det_pos (hdet.symm ▸ hL)
  let Ψ : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ →ₗ[ℝ] E →L[ℝ] E :=
    (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] E) ≃ₗ[ℝ] E →L[ℝ] E).toLinearMap ∘ₗ
      (Matrix.toLin b b).toLinearMap
  refine ⟨fun t => Ψ (γ t), Ψ.continuous_of_finiteDimensional.comp hγ, ?_, ?_, fun t => ?_⟩
  · show Ψ (γ 0) = L
    rw [h0]
    ext v
    simp [Ψ]
  · show Ψ (γ 1) = ContinuousLinearMap.id ℝ E
    rw [h1]
    ext v
    simp [Ψ]
  · have e : (Ψ (γ t)).det = (γ t).det := by
      show LinearMap.det ((Ψ (γ t) : E →L[ℝ] E) : E →ₗ[ℝ] E) = _
      have e2 : ((Ψ (γ t) : E →L[ℝ] E) : E →ₗ[ℝ] E) = Matrix.toLin b b (γ t) := by
        ext v
        simp [Ψ]
      rw [e2, LinearMap.det_toLin]
    rw [e]
    exact hd t

end ContinuousLinearMap

open Metric Filter Topology Set

section LocalDegree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A continuous linear map of nonzero determinant is injective. -/
theorem ContinuousLinearMap.eq_zero_of_det_ne_zero {L : E →L[ℝ] E} (hL : L.det ≠ 0) {v : E}
    (hv : L v = 0) : v = 0 := by
  have h1 : (L.toContinuousLinearEquivOfDetNeZero hL) v = 0 := hv
  exact (L.toContinuousLinearEquivOfDetNeZero hL).map_eq_zero_iff.1 h1

end LocalDegree
