/-
The local degree of differentiable maps: the sign of the Jacobian determinant.
-/
import Canon.Lemmas.Topology.OrientationPreserving
import Canon.Lemmas.Topology.SphereDegree
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Local degree and the Jacobian determinant

A map that is differentiable at a point preserves orientation there, in the sense of local degree
one (`IsOrientationPreservingAt`), when its derivative has positive determinant, and does not when
the determinant is negative.

## Paths of invertible matrices

A real square matrix of positive determinant can be joined to the identity matrix by a continuous
path of invertible matrices: the group of matrices of positive determinant is path connected.
The proof writes the matrix as a product of transvections and of a diagonal matrix; each
transvection and each positive diagonal entry is scaled away, and the negative diagonal entries,
which come in pairs, are removed by products of six transvections.

* `Matrix.IsJoinedOne A`: the matrix `A` is joined to `1` by a path of invertible matrices.
* `Matrix.isJoinedOne_of_det_pos`: every real matrix of positive determinant is joined to `1`.
* `ContinuousLinearMap.exists_path_of_det_pos`: the same for continuous linear maps of a
  finite-dimensional real normed space.

## Local degree

* `ContinuousLinearMap.isOrientationPreservingAt_of_det_pos`: a linear map of positive
  determinant preserves orientation at every point.
* `isOrientationPreservingAt_of_hasFDerivAt`: a map that is continuous near `x` and differentiable
  at `x`, with a derivative of positive determinant, preserves orientation at `x`.
* `not_isOrientationPreservingAt_of_eventually_add_smul`: a map that takes the value `g x` along
  a line through `x`, near `x`, does not preserve orientation at `x`.
* `LinearIsometryEquiv.det_eq_one_of_isOrientationPreservingAt_comp`: if `g` and `g ∘ R` both
  preserve orientation, at `R x` and at `x`, for a linear isometry `R`, then `R` has
  determinant `1`.
* `not_isOrientationPreservingAt_of_hasFDerivAt`: a map that is differentiable at `x`, with a
  derivative of negative determinant, does not preserve orientation at `x`.
* `EuclideanSpace.hasFDerivAt_toEuclideanCLM`, `Matrix.det_toEuclideanCLM`: the derivative of a
  map of Euclidean space read off the derivatives of its coordinates, and its determinant.
* `EuclideanSpace.isOrientationPreservingAt_of_hasFDerivAt_apply`,
  `EuclideanSpace.not_isOrientationPreservingAt_of_hasFDerivAt_apply`: the two criteria for a map
  of Euclidean space, in terms of the Jacobian matrix.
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

/-- A linear map of positive determinant preserves orientation at every point. -/
theorem ContinuousLinearMap.isOrientationPreservingAt_of_det_pos (L : E →L[ℝ] E)
    (hL : 0 < L.det) (x : E) : IsOrientationPreservingAt L x := by
  obtain ⟨γ, hγ, h0, h1, hd⟩ := L.exists_path_of_det_pos hL
  refine isOrientationPreservingAt_of_homotopy L.continuous.continuousAt one_pos
    (fun t y => γ t (y - x)) ?_ (fun y _ => ?_) (fun y _ => ?_) (fun t _ y hy h => ?_)
  · exact ((hγ.comp continuous_fst).clm_apply (continuous_snd.sub continuous_const)).continuousOn
  · rw [h0, map_sub]
  · rw [h1]
    rfl
  · exact hy.2 (sub_eq_zero.1 (ContinuousLinearMap.eq_zero_of_det_ne_zero (hd t) h))

/-- A map that is continuous near `x` and differentiable at `x` with the identity as derivative
preserves orientation at `x`. -/
theorem isOrientationPreservingAt_of_hasFDerivAt_id {g : E → E} {x : E}
    (hg : HasFDerivAt g (ContinuousLinearMap.id ℝ E) x)
    (hc : ∀ᶠ y in 𝓝 x, ContinuousAt g y) : IsOrientationPreservingAt g x := by
  have hsmall : ∀ᶠ y in 𝓝 x, ‖g y - g x - (y - x)‖ ≤ 1 / 2 * ‖y - x‖ :=
    hg.isLittleO.def (by norm_num)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hc.and hsmall)
  refine isOrientationPreservingAt_of_segment hε
    (fun y hy => (hball (mem_ball.1 hy)).1.continuousWithinAt) fun t ht y hy h => ?_
  have hyx : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hy.2)
  have h2 := (hball (mem_ball.1 hy.1)).2
  have e : y - x = -((1 - t) • (g y - g x - (y - x))) := by
    have e' : (1 - t) • (g y - g x) + t • (y - x) =
        (y - x) + (1 - t) • (g y - g x - (y - x)) := by
      rw [smul_sub (1 - t) (g y - g x) (y - x), sub_smul 1 t (y - x), one_smul]
      abel
    rw [e'] at h
    exact eq_neg_of_add_eq_zero_left h
  have h3 : ‖y - x‖ ≤ 1 / 2 * ‖y - x‖ := by
    calc ‖y - x‖ = ‖-((1 - t) • (g y - g x - (y - x)))‖ := by rw [← e]
      _ = ‖(1 - t) • (g y - g x - (y - x))‖ := norm_neg _
      _ = |1 - t| * ‖g y - g x - (y - x)‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * ‖g y - g x - (y - x)‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [abs_le]
          constructor <;> linarith [ht.1, ht.2]
      _ ≤ 1 / 2 * ‖y - x‖ := by rw [one_mul]; exact h2
  linarith

/-- **The local degree of a differentiable map.** A map that is continuous near `x` and
differentiable at `x`, with a derivative of positive determinant, preserves orientation at `x`. -/
theorem isOrientationPreservingAt_of_hasFDerivAt {g : E → E} {x : E} {L : E →L[ℝ] E}
    (hg : HasFDerivAt g L x) (hc : ∀ᶠ y in 𝓝 x, ContinuousAt g y) (hL : 0 < L.det) :
    IsOrientationPreservingAt g x := by
  let Λ := L.toContinuousLinearEquivOfDetNeZero hL.ne'
  have hΛ : ∀ v, Λ v = L v := fun v => rfl
  have hh : HasFDerivAt (Λ.symm ∘ g) (ContinuousLinearMap.id ℝ E) x := by
    have h1 := (Λ.symm : E →L[ℝ] E).hasFDerivAt.comp x hg
    have e : (Λ.symm : E →L[ℝ] E).comp L = ContinuousLinearMap.id ℝ E := by
      ext v
      show Λ.symm (L v) = v
      rw [← hΛ, Λ.symm_apply_apply]
    rw [e] at h1
    exact h1
  have hhc : ∀ᶠ y in 𝓝 x, ContinuousAt (Λ.symm ∘ g) y := by
    filter_upwards [hc] with y hy
    exact Λ.symm.continuous.continuousAt.comp hy
  have h1 : IsOrientationPreservingAt (Λ.symm ∘ g) x :=
    isOrientationPreservingAt_of_hasFDerivAt_id hh hhc
  have h2 : IsOrientationPreservingAt L ((Λ.symm ∘ g) x) :=
    L.isOrientationPreservingAt_of_det_pos hL _
  have h3 := IsOrientationPreservingAt.comp h2 h1
  have e : (L : E → E) ∘ (Λ.symm ∘ g) = g := by
    funext y
    show L (Λ.symm (g y)) = g y
    rw [← hΛ, Λ.apply_symm_apply]
  rwa [e] at h3

/-- A map that takes the value `g x` along a line through `x`, near `x`, does not preserve
orientation at `x`. In particular a map that is constant near `x` does not. -/
theorem not_isOrientationPreservingAt_of_eventually_add_smul {g : E → E} {x e : E} (he : e ≠ 0)
    (h : ∀ᶠ t : ℝ in 𝓝 0, g (x + t • e) = g x) : ¬ IsOrientationPreservingAt g x := by
  intro hop
  have h1 : ∀ᶠ y in 𝓝[≠] x, g y ≠ g x := hop.eventually_ne
  have hφ : Tendsto (fun t : ℝ => x + t • e) (𝓝[≠] 0) (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous fun t : ℝ => x + t • e := by fun_prop
      have := hc.tendsto 0
      rw [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      intro h'
      have h2 : t • e = 0 := by
        have h3 : x + t • e = x := h'
        rwa [add_eq_left] at h3
      rcases smul_eq_zero.1 h2 with h3 | h3
      · exact ht h3
      · exact he h3
  have h2 : ∀ᶠ t : ℝ in 𝓝[≠] 0, g (x + t • e) ≠ g x := hφ.eventually h1
  have h3 : ∀ᶠ t : ℝ in 𝓝[≠] 0, g (x + t • e) = g x := h.filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht1, ht2⟩ := (h2.and h3).exists
  exact ht1 ht2

end LocalDegree

/-- A jointly continuous family `F t`, `0 ≤ t ≤ 1`, of maps without zeros gives homotopic maps
into the complement of the origin. -/
theorem ContinuousMap.exists_homotopic_of_ne_zero {X E : Type*} [TopologicalSpace X]
    [TopologicalSpace E] [Zero E] (F : unitInterval × X → E) (hF : Continuous F)
    (hne : ∀ p, F p ≠ 0) :
    ∃ φ ψ : C(X, {z : E // z ≠ 0}), (∀ u, (φ u : E) = F (0, u)) ∧ (∀ u, (ψ u : E) = F (1, u)) ∧
      φ.Homotopic ψ := by
  let Φ : C(unitInterval × X, {z : E // z ≠ 0}) := ⟨fun p => ⟨F p, hne p⟩, hF.subtype_mk _⟩
  refine ⟨⟨fun u => Φ (0, u), by fun_prop⟩, ⟨fun u => Φ (1, u), by fun_prop⟩, fun u => rfl,
    fun u => rfl, ⟨⟨Φ, fun u => rfl, fun u => rfl⟩⟩⟩

section Reflection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- If a map `g` preserves orientation at `R x` and `g ∘ R` preserves orientation at `x`, for a
linear isometry `R`, then `R` has determinant `1`: composing with a reflection reverses the
local degree. -/
theorem LinearIsometryEquiv.det_eq_one_of_isOrientationPreservingAt_comp (R : E ≃ₗᵢ[ℝ] E)
    {g : E → E} {x : E} (h1 : IsOrientationPreservingAt g (R x))
    (h2 : IsOrientationPreservingAt (g ∘ R) x) :
    LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E) = 1 := by
  obtain ⟨ε₁, hε₁, hr₁⟩ := h1.exists_sphere_homotopy
  obtain ⟨ε₂, hε₂, hr₂⟩ := h2.exists_sphere_homotopy
  set r := min ε₁ ε₂ / 2 with hrdef
  have hr : 0 < r := half_pos (lt_min hε₁ hε₂)
  have hrlt : r < min ε₁ ε₂ := half_lt_self (lt_min hε₁ hε₂)
  obtain ⟨F₁, hF₁, hne₁, h0₁, h1₁⟩ := hr₁ r hr (hrlt.trans_le (min_le_left _ _))
  obtain ⟨F₂, hF₂, hne₂, h0₂, h1₂⟩ := hr₂ r hr (hrlt.trans_le (min_le_right _ _))
  obtain ⟨φ₁, ψ₁, hφ₁, hψ₁, hom₁⟩ := ContinuousMap.exists_homotopic_of_ne_zero F₁ hF₁ hne₁
  obtain ⟨φ₂, ψ₂, hφ₂, hψ₂, hom₂⟩ := ContinuousMap.exists_homotopic_of_ne_zero F₂ hF₂ hne₂
  -- the isometry on the unit sphere
  have hRmem : ∀ u : sphere (0 : E) 1, R u ∈ sphere (0 : E) 1 := fun u => by
    rw [mem_sphere_zero_iff_norm, R.norm_map, norm_eq_of_mem_sphere u]
  let ρ : C(sphere (0 : E) 1, sphere (0 : E) 1) :=
    ⟨fun u => ⟨R u, hRmem u⟩, (R.continuous.comp continuous_subtype_val).subtype_mk hRmem⟩
  have hρ : ∀ u, ((ρ u : sphere (0 : E) 1) : E) = R u := fun u => rfl
  have hmid : φ₁.comp ρ = φ₂ := by
    ext u
    rw [ContinuousMap.comp_apply, hφ₁, hφ₂, h0₁, h0₂, hρ]
    simp only [Function.comp_apply, map_add, map_smul]
  have hom : ψ₂.Homotopic (ψ₁.comp ρ) :=
    (hom₂.symm.trans (hmid ▸ ContinuousMap.Homotopic.refl _)).trans
      (hom₁.comp (ContinuousMap.Homotopic.refl ρ))
  obtain ⟨G⟩ := hom
  refine SphereDegree.det_eq_one_of_homotopy R (fun p => r⁻¹ • (G p : E))
    ((continuous_subtype_val.comp G.continuous).const_smul _) (fun p => ?_) (fun u => ?_)
    fun u => ?_
  · exact smul_ne_zero (inv_ne_zero hr.ne') (G p).2
  · rw [G.apply_zero, hψ₂, h1₂, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  · rw [G.apply_one, ContinuousMap.comp_apply, hψ₁, h1₁, hρ, smul_smul, inv_mul_cancel₀ hr.ne',
      one_smul]

/-- A map that is differentiable at `x`, with a derivative of negative determinant, does not
preserve orientation at `x`. -/
theorem not_isOrientationPreservingAt_of_hasFDerivAt {g : E → E} {x : E} {L : E →L[ℝ] E}
    (hg : HasFDerivAt g L x) (hL : L.det < 0) : ¬ IsOrientationPreservingAt g x := by
  intro h
  have hc := h.eventually_continuousAt
  -- the space is not trivial, so it has a reflection
  obtain ⟨v, hv⟩ : ∃ v : E, v ≠ 0 := by
    by_contra hcon
    have hzero : ∀ a : E, a = 0 := fun a => by_contra fun ha => hcon ⟨a, ha⟩
    have : Subsingleton E := ⟨fun a b => (hzero a).trans (hzero b).symm⟩
    have h1 : L.det = 1 := LinearMap.det_eq_one_of_subsingleton _
    rw [h1] at hL
    exact absurd hL (by norm_num)
  let R : E ≃ₗᵢ[ℝ] E := (ℝ ∙ v)ᗮ.reflection
  have hRR : ∀ y, R (R y) = y := fun y => Submodule.reflection_reflection _ y
  have hdet : LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E) = -1 :=
    SphereDegree.det_reflection_orthogonal_singleton hv
  have hg' : HasFDerivAt g L (R (R x)) := by rwa [hRR]
  have hcomp : HasFDerivAt (g ∘ R) (L.comp (R : E →L[ℝ] E)) (R x) :=
    hg'.comp (R x) (R : E →L[ℝ] E).hasFDerivAt
  have hdetc : (L.comp (R : E →L[ℝ] E)).det = -L.det := by
    show LinearMap.det ((L : E →ₗ[ℝ] E).comp (R.toLinearEquiv : E →ₗ[ℝ] E)) = _
    rw [LinearMap.det_comp, hdet]
    show LinearMap.det (L : E →ₗ[ℝ] E) * -1 = -LinearMap.det (L : E →ₗ[ℝ] E)
    ring
  have hcc : ∀ᶠ y in 𝓝 (R x), ContinuousAt (g ∘ R) y := by
    have hc' : ∀ᶠ z in 𝓝 (R (R x)), ContinuousAt g z := by rwa [hRR]
    filter_upwards [R.continuous.continuousAt.eventually hc'] with y hy
    exact ContinuousAt.comp hy R.continuous.continuousAt
  have h2 : IsOrientationPreservingAt (g ∘ R) (R x) :=
    isOrientationPreservingAt_of_hasFDerivAt hcomp hcc (by rw [hdetc]; linarith)
  have h1 : IsOrientationPreservingAt g (R (R x)) := by rwa [hRR]
  have := R.det_eq_one_of_isOrientationPreservingAt_comp h1 h2
  rw [hdet] at this
  norm_num at this

end Reflection

section Euclidean

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The determinant of the linear map of Euclidean space with matrix `A` is the determinant of
`A`. -/
theorem Matrix.det_toEuclideanCLM (A : Matrix n n ℝ) :
    (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A).det = A.det := by
  show LinearMap.det ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A :
    EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n) = _
  rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  show LinearMap.det (Matrix.toLpLin 2 2 A) = _
  rw [Matrix.toLpLin_eq_toLin, LinearMap.det_toLin]

/-- A map of Euclidean space whose coordinates are differentiable at `x`, the derivative of the
`i`-th coordinate being the `i`-th row of the matrix `A`, is differentiable at `x` with the
linear map of matrix `A` as derivative. -/
theorem EuclideanSpace.hasFDerivAt_toEuclideanCLM
    {g : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {x : EuclideanSpace ℝ n} {A : Matrix n n ℝ}
    (h : ∀ i, HasFDerivAt (fun u => g u i) (∑ j, A i j • EuclideanSpace.proj (𝕜 := ℝ) j) x) :
    HasFDerivAt g (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A) x := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro i
  rw [hasFDerivWithinAt_univ]
  have e : (PiLp.proj 2 (fun _ : n => ℝ) i).comp (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A) =
      ∑ j, A i j • EuclideanSpace.proj (𝕜 := ℝ) j := by
    ext v
    simp [Matrix.mulVec, dotProduct]
  rw [e]
  exact h i

/-- A map of Euclidean space that is continuous near `x` and whose coordinates are differentiable
at `x`, with a Jacobian matrix `A` of positive determinant, preserves orientation at `x`. -/
theorem EuclideanSpace.isOrientationPreservingAt_of_hasFDerivAt_apply
    {g : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {x : EuclideanSpace ℝ n} {A : Matrix n n ℝ}
    (h : ∀ i, HasFDerivAt (fun u => g u i) (∑ j, A i j • EuclideanSpace.proj (𝕜 := ℝ) j) x)
    (hc : ∀ᶠ y in 𝓝 x, ContinuousAt g y) (hA : 0 < A.det) : IsOrientationPreservingAt g x :=
  isOrientationPreservingAt_of_hasFDerivAt (EuclideanSpace.hasFDerivAt_toEuclideanCLM h) hc
    (by rwa [Matrix.det_toEuclideanCLM])

/-- A map of Euclidean space whose coordinates are differentiable at `x`, with a Jacobian matrix
`A` of negative determinant, does not preserve orientation at `x`. -/
theorem EuclideanSpace.not_isOrientationPreservingAt_of_hasFDerivAt_apply
    {g : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {x : EuclideanSpace ℝ n} {A : Matrix n n ℝ}
    (h : ∀ i, HasFDerivAt (fun u => g u i) (∑ j, A i j • EuclideanSpace.proj (𝕜 := ℝ) j) x)
    (hA : A.det < 0) : ¬ IsOrientationPreservingAt g x :=
  not_isOrientationPreservingAt_of_hasFDerivAt (EuclideanSpace.hasFDerivAt_toEuclideanCLM h)
    (by rwa [Matrix.det_toEuclideanCLM])

end Euclidean
