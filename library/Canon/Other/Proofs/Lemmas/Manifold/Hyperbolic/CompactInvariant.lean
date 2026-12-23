import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CompactCentre
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CommutingPair
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealTetrahedron.Coordinates
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# What a group with compact quotient cannot preserve

A group uniformizing a compact space has no non-trivial element that the group keeps up to
inversion under conjugation, and no non-zero invariant Hermitian form: the displacement of the one
and the value of the other would be bounded functions on hyperbolic space.

## Main results

* `Canon.IsUniformizingGroup.eq_one_of_forall_conj`
* `Canon.IsUniformizingGroup.eq_zero_of_invariant_form`
-/

noncomputable section

open Set Topology Matrix
open scoped MatrixGroups ComplexConjugate

namespace Canon.IsUniformizingGroup

open UpperHalfSpace3

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} (h : IsUniformizingGroup Γ X)

include h

/-- A continuous invariant function of a cocompact group is bounded. -/
theorem exists_forall_le {f : UpperHalfSpace3 → ℝ} (hf : Continuous f)
    (hinv : ∀ (γ : Γ) p, f (γ • p) = f p) : ∃ C, ∀ p, |f p| ≤ C := by
  obtain ⟨q, hq, hs, horb⟩ := h.exists_isCoveringMap
  have ho : ∀ n : ℕ, IsOpen (q '' {p | |f p| < n}) := fun n =>
    hq.isLocalHomeomorph.isOpenMap _ (isOpen_lt hf.abs continuous_const)
  obtain ⟨n, hn⟩ := isCompact_univ.elim_directed_cover _ ho (fun x _ => by
    obtain ⟨p, rfl⟩ := hs x
    obtain ⟨n, hn⟩ := exists_nat_gt |f p|
    exact mem_iUnion.2 ⟨n, p, hn, rfl⟩)
    (Monotone.directed_le fun m n hmn => image_mono fun p (hp : _ < (m : ℝ)) =>
      show _ < (n : ℝ) from hp.trans_le (by exact_mod_cast hmn))
  refine ⟨n, fun p => ?_⟩
  obtain ⟨p', hp', he⟩ := hn (mem_univ (q p))
  obtain ⟨δ, rfl⟩ := (horb _ _).1 he.symm
  rw [hinv]
  exact hp'.le

/-- An element that every element of the group conjugates to itself or to its inverse is
trivial. -/
theorem eq_one_of_forall_conj {g : Γ} (hg : ∀ γ : Γ, γ * g * γ⁻¹ = g ∨ γ * g * γ⁻¹ = g⁻¹) :
    g = 1 := by
  obtain ⟨C, hC⟩ := h.exists_forall_le (f := fun p => dist p (g.1 p))
    (continuous_id.dist g.1.continuous) fun γ p => by
      rcases hg γ⁻¹ with e | e
      · rw [inv_inv] at e
        have : g • γ • p = γ • (g • p) := by
          rw [smul_smul, smul_smul]
          congr 1
          calc g * γ = γ * (γ⁻¹ * g * γ) := by group
            _ = γ * g := by rw [e]
        show dist (γ • p) (g • γ • p) = dist p (g • p)
        rw [this]
        exact γ.1.dist_eq _ _
      · rw [inv_inv] at e
        have : g • γ • p = γ • (g⁻¹ • p) := by
          rw [smul_smul, smul_smul]
          congr 1
          calc g * γ = γ * (γ⁻¹ * g * γ) := by group
            _ = γ * g⁻¹ := by rw [e]
        show dist (γ • p) (g • γ • p) = dist p (g • p)
        rw [this, show dist (γ • p) (γ • g⁻¹ • p) = dist p (g⁻¹ • p) from γ.1.dist_eq _ _,
          ← g.1.dist_eq p (g⁻¹ • p)]
        show dist (g • p) (g • g⁻¹ • p) = _
        rw [smul_inv_smul, dist_comm]
  exact Subtype.ext (eq_one_of_dist_le _ fun p => (le_abs_self _).trans (hC p))

/-- The group is not trivial. -/
theorem ne_bot : Γ ≠ ⊥ := fun hΓ => by
  obtain ⟨C, hC⟩ := h.exists_forall_le (f := fun p => Real.log p.height)
    (continuous_height.log fun p => p.height_pos.ne') fun γ p => by
      rw [show γ = 1 from Subtype.ext ((Subgroup.eq_bot_iff_forall _).1 hΓ γ γ.2), one_smul]
  have := hC ⟨0, Real.exp (|C| + 1), Real.exp_pos _⟩
  rw [Real.log_exp, abs_of_nonneg (by positivity)] at this
  linarith [le_abs_self C]

/-- A Hermitian form that all elements of the group preserve is zero. -/
theorem eq_zero_of_invariant_form {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.IsHermitian)
    (hinv : ∀ γ ∈ Γ, ∃ g : SL(2, ℂ), γ = toIsometryEquiv g ∧ g.1ᴴ * H * g.1 = H) :
    H = 0 := by
  obtain ⟨C, hC⟩ := h.exists_forall_le (f := fun p => (H * p.toHermitian).trace.re)
    (Complex.continuous_re.comp ((continuous_const.matrix_mul
      IdealTetrahedron.continuous_toHermitian).matrix_trace))
    fun γ p => by
      obtain ⟨g, hg, hgH⟩ := hinv γ γ.2
      show (H * (γ.1 p).toHermitian).trace.re = _
      rw [hg, toIsometryEquiv_apply, toHermitian_smul]
      conv_rhs => rw [← hgH]
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have hb := hH.apply 0 1
  have h0 : (H 0 0).im = 0 := by
    have := congrArg Complex.im (hH.apply 0 0)
    simp at this
    linarith
  have h1 : (H 1 1).im = 0 := by
    have := congrArg Complex.im (hH.apply 1 1)
    simp at this
    linarith
  have hval : ∀ (z : ℂ) (t : ℝ) (ht : 0 < t),
    (H * (⟨z, t, ht⟩ : UpperHalfSpace3).toHermitian).trace.re * t =
      (H 0 0).re * (Complex.normSq z + t ^ 2) + 2 * (H 1 0 * z).re + (H 1 1).re := by
    intro z t ht
    simp [toHermitian, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.normSq_apply, h0, h1, sq, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      show H 0 1 = conj (H 1 0) from hb.symm]
    field_simp
    ring
  have hA : (H 0 0).re = 0 := by
    by_contra hne
    have key : ∀ t : ℝ, 1 ≤ t → |(H 0 0).re| * t ≤ C + |(H 1 1).re| := fun t ht => by
      have h2 := hval 0 t (by linarith)
      simp at h2
      have h3 := mul_le_mul_of_nonneg_right (hC ⟨0, t, by linarith⟩) (by linarith : (0 : ℝ) ≤ t)
      have e : ∀ a : ℝ, |a| * t = |a * t| := fun a => by rw [abs_mul,
        abs_of_pos (show 0 < t by linarith)]
      rw [e, h2] at h3
      have h4 := abs_sub ((H 0 0).re * t ^ 2 + (H 1 1).re) (H 1 1).re
      rw [add_sub_cancel_right, abs_mul, abs_of_pos (show 0 < t ^ 2 by positivity)] at h4
      nlinarith [abs_nonneg (H 1 1).re]
    have hpos := abs_pos.2 hne
    have h5 := key (max 1 ((C + |(H 1 1).re| + 1) / |(H 0 0).re|)) (le_max_left _ _)
    have h6 := mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ)
      ((C + |(H 1 1).re| + 1) / |(H 0 0).re|)) hpos.le
    rw [mul_div_cancel₀ _ hpos.ne'] at h6
    linarith
  have hrest : ∀ z : ℂ, 2 * (H 1 0 * z).re + (H 1 1).re = 0 := fun z => by
    by_contra hne
    have hpos := abs_pos.2 hne
    set t := |2 * (H 1 0 * z).re + (H 1 1).re| / (|C| + 1) with ht
    have ht0 : 0 < t := by positivity
    have h2 := hval z t ht0
    rw [hA, zero_mul, zero_add] at h2
    have h3 := mul_le_mul_of_nonneg_right ((hC ⟨z, t, ht0⟩).trans (le_abs_self C)) ht0.le
    have e : ∀ a : ℝ, |a| * t = |a * t| := fun a => by rw [abs_mul, abs_of_pos ht0]
    rw [e, h2] at h3
    have h4 : (|C| + 1) * t = |2 * (H 1 0 * z).re + (H 1 1).re| :=
      mul_div_cancel₀ _ (by positivity)
    nlinarith
  have hC11 : (H 1 1).re = 0 := by simpa using hrest 0
  have h10 : H 1 0 = 0 := by
    have e1 := hrest 1
    have e2 := hrest Complex.I
    simp [hC11] at e1 e2
    exact Complex.ext e1 e2
  ext i j
  fin_cases i <;> fin_cases j
  · exact Complex.ext hA h0
  · simp [← hb, h10]
  · exact h10
  · exact Complex.ext hC11 h1

end Canon.IsUniformizingGroup

end
