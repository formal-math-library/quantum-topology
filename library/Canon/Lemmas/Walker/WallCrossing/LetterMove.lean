/-
Moves of the two letters of a handle that do not respect the relation of a surface.
-/
import Canon.Lemmas.SU2Rep.WordFamily
import Canon.Lemmas.WittenVolume.Relator

/-!
# Moves of the letters of a handle

Two tuples of matrices of `SU(2)` satisfy the relation of a surface group and agree except in one
handle, where the letters `A`, `B` of the first are `A * n`, `B * h` in the second.  Here `n` is in
the one-parameter family of an off-diagonal matrix `V` of `su(2)`, `h` is off-diagonal up to a
multiple of `1`, and `A` is not a multiple of a traceless matrix by a diagonal one.  If `V` is in
general position to the commutator `c` of the handle, the two tuples are equal: both `A` and `A * n`
have the same trace after multiplication by `c⁻¹` as before.

## Main definition

* `ComparisonTheorems.Walker.letterMove`: the matrices `n`, `h` with three real parameters.

## Main result

* `ComparisonTheorems.Walker.eq_zero_of_relator_eq`
-/

open Matrix SU2Rep WittenVolume

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ}

/-- If the relators of two tuples are equal, and so are the commutators of all handles but one, then
the commutators of this handle are equal. -/
theorem handle_eq_of_relator_eq {G : Type*} [Group G] {x y : Fin g × Fin 2 → G} {i : Fin g}
    (h : ∀ k, k ≠ i → handle x k = handle y k) (hr : relator x g = relator y g) :
    handle x i = handle y i := by
  have h1 : ∀ k ≤ (i : ℕ), relator x k = relator y k := by
    intro k
    induction k with
    | zero => simp [relator_zero]
    | succ k ih =>
      intro hk
      rw [relator_succ x ⟨k, by omega⟩, relator_succ y ⟨k, by omega⟩, ih (by omega),
        h _ fun e => by simp [Fin.ext_iff] at e; omega]
  have h2 : ∀ k, (i : ℕ) + 1 + k ≤ g → relator x (i + 1 + k) = relator y (i + 1 + k) →
      handle x i = handle y i := by
    intro k
    induction k with
    | zero =>
      intro _ h0
      rw [add_zero, relator_succ, relator_succ, h1 _ le_rfl] at h0
      exact mul_left_cancel h0
    | succ k ih =>
      intro hk h0
      refine ih (by omega) ?_
      rw [← add_assoc, relator_succ x ⟨i + 1 + k, by omega⟩, relator_succ y ⟨i + 1 + k, by omega⟩,
        h _ fun e => by simp [Fin.ext_iff] at e; omega] at h0
      exact mul_right_cancel h0
  have hi := i.2
  exact h2 (g - (i + 1)) (by omega) (by rwa [Nat.add_sub_cancel' (by omega)])

/-- The commutator of the two letters of a handle, in either order. -/
theorem commutator_letters {G : Type*} [Group G] (x : Fin g × Fin 2 → G) (i : Fin g) (q : Fin 2) :
    x (i, q) * x (i, 1 - q) * (x (i, q))⁻¹ * (x (i, 1 - q))⁻¹ =
      if q = 0 then handle x i else (handle x i)⁻¹ := by
  fin_cases q
  · rfl
  · change x (i, 1) * x (i, 0) * (x (i, 1))⁻¹ * (x (i, 0))⁻¹ = (handle x i)⁻¹
    rw [handle]
    group

/-- The parameters of the moves: in the letter `(i, q)` along the off-diagonal matrix with the upper
right entry `v`, in the other letter of the handle along all off-diagonal matrices. -/
def moveParam (i : Fin g) (q : Fin 2) (v : ℂ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin g × Fin 2) × Fin 3 → ℝ where
  toFun μ p := if p.1 = (i, q) then ![0, μ 0 * v.re, μ 0 * v.im] p.2 else
    if p.1 = (i, 1 - q) then ![0, μ 1, μ 2] p.2 else 0
  map_add' μ ν := by
    funext ⟨p, c⟩
    simp only [Pi.add_apply]
    split_ifs <;> fin_cases c <;> simp [add_mul]
  map_smul' r μ := by
    funext ⟨p, c⟩
    simp only [Pi.smul_apply]
    split_ifs <;> fin_cases c <;> simp [mul_assoc]

/-- The matrices by which the letters of a tuple are multiplied. -/
def letterMove (i : Fin g) (q : Fin 2) (v : ℂ) (μ : Fin 3 → ℝ) :
    Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ :=
  genFamily 1 (moveParam i q v μ)

variable {i : Fin g} {q : Fin 2} {v : ℂ} {μ : Fin 3 → ℝ}

/-- A point of the chart is a positive multiple of the sum of `1` and a matrix of `su(2)`. -/
theorem exists_coe_su2Curve_one (x : Fin 3 → ℝ) :
    ∃ s : ℝ, 0 < s ∧ (su2Curve x 1).1 = (s : ℂ) • (1 + su2Mat (x 0) (x 1) (x 2)) :=
  ⟨_, curveFactor_pos (κ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) (by positivity) 1, by
    rw [su2Curve_coe, Complex.ofReal_one, one_smul]⟩

/-- The move of the first letter. -/
theorem exists_coe_letterMove (i : Fin g) (q : Fin 2) (v : ℂ) (μ : Fin 3 → ℝ) :
    ∃ s : ℝ, 0 < s ∧
      (letterMove i q v μ (i, q)).1 = (s : ℂ) • (1 + μ 0 • su2Mat 0 v.re v.im) := by
  obtain ⟨s, hs, h⟩ := exists_coe_su2Curve_one fun t => moveParam i q v μ ((i, q), t)
  refine ⟨s, hs, ?_⟩
  rw [letterMove, genFamily, Pi.one_apply, mul_one, h, smul_su2Mat]
  simp [moveParam]

/-- The move of the second letter. -/
theorem exists_coe_letterMove' (i : Fin g) (q : Fin 2) (v : ℂ) (μ : Fin 3 → ℝ) :
    ∃ s : ℝ, 0 < s ∧ (letterMove i q v μ (i, 1 - q)).1 = (s : ℂ) • (1 + su2Mat 0 (μ 1) (μ 2)) := by
  have hq : (1 : Fin 2) - q ≠ q := by fin_cases q <;> decide
  obtain ⟨s, hs, h⟩ := exists_coe_su2Curve_one fun t => moveParam i q v μ ((i, 1 - q), t)
  refine ⟨s, hs, ?_⟩
  rw [letterMove, genFamily, Pi.one_apply, mul_one, h]
  simp [moveParam, hq]

/-- Without parameters nothing moves. -/
theorem letterMove_zero (i : Fin g) (q : Fin 2) (v : ℂ) : letterMove i q v 0 = 1 := by
  rw [letterMove, map_zero, genFamily_zero]

/-- The other letters do not move. -/
theorem letterMove_of_ne {p : Fin g × Fin 2} (hp : p.1 ≠ i) : letterMove i q v μ p = 1 := by
  have h : (fun t => moveParam i q v μ (p, t)) = 0 := by
    funext t
    have h1 : p ≠ (i, q) := fun h => hp (by rw [h])
    have h2 : p ≠ (i, 1 - q) := fun h => hp (by rw [h])
    simp [moveParam, h1, h2]
  rw [letterMove, genFamily, h, su2Curve_zero_left, Pi.one_apply, mul_one]

/-- **Moves that keep a commutator are trivial**: `n` moves `A` along `V`, `h` is off-diagonal up to
a multiple of `1`. -/
theorem eq_zero_of_commutator_eq {A B n h : specialUnitaryGroup (Fin 2) ℂ} {s r κ y z : ℝ}
    {V : Matrix (Fin 2) (Fin 2) ℂ} (hs : 0 < s) (hr : 0 < r) (hn : n.1 = (s : ℂ) • (1 + κ • V))
    (hh : h.1 = (r : ℂ) • (1 + su2Mat 0 y z)) (hA : (A.1 0 0).im ≠ 0)
    (hV : (A.1 * V * ((A * B * A⁻¹ * B⁻¹)⁻¹.1 - 1)).trace ≠ 0)
    (hc : A * n * (B * h) * (A * n)⁻¹ * (B * h)⁻¹ = A * B * A⁻¹ * B⁻¹) : κ = 0 ∧ y = 0 ∧ z = 0 := by
  set c := A * B * A⁻¹ * B⁻¹ with hcdef
  -- the trace of `A` is not changed by `c⁻¹`, and neither is that of `A * n`
  have key : ∀ X Y : specialUnitaryGroup (Fin 2) ℂ, X * Y * X⁻¹ * Y⁻¹ = c →
      (X.1 * (c⁻¹.1 - 1)).trace = 0 := fun X Y h0 => by
    have h1 : c⁻¹ * X = Y * X * Y⁻¹ := by rw [← h0]; group
    have h2 : (c⁻¹.1 * X.1).trace = X.1.trace := by
      rw [← Submonoid.coe_mul, h1, Submonoid.coe_mul, trace_mul_comm, ← Submonoid.coe_mul,
        inv_mul_cancel_left]
    rw [mul_sub, trace_sub, mul_one, trace_mul_comm, h2, sub_self]
  have h1 := key A B rfl
  have h2 := key (A * n) (B * h) hc
  have h3 : (s : ℂ) * (κ * (A.1 * V * (c⁻¹.1 - 1)).trace) = 0 := by
    rw [Submonoid.coe_mul, hn] at h2
    simpa [mul_add, add_mul, h1] using h2
  have hκ : κ = 0 := by
    simpa [hs.ne', hV] using h3
  refine ⟨hκ, ?_⟩
  -- so `n` is central and `h` commutes with `A`
  have hnc : ∀ X : specialUnitaryGroup (Fin 2) ℂ, n * X * n⁻¹ = X := fun X => by
    rw [mul_inv_eq_iff_eq_mul]
    refine Subtype.ext ?_
    rw [Submonoid.coe_mul, Submonoid.coe_mul, hn, hκ]
    simp
  have h4 : h * A = A * h := by
    have h5 : A * (n * (B * h) * n⁻¹) * A⁻¹ * (B * h)⁻¹ = c := by rw [← hc]; group
    rw [hnc, hcdef] at h5
    have h6 : h * A⁻¹ * h⁻¹ = A⁻¹ := by
      have := congrArg (fun X => (A * B)⁻¹ * X * B) h5
      simpa [mul_assoc] using this
    have := congrArg (fun X => X⁻¹ * h) h6
    simpa [mul_assoc] using this
  have h5 := congrArg (fun X : specialUnitaryGroup (Fin 2) ℂ => X.1 0 1) h4
  simp only [Submonoid.coe_mul, hh] at h5
  have hA' := (su2_normal_form A).1
  simp [Matrix.mul_apply, Fin.sum_univ_two, su2Mat, hA'] at h5
  have h6 : (r : ℂ) * ((starRingEnd ℂ) (A.1 0 0) - A.1 0 0) * (y + z * Complex.I) = 0 := by
    linear_combination h5
  have h7 : (starRingEnd ℂ) (A.1 0 0) - A.1 0 0 ≠ 0 := fun h0 =>
    hA (Complex.conj_eq_iff_im.1 (sub_eq_zero.1 h0))
  have h8 := (mul_eq_zero.1 h6).resolve_left
    (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') h7)
  exact ⟨by simpa using congrArg Complex.re h8, by simpa using congrArg Complex.im h8⟩

/-- **Moves that keep the relator are trivial**, if they move the letter `(i, q)` in general
position to the commutator of the handle. -/
theorem eq_zero_of_relator_eq {x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ}
    (hA : ((x (i, q)).1 0 0).im ≠ 0) (hV : ((x (i, q)).1 * su2Mat 0 v.re v.im *
      ((x (i, q) * x (i, 1 - q) * (x (i, q))⁻¹ * (x (i, 1 - q))⁻¹)⁻¹.1 - 1)).trace ≠ 0)
    (hr : relator (x * letterMove i q v μ) g = relator x g) : μ = 0 := by
  have h1 : handle (x * letterMove i q v μ) i = handle x i :=
    handle_eq_of_relator_eq (fun k hk => by
      rw [handle, handle, Pi.mul_apply, Pi.mul_apply, letterMove_of_ne hk, letterMove_of_ne hk,
        mul_one, mul_one]) hr
  obtain ⟨s, hs, hn⟩ := exists_coe_letterMove i q v μ
  obtain ⟨r, hr, hh⟩ := exists_coe_letterMove' i q v μ
  obtain ⟨h2, h3, h4⟩ := eq_zero_of_commutator_eq hs hr hn hh hA hV
    ((commutator_letters (x * letterMove i q v μ) i q).trans
      (by rw [h1, commutator_letters]))
  funext c
  fin_cases c
  exacts [h2, h3, h4]

end ComparisonTheorems.Walker

end
