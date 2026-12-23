/-
Tridiagonal matrices as points of the space of a framed flow category.
-/
import Canon.StatementNotions.FlowRealization
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Tridiagonal matrices as points of the space of a framed flow category

The space `ℝ × ℝ × ℝ × ⋯` of a framed flow category with one coordinate `yᵢ` for every level `i` has
room for symmetric tridiagonal matrices: the coordinates `yᵢ` are the entries on the diagonal, and
the coordinates `rᵢ` are the entries next to it.

## Main definitions

* `StatementNotions.KhovanovFlow.bandPoint N a m P Q`: the matrix with `m` rows from the level `a` on.
-/

open Finset
open scoped ContDiff InnerProductSpace

namespace StatementNotions.KhovanovFlow

variable {N a m m' : ℕ} {P P' Q Q' : ℕ → ℝ}

/-- The point that is the symmetric tridiagonal matrix with `m` rows, from the level `a` on, with
the entries `P i` on the diagonal and `Q i` next to it. -/
noncomputable def bandPoint (N a m : ℕ) (P Q : ℕ → ℝ) : FlowSpace fun _ : Fin N => 1 :=
  WithLp.toLp 2 (Sum.elim (fun i => if a < i ∧ i < a + m then Q (i - a - 1) else 0) fun k =>
    if a ≤ k.1 ∧ k.1 < a + m then P (k.1 - a) else 0)

theorem bandPoint_inl (i : Fin N) :
    bandPoint N a m P Q (.inl i) = if a < i ∧ i < a + m then Q (i - a - 1) else 0 :=
  rfl

theorem bandPoint_inr (k : Σ _ : Fin N, Fin 1) :
    bandPoint N a m P Q (.inr k) = if a ≤ k.1 ∧ k.1 < a + m then P (k.1 - a) else 0 :=
  rfl

theorem isBetween_bandPoint : (bandPoint N a m P Q).IsBetween a (a + m) :=
  ⟨fun _ h => if_neg h, fun _ h => if_neg h⟩

theorem bandPoint_congr (h : ∀ i < m, P i = P' i) (h' : ∀ i, i + 1 < m → Q i = Q' i) :
    bandPoint N a m P Q = bandPoint N a m P' Q' := by
  ext κ
  rcases κ with i | k
  · rw [bandPoint_inl, bandPoint_inl]
    split_ifs with hi
    · exact h' _ (by omega)
    · rfl
  · rw [bandPoint_inr, bandPoint_inr]
    split_ifs with hk
    · exact h _ (by omega)
    · rfl

theorem bandPoint_zero : bandPoint N a m 0 0 = 0 := by
  ext κ
  rcases κ with i | k
  · rw [bandPoint_inl]
    exact ite_self _
  · rw [bandPoint_inr]
    exact ite_self _

theorem sum_smul_bandPoint {κ : Type*} (s : Finset κ) (y : κ → ℝ) (P Q : κ → ℕ → ℝ) :
    ∑ k ∈ s, y k • bandPoint N a m (P k) (Q k) =
      bandPoint N a m (fun i => ∑ k ∈ s, y k * P k i) fun i => ∑ k ∈ s, y k * Q k i := by
  ext l
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  rcases l with i | l
  · simp only [PiLp.smul_apply, bandPoint_inl, smul_eq_mul, mul_ite, mul_zero]
    split_ifs
    · rfl
    · exact sum_const_zero
  · simp only [PiLp.smul_apply, bandPoint_inr, smul_eq_mul, mul_ite, mul_zero]
    split_ifs
    · rfl
    · exact sum_const_zero

/-- The point determines the matrix. -/
theorem bandPoint_eq_iff (h : a + m ≤ N) : bandPoint N a m P Q = bandPoint N a m P' Q' ↔
    (∀ i < m, P i = P' i) ∧ ∀ i, i + 1 < m → Q i = Q' i := by
  refine ⟨fun h' => ⟨fun i hi => ?_, fun i hi => ?_⟩, fun h' => bandPoint_congr h'.1 h'.2⟩
  · have h₁ := congrArg (· (.inr ⟨⟨a + i, by omega⟩, 0⟩)) h'
    simpa [bandPoint_inr, hi] using h₁
  · have h₁ := congrArg (· (.inl ⟨a + i + 1, by omega⟩)) h'
    simp only [bandPoint_inl] at h₁
    rwa [if_pos (by omega), if_pos (by omega), show a + i + 1 - a - 1 = i by omega] at h₁

/-- The matrix made of two blocks. -/
theorem bandPoint_add (h : ∀ i, i + 1 = m → 0 < m' → Q i = 0) :
    bandPoint N a (m + m') P Q = bandPoint N a m P Q +
      bandPoint N (a + m) m' (fun i => P (m + i)) fun i => Q (m + i) := by
  ext κ
  rw [PiLp.add_apply]
  rcases κ with i | k
  · simp only [bandPoint_inl]
    rcases lt_trichotomy (i : ℕ) (a + m) with hi | hi | hi
    · rw [if_neg (c := a + m < i ∧ _) (by omega), add_zero]
      exact if_congr (by omega) rfl rfl
    · rw [if_neg (c := a + m < i ∧ _) (by omega), if_neg (c := a < i ∧ i < a + m) (by omega),
        add_zero]
      split_ifs with h₁
      · exact h _ (by omega) (by omega)
      · rfl
    · rw [if_neg (c := a < i ∧ i < a + m) (by omega), zero_add,
        show m + (i - (a + m) - 1) = i - a - 1 by omega]
      exact if_congr (by omega) rfl rfl
  · simp only [bandPoint_inr]
    rcases lt_or_ge (k.1 : ℕ) (a + m) with hk | hk
    · rw [if_neg (c := a + m ≤ k.1 ∧ _) (by omega), add_zero]
      exact if_congr (by omega) rfl rfl
    · rw [if_neg (c := a ≤ k.1 ∧ k.1 < a + m) (by omega), zero_add,
        show m + (k.1 - (a + m)) = k.1 - a by omega]
      exact if_congr (by omega) rfl rfl

/-- A sum over the levels from `a` to `a + m`. -/
theorem sum_ite_level (h : a + m ≤ N) (f : ℕ → ℝ) :
    ∑ i : Fin N, (if a ≤ i ∧ i < a + m then f (i - a) else 0) = ∑ i ∈ range m, f i := by
  rw [Fin.sum_univ_eq_sum_range fun i => if a ≤ i ∧ i < a + m then f (i - a) else 0, ← sum_filter]
  have h' : ({i ∈ range N | a ≤ i ∧ i < a + m} : Finset ℕ) = Ico a (a + m) := by
    ext i
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [h', sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  exact sum_congr rfl fun i _ => by rw [Nat.add_sub_cancel_left]

theorem inner_bandPoint (h : a + m ≤ N) :
    ⟪bandPoint N a m P Q, bandPoint N a m P' Q'⟫_ℝ =
      ∑ i ∈ range m, P i * P' i + ∑ i ∈ range (m - 1), Q i * Q' i := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type, add_comm, Fintype.sum_sigma]
  have h₁ : ∑ i : Fin N, (if a < i ∧ i < a + m then Q (i - a - 1) * Q' (i - a - 1) else 0) =
      ∑ i ∈ range (m - 1), Q i * Q' i := by
    rcases m with _ | m
    · exact sum_eq_zero fun i _ => if_neg (by omega)
    · rw [Nat.add_sub_cancel, ← sum_ite_level (N := N) (a := a + 1) (m := m) (by omega)
        fun i => Q i * Q' i]
      refine sum_congr rfl fun i _ => ?_
      rw [Nat.sub_sub]
      exact if_congr (by omega) rfl rfl
  rw [← sum_ite_level h fun i => P i * P' i, ← h₁]
  refine congrArg₂ _ (sum_congr rfl fun i _ => ?_) (sum_congr rfl fun i _ => ?_)
  · rw [Fin.sum_univ_one, bandPoint_inr, bandPoint_inr]
    split_ifs <;> simp [mul_comm]
  · rw [bandPoint_inl, bandPoint_inl]
    split_ifs <;> simp [mul_comm]

section Derivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {P Q : E → ℕ → ℝ}

/-- The derivative of a coordinate is the coordinate of the derivative. -/
theorem fderiv_apply_coordinate {κ : Type*} [Fintype κ] {f : E → EuclideanSpace ℝ κ}
    (hf : DifferentiableAt ℝ f x) (i : κ) (δ : E) :
    fderiv ℝ (fun p => f p i) x δ = fderiv ℝ f x δ i :=
  congrArg (· δ) ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hf.hasFDerivAt).fderiv

theorem contDiffOn_bandPoint {s : Set E} (hP : ∀ i < m, ContDiffOn ℝ ∞ (fun p => P p i) s)
    (hQ : ∀ i, i + 1 < m → ContDiffOn ℝ ∞ (fun p => Q p i) s) :
    ContDiffOn ℝ ∞ (fun p => bandPoint N a m (P p) (Q p)) s := by
  refine contDiffOn_euclidean.mpr fun κ => ?_
  rcases κ with i | k
  · simp only [bandPoint_inl]
    split_ifs with hi
    · exact hQ _ (by omega)
    · exact contDiffOn_const
  · simp only [bandPoint_inr]
    split_ifs with hk
    · exact hP _ (by omega)
    · exact contDiffOn_const

theorem fderiv_bandPoint (hP : ∀ i < m, DifferentiableAt ℝ (fun p => P p i) x)
    (hQ : ∀ i, i + 1 < m → DifferentiableAt ℝ (fun p => Q p i) x) (δ : E) :
    fderiv ℝ (fun p => bandPoint N a m (P p) (Q p)) x δ =
      bandPoint N a m (fun i => fderiv ℝ (fun p => P p i) x δ)
        fun i => fderiv ℝ (fun p => Q p i) x δ := by
  have h (κ) : DifferentiableAt ℝ (fun p => bandPoint N a m (P p) (Q p) κ) x := by
    rcases κ with i | k
    · simp only [bandPoint_inl]
      split_ifs with hi
      · exact hQ _ (by omega)
      · exact differentiableAt_const _
    · simp only [bandPoint_inr]
      split_ifs with hk
      · exact hP _ (by omega)
      · exact differentiableAt_const _
  ext κ
  rw [← fderiv_apply_coordinate (differentiableAt_euclidean.mpr h)]
  rcases κ with i | k
  · simp only [bandPoint_inl]
    split_ifs with hi
    · rfl
    · simp
  · simp only [bandPoint_inr]
    split_ifs with hk
    · rfl
    · simp

end Derivative

end StatementNotions.KhovanovFlow
