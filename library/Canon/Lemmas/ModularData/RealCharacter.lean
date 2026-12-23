import Canon.Lemmas.ModularData.FormalCodegree
import Canon.Lemmas.ModularData.PremodularData

/-!
# The codegree of a real character of complex modular data

Let `N`, `S`, `d` be pre-modular data over `ℂ` with an invertible `S`-matrix, and let
`δ : I → ℝ` be a character of the fusion rule `N` (a function with
`δ x * δ y = ∑ z, N x y z * δ z` and `δ one = 1`) that is invariant under the duality.  The
characters of the fusion rule of modular data are the rows `z ↦ S j z / d j` of the `S`-matrix,
and the sum `∑ z, (S j z / d j) * (S j (dual z) / d j)` over a row is `(∑ x, d x ^ 2) / d j ^ 2`.
So the sum of the squares of the values of `δ` is `(∑ x, d x ^ 2) / d j ^ 2` for some label `j`
(`ModularData.IsPremodularData.exists_sum_sq_eq_div`).

For the Frobenius–Perron dimensions `δ` of the classes of simple objects of a modular category
this says that the Frobenius–Perron dimension of the category is a quotient `D² / d_j²`.
-/

namespace ModularData

variable {I : Type*} [Fintype I] [DecidableEq I] {N : I → I → I → ℕ} {dual : I → I} {one : I}
  {S : Matrix I I ℂ} {d θ : I → ℂ}

/-- **The codegree of a real character of complex modular data.**  For pre-modular data over
`ℂ` with an invertible `S`-matrix, a real character `δ` of the fusion rule that is invariant
under the duality is a row `z ↦ S j z / d j` of the `S`-matrix, so the sum of the squares of
its values is `(∑ x, d x ^ 2) / d j ^ 2` for some label `j`. -/
theorem IsPremodularData.exists_sum_sq_eq_div (h : IsPremodularData N dual one S d θ)
    (hdet : IsUnit S.det) {δ : I → ℝ} (hδ : ∀ x y, δ x * δ y = ∑ z, (N x y z : ℝ) * δ z)
    (hδ1 : δ one = 1) (hδdual : ∀ x, δ (dual x) = δ x) :
    ∃ j : I, ((∑ x, δ x ^ 2 : ℝ) : ℂ) = (∑ x, d x ^ 2) / d j ^ 2 := by
  -- the character, read in `ℂ`
  have hψ : ∀ x y : I, ((δ x : ℝ) : ℂ) * ((δ y : ℝ) : ℂ) =
      ∑ z, (N x y z : ℂ) * ((δ z : ℝ) : ℂ) := by
    intro x y
    have h1 := congrArg Complex.ofReal (hδ x y)
    push_cast at h1
    exact h1
  have hψ0 : (fun z : I => ((δ z : ℝ) : ℂ)) ≠ 0 := by
    intro h0
    have h1 := congrFun h0 one
    simp only [Pi.zero_apply, Complex.ofReal_eq_zero] at h1
    rw [hδ1] at h1
    exact one_ne_zero h1
  -- is a row of the `S`-matrix
  obtain ⟨j, hj⟩ := exists_eq_S_div_of_mul_eq_sum (M := N) (dualJ := dual) (S := S) (dJ := d)
    hdet h.hdual h.hfrob h.hcomm h.hS h.hd hψ hψ0
  -- whose sum of squares is `(∑ x, d x ^ 2) / d j ^ 2`
  have hsum := sum_S_div_mul_S_dual_div (M := N) (dualJ := dual) (oneJ := one) (S := S)
    (dJ := d) hdet h.hdual h.hN1 h.hfrob h.hcomm h.hS h.hsymm h.hone h.hSdual h.hd h.hddual
    h.hd1 j
  refine ⟨j, ?_⟩
  rw [← hsum]
  push_cast
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← hj z, ← hj (dual z), hδdual z, sq]

end ModularData
