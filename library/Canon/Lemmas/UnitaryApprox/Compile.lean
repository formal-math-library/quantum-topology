import Canon.Lemmas.UnitaryApprox.CompileExp

/-!
# Words for special unitary matrices, computed in polynomial time

Let finitely many letters have unitary matrices, closed under the adjoint, whose words of
determinant one approximate every special unitary matrix, and let the entries of these matrices
be approximated in polynomial time (`UnitaryApprox.IsApproxComputable`). Then every special
unitary matrix `U` with entries approximated in polynomial time has words `comp m`, computed in
time polynomial in `m`, whose matrices lie within Frobenius distance `1 / m` of `U`
(`UnitaryApprox.exists_polyTime_word_of_base`, and `UnitaryApprox.exists_polyTime_word` for
letters with determinants of finite order that generate a dense subgroup).

Both statements are corollaries of the statements with the accuracy `2 ^ (-m)` of
`Canon.Lemmas.UnitaryApprox.CompileExp`, with the same words, since `2 ^ (-m) ≤ 1 / m`.
-/

open Complexity Complexity.PCode Matrix

namespace UnitaryApprox

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Words for special unitary matrices in polynomial time.** Let finitely many letters `a` have
unitary matrices `M a`, let `inv` invert letters, let the words of determinant one approximate
every special unitary matrix, and let every entry of every `M a` be approximated in polynomial
time. Then for every special unitary matrix `U` whose entries are approximated in polynomial
time there are words `comp m`, computed in time polynomial in `m` (given in unary), such that
the matrix of `comp m` is within Frobenius distance `1 / m` of `U`. This is a corollary of
`UnitaryApprox.exists_polyTime_word_exp_of_base`, whose words are within `2 ^ (-m)` of `U`. -/
theorem exists_polyTime_word_of_base {α : Type} [PCode α] [Finite α] [Nontrivial ι]
    (M : α → Matrix ι ι ℂ) (hM : ∀ a, M a ∈ Matrix.unitaryGroup ι ℂ) (inv : α → α)
    (hinv : ∀ a, M (inv a) = star (M a))
    (hbase : ∀ U ∈ Matrix.specialUnitaryGroup ι ℂ, ∀ ε : ℝ, 0 < ε → ∃ w : List α,
      ((w.map M).prod).det = 1 ∧ ∑ i, ∑ j, Complex.normSq (((w.map M).prod - U) i j) < ε ^ 2)
    (hMc : ∀ a i k, IsApproxComputable (M a i k)) {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.specialUnitaryGroup ι ℂ) (hUc : ∀ i k, IsApproxComputable (U i k)) :
    ∃ comp : ℕ → List α, PolyTime (fun l : List Unit => comp l.length) ∧
      ∀ m, 1 ≤ m →
        ∑ i, ∑ k, Complex.normSq ((((comp m).map M).prod - U) i k) ≤ 1 / (m : ℝ) ^ 2 := by
  obtain ⟨comp, hcomp, h⟩ := exists_polyTime_word_exp_of_base M hM inv hinv hbase hMc hU hUc
  refine ⟨comp, hcomp, fun m hm => (h m).trans ?_⟩
  have h1 : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self.le
  have h2 : (1 / 2 ^ m : ℝ) ≤ 1 / m :=
    one_div_le_one_div_of_le (Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)) h1
  calc (1 / 2 ^ m : ℝ) ^ 2 ≤ (1 / (m : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    _ = 1 / (m : ℝ) ^ 2 := one_div_pow _ _

/-- **Words for special unitary matrices in polynomial time, for letters with determinants of
finite order.** Let finitely many letters `a` have unitary matrices `M a` whose determinants are
`N`-th roots of unity, let `inv` invert letters, let the closure of the monoid of the matrices of
the words contain the special unitary group, and let every entry of every `M a` be approximated
in polynomial time. Then for every special unitary matrix `U` whose entries are approximated in
polynomial time there are words `comp m`, computed in time polynomial in `m` (given in unary),
such that the matrix of `comp m` is within Frobenius distance `1 / m` of `U`. This is a
corollary of `UnitaryApprox.exists_polyTime_word_exp`, through
`UnitaryApprox.exists_polyTime_word_of_base`. -/
theorem exists_polyTime_word {α : Type} [PCode α] [Finite α] [Nontrivial ι]
    (M : α → Matrix ι ι ℂ) (hM : ∀ a, M a ∈ Matrix.unitaryGroup ι ℂ) (inv : α → α)
    (hinv : ∀ a, M (inv a) = star (M a)) {N : ℕ} (hN : 0 < N) (hdet : ∀ a, (M a).det ^ N = 1)
    (hdense : ∀ U ∈ Matrix.specialUnitaryGroup ι ℂ,
      U ∈ closure (Submonoid.closure (Set.range M) : Set (Matrix ι ι ℂ)))
    (hMc : ∀ a i k, IsApproxComputable (M a i k)) {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.specialUnitaryGroup ι ℂ) (hUc : ∀ i k, IsApproxComputable (U i k)) :
    ∃ comp : ℕ → List α, PolyTime (fun l : List Unit => comp l.length) ∧
      ∀ m, 1 ≤ m →
        ∑ i, ∑ k, Complex.normSq ((((comp m).map M).prod - U) i k) ≤ 1 / (m : ℝ) ^ 2 :=
  exists_polyTime_word_of_base M hM inv hinv
    (fun _ hV _ hε => exists_word_det_eq_one_sum_normSq_lt M hN hdet hdense hV hε) hMc hU hUc

end UnitaryApprox
