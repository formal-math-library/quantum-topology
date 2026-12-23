import Mathlib.Algebra.Field.Rat

noncomputable section

section AkiyamaTanigawa

variable {R : Type*} [Ring R]

/-- The Akiyama–Tanigawa table of a seed sequence `a`. Row `0` is `a`, and row `n + 1` is
given by `aₙ₊₁,ₘ = (m + 1) (aₙ,ₘ - aₙ,ₘ₊₁)`. The table is defined over any ring, which is wider
than the source.
See more: stein-modular-forms-computational, §2.7, unnumbered remark (after Kaneko, 2000).
Catalogue: nt-con-akiyama-tanigawa-algorithm. -/
def akiyamaTanigawa (a : ℕ → R) : ℕ → ℕ → R
  | 0 => a
  | n + 1 => fun m => ((m : R) + 1) * (akiyamaTanigawa a n m - akiyamaTanigawa a n (m + 1))

end AkiyamaTanigawa

/-- The Akiyama–Tanigawa algorithm for Bernoulli numbers. Seed the table with `1 / (m + 1)`
and read off the entry `aₙ,₀` of its first column. The output has the convention `B₁ = +1/2`
(Mathlib's `bernoulli'`).
See more: stein-modular-forms-computational, §2.7, unnumbered remark (after Kaneko, 2000).
Catalogue: nt-con-akiyama-tanigawa-algorithm. -/
def akiyamaTanigawaBernoulli (n : ℕ) : ℚ :=
  akiyamaTanigawa (fun m : ℕ => 1 / ((m : ℚ) + 1)) n 0

/-- The solution `(uₙ)` over `ℚ` of Apéry's recursion
`(n + 1)³ uₙ₊₁ = (34n³ + 51n² + 27n + 5) uₙ - n³ uₙ₋₁` (`n ≥ 1`), with initial values `u₀`
and `u₁`.
See more: zagier-elliptic-modular-forms-123, eq. (75), p. 64.
Catalogue: nt-con-ap-ry-numbers. -/
def aperySolution (u₀ u₁ : ℚ) : ℕ → ℚ
  | 0 => u₀
  | 1 => u₁
  | n + 2 =>
    ((34 * ((n : ℚ) + 1) ^ 3 + 51 * ((n : ℚ) + 1) ^ 2 + 27 * ((n : ℚ) + 1) + 5) *
        aperySolution u₀ u₁ (n + 1) - ((n : ℚ) + 1) ^ 3 * aperySolution u₀ u₁ n) /
      ((n : ℚ) + 2) ^ 3

/-- Apéry's sequence `aₙ = 1, 5, 73, 1445, …`: the solution of Apéry's recursion with
`a₀ = 1` and `a₁ = 5` (the Apéry numbers).
See more: zagier-elliptic-modular-forms-123, eq. (75), p. 64.
Catalogue: nt-con-ap-ry-numbers. -/
def aperyA : ℕ → ℚ :=
  aperySolution 1 5

/-- Apéry's sequence `bₙ = 0, 6, 351/4, 62531/36, …`: the solution of Apéry's recursion with
`b₀ = 0` and `b₁ = 6`.
See more: zagier-elliptic-modular-forms-123, eq. (75), p. 64.
Catalogue: nt-con-ap-ry-numbers. -/
def aperyB : ℕ → ℚ :=
  aperySolution 0 6

end

/-- Row `0` of the Akiyama–Tanigawa table is the seed.
See more: stein-modular-forms-computational, §2.7, unnumbered remark.
Catalogue: nt-con-akiyama-tanigawa-algorithm. -/
@[simp] theorem akiyamaTanigawa_zero {R : Type*} [Ring R] (a : ℕ → R) :
    akiyamaTanigawa a 0 = a := rfl

/-- The Akiyama–Tanigawa step `aₙ₊₁,ₘ = (m + 1) (aₙ,ₘ - aₙ,ₘ₊₁)`.
See more: stein-modular-forms-computational, §2.7, unnumbered remark.
Catalogue: nt-con-akiyama-tanigawa-algorithm. -/
@[simp] theorem akiyamaTanigawa_succ {R : Type*} [Ring R] (a : ℕ → R) (n m : ℕ) :
    akiyamaTanigawa a (n + 1) m =
      ((m : R) + 1) * (akiyamaTanigawa a n m - akiyamaTanigawa a n (m + 1)) := rfl

/-- The initial values of a solution of Apéry's recursion.
See more: zagier-elliptic-modular-forms-123, eq. (75), p. 64.
Catalogue: nt-con-ap-ry-numbers. -/
@[simp] theorem aperySolution_zero (u₀ u₁ : ℚ) : aperySolution u₀ u₁ 0 = u₀ := rfl

/-- The initial values of a solution of Apéry's recursion.
See more: zagier-elliptic-modular-forms-123, eq. (75), p. 64.
Catalogue: nt-con-ap-ry-numbers. -/
@[simp] theorem aperySolution_one (u₀ u₁ : ℚ) : aperySolution u₀ u₁ 1 = u₁ := rfl
