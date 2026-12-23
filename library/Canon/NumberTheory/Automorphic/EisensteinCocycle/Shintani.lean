import Mathlib.Data.Sign.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.MetricSpace.Pseudo.Defs

open Matrix Filter Topology

namespace Shintani

variable {n : ℕ}

/-- The open simplicial cone `C(v_0, …, v_{n-1}) = {∑ tᵢ vᵢ : tᵢ > 0 for all i}` in `ℝⁿ` spanned
by the vectors `v i`. All coefficients are strictly positive, so no face of the cone is included.
See more: Charollois–Dasgupta–Greenberg, Integral Eisenstein cocycles on `GL_n`, II: Shintani's
method, Comment. Math. Helv. 90 (2015) 435–477, §§2–3.
Catalogue: nt-def-shintani-cocycle. -/
def openCone (v : Fin n → Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | ∃ t : Fin n → ℝ, (∀ i, 0 < t i) ∧ ∑ i, t i • v i = x}

/-- Colmez's perturbation of the open cone `C(v)` in the direction `Q ∈ ℝⁿ`: the points `x` such
that `x + εQ` lies in `C(v)` for every sufficiently small `ε > 0`. The perturbation decides which
boundary points count as points of the cone; `Q = 0` gives the open cone itself.
See more: Charollois–Dasgupta–Greenberg, Integral Eisenstein cocycles on GL_n, II: Shintani's
method, Comment. Math. Helv. 90 (2015) 435–477, §§2–3.
Catalogue: nt-def-shintani-cocycle. -/
def perturbedCone (Q : Fin n → ℝ) (v : Fin n → Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ᶠ ε in 𝓝[>] (0 : ℝ), x + ε • Q ∈ openCone v}

/-- The signed, `Q`-perturbed characteristic function `1_Q(v_0, …, v_{n-1}) : ℝⁿ → ℤ` of the
Shintani cone spanned by the rational vectors `v i`. It equals `sign det(v_0, …, v_{n-1})` on the
perturbed cone and `0` off it, so it is identically zero when the vectors are linearly dependent.
See more: Charollois–Dasgupta–Greenberg, Integral Eisenstein cocycles on GL_n, II: Shintani's method,
Comment. Math. Helv. 90 (2015) 435–477, §§2–3.
Catalogue: nt-def-shintani-cocycle. -/
noncomputable def perturbedConeIndicator (Q : Fin n → ℝ) (v : Fin n → Fin n → ℚ) :
    (Fin n → ℝ) → ℤ :=
  Set.indicator (perturbedCone Q fun i j => (v i j : ℝ))
    fun _ => ((SignType.sign (Matrix.of v).det : SignType) : ℤ)

/-- Hill's perturbation of the first column of `A ∈ GL_n(ℚ)` by the later ones: the vector
`A (1, δ, δ², …, δ^{n−1})ᵀ = A e_1 + δ A e_2 + ⋯ + δ^{n−1} A e_n`. At `δ = 0` it is the first
column `A e_1`.
See more: Charollois–Dasgupta–Greenberg, Integral Eisenstein cocycles on GL_n, II: Shintani's method,
Comment. Math. Helv. 90 (2015) 435–477, §2; P. Hill, Shintani cocycles on
GL_n, Bull. London Math. Soc. 39 (2007).
Catalogue: nt-def-shintani-cocycle. -/
def hillColumn (δ : ℚ) (A : GL (Fin n) ℚ) : Fin n → ℚ :=
  (A : Matrix (Fin n) (Fin n) ℚ) *ᵥ fun j => δ ^ (j : ℕ)

open Classical in
/-- The Shintani cochain: the homogeneous `(n−1)`-cochain on `GL_n(ℚ)` sending `(A_0, …, A_{n-1})`
to the signed `Q`-perturbed characteristic function `1_Q(A_0 e_1, …, A_{n-1} e_1)` of the cone
spanned by the first columns, viewed as a `ℤ`-valued function on `ℝⁿ`, with the ties that `Q`
leaves broken by Hill's perturbation of the first columns by the later ones, at a rate that
depends on the position. Its value at `x` is the value, for all sufficiently small `ε > 0`, of
the value, for all sufficiently small `δ > 0`, of `sign det(w) · 1[x + εQ ∈ C(w)]`
(`perturbedConeIndicator 0 w`, the open cone), where `w_i = A_i u(δ_i)`,
`u(t) = (1, t, …, t^{n−1})ᵀ` and `δ_i = δ^{n^i}` (that value is `1`, `−1` or `0`).
The limit in `δ` is the inner one, so Colmez's `εQ` is the larger infinitesimal: it decides every
boundary point that it moves off the faces of the cone of the first columns, and on a tuple with
independent first columns and `Q` on none of their faces the cochain is `1_Q(A_0 e_1, …)`.
Hill's `δ` decides only what `x + εQ` leaves undecided (dependent first columns, `Q` on a face).
The rates `δ_0 ≫ δ_1 ≫ ⋯` realise the iterated limit `δ_{n−1} → 0`, then `δ_{n−2} → 0`, …, so
the perturbed columns are independent for every tuple of invertible matrices, `(1, −1)` included.
See more: Charollois–Dasgupta–Greenberg, Integral Eisenstein cocycles on GL_n, II: Shintani's method,
Comment. Math. Helv. 90 (2015) 435–477, §§2–3; P. Hill, Shintani cocycles
on GL_n, Bull. London Math. Soc. 39 (2007).
Catalogue: nt-def-shintani-cocycle. -/
noncomputable def cochain [NeZero n] (Q : Fin n → ℝ) (A : Fin n → GL (Fin n) ℚ) :
    (Fin n → ℝ) → ℤ := fun x =>
  if ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℚ),
      perturbedConeIndicator 0 (fun i => hillColumn (δ ^ n ^ (i : ℕ)) (A i)) (x + ε • Q) = 1
  then 1
  else if ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℚ),
      perturbedConeIndicator 0 (fun i => hillColumn (δ ^ n ^ (i : ℕ)) (A i)) (x + ε • Q) = -1
  then -1 else 0

/-- The Shintani cocycle: the Shintani cochain `(A_0, …, A_{n-1}) ↦ 1_Q(A_0 e_1, …, A_{n-1} e_1)`
(boundary decided by Colmez's perturbation `Q`, the ties it leaves by Hill's perturbation of the
first columns by the later ones, as in `cochain`) read in `ℤ`-valued functions on `ℝⁿ` modulo the
constant functions.
See more: Charollois–Dasgupta–Greenberg, Integral Eisenstein cocycles on GL_n, II: Shintani's
method, Comment. Math. Helv. 90 (2015) 435–477, §§2–3.
Catalogue: nt-def-shintani-cocycle. -/
noncomputable def cocycle [NeZero n] (Q : Fin n → ℝ) (A : Fin n → GL (Fin n) ℚ) :
    ((Fin n → ℝ) → ℤ) ⧸ (ℤ ∙ (1 : (Fin n → ℝ) → ℤ)) :=
  Submodule.Quotient.mk (cochain Q A)

end Shintani
