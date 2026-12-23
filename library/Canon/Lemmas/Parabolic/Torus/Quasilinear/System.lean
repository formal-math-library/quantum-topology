/-
Quasilinear systems on the torus whose principal part differentiates along given vector fields.
-/
import Canon.Lemmas.Parabolic.Torus.Basic

/-!
# Quasilinear systems on the torus

The unknown is a tuple `U : Fin m → (Fin d → ℝ) → ℝ` of functions with period one in every
variable. Given periodic vector fields `X a`, the evolution equation is

`∂ U_i / ∂t = ∑_{a b} A_ab(t, x, U) X_a (X_b U_i) + f_i(t, x, U, X U)`,

with `A` symmetric and positive definite at each point and `f` an arbitrary smooth function. The
vector fields need not span, so the system may be degenerate parabolic: derivatives enter only
along the fields, and the dissipation of the energy controls exactly these.

This file fixes the operator and the sums used in the estimates:

* `Parabolic.alongField`, `Parabolic.alongFields`: the derivatives `X f`, `X_a X_b f`.
* `Parabolic.jet`, `Parabolic.fieldJet`: pointwise sums of `|∂^l f|`, and of `|X_a ∂^l f|`.
* `Parabolic.ip`, `Parabolic.fieldSob`: the inner product whose square is `sob`, and the
  dissipation.
* `Parabolic.QuasilinearSystem`, `Parabolic.QuasilinearSystem.rhs`, `Parabolic.QuasilinearSystem.IsAdmissible`,
  `Parabolic.QuasilinearSystem.IsSolutionOn`.
-/

open scoped ContDiff Topology
open MeasureTheory Set

noncomputable section

namespace Parabolic

variable {d m L : ℕ}

/-- The derivative `X f` of a function along a vector field. -/
def alongField (X : (Fin d → ℝ) → Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  fun x => fderiv ℝ f x (X x)

/-- The second derivative `X (Y f)` along two vector fields. -/
def alongFields (X Y : (Fin d → ℝ) → Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  alongField X (alongField Y f)

/-- The pointwise sum of the absolute values of the partial derivatives up to order `k`, by
recursion on `k` as for `sob`. -/
def jet : ℕ → ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ
  | 0, f, x => |f x|
  | k + 1, f, x => |f x| + ∑ i, jet k (pd i f) x

/-- The pointwise sum of `|X_a ∂^l f|` over the fields and the partial derivatives up to order
`k`. -/
def fieldJet (X : Fin L → (Fin d → ℝ) → Fin d → ℝ) :
    ℕ → ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ
  | 0, f, x => ∑ a, |alongField (X a) f x|
  | k + 1, f, x => (∑ a, |alongField (X a) f x|) + ∑ i, fieldJet X k (pd i f) x

/-- The inner product over the cube of order `k`, by recursion; on the diagonal it is `sob`. -/
def ip : ℕ → ((Fin d → ℝ) → ℝ) → ((Fin d → ℝ) → ℝ) → ℝ
  | 0, f, h => ∫ x in cube d, f x * h x
  | k + 1, f, h => (∫ x in cube d, f x * h x) + ∑ i, ip k (pd i f) (pd i h)

/-- The dissipation of order `k`: the integrals of `(X_a ∂^l f)²` summed as in `sob`. -/
def fieldSob (X : Fin L → (Fin d → ℝ) → Fin d → ℝ) : ℕ → ((Fin d → ℝ) → ℝ) → ℝ
  | 0, f => ∑ a, ∫ x in cube d, alongField (X a) f x ^ 2
  | k + 1, f => (∑ a, ∫ x in cube d, alongField (X a) f x ^ 2) + ∑ i, fieldSob X k (pd i f)

/-- The coefficients of a quasilinear system for `m` functions on the `d`-torus with `L` vector
fields. -/
structure QuasilinearSystem (d m L : ℕ) where
  /-- The vector fields. -/
  X : Fin L → (Fin d → ℝ) → Fin d → ℝ
  /-- The coefficients of the principal part, of the time, the point and the value. -/
  A : ℝ → (Fin d → ℝ) → (Fin m → ℝ) → Fin L → Fin L → ℝ
  /-- The lower order part, of the time, the point, the value and the derivatives along fields. -/
  f : ℝ → (Fin d → ℝ) → (Fin m → ℝ) → (Fin L → Fin m → ℝ) → Fin m → ℝ

namespace QuasilinearSystem

variable (S : QuasilinearSystem d m L)

/-- The right hand side of the system at the time `t` on a tuple of functions. -/
def rhs (t : ℝ) (U : Fin m → (Fin d → ℝ) → ℝ) (i : Fin m) : (Fin d → ℝ) → ℝ :=
  fun x => (∑ a, ∑ b, S.A t x (fun j => U j x) a b * alongFields (S.X a) (S.X b) (U i) x) +
    S.f t x (fun j => U j x) (fun a j => alongField (S.X a) (U j) x) i

/-- The coefficients are smooth and periodic, and the principal part is symmetric and positive
definite at each time, point and value. -/
structure IsAdmissible : Prop where
  contDiff_X : ∀ a, ContDiff ℝ ∞ (S.X a)
  periodic_X : ∀ a x p, S.X a (x + Pi.single p 1) = S.X a x
  contDiff_A : ∀ a b,
    ContDiff ℝ ∞ (fun z : ℝ × (Fin d → ℝ) × (Fin m → ℝ) => S.A z.1 z.2.1 z.2.2 a b)
  periodic_A : ∀ t x p u, S.A t (x + Pi.single p 1) u = S.A t x u
  symm_A : ∀ t x u a b, S.A t x u a b = S.A t x u b a
  pos_A : ∀ t x u (ξ : Fin L → ℝ), ξ ≠ 0 → 0 < ∑ a, ∑ b, S.A t x u a b * ξ a * ξ b
  contDiff_f : ∀ i, ContDiff ℝ ∞
    (fun z : ℝ × (Fin d → ℝ) × (Fin m → ℝ) × (Fin L → Fin m → ℝ) =>
      S.f z.1 z.2.1 z.2.2.1 z.2.2.2 i)
  periodic_f : ∀ t x p u q, S.f t (x + Pi.single p 1) u q = S.f t x u q

/-- A smooth periodic solution on the closed slab over `[a, b]`, one-sided at both ends. -/
structure IsSolutionOn (a b : ℝ) (U : ℝ → Fin m → (Fin d → ℝ) → ℝ) : Prop where
  contDiffOn : ∀ i,
    ContDiffOn ℝ ∞ (fun p : ℝ × (Fin d → ℝ) => U p.1 i p.2) (Icc a b ×ˢ univ)
  periodic : ∀ t ∈ Icc a b, ∀ i, IsPeriodic (U t i)
  equation : ∀ t ∈ Icc a b, ∀ i x,
    HasDerivWithinAt (fun s => U s i x) (S.rhs t (U t) i x) (Icc a b) t

end QuasilinearSystem

/-- The energy of order `k` of a tuple. -/
def sobTuple (k : ℕ) (U : Fin m → (Fin d → ℝ) → ℝ) : ℝ :=
  ∑ i, sob k (U i)

/-- The jet of order `k` of a tuple. -/
def jetTuple (k : ℕ) (U : Fin m → (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ i, jet k (U i) x

end Parabolic
