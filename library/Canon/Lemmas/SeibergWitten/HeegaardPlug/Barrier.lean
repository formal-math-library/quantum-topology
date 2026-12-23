/-
Functions that grow along the lines behind the pages.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PositiveGrowth

/-!
# Barriers

Behind the pages the lines of an aligned field run to its zeros. There is a function that grows
along them, and that vanishes only on the lines of the curves of the diagram and on the planes of
the handles. Its derivatives across the lines are small compared with its growth, and near the edges
of the pages it is the square of the distance from the curves, up to a factor. So the part of a
current that lies behind the pages can be compared with its part at their edges.

## Main definitions

* `SeibergWitten.HeegaardPlug.AlignedField.edgePoint`: points near the edges of the pages.
* `SeibergWitten.HeegaardPlug.AlignedField.back`: the part of the flat balls behind the pages.
* `SeibergWitten.HeegaardPlug.AlignedField.IsBarrier`: these functions, with a one-form that is
  adapted to them.
-/

open Complex Manifold Metric Set
open SeibergWitten.MovingPath
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- The point `p` of the surface at the time `t` behind the edge of the pages at the zero `j`. -/
def edgePoint (_N : AlignedField F A H P ν ε δ μ B) (j : Fin g ⊕ Fin g) (p : S) (t : ℝ) : S × ℝ :=
  (p, 3 / 2 - zeroSign j * (1 / 2 - ε + t))

/-- The points of the flat balls `φ` of radius `r` that are behind the pages, or at most the time
`ℓ` before their edges. -/
def back (_N : AlignedField F A H P ν ε δ μ B) (r ℓ : ℝ)
    (φ : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M) : Set M :=
  {x | (∃ j, ∃ q : ℂ × ℝ, ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ r ^ 2 ∧ φ j q = x) ∧
    ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε + ℓ) (2 - ε - ℓ) → F.page q ≠ x}

/-- The function `f` grows along the field `N` behind the pages, and its derivatives across the
field are small compared with this growth. It vanishes only on the lines of the points `P j x` with
real `x` and on the planes of the handles. On the lines behind the pages it is the square of the
distance from the curve, up to the factors `m`, and near the edges of the pages it is a function `e`
of this distance, up to the same factors. The one-form `α` has the same derivative as that of `N`,
and it is small where `f` grows slowly. -/
structure IsBarrier (N : AlignedField F A H P ν ε δ μ B) (r δ₀ ℓ : ℝ)
    (φ : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M) (κ K C : ℝ) (e : ℝ → ℝ)
    (m : Fin g ⊕ Fin g → ℝ → ℝ) (f : M → ℝ)
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f
  isSmoothForm : IsSmoothForm (𝓡 3) α
  extDeriv_eq (x : M) : extDeriv (𝓡 3) α x = extDeriv (𝓡 3) N.form x
  contDiff_square : ContDiff ℝ ∞ e
  square_le (y : ℝ) : e y ≤ y ^ 2
  square_eq (y : ℝ) (hy : y ^ 2 ≤ κ) : e y = y ^ 2
  le_square (y : ℝ) (hy : κ ≤ y ^ 2) : κ ≤ e y
  contDiff_factor (j : Fin g ⊕ Fin g) : ContDiff ℝ ∞ (m j)
  factor_eq (j : Fin g ⊕ Fin g) (t : ℝ) (ht : t ≤ 0) : m j t = 4 * μ / (4 * μ - t)
  function_line (j : Fin g ⊕ Fin g) (p : ℂ × ℝ)
    (hp : p ∈ lineDomain δ μ (-ℓ) (N.delay j - μ)) :
    f (N.line j p) = -zeroSign j * m j p.2 * p.1.im ^ 2
  form_line (j : Fin g ⊕ Fin g) (p : ℂ × ℝ) (hp : p ∈ lineDomain δ μ (-ℓ) (N.delay j - μ))
    (v : ℂ × ℝ) : α (N.line j p) (fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) p v) =
      -p.1.im * v.1.re
  turn_mul_le (j : Fin g ⊕ Fin g) (p : ℂ × ℝ)
    (hp : p ∈ lineDomain δ μ (-ℓ) (N.delay j - μ)) :
    8 * (N.turn j p).im * m j p.2 ^ 2 ≤ K * deriv (m j) p.2
  le_turn_mul (j : Fin g ⊕ Fin g) (p : ℂ × ℝ) (hp : p ∈ lineDomain δ μ 0 (N.delay j - μ)) :
    C * K ≤ μ * (N.turn j p).im * deriv (m j) p.2
  sq_mul_turn_mul_le (j : Fin g ⊕ Fin g) (p : ℂ × ℝ)
    (hp : p ∈ lineDomain δ μ 0 (N.delay j - μ)) :
    μ ^ 2 * (N.turn j p).im * deriv (m j) p.2 ≤ K
  page_mem_back (j : Fin g ⊕ Fin g) (z : ℂ) (hz : |z.im| < δ₀) (t : ℝ)
    (ht : t ∈ Icc (-ℓ) (μ / 64)) : N.edgePoint j (P j z) t ∈ F.page.source ∧
      F.page (N.edgePoint j (P j z) t) ∈ N.back (r / 2) ℓ φ
  function_page (j : Fin g ⊕ Fin g) (z : ℂ) (hz : |z.im| < δ₀) (t : ℝ)
    (ht : t ∈ Icc (-ℓ) (μ / 64)) :
    f (F.page (N.edgePoint j (P j z) t)) = -zeroSign j * m j t * e z.im
  form_page (j : Fin g ⊕ Fin g) (z : ℂ) (hz : |z.im| < δ₀) (t : ℝ) (ht : t ∈ Icc (-ℓ) (μ / 64))
    (v : ℂ) (s : ℝ) : α (F.page (N.edgePoint j (P j z) t)) (fun _ =>
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page (N.edgePoint j (P j z) t)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z v, s)) = -z.im * v.re
  isPositiveAt (x : M) (hx : x ∈ N.back r ℓ φ) :
    IsPositiveAt (N.field x) (N.gradient f x) (K • N.field x)
  dotProduct_pos (x : M) (hx : x ∈ N.back r ℓ φ) (h : f x ≠ 0) :
    0 < N.gradient f x ⬝ᵥ N.field x
  exists_eq_of_eq_zero (x : M) (hx : x ∈ N.back r ℓ φ) (h : f x = 0) :
    ∃ j, (∃ p ∈ lineDomain δ μ (-δ) (N.delay j), p.1.im = 0 ∧ N.line j p = x) ∨
      ∃ q ∈ ball 0 B, q 2 = 0 ∧ N.handle j q = x
  exists_isPositiveAt : ∃ C' : ℝ, ∀ x ∈ N.back r ℓ φ, ∀ s ∈ ({-1, 1} : Set ℝ),
    IsPositiveAt (N.field x) (C' • N.gradient f x + s • fun k => α x fun _ => N.frame k x)
      (C' • N.field x)
  exists_abs_le : ∃ C' : ℝ, ∀ x, |f x| ≤ C' * (N.field x ⬝ᵥ N.field x) ∧
    ∀ k, |α x fun _ => N.frame k x| ≤ C' * (N.field x ⬝ᵥ N.field x)

end SeibergWitten.HeegaardPlug.AlignedField
