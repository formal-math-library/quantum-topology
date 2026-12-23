/-
Functions in the flat balls that grow along the lines behind the pages.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LinesInBalls

/-!
# Barriers in the flat balls

A barrier is made of functions in the flat balls about the zeros of a plug. We collect what these
functions and their factors satisfy.

## Main definitions

* `SeibergWitten.HeegaardPlug.AlignedField.IsFlatBarrier`: the functions in the flat balls.
* `SeibergWitten.HeegaardPlug.AlignedField.IsBarrierFactor`: their factors.
-/

open Complex Manifold Metric Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- The functions `h j` in the flat balls `φ j` grow along the lines behind the pages. Near the
pages they are products of functions of the time `τ j` and of the number of the line, on the lines
behind the pages they are the square of this number, up to the factors `m j`, and in the balls of
radius `B'` on the handles they are `k` times the function `G`. At the distance `s` from the planes
they are at least one, unless the page is near. -/
structure IsFlatBarrier (N : AlignedField F A H P ν ε δ μ B) (ρ r s B' k : ℝ)
    (φ : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M) (τ : Fin g ⊕ Fin g → ℂ × ℝ → ℝ)
    (e : ℝ → ℝ) (m : Fin g ⊕ Fin g → ℝ → ℝ) (G : EuclideanSpace ℝ (Fin 3) → ℝ)
    (h : Fin g ⊕ Fin g → ℂ × ℝ → ℝ) : Prop where
  contDiffOn (j : Fin g ⊕ Fin g) : ContDiffOn ℝ ∞ (h j) (φ j).source
  eq_page (j : Fin g ⊕ Fin g) (q : ℂ × ℝ) (hq : q ∈ (φ j).source) (ht : τ j q ≤ μ / 64) :
    h j q = m j (τ j q) * e (flatArea (zeroSign j) ρ w q)
  eq_line (j : Fin g ⊕ Fin g) (p : ℂ × ℝ)
    (hp : p ∈ lineDomain (δ / 2) μ (-(δ / 2)) (N.delay j - μ / 2)) :
    h j ((φ j).symm (N.line j p)) = m j p.2 * p.1.im ^ 2
  eq_handle (j : Fin g ⊕ Fin g) (p : EuclideanSpace ℝ (Fin 3)) (hp : p ∈ ball 0 B') :
    h j ((φ j).symm (N.handle j p)) = k * G p
  pos (j : Fin g ⊕ Fin g) (q : ℂ × ℝ) (hq : ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ r ^ 2) (h0 : q.2 ≠ 0) : 0 < h j q
  fderiv_neg (j : Fin g ⊕ Fin g) (q : ℂ × ℝ) (hq : ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ r ^ 2) (h0 : q.2 ≠ 0)
    (hN : φ j q ∉ N.handle j '' closedBall 0 H.core) : fderiv ℝ (h j) q (q.1, -2 * q.2) < 0
  one_le (j : Fin g ⊕ Fin g) (q : ℂ × ℝ) (hq : ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ r ^ 2) (hs : s ≤ |q.2|)
    (hN : ∀ p ∈ lineDomain δ μ (-δ) (N.delay j), N.line j p ≠ φ j q) (ht : μ / 32 ≤ τ j q) :
    1 ≤ h j q
  exists_fderiv_eq (j : Fin g ⊕ Fin g) (q : ℂ × ℝ) (hq : ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ r ^ 2)
    (hs : s ≤ |q.2|) (hN : ∀ p ∈ lineDomain δ μ (-δ) (N.delay j), N.line j p ≠ φ j q)
    (ht : τ j q ≤ μ / 32) : ∃ l, 0 ≤ l ∧ ∀ v, fderiv ℝ (h j) q v =
      (deriv (m j) (τ j q) * e (flatArea (zeroSign j) ρ w q) + l) * fderiv ℝ (τ j) q v +
        m j (τ j q) * deriv e (flatArea (zeroSign j) ρ w q) *
          fderiv ℝ (flatArea (zeroSign j) ρ w) q v

/-- The function `m` of the time behind the pages grows fast enough to be a factor of a barrier at
the zero `j`. -/
structure IsBarrierFactor (N : AlignedField F A H P ν ε δ μ B) (K C : ℝ) (j : Fin g ⊕ Fin g)
    (m : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ m
  eq_div (t : ℝ) (ht : t ≤ 0) : m t = 4 * μ / (4 * μ - t)
  pos (t : ℝ) (ht : t < N.delay j) : 0 < m t ∧ 0 < deriv m t
  le_exp (t : ℝ) (ht : t < N.delay j) : m t ≤ 4 * Real.exp (4 * max t 0 / μ)
  sq_le (t : ℝ) (ht : t < N.delay j) : Real.exp (-2 * max t 0 / μ) * m t ^ 2 ≤ 8 * μ * deriv m t
  turn_mul_le (p : ℂ × ℝ) (hp : |p.1.im| ≤ δ) (ht : p.2 < N.delay j) :
    8 * (N.turn j p).im * m p.2 ^ 2 ≤ K * deriv m p.2
  le_turn_mul (p : ℂ × ℝ) (hp : |p.1.im| ≤ δ) (ht : p.2 ∈ Ioo 0 (N.delay j)) :
    C * K ≤ μ * (N.turn j p).im * deriv m p.2
  sq_mul_turn_mul_le (p : ℂ × ℝ) (hp : |p.1.im| ≤ δ) (ht : p.2 ∈ Ioo 0 (N.delay j)) :
    μ ^ 2 * (N.turn j p).im * deriv m p.2 ≤ K

end SeibergWitten.HeegaardPlug.AlignedField
