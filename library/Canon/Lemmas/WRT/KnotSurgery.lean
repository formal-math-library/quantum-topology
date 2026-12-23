/-
The coloured bracket and the reduced coloured Jones polynomials of a diagram with one component.
-/
import Canon.WRT.Bracket
import Canon.LinkPoly.ColoredJonesRatio
import Canon.Lemmas.LinkPoly.ColoredJones
import Canon.Lemmas.WRT.OddLevelStabilizer

/-!
# Diagrams with one component: coloured brackets and reduced coloured Jones polynomials

For a framed diagram with one component the bracket with the colour `∑_{i ∈ s} ⟨e_i⟩ e_i` is a sum
over the colours `e_i`, each term being a power of the twist factor `μ_i` times the bracket of the
diagram coloured by `e_i`.  The same bracket, divided by its value `⟨e_n⟩` on the round circle and
corrected by the writhe, is the value of the reduced coloured Jones polynomial of colour `n + 1`.
These are the two facts that turn the surgery formula on a diagram of a knot into a sum of values
of coloured Jones polynomials.

## Main results

* `WRT.colouredSum_of_unique`: the coloured bracket of a framed diagram with one component.
* `WRT.eval_coloredJonesRatio`: the value of the reduced coloured Jones polynomial of a diagram
  with one component at a unit of `ℂ`.
* `WRT.lickorish_knot`: at `A = exp(π i / r)` with `r ≥ 3` odd, Lickorish's product
  `⟨μω⟩_U⁻¹ ⟨μω⟩_{U₋}^(sign p) ⟨μω⟩_{D_p}` for a diagram `D` with one component and the framing `p`,
  as a sum of values of the reduced coloured Jones polynomials of `D`.
-/

open Polynomial Finset

namespace WRT

variable {R : Type*} [CommRing R]

/-- In an oriented diagram with at most one component, the linking number of the component with
itself is the writhe of the diagram. -/
theorem _root_.Diagram.PD.linking_eq_writhe_of_subsingleton (D : Diagram.PD) (o : D.Orientation)
    [Subsingleton D.Component] (a b : D.Component) : D.linking o a b = D.writhe o := by
  unfold Diagram.PD.linking Diagram.PD.writhe
  rw [Finset.filter_true_of_mem]
  intro c _
  exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- The coloured bracket of a framed diagram with one component, as a sum over the colours. -/
theorem colouredSum_of_unique (A : Rˣ) (s : Finset ℕ) (D : Diagram.PD) (o : D.Orientation)
    [Unique D.Component] (f : D.Component → ℤ) :
    colouredSum A s D o f = ∑ i ∈ s,
      (Chebyshev.S R i).eval (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ))
        * ((twistFactor A i ^ (f default - D.writhe o) : Rˣ) : R)
        * LinkPoly.multiBracketAt A D (fun _ => Chebyshev.S R i) := by
  unfold colouredSum
  have h : (fun c => twistedColor A s (f c - D.linking o c c))
      = fun _ => twistedColor A s (f default - D.writhe o) := by
    funext c
    rw [Unique.eq_default c, D.linking_eq_writhe_of_subsingleton]
  rw [h]
  unfold twistedColor
  rw [LinkPoly.multiBracketAt_sum_of_unique]

/-- The coloured Jones expression of colour `n + 1` of an oriented diagram with `k` components,
in terms of the twist factor `μ_n` of the colour `e_n`: it is `μ_n ^ (-w) * (-1) ^ (n * k)` times
the bracket of the diagram with every component coloured by `e_n`, where `w` is the writhe. -/
theorem coloredJonesAt_succ (A : Rˣ) (D : Diagram.PD) (o : D.Orientation) (n : ℕ) :
    LinkPoly.coloredJonesAt A D o (n + 1)
      = ((twistFactor A n ^ (-D.writhe o) : Rˣ) : R) * (-1) ^ (n * Fintype.card D.Component)
        * LinkPoly.multiBracketAt A D fun _ => Chebyshev.S R n := by
  rw [LinkPoly.coloredJonesAt_eq_multiBracketAt]
  unfold twistFactor
  have h1 : ((n + 1 : ℕ) : ℤ) - 1 = n := by push_cast; ring
  have h2 : (n + 1) ^ 2 - 1 = n * (n + 2) := by
    have : (n + 1) ^ 2 = n * (n + 2) + 1 := by ring
    omega
  have h3 : ((-1 : Rˣ) ^ n * A⁻¹ ^ (n * (n + 2))) ^ D.writhe o
      = ((-1) ^ n * A ^ (n * (n + 2))) ^ (-D.writhe o) := by
    rw [zpow_neg, ← inv_zpow, mul_inv, ← inv_pow, ← inv_pow, inv_neg_one]
  rw [h1, h2, Nat.add_sub_cancel, h3]

/-- The coloured Jones expression of colour `n + 1` of the round circle is `(-1) ^ n` times the
value `⟨e_n⟩` of the Chebyshev polynomial `e_n` at `-A² - A⁻²`. -/
theorem coloredJonesAt_roundCircle_succ (A : Rˣ) (n : ℕ) :
    LinkPoly.coloredJonesAt A LinkPoly.roundCircle LinkPoly.roundCircleOrientation (n + 1)
      = (-1) ^ n * (Chebyshev.S R n).eval (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)) := by
  have h := LinkPoly.coloredJonesSum_of_numCrossings_eq_zero A LinkPoly.roundCircle
    LinkPoly.roundCircleOrientation rfl (n + 1)
  have h1 : ((n + 1 : ℕ) : ℤ) - 1 = n := by push_cast; ring
  have h2 : -((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ) = -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 := by
    rw [← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  rw [h2]
  rw [h1, Nat.add_sub_cancel] at h
  have h3 : LinkPoly.roundCircle.loops = 1 := rfl
  rw [h3, pow_one] at h
  rw [← h]
  rw [LinkPoly.coloredJonesAt_eq_multiBracketAt]
  unfold LinkPoly.multiBracketAt
  rw [h1, Nat.add_sub_cancel]

/-- The value at a unit `A` of a field of characteristic zero of the reduced coloured Jones
polynomial of colour `n + 1` of an oriented diagram with one component: if `⟨e_n⟩ ≠ 0` at `A`, it
is `μ_n ^ (-w) ⟨e_n⟩_D / ⟨e_n⟩`, where `w` is the writhe of the diagram, `μ_n` the twist factor of
`e_n` and `⟨e_n⟩_D` the bracket of the diagram coloured by `e_n`. -/
theorem eval_coloredJonesRatio {L : Type} [Field L] [CharZero L] (A : Lˣ) (P : Diagram.PD)
    (op : P.Orientation) (hcard : Fintype.card P.Component = 1) (n : ℕ)
    (h : (Chebyshev.S L n).eval (-((A ^ 2 : Lˣ) : L) - ((A ^ 2)⁻¹ : Lˣ)) ≠ 0) :
    RatFunc.eval (algebraMap ℚ L) (A : L) (LinkPoly.coloredJonesRatio P op (n + 1))
      = ((twistFactor A n ^ (-P.writhe op) : Lˣ) : L)
        * LinkPoly.multiBracketAt A P (fun _ => Chebyshev.S L n)
        / (Chebyshev.S L n).eval (-((A ^ 2 : Lˣ) : L) - ((A ^ 2)⁻¹ : Lˣ)) := by
  have hs : ((-1 : L) ^ n) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  unfold LinkPoly.coloredJonesRatio
  rw [LinkPoly.eval_toRatFunc_div A _ _ (by
      rw [LinkPoly.eval₂_coloredJones, coloredJonesAt_roundCircle_succ]
      exact mul_ne_zero hs h),
    LinkPoly.eval₂_coloredJones, LinkPoly.eval₂_coloredJones, coloredJonesAt_succ,
    coloredJonesAt_roundCircle_succ, hcard, mul_one]
  field_simp

/-- Lickorish's product on a framed diagram with one component, at a unit `A` of `ℂ` equal to
`exp(π i / r)` with `r ≥ 3` odd and with `μ = sin(2π/r) / √r`: for a diagram `P` with one component
and the framing `p`, the product `⟨μω⟩_U⁻¹ ⟨μω⟩_{U₋}^(sign p) ⟨μω⟩_{P_p}` equals
`(2/r) exp(-sign(p) (-3/r - (r+1)/4) π i) ∑_n sin²(2(n+1)π/r) (-A)^(p(n²+2n)) J_(n+1)(P)`, the sum
over `0 ≤ n ≤ r - 2`, where `J_(n+1)(P)` is the value at `A` of the reduced coloured Jones
polynomial of colour `n + 1` of the diagram. -/
theorem lickorish_knot {r : ℕ} (hr : Odd r) (h3 : 3 ≤ r) (A : ℂˣ)
    (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / r)) (P : Diagram.PD) (op : P.Orientation)
    (hcard : Fintype.card P.Component = 1) (p : ℤ) :
    (((Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ)
          * colouredStabilizer A (range (r - 1)) 0)⁻¹
        * (((Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ)
          * colouredStabilizer A (range (r - 1)) (-1)) ^ Int.sign p
        * (((Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ)
          * colouredSum A (range (r - 1)) P op (fun _ => p))
      = 2 / r * Complex.exp (-(Int.sign p : ℂ) * (-3 / r - (r + 1) / 4) * Real.pi * Complex.I)
        * ∑ n ∈ range (r - 1), (Real.sin (2 * (n + 1) * Real.pi / r) : ℂ) ^ 2
            * (-Complex.exp (Real.pi * Complex.I / r)) ^ (p * ((n : ℤ) ^ 2 + 2 * n))
            * RatFunc.eval (algebraMap ℚ ℂ) (Complex.exp (Real.pi * Complex.I / r))
                (LinkPoly.coloredJonesRatio P op (n + 1)) := by
  obtain ⟨s₀, hs₀⟩ := Fintype.card_eq_one_iff.mp hcard
  have : Unique P.Component := ⟨⟨s₀⟩, hs₀⟩
  -- the values of the powers of the root of unity
  have hloop : -((A ^ 2 : ℂˣ) : ℂ) - ((A ^ 2)⁻¹ : ℂˣ)
      = -Complex.exp (Real.pi * Complex.I / r) ^ 2
        - (Complex.exp (Real.pi * Complex.I / r))⁻¹ ^ 2 :=
    loopValue_of_coe_eq _ hA
  have htw : ∀ (n : ℕ) (k : ℤ), ((twistFactor A n ^ k : ℂˣ) : ℂ)
      = ((-1) ^ n * Complex.exp (Real.pi * Complex.I / r) ^ (n * (n + 2))) ^ k := fun n k => by
    rw [Units.val_zpow_eq_zpow_val, coe_twistFactor_of_coe_eq _ hA]
  have hne : ∀ n ∈ range (r - 1), (Chebyshev.S ℂ (n : ℤ)).eval
      (-Complex.exp (Real.pi * Complex.I / r) ^ 2
        - (Complex.exp (Real.pi * Complex.I / r))⁻¹ ^ 2) ≠ 0 := fun n hn =>
    GaussBinomial.eval_chebyshevS_ne_zero hr h3 (mem_range.mp hn)
  have hJ : ∀ n ∈ range (r - 1),
      RatFunc.eval (algebraMap ℚ ℂ) (Complex.exp (Real.pi * Complex.I / r))
          (LinkPoly.coloredJonesRatio P op (n + 1))
        = ((-1) ^ n * Complex.exp (Real.pi * Complex.I / r) ^ (n * (n + 2))) ^ (-P.writhe op)
          * LinkPoly.multiBracketAt A P (fun _ => Chebyshev.S ℂ n)
          / (Chebyshev.S ℂ (n : ℤ)).eval
            (-Complex.exp (Real.pi * Complex.I / r) ^ 2
              - (Complex.exp (Real.pi * Complex.I / r))⁻¹ ^ 2) := by
    intro n hn
    have h := eval_coloredJonesRatio A P op hcard n (by rw [hloop]; exact hne n hn)
    rw [hloop, htw, hA] at h
    exact h
  have key : ∀ (Δ t B : ℂ) (a b : ℤ), Δ ≠ 0 → t ≠ 0 →
      Δ * t ^ (a - b) * B = Δ * (t ^ a * (Δ * (t ^ (-b) * B / Δ))) := by
    intro Δ t B a b hΔ ht
    rw [zpow_sub₀ ht, zpow_neg]
    field_simp
  have e0 : ((Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ)
        * colouredStabilizer A (range (r - 1)) 0
      = ((Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ)
        * ∑ n ∈ range (r - 1), (Chebyshev.S ℂ (n : ℤ)).eval
            (-Complex.exp (Real.pi * Complex.I / r) ^ 2
              - (Complex.exp (Real.pi * Complex.I / r))⁻¹ ^ 2) ^ 2 :=
    (mu_mul_colouredStabilizer_zero hr h3 _ hA).trans (GaussBinomial.mu_mul_sum hr h3).symm
  have e1 : ((Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ)
        * colouredStabilizer A (range (r - 1)) (-1)
      = ((Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ)
        * ∑ n ∈ range (r - 1), (Chebyshev.S ℂ (n : ℤ)).eval
            (-Complex.exp (Real.pi * Complex.I / r) ^ 2
              - (Complex.exp (Real.pi * Complex.I / r))⁻¹ ^ 2) ^ 2
          * ((-1) ^ n * Complex.exp (Real.pi * Complex.I / r) ^ (n * (n + 2)))⁻¹ :=
    (mu_mul_colouredStabilizer_neg_one hr h3 _ hA).trans
      (GaussBinomial.mu_mul_sum_inv_twist hr h3).symm
  have e2 : ((Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ)
        * colouredSum A (range (r - 1)) P op (fun _ => p)
      = ((Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ)
        * ∑ n ∈ range (r - 1), (Chebyshev.S ℂ (n : ℤ)).eval
              (-Complex.exp (Real.pi * Complex.I / r) ^ 2
                - (Complex.exp (Real.pi * Complex.I / r))⁻¹ ^ 2)
            * (((-1) ^ n * Complex.exp (Real.pi * Complex.I / r) ^ (n * (n + 2))) ^ p
              * ((Chebyshev.S ℂ (n : ℤ)).eval
                  (-Complex.exp (Real.pi * Complex.I / r) ^ 2
                    - (Complex.exp (Real.pi * Complex.I / r))⁻¹ ^ 2)
                * RatFunc.eval (algebraMap ℚ ℂ) (Complex.exp (Real.pi * Complex.I / r))
                    (LinkPoly.coloredJonesRatio P op (n + 1)))) := by
    rw [colouredSum_of_unique, hloop]
    congr 1
    refine sum_congr rfl fun n hn => ?_
    have ht : (-1 : ℂ) ^ n * Complex.exp (Real.pi * Complex.I / r) ^ (n * (n + 2)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        (pow_ne_zero _ (Complex.exp_ne_zero _))
    rw [htw, hJ n hn]
    exact key _ _ _ _ _ (hne n hn) ht
  rw [e0, e1, e2]
  exact GaussBinomial.lickorish_knot_sum hr h3 p fun n =>
    RatFunc.eval (algebraMap ℚ ℂ) (Complex.exp (Real.pi * Complex.I / r))
      (LinkPoly.coloredJonesRatio P op (n + 1))

end WRT
