/-
The linearised equation of a surface in a frame of its normal planes.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GraphEstimate
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The linearised equation of a surface

A curve that moves with the time sweeps out a surface, which is holomorphic for the almost complex
structure of a moving field. We write the linearised equation of this surface in a frame of its
normal planes.
-/

open Complex Topology
open scoped ComplexConjugate

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {σ c t u' : ℝ} {n ζ : ℝ → ℂ} {u : ℝ → ℝ} {n' ζ' : ℂ}

/-- The derivative of the frame along a surface. -/
theorem hasDerivAt_frame (hn : HasDerivAt n n' t) (hu : HasDerivAt u u' t) (hζ : HasDerivAt ζ ζ' t)
    (hn0 : 0 < (n t).im) (hu0 : u t ≠ 0) (b : ℂ) :
    HasDerivAt (fun s => turnFrame (n s) (graphFrame (u s) (ζ s) b))
      (turnFrame (n t) (graphRate (u t) u' (ζ t) ζ' (turnRate (n t) n') b)) t := by
  have h1 : HasDerivAt (fun s => graphFrame (u s) (ζ s) b)
      (b.im * ζ' - b.re * (u' / u t ^ 2 : ℝ)) t := by
    simp only [graphFrame_apply]
    refine ((((hu.inv hu0).ofReal_comp).const_mul (b.re : ℂ)).add
      ((hζ.const_add I).const_mul (b.im : ℂ))).congr_deriv ?_ |>.congr_of_eventuallyEq
        (.of_forall fun s => by simp)
    rw [neg_div, ofReal_neg]
    ring
  exact hasDerivAt_turnFrame hn h1 hn0

/-- The derivative of the almost complex structure, if the field and the quarter turn change. -/
theorem fderiv_structure {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {p : ℂ × ℂ} {e v v' N : ℂ} {u : ℝ}
    {V : ℝ → ℂ × ℝ} (hJ : DifferentiableAt ℝ J p)
    (h : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ a, J (p + s • ((0 : ℂ), e)) a =
      let y := lineTurn σ (n s) (V s) (c * a.1, a.2); (y.1 / c, y.2))
    (hn : HasDerivAt n n' 0) (hV : HasDerivAt V (turnFrame N v', u') 0) (hN : n 0 = N)
    (h0 : 0 < N.im) (hv : V 0 = (turnFrame N v, u)) (a b : ℂ) :
    fderiv ℝ J p (0, e) (a, turnFrame N b) =
      let g := turnRate N n'
      let y := (σ * ((conj v' * b).re + (conj v * (g * conj b)).im) * I - (conj v' * b).im -
          σ * u' * I * (c * a),
        turnFrame N (u' * (I * b) + u * (g * conj b) + (c * a : ℂ).re * (g * conj v +
          I * v') - σ * (c * a : ℂ).im * v'))
      (y.1 / c, y.2) := by
  subst hN
  have h1 : HasDerivAt (fun s : ℝ => J (p + s • ((0 : ℂ), e)) (a, turnFrame (n 0) b))
      (fderiv ℝ J p (0, e) (a, turnFrame (n 0) b)) 0 := by
    have := (HasDerivAt.clm_apply (c := fun s : ℝ => J (p + s • ((0 : ℂ), e)))
      (hJ.hasFDerivAt.hasLineDerivAt (0, e)) (hasDerivAt_const 0 (a, turnFrame (n 0) b)))
    simpa using this
  have h2 := hasDerivAt_lineTurn hn hV h0 (congrArg Prod.fst hv) σ (c * a) b
  rw [hv] at h2
  have h3 := HasDerivAt.prodMk (HasDerivAt.div_const (d := (c : ℂ)) h2.fst) h2.snd
  exact h1.unique (h3.congr_of_eventuallyEq (h.mono fun s hs => hs _))

/-- The linearised equation of the surface in the frame. -/
theorem lineTurn_equation {u : ℝ} {ν v x y g v' : ℂ} {ξ' E' : ℂ →L[ℝ] ℂ} {δ : ℂ → ℂ}
    {J J' : ℂ × ℂ →L[ℝ] ℂ × ℂ} (hν : 0 < ν.im) (hc : c ≠ 0)
    (hξ : ∀ a, ξ' a = turnFrame ν (c * (a.im * x - a.re * y)))
    (hJ : ∀ a, J a = let y := lineTurn σ ν (turnFrame ν v, u) (c * a.1, a.2); (y.1 / c, y.2))
    (hJ' : ∀ a b, J' (a, turnFrame ν b) =
      let y := (σ * ((conj v' * b).re + (conj v * (g * conj b)).im) * I - (conj v' * b).im -
          σ * u' * I * (c * a),
        turnFrame ν (u' * (I * b) + u * (g * conj b) + (c * a : ℂ).re * (g * conj v + I * v') -
          σ * (c * a : ℂ).im * v'))
      (y.1 / c, y.2)) (hE : ∀ a, E' a = turnFrame ν (δ a)) :
    let P := J' (1, ξ' 1) + J (0, E' 1)
    P.2 - ξ' P.1 - E' (J (1, ξ' 1)).1 = turnFrame ν (graphTurn σ u v x y (δ 1) -
      (conj v * y).im * δ 1 + σ * (u + (conj v * y).re) * δ I +
        c * graphTerm σ u v x y g v' u') := by
  have h1 := lineTurn_normal hν hc hξ hJ (δ 1)
  have h2 := lineTurn_term hc hξ hJ'
  have h3 := lineTurn_tangent hν hc hξ hJ
  intro P
  rw [map_eq_re_im E' (J (1, ξ' 1)).1, h3, hE, hE]
  simp only [P, Prod.fst_add, Prod.snd_add, map_add ξ', hE]
  have h4 : turnFrame ν (σ * (u + (conj v * y).re) * δ I) =
      σ * (u + (conj v * y).re) * turnFrame ν (δ I) := by
    rw [← ofReal_add, ← ofReal_mul, map_ofReal_mul]
  rw [map_add, map_add, map_sub, ← h1, ← h2, map_ofReal_mul, h4]
  push_cast
  ring

end SeibergWitten.HeegaardPlug
