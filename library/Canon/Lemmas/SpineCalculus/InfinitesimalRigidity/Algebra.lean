/-
The algebra behind the vanishing of square-integrable adjoint cohomology of hyperbolic manifolds.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# The positivity behind infinitesimal rigidity

Traceless matrices `!![b, a; c, -b]` are written as `(a, b, c)`.  In the frame `t ∂` of upper
half-space a one-form with values in the adjoint bundle is a triple of such matrices, closedness
is a first-order relation with constant coefficients, and the codifferential is another.  A
quadratic expression in the triple, the flux, has divergence at least the squared norm up to a
multiple of the codifferential.  This is Matsushima's positivity in first-order form.

## Main results

* `SpineCalculus.InfinitesimalRigidity.normSq_le_fluxDivergence`: the inequality.
-/

noncomputable section

namespace SpineCalculus.InfinitesimalRigidity

open ComplexConjugate

/-- The real inner product `Re tr (V* W)` of traceless matrices in the coordinates `(a, b, c)`. -/
def frobInner (v w : Fin 3 → ℂ) : ℝ :=
  (conj (v 0) * w 0).re + 2 * (conj (v 1) * w 1).re + (conj (v 2) * w 2).re

/-- The commutator of traceless matrices in the coordinates `(a, b, c)`. -/
def bracket (X v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![2 * (X 1 * v 0 - X 0 * v 1), X 0 * v 2 - X 2 * v 0, 2 * (X 2 * v 1 - X 1 * v 2)]

/-- The three generators of the triangular frame: `N`, `i N` and `H / 2`. -/
def frameGen : Fin 3 → Fin 3 → ℂ :=
  ![![1, 0, 0], ![Complex.I, 0, 0], ![0, 1 / 2, 0]]

/-- The conjugate transposes of the generators. -/
def frameGenStar : Fin 3 → Fin 3 → ℂ :=
  ![![0, 0, 1], ![0, 0, -Complex.I], ![0, 1 / 2, 0]]

/-- The action of the self-adjoint part of the tangent direction `v` of `ℂ × ℝ`. -/
def symAct (v : ℂ × ℝ) (w : Fin 3 → ℂ) : Fin 3 → ℂ :=
  bracket ![v.1 / 2, (v.2 : ℂ) / 2, conj v.1 / 2] w

/-- The orthonormal basis of the tangent space `ℂ × ℝ`. -/
def tangentBasis : Fin 3 → ℂ × ℝ :=
  ![(1, 0), (Complex.I, 0), (0, 1)]

/-- The symmetric trace of a triple: the sum of the self-adjoint actions on its members. -/
def symTrace (a : Fin 3 → Fin 3 → ℂ) : Fin 3 → ℂ :=
  ∑ j, symAct (tangentBasis j) (a j)

/-- The flux of two triples in the direction `v`, the value of the first at `v` being `av`. -/
def fluxForm (av : Fin 3 → ℂ) (v : ℂ × ℝ) (a b : Fin 3 → Fin 3 → ℂ) : ℝ :=
  frobInner av (symTrace b) - (1 / 2) * ∑ j, frobInner (symAct v (a j)) (b j)

/-- The bilinear flux in a basis direction. -/
def flux (a b : Fin 3 → Fin 3 → ℂ) (i : Fin 3) : ℝ :=
  fluxForm (a i) (tangentBasis i) a b

/-- A triple `a` with scaled derivatives `D i j = t ∂ᵢ aⱼ` satisfies the equations of a closed
form. -/
def IsClosedJet (a : Fin 3 → Fin 3 → ℂ) (D : Fin 3 → Fin 3 → Fin 3 → ℂ) : Prop :=
  D 1 0 + bracket (frameGen 1) (a 0) = D 0 1 + bracket (frameGen 0) (a 1) ∧
  D 0 2 + bracket (frameGen 0) (a 2) = D 2 0 + bracket (frameGen 2) (a 0) - a 0 ∧
  D 1 2 + bracket (frameGen 1) (a 2) = D 2 1 + bracket (frameGen 2) (a 1) - a 1

/-- The codifferential of a triple with scaled derivatives `D`. -/
def codiff (a : Fin 3 → Fin 3 → ℂ) (D : Fin 3 → Fin 3 → Fin 3 → ℂ) : Fin 3 → ℂ :=
  (∑ i, (bracket (frameGenStar i) (a i) - D i i)) + (2 : ℂ) • a 2

/-- The divergence of the flux of a triple with scaled derivatives `D`. -/
def fluxDivergence (a : Fin 3 → Fin 3 → ℂ) (D : Fin 3 → Fin 3 → Fin 3 → ℂ) : ℝ :=
  (∑ i, (flux (D i) a i + flux a (D i) i)) - 2 * flux a a 2

/-- The commutators of the three frame generators with a traceless matrix. -/
theorem bracket_frameGen (v : Fin 3 → ℂ) :
    bracket (frameGen 0) v = ![-2 * v 1, v 2, 0] ∧
      bracket (frameGen 1) v = ![-2 * Complex.I * v 1, Complex.I * v 2, 0] ∧
      bracket (frameGen 2) v = ![v 0, 0, -v 2] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [bracket, frameGen, mul_assoc]

/-- The commutators of the conjugate transposes of the generators with a traceless matrix. -/
theorem bracket_frameGenStar (v : Fin 3 → ℂ) :
    bracket (frameGenStar 0) v = ![0, -v 0, 2 * v 1] ∧
      bracket (frameGenStar 1) v = ![0, Complex.I * v 0, -2 * Complex.I * v 1] ∧
      bracket (frameGenStar 2) v = ![v 0, 0, -v 2] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [bracket, frameGenStar, mul_assoc]

/-- The self-adjoint action of the three basis directions. -/
theorem symAct_tangentBasis (v : Fin 3 → ℂ) :
    symAct (tangentBasis 0) v = ![-v 1, (v 2 - v 0) / 2, v 1] ∧
      symAct (tangentBasis 1) v =
        ![-Complex.I * v 1, Complex.I * (v 2 + v 0) / 2, -Complex.I * v 1] ∧
      symAct (tangentBasis 2) v = ![v 0, 0, -v 2] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [symAct, bracket, tangentBasis] <;> ring

/-- The symmetric trace of a triple, in coordinates. -/
theorem symTrace_apply (a : Fin 3 → Fin 3 → ℂ) :
    symTrace a = ![-a 0 1 - Complex.I * a 1 1 + a 2 0,
      (a 0 2 - a 0 0) / 2 + Complex.I * (a 1 2 + a 1 0) / 2,
      a 0 1 - Complex.I * a 1 1 - a 2 2] := by
  simp only [symTrace, Fin.sum_univ_three, (symAct_tangentBasis _).1, (symAct_tangentBasis _).2.1,
    (symAct_tangentBasis _).2.2]
  ext i
  fin_cases i <;> simp <;> ring

/-- **Matsushima's positivity, first order**: the divergence of the flux of a closed form is at
least its squared norm, up to the pairing of the codifferential with the symmetric trace. -/
theorem normSq_le_fluxDivergence {a : Fin 3 → Fin 3 → ℂ} {D : Fin 3 → Fin 3 → Fin 3 → ℂ}
    (h : IsClosedJet a D) :
    (∑ j, frobInner (a j) (a j)) ≤
      fluxDivergence a D + frobInner (codiff a D) (symTrace a) := by
  obtain ⟨h1, h2, h3⟩ := h
  have h1' := eq_sub_of_add_eq h1
  have h2' := eq_sub_of_add_eq h2
  have h3' := eq_sub_of_add_eq h3
  simp only [fluxDivergence, flux, fluxForm, codiff, symTrace_apply, Fin.sum_univ_three,
    h1', h2', h3', (symAct_tangentBasis _).1, (symAct_tangentBasis _).2.1,
    (symAct_tangentBasis _).2.2, (bracket_frameGen _).1, (bracket_frameGen _).2.1,
    (bracket_frameGen _).2.2, (bracket_frameGenStar _).1, (bracket_frameGenStar _).2.1,
    (bracket_frameGenStar _).2.2]
  simp only [frobInner, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.zero_re,
    Complex.zero_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.re_ofNat,
    Complex.im_ofNat]
  ring_nf
  nlinarith [sq_nonneg ((a 0 0).re + (a 0 2).re - (-(a 1 0).im + (a 1 2).im) + 2 * (a 2 1).re),
    sq_nonneg ((a 0 0).im + (a 0 2).im - ((a 1 0).re - (a 1 2).re) + 2 * (a 2 1).im),
    sq_nonneg (-(a 0 0).im + (a 0 2).im + (a 1 0).re + (a 1 2).re),
    sq_nonneg ((a 0 0).re - (a 0 2).re + (a 1 0).im + (a 1 2).im),
    sq_nonneg (2 * (a 0 1).re - (a 2 0).re - (a 2 2).re),
    sq_nonneg (2 * (a 0 1).im - (a 2 0).im - (a 2 2).im),
    sq_nonneg (2 * (a 1 1).re - (a 2 0).im + (a 2 2).im),
    sq_nonneg (2 * (a 1 1).im + (a 2 0).re - (a 2 2).re)]

end SpineCalculus.InfinitesimalRigidity

end
