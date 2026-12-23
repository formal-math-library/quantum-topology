import Canon.Other.Proofs.Lemmas.Analysis.AffineFamily
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Degenerate critical points in generic one-parameter families

A family `G : ℝ × E → ℝ` has a bad point where its second derivative in space has a kernel vector
on which the third derivative in space, or the time derivative of the differential, vanishes. In
an affine family of families that contains all cubic polynomials moving linearly in time few
parameters give bad points. A degenerate point that is not bad is isolated.

## Main results

* `BirthJet.dimH_setOf_exists_isBadJet_lt`: bad points happen for few parameters.
* `BirthJet.IsBirthJet.eventually_eq`: the other degenerate points are isolated.
* `BirthJet.IsBirthJet.eq_smul`: their kernel is a line.
-/

noncomputable section

open Set Filter Function Module
open scoped ContDiff Topology

namespace Canon.BirthJet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The differential in space. -/
def spaceD (G : ℝ × E → ℝ) (z : ℝ × E) : E →L[ℝ] ℝ :=
  (fderiv ℝ G z).comp (.inr ℝ ℝ E)

/-- The derivative in space in one direction. -/
def dir (v : E) (G : ℝ × E → ℝ) (z : ℝ × E) : ℝ := spaceD G z v

/-- The derivative in time. -/
def timeD (G : ℝ × E → ℝ) (z : ℝ × E) : ℝ := fderiv ℝ G z ((1 : ℝ), (0 : E))

/-- A critical point in space with a kernel vector `v` of the second derivative. -/
def IsDegenerateJet (G : ℝ × E → ℝ) (z : ℝ × E) (v : E) : Prop :=
  v ≠ 0 ∧ spaceD G z = 0 ∧ spaceD (dir v G) z = 0

/-- A degenerate point of a family with vanishing cubic term or stationary differential. -/
def IsBadJet (G : ℝ × E → ℝ) (z : ℝ × E) : Prop :=
  ∃ v, IsDegenerateJet G z v ∧ (dir v (dir v (dir v G)) z = 0 ∨ timeD (dir v G) z = 0)

/-- A degenerate point of a family that is not bad. -/
def IsBirthJet (G : ℝ × E → ℝ) (z : ℝ × E) : Prop :=
  (∃ v, IsDegenerateJet G z v) ∧ ¬IsBadJet G z

variable {U : Set (ℝ × E)} {G H : ℝ × E → ℝ} {z : ℝ × E} {u v : E}

/-- The differential in space of a smooth family is smooth. -/
theorem contDiffOn_spaceD (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) :
    ContDiffOn ℝ ∞ (spaceD G) U :=
  (hG.fderiv_of_isOpen hU (by simp)).clm_comp contDiffOn_const

/-- The derivatives of a smooth family in space in one direction are smooth. -/
theorem contDiffOn_dir (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) (v : E) :
    ContDiffOn ℝ ∞ (dir v G) U :=
  (contDiffOn_spaceD hU hG).clm_apply contDiffOn_const

/-- Families that agree nearby have the same differentials in space nearby. -/
theorem eventuallyEq_spaceD (h : G =ᶠ[𝓝 z] H) : spaceD G =ᶠ[𝓝 z] spaceD H :=
  (h.fderiv (𝕜 := ℝ)).mono fun _ hy => by simp [spaceD, hy]

/-- Families that agree nearby have the same derivatives in space nearby. -/
theorem eventuallyEq_dir (h : G =ᶠ[𝓝 z] H) (v : E) : dir v G =ᶠ[𝓝 z] dir v H :=
  (eventuallyEq_spaceD h).mono fun _ hy => by simp [dir, hy]

/-- Families that agree nearby have the same derivatives in time. -/
theorem timeD_congr (h : G =ᶠ[𝓝 z] H) : timeD G z = timeD H z := by
  simp [timeD, h.fderiv_eq]

/-- Families that agree nearby have the same degenerate points. -/
theorem isDegenerateJet_congr (h : G =ᶠ[𝓝 z] H) :
    IsDegenerateJet G z v ↔ IsDegenerateJet H z v := by
  simp only [IsDegenerateJet, (eventuallyEq_spaceD h).self_of_nhds,
    (eventuallyEq_spaceD (eventuallyEq_dir h v)).self_of_nhds]

/-- Families that agree nearby have the same bad points. -/
theorem isBadJet_congr (h : G =ᶠ[𝓝 z] H) : IsBadJet G z ↔ IsBadJet H z := exists_congr fun v => by
  rw [isDegenerateJet_congr h,
    (eventuallyEq_dir (eventuallyEq_dir (eventuallyEq_dir h v) v) v).self_of_nhds,
    timeD_congr (eventuallyEq_dir h v)]

section Linear

/-- The differential in space is additive. -/
theorem spaceD_add (hG : DifferentiableAt ℝ G z) (hH : DifferentiableAt ℝ H z) :
    spaceD (G + H) z = spaceD G z + spaceD H z := by
  simp [spaceD, fderiv_add hG hH, ContinuousLinearMap.add_comp]

/-- The differential in space commutes with scalars. -/
theorem spaceD_smul (a : ℝ) (hG : DifferentiableAt ℝ G z) :
    spaceD (a • G) z = a • spaceD G z := by
  simp [spaceD, fderiv_const_smul hG a, ContinuousLinearMap.smul_comp]

variable (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) (hH : ContDiffOn ℝ ∞ H U) (hz : z ∈ U)
include hU hG hz

/-- A smooth family is differentiable. -/
theorem differentiableAt_of_mem : DifferentiableAt ℝ G z :=
  (hG.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz)

/-- The derivative in space commutes with scalars. -/
theorem eventuallyEq_dir_smul (a : ℝ) (v : E) : dir v (a • G) =ᶠ[𝓝 z] a • dir v G := by
  filter_upwards [hU.mem_nhds hz] with y hy
  simp [dir, spaceD_smul a (differentiableAt_of_mem hU hG hy)]

include hH

/-- The derivative in space is additive. -/
theorem eventuallyEq_dir_add (v : E) : dir v (G + H) =ᶠ[𝓝 z] dir v G + dir v H := by
  filter_upwards [hU.mem_nhds hz] with y hy
  simp [dir, spaceD_add (differentiableAt_of_mem hU hG hy) (differentiableAt_of_mem hU hH hy)]

end Linear

/-- The values of the equations: differential, second derivative at `v`, and one more number. -/
abbrev Target (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ) × ℝ

/-- The equations for a bad point with vanishing cubic term or stationary differential. -/
def badEquations (cubic : Bool) (G : ℝ × E → ℝ) (z : ℝ × E) (v : E) : Target E :=
  (spaceD G z, spaceD (dir v G) z,
    if cubic then dir v (dir v (dir v G)) z else timeD (dir v G) z)

/-- The equations are additive and commute with scalars. -/
theorem badEquations_linear (cubic : Bool) (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hH : ContDiffOn ℝ ∞ H U) (hz : z ∈ U) (v : E) (a : ℝ) :
    badEquations cubic (G + a • H) z v =
      badEquations cubic G z v + a • badEquations cubic H z v := by
  have hd := fun y (hy : y ∈ U) => differentiableAt_of_mem hU hG hy
  have hH' : ContDiffOn ℝ ∞ (a • H) U := hH.const_smul a
  have e₁ : dir v (G + a • H) =ᶠ[𝓝 z] dir v G + a • dir v H :=
    (eventuallyEq_dir_add hU hG hH' hz v).trans
      (EventuallyEq.rfl.add (eventuallyEq_dir_smul hU hH hz a v))
  have d₁ := contDiffOn_dir hU hG v
  have d₁' := contDiffOn_dir hU hH v
  have e₂ : dir v (dir v (G + a • H)) =ᶠ[𝓝 z] dir v (dir v G) + a • dir v (dir v H) :=
    (eventuallyEq_dir e₁ v).trans ((eventuallyEq_dir_add hU d₁ (d₁'.const_smul a) hz v).trans
      (EventuallyEq.rfl.add (eventuallyEq_dir_smul hU d₁' hz a v)))
  have d₂ := differentiableAt_of_mem hU (contDiffOn_dir hU d₁ v) hz
  have d₂' := differentiableAt_of_mem hU (contDiffOn_dir hU d₁' v) hz
  have D₁ := differentiableAt_of_mem hU d₁ hz
  have D₁' := differentiableAt_of_mem hU d₁' hz
  simp only [badEquations, Prod.mk_add_mk, Prod.smul_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [spaceD_add (hd z hz) (differentiableAt_of_mem hU hH' hz),
      spaceD_smul a (differentiableAt_of_mem hU hH hz)]
  · rw [(eventuallyEq_spaceD e₁).self_of_nhds, spaceD_add D₁ (D₁'.const_smul a),
      spaceD_smul a D₁']
  · cases cubic
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [timeD_congr e₁]
      simp [timeD, fderiv_add D₁ (D₁'.const_smul a), fderiv_const_smul D₁' a]
    · simp only [↓reduceIte]
      rw [(eventuallyEq_dir e₂ v).self_of_nhds]
      simp [dir, spaceD_add d₂ (d₂'.const_smul a), spaceD_smul a d₂']

section Polynomial

variable (E) in
/-- Cubic polynomials without constant term, by their coefficients: a linear form, a quadratic
one, and for each basis coordinate the quadratic form that it multiplies. -/
abbrev Cubic := (E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ) × (Fin (finrank ℝ E) → E →L[ℝ] E →L[ℝ] ℝ)

/-- The value of a cubic polynomial. -/
def Cubic.eval [FiniteDimensional ℝ E] (q : Cubic E) (y : E) : ℝ :=
  q.1 y + q.2.1 y y + ∑ i, (finBasis ℝ E).coord i y * q.2.2 i y y

/-- The value of a cubic polynomial is smooth in the point. -/
theorem Cubic.contDiff_eval [FiniteDimensional ℝ E] (q : Cubic E) : ContDiff ℝ ∞ q.eval := by
  refine ContDiff.add (by fun_prop) (ContDiff.sum fun i _ => ?_)
  exact (((finBasis ℝ E).coord i).toContinuousLinearMap.contDiff).mul (by fun_prop)

/-- The value is additive in the coefficients. -/
theorem Cubic.eval_add [FiniteDimensional ℝ E] (q q' : Cubic E) (y : E) :
    (q + q').eval y = q.eval y + q'.eval y := by
  simp [Cubic.eval, mul_add, Finset.sum_add_distrib]; ring

/-- The value commutes with scalars. -/
theorem Cubic.eval_smul [FiniteDimensional ℝ E] (c : ℝ) (q : Cubic E) (y : E) :
    (c • q).eval y = c * q.eval y := by
  simp [Cubic.eval, Finset.mul_sum, mul_add, mul_left_comm c]

/-- A function of time times a function of space, differentiated in space. -/
theorem spaceD_mul {b : ℝ → ℝ} {f : E → ℝ} (hb : Differentiable ℝ b) (hf : Differentiable ℝ f)
    (z : ℝ × E) : spaceD (fun y => b y.1 * f y.2) z = b z.1 • fderiv ℝ f z.2 := by
  have h : HasFDerivAt (fun y : ℝ × E => b y.1 * f y.2) _ z :=
    ((hb z.1).hasFDerivAt.comp z hasFDerivAt_fst).mul ((hf z.2).hasFDerivAt.comp z hasFDerivAt_snd)
  ext u
  simp [spaceD, h.fderiv]

/-- A function of time times a function of space, differentiated in time. -/
theorem timeD_mul {b : ℝ → ℝ} {f : E → ℝ} (hb : Differentiable ℝ b) (hf : Differentiable ℝ f)
    (z : ℝ × E) : timeD (fun y => b y.1 * f y.2) z = deriv b z.1 * f z.2 := by
  have h : HasFDerivAt (fun y : ℝ × E => b y.1 * f y.2) _ z :=
    ((hb z.1).hasFDerivAt.comp z hasFDerivAt_fst).mul ((hf z.2).hasFDerivAt.comp z hasFDerivAt_snd)
  simp [timeD, h.fderiv, mul_comm]

/-- A function of time times the special cubic `l + ℓ m + k ℓ³`, with its derivatives. -/
theorem badEquations_mul (cubic : Bool) {b : ℝ → ℝ} (hb : Differentiable ℝ b)
    (l ℓ m : E →L[ℝ] ℝ) (k : ℝ) (z : ℝ × E) (v : E) :
    badEquations cubic (fun y => b y.1 * (l y.2 + ℓ y.2 * m y.2 + k * ℓ y.2 ^ 3)) z v =
      (b z.1 • (l + (ℓ z.2 • m + m z.2 • ℓ) + (3 * k * ℓ z.2 ^ 2) • ℓ),
        b z.1 • (ℓ v • m + m v • ℓ + (6 * k * ℓ z.2 * ℓ v) • ℓ),
        if cubic then b z.1 * (6 * k * ℓ v ^ 3)
        else deriv b z.1 * (l v + (ℓ z.2 * m v + m z.2 * ℓ v) + 3 * k * ℓ z.2 ^ 2 * ℓ v)) := by
  set f : E → ℝ := fun y => l y + ℓ y * m y + k * ℓ y ^ 3
  set f₁ : E → ℝ := fun y => l v + (ℓ y * m v + m y * ℓ v) + 3 * k * ℓ y ^ 2 * ℓ v
  set f₂ : E → ℝ := fun y => 2 * ℓ v * m v + 6 * k * ℓ y * ℓ v ^ 2
  have hf : ∀ y, HasFDerivAt f (l + (ℓ y • m + m y • ℓ) + (3 * k * ℓ y ^ 2) • ℓ) y := fun y => by
    refine ((l.hasFDerivAt.add (ℓ.hasFDerivAt.mul m.hasFDerivAt)).add
      ((ℓ.hasFDerivAt.pow 3).const_mul k)).congr_fderiv ?_
    ext u; simp; ring
  have hf₁ : ∀ y, HasFDerivAt f₁ (ℓ v • m + m v • ℓ + (6 * k * ℓ y * ℓ v) • ℓ) y := fun y => by
    refine ((((ℓ.hasFDerivAt.mul_const (m v)).add
      (m.hasFDerivAt.mul_const (ℓ v))).const_add (l v)).add
      (((ℓ.hasFDerivAt.pow 2).const_mul (3 * k)).mul_const (ℓ v))).congr_fderiv ?_
    ext u; simp; ring
  have hf₂ : ∀ y, HasFDerivAt f₂ ((6 * k * ℓ v ^ 2) • ℓ) y := fun y => by
    refine ((((ℓ.hasFDerivAt (x := y)).const_mul (6 * k)).mul_const
      (ℓ v ^ 2)).const_add (2 * ℓ v * m v)).congr_fderiv ?_
    ext u; simp; ring
  have e₁ : dir v (fun y => b y.1 * f y.2) = fun y => b y.1 * f₁ y.2 := funext fun y => by
    simp [dir, spaceD_mul hb (fun y => (hf y).differentiableAt), (hf y.2).fderiv, f₁]
    ring
  have e₂ : dir v (fun y => b y.1 * f₁ y.2) = fun y => b y.1 * f₂ y.2 := funext fun y => by
    simp [dir, spaceD_mul hb (fun y => (hf₁ y).differentiableAt), (hf₁ y.2).fderiv, f₂]
    ring
  have e₃ : dir v (fun y => b y.1 * f₂ y.2) z = b z.1 * (6 * k * ℓ v ^ 3) := by
    simp [dir, spaceD_mul hb (fun y => (hf₂ y).differentiableAt), (hf₂ z.2).fderiv]
    left
    ring
  show badEquations cubic (fun y => b y.1 * f y.2) z v = _
  rw [badEquations, e₁, e₂, e₃, timeD_mul hb (fun y => (hf₁ y).differentiableAt),
    spaceD_mul hb (fun y => (hf y).differentiableAt),
    spaceD_mul hb (fun y => (hf₁ y).differentiableAt), (hf z.2).fderiv, (hf₁ z.2).fderiv]

end Polynomial

variable [FiniteDimensional ℝ E]

section Family

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {B : ℝ × E → ℝ} {Λ : P →ₗ[ℝ] ℝ × E → ℝ} {b : ℝ → ℝ}

omit [FiniteDimensional ℝ P] in
/-- Cubic polynomials moving linearly in time give the equations all values. -/
theorem exists_badEquations_eq (cubic : Bool) (hb : ContDiff ℝ ∞ b)
    (hspan : ∀ z ∈ U, ∀ q q' : Cubic E, ∃ p : P,
      Λ p =ᶠ[𝓝 z] fun y => b y.1 * (q.eval y.2 + y.1 * q'.eval y.2))
    (hb0 : ∀ z ∈ U, b z.1 ≠ 0) (hz : z ∈ U) (hv : v ≠ 0) (w : Target E) :
    ∃ p : P, badEquations cubic (Λ p) z v = w := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : E →L[ℝ] ℝ, ℓ v = 1 := SeparatingDual.exists_eq_one hv
  obtain ⟨ξ, η, c⟩ := w
  set t := z.1
  have hb' : Differentiable ℝ b := hb.differentiable (by simp)
  have hbt : Differentiable ℝ fun s => b s * s := hb'.mul differentiable_id
  have hbt0 : b t ≠ 0 := hb0 z hz
  set k : ℝ := if cubic then c / (6 * b t) else 0
  set η₁ : E →L[ℝ] ℝ := (b t)⁻¹ • η - (6 * k * ℓ z.2) • ℓ
  set m : E →L[ℝ] ℝ := η₁ - (η₁ v / 2) • ℓ
  set a : ℝ := if cubic then 0 else (c - deriv b t * (ξ v / b t)) / b t
  set l : E →L[ℝ] ℝ :=
    (b t)⁻¹ • ξ - (ℓ z.2 • m + m z.2 • ℓ + (3 * k * ℓ z.2 ^ 2) • ℓ) - (t * a) • ℓ
  have hcube : ∀ y, ∑ i, (finBasis ℝ E).coord i y *
      ((k * ℓ (finBasis ℝ E i)) • ℓ.smulRight ℓ) y y = k * ℓ y ^ 3 := fun y => by
    have h : ∑ i, (finBasis ℝ E).coord i y * ℓ (finBasis ℝ E i) = ℓ y := by
      have e := congrArg ℓ ((finBasis ℝ E).sum_repr y)
      rw [map_sum] at e
      simpa using e
    calc ∑ i, (finBasis ℝ E).coord i y * ((k * ℓ (finBasis ℝ E i)) • ℓ.smulRight ℓ) y y
        = (∑ i, (finBasis ℝ E).coord i y * ℓ (finBasis ℝ E i)) * (k * (ℓ y * ℓ y)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by simp; ring
      _ = k * ℓ y ^ 3 := by rw [h]; ring
  obtain ⟨p, hp⟩ := hspan z hz (l, ℓ.smulRight m, fun i => (k * ℓ (finBasis ℝ E i)) • ℓ.smulRight ℓ)
    (a • ℓ, 0, 0)
  refine ⟨p, ?_⟩
  have hcongr : badEquations cubic (Λ p) z v =
      badEquations cubic ((fun y => b y.1 * (l y.2 + ℓ y.2 * m y.2 + k * ℓ y.2 ^ 3)) +
        (1 : ℝ) • fun y => b y.1 * y.1 * ((a • ℓ) y.2 + (0 : E →L[ℝ] ℝ) y.2 * (0 : E →L[ℝ] ℝ) y.2
          + 0 * (0 : E →L[ℝ] ℝ) y.2 ^ 3)) z v := by
    have hp' := hp.trans (EventuallyEq.of_eq (g :=
      (fun y : ℝ × E => b y.1 * (l y.2 + ℓ y.2 * m y.2 + k * ℓ y.2 ^ 3)) +
        (1 : ℝ) • fun y : ℝ × E => b y.1 * y.1 * ((a • ℓ) y.2 + (0 : E →L[ℝ] ℝ) y.2 *
          (0 : E →L[ℝ] ℝ) y.2 + 0 * (0 : E →L[ℝ] ℝ) y.2 ^ 3)) (funext fun y => ?_))
    · rw [badEquations, badEquations, (eventuallyEq_spaceD hp').self_of_nhds,
        (eventuallyEq_spaceD (eventuallyEq_dir hp' v)).self_of_nhds,
        timeD_congr (eventuallyEq_dir hp' v),
        (eventuallyEq_dir (eventuallyEq_dir (eventuallyEq_dir hp' v) v) v).self_of_nhds]
    simp only [Cubic.eval]
    rw [hcube]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, zero_apply,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
    ring
  rw [hcongr, badEquations_linear cubic isOpen_univ (by fun_prop) (by fun_prop) (mem_univ _),
    badEquations_mul cubic hb', badEquations_mul cubic hbt]
  have hd : deriv (fun s => b s * s) t = deriv b t * t + b t := by
    rw [deriv_fun_mul (hb' t) differentiableAt_fun_id]
    simp
  simp only [one_smul, Prod.mk_add_mk, Prod.mk.injEq, zero_apply, smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · ext u
    simp [l]
    field_simp
    ring
  · ext u
    simp [hℓ, m, η₁]
    field_simp
    ring
  · cases cubic
    · have hk : k = 0 := rfl
      have ha : a = (c - deriv b t * (ξ v / b t)) / b t := rfl
      simp [t] at hd
      simp [hd, l, hℓ, hk]
      rw [ha]
      simp only [t] at hbt0 ⊢
      field_simp
      ring
    · simp [k, hℓ]
      simp only [t] at hbt0 ⊢
      field_simp

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] in
/-- The equations depend smoothly on the point and an affine choice of the direction. -/
theorem contDiffOn_badEquations (cubic : Bool) (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (c : E) (T : F →L[ℝ] E) :
    ContDiffOn ℝ ∞ (fun x : (ℝ × E) × F => badEquations cubic G x.1 (c + T x.2))
      (U ×ˢ univ) := by
  have hV : IsOpen (U ×ˢ (univ : Set F)) := hU.prod isOpen_univ
  have hvv : ContDiff ℝ ∞ fun x : (ℝ × E) × F => c + T x.2 :=
    contDiff_const.add (T.contDiff.comp contDiff_snd)
  have step : ∀ K : F → ℝ × E → ℝ, ContDiffOn ℝ ∞ (fun x : (ℝ × E) × F => K x.2 x.1) (U ×ˢ univ) →
      ContDiffOn ℝ ∞ (fun x : (ℝ × E) × F => fderiv ℝ (K x.2) x.1) (U ×ˢ univ) := by
    intro K hK x hx
    refine (ContDiffAt.fderiv (n := ∞) (m := ∞) ?_ contDiffAt_fst
      (by simp)).contDiffWithinAt
    have h : ContDiffAt ℝ ∞ (fun x : (ℝ × E) × F => K x.2 x.1) x := hK.contDiffAt (hV.mem_nhds hx)
    exact h.comp (x, x.1) (f := fun q : ((ℝ × E) × F) × (ℝ × E) => (q.2, q.1.2))
      (contDiffAt_snd.prodMk (contDiffAt_snd.comp _ contDiffAt_fst))
  have hS : ∀ K : F → ℝ × E → ℝ, ContDiffOn ℝ ∞ (fun x : (ℝ × E) × F => K x.2 x.1) (U ×ˢ univ) →
      ContDiffOn ℝ ∞ (fun x : (ℝ × E) × F => spaceD (K x.2) x.1) (U ×ˢ univ) :=
    fun K hK => (step K hK).clm_comp contDiffOn_const
  have h₀ : ContDiffOn ℝ ∞ (fun x : (ℝ × E) × F => G x.1) (U ×ˢ univ) :=
    hG.comp contDiffOn_fst fun _ hx => hx.1
  have h₁ := (hS (fun _ => G) h₀).clm_apply hvv.contDiffOn
  have h₂ := (hS (fun w => dir (c + T w) G) h₁).clm_apply hvv.contDiffOn
  have h₃ := (hS (fun w => dir (c + T w) (dir (c + T w) G)) h₂).clm_apply hvv.contDiffOn
  have h₄ := (step (fun w => dir (c + T w) G) h₁).clm_apply
    (contDiffOn_const (c := ((1 : ℝ), (0 : E))))
  refine (hS (fun _ => G) h₀).prodMk ((hS (fun w => dir (c + T w) G) h₁).prodMk ?_)
  cases cubic
  exacts [h₄, h₃]

/-- An affine family containing the cubic polynomials moving linearly in time has bad points for
few parameters. -/
theorem dimH_setOf_exists_isBadJet_lt (hU : IsOpen U) (hB : ContDiffOn ℝ ∞ B U)
    (hΛ : ∀ p, ContDiffOn ℝ ∞ (Λ p) U) (hb : ContDiff ℝ ∞ b) (hb0 : ∀ z ∈ U, b z.1 ≠ 0)
    (hspan : ∀ z ∈ U, ∀ q q' : Cubic E, ∃ p : P,
      Λ p =ᶠ[𝓝 z] fun y => b y.1 * (q.eval y.2 + y.1 * q'.eval y.2))
    (hP : 0 < finrank ℝ P) :
    dimH {p : P | ∃ z ∈ U, IsBadJet (B + Λ p) z} < finrank ℝ P := by
  classical
  let e := Module.finBasis ℝ E
  let T : Fin (finrank ℝ E) → (E →L[ℝ] ℝ) := fun j => (e.coord j).toContinuousLinearMap
  let S : Fin (finrank ℝ E) × Bool → Set P := fun i =>
    {p | ∃ x : (ℝ × E) × LinearMap.ker (T i.1 : E →ₗ[ℝ] ℝ), x.1 ∈ U ∧
      badEquations i.2 (B + Λ p) x.1 (e i.1 + (x.2 : E)) = 0}
  have hscale : ∀ {G : ℝ × E → ℝ} {z : ℝ × E} {v : E} (a : ℝ) (cubic : Bool),
      ContDiffOn ℝ ∞ G U → z ∈ U → badEquations cubic G z v = 0 →
      badEquations cubic G z (a • v) = 0 := by
    intro G z v a cubic hG hz h
    simp only [badEquations, Prod.mk_eq_zero] at h ⊢
    have e₁ : dir (a • v) G = a • dir v G := funext fun y => by simp [dir]
    have d₁ := contDiffOn_dir hU hG v
    refine ⟨h.1, ?_, ?_⟩
    · rw [e₁, spaceD_smul a (differentiableAt_of_mem hU d₁ hz), h.2.1, smul_zero]
    · cases cubic
      · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        rw [e₁, timeD, fderiv_const_smul (differentiableAt_of_mem hU d₁ hz) a]
        simp [show fderiv ℝ (dir v G) z ((1 : ℝ), (0 : E)) = 0 from h.2.2]
      · simp only [↓reduceIte] at h ⊢
        have e₂ : dir (a • v) (a • dir v G) =ᶠ[𝓝 z] (a * a) • dir v (dir v G) := by
          filter_upwards [eventuallyEq_dir_smul hU d₁ hz a (a • v)] with y hy
          rw [hy]
          simp [dir, mul_assoc]
        have d₂ := contDiffOn_dir hU d₁ v
        rw [e₁, (eventuallyEq_dir e₂ (a • v)).self_of_nhds,
          (eventuallyEq_dir_smul hU d₂ hz (a * a) (a • v)).self_of_nhds]
        simp [dir, show spaceD (dir v (dir v G)) z v = 0 from h.2.2]
  have hsub : {p : P | ∃ z ∈ U, IsBadJet (B + Λ p) z} ⊆ ⋃ i, S i := by
    rintro p ⟨z, hz, v, ⟨hv, h1, h2⟩, h3⟩
    obtain ⟨j, hj⟩ : ∃ j, T j v ≠ 0 := by
      by_contra! h
      exact hv (e.forall_coord_eq_zero_iff.1 fun j => by simpa [T] using h j)
    obtain ⟨cubic, hc⟩ : ∃ cubic, badEquations cubic (B + Λ p) z v = 0 := by
      rcases h3 with h3 | h3
      exacts [⟨true, by simp [badEquations, h1, h2, h3]⟩,
        ⟨false, by simp [badEquations, h1, h2, h3]⟩]
    refine mem_iUnion.2 ⟨(j, cubic), (z, ⟨(T j v)⁻¹ • v - e j, ?_⟩), hz, ?_⟩
    · have hej : T j (e j) = 1 := by simp [T]
      simp [hej, hj]
    · rw [add_sub_cancel]
      exact hscale _ _ (hB.add (hΛ p)) hz hc
  refine (dimH_mono hsub).trans_lt ?_
  rw [dimH_iUnion]
  have key : ∀ i, dimH (S i) < finrank ℝ P := by
    rintro ⟨j, cubic⟩
    set K := LinearMap.ker (T j : E →ₗ[ℝ] ℝ)
    let bb : (ℝ × E) × K → Target E := fun x => badEquations cubic B x.1 (e j + (x.2 : E))
    let LL : (ℝ × E) × K → P →ₗ[ℝ] Target E := fun x =>
      if hx : x.1 ∈ U then
        { toFun := fun p => badEquations cubic (Λ p) x.1 (e j + (x.2 : E))
          map_add' := fun p p' => by
            simpa using badEquations_linear cubic hU (hΛ p) (hΛ p') hx (e j + (x.2 : E)) 1
          map_smul' := fun a p => by
            have h := badEquations_linear cubic hU (hΛ 0) (hΛ p) hx (e j + (x.2 : E)) a
            have h0 := badEquations_linear cubic hU (hΛ 0) (hΛ 0) hx (e j + (x.2 : E)) 1
            simp only [map_zero, zero_add, one_smul] at h h0
            simpa [left_eq_add.1 h0] using h }
      else 0
    have hmem : IsOpen (U ×ˢ (univ : Set K)) := hU.prod isOpen_univ
    have hA : ContDiffOn ℝ 1 (fun x => (LL x).toContinuousLinearMap) (U ×ˢ univ) :=
      (contDiffOn_clm_apply.2 fun p => ((contDiffOn_badEquations cubic hU (hΛ p) (e j)
        K.subtypeL).of_le (by simp)).congr fun x hx => by simp [LL, hx.1])
    have hdim : finrank ℝ ((ℝ × E) × K) < finrank ℝ (Target E) := by
      have hd : finrank ℝ (E →L[ℝ] ℝ) = finrank ℝ E := by
        rw [← LinearMap.toContinuousLinearMap.finrank_eq, Module.finrank_linearMap]
        simp
      have hne : (T j : E →ₗ[ℝ] ℝ) ≠ 0 := fun h => by
        simpa [T] using LinearMap.congr_fun h (e j)
      have := (T j : E →ₗ[ℝ] ℝ).finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.2 (LinearMap.surjective hne), finrank_top, finrank_self] at this
      simp only [finrank_prod, finrank_self, hd]
      change 1 + finrank ℝ E + finrank ℝ K < _
      simp only [K]
      omega
    refine lt_of_le_of_lt (dimH_mono ?_) (dimH_setOf_exists_affine_eq_zero_lt hmem hA
      ((contDiffOn_badEquations cubic hU hB (e j) K.subtypeL).of_le (by simp)) (fun x hx w => ?_)
      hdim hP)
    · rintro p ⟨x, hx, h⟩
      refine ⟨x, ⟨hx, trivial⟩, ?_⟩
      have := badEquations_linear cubic hU hB (hΛ p) hx (e j + (x.2 : E)) 1
      rw [one_smul, h, one_smul] at this
      simpa [LL, hx, add_comm] using this.symm
    · have hv : e j + (x.2 : E) ≠ 0 := fun h => by
        have hx2 : T j (x.2 : E) = 0 := x.2.2
        have := congrArg (T j) h
        simp [T] at this
        have hx2' : (e.repr (x.2 : E)) j = 0 := hx2
        linarith
      obtain ⟨p, hp⟩ := exists_badEquations_eq cubic hb hspan hb0 hx.1 hv w
      exact ⟨p, by simpa [LL, hx.1] using hp⟩
  rcases isEmpty_or_nonempty (Fin (finrank ℝ E) × Bool) with he | hne
  · simp only [iSup_of_empty]
    exact bot_lt_iff_ne_bot.2 (by simpa using hP.ne')
  · obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => dimH (S i))
    rw [← hi]
    exact key i

/-- An affine family containing the cubic polynomials moving linearly in time on each of finitely
many pieces has parameters without bad points on any piece. -/
theorem exists_forall_not_isBadJet_of_span {ι : Type*} [Finite ι] {b : ℝ → ℝ}
    {V : ι → Set (ℝ × E)} {B : ι → ℝ × E → ℝ} {Λ : ι → P →ₗ[ℝ] ℝ × E → ℝ}
    (hV : ∀ i, IsOpen (V i)) (hB : ∀ i, ContDiffOn ℝ ∞ (B i) (V i))
    (hΛ : ∀ i p, ContDiffOn ℝ ∞ (Λ i p) (V i)) (hb : ContDiff ℝ ∞ b)
    (hb0 : ∀ i, ∀ z ∈ V i, b z.1 ≠ 0)
    (hspan : ∀ i, ∀ z ∈ V i, ∀ q q' : Cubic E, ∃ p : P,
      Λ i p =ᶠ[𝓝 z] fun y => b y.1 * (q.eval y.2 + y.1 * q'.eval y.2))
    (hP : 0 < finrank ℝ P) :
    ∃ p : P, ∀ i, ∀ z ∈ V i, ¬IsBadJet (B i + Λ i p) z := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, fun i => isEmptyElim i⟩
  by_contra! h
  set bad : ι → Set P := fun i => {p | ∃ z ∈ V i, IsBadJet (B i + Λ i p) z}
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => dimH (bad i))
  have h1 : dimH (univ : Set P) ≤ dimH (⋃ i, bad i) := dimH_mono fun p _ => mem_iUnion.2 (h p)
  rw [dimH_iUnion, ← hi, Real.dimH_univ_eq_finrank] at h1
  exact (dimH_setOf_exists_isBadJet_lt (hV i) (hB i) (hΛ i) hb (hb0 i) (hspan i) hP).not_ge h1

-- the module structure of the coefficients needs a deep instance search
set_option synthInstance.maxSize 256 in
set_option synthInstance.maxHeartbeats 200000 in
/-- With one cubic polynomial moving in time for each piece of a finite collection the pieces can
all be freed of bad points at once. -/
theorem exists_forall_not_isBadJet [Nontrivial E] {ι : Type*} [Fintype ι] {b : ℝ → ℝ}
    {V : ι → Set (ℝ × E)} {B : ι → ℝ × E → ℝ} {ψ : ι → ι → ℝ × E → E} (hV : ∀ i, IsOpen (V i))
    (hB : ∀ i, ContDiffOn ℝ ∞ (B i) (V i)) (hb : ContDiff ℝ ∞ b)
    (hb0 : ∀ i, ∀ z ∈ V i, b z.1 ≠ 0) (hψ : ∀ i j, ContDiffOn ℝ ∞ (ψ i j) (V i))
    (hψi : ∀ i, ∀ z ∈ V i, ψ i i z = z.2) :
    ∃ p : ι → Cubic E × Cubic E, ∀ i, ∀ z ∈ V i, ¬IsBadJet (B i + fun y =>
      b y.1 * ∑ j, ((p j).1.eval (ψ i j y) + y.1 * (p j).2.eval (ψ i j y))) z := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, fun i => isEmptyElim i⟩
  let Λ : ι → (ι → Cubic E × Cubic E) →ₗ[ℝ] (ℝ × E → ℝ) := fun i =>
    { toFun := fun p y => b y.1 * ∑ j, ((p j).1.eval (ψ i j y) + y.1 * (p j).2.eval (ψ i j y))
      map_add' := fun p p' => funext fun y => by
        simp only [Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by simp [Cubic.eval_add]; ring
      map_smul' := fun c p => funext fun y => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by simp [Cubic.eval_smul]; ring }
  have hΛ : ∀ i p, ContDiffOn ℝ ∞ (Λ i p) (V i) := fun i p =>
    (hb.comp_contDiffOn contDiffOn_fst).mul (ContDiffOn.sum fun j _ =>
      ((Cubic.contDiff_eval _).comp_contDiffOn (hψ i j)).add
        (contDiffOn_fst.mul ((Cubic.contDiff_eval _).comp_contDiffOn (hψ i j))))
  exact exists_forall_not_isBadJet_of_span (Λ := Λ) hV hB hΛ hb hb0 (fun i z hz q q' =>
    ⟨Pi.single i (q, q'), ((hV i).eventually_mem hz).mono fun y hy => by
      show b y.1 * _ = _
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj, Cubic.eval])
        (by simp), Pi.single_eq_same, hψi i y hy]⟩) finrank_pos

end Family

omit [FiniteDimensional ℝ E] in
/-- The second derivatives in space commute. -/
theorem spaceD_dir_comm (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) (hz : z ∈ U) (u v : E) :
    spaceD (dir u G) z v = spaceD (dir v G) z u := by
  have hd : DifferentiableAt ℝ (fderiv ℝ G) z :=
    ((hG.fderiv_of_isOpen hU (m := ∞) (by simp)).contDiffAt (hU.mem_nhds hz)).differentiableAt
      (by simp)
  have hGz : ContDiffAt ℝ ∞ G z := hG.contDiffAt (hU.mem_nhds hz)
  have hsym := ContDiffAt.isSymmSndFDerivAt hGz
    (by simp; exact WithTop.coe_le_coe.2 le_top) ((0 : ℝ), v) ((0 : ℝ), u)
  have e : ∀ w : E, dir w G = fun y => fderiv ℝ G y ((0 : ℝ), w) := fun w =>
    funext fun y => by simp [dir, spaceD]
  rw [e u, e v]
  simpa [spaceD, fderiv_clm_apply hd (differentiableAt_const _)] using hsym

omit [FiniteDimensional ℝ E] in
/-- The kernel at a degenerate point that is not bad is a line. -/
theorem IsBirthJet.eq_smul (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) (hz : z ∈ U)
    (h : IsBirthJet G z) (hu : IsDegenerateJet G z u) (hv : IsDegenerateJet G z v) :
    ∃ a : ℝ, v = a • u := by
  set τ : E → ℝ := fun w => timeD (dir w G) z
  have hd := fun w => differentiableAt_of_mem hU (contDiffOn_dir hU hG w) hz
  have hτ : τ u ≠ 0 := fun h0 => h.2 ⟨u, hu, .inr h0⟩
  set a := τ v / τ u
  by_contra! hne
  refine h.2 ⟨v - a • u, ⟨sub_ne_zero.2 (hne a), hu.2.1, ?_⟩, .inr ?_⟩
  all_goals
    have e : dir (v - a • u) G = dir v G - a • dir u G := funext fun y => by simp [dir]
  · have := spaceD_smul (-a) (hd u)
    rw [e, sub_eq_add_neg, ← neg_smul, spaceD_add (hd v) ((hd u).const_smul _), this]
    simp [hu.2.2, hv.2.2]
  · rw [e, timeD, fderiv_sub (hd v) ((hd u).const_smul a), fderiv_const_smul (hd u) a]
    show τ v - a * τ u = 0
    rw [div_mul_cancel₀ _ hτ, sub_self]

/-- The equations of a degenerate point with normalised kernel vector. -/
def degenerateEquations (ℓ : E →L[ℝ] ℝ) (G : ℝ × E → ℝ) (x : (ℝ × E) × E) :
    (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ) × ℝ :=
  (spaceD G x.1, spaceD (dir x.2 G) x.1, ℓ x.2 - 1)

/-- Near a degenerate point that is not bad there is no other degenerate point. -/
theorem IsBirthJet.eventually_eq (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) (hz : z ∈ U)
    (h : IsBirthJet G z) : ∀ᶠ y in 𝓝 z, ∀ v, IsDegenerateJet G y v → y = z := by
  have hdeg : ContDiffOn ℝ ∞ (fun x : (ℝ × E) × E => (spaceD G x.1, spaceD (dir x.2 G) x.1))
      (U ×ˢ univ) := by
    have h0 := contDiffOn_badEquations true hU hG (0 : E) (ContinuousLinearMap.id ℝ E)
    refine (h0.fst.prodMk h0.snd.fst).congr fun x _ => ?_
    simp [badEquations]
  have hUU : IsOpen (U ×ˢ (univ : Set E)) := hU.prod isOpen_univ
  have key : ∀ v ∈ Metric.sphere (0 : E) 1, ∀ᶠ x : (ℝ × E) × E in 𝓝 (z, v),
      spaceD G x.1 = 0 → spaceD (dir x.2 G) x.1 = 0 → x.1 = z := by
    intro v hv
    have hv0 : v ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨v, hv⟩
    have hzv : (z, v) ∈ U ×ˢ (univ : Set E) := ⟨hz, trivial⟩
    have hcont := hdeg.continuousOn.continuousAt (hUU.mem_nhds hzv)
    by_cases hk : IsDegenerateJet G z v
    swap
    · refine (hcont.eventually_ne (y := (0, 0)) fun h0 => hk ⟨hv0, ?_, ?_⟩).mono
        fun x hx h1 h2 => absurd (Prod.ext h1 h2) hx
      exacts [congrArg Prod.fst h0, congrArg Prod.snd h0]
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : E →L[ℝ] ℝ, ℓ v = 1 := SeparatingDual.exists_eq_one hv0
    set Φ := degenerateEquations ℓ G
    have hΦd : DifferentiableAt ℝ Φ (z, v) :=
      ((hdeg.fst.prodMk (hdeg.snd.prodMk ((ℓ.contDiff.comp contDiff_snd).contDiffOn.sub
        contDiffOn_const))).contDiffAt (hUU.mem_nhds hzv)).differentiableAt (by simp)
    set L := fderiv ℝ Φ (z, v)
    have hL : LinearMap.ker L.toLinearMap = ⊥ := by
      refine LinearMap.ker_eq_bot'.2 ?_
      rintro ⟨⟨dt, dx⟩, dv⟩ h0
      replace h0 : L ((dt, dx), dv) = 0 := h0
      have hsplit : L ((dt, dx), dv) = fderiv ℝ (fun y => Φ (y, v)) z (dt, dx) +
          fderiv ℝ (fun w => Φ (z, w)) v dv := by
        have e1 : HasFDerivAt (fun y => Φ (y, v)) (L.comp (.inl ℝ (ℝ × E) E)) z :=
          HasFDerivAt.comp (g := Φ) z hΦd.hasFDerivAt (hasFDerivAt_prodMk_left (𝕜 := ℝ) z v)
        have e2 : HasFDerivAt (fun w => Φ (z, w)) (L.comp (.inr ℝ (ℝ × E) E)) v :=
          HasFDerivAt.comp (g := Φ) v hΦd.hasFDerivAt (hasFDerivAt_prodMk_right (𝕜 := ℝ) z v)
        rw [e1.fderiv, e2.fderiv]
        simp [← map_add]
      have hd := fun w => differentiableAt_of_mem hU (contDiffOn_dir hU hG w) hz
      have hsd : DifferentiableAt ℝ (spaceD G) z :=
        ((contDiffOn_spaceD hU hG).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
      have hsd' : DifferentiableAt ℝ (spaceD (dir v G)) z :=
        ((contDiffOn_spaceD hU (contDiffOn_dir hU hG v)).contDiffAt
          (hU.mem_nhds hz)).differentiableAt (by simp)
      have e1 : HasFDerivAt (fun y => Φ (y, v))
          ((fderiv ℝ (spaceD G) z).prod ((fderiv ℝ (spaceD (dir v G)) z).prod 0)) z :=
        hsd.hasFDerivAt.prodMk (hsd'.hasFDerivAt.prodMk (hasFDerivAt_const (ℓ v - 1) z))
      let S : E →ₗ[ℝ] E →L[ℝ] ℝ :=
        { toFun := fun w => spaceD (dir w G) z
          map_add' := fun u w => by
            rw [show dir (u + w) G = dir u G + dir w G from funext fun y => by simp [dir],
              spaceD_add (hd u) (hd w)]
          map_smul' := fun a w => by
            rw [show dir (a • w) G = a • dir w G from funext fun y => by simp [dir],
              spaceD_smul a (hd w)]
            rfl }
      have e2 : HasFDerivAt (fun w => Φ (z, w))
          ((0 : E →L[ℝ] E →L[ℝ] ℝ).prod (S.toContinuousLinearMap.prod ℓ)) v :=
        (hasFDerivAt_const (spaceD G z) v).prodMk (S.toContinuousLinearMap.hasFDerivAt.prodMk
          (ℓ.hasFDerivAt.sub_const 1))
      rw [hsplit, e1.fderiv, e2.fderiv] at h0
      simp only [ContinuousLinearMap.prod_apply, zero_apply, Prod.mk_add_mk, zero_add, add_zero,
        Prod.mk_eq_zero] at h0
      obtain ⟨h1, h2, h3⟩ := h0
      have hsplit' : ∀ H : ℝ × E → ℝ,
          fderiv ℝ H z (dt, dx) = dt * timeD H z + spaceD H z dx := fun H => by
        rw [show ((dt, dx) : ℝ × E) = dt • ((1 : ℝ), (0 : E)) + (0, dx) by simp, map_add, map_smul]
        simp [timeD, spaceD]
      have h1' : ∀ w, dt * timeD (dir w G) z + spaceD (dir w G) z dx = 0 := fun w => by
        have e : fderiv ℝ (dir w G) z (dt, dx) = fderiv ℝ (spaceD G) z (dt, dx) w := by
          show fderiv ℝ (fun y => spaceD G y w) z (dt, dx) = _
          simp [fderiv_clm_apply hsd (differentiableAt_const w)]
        rw [← hsplit', e, h1, zero_apply]
      have hb : timeD (dir v G) z ≠ 0 := fun h0 => h.2 ⟨v, hk, .inr h0⟩
      have hdt : dt = 0 := by
        have := h1' v
        rw [hk.2.2, zero_apply, add_zero] at this
        exact (mul_eq_zero.1 this).resolve_right hb
      subst hdt
      obtain ⟨a, ha⟩ : ∃ a : ℝ, dx = a • v := by
        by_cases hdx : dx = 0
        · exact ⟨0, by simp [hdx]⟩
        refine h.eq_smul hU hG hz hk ⟨hdx, hk.2.1, ContinuousLinearMap.ext fun w => ?_⟩
        rw [spaceD_dir_comm hU hG hz, zero_apply]
        simpa using h1' w
      have ha0 : a = 0 := by
        have := DFunLike.congr_fun h2 v
        rw [add_apply, zero_apply] at this
        have e : fderiv ℝ (spaceD (dir v G)) z (0, dx) v = a * dir v (dir v (dir v G)) z := by
          have : fderiv ℝ (dir v (dir v G)) z (0, dx) =
              fderiv ℝ (spaceD (dir v G)) z (0, dx) v := by
            show fderiv ℝ (fun y => spaceD (dir v G) y v) z _ = _
            simp [fderiv_clm_apply hsd' (differentiableAt_const v)]
          rw [← this, hsplit', ha]
          simp [dir]
        rw [e, show S.toContinuousLinearMap dv v = spaceD (dir dv G) z v from rfl,
          spaceD_dir_comm hU hG hz, hk.2.2, zero_apply, add_zero] at this
        exact (mul_eq_zero.1 this).resolve_right fun h0 => h.2 ⟨v, hk, .inl h0⟩
      rw [ha0, zero_smul] at ha
      subst ha
      rw [show ((0 : ℝ), (0 : E)) = 0 from rfl, map_zero, zero_add] at h2
      have hdv : dv = 0 := by
        by_contra hne
        obtain ⟨c, rfl⟩ := h.eq_smul hU hG hz hk ⟨hne, hk.2.1, h2⟩
        simp [hℓ] at h3
        simp [h3] at hne
      simp [hdv]
    obtain ⟨K, -, hK⟩ := L.toLinearMap.exists_antilipschitzWith hL
    have hne := hΦd.hasFDerivAt.eventually_ne (c := Φ (z, v)) ⟨K, hK⟩
    rw [eventually_nhdsWithin_iff] at hne
    set N : (ℝ × E) × E → (ℝ × E) × E := fun x => (x.1, (ℓ x.2)⁻¹ • x.2)
    have hN : Tendsto N (𝓝 (z, v)) (𝓝 (z, v)) := by
      have : ContinuousAt N (z, v) := continuousAt_fst.prodMk
        (((ℓ.continuous.comp continuous_snd).continuousAt.inv₀ (by simp [hℓ])).smul
          continuousAt_snd)
      simpa [N, ContinuousAt, hℓ] using this
    filter_upwards [hN.eventually hne, continuousAt_fst.eventually (hU.mem_nhds hz),
      (ℓ.continuous.comp continuous_snd).continuousAt.eventually_ne (x := (z, v)) (y := 0)
        (by simp [hℓ])] with x hx hxU hℓx h1 h2
    by_contra hxz
    refine hx (fun h0 => hxz (congrArg Prod.fst h0)) ?_
    have hdir : dir ((ℓ x.2)⁻¹ • x.2) G = (ℓ x.2)⁻¹ • dir x.2 G := funext fun y => by simp [dir]
    simp only [Φ, N, degenerateEquations, hdir]
    rw [spaceD_smul _ (differentiableAt_of_mem hU (contDiffOn_dir hU hG x.2) hxU), h1, h2,
      hk.2.1, hk.2.2]
    simp [hℓ, show ℓ x.2 ≠ 0 from hℓx]
  refine ((isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually
    (P := fun y v => spaceD G y = 0 → spaceD (dir v G) y = 0 → y = z) key).mp
    ((hU.eventually_mem hz).mono fun y hy hP v hv => ?_)
  have e : dir (‖v‖⁻¹ • v) G = ‖v‖⁻¹ • dir v G := funext fun w => by simp [dir]
  refine hP (‖v‖⁻¹ • v) (by simp [norm_smul, norm_ne_zero_iff.2 hv.1]) hv.2.1 ?_
  rw [e, spaceD_smul _ (differentiableAt_of_mem hU (contDiffOn_dir hU hG v) hy), hv.2.2, smul_zero]

end Canon.BirthJet
