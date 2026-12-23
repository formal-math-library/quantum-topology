/-
Paths of unit vectors are turned by unit quaternions.
-/
import Canon.Lemmas.Analysis.LinearEquationLine
import Canon.Lemmas.Analysis.ParametricManifoldIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LinearSolution
import Canon.Lemmas.SeibergWitten.ConjugationChain

/-!
# Paths of unit vectors and unit quaternions

A smooth path of unit vectors in three-space is turned from its beginning by a smooth path of unit
quaternions: this is parallel transport. It depends on the path alone, and it is smooth in
parameters.

## Main definition

* `SeibergWitten.turnAlong`: the path of unit quaternions.

## Main results

* `SeibergWitten.imQ_eq_turnAlong`: **it turns the unit vectors.**
* `SeibergWitten.contMDiff_turnAlong`: it is smooth in parameters.
-/

open scoped Manifold ContDiff Quaternion Matrix
open Set Manifold Quaternion FurtherProofs.InstantonKnot

noncomputable section

namespace SeibergWitten

/-- The rate at which the unit vectors `n` turn. -/
private def turnRate (n : ℝ → Fin 3 → ℝ) (t : ℝ) : ℍ[ℝ] :=
  -(1 / 2 : ℝ) • (deriv (fun s => imQ (n s)) t * imQ (n t))

private theorem exists_turn (n : ℝ → Fin 3 → ℝ) : ∃ u : ℝ → ℍ[ℝ], Continuous (turnRate n) →
    u 0 = 1 ∧ ∀ t, HasDerivAt u (turnRate n t * u t) t := by
  by_cases h : Continuous (turnRate n)
  · exact (LinearEquationLine.exists_solution h).imp fun u hu _ => hu
  · exact ⟨1, fun h' => absurd h' h⟩

/-- **Parallel transport**: the path of unit quaternions which turns the unit vector `n 0` along the
path `n`. -/
def turnAlong (n : ℝ → Fin 3 → ℝ) (t : ℝ) : ℍ[ℝ] := star ((exists_turn n).choose t)

private theorem hasDerivAt_star {f : ℝ → ℍ[ℝ]} {f' : ℍ[ℝ]} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => star (f s)) (star f') t :=
  starQuaternionCLM.hasFDerivAt.comp_hasDerivAt t h

section Path

variable {n : ℝ → Fin 3 → ℝ} (hn : ContDiff ℝ ∞ n)
include hn

private theorem hasDerivAt_imQ (t : ℝ) :
    HasDerivAt (fun s => imQ (n s)) (deriv (fun s => imQ (n s)) t) t :=
  ((imQCLM.contDiff.comp hn).differentiable (by simp) t).hasDerivAt

private theorem solution : let u := (exists_turn n).choose
    u 0 = 1 ∧ ∀ t, HasDerivAt u (turnRate n t * u t) t := by
  refine (exists_turn n).choose_spec ?_
  have h1 : ContDiff ℝ ∞ fun s => imQ (n s) := imQCLM.contDiff.comp hn
  exact ((h1.continuous_deriv (by simp)).mul h1.continuous).const_smul (-(1 / 2 : ℝ))

theorem turnAlong_zero : turnAlong n 0 = 1 :=
  (congrArg star (solution hn).1).trans (star_one _)

variable (h1 : ∀ t, n t ⬝ᵥ n t = 1)
include h1

private theorem turnRate_mul (t : ℝ) :
    turnRate n t * imQ (n t) - imQ (n t) * turnRate n t = deriv (fun s => imQ (n s)) t ∧
      star (turnRate n t) = -turnRate n t := by
  have hN (t : ℝ) : imQ (n t) * imQ (n t) = -1 := imQ_mul_self_of_dotProduct_self (h1 t)
  have hs (t : ℝ) : star (imQ (n t)) = -imQ (n t) := by
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have hd := hasDerivAt_imQ hn t
  have h2 : imQ (n t) * deriv (fun s => imQ (n s)) t =
      -(deriv (fun s => imQ (n s)) t * imQ (n t)) :=
    eq_neg_of_add_eq_zero_right ((hd.fun_mul hd).unique ((hasDerivAt_const t
      (-1 : ℍ[ℝ])).congr_of_eventuallyEq (.of_forall hN)))
  have h3 : star (deriv (fun s => imQ (n s)) t) = -deriv (fun s => imQ (n s)) t :=
    (hasDerivAt_star hd).unique (hd.fun_neg.congr_of_eventuallyEq (.of_forall hs))
  constructor
  · simp only [turnRate, smul_mul_assoc, mul_smul_comm, ← mul_assoc, h2, neg_mul]
    simp only [mul_assoc, hN, mul_neg, mul_one]
    module
  · simp only [turnRate, Quaternion.star_smul, star_mul, h3, hs, neg_mul_neg, h2, smul_neg]

private theorem star_mul_solution (t : ℝ) :
    star ((exists_turn n).choose t) * (exists_turn n).choose t = 1 := by
  obtain ⟨h2, h3⟩ := solution hn
  have h4 (s : ℝ) : HasDerivAt (fun s => star ((exists_turn n).choose s) *
      (exists_turn n).choose s) 0 s := by
    refine ((hasDerivAt_star (h3 s)).fun_mul (h3 s)).congr_deriv ?_
    rw [star_mul, (turnRate_mul hn h1 s).2]
    noncomm_ring
  have h5 := is_const_of_deriv_eq_zero (fun s => (h4 s).differentiableAt)
    (fun s => (h4 s).deriv) t 0
  simpa [h2] using h5

theorem normSq_turnAlong (t : ℝ) : normSq (turnAlong n t) = 1 := by
  have h2 := star_mul_solution hn h1 t
  rw [Quaternion.star_mul_self] at h2
  exact (normSq_star _).trans (Quaternion.coe_injective (h2.trans Quaternion.coe_one.symm))

/-- **Parallel transport** turns the unit vectors. -/
theorem imQ_eq_turnAlong (t : ℝ) :
    imQ (n t) = star (turnAlong n t) * imQ (n 0) * turnAlong n t := by
  obtain ⟨h2, h3⟩ := solution hn
  have h4 (s : ℝ) : HasDerivAt (fun s => star ((exists_turn n).choose s) * imQ (n s) *
      (exists_turn n).choose s) 0 s := by
    refine (((hasDerivAt_star (h3 s)).fun_mul (hasDerivAt_imQ hn s)).fun_mul (h3 s)).congr_deriv ?_
    rw [← (turnRate_mul hn h1 s).1, star_mul, (turnRate_mul hn h1 s).2]
    noncomm_ring
  have h5 := is_const_of_deriv_eq_zero (fun s => (h4 s).differentiableAt)
    (fun s => (h4 s).deriv) t 0
  simp only [h2, star_one, one_mul, mul_one] at h5
  have h6 : (exists_turn n).choose t * star ((exists_turn n).choose t) = 1 := by
    rw [Quaternion.self_mul_star, ← Quaternion.star_mul_self, star_mul_solution hn h1]
  rw [turnAlong, ← h5, star_star, ← mul_assoc, ← mul_assoc, h6, one_mul, mul_assoc, h6, mul_one]

end Path

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Parallel transport is smooth in parameters. -/
theorem contMDiff_turnAlong {n : ℝ × M → Fin 3 → ℝ}
    (hn : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × M =>
      turnAlong (fun r => n (r, p.2)) p.1 := by
  have hN : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p => imQ (n p) :=
    imQCLM.contMDiff.comp hn
  have hD : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × M => deriv (fun s => imQ (n (s, p.2))) p.1 := by
    have h1 := ParametricManifoldIntegral.contMDiffOn_fderiv isOpen_univ hN.contMDiffOn
    rw [univ_prod_univ, contMDiffOn_univ] at h1
    exact h1.clm_apply contMDiff_const
  have hB : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × M => turnRate (fun r => n (r, p.2)) p.1 :=
    (-(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp
      (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hD hN)
  have h1 (x : M) := solution ((hn.comp (contMDiff_id.prodMk contMDiff_const)).contDiff
    (f := fun s => n (s, x)))
  have h2 := contMDiffOn_linearSolution isOpen_univ
    (u := fun p : ℝ × M => (exists_turn fun r => n (r, p.2)).choose p.1) hB.contMDiffOn
      (fun x _ => (h1 x).1) fun t x _ => (h1 x).2 t
  rw [univ_prod_univ, contMDiffOn_univ] at h2
  exact contMDiff_star_quaternion h2

end SeibergWitten
