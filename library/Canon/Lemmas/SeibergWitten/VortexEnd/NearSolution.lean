/-
Solutions of the curvature equation of vortices near approximate solutions.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Semilinear

/-!
# Solutions near approximate solutions

We consider the equation `Δ g = f exp (2 g) - κ` on a Euclidean space, for a function `f ≥ 0`. A
barrier is a bounded function `b` for which `f exp (2 g) b - Δ b` is bounded below. With a barrier
there is a solution near each approximate solution.

## Main results

* `SeibergWitten.VortexEnd.exists_laplacian_eq_near`: the solution near an approximate solution.
-/

open Filter InnerProductSpace Laplacian Set SeibergWitten.PlaneVortex
open scoped ContDiff Topology

noncomputable section

namespace SeibergWitten.VortexEnd

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Solutions near approximate solutions.** Let `G` solve `Δ G = f exp (2 G) - κ` up to an error,
and let `b` be a function for which `f exp (2 G) b - Δ b` is larger than the error. Then there is a
solution within `b` of `G`. -/
theorem exists_laplacian_eq_near {f G b : E → ℝ} {κ K : ℝ} (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ x, 0 ≤ f x) (hG : ContDiff ℝ ∞ G) (hb : ContDiff ℝ ∞ b)
    (hK : ∀ x, f x * Real.exp (2 * G x) ≤ K) (hb0 : ∀ x, 0 ≤ b x ∧ b x ≤ 1 / 2)
    (h : ∀ x, |Δ G x - (f x * Real.exp (2 * G x) - κ)| ≤
      f x * Real.exp (2 * G x) * b x - Δ b x) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, |g x - G x| ≤ b x) ∧
      ∀ x, Δ g x = f x * Real.exp (2 * g x) - κ := by
  have hG2 (x : E) : ContDiffAt ℝ 2 G x := (contDiff_infty.1 hG 2).contDiffAt
  have hb2 (x : E) : ContDiffAt ℝ 2 b x := (contDiff_infty.1 hb 2).contDiffAt
  have hf1 (x : E) : 0 ≤ f x * Real.exp (2 * G x) := mul_nonneg (hf0 x) (Real.exp_pos _).le
  have he (x : E) (t : ℝ) : f x * Real.exp (2 * (G x + t)) =
      f x * Real.exp (2 * G x) * Real.exp (2 * t) := by
    rw [mul_add, Real.exp_add, mul_assoc]
  have h0 (x : E) : Δ (fun x => G x - b x) x = Δ G x - Δ b x := (hG2 x).laplacian_sub (hb2 x)
  have h1 (x : E) : Δ (fun x => G x + b x) x = Δ G x + Δ b x := (hG2 x).laplacian_add (hb2 x)
  obtain ⟨g, hg, hle, hgΔ⟩ := exists_laplacian_eq_between (C := K)
    (F := fun p => f p.1 * Real.exp (2 * p.2) - κ)
    (((hf.comp contDiff_fst).mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd))).sub
      contDiff_const) (hG.sub hb) (hG.add hb) (fun x => by linarith [(hb0 x).1]) (fun x => by
        rw [h0, h1]
        linarith [mul_le_mul_of_nonneg_right (hK x) (hb0 x).1, (abs_nonneg _).trans (h x)])
    (fun x => by
      have h2 : Real.exp (2 * -b x) ≤ 1 - b x := by
        rw [mul_neg, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
        nlinarith [mul_nonneg (hb0 x).1 (sub_nonneg.2 (hb0 x).2),
          mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * b x))
            (show 0 ≤ 1 - b x by linarith [(hb0 x).2])]
      rw [h0, sub_eq_add_neg (G x), he]
      linarith [(abs_le.1 (h x)).1, mul_le_mul_of_nonneg_left h2 (hf1 x)])
    (fun x => by
      rw [h1, he]
      linarith [(abs_le.1 (h x)).2, mul_nonneg (hf1 x) (hb0 x).1,
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * b x)) (hf1 x)])
  exact ⟨g, hg, fun x => abs_le.2 ⟨by linarith [(hle x).1], by linarith [(hle x).2]⟩, hgΔ⟩

end SeibergWitten.VortexEnd
