/-
Hamilton-Ivey pinching under surgery on a neck.
-/
import Canon.Lemmas.Riemannian.Elliptisation.Spherical.DevelopingChart
import Canon.Lemmas.Riemannian.Geodesic.IndexForm
import Canon.Lemmas.Riemannian.HamiltonIvey.Comparison
import Canon.Lemmas.Riemannian.ScaleMetric
import Canon.Lemmas.Riemannian.Surgery.Metric.CurvatureBounds

/-!
# Surgery keeps pinching

In cap coordinates the surgered metric has positive curvature on the inner ball, and on the bending
region it keeps the non-positive lower bounds of sectional curvature while its scalar curvature is
non-negative and does not decrease. Hence it is pinched, at every scale and time, wherever the old
metric is, and its scalar curvature is non-negative on the whole new part.

* `Riemannian.MetricSurgery.exists_surgery_pinching`: the radii, the closeness and the two facts.
-/

open scoped ContDiff Topology
open Module

namespace Riemannian.MetricSurgery

open Coord HamiltonIvey
open Surgery (cylinder)

/-- **Surgery on a neck keeps Hamilton-Ivey pinching**: there are radii and a closeness such that
on the closed unit ball the surgered metric has non-negative scalar curvature, and every multiple of
it is pinched at every time `t ≥ 0` at which the multiple of the old metric is pinched on the
bending region. -/
theorem exists_surgery_pinching :
    ∃ a b c δ : ℝ, 0 < a ∧ a < b ∧ b < c ∧ c < 1 ∧ 0 < δ ∧
      ∀ (g : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) (V : Set (Space 3)), IsMetricOn g V →
        {z : Space 3 | a ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ 1} ⊆ V →
        (∀ z : Space 3, a ≤ ‖z‖ ^ 2 → ‖z‖ ^ 2 ≤ 1 → ∀ j ≤ 2,
          ‖iteratedFDeriv ℝ j (fun w => g w - cylinder w) z‖ ≤ δ) →
        ∀ x, ‖x‖ ^ 2 ≤ 1 → 0 ≤ scal (surgered a b g) x ∧
          ∀ Q t : ℝ, 0 < Q → 0 ≤ t →
            (c < ‖x‖ ^ 2 → IsPinchedIn (fun z => Q • g z) x t) →
            IsPinchedIn (fun z => Q • surgered a b g z) x t := by
  obtain ⟨a, b, c, δ, ha, hab, hbc, hc, hδ, h⟩ := exists_surgery_curvature (E := Space 3)
  refine ⟨a, b, c, δ, ha, hab, hbc, hc, hδ, fun g V hg hV hclose x hx1 => ?_⟩
  obtain ⟨hpos, hlow, hsum⟩ := h g V hg hV hclose
  have hs := isMetricOn_surgered hab hg
  have hxs : x ∈ {z : Space 3 | ‖z‖ ^ 2 < a} ∪ (V ∩ {0}ᶜ) := by
    rcases lt_or_ge (‖x‖ ^ 2) a with h | h
    · exact Or.inl h
    · exact Or.inr ⟨hV ⟨h, hx1⟩, fun (h0 : x = 0) => by simp [h0] at h; linarith⟩
  rcases le_or_gt (‖x‖ ^ 2) c with hxc | hxc
  · -- positive curvature leaves nothing to pinch
    have h0 := scal_ge_of_defect_le hs hxs
      ((forall_le_sectionalCurvature_iff hs hxs (ν := 0)).1 fun u v huv =>
        (hpos x hxc u v huv).le)
    refine ⟨by linarith, fun Q t hQ ht _ =>
      isPinchedIn_of_nonneg (hs.smul hQ) hxs ht fun u v huv => ?_⟩
    rw [hs.sectionalCurvature_smul hxs hQ]
    exact mul_nonneg (inv_nonneg.2 hQ.le) (hpos x hxc u v huv).le
  have hxV : x ∈ V := hV ⟨by linarith, hx1⟩
  obtain ⟨e, he⟩ := hg.exists_orthonormal_basis hxV
  have he1 : ∀ i, g x (e i) (e i) = 1 := fun i => by simp [he]
  have heo : ∀ i j, i ≠ j → g x (e i) (e j) = 0 := fun i j hij => by simp [he, hij]
  obtain ⟨hR, hR'⟩ := hsum x hxV hxc hx1 e he1 heo e.span_eq
  have h1 := scal_eq_two_mul_sum hg hxV e heo
  have h2 := scal_eq_two_mul_sum hs hxs e fun i j hij => by
    rw [surgered_of_ge ha hab (hbc.trans hxc).le, _root_.smul_apply, _root_.smul_apply,
      heo i j hij, smul_zero]
  refine ⟨by linarith, fun Q t hQ ht hp => ?_⟩
  have hK : ∀ ν ≤ 0, (∀ u v, LinearIndependent ℝ ![u, v] →
      ν ≤ sectionalCurvature (fun z => Q • g z) x u v) → ∀ u v, LinearIndependent ℝ ![u, v] →
      ν ≤ sectionalCurvature (fun z => Q • surgered a b g z) x u v := fun ν hν hν' u v huv => by
    have := hlow x hxV hxc (Q * ν) (mul_nonpos_of_nonneg_of_nonpos hQ.le hν) (fun p q hpq => by
      have := hν' p q hpq
      rw [hg.sectionalCurvature_smul hxV hQ, le_inv_mul_iff₀ hQ] at this
      exact this) u v huv
    rwa [hs.sectionalCurvature_smul hxs hQ, le_inv_mul_iff₀ hQ]
  by_cases hneg : ∃ u v, LinearIndependent ℝ ![u, v] ∧
      sectionalCurvature (fun z => Q • g z) x u v < 0
  · obtain ⟨p, q, hpq, hlt⟩ := hneg
    refine (hp hxc).of_sectionalCurvature ht (hg.smul hQ) hxV (hs.smul hQ) hxs ?_
      fun ν hν => hK ν ((hν p q hpq).trans hlt.le) hν
    rw [hg.scal_const_smul hxV hQ, hs.scal_const_smul hxs hQ]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_pos.2 hQ).le
  · push Not at hneg
    exact isPinchedIn_of_nonneg (hs.smul hQ) hxs ht (hK 0 le_rfl hneg)

end Riemannian.MetricSurgery
