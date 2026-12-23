import Canon.GaussDiagram.Formula.LongKnot
import Canon.Lemmas.Diagram.ExistsRegular
import Canon.Lemmas.Diagram.OfLink

/-!
# Long knots in general position

A shear of space along a horizontal vector fixes the line of long knots, so it carries a long knot
to an isotopic one. The shear that makes a regular direction vertical gives a regular projection.

## Main results

* `SharedLemmas.LongKnot.exists_isotopic_isRegular`: every long knot is isotopic to a regular one.
-/

open scoped ContDiff
open Knot Knot.RegularProjection Diagram

noncomputable section

namespace SharedLemmas.LongKnot

variable (K : LongKnot) {w : EuclideanSpace ℝ (Fin 3)}

/-- The velocity of the projection is the projection of the velocity. -/
theorem deriv_proj (t : ℝ) : deriv K.proj t = vertProj (deriv K.toFun t) :=
  (vertProjL.hasFDerivAt.comp_hasDerivAt t
    (K.contDiff'.differentiable (by simp) t).hasDerivAt).deriv

/-- The long knot moved by the shear of ratio `u` along a horizontal vector. -/
def sheared (hw : w 2 = 0) (u : ℝ) : LongKnot where
  toFun t := shear w u (K t)
  contDiff' := (shear w u).contDiff.comp K.contDiff'
  deriv_ne_zero' t := by
    rw [deriv_shear_comp w u (K.contDiff'.differentiable (by simp) t)]
    exact fun h => K.deriv_ne_zero' t (shear_injective hw u (h.trans (map_zero _).symm))
  injective' := (shear_injective hw u).comp K.injective'
  eq_line' := K.eq_line'.imp fun _ hR t ht => by simp [hR t ht, shear_apply, LongKnot.line]

/-- A sheared long knot is isotopic to the long knot. -/
theorem isotopic_sheared (hw : w 2 = 0) : K.Isotopic (sheared K hw 1) := by
  obtain ⟨R, hR⟩ := K.eq_line'
  refine ⟨sheared K hw, ?_, ⟨R, fun u t ht => ?_⟩, LongKnot.ext fun t => ?_, rfl⟩
  · have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => K p.2 := K.contDiff'.comp contDiff_snd
    have : ContDiff ℝ ∞ fun p : ℝ × ℝ => K p.2 - p.1 • (coord 2 (K p.2) • w) :=
      h.sub (contDiff_fst.smul (((coord 2).contDiff.comp h).smul contDiff_const))
    simpa [sheared, shear_apply] using this
  · simp [sheared, hR t ht, shear_apply, LongKnot.line]
  · simp [sheared, shear_apply]

/-- **Every long knot is isotopic to a long knot with regular projection.** -/
theorem exists_isotopic_isRegular : ∃ K', K.Isotopic K' ∧ K'.IsRegular := by
  obtain ⟨v, hv, h1, h2, h3⟩ := (dense_regular_directions (γ := fun _ : Fin 1 => K.toFun)
    fun _ => K.contDiff'.of_le (WithTop.coe_le_coe.2 le_top)).inter_open_nonempty {v | v 2 ≠ 0}
      (isOpen_ne_fun (coord 2).continuous continuous_const) ⟨EuclideanSpace.single 2 1, by simp⟩
  have hw : (!₂[v 0 / v 2, v 1 / v 2, 0] : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by simp
  refine ⟨sheared K hw 1, isotopic_sheared K hw, ?_⟩
  set w : EuclideanSpace ℝ (Fin 3) := !₂[v 0 / v 2, v 1 / v 2, 0]
  let A := vertProjL.comp (shear w 1)
  have hd (t : ℝ) : deriv (sheared K hw 1).proj t = A (deriv K.toFun t) := by
    rw [deriv_proj]
    exact congrArg vertProj (deriv_shear_comp w 1 (K.contDiff'.differentiable (by simp) t))
  have hA {p q : EuclideanSpace ℝ (Fin 3)} (h : A p = A q) : ∃ r : ℝ, p - q = r • v :=
    ⟨_, sub_eq_smul_of_vertProj_shear_eq hv h⟩
  have hne {s t r : ℝ} (hst : s ≠ t) (h : K s - K t = r • v) : r ≠ 0 := fun h0 =>
    hst (K.injective' (sub_eq_zero.1 (by rw [h, h0, zero_smul])))
  refine ⟨fun t h => ?_, fun s t hst h => ?_, fun s t u h h' => ?_⟩
  · rw [hd, ← map_zero A] at h
    obtain ⟨r, hr⟩ := hA h
    exact h1 0 t (K.deriv_ne_zero' t)
      (Submodule.mem_span_singleton.2 ⟨r, by rw [← hr, sub_zero]⟩)
  · obtain ⟨r, hr⟩ := hA h
    have hli := Fintype.linearIndependent_iff.1 (h2 0 0 s t r (hne hst hr) hr)
    rw [hd, hd, LinearIndependent.pair_iff]
    intro a b hab
    rw [← map_smul, ← map_smul, ← map_add, ← map_zero A] at hab
    obtain ⟨c, hc⟩ := hA hab
    have := hli ![a, b, -c] (by simp [Fin.sum_univ_three, ← hc])
    exact ⟨this 0, this 1⟩
  · by_contra! hcon
    obtain ⟨r, hr⟩ := hA h
    obtain ⟨r', hr'⟩ := hA h'
    exact h3 0 0 0 s t u r r' (hne hcon.1 hr) (hne hcon.2.1 hr')
      (hne hcon.2.2 (by rw [add_smul, ← hr, ← hr', sub_add_sub_cancel])) hr hr'

end SharedLemmas.LongKnot
