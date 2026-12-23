/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Diagram.RotationParity
import Canon.Lemmas.StandardForms.PeriodicCongruence.CodeCover
import Canon.Lemmas.StandardForms.PeriodicCongruence.QuotientProjection
import Canon.Lemmas.StandardForms.PeriodicCongruence.Winding

/-!
# The covering of codes of a link invariant under a rotation of any order

The code of a regular projection of a link invariant under the rotation by `2π / q` covers the code
of the projection of a quotient.

## Main results

* `StandardForms.PeriodicCongruence.exists_cyclicCover_of_rotation`: the covering.
-/

open scoped Manifold ContDiff
open Knot Diagram Diagram.PD

namespace StandardForms.PeriodicCongruence

variable {n k q : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} {D : PlaneDiagram n} {D' : PlaneDiagram k}
  {π : Equiv.Perm (Fin n)} {φ : Fin n → ℝ → ℝ} {κ : Fin n → Fin k} {ψ : Fin n → ℝ → ℝ}
  {P P' : PD} {o : P.Orientation} {o' : P'.Orientation} {comp : P.Dart → Fin n}
  {par : P.Dart → ℝ} {comp' : P'.Dart → Fin k} {par' : P'.Dart → ℝ}

/-- **The covering of codes of a link invariant under a rotation of order `q`.**  The code of the
diagram of the link covers the code of the diagram of the quotient link, keeping the directions,
and the loops fixed by the covering are the components without crossings that the rotation
carries to themselves. -/
theorem exists_cyclicCover_of_rotation (hL : L.IsRotationQuotient q L') (hD : D.IsProjectionOf L)
    (hD' : D'.IsProjectionOf L')
    (hsym : ∀ i t, Knot.rotZ (2 * Real.pi / q) (L i t) = L (π i) (φ i t))
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi)
    (hκ : Function.Surjective κ) (hκπ : ∀ i, κ (π i) = κ i)
    (hκfib : ∀ i j, κ i = κ j → ∃ m, (⇑π)^[m] i = j)
    (hq : ∀ i t, axisPow q (L i t) = L' (κ i) (ψ i t))
    (hψd : ∀ i, Differentiable ℝ (ψ i)) (hψpos : ∀ i t, 0 < deriv (ψ i) t)
    (hψ : ∀ i, Function.Surjective (ψ i))
    (hψper : ∀ i, ∃ N : ℤ, ∀ t, ψ i (t + 2 * Real.pi) = ψ i t + N * (2 * Real.pi))
    (h : P.IsMarking o D comp par) (h' : P'.IsMarking o' D' comp' par') :
    ∃ C : CyclicCover P P' q, (∀ d, o'.out (C.proj d) = o.out d) ∧
      (∀ d, planeRotation (2 * Real.pi / q) (D (comp ((C.deck d).1, 0)) (par ((C.deck d).1, 0))) =
        D (comp (d.1, 0)) (par (d.1, 0))) ∧
      (∀ d, SameParam (κ (comp d)) (comp' (C.proj d)) (ψ (comp d) (par d)) (par' (C.proj d))) ∧
      C.fixedLoops =
        Nat.card {i : {i : Fin n // ∀ t, D i t ∉ D.crossings} // π i.1 = i.1} := by
  have hq1 : 1 < q := hL.1.1
  have hq0 : q ≠ 0 := by omega
  have hζ := isPrimitiveRoot_exp_two_pi_div hq0
  have hoff : ∀ i t, horiz (L i t) ≠ 0 := fun i t => (horiz_ne_zero_iff _).2 (hL.1.2.1 i t)
  have hz : ∀ i t, D i t = Complex.orthonormalBasisOneI.repr (horiz (L i t)) := fun i t => by
    rw [hD.1, vertProj_eq_repr_horiz]
  have h0 : ∀ i t, D i t ≠ 0 := fun i t e => hoff i t (by
    rwa [hz, LinearIsometryEquiv.map_eq_zero_iff] at e)
  have hφd : ∀ i, Differentiable ℝ (φ i) := fun i => (hφ i).differentiable (by simp)
  have hdown : ∀ i t, planePow q (D i t) = D' (κ i) (ψ i t) := fun i t => by
    rw [hD.1, hD'.1, ← hq, vertProj_axisPow]
  have hcross : ∀ i t, D' (κ i) (ψ i t) ∈ D'.crossings ↔ D i t ∈ D.crossings := fun i t =>
    mem_crossings_quotient_iff hL hD hD' (hq i t)
  have hπ := perm_pow_eq_one_of_rotation hζ.pow_eq_one hsym hφ hpos hper
  refine exists_cyclicCover hq1 h h' (hD.map_planeRotation hsym)
    (fun u v => by rw [planeDet_planeRotation]) (hD.isOver_planeRotation hsym hφd hpos hper)
    hφd hpos hper (planeRotation_iterate hζ.pow_eq_one)
    (fun m i t e => (hζ.pow_eq_one_iff_dvd m).1 (mul_right_cancel₀ (hoff i t) (by
      rw [hz, planeRotation_iterate_repr, EmbeddingLike.apply_eq_iff_eq] at e
      rw [e, one_mul]))) hπ
    (fun i hfree m hm => eq_or_dvd_of_iterate_perm_eq hq1 (planeToComplex_planeRotation q)
      (hD.map_planeRotation hsym) (fun i => (hφ i).continuous) h0 hπ hfree hm)
    (planePow q) (fun x => ?_) κ hκ hκπ hκfib ψ hdown (fun i => (hψd i).continuous)
    (fun i => strictMono_of_deriv_pos (hψpos i)) hψper hcross (fun i => ?_) ?_ ?_ ?_ ?_
  · obtain ⟨z, rfl⟩ := Complex.orthonormalBasisOneI.repr.surjective x
    rw [← Function.iterate_one (⇑(planeRotation _)), planeRotation_iterate_repr, pow_one]
    simp only [planePow, LinearIsometryEquiv.symm_apply_apply, mul_pow, hζ.pow_eq_one, one_mul]
  · refine ⟨fun h t => mt (hcross i t).2 (h _), fun h x => ?_⟩
    obtain ⟨t, rfl⟩ := hψ i x
    exact mt (hcross i t).1 (h t)
  · rintro x ⟨c, c', y, y', hy, hy', hne⟩
    obtain ⟨i, rfl⟩ := hκ c
    obtain ⟨t, rfl⟩ := hψ i y
    refine ⟨D i t, (hcross i t).1 ?_, (hdown i t).trans hy⟩
    exact ⟨κ i, c', ψ i t, y', rfl, hy'.trans hy.symm, hne⟩
  · rintro x ⟨i, -, s, -, rfl, -, -⟩ y ⟨j, -, t, -, rfl, -, -⟩ he
    rw [hz, hz] at he ⊢
    simp only [planePow, LinearIsometryEquiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq] at he
    obtain ⟨m, -, hm⟩ := exists_iterate_rotZ_eq hq0 hζ (hoff i s)
      (y := ofHoriz (horiz (L j t), L i s 2))
      (eq_of_horiz_eq (by rw [horiz_axisPow, horiz_axisPow, horiz_ofHoriz, he])
        (by rw [axisPow_apply_two, axisPow_apply_two, ofHoriz_apply_two]))
    refine ⟨m, ?_⟩
    rw [planeRotation_iterate_repr, ← (horiz_rotZ_iterate _ m (L i s)).1, hm, horiz_ofHoriz]
  · intro i t
    by_cases hc : D i t ∈ D.crossings
    · obtain ⟨j, j', u, u', hj, hj', hne⟩ := hc
      obtain ⟨e, z, hze, hne'⟩ : ∃ e z, D e z = D i t ∧ ¬ SameParam i e t z := by
        by_cases hs : SameParam i j t u
        · exact ⟨j', u', hj', fun hs' => hne (hs.symm.trans hs')⟩
        · exact ⟨j, u, hj, hs⟩
      have he : D' (κ i) (ψ i t) = D' (κ e) (ψ e z) := by rw [← hdown, ← hdown, hze]
      have hne'' : ¬ SameParam (κ i) (κ e) (ψ i t) (ψ e z) := fun hsp => hne' <| L.injective <| by
        have h1 := PlaneDiagram.link_apply_eq_of_sameParam L' hsp
        rw [← hq, ← hq] at h1
        refine eq_of_vertProj_eq_of_apply_two_eq (by rw [← hD.1, ← hD.1, hze]) ?_
        simpa [axisPow_apply_two] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h1
      rw [hD.2 _ _ _ _ hze.symm hne', hD'.2 _ _ _ _ he hne'', ← hq, ← hq, axisPow_apply_two,
        axisPow_apply_two]
    · refine iff_of_false (fun ho => hc ((hcross i t).1 ?_)) fun ho => hc ?_
      · obtain ⟨c, x, hx, hne⟩ := D'.isOver_crossing ho
        exact ⟨κ i, c, ψ i t, x, rfl, hx.symm, hne⟩
      · obtain ⟨c, x, hx, hne⟩ := D.isOver_crossing ho
        exact ⟨i, c, t, x, rfl, hx.symm, hne⟩
  · intro i j s t he
    have hk := planeDet_deriv_quotient hD hq hψd he
    rw [funext (hD'.1 (κ i)), funext (hD'.1 (κ j)),
      deriv_vertProj_comp ((L'.contDiff _).differentiable (by simp) _),
      deriv_vertProj_comp ((L'.contDiff _).differentiable (by simp) _)]
    rw [← mul_pos_iff_of_pos_left (mul_pos (hψpos i s) (hψpos j t)), hk,
      mul_pos_iff_of_pos_left (Complex.normSq_pos.2
        (mul_ne_zero (Nat.cast_ne_zero.2 hq0) (pow_ne_zero _ (hoff i s))))]

end StandardForms.PeriodicCongruence
