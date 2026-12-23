/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Diagram.RotationQuotient
import Canon.Lemmas.StandardForms.PeriodicCongruence.QuotientLink

/-!
# The projection of a quotient by a rotation of any period

A quotient by a rotation of order `a b` is a quotient by one of order `b` of a quotient by one of
order `a`.  So what holds for the projections of quotients of prime period holds for every period:
the projection is regular, and its crossings are the images of the crossings upstairs.

## Main results

* `StandardForms.PeriodicCongruence.exists_intermediate_quotient`: quotients in two steps.
* `StandardForms.PeriodicCongruence.exists_isProjectionOf_quotient`: the quotient has a regular
  projection.
* `StandardForms.PeriodicCongruence.mem_crossings_quotient_iff`: crossings lie over crossings.
-/

open scoped Manifold ContDiff
open Knot Diagram

namespace StandardForms.PeriodicCongruence

variable {n m : ℕ}

/-- A quotient by a rotation of order `a b`, with `a` prime, is taken in two steps. -/
theorem exists_intermediate_quotient {a b : ℕ} (ha : a.Prime) (hb : 1 < b)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : L.IsRotationQuotient (a * b) L') :
    ∃ (k : ℕ) (L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k),
      L.IsRotationQuotient a L₁ ∧ L₁.IsRotationQuotient b L' := by
  obtain ⟨k, L₁, hq₁⟩ := (isRotationInvariant_of_mul ha.one_lt hL.1).exists_quotient ha
  obtain ⟨π, φ, hsym, hφ, hpos, hper⟩ := hq₁.1.exists_symmetry
  obtain ⟨κ, ψ, hκ, -, -, hqe, hψ⟩ := exists_projection hq₁ hsym hφ hpos hper
  have hcomp : ∀ x, axisPower b (axisPower a x) = axisPower (a * b) x := fun x => by
    simp only [axisPower_eq_axisPow, axisPow_axisPow]
  refine ⟨k, L₁, hq₁, isRotationInvariant_quotient hb hL.1 hq₁, ?_, fun c y j s h => ?_⟩
  · rw [hL.2.1, hq₁.2.1, Set.image_image]
    simp only [hcomp]
  · obtain ⟨i, rfl⟩ := hκ c
    obtain ⟨t, rfl⟩ := (hψ i).2.2.1 y
    have he : ∀ u, axisPower (a * b) (L i u) = axisPower b (L₁ (κ i) (ψ i u)) := fun u => by
      rw [← hcomp, axisPower_eq_axisPow a, hqe]
    obtain ⟨r, hr, hd⟩ := hL.2.2 i t j s ((he t).trans h)
    refine ⟨r / deriv (ψ i) t, div_pos hr ((hψ i).2.1 t), ?_⟩
    have h1 : HasDerivAt (fun v => axisPower b (L₁ (κ i) v))
        (deriv (fun v => axisPower b (L₁ (κ i) v)) (ψ i t)) (ψ i t) := by
      simp only [axisPower_eq_axisPow]
      exact (((contDiff_axisPow b).comp (L₁.contDiff (κ i))).differentiable (by simp) _).hasDerivAt
    have h2 := (h1.scomp t ((hψ i).1.differentiable (by simp) t).hasDerivAt).deriv
    rw [show (fun u => axisPower (a * b) (L i u)) = _ from funext he] at hd
    rw [← inv_smul_smul₀ ((hψ i).2.1 t).ne' (deriv (fun v => axisPower b (L₁ (κ i) v)) (ψ i t)),
      ← h2, Function.comp_def, hd, smul_smul, inv_mul_eq_div]

/-- **The quotient diagram.**  If the projection of a rotation invariant link is regular, so is
the projection of every quotient. -/
theorem exists_isProjectionOf_quotient {q : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (hL : L.IsRotationQuotient q L')
    {D : PlaneDiagram n} (hD : D.IsProjectionOf L) :
    ∃ D' : PlaneDiagram m, D'.IsProjectionOf L' := by
  induction q using Nat.strong_induction_on generalizing n with
  | _ q ih =>
  have hp := Nat.minFac_prime hL.1.1.ne'
  obtain ⟨b, hb⟩ := q.minFac_dvd
  obtain ⟨a, ha⟩ : ∃ a, q.minFac = a := ⟨_, rfl⟩
  rw [ha] at hp hb
  subst hb
  have hprime : ∀ {l : ℕ} {M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l},
      L.IsRotationQuotient a M → ∃ E : PlaneDiagram l, E.IsProjectionOf M := fun hM => by
    obtain ⟨π, φ, hsym, hφ, hpos, hper⟩ := hM.1.exists_symmetry
    obtain ⟨κ, ψ, hκ, -, -, hq, hψ⟩ := hM.exists_projection hp hsym hφ hpos hper
    exact Diagram.exists_isProjectionOf_quotient hp (exp_two_pi_div_pow hp.ne_zero)
      (exp_two_pi_div_ne_one hp.one_lt) (fun i t => (horiz_ne_zero_iff _).2 (hM.1.2.1 i t)) hD
      hsym hκ hq (fun i => (hψ i).1.differentiable (by simp)) fun i => (hψ i).2.2.1
  have hb0 : b ≠ 0 := fun h => by simpa [h] using Nat.zero_lt_of_lt hL.1.1
  rcases (Nat.one_le_iff_ne_zero.2 hb0).eq_or_lt with rfl | hb1
  · rw [mul_one] at hL
    exact hprime hL
  obtain ⟨k, L₁, hq₁, hq'⟩ := exists_intermediate_quotient hp hb1 hL
  obtain ⟨D₁, hD₁⟩ := hprime hq₁
  exact ih b (lt_mul_left (by omega) hp.one_lt) hq' hD₁

/-- The crossings of the projection of a rotation invariant link lie over the crossings of the
projection of a quotient. -/
theorem mem_crossings_quotient_iff {q : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (hL : L.IsRotationQuotient q L')
    {D : PlaneDiagram n} {D' : PlaneDiagram m} (hD : D.IsProjectionOf L)
    (hD' : D'.IsProjectionOf L') {i : Fin n} {t : ℝ} {c : Fin m} {s : ℝ}
    (h : axisPow q (L i t) = L' c s) : D' c s ∈ D'.crossings ↔ D i t ∈ D.crossings := by
  induction q using Nat.strong_induction_on generalizing n t with
  | _ q ih =>
  have hp := Nat.minFac_prime hL.1.1.ne'
  obtain ⟨b, hb⟩ := q.minFac_dvd
  obtain ⟨a, ha⟩ : ∃ a, q.minFac = a := ⟨_, rfl⟩
  rw [ha] at hp hb
  subst hb
  have hprime : ∀ {l : ℕ} {M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l} {E : PlaneDiagram l}
      {e : Fin l} {y : ℝ}, L.IsRotationQuotient a M → E.IsProjectionOf M →
        axisPow a (L i t) = M e y → (E e y ∈ E.crossings ↔ D i t ∈ D.crossings) := by
    intro l M E e y hM hE he
    obtain ⟨π, φ, hsym, hφ, hpos, hper⟩ := hM.1.exists_symmetry
    obtain ⟨κ, ψ, hκ, -, -, hq, hψ⟩ := hM.exists_projection hp hsym hφ hpos hper
    rw [hE.1, ← he, hq, ← hE.1]
    exact Diagram.mem_crossings_quotient_iff hp (exp_two_pi_div_pow hp.ne_zero)
      (exp_two_pi_div_ne_one hp.one_lt) (fun i t => (horiz_ne_zero_iff _).2 (hM.1.2.1 i t)) hD hE
      hsym hκ hq (fun i => (hψ i).2.2.1) i t
  have hb0 : b ≠ 0 := fun h => by simpa [h] using Nat.zero_lt_of_lt hL.1.1
  rcases (Nat.one_le_iff_ne_zero.2 hb0).eq_or_lt with rfl | hb1
  · rw [mul_one] at hL h
    exact hprime hL hD' h
  obtain ⟨k, L₁, hq₁, hq'⟩ := exists_intermediate_quotient hp hb1 hL
  obtain ⟨D₁, hD₁⟩ := exists_isProjectionOf_quotient hq₁ hD
  obtain ⟨π, φ, hsym, hφ, hpos, hper⟩ := hq₁.1.exists_symmetry
  obtain ⟨κ, ψ, -, -, -, hqe, -⟩ := exists_projection hq₁ hsym hφ hpos hper
  rw [← hprime hq₁ hD₁ (hqe i t)]
  exact ih b (lt_mul_left (by omega) hp.one_lt) hq' hD₁ (by rw [← hqe, axisPow_axisPow, h])

end StandardForms.PeriodicCongruence
