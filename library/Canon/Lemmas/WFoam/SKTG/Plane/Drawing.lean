/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Checks.PlaneGraph.RotationDrawing
import Canon.Lemmas.WFoam.SKTG.Plane.Criterion

/-!
# Diagrams of signed knotted trivalent graphs are drawn in the plane

The Gauss diagrams of signed knotted trivalent graphs are those that are drawn in the plane.

## Main results

* `WFoamB.SKTG.sameCycle_iff_point_eq`: the places around a point are one cycle of the turn.
* `WFoamB.SKTG.isDiagram_iff_exists_straightStarts`: the drawing.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram Equiv CombinatorialMapB Checks.PlaneGraph Set

variable {d : Diagram Bool}

/-- The turn carries a place of a diagram to another one exactly when they lie at the same
crossing, at the same vertex or at the tangle ends. -/
theorem sameCycle_iff_point_eq (hcap : d.caps = 0) (hends : d.ends = 1 ∨ d.ends = 2)
    {σ : Perm {p // p ∈ ports d}} (hσ : ∀ a, (σ a).1 = turn d a.1) (a b : {p // p ∈ ports d}) :
    σ.SameCycle a b ↔ point a.1 = point b.1 := by
  have hit (n : ℕ) (a : {p // p ∈ ports d}) : ((σ ^ n) a).1 = (turn d)^[n] a.1 := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih => rw [pow_succ, Perm.mul_apply, ih, hσ, Function.iterate_succ_apply]
  have hpt (n : ℕ) (p : Port) : point ((turn d)^[n] p) = point p := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, ih, point_turn]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨n, -, rfl⟩ := h.exists_pow_eq'
    rw [hit, hpt]
  · -- every place is reached from the first place at its point
    have key (a : {p // p ∈ ports d}) : ∃ (r : {p // p ∈ ports d}) (j : ℕ), (σ ^ j) r = a ∧
        r.1 = Sum.elim (fun c => Sum.inl (Mark.over c, true)) (Sum.elim
          (fun v => Sum.inr (End.leg v 0)) fun _ => Sum.inr (End.tangle 0)) (point a.1) := by
      rcases (mem_ports_iff hcap).1 a.2 with ⟨c, hc, j, -, hj⟩ | ⟨v, hv, j, -, hj⟩ | ⟨i, hi, hj⟩
      · refine ⟨⟨Sum.inl (Mark.over c, true), (mem_ports_iff hcap).2 (Or.inl ⟨c, hc, 0, by simp⟩)⟩,
          j, Subtype.ext ((hit _ _).trans hj.symm), ?_⟩
        rw [hj, hpt]
        rfl
      · refine ⟨⟨Sum.inr (End.leg v 0), (mem_ports_iff hcap).2
          (Or.inr (Or.inl ⟨v, hv, 0, by simp⟩))⟩, j, Subtype.ext ((hit _ _).trans hj.symm), ?_⟩
        rw [hj, hpt]
        rfl
      · refine ⟨⟨Sum.inr (End.tangle 0), (mem_ports_iff hcap).2
          (Or.inr (Or.inr ⟨0, by omega, rfl⟩))⟩, i, Subtype.ext ((hit _ _).trans ?_), ?_⟩
        · rw [hj]
          rcases hends with h | h <;> rw [h] at hi <;> interval_cases i <;> simp [turn, h]
        · rw [hj]
          rfl
    obtain ⟨r, j, rfl, hr⟩ := key a
    obtain ⟨s, k, rfl, hs⟩ := key b
    obtain rfl : r = s := Subtype.ext (hr.trans (h ▸ hs.symm))
    exact (Perm.SameCycle.refl σ r).pow_left.pow_right

/-- **The diagrams of signed knotted trivalent graphs are drawn in the plane.**  A valid Gauss
diagram without caps and wens, with one or two tangle ends, is one of them exactly when it is drawn
in the plane: its crossings, its vertices and its tangle ends, at which the tangle is closed up, are
points, the pieces of the edges between them are arcs that meet nowhere else, and the places at each
point follow each other counterclockwise in the order that the signs of the crossings and the
numbers of the legs prescribe. -/
theorem isDiagram_iff_exists_straightStarts (d : Diagram Bool) :
    IsDiagram d ↔ d.Valid ∧ d.caps = 0 ∧ Mark.wen ∉ d.marks ∧ (d.ends = 1 ∨ d.ends = 2) ∧
      ∃ (α : Perm {p // p ∈ ports d}) (A : StraightStarts α), (∀ a, (α a).1 = across d a.1) ∧
        (∀ a b, A.base a = A.base b ↔ point a.1 = point b.1) ∧
        ∀ a b, b.1 = turn d a.1 → ∃ τ : ℝ, 0 < τ ∧
          A.bend b - A.base b = Complex.exp (τ * Complex.I) * (A.bend a - A.base a) ∧
          ∀ θ ∈ Ioo 0 τ, ∀ e, A.base e = A.base a →
            A.bend e - A.base e ≠ Complex.exp (θ * Complex.I) * (A.bend a - A.base a) := by
  classical
  refine and_congr_right fun hd => and_congr_right fun hcap => and_congr_right fun hwen =>
    and_congr_right fun hends => ?_
  let _ : Fintype {p // p ∈ ports d} := Fintype.ofFinite _
  obtain ⟨σ, α, hσ, hα, h⟩ := exists_perm_planar_iff hd hcap hwen hends
  have hα₀ (a : {p // p ∈ ports d}) : across d (across d a.1) = a.1 ∧ across d a.1 ≠ a.1 := by
    obtain ⟨l, hl, e | e⟩ := exists_mem_links hd hwen a.2 <;>
      obtain ⟨h1, h2, h3⟩ := across_of_mem_links hd hwen hl <;> rw [e]
    · exact ⟨by rw [h1, h2], h1 ▸ h3.symm⟩
    · exact ⟨by rw [h2, h1], h2 ▸ h3⟩
  have hα₁ (a) : α (α a) = a := Subtype.ext (by rw [hα, hα, (hα₀ a).1])
  have hα₂ (a) : α a ≠ a := fun h => (hα₀ a).2 ((hα a).symm.trans (congrArg _ h))
  have hb (a b : {p // p ∈ ports d}) : b.1 = turn d a.1 ↔ b = σ a := by
    rw [← hσ, Subtype.ext_iff]
  rw [h, hasFacePotentials_iff_euler σ α hα₁ hα₂, ← isGenusZero_iff_euler σ α hα₁ hα₂,
    isGenusZero_iff_exists_straightStarts hα₁ hα₂]
  constructor
  · rintro ⟨A, h₁, h₂, h₃⟩
    refine ⟨α, A, hα, fun a b => ?_, fun a b hab => ?_⟩
    · rw [← sameCycle_iff_point_eq hcap hends hσ]
      refine ⟨h₂ a b, fun h => ?_⟩
      obtain ⟨n, -, rfl⟩ := h.exists_pow_eq'
      clear h
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Perm.mul_apply, h₁, ih]
    · obtain rfl := (hb a b).1 hab
      exact h₃ a
  · rintro ⟨β, A, hβ, h₁, h₃⟩
    obtain rfl : β = α := Equiv.ext fun a => Subtype.ext ((hβ a).trans (hα a).symm)
    refine ⟨A, fun a => (h₁ _ _).2 ?_, fun a b hab => ?_, fun a => h₃ a _ (hσ a)⟩
    · rw [hσ, point_turn]
    · exact (sameCycle_iff_point_eq hcap hends hσ a b).2 ((h₁ a b).1 hab)

end WFoamB.SKTG
