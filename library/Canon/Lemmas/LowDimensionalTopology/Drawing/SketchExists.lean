/-
Every planar code has a sketch with a given outer corner.
-/
import Canon.Lemmas.LowDimensionalTopology.Drawing.SketchRoot

/-!
# Sketches of planar codes

The sweep of a code with face potentials is sketched move by move.  Any crossing may be the last
one, with any of its corners outside; the top row then shows the outer arc.

## Main results

* `LowDimensionalTopology.Sketch.exists_isValid_of_sweepable`: every sweepable state has a sketch.
* `LowDimensionalTopology.Sketch.exists_isValid_top`: a whole code, with a given dart at the outer corner.
-/

open Diagram.Realization

noncomputable section

namespace LowDimensionalTopology.Sketch

variable {n : ℕ} {edge : Fin n × ZMod 4 → Fin n × ZMod 4}

/-- **Every sweepable state has a sketch.** -/
theorem exists_isValid_of_sweepable (over : Fin n → Bool) (hee : ∀ d, edge (edge d) = d)
    {A : Finset (Fin n)} {L : List (Fin n × ZMod 4)} (h : Sweepable edge A L)
    (hs : IsState edge A L) : ∃ s, Sketch.IsValid edge over A L s := by
  induction h with
  | nil => exact ⟨_, isValid_nil⟩
  | root c hc _ ih =>
    obtain ⟨s, hs'⟩ := ih (hs.root hc)
    obtain ⟨s', -, h', -⟩ :=
      IsValid.root (over := over) (i := 0) hs hee hc (by simpa using hs')
    exact ⟨s', h'⟩
  | cross L₁ L₂ p c i hc hp _ ih =>
    obtain ⟨s, hs'⟩ := ih (hs.cross hee hc hp)
    exact hs'.cross hs hee hc hp
  | cup L₁ L₂ p q hpq _ ih =>
    obtain ⟨s, hs'⟩ := ih (hs.cup hee hpq)
    exact hs'.cup hs hee hpq

/-- The four darts of a crossing, begun anywhere, are in one cyclic order. -/
private theorem isRotated_fourDarts (c : Fin n) (i : ZMod 4) :
    [(c, (0 : ZMod 4)), (c, 1), (c, 2), (c, 3)] ~r
      [(c, i), (c, i + 1), (c, i + 2), (c, i + 3)] := by
  rcases zmod4_eq i with rfl | rfl | rfl | rfl
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

/-- The potentials do not depend on the first dart of the crossing on the line. -/
private theorem hasPotentials_fourDarts {A : Finset (Fin n)} {c : Fin n} {i : ZMod 4}
    (h : HasPotentials edge A [(c, 0), (c, 1), (c, 2), (c, 3)]) :
    HasPotentials edge A [(c, i), (c, i + 1), (c, i + 2), (c, i + 3)] := by
  have hr := isRotated_fourDarts c i
  have hact : ∀ d, Active A [(c, i), (c, i + 1), (c, i + 2), (c, i + 3)] d ↔
      Active A [(c, 0), (c, 1), (c, 2), (c, 3)] d := fun d => by
    unfold Active
    rw [hr.mem_iff]
  intro z hz hk
  obtain ⟨g, h1, h2, h3⟩ := h z (fun d hd => hz d ((hact d).2 hd)) hk
  exact ⟨g, h1, (Cycle.coe_eq_coe.2 hr) ▸ h2, fun d hd => h3 d ((hact d).1 hd)⟩

/-- **A sketch with a given corner outside.**  A code whose flows have face potentials has a
sketch of the whole code in which the top row is run westwards along an arc with the same face
on its right as the dart `d₀`. -/
theorem exists_isValid_top (over : Fin n → Bool) (hee : ∀ d, edge (edge d) = d)
    (hne : ∀ d, edge d ≠ d)
    (hpot : ∀ z : Fin n × ZMod 4 → ℤ, (∀ d, z (edge d) = -z d) →
      (∀ c, ∑ i : ZMod 4, z (c, i) = 0) →
        ∃ g : Fin n × ZMod 4 → ℚ, (∀ d, g ((edge d).1, (edge d).2 + 1) = g d) ∧
          ∀ d, (z d : ℚ) = g d - g (edge d))
    (d₀ : Fin n × ZMod 4) :
    ∃ (s : Sketch n) (x : Fin n × ZMod 4), Sketch.IsValid edge over Finset.univ [] s ∧
      (x = d₀ ∨ x = edge (d₀.1, d₀.2 + 3)) ∧ s.HasTopRow x := by
  obtain ⟨c, i⟩ := d₀
  have hs := isState_univ edge
  have hp : HasPotentials edge Finset.univ [] := by
    intro z hz hk
    obtain ⟨g, hg1, hg2⟩ := hpot z (fun d => hz d (Or.inl (Finset.mem_univ _)))
      fun c => hk c (Finset.mem_univ _)
    refine ⟨g, fun d _ => ?_, Cycle.Chain.nil _, fun d _ => hg2 d⟩
    have h := hg1 (edge d)
    rwa [hee] at h
  have hs' := isState_fourDarts (i := i) hs (Finset.mem_univ c)
  have hsw := sweepable_of_hasPotentials hee hne _ _ _ le_rfl hs'
    (hasPotentials_fourDarts (hp.root hs hee (Finset.mem_univ c)))
  obtain ⟨s, h⟩ := exists_isValid_of_sweepable over hee hsw hs'
  exact h.root hs hee (Finset.mem_univ c)

end LowDimensionalTopology.Sketch
