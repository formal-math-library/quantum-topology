/-
Homotopies of maps without zeros: bundling, the real line, restriction to small spheres.
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Homotopies of maps without zeros

Maps into the complement of the origin of a space `E` are bundled as continuous maps into the
subtype `{z : E // z ≠ 0}`.  This file gives the passage between homotopies of such bundled maps
and explicit families `H t`, `0 ≤ t ≤ 1`, of maps without zeros.

* `NonvanishingHomotopy.exists_homotopic`: an explicit family without zeros on a set gives bundled
  homotopic maps on the subtype of the set.
* `NonvanishingHomotopy.exists_homotopic_of_segment`: the same when the segments joining the
  values of the two maps avoid the origin; `NonvanishingHomotopy.homotopic_of_segment` is the
  form for bundled maps.
* `NonvanishingHomotopy.mul_pos_of_homotopic`: homotopic maps into the real line without the
  origin have the same sign at every point.
* `NonvanishingHomotopy.exists_sphere_homotopy`: a homotopy of maps without zeros on a punctured
  ball restricts to each small sphere around the centre, read on the unit sphere.
-/

open Metric Set

namespace NonvanishingHomotopy

variable {X E : Type*} [TopologicalSpace X]

/-- A family `H t`, `0 ≤ t ≤ 1`, of maps without zeros on a set `S`, jointly continuous in `t` and
the point, gives bundled maps on the subtype of `S` into the complement of the origin, equal to
`H 0` and `H 1`, which are homotopic. -/
theorem exists_homotopic [TopologicalSpace E] [Zero E] {S : Set X} {f₀ f₁ : X → E}
    (H : ℝ → X → E)
    (hH : ContinuousOn (fun p : ℝ × X => H p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ S))
    (h0 : ∀ y ∈ S, H 0 y = f₀ y) (h1 : ∀ y ∈ S, H 1 y = f₁ y)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ S, H t y ≠ 0) :
    ∃ φ ψ : C({y : X // y ∈ S}, {z : E // z ≠ 0}),
      (∀ y, (φ y : E) = f₀ y) ∧ (∀ y, (ψ y : E) = f₁ y) ∧ φ.Homotopic ψ := by
  have hcont : ∀ t ∈ Icc (0 : ℝ) 1, Continuous fun y : {y : X // y ∈ S} => H t y := by
    intro t ht
    exact hH.comp_continuous (f := fun y : {y : X // y ∈ S} => ((t, (y : X)) : ℝ × X))
      (by fun_prop) (fun y => ⟨ht, y.2⟩)
  refine ⟨⟨fun y => ⟨H 0 y, hne 0 (by simp) y y.2⟩, (hcont 0 (by simp)).subtype_mk _⟩,
    ⟨fun y => ⟨H 1 y, hne 1 (by simp) y y.2⟩, (hcont 1 (by simp)).subtype_mk _⟩,
    fun y => h0 y y.2, fun y => h1 y y.2, ⟨⟨⟨fun p => ⟨H p.1 p.2, hne p.1 p.1.2 p.2 p.2.2⟩, ?_⟩,
      fun y => rfl, fun y => rfl⟩⟩⟩
  refine Continuous.subtype_mk ?_ _
  exact hH.comp_continuous
    (f := fun p : unitInterval × {y : X // y ∈ S} => (((p.1 : ℝ), (p.2 : X)) : ℝ × X))
    (by fun_prop) (fun p => ⟨p.1.2, p.2.2⟩)

/-- Two maps, continuous on a set `S`, such that no segment joining their values at a point of
`S` passes through the origin, give bundled homotopic maps on the subtype of `S` into the
complement of the origin. -/
theorem exists_homotopic_of_segment [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set X}
    {f₀ f₁ : X → E} (hf₀ : ContinuousOn f₀ S) (hf₁ : ContinuousOn f₁ S)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ S, (1 - t) • f₀ y + t • f₁ y ≠ 0) :
    ∃ φ ψ : C({y : X // y ∈ S}, {z : E // z ≠ 0}),
      (∀ y, (φ y : E) = f₀ y) ∧ (∀ y, (ψ y : E) = f₁ y) ∧ φ.Homotopic ψ := by
  refine exists_homotopic (fun t y => (1 - t) • f₀ y + t • f₁ y) ?_ (fun y _ => by simp)
    (fun y _ => by simp) hne
  have h₀ : ContinuousOn (fun p : ℝ × X => f₀ p.2) (Icc (0 : ℝ) 1 ×ˢ S) :=
    hf₀.comp continuousOn_snd fun p hp => hp.2
  have h₁ : ContinuousOn (fun p : ℝ × X => f₁ p.2) (Icc (0 : ℝ) 1 ×ˢ S) :=
    hf₁.comp continuousOn_snd fun p hp => hp.2
  exact ((continuousOn_const.sub continuousOn_fst).smul h₀).add (continuousOn_fst.smul h₁)

/-- Two bundled maps into the complement of the origin are homotopic as soon as no segment
joining their values at a point passes through the origin. -/
theorem homotopic_of_segment [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : C(X, {z : E // z ≠ 0})}
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, (1 - t) • (a y : E) + t • (b y : E) ≠ 0) :
    a.Homotopic b := by
  refine ⟨⟨⟨fun p => ⟨(1 - (p.1 : ℝ)) • (a p.2 : E) + (p.1 : ℝ) • (b p.2 : E),
    hne _ p.1.2 _⟩, ?_⟩, fun y => Subtype.ext ?_, fun y => Subtype.ext ?_⟩⟩
  · exact Continuous.subtype_mk (by fun_prop) _
  · simp
  · simp

/-- Homotopic maps into the real line without the origin have the same sign at every point. -/
theorem mul_pos_of_homotopic {φ ψ : C(X, {z : ℝ // z ≠ 0})} (h : φ.Homotopic ψ) (y : X) :
    0 < (φ y : ℝ) * (ψ y : ℝ) := by
  obtain ⟨F⟩ := h
  -- the path `t ↦ F (t, y)` stays in one of the two half lines
  let γ : unitInterval → ℝ := fun t => (F (t, y) : ℝ)
  have hγ : Continuous γ := continuous_subtype_val.comp (F.continuous.comp (by fun_prop))
  have hγ0 : γ 0 = φ y := by simp [γ]
  have hγ1 : γ 1 = ψ y := by simp [γ]
  have hne : ∀ t, γ t ≠ 0 := fun t => (F (t, y)).2
  by_contra hcon
  have hle : (φ y : ℝ) * (ψ y : ℝ) ≤ 0 := not_lt.1 hcon
  have h0 : (0 : ℝ) ∈ Set.uIcc (γ 0) (γ 1) := by
    rw [hγ0, hγ1, Set.mem_uIcc]
    rcases le_total (φ y : ℝ) 0 with h1 | h1
    · left
      refine ⟨h1, ?_⟩
      by_contra h2
      have : 0 < (φ y : ℝ) * (ψ y : ℝ) :=
        mul_pos_of_neg_of_neg (lt_of_le_of_ne h1 (φ y).2) (not_le.1 h2)
      exact hcon this
    · right
      refine ⟨?_, h1⟩
      by_contra h2
      have : 0 < (φ y : ℝ) * (ψ y : ℝ) :=
        mul_pos (lt_of_le_of_ne h1 (Ne.symm (φ y).2)) (not_le.1 h2)
      exact hcon this
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (a := (0 : unitInterval)) (b := 1)
    hγ.continuousOn h0
  exact hne t ht

/-- A homotopy between maps without zeros on a punctured ball of radius `ε` restricts to the
sphere of each radius `0 < r < ε` around the centre; parametrised by the unit sphere, it is a
jointly continuous family of maps of the unit sphere without zeros. -/
theorem exists_sphere_homotopy [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {ε r : ℝ}
    (hr : 0 < r) (hrε : r < ε) {f₀ f₁ : E → E}
    {φ ψ : C({y : E // y ∈ ball x ε \ {x}}, {z : E // z ≠ 0})}
    (hφ : ∀ y, (φ y : E) = f₀ y) (hψ : ∀ y, (ψ y : E) = f₁ y) (h : φ.Homotopic ψ) :
    ∃ F : unitInterval × sphere (0 : E) 1 → E, Continuous F ∧ (∀ p, F p ≠ 0) ∧
      (∀ u, F (0, u) = f₀ (x + r • (u : E))) ∧ ∀ u, F (1, u) = f₁ (x + r • (u : E)) := by
  obtain ⟨G⟩ := h
  have hmem : ∀ u : sphere (0 : E) 1, x + r • (u : E) ∈ ball x ε \ {x} := by
    intro u
    have hu : ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
        Real.norm_of_nonneg hr.le]
      exact hrε
    · rw [mem_singleton_iff, add_eq_left, smul_eq_zero]
      rintro (h0 | h0)
      · exact hr.ne' h0
      · rw [h0, norm_zero] at hu
        exact zero_ne_one hu
  let ι : sphere (0 : E) 1 → {y : E // y ∈ ball x ε \ {x}} := fun u => ⟨x + r • (u : E), hmem u⟩
  have hι : Continuous ι := Continuous.subtype_mk (by fun_prop) _
  refine ⟨fun p => (G (p.1, ι p.2) : E), ?_, fun p => (G (p.1, ι p.2)).2, fun u => ?_, fun u => ?_⟩
  · exact continuous_subtype_val.comp (G.continuous.comp (by fun_prop))
  · change (G (0, ι u) : E) = _
    rw [G.apply_zero, hφ]
  · change (G (1, ι u) : E) = _
    rw [G.apply_one, hψ]

end NonvanishingHomotopy
