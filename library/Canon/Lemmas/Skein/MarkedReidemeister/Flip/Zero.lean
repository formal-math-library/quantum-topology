/-
The graft of the zero profile: changing the marks at one vertex.
-/
import Canon.Lemmas.Skein.MarkedReidemeister.Flip.Graft

/-!
# The graft of the zero profile

The graft of the zero function into a vertex frame of a marked diagram `D` has the curves of
`D`; its only vertex in the window is the vertex of the frame, and the marks there are
prescribed.  With the marks of `D` the graft is `D`; with the opposite marks it is `D` with the
marked corner at the vertex replaced by the opposite corner.

## Main results

* `Diagram.MarkedDiagram.IsVertexFrame.isAhead_fst_iff`, `isAhead_snd_iff`: the marks of a
  diagram on the windows of a vertex frame.
* `Diagram.MarkedDiagram.IsVertexFrame.graft_zero_eq`: the graft of zero with the marks of `D`.
* `Diagram.MarkedDiagram.IsVertexFrame.graft_zero_isAhead_of_eq`, `graft_zero_isAhead_of_ne`:
  the marks of the graft of zero with the opposite marks.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Diagram

/-- The zero function is a profile. -/
theorem isProfile_zero : IsProfile fun _ => 0 where
  contDiff := contDiff_const
  eq_zero _ _ := rfl
  abs_lt _ := by norm_num
  deriv_ne_one X _ := by simp

namespace MarkedDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {n : ℕ}
  {D : MarkedDiagram J F n} {i j : Fin n} {s₀ t₀ : ℝ}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ρ : ℝ}

namespace IsVertexFrame

/-- A point of the diagram which is a point of the second branch at a parameter of its window is
passed at a parameter of one of the two windows. -/
theorem inWindow_of_eq_snd (hf : D.IsVertexFrame i j s₀ t₀ e ρ) {k l : Fin n} {u t : ℝ}
    (h : D k u = D l t) (hl : InWindow j t₀ ρ l t) :
    InWindow i s₀ ρ k u ∨ InWindow j t₀ ρ k u := by
  obtain ⟨hlj, hl⟩ := hl
  subst hlj
  obtain ⟨h1, h2⟩ := hf.apply_eq_snd hl
  rw [← h] at h1 h2
  refine hf.isolated k u h1 ?_ ?_
  · rw [h2]
    simpa using hl
  · rw [h2]
    simpa using hl

/-- The base parameter of the first branch lies in its window. -/
theorem abs_circleCoord_self_lt (s₀ ρ : ℝ) : |circleCoord s₀ ρ s₀| < 6 := by
  rw [circleCoord_self]
  norm_num

/-- A parameter of the first window is a parameter of the vertex of the frame exactly if its
local coordinate vanishes. -/
theorem apply_eq_base_iff_fst (hf : D.IsVertexFrame i j s₀ t₀ e ρ) {u : ℝ}
    (hu : |circleCoord s₀ ρ u| < 6) : D i u = D i s₀ ↔ circleCoord s₀ ρ u = 0 := by
  obtain ⟨h1, h2⟩ := hf.apply_eq_fst hu
  obtain ⟨h3, h4⟩ := hf.apply_eq_fst (abs_circleCoord_self_lt s₀ ρ)
  rw [circleCoord_self] at h4
  constructor
  · intro h
    rw [h, h4, vec2_eq_iff] at h2
    exact h2.1.symm
  · intro h
    rw [h] at h2
    exact e.injOn h1 h3 (h2.trans h4.symm)

/-- A parameter of the second window is a parameter of the vertex of the frame exactly if its
local coordinate vanishes. -/
theorem apply_eq_base_iff_snd (hf : D.IsVertexFrame i j s₀ t₀ e ρ) {u : ℝ}
    (hu : |circleCoord t₀ ρ u| < 6) : D j u = D i s₀ ↔ circleCoord t₀ ρ u = 0 := by
  obtain ⟨h1, h2⟩ := hf.apply_eq_snd hu
  obtain ⟨h3, h4⟩ := hf.apply_eq_fst (abs_circleCoord_self_lt s₀ ρ)
  rw [circleCoord_self] at h4
  constructor
  · intro h
    rw [h, h4, vec2_eq_iff] at h2
    exact h2.1.symm
  · intro h
    rw [h] at h2
    exact e.injOn h1 h3 (h2.trans h4.symm)

/-- On the window of the first branch of a vertex frame, the diagram carries a mark only at the
vertex. -/
theorem isAhead_fst_iff (hf : D.IsVertexFrame i j s₀ t₀ e ρ) {u : ℝ}
    (hu : |circleCoord s₀ ρ u| < 6) :
    D.IsAhead i u ↔ circleCoord s₀ ρ u = 0 ∧ D.IsAhead i s₀ := by
  have hsame : circleCoord s₀ ρ u = 0 → SameParam i i u s₀ := fun h =>
    sameParam_of_circleCoord_eq hf.pos.ne' i (h.trans (circleCoord_self s₀ ρ).symm)
  constructor
  · intro h
    obtain ⟨l, t, hlt, hne⟩ := D.isAhead_crossing h
    have h0 : circleCoord s₀ ρ u = 0 := by
      have h1 := (hf.apply_eq_fst hu).2
      rcases hf.inWindow_of_eq hlt.symm ⟨rfl, hu⟩ with ⟨hli, hl⟩ | ⟨hlj, hl⟩
      · subst hli
        rw [hlt, (hf.apply_eq_fst hl).2, vec2_eq_iff] at h1
        exact (hne (sameParam_of_circleCoord_eq hf.pos.ne' _ h1.1.symm)).elim
      · subst hlj
        rw [hlt, (hf.apply_eq_snd hl).2, vec2_eq_iff] at h1
        exact h1.1.symm.trans h1.2
    exact ⟨h0, (D.isAhead_iff_of_sameParam (hsame h0)).1 h⟩
  · rintro ⟨h0, h⟩
    exact (D.isAhead_iff_of_sameParam (hsame h0)).2 h

/-- On the window of the second branch of a vertex frame, the diagram carries a mark only at the
vertex. -/
theorem isAhead_snd_iff (hf : D.IsVertexFrame i j s₀ t₀ e ρ) {u : ℝ}
    (hu : |circleCoord t₀ ρ u| < 6) :
    D.IsAhead j u ↔ circleCoord t₀ ρ u = 0 ∧ D.IsAhead j t₀ := by
  have hsame : circleCoord t₀ ρ u = 0 → SameParam j j u t₀ := fun h =>
    sameParam_of_circleCoord_eq hf.pos.ne' j (h.trans (circleCoord_self t₀ ρ).symm)
  constructor
  · intro h
    obtain ⟨l, t, hlt, hne⟩ := D.isAhead_crossing h
    have h0 : circleCoord t₀ ρ u = 0 := by
      have h1 := (hf.apply_eq_snd hu).2
      rcases hf.inWindow_of_eq_snd hlt.symm ⟨rfl, hu⟩ with ⟨hli, hl⟩ | ⟨hlj, hl⟩
      · subst hli
        rw [hlt, (hf.apply_eq_fst hl).2, vec2_eq_iff] at h1
        exact h1.2.symm
      · subst hlj
        rw [hlt, (hf.apply_eq_snd hl).2, vec2_eq_iff] at h1
        exact (hne (sameParam_of_circleCoord_eq hf.pos.ne' _ h1.1.symm)).elim
    exact ⟨h0, (D.isAhead_iff_of_sameParam (hsame h0)).1 h⟩
  · rintro ⟨h0, h⟩
    exact (D.isAhead_iff_of_sameParam (hsame h0)).2 h

/-- The graft of the zero profile has the curves of the diagram. -/
theorem graft_zero_apply (hf : D.IsVertexFrame i j s₀ t₀ e ρ) (mA mB : ℝ → Prop) (k : Fin n)
    (u : ℝ) : hf.graft isProfile_zero mA mB k u = D k u :=
  hf.graftFun_eq_of_eq_zero (G := fun _ => 0) (k := k) (u := u) rfl

/-- The graft of the zero profile with the marks of the diagram at the vertex is the diagram. -/
theorem graft_zero_eq (hf : D.IsVertexFrame i j s₀ t₀ e ρ) :
    hf.graft isProfile_zero (fun _ => D.IsAhead i s₀) (fun _ => D.IsAhead j t₀) = D := by
  refine MarkedDiagram.ext (fun k u => hf.graft_zero_apply _ _ k u) fun k u => ?_
  by_cases h1 : InWindow i s₀ ρ k u
  · obtain ⟨hki, h1⟩ := h1
    subst hki
    rw [hf.graft_isAhead_fst _ _ _ h1, hf.isAhead_fst_iff h1]
    constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨h.symm, h'⟩
  · by_cases h2 : InWindow j t₀ ρ k u
    · obtain ⟨hkj, h2⟩ := h2
      subst hkj
      rw [hf.graft_isAhead_snd _ _ _ h2, hf.isAhead_snd_iff h2]
      constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨h.symm, h'⟩
    · exact hf.graft_isAhead_of_not_inWindow _ _ _ h1 h2

/-- The graft of the zero profile with the opposite marks at the vertex: at the parameters of
the vertex the marks of the diagram are changed. -/
theorem graft_zero_isAhead_of_eq (hf : D.IsVertexFrame i j s₀ t₀ e ρ) {k : Fin n} {u : ℝ}
    (h : D k u = D i s₀) :
    (hf.graft isProfile_zero (fun _ => ¬ D.IsAhead i s₀) (fun _ => ¬ D.IsAhead j t₀)).IsAhead
      k u ↔ ¬ D.IsAhead k u := by
  rcases hf.inWindow_of_eq h ⟨rfl, abs_circleCoord_self_lt s₀ ρ⟩ with ⟨hki, h1⟩ | ⟨hkj, h1⟩
  · subst hki
    have h0 := (hf.apply_eq_base_iff_fst h1).1 h
    rw [hf.graft_isAhead_fst _ _ _ h1, hf.isAhead_fst_iff h1, h0]
    simp
  · subst hkj
    have h0 := (hf.apply_eq_base_iff_snd h1).1 h
    rw [hf.graft_isAhead_snd _ _ _ h1, hf.isAhead_snd_iff h1, h0]
    simp

/-- The graft of the zero profile with the opposite marks at the vertex: away from the vertex
the marks of the diagram are kept. -/
theorem graft_zero_isAhead_of_ne (hf : D.IsVertexFrame i j s₀ t₀ e ρ) {k : Fin n} {u : ℝ}
    (h : D k u ≠ D i s₀) :
    (hf.graft isProfile_zero (fun _ => ¬ D.IsAhead i s₀) (fun _ => ¬ D.IsAhead j t₀)).IsAhead
      k u ↔ D.IsAhead k u := by
  by_cases h1 : InWindow i s₀ ρ k u
  · obtain ⟨hki, h1⟩ := h1
    subst hki
    have h0 : circleCoord s₀ ρ u ≠ 0 := fun h0 => h ((hf.apply_eq_base_iff_fst h1).2 h0)
    rw [hf.graft_isAhead_fst _ _ _ h1, hf.isAhead_fst_iff h1]
    constructor
    · rintro ⟨h2, -⟩
      exact (h0 h2.symm).elim
    · rintro ⟨h2, -⟩
      exact (h0 h2).elim
  · by_cases h2 : InWindow j t₀ ρ k u
    · obtain ⟨hkj, h2⟩ := h2
      subst hkj
      have h0 : circleCoord t₀ ρ u ≠ 0 := fun h0 => h ((hf.apply_eq_base_iff_snd h2).2 h0)
      rw [hf.graft_isAhead_snd _ _ _ h2, hf.isAhead_snd_iff h2]
      constructor
      · rintro ⟨h3, -⟩
        exact (h0 h3.symm).elim
      · rintro ⟨h3, -⟩
        exact (h0 h3).elim
    · exact hf.graft_isAhead_of_not_inWindow _ _ _ h1 h2

end IsVertexFrame

end MarkedDiagram

end Diagram
