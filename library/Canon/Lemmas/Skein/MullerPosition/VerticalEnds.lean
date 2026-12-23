/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.EndNormal.Prepared
import Canon.Lemmas.Skein.Wall.ThinIsotopic

/-!
# Germs of tangles with ends at marked points, vertical near the ends

A germ of a tangle whose end locus lies on the boundary of the surface, for instance a finite
set of marked points, has thin bands isotopic to those of a germ with the same cores whose arcs
are, near their ends, the vertical ribbons of unit speed over their cores.  For the end locus
equal to the whole boundary this is `Skein.IsTangleParam.exists_isotopicB_verticalEnds`; with a
smaller end locus the isotopy must keep the ends over it, so the statement is made for germs,
whose framing families do not move the cores.

## Main results

* `Skein.KRel.IsTangleGerm.exists_verticalizing_ends_of_subset`: the straightening function of
  the ends.
* `Skein.KRel.IsTangleGerm.exists_thinIsotopic_verticalEnds`: the vertical ribbons near the ends.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] {X : Set S} {n m : ℕ}
  {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- **The straightening function of ends over a part of the boundary.**  For a germ of a tangle
whose end locus lies on the boundary of the surface there are a smooth function `θ` on the
surface with values in `[0, 1]`, equal to `1` on an open set `N` which contains the end points of
the arcs, such that every parameter of a core at whose point `θ` does not vanish is
verticalizable. -/
theorem IsTangleGerm.exists_verticalizing_ends_of_subset (hg : IsTangleGerm I X c a)
    (hX : X ⊆ I.boundary S) :
    ∃ (θ : S → ℝ) (N : Set S), ContMDiff I 𝓘(ℝ) ∞ θ ∧ (∀ x, θ x ∈ Icc (0 : ℝ) 1) ∧ IsOpen N ∧
      (∀ j, ∀ t ∈ ({0, 1} : Set ℝ), (a j (t, 0)).1 ∈ N) ∧ (∀ x ∈ N, θ x = 1) ∧
      ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, θ (core c a k s).1 ≠ 0 →
        IsVerticalizable I (coreDom (n := n) (m := m) k) (Sum.elim c a k) s := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  set W : Set S := Set.range fun q : Fin m × Bool => (a q.1 (cond q.2 1 0, 0)).1 with hW
  obtain ⟨θ, N, hθ, hθ01, hN, hWN, hθN, hstr⟩ :=
    hg.isTangleGermFamily_const.exists_verticalizing_of_forall (W := W)
      (Set.finite_range _).isClosed (by
      intro u _ k s hs hsW
      obtain ⟨⟨j', b⟩, hb'⟩ := hsW
      have ht : (cond b 1 0 : ℝ) ∈ ({0, 1} : Set ℝ) := by cases b <;> simp
      have hb : (core c a k s).1 ∈ I.boundary S := hb' ▸ hX (hg.end_vertical j' _ ht 0).2
      rcases k with i | j
      · exact absurd (TangleStack.mem_boundary_prod_real_iff.2 hb)
          ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
            (hg.closed.2.2.2.2 i s))
      · exact hg.isVerticalizable_end j
          ((hg.mem_boundary_iff j s hs 0).1 (TangleStack.mem_boundary_prod_real_iff.2 hb)))
  refine ⟨θ, N, hθ, hθ01, hN, fun j t ht => hWN ?_, hθN, fun k s hs h => hstr 0 h01 k s hs h⟩
  rcases ht with rfl | rfl
  exacts [⟨(j, false), rfl⟩, ⟨(j, true), rfl⟩]

/-- **Vertical ribbons near the ends.**  A germ of a tangle whose end locus lies on the boundary
has thin bands isotopic, for every labelling of the ends, to those of a germ with the same cores
whose arcs, at the parameters within the distance `w` of the ends, are the vertical ribbons of
unit speed over their cores. -/
theorem IsTangleGerm.exists_thinIsotopic_verticalEnds (hg : IsTangleGerm I X c a)
    (hX : X ⊆ I.boundary S) (L : Type*) :
    ∃ (c' : Fin n → ℝ × ℝ → S × ℝ) (a' : Fin m → ℝ × ℝ → S × ℝ) (w : ℝ),
      IsTangleGerm I X c' a' ∧ 0 < w ∧ w ≤ 1 / 4 ∧ SameCores c' c a' a ∧
      (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, t ≤ w ∨ 1 - w ≤ t → ∀ s,
        a' j (t, s) = ((a j (t, 0)).1, (a j (t, 0)).2 + s)) ∧
      ThinIsotopic I X L c c' a a' := by
  obtain ⟨θ, N, hθ, hθ01, hN, hWN, hθN, hstr⟩ := hg.exists_verticalizing_ends_of_subset hX
  -- the framing made vertical near the end points
  have hF₁ := hg.isTangleGermFamily_const.verticalizeBy hθ hθ01 (lam := id) contDiff_id
    (fun _ hv => hv) fun _ _ => hstr
  have hg₁ := hg.verticalizeBy hθ hθ01 (r := 1) ⟨zero_le_one, le_rfl⟩ hstr
  set a₁ : Fin m → ℝ × ℝ → S × ℝ := fun j => KRel.verticalizeBy θ 1 (a j) with ha₁
  have hcore₁ : ∀ j t, a₁ j (t, 0) = a j (t, 0) := fun j t => verticalizeBy_core θ 1 (a j) t
  obtain ⟨w, hw, hw4, hnear⟩ := hg₁.exists_pos_forall_mem_upward hN fun j t ht => by
    rw [hcore₁]
    exact hWN j t ht
  have hvert : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, t < 2 * w ∨ 1 - 2 * w < t → ∀ s,
      (a₁ j (t, s)).1 = (a j (t, 0)).1 := by
    intro j t ht hn s
    have hmem := (hnear j t ht hn).1
    rw [hcore₁] at hmem
    exact (congrArg Prod.fst (verticalizeBy_one_of_eq_one (b := a j) (hθN _ hmem) s) :)
  -- the heights made to run at unit speed along the transversals near the ends
  obtain ⟨χ, hχ, hχ01, hχ1, hχ0⟩ := exists_contDiff_endCutoff hw hw4
  have hF₂ := hg₁.isTangleGermFamily_unitHeight hχ hχ01 fun j t ht h =>
    ⟨fun s => by rw [hvert j t ht (hχ0 t h) s, hvert j t ht (hχ0 t h) 0],
      (hnear j t ht (hχ0 t h)).2⟩
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨_, _, w, hF₂.isTangleGerm h01, hw, hw4, fun k s _ => ?_, fun j t ht hn s => ?_, ?_⟩
  · rcases k with i | j
    · exact verticalizeBy_core θ 1 (c i) s
    · exact (unitHeight_core (fun t => 1 * χ t) (a₁ j) s).trans (hcore₁ j s)
  · have hχt : (fun t => 1 * χ t) t = 1 := by simpa using hχ1 t hn
    rw [unitHeight_of_eq_one (μ := fun t => 1 * χ t) (KRel.verticalizeBy θ 1 (a j)) hχt,
      hvert j t ht (hn.imp (fun h => by linarith) fun h => by linarith), verticalizeBy_core]
  · have h₁ := hF₁.thinIsotopic (L := L)
    have h₂ := hF₂.thinIsotopic (L := L)
    have e : (fun j => KRel.unitHeight (fun t => 0 * χ t) (a₁ j)) = a₁ := by
      funext j ⟨t, s⟩
      exact unitHeight_of_eq_zero (μ := fun t => 0 * χ t) (a₁ j) (zero_mul _) s
    simp only [id, verticalizeBy_zero] at h₁
    rw [e] at h₂
    exact h₁.trans hg₁ h₂

end Skein.KRel
