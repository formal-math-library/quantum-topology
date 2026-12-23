/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.GermCover

/-!
# Uniform covers along a family of germs of tangles, and the cover by wall discs

Along a smooth family of germs of tangles, a cover of the shadows of the core points by sets with
a given property has a Lebesgue number in the time and the parameter of the core
(`Skein.KRel.IsTangleGermFamily.exists_pos_forall_exists_of_cover`).  For a wall curve `W` the
property used for the wall presentation is: the closed unit disc of a wall chart, or a closed
set which does not meet the wall.  Such sets exist around every point of the surface, with no
hypothesis on the boundary (`Skein.KRel.exists_wallDisc_or_isClosed`), which gives
`Skein.KRel.IsTangleGermFamily.exists_pos_forall_exists_wallDisc_or_isClosed`.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m : ℕ} {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}

/-- **A Lebesgue number along a family of germs of tangles.**  If the shadow of every core point
of the family has an open neighbourhood contained in a set with the property `P`, there is
`δ > 0` such that for every time `u₀` in `[0, 1]`, every component `k` and every parameter `s₀`
of its core, the shadows of the core points at the times `u` with `|u - u₀| ≤ δ` and the
parameters `s` with `|s - s₀| ≤ δ` all lie in one set with the property `P`. -/
theorem IsTangleGermFamily.exists_pos_forall_exists_of_cover (h : IsTangleGermFamily I X C A)
    {P : Set S → Prop}
    (hP : ∀ u ∈ Icc (0 : ℝ) 1, ∀ (k : Fin n ⊕ Fin m), ∀ s ∈ coreDom (n := n) (m := m) k,
      ∃ D, P D ∧ ∃ V, IsOpen V ∧ (core (C u) (A u) k s).1 ∈ V ∧ V ⊆ D) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u₀ ∈ Icc (0 : ℝ) 1, ∀ (k : Fin n ⊕ Fin m),
      ∀ s₀ ∈ coreDom (n := n) (m := m) k, ∃ D : Set S, P D ∧
        ∀ u ∈ Icc (0 : ℝ) 1, |u - u₀| ≤ δ → ∀ s ∈ coreDom (n := n) (m := m) k, |s - s₀| ≤ δ →
          (core (C u) (A u) k s).1 ∈ D := by
  have hIcc : ∀ k : Fin n ⊕ Fin m, Icc (0 : ℝ) 1 ⊆ coreDom (n := n) (m := m) k := by
    rintro (i | j)
    · exact subset_univ _
    · exact subset_rfl
  -- a Lebesgue number for each component
  have hk : ∀ k : Fin n ⊕ Fin m, ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ∃ D : Set S, P D ∧ ∀ y ∈ (univ : Set ℝ) ×ˢ coreDom (n := n) (m := m) k, dist y x < δ →
        (core (C y.1) (A y.1) k y.2).1 ∈ D := fun k =>
    exists_pos_forall_exists_of_continuousOn (T := univ ×ˢ coreDom (n := n) (m := m) k)
      (isCompact_Icc.prod isCompact_Icc) (fun x hx => ⟨mem_univ _, hIcc k hx.2⟩)
      (h.continuousOn_core_fst k) fun x hx => hP x.1 hx.1 k x.2 (hIcc k hx.2)
  choose δ hδ hch using hk
  obtain ⟨δ₀, hδ₀, hδ₀le⟩ := NormalBand.exists_pos_forall_le δ hδ
  refine ⟨δ₀ / 2, half_pos hδ₀, fun u₀ hu₀ k s₀ hs₀ => ?_⟩
  have hlt : δ₀ / 2 < δ k := by
    have := hδ₀le k
    linarith
  rcases k with i | j
  · -- a closed component: move the parameter into `[0, 1]` by the period
    obtain ⟨D, hD, hball⟩ := hch (Sum.inl i) (u₀, Int.fract s₀)
      ⟨hu₀, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    refine ⟨D, hD, fun u hu huu s _ hss => ?_⟩
    have hmem : dist ((u, s - ⌊s₀⌋) : ℝ × ℝ) (u₀, Int.fract s₀) < δ (Sum.inl i) := by
      have h1 : s - ⌊s₀⌋ - Int.fract s₀ = s - s₀ := by
        rw [Int.fract]
        ring
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, h1]
      constructor <;> linarith
    have hval := hball (u, s - ⌊s₀⌋) ⟨mem_univ _, mem_univ _⟩ hmem
    have hper := apply_add_int_of_periodic ((h.isTangleGerm hu).closed.2.1 i) ⌊s₀⌋ (s - ⌊s₀⌋) 0
    rw [sub_add_cancel] at hper
    rw [core_inl] at hval ⊢
    rw [hper]
    exact hval
  · -- an arc
    obtain ⟨D, hD, hball⟩ := hch (Sum.inr j) (u₀, s₀) ⟨hu₀, hs₀⟩
    refine ⟨D, hD, fun u hu huu s hs hss => hball (u, s) ⟨mem_univ _, hs⟩ ?_⟩
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    constructor <;> linarith

variable [FiniteDimensional ℝ E]

/-- A point off a closed subset of a surface has a closed neighbourhood which does not meet
it. -/
theorem exists_isClosed_mem_nhds_disjoint [T2Space S] (I : ModelWithCorners ℝ E H) {W : Set S}
    (hW : IsClosed W) {x : S} (hx : x ∉ W) : ∃ D ∈ 𝓝 x, IsClosed D ∧ Disjoint D W := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace H S
  obtain ⟨D, hD, hDW, hDc⟩ := local_compact_nhds (hW.isOpen_compl.mem_nhds hx)
  exact ⟨D, hD, hDc.isClosed, disjoint_left.2 fun y hy hyW => hDW hy hyW⟩

variable [IsManifold I ∞ S]

/-- **Wall discs and closed sets off the wall.**  Let `W` be a wall curve of the oriented surface
`S`.  Every point of `S` has an open neighbourhood contained in a set `D` which is the closed
unit disc of a wall chart, or a closed set which does not meet `W`. -/
theorem exists_wallDisc_or_isClosed [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {W : Set S} (hW : IsWallCurve I W) (x : S) :
    ∃ D : Set S,
      ((∃ e ψ, IsWallChart o W e ψ ∧ D = e.symm '' Metric.closedBall 0 1) ∨
        (IsClosed D ∧ Disjoint D W)) ∧
      ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ D := by
  by_cases hxW : x ∈ W
  · obtain ⟨e, ψ, hch, hxe, hex, -⟩ := exists_isWallChart hE o hW hxW Filter.univ_mem
    refine ⟨_, Or.inl ⟨e, ψ, hch, rfl⟩, e.source ∩ e ⁻¹' Metric.ball 0 1,
      e.isOpen_inter_preimage Metric.isOpen_ball, ⟨hxe, ?_⟩,
      fun y hy => ⟨e y, Metric.ball_subset_closedBall hy.2, e.left_inv hy.1⟩⟩
    rw [mem_preimage, hex]
    exact Metric.mem_ball_self one_pos
  · obtain ⟨D, hD, hDc, hDW⟩ := exists_isClosed_mem_nhds_disjoint I hW.isClosed hxW
    exact ⟨D, Or.inr ⟨hDc, hDW⟩, interior D, isOpen_interior, mem_interior_iff_mem_nhds.2 hD,
      interior_subset⟩

/-- **Uniform wall discs along a family of germs of tangles.**  Let `W` be a wall curve of the
oriented surface `S`.  For a smooth family of germs of tangles there is `δ > 0` such that for
every time `u₀` in `[0, 1]`, every component `k` and every parameter `s₀` of its core, the
shadows of the core points at the times `u` with `|u - u₀| ≤ δ` and the parameters `s` with
`|s - s₀| ≤ δ` all lie in one set `D` which is the closed unit disc of a wall chart, or a closed
set which does not meet `W`. -/
theorem IsTangleGermFamily.exists_pos_forall_exists_wallDisc_or_isClosed [T2Space S]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S) {W : Set S}
    (hW : IsWallCurve I W) (h : IsTangleGermFamily I X C A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u₀ ∈ Icc (0 : ℝ) 1, ∀ (k : Fin n ⊕ Fin m),
      ∀ s₀ ∈ coreDom (n := n) (m := m) k, ∃ D : Set S,
        ((∃ e ψ, IsWallChart o W e ψ ∧ D = e.symm '' Metric.closedBall 0 1) ∨
          (IsClosed D ∧ Disjoint D W)) ∧
        ∀ u ∈ Icc (0 : ℝ) 1, |u - u₀| ≤ δ → ∀ s ∈ coreDom (n := n) (m := m) k, |s - s₀| ≤ δ →
          (core (C u) (A u) k s).1 ∈ D :=
  h.exists_pos_forall_exists_of_cover fun _ _ _ _ _ => exists_wallDisc_or_isClosed hE o hW _

end Skein.KRel
