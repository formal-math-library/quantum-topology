/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.GluedChain

/-!
# The chains of an arc system glued to a fan are disjoint arcs

Let two triangulated surfaces be glued along an edge of each, and let the arcs of an arc system
`x` of the first one and of an arc system `y` of the second one (the fan) form chains in the
glued surface, as in `Canon/Lemmas/QuantumTrace/Unique/GluedChain.lean`: the `i`-th arc of the
fan starts on the glued edge at the end `ends i` of `x`, and no arc of the fan ends on the glued
edge.  This file shows that the chains are pairwise disjoint arcs of the glued surface which
meet its boundary exactly at their two ends, and finds the boundary edges on which they end.

## Main statements

* `Surface.IdealTriangulation.Gluing.map₁_mem_boundary_iff`,
  `Surface.IdealTriangulation.Gluing.map₂_mem_boundary_iff`: the points of a piece that become
  boundary points of the glued surface are the points of its boundary edges other than the
  glued one.
* `Skein.gluedChain_eq_iff`: two points of the chains coincide only if they are the same point
  of the same chain.
* `Skein.gluedChain_mem_boundary_iff`: a chain meets the boundary of the glued surface exactly
  at the two ends of its interval of parameters.
* `Skein.endOn_of_connectedComponentIn_gluedChain_eq`: two ends of chains in one component of
  the boundary are two ends of `x` on one edge, or the far ends of two arcs of the fan on one
  edge.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

universe u v t

namespace Surface.IdealTriangulation.Gluing

variable {S₁ S₂ S : Type u} [TopologicalSpace S₁] [TopologicalSpace S₂] [TopologicalSpace S]
  {F₁ F₂ F : Type v} {E₁ E₂ E : Type t} {T₁ : IdealTriangulation S₁ F₁ E₁}
  {T₂ : IdealTriangulation S₂ F₂ E₂} {T : IdealTriangulation S F E} (G : Gluing T₁ T₂ T)

include G

/-- A point of the first surface lies on an edge of the glued surface that comes from the first
surface exactly if it lies on that edge of the first surface. -/
theorem map₁_mem_edgeSet_iff {a : E₁} {x : S₁} :
    G.map₁ x ∈ T.edgeSet (G.edgeMap₁ a) ↔ x ∈ T₁.edgeSet a := by
  rw [← G.image_edgeSet₁ a, G.map₁_injective.mem_set_image]

/-- A point of the second surface lies on an edge of the glued surface that comes from the
second surface exactly if it lies on that edge of the second surface. -/
theorem map₂_mem_edgeSet_iff {b : E₂} {y : S₂} :
    G.map₂ y ∈ T.edgeSet (G.edgeMap₂ b) ↔ y ∈ T₂.edgeSet b := by
  rw [← G.image_edgeSet₂ b, G.map₂_injective.mem_set_image]

variable [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The points of the first surface that are boundary points of the glued surface are the points
of its boundary edges other than the glued one. -/
theorem map₁_mem_boundary_iff {x : S₁} :
    G.map₁ x ∈ (𝓡∂ 2).boundary S ↔
      ∃ e, T₁.IsBoundaryEdge e ∧ e ≠ G.edge₁ ∧ x ∈ T₁.edgeSet e := by
  constructor
  · intro h
    obtain ⟨e, he, hxe⟩ := mem_boundary_iff.1 h
    rcases G.exists_edgeMap e with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · obtain ⟨ha, hne⟩ := (G.isBoundaryEdge_edgeMap₁_iff a).1 he
      exact ⟨a, ha, hne, G.map₁_mem_edgeSet_iff.1 hxe⟩
    · exfalso
      have hmem : G.map₁ x ∈ T.edgeSet (G.edgeMap₁ G.edge₁) := by
        rw [← G.range_map₁_inter_range_map₂]
        refine ⟨mem_range_self x, ?_⟩
        rw [← G.image_edgeSet₂ b] at hxe
        exact image_subset_range _ _ hxe
      by_cases hb : G.edgeMap₂ b = G.edgeMap₁ G.edge₁
      · exact G.not_isBoundaryEdge_glued (hb ▸ he)
      · exact Set.disjoint_left.1 (T.edgeSet_disjoint hb) hxe hmem
  · rintro ⟨e, he, hne, hx⟩
    exact G.map₁_mem_boundary he hne hx

/-- The points of the second surface that are boundary points of the glued surface are the
points of its boundary edges other than the glued one. -/
theorem map₂_mem_boundary_iff {y : S₂} :
    G.map₂ y ∈ (𝓡∂ 2).boundary S ↔
      ∃ e, T₂.IsBoundaryEdge e ∧ e ≠ G.edge₂ ∧ y ∈ T₂.edgeSet e := by
  constructor
  · intro h
    obtain ⟨e, he, hye⟩ := mem_boundary_iff.1 h
    rcases G.exists_edgeMap e with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exfalso
      have hmem : G.map₂ y ∈ T.edgeSet (G.edgeMap₁ G.edge₁) := by
        rw [← G.range_map₁_inter_range_map₂]
        refine ⟨?_, mem_range_self y⟩
        rw [← G.image_edgeSet₁ a] at hye
        exact image_subset_range _ _ hye
      by_cases ha : G.edgeMap₁ a = G.edgeMap₁ G.edge₁
      · exact G.not_isBoundaryEdge_glued (ha ▸ he)
      · exact Set.disjoint_left.1 (T.edgeSet_disjoint ha) hye hmem
    · obtain ⟨hb, hne⟩ := (G.isBoundaryEdge_edgeMap₂_iff b).1 he
      exact ⟨b, hb, hne, G.map₂_mem_edgeSet_iff.1 hye⟩
  · rintro ⟨e, he, hne, hy⟩
    exact G.map₂_mem_boundary he hne hy

end Surface.IdealTriangulation.Gluing

namespace Skein

open Surface Surface.IdealTriangulation

variable {S T Q : Type u} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace Q]
  {F F₂ FQ : Type v} {E E₂ EQ : Type t} {lam : IdealTriangulation S F E}
  {lam₂ : IdealTriangulation T F₂ E₂} {lamQ : IdealTriangulation Q FQ EQ} {m n : ℕ}
  {G : Gluing lam lam₂ lamQ} {f : Fin m → F} {x : Fin m → ℝ → Fin 3 → ℝ} {g : Fin n → F₂}
  {y : Fin n → ℝ → Fin 3 → ℝ} {ends : Fin n → Fin m × Bool} {ℓ : Fin m × Bool → ℝ}

/-- A point of an arc of an arc system which lies on a boundary edge is an end of the arc, and
this end lies on that edge. -/
theorem IsArcSystem.exists_endOn_of_arcCurve_mem_edgeSet (hx : IsArcSystem lam f x) {e : E}
    (hb : lam.IsBoundaryEdge e) {j : Fin m} {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (h : lam.arcCurve (f j) (x j) τ ∈ lam.edgeSet e) :
    ∃ b : Bool, τ = endParam b ∧ EndOn lam f x (j, b) e := by
  have hj := hx.isFaceArc j
  obtain ⟨f', k, rfl⟩ := lam.side_surjective e
  rw [lam.arcCurve_of_mem _ (hj.mem τ hτ), faceMap_mem_edgeSet_iff_of_isBoundaryEdge hb] at h
  obtain ⟨hf, h0⟩ := h
  rcases (hj.eq_zero_iff τ hτ).1 ⟨_, h0⟩ with rfl | rfl
  · exact ⟨false, rfl, k, h0, by rw [hf]⟩
  · exact ⟨true, rfl, k, h0, by rw [hf]⟩

/-- A point of an arc of the fan other than its start is not a point of the first surface: it
would lie on the glued edge, and so be the far end of the arc. -/
theorem IsArcSystem.map₁_ne_map₂_arcCurve (hy : IsArcSystem lam₂ g y)
    (hy₁ : ∀ i, ¬ EndOn lam₂ g y (i, true) G.edge₂) (s : S) (i : Fin n) {σ : ℝ}
    (hσ : σ ∈ Ioc (0 : ℝ) 1) : G.map₁ s ≠ G.map₂ (lam₂.arcCurve (g i) (y i) σ) := by
  intro h
  obtain ⟨-, -, g', l, -, b, -, e₂, -, hb, -, hb0, -⟩ := (G.map₁_eq_map₂_iff _ _).1 h
  have hmem : lam₂.arcCurve (g i) (y i) σ ∈ lam₂.edgeSet G.edge₂ := by
    rw [← hb, ← e₂]
    exact lam₂.faceMap_mem_edgeSet hb0
  obtain ⟨b', hb', hend⟩ :=
    hy.exists_endOn_of_arcCurve_mem_edgeSet G.isBoundaryEdge₂ ⟨hσ.1.le, hσ.2⟩ hmem
  cases b'
  · exact hσ.1.ne' hb'
  · exact hy₁ i hend

/-- A parameter of a chain which is not a parameter of its arc lies beyond an end where an arc
of the fan starts, by a positive distance which is at most the length of that arc. -/
theorem exists_beyondParam_of_mem_chainDom (hℓ₀ : ∀ p, p ∉ range ends → ℓ p = 0) {j : Fin m}
    {τ : ℝ} (hτ : τ ∈ chainDom ℓ j) (h01 : τ ∉ Icc (0 : ℝ) 1) :
    ∃ (i : Fin n) (b : Bool) (d : ℝ), ends i = (j, b) ∧ 0 < d ∧ d ≤ ℓ (j, b) ∧
      τ = beyondParam b d := by
  obtain ⟨b, d, hd, rfl⟩ := exists_beyondParam_of_notMem h01
  have hle : d ≤ ℓ (j, b) := by
    cases b
    · have := hτ.1
      simp only [beyondParam_false] at this
      linarith
    · have := hτ.2
      simp only [beyondParam_true] at this
      linarith
  have hmem : (j, b) ∈ range ends := by
    by_contra hnot
    rw [hℓ₀ _ hnot] at hle
    linarith
  obtain ⟨i, hi⟩ := hmem
  exact ⟨i, b, d, hi, hd, hle, rfl⟩

/-! ### The chains are disjoint -/

/-- Two points of the chains coincide only if they are the same point of the same chain. -/
theorem gluedChain_eq_iff (hx : IsArcSystem lam f x) (hy : IsArcSystem lam₂ g y)
    (hends : Function.Injective ends)
    (hy₁ : ∀ i, ¬ EndOn lam₂ g y (i, true) G.edge₂)
    (hℓ : ∀ i, 0 < ℓ (ends i)) (hℓ₀ : ∀ p, p ∉ range ends → ℓ p = 0) {j j' : Fin m}
    {τ τ' : ℝ} (hτ : τ ∈ chainDom ℓ j) (hτ' : τ' ∈ chainDom ℓ j') :
    gluedChain G f x g y ends ℓ j τ = gluedChain G f x g y ends ℓ j' τ' ↔ j = j' ∧ τ = τ' := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  by_cases h01 : τ ∈ Icc (0 : ℝ) 1 <;> by_cases h01' : τ' ∈ Icc (0 : ℝ) 1
  · rw [gluedChain_of_mem j h01, gluedChain_of_mem j' h01'] at h
    exact (hx.arcCurve_eq_iff h01 h01').1 (G.map₁_injective h)
  · obtain ⟨i', b', d', hi', hd', hle', rfl⟩ := exists_beyondParam_of_mem_chainDom hℓ₀ hτ' h01'
    have hpos' : 0 < ℓ (j', b') := hi' ▸ hℓ i'
    rw [gluedChain_of_mem j h01, gluedChain_beyondParam hends hi' hd'] at h
    exact absurd h
      (hy.map₁_ne_map₂_arcCurve hy₁ _ i' ⟨div_pos hd' hpos', (div_le_one hpos').2 hle'⟩)
  · obtain ⟨i, b, d, hi, hd, hle, rfl⟩ := exists_beyondParam_of_mem_chainDom hℓ₀ hτ h01
    have hpos : 0 < ℓ (j, b) := hi ▸ hℓ i
    rw [gluedChain_of_mem j' h01', gluedChain_beyondParam hends hi hd] at h
    exact absurd h.symm
      (hy.map₁_ne_map₂_arcCurve hy₁ _ i ⟨div_pos hd hpos, (div_le_one hpos).2 hle⟩)
  · obtain ⟨i, b, d, hi, hd, hle, rfl⟩ := exists_beyondParam_of_mem_chainDom hℓ₀ hτ h01
    obtain ⟨i', b', d', hi', hd', hle', rfl⟩ := exists_beyondParam_of_mem_chainDom hℓ₀ hτ' h01'
    have hpos : 0 < ℓ (j, b) := hi ▸ hℓ i
    have hpos' : 0 < ℓ (j', b') := hi' ▸ hℓ i'
    rw [gluedChain_beyondParam hends hi hd, gluedChain_beyondParam hends hi' hd'] at h
    obtain ⟨rfl, hdd⟩ := (hy.arcCurve_eq_iff ⟨(div_pos hd hpos).le, (div_le_one hpos).2 hle⟩
      ⟨(div_pos hd' hpos').le, (div_le_one hpos').2 hle'⟩).1 (G.map₂_injective h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hi.symm.trans hi')
    rw [div_left_inj' hpos.ne'] at hdd
    exact ⟨rfl, by rw [hdd]⟩

/-! ### The chains and the boundary of the glued surface -/

/-- The end of a chain beyond the end `p` of the arc system lies on a boundary edge of the glued
surface: the image of the edge other than the glued one on which `p` lies, if no arc of the fan
starts at `p`, and else the image of the edge on which the arc of the fan that starts at `p`
ends. -/
theorem exists_gluedChain_mem_edgeSet
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (hside₂ : Function.Injective fun q : F₂ × Fin 3 => lam₂.side q.1 q.2)
    (hx : IsArcSystem lam f x) (hy : IsArcSystem lam₂ g y) (hends : Function.Injective ends)
    (hrange : ∀ p, EndOn lam f x p G.edge₁ ↔ p ∈ Set.range ends)
    (hy₁ : ∀ i, ¬ EndOn lam₂ g y (i, true) G.edge₂)
    (hℓ : ∀ i, 0 < ℓ (ends i)) (hℓ₀ : ∀ p, p ∉ range ends → ℓ p = 0) (p : Fin m × Bool) :
    ∃ e : EQ, lamQ.IsBoundaryEdge e ∧
      gluedChain G f x g y ends ℓ p.1 (beyondParam p.2 (ℓ p)) ∈ lamQ.edgeSet e ∧
      ((∃ a, a ≠ G.edge₁ ∧ EndOn lam f x p a ∧ G.edgeMap₁ a = e) ∨
        ∃ (i : Fin n) (e₂ : E₂), ends i = p ∧ EndOn lam₂ g y (i, true) e₂ ∧
          G.edgeMap₂ e₂ = e) := by
  by_cases hp : p ∈ range ends
  · obtain ⟨i, rfl⟩ := hp
    obtain ⟨e₂, he₂, -⟩ := hy.existsUnique_endOn (i, true)
    have hne : e₂ ≠ G.edge₂ := fun h => hy₁ i (h ▸ he₂)
    refine ⟨G.edgeMap₂ e₂, (G.isBoundaryEdge_edgeMap₂_iff e₂).2
      ⟨Surface.IdealTriangulation.isBoundaryEdge_of_injective hside₂ e₂, hne⟩, ?_,
      Or.inr ⟨i, e₂, rfl, he₂, rfl⟩⟩
    rw [gluedChain_beyondParam hends (i := i) rfl (hℓ i), div_self (hℓ i).ne',
      G.map₂_mem_edgeSet_iff]
    exact hy.arcCurve_mem_edgeSet he₂
  · obtain ⟨a, ha, -⟩ := hx.existsUnique_endOn p
    have hne : a ≠ G.edge₁ := fun h => hp ((hrange p).1 (h ▸ ha))
    refine ⟨G.edgeMap₁ a, (G.isBoundaryEdge_edgeMap₁_iff a).2
      ⟨Surface.IdealTriangulation.isBoundaryEdge_of_injective hside a, hne⟩, ?_,
      Or.inl ⟨a, hne, ha, rfl⟩⟩
    rw [hℓ₀ p hp, beyondParam_zero,
      gluedChain_of_mem p.1 (by cases p.2 <;> simp [endParam]), G.map₁_mem_edgeSet_iff]
    exact hx.arcCurve_mem_edgeSet ha

variable [ChartedSpace (EuclideanHalfSpace 2) Q]

/-- A chain meets the boundary of the glued surface exactly at the two ends of its interval of
parameters. -/
theorem gluedChain_mem_boundary_iff
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (hside₂ : Function.Injective fun q : F₂ × Fin 3 => lam₂.side q.1 q.2)
    (hx : IsArcSystem lam f x) (hy : IsArcSystem lam₂ g y) (hends : Function.Injective ends)
    (hrange : ∀ p, EndOn lam f x p G.edge₁ ↔ p ∈ Set.range ends)
    (hy₁ : ∀ i, ¬ EndOn lam₂ g y (i, true) G.edge₂)
    (hℓ : ∀ i, 0 < ℓ (ends i)) (hℓ₀ : ∀ p, p ∉ range ends → ℓ p = 0) (j : Fin m) {τ : ℝ}
    (hτ : τ ∈ chainDom ℓ j) :
    gluedChain G f x g y ends ℓ j τ ∈ (𝓡∂ 2).boundary Q ↔
      τ = -ℓ (j, false) ∨ τ = 1 + ℓ (j, true) := by
  have hnn : ∀ p, 0 ≤ ℓ p := fun p => by
    by_cases hp : p ∈ range ends
    · obtain ⟨i, rfl⟩ := hp
      exact (hℓ i).le
    · exact (hℓ₀ p hp).ge
  have hends' : ∀ b : Bool, beyondParam b (ℓ (j, b)) = -ℓ (j, false) ∨
      beyondParam b (ℓ (j, b)) = 1 + ℓ (j, true) := fun b => by
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  by_cases h01 : τ ∈ Icc (0 : ℝ) 1
  · rw [gluedChain_of_mem j h01, G.map₁_mem_boundary_iff]
    constructor
    · rintro ⟨e, hb, hne, he⟩
      obtain ⟨b, rfl, hend⟩ := hx.exists_endOn_of_arcCurve_mem_edgeSet hb h01 he
      have hnr : (j, b) ∉ range ends := fun hr =>
        hne ((hx.existsUnique_endOn (j, b)).unique hend ((hrange _).2 hr))
      rw [← beyondParam_zero, ← hℓ₀ _ hnr]
      exact hends' b
    · intro h
      have hb : ∃ b : Bool, τ = endParam b ∧ ℓ (j, b) = 0 := by
        rcases h with rfl | rfl
        · have h1 := hnn (j, false)
          have h2 := h01.1
          have h3 : ℓ (j, false) = 0 := by linarith
          exact ⟨false, by rw [h3, neg_zero]; rfl, h3⟩
        · have h1 := hnn (j, true)
          have h2 := h01.2
          have h3 : ℓ (j, true) = 0 := by linarith
          exact ⟨true, by rw [h3, add_zero]; rfl, h3⟩
      obtain ⟨b, rfl, h0⟩ := hb
      have hnr : (j, b) ∉ range ends := by
        rintro ⟨i, hi⟩
        exact (hℓ i).ne' (hi ▸ h0)
      obtain ⟨e, he, -⟩ := hx.existsUnique_endOn (j, b)
      exact ⟨e, Surface.IdealTriangulation.isBoundaryEdge_of_injective hside e,
        fun h => hnr ((hrange _).1 (h ▸ he)), hx.arcCurve_mem_edgeSet he⟩
  · obtain ⟨i, b, d, hi, hd, hle, rfl⟩ := exists_beyondParam_of_mem_chainDom hℓ₀ hτ h01
    have hpos : 0 < ℓ (j, b) := hi ▸ hℓ i
    rw [gluedChain_beyondParam hends hi hd, G.map₂_mem_boundary_iff]
    constructor
    · rintro ⟨e, hb, hne, he⟩
      obtain ⟨b', hb', -⟩ := hy.exists_endOn_of_arcCurve_mem_edgeSet hb
        ⟨(div_pos hd hpos).le, (div_le_one hpos).2 hle⟩ he
      cases b'
      · exact absurd hb' (div_pos hd hpos).ne'
      · rw [show endParam true = 1 from rfl, div_eq_one_iff_eq hpos.ne'] at hb'
        rw [hb']
        exact hends' b
    · intro h
      have hd' : d = ℓ (j, b) := by
        have h1 := hnn (j, false)
        have h2 := hnn (j, true)
        cases b
        · simp only [beyondParam_false] at h
          rcases h with h | h <;> linarith
        · simp only [beyondParam_true] at h
          rcases h with h | h <;> linarith
      rw [hd', div_self hpos.ne']
      obtain ⟨e, he, -⟩ := hy.existsUnique_endOn (i, true)
      exact ⟨e, Surface.IdealTriangulation.isBoundaryEdge_of_injective hside₂ e,
        fun h => hy₁ i (h ▸ he), hy.arcCurve_mem_edgeSet he⟩

/-- Two ends of chains in one component of the boundary of the glued surface are two ends of
`x`, on no arc of the fan, that lie on one edge other than the glued one, or the far ends of two
arcs of the fan that lie on one edge. -/
theorem endOn_of_connectedComponentIn_gluedChain_eq
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (hside₂ : Function.Injective fun q : F₂ × Fin 3 => lam₂.side q.1 q.2)
    (hx : IsArcSystem lam f x) (hy : IsArcSystem lam₂ g y) (hends : Function.Injective ends)
    (hrange : ∀ p, EndOn lam f x p G.edge₁ ↔ p ∈ Set.range ends)
    (hy₁ : ∀ i, ¬ EndOn lam₂ g y (i, true) G.edge₂)
    (hℓ : ∀ i, 0 < ℓ (ends i)) (hℓ₀ : ∀ p, p ∉ range ends → ℓ p = 0) {p q : Fin m × Bool}
    (hc : connectedComponentIn ((𝓡∂ 2).boundary Q)
        (gluedChain G f x g y ends ℓ p.1 (beyondParam p.2 (ℓ p))) =
      connectedComponentIn ((𝓡∂ 2).boundary Q)
        (gluedChain G f x g y ends ℓ q.1 (beyondParam q.2 (ℓ q)))) :
    (∃ e', e' ≠ G.edge₁ ∧ EndOn lam f x p e' ∧ EndOn lam f x q e') ∨
      ∃ (i i' : Fin n) (e₂ : E₂), ends i = p ∧ ends i' = q ∧ EndOn lam₂ g y (i, true) e₂ ∧
        EndOn lam₂ g y (i', true) e₂ := by
  obtain ⟨e, hb, he, hp⟩ :=
    exists_gluedChain_mem_edgeSet (G := G) hside hside₂ hx hy hends hrange hy₁ hℓ hℓ₀ p
  obtain ⟨e', hb', he', hq⟩ :=
    exists_gluedChain_mem_edgeSet (G := G) hside hside₂ hx hy hends hrange hy₁ hℓ hℓ₀ q
  rw [connectedComponentIn_boundary_eq hb he, connectedComponentIn_boundary_eq hb' he'] at hc
  have hee : e = e' := by
    by_contra hne
    exact Set.disjoint_left.1 (lamQ.edgeSet_disjoint hne) he (hc ▸ he)
  subst hee
  rcases hp with ⟨a, ha, hpa, rfl⟩ | ⟨i, e₂, hi, hie, rfl⟩
  · rcases hq with ⟨a', -, hqa, h⟩ | ⟨i', e₂', -, -, h⟩
    · exact Or.inl ⟨a, ha, hpa, G.edgeMap₁_injective h ▸ hqa⟩
    · exact absurd ((G.edgeMap_eq_iff _ _).1 h.symm).1 ha
  · rcases hq with ⟨a', ha', -, h⟩ | ⟨i', e₂', hi', hie', h⟩
    · exact absurd ((G.edgeMap_eq_iff _ _).1 h).1 ha'
    · exact Or.inr ⟨i, i', e₂, hi, hi', hie, G.edgeMap₂_injective h ▸ hie'⟩

end Skein
