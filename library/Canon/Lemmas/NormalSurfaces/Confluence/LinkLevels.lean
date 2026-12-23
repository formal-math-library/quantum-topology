/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Confluence.DualSwitches
import Canon.Lemmas.NormalSurfaces.Confluence.EndPair
import Canon.Lemmas.NormalSurfaces.Confluence.GapBand
import Canon.Lemmas.NormalSurfaces.Pattern.Coordinates
import Canon.Lemmas.NormalSurfaces.Pattern.NoBigon

/-!
# The levels of parallel links

In a closed open state whose corners all cut off as many arcs as there are components, each
component is one level: its crossings have one number from the nearest corner of their edges.
Between two levels lies a gap of one of the two sides, and its colour is that of the level.

* `NormalSurfaces.State.Crossing.level`, `IsParallelLinks`: levels and parallel links.
* `NormalSurfaces.State.IsParallelLinks.componentSetoid_iff`: components are levels.
* `NormalSurfaces.State.IsTubeAt`: the crossings at the ends of a gap between two levels.

This file contains lemmas and auxiliary definitions only.
-/

open StateCircles FlagSurface NormalSurface

namespace NormalSurfaces.State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q : State g N}

/-- The other side has the arcs of the state. -/
theorem arcCount_dual (t : τ) (a b : Fin 4) : Q.dual.arcCount t a b = Q.arcCount t a b := by
  simp [arcCount, switchCount, switchesBefore_dual]

/-- The colour along an edge changes exactly at the switches. -/
theorem mem_iff_even {t : τ} {p q : Fin 4} (hpq : p ≠ q) {x c : Point N} (hx : x.OnEdge p q)
    (hc : c.OnEdge p q) (hc0 : c.1 q = 0) :
    x ∈ Q.pts t ↔ (c ∈ Q.pts t ↔ Even (Q.switchesBefore t p q (x.1 q))) := by
  classical
  induction hj : x.1 q generalizing x with
  | zero =>
    rw [Point.eq_of_edge hpq hx hc (hj.trans hc0.symm)]
    simp [switchesBefore]
  | succ j ih =>
    obtain ⟨z, hz, hzj⟩ := Point.exists_onEdge (N := N) hpq (j := j)
      (by have := x.le_succ q; omega)
    have hI := ih hz hzj
    unfold switchesBefore at hI ⊢
    rw [Nat.count_succ]
    by_cases hs : Q.IsSwitch t p q j
    · obtain ⟨u, v, hu, hv, huj, hvj, hne⟩ := id hs
      rw [Point.eq_of_edge hpq hu hz (huj.trans hzj.symm),
        Point.eq_of_edge hpq hv hx (hvj.trans hj.symm)] at hne
      rw [if_pos hs, Nat.even_add_one]
      tauto
    · have : z ∈ Q.pts t ↔ x ∈ Q.pts t :=
        by_contra fun e => hs ⟨z, x, hz, hx, hzj, hj, e⟩
      rw [if_neg hs, add_zero]
      tauto

namespace Crossing

/-- The number of a crossing from the nearest corner of its edge. -/
noncomputable def level (φ : Q.Crossing) : ℕ :=
  min (φ.switchIndex φ.exists_onEdge.choose φ.exists_onEdge.choose_spec.choose)
    (φ.switchIndex φ.exists_onEdge.choose_spec.choose φ.exists_onEdge.choose)

/-- The level may be read on the edge from either end. -/
theorem OnEdge.level_eq {φ : Q.Crossing} {p q : Fin 4} (h : φ.OnEdge p q) :
    φ.level = min (φ.switchIndex p q) (φ.switchIndex q p) := by
  rcases φ.exists_onEdge.choose_spec.choose_spec.edge_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact min_comm _ _

/-- At the end of an arc the level is the number from the corner of the arc. -/
theorem IsArcEnd.level_eq (hn : Q.HasNoReturn) {φ : Q.Crossing} {b c : Fin 4}
    (h : φ.IsArcEnd b c) (hbal : Q.arcCount φ.tetrahedron φ.face b ≤
      Q.arcCount φ.tetrahedron φ.face c) : φ.level = φ.switchIndex b c := by
  rw [h.1.level_eq]
  have := h.1.switchIndex_reverse
  have := hn.switchCount_eq (t := φ.tetrahedron) h.1.1 h.1.face_ne.1 h.1.face_ne.2
  have := h.2
  omega

/-- Below its far point a crossing is coloured: the colour of the first end decides. -/
theorem OnEdge.near_lt_iff {φ : Q.Crossing} {p q : Fin 4} (h : φ.OnEdge p q) {c : Point N}
    (hc : c.OnEdge p q) (hc0 : c.1 q = 0) :
    φ.near.1 q < φ.far.1 q ↔ (c ∈ Q.pts φ.tetrahedron ↔ Even (φ.switchIndex p q)) := by
  rcases h.step with e | e
  · have := Q.mem_iff_even (t := φ.tetrahedron) h.1 h.2.2 hc hc0
    rw [switchIndex, position, min_eq_right (by omega)]
    have hX := φ.far_notMem
    exact iff_of_false (by omega) fun e' => hX (this.2 e')
  · have := Q.mem_iff_even (t := φ.tetrahedron) h.1 h.2.1 hc hc0
    rw [switchIndex, position, min_eq_left (by omega)]
    exact iff_of_true (by omega) (this.1 φ.near_mem)

end Crossing

/-- A closed open state in which each corner of each face cuts off as many arcs as the surface has
components. -/
structure IsParallelLinks (Q : State g N) : Prop where
  /-- The state is closed. -/
  isClosed : Q.IsClosed
  /-- The state is open. -/
  isOpen : Q.IsOpen
  /-- Each corner cuts off one arc of each component. -/
  arcCount_eq : ∀ t a b, a ≠ b → Q.arcCount t a b = Q.numComponents

namespace IsParallelLinks

variable (h : Q.IsParallelLinks)
include h

/-- There are no returning arcs. -/
theorem hasNoReturn : Q.HasNoReturn :=
  hasNoReturn_of_isClosed_of_isOpen h.isClosed h.isOpen

/-- The other side consists of parallel links as well. -/
theorem dual : Q.dual.IsParallelLinks :=
  ⟨h.isOpen, (isOpen_dual_iff _).2 h.isClosed, fun t a b hab => by
    rw [arcCount_dual, numComponents_dual, h.arcCount_eq t a b hab]⟩

/-- Each edge has two switches for each component. -/
theorem switchCount_eq {t : τ} {p q : Fin 4} (hpq : p ≠ q) :
    Q.switchCount t p q = 2 * Q.numComponents := by
  obtain ⟨h₁, h₂⟩ := thirdCorner_ne p q
  rw [h.hasNoReturn.switchCount_eq hpq h₁ h₂, h.arcCount_eq t _ p h₁, h.arcCount_eq t _ q h₂]
  omega

/-- A crossing is the end of an arc at a corner when its number from there is small. -/
theorem isArcEnd_iff {φ : Q.Crossing} {b c : Fin 4} (he : φ.OnEdge b c) :
    φ.IsArcEnd b c ↔ φ.switchIndex b c < Q.numComponents := by
  rw [Crossing.IsArcEnd, h.arcCount_eq _ _ b he.face_ne.1]
  exact and_iff_right he

/-- The level at the end of an arc. -/
theorem level_eq {φ : Q.Crossing} {b c : Fin 4} (he : φ.IsArcEnd b c) :
    φ.level = φ.switchIndex b c :=
  he.level_eq h.hasNoReturn (by
    rw [h.arcCount_eq _ _ b he.1.face_ne.1, h.arcCount_eq _ _ c he.1.face_ne.2])

/-- There are no more levels than components. -/
theorem level_lt (φ : Q.Crossing) : φ.level < Q.numComponents := by
  obtain ⟨b, c, he⟩ := φ.exists_isArcEnd h.hasNoReturn
  rw [h.level_eq he]
  exact (h.isArcEnd_iff he.1).1 he

/-- Every level occurs at every corner of every face. -/
theorem exists_isArcEnd (t : τ) {a b c : Fin 4} (hbc : b ≠ c) (hb : a ≠ b) (hc : a ≠ c) {i : ℕ}
    (hi : i < Q.numComponents) :
    ∃ φ : Q.Crossing, φ.tetrahedron = t ∧ φ.face = a ∧ φ.IsArcEnd b c ∧
      φ.switchIndex b c = i := by
  obtain ⟨φ, ht, ha, he, rfl⟩ := Q.exists_crossing t hbc hb hc (i := i)
    (by rw [h.switchCount_eq hbc]; omega)
  exact ⟨φ, ht, ha, (h.isArcEnd_iff he).2 hi, rfl⟩

/-- The three changes of a crossing keep its level. -/
theorem componentSetoid_le : Q.componentSetoid ≤ Setoid.ker Crossing.level := by
  refine flagSetoid_le (fun φ => ?_) (fun φ => ?_) fun φ => ?_
  · obtain ⟨b, c, he⟩ := φ.exists_isArcEnd h.hasNoReturn
    have h4 := fourthCorner_ne φ.face b c he.1.face_ne.1 he.1.face_ne.2 he.1.1
    obtain ⟨he', hi⟩ := he.endFlip h.hasNoReturn h4.1.symm h4.2.1.symm h4.2.2.symm
    rw [Setoid.ker_def, h.level_eq he]
    exact hi.symm.trans (h.level_eq he').symm
  · obtain ⟨p, q, he⟩ := φ.exists_onEdge
    rw [Setoid.ker_def, he.level_eq]
    exact (congrArg₂ min he.sideFlip.2.symm he.symm.sideFlip.2.symm).trans
      he.sideFlip.1.level_eq.symm
  · obtain ⟨p, q, he⟩ := φ.exists_onEdge
    rw [Setoid.ker_def, he.level_eq]
    exact (congrArg₂ min he.sheetFlip.2.symm he.symm.sheetFlip.2.symm).trans
      he.sheetFlip.1.level_eq.symm

/-- **The components are the levels.** -/
theorem componentSetoid_iff [Finite τ] {φ ψ : Q.Crossing} :
    Q.componentSetoid φ ψ ↔ φ.level = ψ.level := by
  refine ⟨fun e => h.componentSetoid_le e, fun e => ?_⟩
  let f : Quotient Q.componentSetoid → Fin Q.numComponents :=
    Quotient.lift (fun χ => ⟨χ.level, h.level_lt χ⟩) fun χ ω e' =>
      Fin.ext (h.componentSetoid_le e')
  have hf : Function.Surjective f := fun i => by
    obtain ⟨χ, -, -, he, hi⟩ := h.exists_isArcEnd φ.tetrahedron (a := 0) (b := 1) (c := 2)
      (by decide) (by decide) (by decide) i.2
    exact ⟨Quotient.mk _ χ, Fin.ext ((h.level_eq he).trans hi)⟩
  exact Quotient.exact ((hf.bijective_of_nat_card_le (Nat.card_fin _).ge).1
    (show f (Quotient.mk _ φ) = f (Quotient.mk _ ψ) from Fin.ext e))

end IsParallelLinks

/-- The ends of two arcs at consecutive levels on one edge of a face, with an uncoloured gap
between them. -/
structure IsTubeAt (φ ψ : Q.Crossing) (b c : Fin 4) : Prop where
  /-- The nearer crossing ends an arc at the corner. -/
  left : φ.IsArcEnd b c
  /-- So does the farther. -/
  right : ψ.IsArcEnd b c
  /-- They lie in one tetrahedron. -/
  tetrahedron_eq : ψ.tetrahedron = φ.tetrahedron
  /-- They lie in one face. -/
  face_eq : ψ.face = φ.face
  /-- The levels are consecutive. -/
  index_eq : ψ.switchIndex b c = φ.switchIndex b c + 1
  /-- The gap is uncoloured. -/
  near_lt : φ.near.1 c < φ.far.1 c

namespace IsTubeAt

variable {φ ψ : Q.Crossing} {b c : Fin 4} (h : IsTubeAt φ ψ b c)
include h

/-- Between consecutive levels lies a gap, and the two crossings are its ends. -/
theorem gapEnds :
    Q.IsGap φ.tetrahedron φ.near ψ.near ∧
      Q.IsGapEnds φ.tetrahedron φ.near ψ.near φ ψ := by
  classical
  obtain ⟨hbc, hn0, hf0⟩ := h.left.1
  obtain ⟨-, hn1, hf1⟩ := h.right.1
  have s₁ := h.left.1.step
  have s₂ := h.right.1.step
  have hlt := h.near_lt
  have hidx : Q.switchesBefore φ.tetrahedron b c (ψ.position c) =
      Q.switchesBefore φ.tetrahedron b c (φ.position c) + 1 := by
    have := h.index_eq
    rwa [Crossing.switchIndex, h.tetrahedron_eq] at this
  have hi : φ.position c = φ.near.1 c := min_eq_left hlt.le
  have hij : φ.position c < ψ.position c := lt_of_not_ge fun e => by
    have := Nat.count_monotone (Q.IsSwitch φ.tetrahedron b c) e
    unfold switchesBefore at hidx
    omega
  have hno : ∀ l, φ.position c < l → l < ψ.position c → ¬Q.IsSwitch φ.tetrahedron b c l := by
    intro l h₁ h₂ hl
    have := Nat.count_strict_mono h.left.1.isSwitch h₁
    have := Nat.count_strict_mono hl h₂
    unfold switchesBefore at hidx
    omega
  have hle : ψ.position c ≤ N + 1 := h.right.1.isSwitch.le.trans (Nat.le_succ N)
  have hX : ∀ z : Point N, z.OnEdge b c → φ.near.1 c < z.1 c → z.1 c ≤ ψ.position c →
      z ∉ Q.pts φ.tetrahedron := fun z hz h₁ h₂ hzY =>
    φ.far_notMem ((mem_iff_of_forall_not_isSwitch hbc (show φ.far.1 c ≤ z.1 c by omega)
      (h₂.trans hle) (fun l hl₁ hl₂ => hno l (by omega) (by omega)) hf0 hz rfl rfl).2 hzY)
  have hψ : ψ.far.1 c < ψ.near.1 c := by
    by_contra e
    have hp : ψ.position c = ψ.near.1 c := min_eq_left (by omega)
    exact hX ψ.near hn1 (by omega) hp.ge (h.tetrahedron_eq ▸ ψ.near_mem)
  have hp : ψ.position c = ψ.far.1 c := min_eq_right hψ.le
  have btw : ∀ {z : Point N}, z.OnEdge b c → φ.near.1 c < z.1 c → z.1 c < ψ.near.1 c →
      Point.StrictBetween φ.near z ψ.near := fun hz h₁ h₂ =>
    ⟨b, c, hbc, fun e he he' => ⟨hn0 e he he', hz e he he', hn1 e he he'⟩, h₁, h₂⟩
  refine ⟨⟨φ.near_mem, h.tetrahedron_eq ▸ ψ.near_mem,
      ⟨_, btw hf0 hlt (by omega)⟩, fun z hz => ?_⟩,
    ⟨rfl, h.tetrahedron_eq, h.face_eq, rfl, rfl, btw hf0 hlt (by omega),
      btw hf1 (by omega) hψ⟩⟩
  obtain ⟨hz0, h₁, h₂⟩ := (Point.strictBetween_iff_of_lt hbc
    (fun e he he' => ⟨hn0 e he he', hn1 e he he'⟩) (by omega)).1 hz
  exact hX z hz0 h₁ (by omega)

/-- The nearer crossing determines the other. -/
theorem unique (hn : Q.HasNoReturn) {ω : Q.Crossing} {b' c' : Fin 4}
    (h' : IsTubeAt φ ω b' c') : ω = ψ := by
  obtain ⟨rfl, rfl⟩ := h.left.unique hn h'.left
  exact h'.right.1.eq_of_switchIndex h.right.1 (h'.tetrahedron_eq.trans h.tetrahedron_eq.symm)
    (h'.face_eq.trans h.face_eq.symm) (h'.index_eq.trans h.index_eq.symm)

/-- The next level. -/
theorem level_eq (hP : Q.IsParallelLinks) : ψ.level = φ.level + 1 := by
  rw [hP.level_eq h.left, hP.level_eq h.right, h.index_eq]

/-- The gap read in the other face at its edge. -/
theorem sideFlip (hP : Q.IsParallelLinks) : IsTubeAt φ.sideFlip ψ.sideFlip b c := by
  obtain ⟨he, hi⟩ := h.left.1.sideFlip
  obtain ⟨he', hi'⟩ := h.right.1.sideFlip
  refine ⟨(hP.isArcEnd_iff he).2 (hi ▸ (hP.isArcEnd_iff h.left.1).1 h.left),
    (hP.isArcEnd_iff he').2 (hi' ▸ (hP.isArcEnd_iff h.right.1).1 h.right), h.tetrahedron_eq, ?_,
    (hi'.trans h.index_eq).trans (congrArg (· + 1) hi.symm), h.near_lt⟩
  refine (eq_fourthCorner φ.face b c _ h.left.1.face_ne.1 h.left.1.face_ne.2 h.left.1.1
    (h.face_eq ▸ ψ.sideFlip_face_ne) he'.face_ne.1 he'.face_ne.2).trans
    (eq_fourthCorner φ.face b c _ h.left.1.face_ne.1 h.left.1.face_ne.2 h.left.1.1
      φ.sideFlip_face_ne he.face_ne.1 he.face_ne.2).symm

/-- The gap read in the glued tetrahedron. -/
theorem sheetFlip (hP : Q.IsParallelLinks) :
    IsTubeAt φ.sheetFlip ψ.sheetFlip (g.vertexMap (φ.tetrahedron, φ.face) b)
      (g.vertexMap (φ.tetrahedron, φ.face) c) := by
  have hs : (ψ.tetrahedron, ψ.face) = (φ.tetrahedron, φ.face) :=
    Prod.ext h.tetrahedron_eq h.face_eq
  obtain ⟨he, hi⟩ := h.left.1.sheetFlip
  obtain ⟨he', hi'⟩ := h.right.1.sheetFlip
  rw [hs] at he' hi'
  refine ⟨(hP.isArcEnd_iff he).2 (hi ▸ (hP.isArcEnd_iff h.left.1).1 h.left),
    (hP.isArcEnd_iff he').2 (hi' ▸ (hP.isArcEnd_iff h.right.1).1 h.right),
    congrArg (fun f => (g.partner f).1) hs, congrArg (fun f => (g.partner f).2) hs,
    (hi'.trans h.index_eq).trans (congrArg (· + 1) hi.symm), ?_⟩
  simpa [Crossing.sheetFlip] using h.near_lt

/-- The gap at the other ends of the two arcs. -/
theorem endFlip (hP : Q.IsParallelLinks) :
    ∃ d, IsTubeAt φ.endFlip ψ.endFlip b d := by
  have hn := hP.hasNoReturn
  obtain ⟨hd, hbd, hcd⟩ :=
    fourthCorner_ne φ.face b c h.left.1.face_ne.1 h.left.1.face_ne.2 h.left.1.1
  obtain ⟨he, hi⟩ := h.left.endFlip hn hd.symm hbd.symm hcd.symm
  obtain ⟨he', hi'⟩ := h.right.endFlip hn (h.face_eq.symm ▸ hd.symm) hbd.symm hcd.symm
  refine ⟨_, he, he', ?_, ?_, by rw [hi', hi, h.index_eq], ?_⟩
  · rw [ψ.isOtherEnd_endFlip.2.1, φ.isOtherEnd_endFlip.2.1, h.tetrahedron_eq]
  · rw [ψ.isOtherEnd_endFlip.2.2.1, φ.isOtherEnd_endFlip.2.2.1, h.face_eq]
  -- the corner at `b` lies on both edges
  obtain ⟨o, ho, ho0⟩ := Point.exists_onEdge (N := N) h.left.1.1 (Nat.zero_le (N + 1))
  have ho' : o.OnEdge b (fourthCorner φ.face b c) := fun e hb hd' => by
    by_cases hec : e = c
    · exact hec ▸ ho0
    · exact ho e hb hec
  rw [he.1.near_lt_iff ho' (ho _ hbd hcd), hi, φ.isOtherEnd_endFlip.2.1,
    ← h.left.1.near_lt_iff ho ho0]
  exact h.near_lt

end IsTubeAt

/-- **A gap between two components lies between consecutive levels.** -/
theorem IsParallelLinks.exists_isTubeAt [Finite τ] (h : Q.IsParallelLinks) {t : τ} {p r : Point N}
    (hgap : Q.IsGap t p r) {φ ψ : Q.Crossing} (he : Q.IsGapEnds t p r φ ψ)
    (hne : ¬ Q.componentSetoid φ ψ) :
    ∃ b c, IsTubeAt φ ψ b c ∨ IsTubeAt ψ φ b c := by
  classical
  obtain ⟨x, y, hφe⟩ := φ.exists_onEdge
  -- read the edge so that `p` comes first
  obtain ⟨a, b, hφ, hlt⟩ : ∃ a b, φ.OnEdge a b ∧ φ.near.1 b < φ.far.1 b := by
    rcases hφe.step with e | e
    · refine ⟨y, x, hφe.symm, ?_⟩
      have := hφe.2.1.add_eq hφe.1
      have := hφe.2.2.add_eq hφe.1
      omega
    · exact ⟨x, y, hφe, by omega⟩
  obtain ⟨u, v, huv, h0, h1, h2⟩ := he.far_left
  rw [← he.near_left] at h0 h1
  have hu : u = a ∧ v = b := by
    have hs₁ := Point.weight_add huv fun e ha hb => (h0 e ha hb).1
    have hs₂ := Point.weight_add huv fun e ha hb => (h0 e ha hb).2.1
    have ha₁ := hφ.2.1.add_eq hφ.1
    have ha₂ := hφ.2.2.add_eq hφ.1
    have hua : u = a ∨ u = b := by
      by_contra e
      push Not at e
      have := hφ.2.1 u e.1 e.2
      have := φ.far.le_succ v
      omega
    have hvb : v = a ∨ v = b := by
      by_contra e
      push Not at e
      have := hφ.2.2 v e.1 e.2
      omega
    rcases hua with rfl | rfl <;> rcases hvb with rfl | rfl
    all_goals first | exact ⟨rfl, rfl⟩ | exact absurd rfl huv | omega
  obtain ⟨rfl, rfl⟩ := hu
  have hr : r.OnEdge u v := fun e ha hb => (h0 e ha hb).2.2
  have hbtw : ∀ {z : Point N}, z.OnEdge u v → φ.near.1 v < z.1 v → z.1 v < r.1 v →
      z ∉ Q.pts t := fun hz h₁ h₂ => hgap.notMem_of_between _ ⟨u, v, huv,
    fun e ha hb => ⟨he.near_left ▸ (h0 e ha hb).1, hz e ha hb, (h0 e ha hb).2.2⟩,
    he.near_left ▸ h₁, h₂⟩
  obtain ⟨hψf, hψ₁, hψ₂⟩ := (Point.strictBetween_iff_of_lt huv
    (fun e ha hb => ⟨he.near_left ▸ (h0 e ha hb).1, (h0 e ha hb).2.2⟩)
    (show p.1 v < r.1 v by rw [← he.near_left]; omega)).1 he.far_right
  rw [← he.near_left] at hψ₁
  have hψ : ψ.OnEdge u v := ⟨huv, he.near_right ▸ hr, hψf⟩
  have s₂ := hψ.step
  rw [he.near_right] at s₂
  have s₁ := hφ.step
  have hidx : ψ.switchIndex u v = φ.switchIndex u v + 1 := by
    have hposφ : φ.position v = φ.near.1 v := min_eq_left hlt.le
    have hposψ : ψ.position v = ψ.far.1 v := min_eq_right (by rw [he.near_right]; omega)
    have key : ∀ j, φ.position v < j → j ≤ ψ.position v →
        Q.switchesBefore t u v j = Q.switchesBefore t u v (φ.position v) + 1 := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base =>
        intro _
        unfold switchesBefore
        rw [Nat.count_succ, if_pos (he.tetrahedron_left ▸ hφ.isSwitch)]
      | succ j hj ih =>
        intro hj'
        rw [← ih (by omega)]
        unfold switchesBefore
        rw [Nat.count_succ, if_neg, add_zero]
        rintro ⟨z, w, hz, hw, hzj, hwj, hcol⟩
        exact hcol (iff_of_false (hbtw hz (by omega) (by omega))
          (hbtw hw (by omega) (by omega)))
    rw [Crossing.switchIndex, Crossing.switchIndex, he.tetrahedron_right, he.tetrahedron_left]
    exact key _ (by omega) le_rfl
  have ht : ψ.tetrahedron = φ.tetrahedron := he.tetrahedron_right.trans he.tetrahedron_left.symm
  have r₁ := hφ.switchIndex_reverse
  have r₂ := hψ.switchIndex_reverse
  rw [ht] at r₂
  rw [h.switchCount_eq huv] at r₁ r₂
  have hlev : φ.level ≠ ψ.level := fun e => hne (h.componentSetoid_iff.2 e)
  rw [hφ.level_eq, hψ.level_eq] at hlev
  rcases lt_or_ge (ψ.switchIndex u v) Q.numComponents with hi | hi
  · exact ⟨u, v, Or.inl ⟨(h.isArcEnd_iff hφ).2 (by omega), (h.isArcEnd_iff hψ).2 hi, ht,
      he.face_eq, hidx, hlt⟩⟩
  · refine ⟨v, u, Or.inr ⟨(h.isArcEnd_iff hψ.symm).2 (by omega),
      (h.isArcEnd_iff hφ.symm).2 (by omega), ht.symm, he.face_eq.symm, by omega, ?_⟩⟩
    have := hψ.2.1.add_eq huv
    have := hψ.2.2.add_eq huv
    rw [he.near_right] at *
    omega

end NormalSurfaces.State
