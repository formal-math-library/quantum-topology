/-
The levels of a member of a family of tangles with generic heights: regular levels, levels with
one node, and the exceptional levels.
-/
import Canon.Lemmas.Tangle.LevelWords
import Canon.Lemmas.Tangle.HeightEvents
import Canon.Lemmas.Tangle.DefectFinite
import Canon.Lemmas.Tangle.EventChain

/-!
# The levels of a member of a family with generic heights

The word calculus of `Canon.Lemmas.Tangle.MorseWord` reads a tangle level by level, through its
points with their velocities; the generic properties of the heights of a family of tangles
(`Canon.Lemmas.Tangle.HeightDefects`) are stated through the curves of the family. This file
translates the one into the other and describes every level of a member of the family.

* `TangleB.isNodeOver_of_mem_jets`, `TangleB.IsNodeOver.exists_mem_jets` and the lemmas around
  them: nodes and degenerate points of the height, in terms of points with velocities.
* `TangleB.IsNodeOver.exists_isNode`: a node of the projection over which no degenerate point of
  the height lies is a crossing, a cup or a cap of the diagram.
* `TangleB.IsMorseAt.exists_isLevelWord_or_isLayerAt`: every level of a member in Morse position
  is regular or carries one node.
* `TangleB.HasGenericHeights.level_cases`: at a time with generic heights every level is regular
  or carries one node, or it is the level of a degenerate point of the height, or it carries two
  nodes; in the last two cases the strands beside the exceptional points have words.
-/

open Set Filter Autonomous.WordCat Reidemeister.Smooth
open scoped Topology ContDiff

namespace TangleB

variable {a c : ℕ} {G : ℝ → TangleB a c} {u : ℝ}

/-! ### Points with velocities of a member and the curves of the family -/

/-- The vertical part of the velocity of the projection of a component is the vertical part of
the velocity of the component. -/
theorem snd_deriv_projCurve (G : ℝ → TangleB a c) (k : Fin a ⊕ Fin c) (u t : ℝ) :
    (deriv (projCurve G k u) t).2 = (deriv ((G u).comp k) t).2.2 := by
  rw [deriv_projCurve, comp_eq_familyCurve]
  rfl

/-- The vertical parts of the iterated derivatives of the projection of a component are the
iterated derivatives of the height along the component. -/
theorem snd_iteratedDeriv_projCurve (G : ℝ → TangleB a c) (k : Fin a ⊕ Fin c) (u t : ℝ) (n : ℕ) :
    (iteratedDeriv n (projCurve G k u) t).2 =
      iteratedDeriv n (fun τ => ((G u).comp k τ).2.2) t := by
  have hs : ContDiff ℝ ∞ (projCurve G k u) := by
    have h1 : ContDiff ℝ ∞ (familyCurve G k u) := by
      rw [← comp_eq_familyCurve]
      exact (G u).comp_contDiff k
    exact projL.contDiff.comp h1
  have h := iteratedDeriv_clm_comp (ContinuousLinearMap.snd ℝ ℝ ℝ) n hs t
  rw [comp_eq_familyCurve]
  exact h.symm

/-- A critical point of the height of a member of a family lies over a critical point of the
projection. -/
theorem isCritOver_of_mem_jets {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ (G u).jets)
    (h0 : j.2.2.2 = 0) : IsCritOver G u (proj j.1) := by
  obtain ⟨k, t, ht, rfl⟩ := (mem_jets_iff_familyCurve G u).1 hj
  exact ⟨k, t, ht, rfl, by rw [deriv_projCurve]; exact h0⟩

/-- Two points of a member of a family over one point of the plane lie over a double point of
the projection. -/
theorem isCrossingOver_of_mem_jets {j j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ (G u).jets)
    (hj' : j' ∈ (G u).jets) (hne : j.1 ≠ j'.1) (hp : proj j.1 = proj j'.1) :
    IsCrossingOver G u (proj j.1) := by
  obtain ⟨k, t, ht, rfl⟩ := (mem_jets_iff_familyCurve G u).1 hj
  obtain ⟨k', t', ht', rfl⟩ := (mem_jets_iff_familyCurve G u).1 hj'
  exact ⟨k, t, k', t', ht, ht', hne, rfl, hp.symm⟩

/-- A critical point of the height of a member of a family, and a point over which another
point of the member lies, lie over nodes of the projection. -/
theorem isNodeOver_of_mem_jets {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ (G u).jets)
    (h : j.2.2.2 = 0 ∨ ∃ j' ∈ (G u).jets, j'.1 ≠ j.1 ∧ proj j'.1 = proj j.1) :
    IsNodeOver G u (proj j.1) := by
  rcases h with h0 | ⟨j', hj', hne, hp⟩
  · exact Or.inl (isCritOver_of_mem_jets hj h0)
  · exact Or.inr (isCrossingOver_of_mem_jets hj hj' (Ne.symm hne) hp.symm)

/-- A point of a member of a family at which the projected velocity vanishes lies over a cusp
of the projection. -/
theorem isCuspOver_of_mem_jets {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ (G u).jets)
    (h0 : proj j.2 = 0) : IsCuspOver G u (proj j.1) := by
  obtain ⟨k, t, ht, rfl⟩ := (mem_jets_iff_familyCurve G u).1 hj
  exact ⟨k, t, ht, rfl, by rw [deriv_projCurve]; exact h0⟩

/-- Two points of a member of a family over one point of the plane, the first a critical point
of the height, lie over a double point with a critical branch. -/
theorem isCrossCritOver_of_mem_jets {j j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ (G u).jets)
    (hj' : j' ∈ (G u).jets) (hne : j.1 ≠ j'.1) (hp : proj j.1 = proj j'.1) (h0 : j.2.2.2 = 0) :
    IsCrossCritOver G u (proj j.1) := by
  obtain ⟨k, t, ht, rfl⟩ := (mem_jets_iff_familyCurve G u).1 hj
  obtain ⟨k', t', ht', rfl⟩ := (mem_jets_iff_familyCurve G u).1 hj'
  exact ⟨k, t, k', t', ht, ht', hne, rfl, hp.symm, by rw [deriv_projCurve]; exact h0⟩

/-- Two points of a member of a family over one point of the plane with parallel projected
velocities lie over a tangency of the projection. -/
theorem isTangencyOver_of_mem_jets {j j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ (G u).jets)
    (hj' : j' ∈ (G u).jets) (hne : j.1 ≠ j'.1) (hp : proj j.1 = proj j'.1)
    (hdet : det2 (proj j.2) (proj j'.2) = 0) : IsTangencyOver G u (proj j.1) := by
  obtain ⟨k, t, ht, rfl⟩ := (mem_jets_iff_familyCurve G u).1 hj
  obtain ⟨k', t', ht', rfl⟩ := (mem_jets_iff_familyCurve G u).1 hj'
  exact ⟨k, t, k', t', ht, ht', hne, rfl, hp.symm, by
    rw [deriv_projCurve, deriv_projCurve]; exact hdet⟩

/-- Three points of a member of a family over one point of the plane lie over a triple point
of the projection. -/
theorem isTripleOver_of_mem_jets {j j' j'' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ (G u).jets)
    (hj' : j' ∈ (G u).jets) (hj'' : j'' ∈ (G u).jets) (h12 : j.1 ≠ j'.1) (h13 : j.1 ≠ j''.1)
    (h23 : j'.1 ≠ j''.1) (hp : proj j.1 = proj j'.1) (hp' : proj j.1 = proj j''.1) :
    IsTripleOver G u (proj j.1) := by
  obtain ⟨k, t, ht, rfl⟩ := (mem_jets_iff_familyCurve G u).1 hj
  obtain ⟨k', t', ht', rfl⟩ := (mem_jets_iff_familyCurve G u).1 hj'
  obtain ⟨k'', t'', ht'', rfl⟩ := (mem_jets_iff_familyCurve G u).1 hj''
  exact isTripleOver_of_three ht ht' ht'' h12 h13 h23 hp hp'

/-- A critical point of the height of a member of a family at which the second derivative of
the height vanishes lies over a flat critical point of the projection. -/
theorem isFlatCritOver_of_comp {k : Fin a ⊕ Fin c} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h1 : (deriv ((G u).comp k) t).2.2 = 0)
    (h2 : iteratedDeriv 2 (fun τ => ((G u).comp k τ).2.2) t = 0) :
    IsFlatCritOver G u (proj ((G u).comp k t)) := by
  refine ⟨k, t, mem_familyDomain_of_mem_Icc k ht, ?_, ?_, ?_⟩
  · rw [comp_eq_familyCurve]
    rfl
  · rw [snd_deriv_projCurve]
    exact h1
  · rw [snd_iteratedDeriv_projCurve]
    exact h2

/-- Over a node of the projection of a member of a family lies a critical point of the height
or a point over which another point of the member lies. -/
theorem IsNodeOver.exists_mem_jets {x : ℝ × ℝ} (h : IsNodeOver G u x) :
    ∃ j₀ ∈ (G u).jets, proj j₀.1 = x ∧
      (j₀.2.2.2 = 0 ∨ ∃ j ∈ (G u).jets, j.1 ≠ j₀.1 ∧ proj j.1 = x) := by
  rcases h with ⟨k, t, ht, hx, h0⟩ | ⟨k₁, t₁, k₂, t₂, ht₁, ht₂, hne, hx₁, hx₂⟩
  · refine ⟨_, (mem_jets_iff_familyCurve G u).2 ⟨k, t, ht, rfl⟩, hx, Or.inl ?_⟩
    rw [deriv_projCurve] at h0
    exact h0
  · exact ⟨_, (mem_jets_iff_familyCurve G u).2 ⟨k₁, t₁, ht₁, rfl⟩, hx₁,
      Or.inr ⟨_, (mem_jets_iff_familyCurve G u).2 ⟨k₂, t₂, ht₂, rfl⟩, Ne.symm hne, hx₂⟩⟩

/-- A degenerate point of the height lies over a node of the projection. -/
theorem IsHeightDefectOver.isNodeOver {x : ℝ × ℝ} (h : IsHeightDefectOver G u x) :
    IsNodeOver G u x := by
  rcases h with ⟨k, t, ht, hx, h1, -⟩ | ⟨k₁, t₁, k₂, t₂, h₁, h₂, hne, hx₁, hx₂, -⟩ |
    ⟨k, t, ht, hx, h0⟩ | ⟨k₁, t₁, k₂, t₂, h₁, h₂, hne, hx₁, hx₂, -⟩ | ⟨k, t, hmem, hne, hx⟩
  · exact Or.inl ⟨k, t, ht, hx, h1⟩
  · exact Or.inr ⟨k₁, t₁, k₂, t₂, h₁, h₂, hne, hx₁, hx₂⟩
  · exact Or.inl ⟨k, t, ht, hx, by rw [h0]; rfl⟩
  · exact Or.inr ⟨k₁, t₁, k₂, t₂, h₁, h₂, hne, hx₁, hx₂⟩
  · exact Or.inr ⟨k 0, t 0, k 1, t 1, hmem 0, hmem 1, hne 0 1 (by decide), hx 0, hx 1⟩

/-! ### Nodes and levels of a member of a family -/

/-- A node of the projection of a member of a family over which no degenerate point of the
height lies is a node of the diagram of the member: a crossing, a cup or a cap. -/
theorem IsNodeOver.exists_isNode {x : ℝ × ℝ} (h : IsNodeOver G u x)
    (hdef : ¬ IsHeightDefectOver G u x) : ∃ g, (G u).IsNode x g := by
  obtain ⟨j₀, hj₀, hq, hn⟩ := h.exists_mem_jets
  refine (G u).exists_isNode hj₀ hq hn (fun j hj hjq h0 => hdef ?_)
    (fun κ t ht hκq h1 h2 => hdef ?_) (fun j hj j' hj' hjq hjq' hne => ⟨fun h0 => hdef ?_,
      fun hdet => hdef ?_⟩) fun j hj j' hj' j'' hj'' hjq hjq' hjq'' => ?_
  · rw [← hjq]
    exact Or.inr (Or.inr (Or.inl (isCuspOver_of_mem_jets hj h0)))
  · rw [← hκq]
    exact Or.inl (isFlatCritOver_of_comp ht h1 h2)
  · rw [← hjq]
    exact Or.inr (Or.inl (isCrossCritOver_of_mem_jets hj hj' hne (hjq.trans hjq'.symm) h0))
  · rw [← hjq]
    exact Or.inr (Or.inr (Or.inr (Or.inl
      (isTangencyOver_of_mem_jets hj hj' hne (hjq.trans hjq'.symm) hdet))))
  · by_contra hcon
    push Not at hcon
    apply hdef
    rw [← hjq]
    exact Or.inr (Or.inr (Or.inr (Or.inr (isTripleOver_of_mem_jets hj hj' hj'' hcon.1 hcon.2.2
      hcon.2.1 (hjq.trans hjq'.symm) (hjq.trans hjq''.symm)))))

/-- A level of a member of a family on which no degenerate point of the height lies and on
which all nodes of the projection lie over one point of the plane is regular or carries one
node. -/
theorem exists_isLevelWord_or_isLayerAt_of_forall_not_isHeightDefectOver {z : ℝ}
    (hdef : ∀ x, IsHeightDefectOver G u x → x.2 ≠ z)
    (hnode : ∀ x y, IsNodeOver G u x → IsNodeOver G u y → x.2 = z → y.2 = z → x = y) :
    (∃ l, (G u).IsLevelWord 0 (G u).width z l) ∨ ∃ s, (G u).IsLayerAt 0 (G u).width z s := by
  have hfin : {j | j ∈ (G u).jets ∧ j.1.2.2 = z}.Finite :=
    (G u).finite_jets_height_eq_of_nondegenerate fun k t ht hz h1 h2 =>
      hdef _ (Or.inl (isFlatCritOver_of_comp ht h1 h2)) hz
  obtain ⟨x, hx⟩ : ∃ x : ℝ, ∀ y, IsNodeOver G u y → y.2 = z → y.1 = x := by
    by_cases hex : ∃ y, IsNodeOver G u y ∧ y.2 = z
    · obtain ⟨y₀, hy₀, hz₀⟩ := hex
      exact ⟨y₀.1, fun y hy hz => congrArg Prod.fst (hnode y y₀ hy hy₀ hz hz₀)⟩
    · exact ⟨0, fun y hy hz => absurd ⟨y, hy, hz⟩ hex⟩
  refine (G u).exists_isLevelWord_or_isLayerAt (x := x) hfin (fun j hj hz hne => ?_)
    fun j₀ hj₀ hq hn => ?_
  · refine ⟨fun h0 => hne (hx _ (isNodeOver_of_mem_jets hj (Or.inl h0)) hz), fun j' hj' hp => ?_⟩
    by_contra hne'
    exact hne (hx _ (isNodeOver_of_mem_jets hj (Or.inr ⟨j', hj', hne', hp⟩)) hz)
  · have hno : IsNodeOver G u (x, z) := by
      rw [← hq]
      exact isNodeOver_of_mem_jets hj₀ (by rwa [hq])
    exact hno.exists_isNode fun hd => hdef _ hd rfl

/-- A level of a member of a family on which no node of the projection lies is regular. -/
theorem exists_isLevelWord_of_forall_not_isNodeOver {z : ℝ}
    (h : ∀ x, IsNodeOver G u x → x.2 ≠ z) : ∃ l, (G u).IsLevelWord 0 (G u).width z l := by
  have hfin : {j | j ∈ (G u).jets ∧ j.1.2.2 = z}.Finite :=
    (G u).finite_jets_height_eq_of_nondegenerate fun k t ht hz h1 _ =>
      h _ (isNodeOver_of_mem_jets ((G u).mem_jets_iff_comp.2 ⟨k, t, ht, rfl⟩) (Or.inl h1)) hz
  obtain ⟨l, hl⟩ := (G u).exists_isStrandWord_of_alone (x₀ := 0) (x₁ := (G u).width) hfin
    fun j hj => ⟨fun h0 => h _ (isNodeOver_of_mem_jets hj.1 (Or.inl h0)) hj.2.1,
      fun j' hj' hp => by
        by_contra hne
        exact h _ (isNodeOver_of_mem_jets hj.1 (Or.inr ⟨j', hj', hne, hp⟩)) hj.2.1⟩
  exact ⟨l, (G u).isClearLevel_zero_width z, hl⟩

/-- Every level of a member of a family in Morse position is regular or carries one node. -/
theorem IsMorseAt.exists_isLevelWord_or_isLayerAt (h : IsMorseAt G u) (z : ℝ) :
    (∃ l, (G u).IsLevelWord 0 (G u).width z l) ∨ ∃ s, (G u).IsLayerAt 0 (G u).width z s :=
  exists_isLevelWord_or_isLayerAt_of_forall_not_isHeightDefectOver
    (fun x hx _ => h.not_isHeightDefectOver x hx)
    fun x y hx hy hxz hyz => h.level x y hx hy (hxz.trans hyz.symm)

/-! ### Levels at a time with generic heights -/

/-- Every level of a member of a smooth family with generic heights is finite. -/
theorem HasGenericHeights.finite_jets_height_eq (h : HasGenericHeights G u)
    (hG : IsSmoothFamily G) (z : ℝ) : {j | j ∈ (G u).jets ∧ j.1.2.2 = z}.Finite := by
  refine (G u).finite_jets_height_eq fun k t ht _ => ?_
  by_cases h1 : (deriv ((G u).comp k) t).2.2 = 0
  · by_cases h2 : iteratedDeriv 2 (fun τ => ((G u).comp k τ).2.2) t = 0
    · refine ⟨2, ?_⟩
      rw [← snd_iteratedDeriv_projCurve]
      exact (h.isBirthEvent hG (mem_familyDomain_of_mem_Icc k ht)
        (by rw [snd_deriv_projCurve]; exact h1)
        (by rw [snd_iteratedDeriv_projCurve]; exact h2)).deriv3_ne_zero
    · exact ⟨1, h2⟩
  · exact ⟨0, by rwa [zero_add, iteratedDeriv_one, (G u).deriv_comp_height]⟩

/-- At a time with generic heights the strands of the level of a degenerate point of the
height, on the two sides of the point of the plane under it, have words: the points of the
level that do not lie over that point are regular for the height and alone over their points
of the plane. -/
theorem HasGenericHeights.exists_isStrandWord_left_right (h : HasGenericHeights G u)
    (hG : IsSmoothFamily G) {x : ℝ × ℝ} (hx : IsHeightDefectOver G u x) :
    ∃ L R, (G u).IsStrandWord 0 x.1 x.2 L ∧ (G u).IsStrandWord x.1 (G u).width x.2 R := by
  refine (G u).exists_isStrandWord_left_right (h.finite_jets_height_eq hG x.2)
    fun j hj hz hne => ?_
  have key : IsNodeOver G u (proj j.1) → False := fun hn =>
    hne (congrArg Prod.fst (h.level_defect x (proj j.1) hx hn hz.symm)).symm
  refine ⟨fun h0 => key (isNodeOver_of_mem_jets hj (Or.inl h0)), fun j' hj' hp => ?_⟩
  by_contra hne'
  exact key (isNodeOver_of_mem_jets hj (Or.inr ⟨j', hj', hne', hp⟩))

/-- At a time with generic heights two nodes of the projection at one height, at which no
degenerate point of the height lies, are nodes of the diagram, and the strands of the level on
the left of the two nodes, between them and on their right have words. -/
theorem HasGenericHeights.exists_isNode_isNode (h : HasGenericHeights G u)
    (hG : IsSmoothFamily G) {x y : ℝ × ℝ} (hx : IsNodeOver G u x) (hy : IsNodeOver G u y)
    (hxy : x.1 < y.1) (hz : x.2 = y.2) (hdef : ∀ p, IsHeightDefectOver G u p → p.2 ≠ x.2) :
    ∃ g g' L M R, (G u).IsNode x g ∧ (G u).IsNode y g' ∧ (G u).IsStrandWord 0 x.1 x.2 L ∧
      (G u).IsStrandWord x.1 y.1 x.2 M ∧ (G u).IsStrandWord y.1 (G u).width x.2 R := by
  obtain ⟨g, hg⟩ := hx.exists_isNode fun hd => hdef x hd rfl
  obtain ⟨g', hg'⟩ := hy.exists_isNode fun hd => hdef y hd hz.symm
  have hfin := h.finite_jets_height_eq hG x.2
  have hne : x ≠ y := fun hxy' => hxy.ne (congrArg Prod.fst hxy')
  have hoff : ∀ j ∈ (G u).jets, j.1.2.2 = x.2 → j.1.1 ≠ x.1 → j.1.1 ≠ y.1 →
      j.2.2.2 ≠ 0 ∧ ∀ j' ∈ (G u).jets, proj j'.1 = proj j.1 → j'.1 = j.1 := by
    intro j hj hjz hjx hjy
    have key : IsNodeOver G u (proj j.1) → False := fun hn => by
      rcases h.level_three x y (proj j.1) hx hy hn hz hjz.symm with h1 | h1 | h1
      · exact hne h1
      · exact hjy (congrArg Prod.fst h1).symm
      · exact hjx (congrArg Prod.fst h1).symm
    refine ⟨fun h0 => key (isNodeOver_of_mem_jets hj (Or.inl h0)), fun j' hj' hp => ?_⟩
    by_contra hne'
    exact key (isNodeOver_of_mem_jets hj (Or.inr ⟨j', hj', hne', hp⟩))
  obtain ⟨L, hL⟩ := (G u).exists_isStrandWord_of_alone (x₀ := 0) (x₁ := x.1) hfin
    fun j hj => hoff j hj.1 hj.2.1 hj.2.2.2.ne (hj.2.2.2.trans hxy).ne
  obtain ⟨M, hM⟩ := (G u).exists_isStrandWord_of_alone (x₀ := x.1) (x₁ := y.1) hfin
    fun j hj => hoff j hj.1 hj.2.1 hj.2.2.1.ne' hj.2.2.2.ne
  obtain ⟨R, hR⟩ := (G u).exists_isStrandWord_of_alone (x₀ := y.1) (x₁ := (G u).width) hfin
    fun j hj => hoff j hj.1 hj.2.1 (hxy.trans hj.2.2.1).ne' hj.2.2.1.ne'
  exact ⟨g, g', L, M, R, hg, hg', hL, hM, hR⟩

/-- **The levels of a member of a family with generic heights.**  Every level is regular or
carries one node; or a degenerate point of the height lies at it, over one point of the plane,
and the strands of the level on the two sides of that point have words; or it carries two
nodes of the diagram, and the strands of the level on their left, between them and on their
right have words. -/
theorem HasGenericHeights.level_cases (h : HasGenericHeights G u) (hG : IsSmoothFamily G)
    (z : ℝ) :
    ((∃ l, (G u).IsLevelWord 0 (G u).width z l) ∨ ∃ s, (G u).IsLayerAt 0 (G u).width z s) ∨
      (∃ x, IsHeightDefectOver G u x ∧ x.2 = z ∧
        ∃ L R, (G u).IsStrandWord 0 x.1 z L ∧ (G u).IsStrandWord x.1 (G u).width z R) ∨
      ∃ x y : ℝ × ℝ, x.2 = z ∧ y.2 = z ∧ x.1 < y.1 ∧ ∃ g g' L M R, (G u).IsNode x g ∧
        (G u).IsNode y g' ∧ (G u).IsStrandWord 0 x.1 z L ∧ (G u).IsStrandWord x.1 y.1 z M ∧
        (G u).IsStrandWord y.1 (G u).width z R := by
  by_cases hdef : ∃ x, IsHeightDefectOver G u x ∧ x.2 = z
  · obtain ⟨x, hx, rfl⟩ := hdef
    exact Or.inr (Or.inl ⟨x, hx, rfl, h.exists_isStrandWord_left_right hG hx⟩)
  · push Not at hdef
    by_cases hone : ∀ x y, IsNodeOver G u x → IsNodeOver G u y → x.2 = z → y.2 = z → x = y
    · exact Or.inl (exists_isLevelWord_or_isLayerAt_of_forall_not_isHeightDefectOver hdef hone)
    · push Not at hone
      obtain ⟨x, y, hx, hy, hxz, hyz, hne⟩ := hone
      have hne1 : x.1 ≠ y.1 := fun h1 => hne (Prod.ext h1 (hxz.trans hyz.symm))
      rcases lt_or_gt_of_ne hne1 with hlt | hgt
      · subst hxz
        obtain ⟨g, g', L, M, R, h1, h2, h3, h4, h5⟩ :=
          h.exists_isNode_isNode hG hx hy hlt hyz.symm hdef
        exact Or.inr (Or.inr ⟨x, y, rfl, hyz, hlt, g, g', L, M, R, h1, h2, h3, h4, h5⟩)
      · subst hyz
        obtain ⟨g, g', L, M, R, h1, h2, h3, h4, h5⟩ :=
          h.exists_isNode_isNode hG hy hx hgt hxz.symm hdef
        exact Or.inr (Or.inr ⟨y, x, rfl, hxz, hgt, g, g', L, M, R, h1, h2, h3, h4, h5⟩)

end TangleB
