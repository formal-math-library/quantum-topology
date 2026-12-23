import Canon.Lemmas.RibbonDiagram.Sweep.Winding

/-!
# The two sides of an arc are different regions

The flow that runs once along a component of the link diagram of a finished picture has a
potential on the regions, so the two darts of an arc see different regions.
-/

universe u

namespace RibbonDiagramB

open LinkPicture SweepEvent

variable {C : Type u}

/-- The two darts of an arc of a finished picture see different regions. -/
theorem Reach.kappa_ne_kappa_edge {s : LinkState C} {r : RegionState} (h : Reach ([], s) r)
    (d : Fin s.crossings.length × ZMod 4) : r.kappa d ≠ r.kappa (s.edge d) := by
  classical
  have hp : Paired s 0 := h.paired
  -- the component of `d`: the darts joined to `d` along arcs and through crossings
  let R : Fin s.crossings.length × ZMod 4 → Fin s.crossings.length × ZMod 4 → Prop :=
    fun e e' => e' = s.edge e ∨ e' = (e.1, e.2 + 2)
  have hedge : ∀ e, Relation.EqvGen R d (s.edge e) ↔ Relation.EqvGen R d e := fun e =>
    ⟨fun h' => h'.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))),
      fun h' => h'.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))⟩
  have hopp : ∀ e : Fin s.crossings.length × ZMod 4,
      Relation.EqvGen R d (e.1, e.2 + 2) ↔ Relation.EqvGen R d e := fun e =>
    ⟨fun h' => h'.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr rfl))),
      fun h' => h'.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr rfl))⟩
  -- the flow that runs once along the component of `d`
  let z : Fin s.crossings.length × ZMod 4 → ℚ := fun e =>
    if Relation.EqvGen R d e then (if s.out e then 1 else -1) else 0
  have hz : ∀ e, z (s.edge e) = -z e := by
    intro e
    by_cases he : Relation.EqvGen R d e
    · have h1 : z (s.edge e) = if s.out (s.edge e) then 1 else -1 := if_pos ((hedge e).2 he)
      have h2 : z e = if s.out e then 1 else -1 := if_pos he
      rw [h1, h2, (edge_spec hp e).2.2]
      cases s.out e <;> simp
    · have h1 : z (s.edge e) = 0 := if_neg fun h' => he ((hedge e).1 h')
      have h2 : z e = 0 := if_neg he
      rw [h1, h2, neg_zero]
  have hopp' : ∀ (c : Fin s.crossings.length) (i : ZMod 4), z (c, i + 2) = -z (c, i) := by
    intro c i
    by_cases he : Relation.EqvGen R d (c, i)
    · have h1 : z (c, i + 2) = if s.out (c, i + 2) then 1 else -1 := if_pos ((hopp (c, i)).2 he)
      have h2 : z (c, i) = if s.out (c, i) then 1 else -1 := if_pos he
      rw [h1, h2, s.out_opp (c, i)]
      cases s.out (c, i) <;> simp
    · have h1 : z (c, i + 2) = 0 := if_neg fun h' => he ((hopp (c, i)).1 h')
      have h2 : z (c, i) = 0 := if_neg he
      rw [h1, h2, neg_zero]
  have hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0 := by
    intro c
    have h4 : ∑ i : ZMod 4, z (c, i) = z (c, 0) + z (c, 1) + z (c, 2) + z (c, 3) :=
      Fin.sum_univ_four fun i : ZMod 4 => z (c, i)
    have h02 : z (c, 2) = -z (c, 0) := hopp' c 0
    have h13 : z (c, 3) = -z (c, 1) := hopp' c 1
    rw [h4, h02, h13]
    ring
  obtain ⟨u, hu⟩ := h.exists_region_potential z hz hc
  have hzd : z d ≠ 0 := by
    have h1 : z d = if s.out d then 1 else -1 := if_pos (Relation.EqvGen.refl d)
    rw [h1]
    cases s.out d <;> simp
  intro heq
  exact hzd (by rw [hu d, heq, sub_self])

end RibbonDiagramB
