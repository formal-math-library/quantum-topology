/-
The free 2-cells at a vertex on the boundary of a combinatorial 3-manifold.
-/
import Canon.Lemmas.Tangle.FaceLabels
import Canon.Lemmas.TuraevViro.CobordismBoundary
import Canon.Lemmas.TuraevViro.VertexLink

/-!
# The link of a vertex on the boundary

The link of a vertex on the boundary of a combinatorial 3-manifold is a disc, so the free 2-cells at
the vertex follow each other around it in one cycle: the vertices of the boundary surface are
distinct vertices of the manifold.

## Main results

* `TuraevViro.CombinatorialThreeManifold.sameCycle_of_vertexOf_eq`: free sides at one vertex of the
  manifold start at one vertex of the boundary.
-/

open Function Equiv Equiv.Perm

namespace TuraevViro.CombinatorialThreeManifold

variable (M : CombinatorialThreeManifold)

/-- The vertex at which a side starts is that at which any side along the same oriented edge
starts. -/
theorem vertexOf_eq_of_eqvGen {x y : Σ p, M.Dart p}
    (h : Relation.EqvGen M.toCellGluing.SameDirection x y) :
    M.toCellGluing.vertexOf x = M.toCellGluing.vertexOf y := by
  induction h with
  | rel x y h =>
    obtain ⟨hx, rfl⟩ := h
    exact Quot.sound ⟨x, hx, rfl, rfl⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Corners at the vertices, with a second corner for every corner of a free 2-cell. -/
abbrev CappedDart : Type :=
  (Σ p, M.Dart p) ⊕ M.FreeDart

/-- The vertex of a corner. -/
def cappedVertex : M.CappedDart → M.toCellGluing.MVertex :=
  Sum.elim M.toCellGluing.vertexOf fun d => M.toCellGluing.vertexOf d.1

open Classical in
/-- The corner on the other side of a 2-cell: in the other 3-cell for an interior 2-cell, the second
corner for a free one. -/
noncomputable def cappedFlip (d : M.CappedDart) : M.CappedDart :=
  Sum.elim (fun d => if h : M.toCellGluing.IsInterior d then .inl (M.toCellGluing.opposite d)
    else .inr ⟨d, h⟩) (fun d => .inl d.1) d

theorem cappedFlip_inl {d : Σ p, M.Dart p} (h : M.toCellGluing.IsInterior d) :
    M.cappedFlip (.inl d) = .inl (M.toCellGluing.opposite d) :=
  dif_pos h

theorem cappedFlip_inl_free (d : M.FreeDart) : M.cappedFlip (.inl d.1) = .inr d :=
  dif_neg d.2

theorem isInterior_opposite {d : Σ p, M.Dart p} (h : M.toCellGluing.IsInterior d) :
    M.toCellGluing.IsInterior (M.toCellGluing.opposite d) :=
  (M.isInterior_step _).2 fun h' => h (M.glue.injective h')

theorem involutive_cappedFlip : Involutive M.cappedFlip := by
  rintro (d | d)
  · by_cases h : M.toCellGluing.IsInterior d
    · rw [M.cappedFlip_inl h, M.cappedFlip_inl (M.isInterior_opposite h),
        M.toCellGluing.opposite_opposite h]
    · exact congrArg M.cappedFlip (M.cappedFlip_inl_free ⟨d, h⟩)
  · exact M.cappedFlip_inl_free d

theorem cappedFlip_ne (d : M.CappedDart) : M.cappedFlip d ≠ d := by
  obtain d | d := d
  · by_cases h : M.toCellGluing.IsInterior d
    · rw [M.cappedFlip_inl h]
      exact fun h' => M.toCellGluing.opposite_ne h (Sum.inl_injective h')
    · rw [M.cappedFlip_inl_free ⟨d, h⟩]
      exact Sum.inr_ne_inl
  · exact Sum.inl_ne_inr

theorem cappedVertex_cappedFlip (d : M.CappedDart) :
    M.cappedVertex (M.cappedFlip d) = M.cappedVertex d := by
  obtain d | d := d
  · by_cases h : M.toCellGluing.IsInterior d
    · rw [M.cappedFlip_inl h]
      exact M.toCellGluing.vertexOf_opposite h
    · rw [M.cappedFlip_inl_free ⟨d, h⟩]
      rfl
  · rfl

variable {M} {ν : Perm M.FreeDart} (hν : ∀ d, ∃ x : M.FreeDart,
  Relation.EqvGen M.toCellGluing.SameDirection x.1 (M.toCellGluing.flip d.1) ∧
    (ν d).1 = M.toCellGluing.step x.1)

include hν in
theorem exists_next (d : M.FreeDart) : Relation.EqvGen M.toCellGluing.SameDirection d.1
    (M.toCellGluing.rot (ν d).1) := by
  obtain ⟨x, hx, hd⟩ := hν d
  rw [hd, M.toCellGluing.rot_step]
  have := M.eqvGen_flip hx
  rw [M.flip_flip'] at this
  exact this.symm

include hν in
theorem vertexOf_next (d : M.FreeDart) :
    M.toCellGluing.vertexOf (ν d).1 = M.toCellGluing.vertexOf d.1 := by
  refine Eq.trans ?_ (M.vertexOf_eq_of_eqvGen (exists_next hν d)).symm
  exact congrArg (Quot.mk _) (M.toCellGluing.vert_rot _).symm

variable (M ν) in
/-- The next corner: around the vertex of the 3-cell, and around the boundary for second corners. -/
def cappedNext : Perm M.CappedDart :=
  Perm.sumCongr M.toCellGluing.rot ν

include hν in
theorem cappedVertex_cappedNext (d : M.CappedDart) :
    M.cappedVertex (M.cappedNext ν d) = M.cappedVertex d := by
  obtain d | d := d
  · exact congrArg (Quot.mk _) (M.toCellGluing.vert_rot d)
  · exact vertexOf_next hν d

variable (M) in
/-- The oriented edge of a corner. -/
def cappedDirection : M.CappedDart → M.toCellGluing.OrientedEdge :=
  Sum.elim (Quot.mk _) fun e => Quot.mk _ (M.toCellGluing.rot e.1)

include hν in
theorem cappedDirection_next_flip (x : M.CappedDart) :
    M.cappedDirection (M.cappedNext ν (M.cappedFlip x)) = M.cappedDirection x := by
  obtain e | e := x
  · by_cases hi : M.toCellGluing.IsInterior e
    · rw [M.cappedFlip_inl hi]
      refine (Quot.sound ⟨hi, ?_⟩ : M.cappedDirection (.inl e) = _).symm
      exact M.toCellGluing.rot_step (M.glue e)
    · rw [M.cappedFlip_inl_free ⟨e, hi⟩]
      exact (Quot.eqvGen_sound (exists_next hν ⟨e, hi⟩)).symm
  · rfl

variable (M) in
theorem vertexOf_eq_of_cappedDirection (x : M.CappedDart) : ∃ e, Quot.mk _ e = M.cappedDirection x ∧
    M.toCellGluing.vertexOf e = M.cappedVertex x := by
  obtain e | e := x
  · exact ⟨e, rfl, rfl⟩
  · exact ⟨_, rfl, congrArg (Quot.mk _) (M.toCellGluing.vert_rot e.1)⟩

include hν in
/-- **Free sides at one vertex of the manifold start at one vertex of the boundary.** -/
theorem sameCycle_of_vertexOf_eq {d d' : M.FreeDart}
    (h : M.toCellGluing.vertexOf d.1 = M.toCellGluing.vertexOf d'.1) : ν.SameCycle d d' := by
  classical
  by_contra hdd
  generalize hv : M.toCellGluing.vertexOf d.1 = v at h
  let X := {x : M.CappedDart // M.cappedVertex x = v}
  let φ : Perm X := (M.cappedNext ν).subtypePerm fun x => by rw [cappedVertex_cappedNext hν]
  let α : Perm X := M.involutive_cappedFlip.toPerm.subtypePerm fun x => by
    exact iff_of_eq (congrArg (· = v) (M.cappedVertex_cappedFlip x))
  have hα (x : X) : α (α x) = x := Subtype.ext (M.involutive_cappedFlip x.1)
  have hα' (x : X) : α x ≠ x := fun h => M.cappedFlip_ne x.1 (congrArg Subtype.val h)
  have := fun p => Finite.of_surjective _ (M.sphere p).vert_surjective
  have := Fintype.ofFinite X
  have hle := CombinatorialMapB.euler_le φ α hα hα'
  have hcard := CombinatorialMapB.card_eq_two_mul_numOrbits hα hα'
  -- the corners of 3-cells and the cycles of free 2-cells are faces of the link
  have hF : Nat.card ({w : Σ p, M.Vertex p // Quot.mk M.toCellGluing.SameVertex w = v} ⊕ Bool) ≤
      CombinatorialMapB.numOrbits {φ} := by
    refine CombinatorialMapB.card_le_numOrbits (fun x : X => match x with
      | ⟨.inl e, he⟩ => .inl ⟨M.toCellGluing.vert e, he⟩
      | ⟨.inr e, _⟩ => .inr (decide (ν.SameCycle d e))) ?_ ?_
    · rintro _ rfl ⟨e | e, he⟩
      · exact congrArg Sum.inl (Subtype.ext (M.toCellGluing.vert_rot e))
      · exact congrArg Sum.inr (decide_eq_decide.2 sameCycle_apply_right)
    · rintro (⟨⟨p, w⟩, hw⟩ | b)
      · obtain ⟨e, rfl⟩ := (M.sphere p).vert_surjective w
        exact ⟨⟨.inl ⟨p, e⟩, hw⟩, rfl⟩
      · cases b
        · exact ⟨⟨.inr d', h.symm⟩, congrArg Sum.inr (decide_eq_false hdd)⟩
        · exact ⟨⟨.inr d, hv⟩, congrArg Sum.inr (decide_eq_true (SameCycle.refl _ _))⟩
  -- the oriented edges at the vertex are its vertices
  have hV : Nat.card (Quot.mk M.toCellGluing.SameDirection ''
      {e | M.toCellGluing.vertexOf e = v}) ≤ CombinatorialMapB.numOrbits {φ * α} := by
    refine CombinatorialMapB.card_le_numOrbits (fun x : X => ⟨M.cappedDirection x.1, ?_⟩) ?_ ?_
    · obtain ⟨e, he, he'⟩ := M.vertexOf_eq_of_cappedDirection x.1
      exact ⟨e, he'.trans x.2, he⟩
    · rintro _ rfl x
      exact Subtype.ext (cappedDirection_next_flip hν x.1)
    · rintro ⟨_, e, he, rfl⟩
      exact ⟨⟨.inl e, he⟩, rfl⟩
  have hc : CombinatorialMapB.numOrbits {φ, α} = 1 := by
    have hφ : φ ∈ Subgroup.closure {φ, α} := Subgroup.subset_closure (.inl rfl)
    have hα₁ : α ∈ Subgroup.closure {φ, α} := Subgroup.subset_closure (.inr rfl)
    have key (x y : Σ p, M.Dart p) (hxy : Relation.EqvGen (fun x y => y = M.toCellGluing.rot x ∨
        M.toCellGluing.IsInterior x ∧ y = M.toCellGluing.opposite x) x y) :
        (M.toCellGluing.vertexOf x = v ↔ M.toCellGluing.vertexOf y = v) ∧
          ∀ (hx : M.toCellGluing.vertexOf x = v) (hy : M.toCellGluing.vertexOf y = v),
            ∃ s ∈ Subgroup.closure {φ, α}, s ⟨.inl x, hx⟩ = ⟨.inl y, hy⟩ := by
      induction hxy with
      | rel x y h =>
        obtain rfl | ⟨hx, rfl⟩ := h
        · refine ⟨iff_of_eq (congrArg (· = v) ?_), fun _ _ => ⟨φ, hφ, rfl⟩⟩
          exact congrArg (Quot.mk _) (M.toCellGluing.vert_rot x).symm
        · exact ⟨iff_of_eq (congrArg (· = v) (M.toCellGluing.vertexOf_opposite hx).symm),
            fun _ _ => ⟨α, hα₁, Subtype.ext (M.cappedFlip_inl hx)⟩⟩
      | refl x => exact ⟨Iff.rfl, fun _ _ => ⟨1, one_mem _, rfl⟩⟩
      | symm x y _ ih =>
        refine ⟨ih.1.symm, fun hy hx => ?_⟩
        obtain ⟨s, hs, hs'⟩ := ih.2 hx hy
        exact ⟨s⁻¹, inv_mem hs, s.symm_apply_eq.2 hs'.symm⟩
      | trans x y z _ _ ih ih' =>
        refine ⟨ih.1.trans ih'.1, fun hx hz => ?_⟩
        obtain ⟨s, hs, hs'⟩ := ih.2 hx (ih.1.1 hx)
        obtain ⟨t, ht, ht'⟩ := ih'.2 (ih.1.1 hx) hz
        exact ⟨t * s, mul_mem ht hs, (congrArg t hs').trans ht'⟩
    refine CombinatorialMapB.numOrbits_eq_one ⟨.inl d.1, hv⟩ ?_
    rintro ⟨e | e, he⟩
    · exact (key _ _ (M.toCellGluing.eqvGen_of_vertexOf_eq (hv.trans he.symm))).2 hv he
    · obtain ⟨s, hs, hs'⟩ := (key _ _ (M.toCellGluing.eqvGen_of_vertexOf_eq (hv.trans
        (show M.toCellGluing.vertexOf e.1 = v from he).symm))).2 hv he
      exact ⟨α * s, mul_mem hα₁ hs, (congrArg α hs').trans (Subtype.ext (M.cappedFlip_inl_free e))⟩
  have hX : Nat.card X = {e | M.toCellGluing.vertexOf e = v ∧ M.toCellGluing.IsInterior e}.ncard +
      2 * {e | M.toCellGluing.vertexOf e = v ∧ ¬ M.toCellGluing.IsInterior e}.ncard := by
    have h₁ := Set.ncard_inter_add_ncard_sdiff_eq_ncard {e | M.toCellGluing.vertexOf e = v}
      {e | M.toCellGluing.IsInterior e}
    have h₂ : Nat.card X = Nat.card {e : Σ p, M.Dart p // M.toCellGluing.vertexOf e = v} +
        Nat.card {e : M.FreeDart // M.toCellGluing.vertexOf e.1 = v} :=
      (Nat.card_congr Equiv.subtypeSum).trans Nat.card_sum
    have h₃ : Nat.card {e : M.FreeDart // M.toCellGluing.vertexOf e.1 = v} =
        {e | M.toCellGluing.vertexOf e = v ∧ ¬ M.toCellGluing.IsInterior e}.ncard :=
      Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter
        (fun e => ¬ M.toCellGluing.IsInterior e) fun e => M.toCellGluing.vertexOf e = v).trans
          (Equiv.subtypeEquivRight fun e => and_comm))
    have h₄ : Nat.card {e : Σ p, M.Dart p // M.toCellGluing.vertexOf e = v} =
        {e | M.toCellGluing.vertexOf e = v}.ncard := rfl
    rw [h₂, h₃, h₄, ← h₁, two_mul, ← add_assoc]
    rfl
  have hχ := (M.twiceLinkEulerChar_eq v).1 ⟨d.1, d.2, hv⟩
  rw [CellGluing.twiceLinkEulerChar] at hχ
  rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hF
  rw [hc] at hle
  rw [← Nat.card_eq_fintype_card, hX] at hcard
  change Nat.card {w : Σ p, M.Vertex p | Quot.mk M.toCellGluing.SameVertex w = v} + 2 ≤ _ at hF
  rw [Nat.card_coe_set_eq] at hF hV
  omega

end TuraevViro.CombinatorialThreeManifold
