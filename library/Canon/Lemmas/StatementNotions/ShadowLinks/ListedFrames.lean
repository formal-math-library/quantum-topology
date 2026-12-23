/-
Orientations and frames of polyhedra with listed triangles.
-/
import Canon.Lemmas.FurtherTheory.ShadowFrames.CornerWalk
import Canon.Lemmas.StatementNotions.ShadowLinks.ListedPoints
import Canon.Topology.PiecewiseLinear.Shadow.StateSum

/-!
# Orientations and frames of polyhedra with listed triangles

The regions of a polyhedron with listed triangles are oriented by the positive orders of its
triangles.  A frame of its germs is given by tables, in which two triangles of one corner are at
most two steps apart.

## Main definitions

* `StatementNotions.ShadowLinks.IsOrientationTable.orientation`: the orientation.
* `StatementNotions.ShadowLinks.IsFrameTable.frame`: the frame.
-/

noncomputable section

open Geometry Geometry.SimplicialComplex Geometry.SimplicialComplex.TriangleModel SpineModels
  FurtherTheory.ShadowFrames

namespace StatementNotions.ShadowLinks

variable {n : ℕ} {Δ : Finset (Finset (Fin n))}

/-- A table of positive orders of the triangles: one order of each triangle and the two that are got
from it by rotation.  Triangles at an edge that is not singular induce opposite orientations on
it. -/
structure IsOrientationTable (Δ : Finset (Finset (Fin n))) (P : Finset (Fin n × Fin n × Fin n)) :
    Prop where
  card_eq : ∀ t ∈ Δ, t.card = 3
  rotate : ∀ p ∈ P, (p.2.1, p.2.2, p.1) ∈ P ∧ (p.2.1, p.1, p.2.2) ∉ P
  exists_mem : ∀ t ∈ Δ, ∃ p ∈ P, t = {p.1, p.2.1, p.2.2}
  opposite : ∀ p ∈ P, ∀ q ∈ P, p.2 = q.2 → p.1 ≠ q.1 →
    3 ≤ (Δ.filter fun t => p.2.1 ∈ t ∧ p.2.2 ∈ t).card

namespace IsOrientationTable

variable {P : Finset (Fin n × Fin n × Fin n)} (h : IsOrientationTable Δ P)

/-- The sign of an order. -/
def sign (P : Finset (Fin n × Fin n × Fin n)) (a : Fin 3 → Fin n) : ℤ :=
  if (a 0, a 1, a 2) ∈ P then 1 else -1

include h

/-- An order of a triangle is positive, or the order with its first two vertices exchanged is. -/
theorem mem_or {a : Fin 3 → Fin n} (ha : Function.Injective a)
    (ht : ∃ t ∈ Δ, Finset.univ.image a ⊆ t) : (a 0, a 1, a 2) ∈ P ∧ (a 1, a 0, a 2) ∉ P ∨
      (a 0, a 1, a 2) ∉ P ∧ (a 1, a 0, a 2) ∈ P := by
  obtain ⟨t, ht, hat⟩ := ht
  obtain ⟨⟨x, y, z⟩, hp, rfl⟩ := h.exists_mem t ht
  have h1 := h.rotate _ hp
  have h2 := h.rotate _ h1.1
  have h3 := h.rotate _ h2.1
  dsimp only at h1 h2 h3
  have ha' : ∀ l, a l = x ∨ a l = y ∨ a l = z := fun l => by
    simpa using hat (Finset.mem_image_of_mem a (Finset.mem_univ l))
  have h01 := ha.ne (show (0 : Fin 3) ≠ 1 by decide)
  have h02 := ha.ne (show (0 : Fin 3) ≠ 2 by decide)
  have h12 := ha.ne (show (1 : Fin 3) ≠ 2 by decide)
  rcases ha' 0 with e0 | e0 | e0 <;> rcases ha' 1 with e1 | e1 | e1 <;>
    rcases ha' 2 with e2 | e2 | e2 <;> simp only [e0, e1, e2] at h01 h02 h12 ⊢ <;>
      first | exact absurd rfl h01 | exact absurd rfl h02 | exact absurd rfl h12 | tauto

/-- The orientation of the regions in which the orders of the table are positive. -/
def orientation [NeZero n] : (listed Δ).RegionOrientation :=
  (isListed_listed Δ).orientation h.card_eq (sign P)
    (fun a _ _ => by unfold sign; split_ifs <;> simp)
    (fun a π ha ht => by
      have hm := h.mem_or ha ht
      have hr := fun x y z (hp : (x, y, z) ∈ P) => (h.rotate _ hp).1
      have hπ := (by decide +kernel : ∀ π : Equiv.Perm (Fin 3),
        π 0 = 0 ∧ π 1 = 1 ∧ π 2 = 2 ∧ Equiv.Perm.sign π = 1 ∨
        π 0 = 1 ∧ π 1 = 2 ∧ π 2 = 0 ∧ Equiv.Perm.sign π = 1 ∨
        π 0 = 2 ∧ π 1 = 0 ∧ π 2 = 1 ∧ Equiv.Perm.sign π = 1 ∨
        π 0 = 1 ∧ π 1 = 0 ∧ π 2 = 2 ∧ Equiv.Perm.sign π = -1 ∨
        π 0 = 0 ∧ π 1 = 2 ∧ π 2 = 1 ∧ Equiv.Perm.sign π = -1 ∨
        π 0 = 2 ∧ π 1 = 1 ∧ π 2 = 0 ∧ Equiv.Perm.sign π = -1) π
      have e1 : (a 1, a 2, a 0) ∈ P ↔ (a 0, a 1, a 2) ∈ P :=
        ⟨fun hp => hr _ _ _ (hr _ _ _ hp), hr _ _ _⟩
      have e2 : (a 2, a 0, a 1) ∈ P ↔ (a 0, a 1, a 2) ∈ P :=
        ⟨hr _ _ _, fun hp => hr _ _ _ (hr _ _ _ hp)⟩
      have e3 : (a 0, a 2, a 1) ∈ P ↔ (a 1, a 0, a 2) ∈ P :=
        ⟨fun hp => hr _ _ _ (hr _ _ _ hp), hr _ _ _⟩
      have e4 : (a 2, a 1, a 0) ∈ P ↔ (a 1, a 0, a 2) ∈ P :=
        ⟨hr _ _ _, fun hp => hr _ _ _ (hr _ _ _ hp)⟩
      unfold sign
      rcases hπ with ⟨h0, h1, h2, hs⟩ | ⟨h0, h1, h2, hs⟩ | ⟨h0, h1, h2, hs⟩ | ⟨h0, h1, h2, hs⟩ |
        ⟨h0, h1, h2, hs⟩ | ⟨h0, h1, h2, hs⟩ <;>
          simp only [Function.comp_apply, h0, h1, h2, hs, e1, e2, e3, e4] <;>
            rcases hm with hm | hm <;> simp [hm.1, hm.2])
    fun a b x y hab hv h3 => by
      have ha := h.mem_or (hv a (by simp)).1 (hv a (by simp)).2
      have hb := h.mem_or (hv b (by simp)).1 (hv b (by simp)).2
      simp only [Matrix.cons_val] at ha hb
      have e : ∀ c, sign P ![c, x, y] = if (c, x, y) ∈ P then 1 else -1 := fun _ => rfl
      rw [e, e]
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact absurd (h.opposite _ ha.1 _ hb.1 rfl hab) (not_le.2 h3)
      · rw [if_pos ha.1, if_neg hb.1, neg_neg]
      · rw [if_neg ha.1, if_pos hb.1]
      · refine absurd (h.opposite _ (h.rotate _ ha.2).1 _ (h.rotate _ hb.2).1 rfl hab) (not_le.2 ?_)
        simpa only [and_comm] using h3

/-- **The legs at a germ:** the colour of the region, forwards where the order is positive. -/
theorem germLeg_eq [NeZero n] {ι : Type*} {col : Finset (Fin n → ℝ) → ι} {φ : Finset (Fin n) → ι}
    (hcol : ∀ t ∈ Δ, col (t.image corner) = φ t) {i j l : Fin n} (hij : i ≠ j) (hil : i ≠ l)
    (hjl : j ≠ l) (ht : {i, j, l} ∈ Δ) :
    germLeg h.orientation col (corner i) (corner j) (corner l) =
      (φ {i, j, l}, decide ((i, j, l) ∈ P)) := by
  have e : ![corner i, corner j, corner l] = (corner ∘ ![i, j, l] : _ → Fin n → ℝ) := by
    ext m : 1
    fin_cases m <;> rfl
  have ei : ({i, j, l} : Finset (Fin n)).image corner = {corner i, corner j, corner l} := by
    rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
  have hf : (listed Δ).IsOrderedFace ![corner i, corner j, corner l] :=
    isOrderedFace_triple.2 ⟨corner_injective.ne hij, corner_injective.ne hil,
      corner_injective.ne hjl, ei ▸ ((isListed_listed Δ).image_mem_faces _).2
        ⟨Finset.insert_nonempty _ _, _, ht, subset_rfl⟩⟩
  have hs : h.orientation.toFun ![corner i, corner j, corner l] = sign P ![i, j, l] := by
    simp only [orientation, IsListed.orientation]
    rw [if_pos hf, e, (isListed_listed Δ).number_comp]
  rw [germLeg, hs, ← ei, hcol _ ht]
  congr 1
  change decide ((if (i, j, l) ∈ P then (1 : ℤ) else -1) = 1) = _
  split_ifs with hp <;> simp [hp]

end IsOrientationTable

/-- Two triangles at a point that are at most two steps apart across edges in one or two
triangles. -/
def NearTwo (Δ : Finset (Finset (Fin n))) (i : Fin n) (s t : Finset (Fin n)) : Prop :=
  ∃ u ∈ Δ, Near Δ i s u ∧ Near Δ i u t

instance (i : Fin n) (s t : Finset (Fin n)) : Decidable (NearTwo Δ i s t) :=
  inferInstanceAs (Decidable (∃ u ∈ Δ, _))

/-- Tables of a frame: the third vertices `side` of the triangles at a germ, the first ends `first`
of the singular edges, and the germs `pair` and `quad` at the vertices of valence two and four. -/
structure IsFrameTable (Δ : Finset (Finset (Fin n))) (side : Fin n → Fin n → Fin 3 → Fin n)
    (first : Fin n → Fin n → Bool) (pair : Fin n → Fin 2 → Fin n) (quad : Fin n → Fin 4 → Fin n) :
    Prop where
  card_eq : ∀ t ∈ Δ, t.card = 3
  side_spec : ∀ i, ∀ j ∈ nbrs Δ i, Function.Injective (side i j) ∧
    ∀ y, (i ≠ y ∧ j ≠ y ∧ {i, j, y} ∈ Δ) ↔ ∃ l, side i j l = y
  first_spec : ∀ i, ∀ j ∈ nbrs Δ i, first i j = !first j i
  pair_spec : ∀ i, (nbrs Δ i).card = 2 → Finset.univ.image (pair i) = nbrs Δ i ∧ ∀ l : Fin 3,
    NearTwo Δ i {i, pair i 0, side i (pair i 0) l} {i, pair i 1, side i (pair i 1) l.rev}
  quad_spec : ∀ i, (nbrs Δ i).card = 4 → Finset.univ.image (quad i) = nbrs Δ i ∧
    ∀ p q a c, planarTarget p a = q → planarTarget q c = p →
      NearTwo Δ i {i, quad i p, side i (quad i p) a} {i, quad i q, side i (quad i q) c}

namespace IsFrameTable

variable {side : Fin n → Fin n → Fin 3 → Fin n} {first : Fin n → Fin n → Bool}
  {pair : Fin n → Fin 2 → Fin n} {quad : Fin n → Fin 4 → Fin n}
  (h : IsFrameTable Δ side first pair quad)

include h

/-- Two triangles that are at most two steps apart lie in one corner. -/
theorem sameCorner_of_nearTwo {i : Fin n} {s t : Finset (Fin n)} (hst : NearTwo Δ i s t) :
    (listed Δ).SameCorner (corner i) (s.image corner) (t.image corner) := by
  obtain ⟨u, -, h1, h2⟩ := hst
  exact ((isListed_listed Δ).sameCorner_of_near h.card_eq h1).trans
    ((isListed_listed Δ).sameCorner_of_near h.card_eq h2)

/-- The frame with the tables. -/
def frame [NeZero n] : (listed Δ).GermFrame where
  side w x l := corner (side (IsListed.number corner w) (IsListed.number corner x) l)
  isFirst w x := first (IsListed.number corner w) (IsListed.number corner x) = true
  pairNumbering w l := corner (pair (IsListed.number corner w) l)
  quadNumbering w l := corner (quad (IsListed.number corner w) l)
  side_spec w x hwx := by
    have hL := isListed_listed Δ
    obtain ⟨i, j, rfl, rfl, hij, hc⟩ := (hL.isSingularEdge_iff h.card_eq w x).1 hwx
    obtain ⟨hi, hr⟩ := h.side_spec i j (by simp [nbrs, hij, hc])
    simp only [hL.number_apply]
    refine ⟨corner_injective.comp hi, fun y => ?_⟩
    rw [isOrderedFace_triple, corner_injective.ne_iff]
    constructor
    · rintro ⟨-, h1, h2, hf⟩
      obtain ⟨l, rfl⟩ := hL.eq_image_of_mem_faces hf (x := y) (by simp)
      rw [corner_injective.ne_iff] at h1 h2
      obtain ⟨t, ht, e⟩ := hL.exists_image_eq h.card_eq hf (Finset.card_eq_three.2
        ⟨_, _, _, corner_injective.ne hij, corner_injective.ne h1, corner_injective.ne h2, rfl⟩)
      rw [← Finset.image_singleton, ← Finset.image_insert, ← Finset.image_insert] at e
      obtain ⟨m, rfl⟩ := (hr l).1 ⟨h1, h2, Finset.image_injective corner_injective e ▸ ht⟩
      exact ⟨m, rfl⟩
    · rintro ⟨l, rfl⟩
      obtain ⟨h1, h2, ht⟩ := (hr _).2 ⟨l, rfl⟩
      refine ⟨hij, corner_injective.ne h1, corner_injective.ne h2, ?_⟩
      rw [← Finset.image_singleton, ← Finset.image_insert, ← Finset.image_insert,
        hL.image_mem_faces]
      exact ⟨Finset.insert_nonempty _ _, _, ht, subset_rfl⟩
  isFirst_spec w x hwx := by
    have hL := isListed_listed Δ
    obtain ⟨i, j, rfl, rfl, hij, hc⟩ := (hL.isSingularEdge_iff h.card_eq w x).1 hwx
    simp [hL.number_apply, h.first_spec i j (by simp [nbrs, hij, hc])]
  pair_spec w hw := by
    have hL := isListed_listed Δ
    obtain ⟨i, rfl⟩ := hL.exists_eq_of_branches h.card_eq (w := w) (by omega)
    rw [hL.ncard_branches h.card_eq] at hw
    obtain ⟨hr, hc⟩ := h.pair_spec i hw
    simp only [hL.number_apply]
    refine ⟨?_, fun l => ?_⟩
    · rw [hL.branches_eq h.card_eq, ← hr, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.range_comp']
    · simpa [Finset.image_insert] using h.sameCorner_of_nearTwo (hc l)
  quad_spec w hw := by
    have hL := isListed_listed Δ
    obtain ⟨i, rfl⟩ := hL.exists_eq_of_branches h.card_eq (w := w) (by omega)
    rw [hL.ncard_branches h.card_eq] at hw
    obtain ⟨hr, hc⟩ := h.quad_spec i hw
    simp only [hL.number_apply]
    refine ⟨?_, fun p q a c hpq hqp => ?_⟩
    · rw [hL.branches_eq h.card_eq, ← hr, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.range_comp']
    · simpa [Finset.image_insert] using h.sameCorner_of_nearTwo (hc p q a c hpq hqp)

/-- The third vertices at a germ, by the table. -/
theorem side_frame [NeZero n] (i j : Fin n) (l : Fin 3) :
    h.frame.side (corner i) (corner j) l = corner (side i j l) := by
  simp only [frame, (isListed_listed Δ).number_apply]

/-- The germs at a vertex of valence two, by the table. -/
theorem pairNumbering_frame [NeZero n] (i : Fin n) (l : Fin 2) :
    h.frame.pairNumbering (corner i) l = corner (pair i l) := by
  simp only [frame, (isListed_listed Δ).number_apply]

/-- The germs at a true vertex, by the table. -/
theorem quadNumbering_frame [NeZero n] (i : Fin n) (l : Fin 4) :
    h.frame.quadNumbering (corner i) l = corner (quad i l) := by
  simp only [frame, (isListed_listed Δ).number_apply]

end IsFrameTable

end StatementNotions.ShadowLinks
