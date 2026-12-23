import Canon.Other.Proofs.Lemmas.Knot.ComplementConnected
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.DehnHom
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.SurfacePieces
import Canon.Other.Proofs.Lemmas.Topology.GraphCoverLoops

/-!
# The state graph as a spine of the open state surface

The pieces of the circles and the middles of the bands make a cover of the open surface along the
state graph, so a connected code has a path connected surface. Each edge of the graph has a path
in the surface from the centre of one piece to the middle of the band, and one back, that can be
seen from below except where it passes through the band between the two strands.

## Main results

* `Canon.StateSurface.Crossings.surfaceCover`
* `Canon.StateSurface.Crossings.isPathConnected_openStateSurface`
* `Canon.StateSurface.Crossings.exists_path_centre_cornerPoint`
-/

noncomputable section

open Set

namespace Canon.StateSurface

/-- A path in a subspace from one that stays in a smaller set. -/
lemma exists_path_of_joinedIn {α : Type*} [TopologicalSpace α] {S Y : Set α} {a b : α}
    (h : JoinedIn S a b) (hS : S ⊆ Y) (ha : a ∈ Y) (hb : b ∈ Y) :
    ∃ p : Path (⟨a, ha⟩ : Y) ⟨b, hb⟩, range p ⊆ Subtype.val ⁻¹' S :=
  ⟨⟨⟨fun t => ⟨h.somePath t, hS (h.somePath_mem t)⟩, by fun_prop⟩,
    Subtype.ext h.somePath.source, Subtype.ext h.somePath.target⟩,
    range_subset_iff.2 fun t => h.somePath_mem t⟩

namespace Crossings

variable {D : LinkDiagram} {L : Link} (X : Crossings D L)

/-- In an `A`-adequate code the two ends of a band are on two circles. -/
theorem stateCircle_cornerSlot_ne (hfree : ∀ i, ∃ x, X.comp x = i)
    (hA : D.toUnorientedDiagram.IsAAdequate) (c : Fin D.numCrossings) :
    X.stateCircle (cornerSlot c true) ≠ X.stateCircle (cornerSlot c false) := by
  rw [ne_eq, X.stateCircle_eq_iff_stateSetoid hfree]
  intro h
  refine hA c ((mem_closureUnder_iff D.edge_injective
    (D.smoothPartner_involutive _).injective).2 ?_)
  exact .trans _ _ _ (.rel _ _ (Or.inr (by simp [UnorientedDiagram.smoothPartner, cornerSlot])))
    (.trans _ _ _ h (.symm _ _ (.rel _ _ (Or.inr
      (by simp [UnorientedDiagram.smoothPartner, cornerSlot])))))

/-- The surface as a subspace of the complement of the link in space. -/
def openSurfaceMap : C(X.openStateSurface, L.complement) :=
  ⟨fun q => ⟨planeHeightHomeomorph q, q.2.2⟩,
    (planeHeightHomeomorph.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The points of space with no strand under them. -/
def seenFromBelow : Set ((ℝ × ℝ) × ℝ) := {q | ∀ i t, L.shadow i t = q.1 → q.2 < L.curve i t 2}

/-- A point of the surface seen from below is one in space. -/
lemma openSurfaceMap_mem_lowerRegion {q : X.openStateSurface} (h : q.1 ∈ seenFromBelow (L := L)) :
    X.openSurfaceMap q ∈ L.lowerRegion := fun i t ht => by
  obtain ⟨h1, h2⟩ := groundPoint_planeHeightHomeomorph q.1
  show planeHeightHomeomorph q.1 2 < _
  rw [h2]
  exact h i t (ht.trans h1)

/-- The middle of the end of a band on one side, and the points between it and the crossing. -/
def cornerPoint (c : Fin D.numCrossings) (σ : Bool) (s z : ℝ) : (ℝ × ℝ) × ℝ :=
  (X.square c (side σ * s * (1 + z) / 2, side σ * s * (1 - z) / 2), z)

/-- The point below the middle of an end of a band, on the disc of its circle. -/
def centrePoint (x : Fin D.numCrossings × Fin 4) : (ℝ × ℝ) × ℝ :=
  (X.square x.1 (side (decide (x.2.val < 2)) / 2, side (decide (x.2.val < 2)) / 2), X.depth x)

/-- The coordinates of a point of a band. -/
lemma cornerPoint_eq_bandPoint (c : Fin D.numCrossings) (σ : Bool) (s z : ℝ) :
    X.cornerPoint c σ s z = X.bandPoint c ((side σ * s * (1 + z) / 2, side σ * s * (1 - z) / 2),
        z) :=
  rfl

/-- The points of the ends of a band are on it. -/
lemma cornerPoint_coord_mem {σ : Bool} {s z : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hz : |z| ≤ 1) :
    ((side σ * s * (1 + z) / 2, side σ * s * (1 - z) / 2), z) ∈ halfBand σ := by
  obtain ⟨h0, h1⟩ := hs
  have e : side σ * s * (1 + z) / 2 + side σ * s * (1 - z) / 2 = side σ * s := by ring
  refine ⟨⟨?_, hz, ?_⟩, ?_⟩
  · rw [e, abs_mul, abs_of_nonneg h0, show |side σ| = 1 by cases σ <;> simp [side], one_mul]
    exact h1
  · ring
  · simp only [e, ← mul_assoc, side_mul_side, one_mul]
    linarith

/-- Off the strands a point over a square is seen from below. -/
lemma mem_seenFromBelow_of_square {c : Fin D.numCrossings} {u : ℝ × ℝ} (hu : u ∈ outerSquare)
    (h1 : u.1 ≠ 0) (h2 : u.2 ≠ 0) (z : ℝ) :
    ((X.square c u, z) : (ℝ × ℝ) × ℝ) ∈ seenFromBelow (L := L) := fun i t ht => by
  rcases X.height_square hu ht with ⟨h, -⟩ | ⟨h, -⟩
  exacts [absurd h h2, absurd h h1]

/-- The middle of an end is on its circle and below the top of its wall down from height `0`. -/
lemma cornerMiddle_mem (c : Fin D.numCrossings) (σ : Bool) :
    ((side σ / 2, side σ / 2) : ℝ × ℝ) ∈ cornerArc σ ∧
      ((side σ / 2, side σ / 2) : ℝ × ℝ) ∈ outerSquare ∧
      cornerTop σ (side σ / 2, side σ / 2) = 0 ∧
      X.square c (side σ / 2, side σ / 2) ∈ X.stateCircle (cornerSlot c σ) := by
  have ha : ((side σ / 2, side σ / 2) : ℝ × ℝ) ∈ cornerArc σ := by
    simp only [cornerArc, mem_ofPred_eq, sub_self, abs_zero, add_halves, side_mul_side]
    norm_num
  have ho : ((side σ / 2, side σ / 2) : ℝ × ℝ) ∈ Ioo (-3 : ℝ) 3 ×ˢ Ioo (-3 : ℝ) 3 := by
    cases σ <;> simp only [side, if_true, Bool.false_eq_true, if_false] <;>
      exact ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  refine ⟨ha, prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self ho, by simp [cornerTop], ?_⟩
  refine (X.square_mem_stateCircle_iff c ho _).2 ?_
  cases σ
  exacts [Or.inr ⟨ha, rfl⟩, Or.inl ⟨ha, rfl⟩]

variable (hfree : ∀ i, ∃ x, X.comp x = i)
include hfree

/-- The centre of a circle is on the closed disc. -/
lemma centrePoint_mem (x : Fin D.numCrossings × Fin 4) :
    X.centrePoint x ∈ X.stateFloor x ∧ X.centrePoint x ∈ X.openStateSurface ∧
      X.centrePoint x ∈ seenFromBelow (L := L) ∧
      ∀ i t, L.shadow i t ≠ (X.centrePoint x).1 := by
  set σ := decide (x.2.val < 2)
  obtain ⟨ha, ho, -, hc⟩ := X.cornerMiddle_mem x.1 σ
  have he : X.stateCircle (cornerSlot x.1 σ) = X.stateCircle x := by
    obtain ⟨c, s⟩ := x
    refine (X.stateCircle_eq_iff_stateSetoid hfree).2 ?_
    fin_cases s <;>
      first
      | exact .refl _
      | exact .rel _ _ (Or.inr (by simp [σ, cornerSlot, UnorientedDiagram.smoothPartner]))
  have hcl : (X.centrePoint x).1 ∈ closure (X.stateDisc x) := by
    rw [X.closure_stateDisc hfree]
    exact Or.inr (he ▸ hc)
  have hoff : ∀ i t, L.shadow i t ≠ (X.centrePoint x).1 := fun i t h => by
    have : side σ / 2 ≠ 0 := by cases σ <;> simp [side]
    rcases X.height_square ho h with ⟨e, -⟩ | ⟨e, -⟩ <;> exact this e
  refine ⟨⟨hcl, rfl⟩, ⟨Or.inr (mem_iUnion.2 ⟨x, Or.inr ⟨hcl, rfl⟩⟩), fun h => ?_⟩,
    fun i t h => absurd h (hoff i t), hoff⟩
  obtain ⟨i, t, ht, -⟩ := planeHeight_mem_image_iff.1 h
  exact hoff i t ht

/-- The piece of a circle contains a path, seen from below, from its centre to each point of the
middle line of a band near its end on it. -/
theorem exists_path_centre_cornerPoint {x : Fin D.numCrossings × Fin 4} {c : Fin D.numCrossings}
    {σ : Bool} (he : X.stateCircle (cornerSlot c σ) = X.stateCircle x) {s z : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) (hz : |z| < 1) :
    JoinedIn (X.pieceSet x ∩ X.openStateSurface ∩ seenFromBelow (L := L))
      (X.centrePoint x) (X.cornerPoint c σ s z) := by
  obtain ⟨hcf, -, -, -⟩ := X.centrePoint_mem hfree x
  obtain ⟨ha, ho, htop, hc⟩ := X.cornerMiddle_mem c σ
  set m : ℝ × ℝ := (side σ / 2, side σ / 2)
  rw [he] at hc
  -- along the disc
  have hfloor : X.stateFloor x ⊆ X.pieceSet x ∩ X.openStateSurface ∩ seenFromBelow (L := L) := by
    rintro q ⟨hq, hqd : q.2 = X.depth x⟩
    have hlow : ∀ i t, L.shadow i t = q.1 → q.2 < L.curve i t 2 := fun i t _ => by
      linarith [(abs_le.1 (X.abs_height_le i t)).1, X.depth_le x]
    refine ⟨⟨Or.inl (Or.inr ⟨hq, hqd⟩), Or.inr (mem_iUnion.2 ⟨x, Or.inr ⟨hq, hqd⟩⟩),
      fun h => ?_⟩, hlow⟩
    obtain ⟨i, t, ht, e⟩ := planeHeight_mem_image_iff.1 h
    exact (hlow i t ht).ne e.symm
  have : ContractibleSpace (closure
      (X.stateDisc x)) := X.contractibleSpace_closure_stateDisc hfree x
  have hpc : IsPathConnected (X.stateFloor x) := by
    have h := ((isPathConnected_iff_pathConnectedSpace (F := closure (X.stateDisc x))).2
      inferInstance).image (continuous_id.prodMk (continuous_const (y := X.depth x)))
    convert h using 1
    ext q
    simp [stateFloor, Prod.ext_iff, eq_comm, mem_prod]
  have hm : ((X.square c m, X.depth x) : (ℝ × ℝ) × ℝ) ∈ X.stateFloor x := by
    refine ⟨?_, rfl⟩
    rw [X.closure_stateDisc hfree]
    exact Or.inr hc
  refine ((hpc.joinedIn _ hcf _ hm).mono hfloor).trans (JoinedIn.trans
    (y := X.cornerPoint c σ 1 0) ?_ ?_)
  · -- up the wall
    have e : X.cornerPoint c σ 1 0 = (X.square c m, 0) := by simp [cornerPoint, m]
    rw [e]
    refine JoinedIn.ofLine (f := fun t => (X.square c m, (1 - t) * X.depth x)) (by fun_prop)
      (by simp) (by simp) ?_
    rintro _ ⟨t, ⟨t0, t1⟩, rfl⟩
    have hd := X.depth_le x
    have hw : ((X.square c m, (1 - t) * X.depth x) : (ℝ × ℝ) × ℝ) ∈ X.stateWall x :=
      ⟨hc, by nlinarith, (X.isBelowEdge_square_iff ho ha).2 (by rw [htop]; nlinarith)⟩
    have hne : m.1 ≠ 0 := by cases σ <;> simp [m, side]
    have hsee := X.mem_seenFromBelow_of_square (c := c) ho hne
      (show m.2 ≠ 0 by cases σ <;> simp [m, side]) ((1 - t) * X.depth x)
    refine ⟨⟨Or.inl (Or.inl hw), Or.inr (mem_iUnion.2 ⟨x, Or.inl hw⟩), fun h => ?_⟩, hsee⟩
    obtain ⟨i, u, hu, e⟩ := planeHeight_mem_image_iff.1 h
    exact (hsee i u hu).ne e.symm
  · -- along the band
    refine JoinedIn.ofLine (f := fun t => X.cornerPoint c σ ((1 - t) + t * s) (t * z)) ?_
      (by simp) (by simp) ?_
    · have := X.continuous_square c
      unfold cornerPoint
      fun_prop
    rintro _ ⟨t, ⟨t0, t1⟩, rfl⟩
    obtain ⟨hs0, hs1⟩ := hs
    have hpos : 0 < (1 - t) + t * s := by
      rcases t1.eq_or_lt with rfl | h
      · linarith
      · nlinarith
    have hzt : |t * z| < 1 := by
      rw [abs_mul, abs_of_nonneg t0]
      exact (mul_le_of_le_one_left (abs_nonneg z) t1).trans_lt hz
    have hb := cornerPoint_coord_mem (σ := σ) (s := (1 - t) + t * s) ⟨hpos.le, by nlinarith⟩ hzt.le
    obtain ⟨hz1, hz2⟩ := abs_lt.1 hzt
    have hne : ∀ a : ℝ, 0 < a → side σ * ((1 - t) + t * s) * a / 2 ≠ 0 := fun a h => by
      have : side σ ≠ 0 := by cases σ <;> simp [side]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero this hpos.ne') h.ne') two_ne_zero
    have hsee := X.mem_seenFromBelow_of_square (c := c) (mem_outerSquare_of_norm_le
      (abs_add_abs_le_of_mem_band hb.1)) (hne (1 + t * z) (by linarith))
      (hne (1 - t * z) (by linarith)) (t * z)
    simp only [cornerPoint_eq_bandPoint]
    exact ⟨⟨Or.inr ⟨c, σ, he, _, hb, rfl⟩, X.bandPoint_mem_openStateSurface hb.1 hzt⟩, hsee⟩

omit hfree in
/-- The middle of a band between its two quarter points. -/
lemma joinedIn_gateSet (c : Fin D.numCrossings) {σ : Bool} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 4)) :
    JoinedIn (X.gateSet c) (X.cornerPoint c true (1 / 4) 0) (X.cornerPoint c σ s 0) := by
  refine JoinedIn.ofLine (f := fun t => X.bandPoint c ((((1 - t) / 4 + t * (side σ * s)) / 2,
    ((1 - t) / 4 + t * (side σ * s)) / 2), 0)) ?_ ?_ ?_ ?_
  · have := X.continuous_square c
    unfold bandPoint
    fun_prop
  · simp [cornerPoint, bandPoint, side]
  · simp [cornerPoint, bandPoint]
  rintro _ ⟨t, ⟨t0, t1⟩, rfl⟩
  have hs' : |side σ * s| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_nonneg hs.1, show |side σ| = 1 by cases σ <;> simp [side], one_mul]
    exact hs.2
  obtain ⟨a, b⟩ := abs_le.1 hs'
  have h : |((1 - t) / 4 + t * (side σ * s)) / 2 + ((1 - t) / 4 + t *
      (side σ * s)) / 2| ≤ 1 / 4 := by
    rw [abs_le]
    constructor <;> nlinarith
  exact ⟨_, ⟨⟨h.trans (by norm_num), by simp, by simp⟩, h.trans_lt (by norm_num), by simp⟩, rfl⟩

/-- The class of slots of a circle. -/
abbrev Vertex (D : LinkDiagram) : Type :=
  Quotient (D.toUnorientedDiagram.stateSetoid ∅)

/-- A circle is that of its class. -/
lemma stateCircle_out (x : Fin D.numCrossings × Fin 4) :
    X.stateCircle (Quotient.mk (D.toUnorientedDiagram.stateSetoid ∅) x).out = X.stateCircle x :=
  (X.stateCircle_eq_iff_stateSetoid hfree).2 (Quotient.mk_out _)

variable (hA : D.toUnorientedDiagram.IsAAdequate)

/-- The cover of the open surface along the state graph: the pieces of the circles and the middles
of the bands. -/
def surfaceCover : GraphCover X.openStateSurface (Vertex D) (Fin D.numCrossings) where
  piece v := Subtype.val ⁻¹' X.pieceSet v.out
  isOpen_piece v := X.isOpen_pieceSet hfree _
  isSimplyConnected_piece v :=
    X.isSimplyConnected_pieceSet hfree (X.stateCircle_cornerSlot_ne hfree hA) _
  exists_mem_piece q := by
    obtain ⟨x, hx⟩ := X.exists_mem_pieceSet q.2.1
    exact ⟨⟦x⟧, (X.pieceSet_congr (X.stateCircle_out hfree x)).ge hx⟩
  centre v := ⟨X.centrePoint v.out, (X.centrePoint_mem hfree _).2.1⟩
  centre_mem v := Or.inl (Or.inr (X.centrePoint_mem hfree _).1)
  gate c := Subtype.val ⁻¹' X.gateSet c
  isPathConnected_gate := X.isPathConnected_gateSet
  middle c := ⟨X.cornerPoint c true (1 / 4) 0, (X.gateSet_subset c true
    (X.joinedIn_gateSet c (σ := true) (s := 1 / 4) ⟨by norm_num, le_rfl⟩).target_mem).1⟩
  middle_mem c := (X.joinedIn_gateSet c (σ := true) (s := 1 / 4) ⟨by norm_num, le_rfl⟩).target_mem
  src c := ⟦cornerSlot c true⟧
  tgt c := ⟦cornerSlot c false⟧
  gate_subset c q hq :=
    ⟨(X.pieceSet_congr (X.stateCircle_out hfree _)).ge (X.gateSet_subset c true hq).2,
      (X.pieceSet_congr (X.stateCircle_out hfree _)).ge (X.gateSet_subset c false hq).2⟩
  exists_gate i j q hij hi hj := by
    have hne : X.stateCircle i.out ≠ X.stateCircle j.out := fun h => hij (by
      rw [← i.out_eq, ← j.out_eq]
      exact Quotient.sound ((X.stateCircle_eq_iff_stateSetoid hfree).1 h))
    obtain ⟨c, σ, hc, h1, h2⟩ := X.exists_gateSet_of_mem_pieceSet hfree hne q.2 hi hj
    have key : ∀ {τ} {k : Vertex D}, X.stateCircle (cornerSlot c τ) = X.stateCircle k.out →
        (⟦cornerSlot c τ⟧ : Vertex D) = k := fun {τ k} h => by
      rw [← k.out_eq]
      exact Quotient.sound ((X.stateCircle_eq_iff_stateSetoid hfree).1 h)
    refine ⟨c, hc, ?_⟩
    cases σ
    exacts [Or.inr ⟨key h2, key h1⟩, Or.inl ⟨key h1, key h2⟩]

include hA

/-- The open surface of a connected code is path connected. -/
theorem isPathConnected_openStateSurface (hconn : D.toUnorientedDiagram.IsConnected)
    [Nonempty (Fin D.numCrossings)] : IsPathConnected X.openStateSurface := by
  let C := X.surfaceCover hfree hA
  rw [isPathConnected_iff_pathConnectedSpace]
  have hpiece : ∀ v, ∀ q ∈ C.piece v, Joined (C.centre v) q := fun v q hq =>
    ((C.isSimplyConnected_piece v).isPathConnected.joinedIn _ (C.centre_mem v) _ hq).joined
  have hedge : ∀ c, Joined (C.centre (C.src c)) (C.centre (C.tgt c)) := fun c =>
    (hpiece _ _ (C.gate_subset c (C.middle_mem c)).1).trans
      (hpiece _ _ (C.gate_subset c (C.middle_mem c)).2).symm
  let R : Setoid (Fin D.numCrossings × Fin 4) :=
    Setoid.comap (fun x => C.centre ⟦x⟧) (pathSetoid _)
  have hle : D.toUnorientedDiagram.pieceSetoid ≤ R := by
    refine Setoid.eqvGen_le ?_
    rintro x y (rfl | rfl)
    · show Joined (C.centre ⟦x⟧) (C.centre ⟦D.edge x⟧)
      rw [Quotient.sound (s := D.toUnorientedDiagram.stateSetoid ∅) (a := x) (b := D.edge x)
        (.rel _ _ (Or.inl rfl))]
    · obtain ⟨c, s⟩ := x
      have h : ∀ t : Fin 4, Joined (C.centre (C.src c)) (C.centre ⟦(c, t)⟧) := fun t => by
        have hs : (⟦(c, t)⟧ : Vertex D) = ⟦cornerSlot c true⟧ ∨
            (⟦(c, t)⟧ : Vertex D) = ⟦cornerSlot c false⟧ := by
          fin_cases t
          exacts [Or.inl (Quotient.sound (.rel _ _ (Or.inr
              (by simp [cornerSlot, UnorientedDiagram.smoothPartner])))), Or.inl rfl,
            Or.inr (Quotient.sound (.rel _ _ (Or.inr
              (by simp [cornerSlot, UnorientedDiagram.smoothPartner])))), Or.inr rfl]
        rcases hs with e | e <;> rw [e]
        exacts [Joined.refl _, hedge c]
      exact (h s).symm.trans (h (s + 1))
  have hone : Subsingleton (Quotient D.toUnorientedDiagram.pieceSetoid) := by
    refine Finite.card_le_one_iff_subsingleton.1 ?_
    have h : numClassesUnder D.edge D.turn + D.numFreeCircles = 1 := hconn
    rw [numClassesUnder_eq_card_quotient D.edge_injective D.toUnorientedDiagram.turn_injective] at h
    exact Nat.le_of_add_right_le h.le
  refine ⟨⟨C.centre ⟦(Classical.arbitrary _, 0)⟧⟩, fun a b => ?_⟩
  obtain ⟨u, hu⟩ := C.exists_mem_piece a
  obtain ⟨v, hv⟩ := C.exists_mem_piece b
  refine ((hpiece u a hu).symm.trans ?_).trans (hpiece v b hv)
  rw [← u.out_eq, ← v.out_eq]
  exact hle (Quotient.exact (Subsingleton.elim (Quotient.mk D.pieceSetoid u.out)
    (Quotient.mk D.pieceSetoid v.out)))

end Crossings

end Canon.StateSurface
