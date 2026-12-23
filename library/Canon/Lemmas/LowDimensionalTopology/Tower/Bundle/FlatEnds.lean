/-
The faces of a cut complex on the ends of the bands.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.FlatLabels
import Canon.Lemmas.LowDimensionalTopology.Tower.CollapsedCells

/-!
# The band ends

A face of a cell is on an end of a band when its centre is, that is when a cutting form is among
its forms.  Over the cells of the base these are the faces at the levels other than the whole, and
the number of labels at which a face has weight is two more than the kind of its cell.  The faces
on the band ends are two copies of the surface; their count gives the defect of the surface.

## Main definitions and results

* `LowDimensionalTopology.Tower.endFaces`, `LowDimensionalTopology.Tower.flatDefect`: the faces on the band ends by
  their kind, and their defect.
* `LowDimensionalTopology.Tower.centreOf_overFace_mem_band_iff`: the marking.
* `LowDimensionalTopology.Tower.faceSupport_overFace`: the weights do not depend on the level.
-/

open Set NormalSurface NormalSurfaces NormalSurfaces.Retriangulate TetrahedralGluing

noncomputable section

namespace LowDimensionalTopology.Tower

variable {τ : Type} {x : τ × Fin 10 → ℕ} {N : ℕ} {V : τ → Fin 4 → Fin N}

open scoped Classical in
/-- The labels at which some point has weight. -/
def faceSupport (C : Finset (Fin N → ℝ)) : Finset (Fin N) :=
  Finset.univ.filter fun v => ∃ w ∈ C, w v ≠ 0

/-- The faces on the band ends of a kind: corners `0`, sides `1` and polygons `2`. -/
def endFaces (V : τ → Fin 4 → Fin N) (x : τ × Fin 10 → ℕ) (k : Fin 3) :
    Set (Finset (Fin N → ℝ)) :=
  {C | (∃ c, IsFaceOf positionSides positionPoint (fun a : Σ t, Position x t => placeMap V a.1) c C)
    ∧ centreOf C ∈ placedBand V x {r | |r| ≤ 1 / 4} ∧ (faceSupport C).card = k + 2}

/-- The components of the polygons on the band ends. -/
def EndClass (V : τ → Fin 4 → Fin N) (x : τ × Fin 10 → ℕ) : Type :=
  Quotient (Relation.EqvGen.setoid fun C D : endFaces V x 2 =>
    ∃ E ∈ endFaces V x 1, E ⊆ C.1 ∧ E ⊆ D.1)

/-- **The defect of the flat surface**: the Euler characteristic and the components of its two
copies on the band ends. -/
def flatDefect (V : τ → Fin 4 → Fin N) (x : τ × Fin 10 → ℕ) : ℕ :=
  ((endFaces V x 1).ncard - ((endFaces V x 0).ncard : ℤ) - (endFaces V x 2).ncard).natAbs +
    Nat.card (EndClass V x)

/-- The faces are finitely many. -/
theorem endFaces_finite [Finite τ] (k : Fin 3) : (endFaces V x k).Finite := by
  classical
  refine (Set.finite_range fun a : Σ c : Σ t, Position x t, Finset (Fin 4 ⊕ PositionSide c.2) =>
    Retriangulate.faceSet positionSides positionPoint
      (fun a : Σ t, Position x t => placeMap V a.1) a.1 a.2).subset ?_
  rintro C ⟨⟨c, S, -, rfl⟩, -⟩
  exact ⟨⟨c, S⟩, rfl⟩

instance [Finite τ] : Finite (EndClass V x) :=
  haveI := (endFaces_finite (V := V) (x := x) 2).to_subtype
  Finite.of_surjective (Quotient.mk _) Quotient.mk_surjective

variable (h : IsLabelledNumbers V x)
include h

/-- A face is on a band end when one of the cutting forms is among its forms. -/
theorem centreOf_faceSet_mem_band_iff {c : Σ t, Position x t}
    {S : Finset (Fin 4 ⊕ PositionSide c.2)} (hS : ∃ j, S ⊆ positionSides c j) :
    centreOf (Retriangulate.faceSet positionSides positionPoint
        (fun a : Σ t, Position x t => placeMap V a.1) c S) ∈ placedBand V x {r | |r| ≤ 1 / 4} ↔
      ∃ i, Sum.inr i ∈ S := by
  have hM := h.isCellFamily.model c
  rw [← h.isCellFamily.map_faceCentre c S,
    mem_placedBand_edge_iff h c ⟨hM.faceCentre_mem hS, hM.form_faceCentre_nonneg hS⟩]
  exact exists_congr fun i => hM.form_faceCentre_eq_zero hS

/-- The centre of a face has weight where the face has. -/
theorem centreOf_apply_eq_zero_iff {c : Σ t, Position x t} {C : Finset (Fin N → ℝ)}
    (hC : IsFaceOf positionSides positionPoint (fun a : Σ t, Position x t => placeMap V a.1) c C)
    (v : Fin N) : centreOf C v = 0 ↔ v ∉ faceSupport C := by
  classical
  have hnonneg : ∀ w ∈ C, 0 ≤ w v := by
    obtain ⟨S, -, rfl⟩ := hC
    intro w hw
    obtain ⟨-, y, hy, rfl⟩ := h.isCellFamily.mem_of_mem_faceSet hw
    show 0 ≤ placeMap V c.1 y v
    by_cases hv : ∃ b, V c.1 b = v
    · obtain ⟨b, rfl⟩ := hv
      rw [placeMap_apply_label h.label_injective]
      exact (mem_stdSimplex_of_mem_cutBody hy).1 b
    · rw [placeMap_apply_of_notMem _ _ (not_exists.1 hv)]
  rw [centreOf, Finset.sum_apply, Finset.sum_eq_zero_iff_of_nonneg fun w hw => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (hnonneg w hw)]
  have hne : (C.card : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.2 (Finset.card_pos.2 hC.nonempty).ne')
  simp [faceSupport, hne]

/-- An end of a segment on a face has the forms of the face. -/
theorem subset_cutSides_of_fibreEnd_mem (r : Room x) {S : Finset (Fin 4 ⊕ PositionSide r.pos)}
    {c : CrossingEdge r.typ × Bool}
    (hc : fibreEnd V r.pos r.typ c ∈ Retriangulate.faceSet positionSides positionPoint
      (fun a : Σ t, Position x t => placeMap V a.1) ⟨r.tet, r.pos⟩ S) :
    S ⊆ cutSides (positionCuts r.pos) (betweenCorner h.numbers r.between r.nonempty c) := by
  classical
  obtain ⟨j, hj, he⟩ := Finset.mem_image.1 hc
  rw [fibreEnd_eq h r.between r.nonempty] at he
  obtain rfl := h.isCellFamily.corner_injective ⟨r.tet, r.pos⟩
    (placeMap_injective h.label_injective r.tet he)
  exact (Finset.mem_filter.1 hj).2

/-- **Over the cells of the base the marked faces are those at an end.** -/
theorem centreOf_overFace_mem_band_iff (φ : RoomFlag x) (k : Fin 3) (l : Bundle.Level) :
    centreOf (φ.overFace V k l) ∈ placedBand V x {r | |r| ≤ 1 / 4} ↔ l ≠ none := by
  classical
  obtain ⟨S, ⟨j, hj⟩, hS⟩ := φ.isFaceOf_overFace h k l
  rw [← hS, centreOf_faceSet_mem_band_iff h ⟨j, hj⟩]
  constructor
  · rintro ⟨i, hi⟩ rfl
    obtain ⟨e, he⟩ := φ.corners_nonempty k
    have key : ∀ s, i = betweenSide φ.room.between s := fun s => by
      have := subset_cutSides_of_fibreEnd_mem h φ.room (S := S) (c := (e, s)) (by
        rw [hS]
        exact (RoomFlag.fibreEnd_mem_overFace_iff h φ).2 ⟨he, Finset.mem_univ _⟩)
      exact ((subset_cutSides_betweenCorner h.numbers φ.room.between φ.room.nonempty S (e, s)).1
        this).2 i hi
    have := (key true).symm.trans (key false)
    simp [betweenSide] at this
  · intro hl
    obtain ⟨b, rfl⟩ := Option.ne_none_iff_exists'.1 hl
    refine ⟨betweenSide φ.room.between b,
      (h.isCellFamily.mem_iff_forall_corner ⟨j, hj⟩).2 fun j' hj' => ?_⟩
    obtain ⟨c, rfl⟩ := (betweenCorner_bijective h.numbers φ.room.between φ.room.nonempty).2 j'
    refine (h.isCellFamily.model _).corner_zero _ _ ?_
    have hc : fibreEnd V φ.room.pos φ.room.typ c ∈ φ.overFace V k (some b) := by
      rw [← hS, fibreEnd_eq h φ.room.between φ.room.nonempty]
      exact Finset.mem_image_of_mem _ hj'
    refine Finset.singleton_subset_iff.1 ((subset_cutSides_betweenCorner h.numbers φ.room.between
      φ.room.nonempty {Sum.inr (betweenSide φ.room.between b)} c).2 ⟨by simp, fun i hi => ?_⟩)
    rw [Sum.inr_injective (Finset.mem_singleton.1 hi),
      show c.2 = b from Finset.mem_singleton.1 ((RoomFlag.fibreEnd_mem_overFace_iff h φ).1 hc).2]

omit h in
/-- The corners of the tetrahedron at a cell of the base. -/
def RoomFlag.tetCorners (φ : RoomFlag x) (k : Fin 3) : Finset (Fin 4) :=
  (φ.corners k).biUnion fun e => {e.1.1, e.1.2}

/-- **The weights over a cell of the base do not depend on the level.** -/
theorem faceSupport_overFace (φ : RoomFlag x) (k : Fin 3) (l : Bundle.Level) :
    faceSupport (φ.overFace V k l) = (φ.tetCorners k).image (V φ.room.tet) := by
  classical
  ext v
  simp only [faceSupport, RoomFlag.tetCorners, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨w, hw, hv⟩
    obtain ⟨⟨e, s⟩, he, rfl⟩ := Finset.mem_image.1 hw
    by_contra g
    refine hv ?_
    rw [fibreEnd, placeMap_edgePoint, Pi.add_apply,
      Pi.single_eq_of_ne fun (g' : v = _) => g ⟨_, ⟨e, (Finset.mem_product.1 he).1, Or.inl rfl⟩,
        g'.symm⟩,
      Pi.single_eq_of_ne fun (g' : v = _) => g ⟨_, ⟨e, (Finset.mem_product.1 he).1, Or.inr rfl⟩,
        g'.symm⟩, add_zero]
  · rintro ⟨b, ⟨e, he, hb⟩, rfl⟩
    obtain ⟨s, hs⟩ := levelEnds_nonempty l
    refine ⟨_, (RoomFlag.fibreEnd_mem_overFace_iff h φ (c := (e, s))).2 ⟨he, hs⟩, ?_⟩
    rcases hb with rfl | rfl
    exacts [(fibreEnd_apply_pos h φ.room (e, s)).1.ne', (fibreEnd_apply_pos h φ.room (e, s)).2.ne']

/-- A cell of the base has two more labels than its kind. -/
theorem card_faceSupport_overFace (φ : RoomFlag x) (k : Fin 3) (l : Bundle.Level) :
    (faceSupport (φ.overFace V k l)).card = k + 2 := by
  classical
  rw [faceSupport_overFace h, Finset.card_image_of_injective _ (h.label_injective _)]
  rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) k with rfl | rfl | rfl
  · simp [RoomFlag.tetCorners, RoomFlag.corners, Finset.card_pair φ.edge.ne]
  · have : φ.tetCorners 1 = Finset.univ.erase φ.face := by
      obtain ⟨-, hav, hcov, -⟩ := φ.otherEdge_spec
      ext c
      simp only [RoomFlag.tetCorners, RoomFlag.corners, show (1 : Fin 3) ≠ 0 by decide, if_false,
        if_true, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase,
        Finset.mem_univ, and_true, exists_eq_or_imp, exists_eq_left]
      constructor
      · rintro ((rfl | rfl) | rfl | rfl)
        exacts [φ.ne_left.symm, φ.ne_right.symm, hav.1.symm, hav.2.symm]
      · intro hc
        rcases hcov c with g | g | g | g | g
        exacts [absurd g hc, Or.inl (Or.inl g), Or.inl (Or.inr g), Or.inr (Or.inl g),
          Or.inr (Or.inr g)]
    rw [this]
    simp
  · have : φ.tetCorners 2 = Finset.univ := Finset.eq_univ_of_forall fun b => by
      obtain ⟨e, he⟩ := (by decide : ∀ (k : Fin 7) (b : Fin 4),
        ∃ e : CrossingEdge k, e.1.1 = b ∨ e.1.2 = b) φ.room.typ b
      exact Finset.mem_biUnion.2 ⟨e, Finset.mem_univ _, by simpa [eq_comm] using he⟩
    rw [this]
    rfl

/-- The faces at an end over a cell of the base are on a band end. -/
theorem overFace_mem_endFaces (φ : RoomFlag x) (k : Fin 3) (b : Bool) :
    φ.overFace V k (some b) ∈ endFaces V x k :=
  ⟨⟨_, φ.isFaceOf_overFace h k _⟩,
    (centreOf_overFace_mem_band_iff h φ k _).2 (Option.some_ne_none b),
    card_faceSupport_overFace h φ k _⟩

omit h in
/-- A position with a corner is a room or no room. -/
theorem exists_room_of_not_isCore {c : Σ t, Position x t} {C : Finset (Fin N → ℝ)}
    (hC : IsFaceOf positionSides positionPoint (fun a : Σ t, Position x t => placeMap V a.1) c C)
    (hc : ¬IsCore c.2) : ∃ r : Room x, (⟨r.tet, r.pos⟩ : Σ t, Position x t) = c := by
  obtain ⟨t, p⟩ := c
  simp only [IsCore, not_forall, not_not] at hc
  obtain ⟨k, hk⟩ := hc
  obtain ⟨S, ⟨j, -⟩, -⟩ := hC
  exact ⟨⟨t, p, k, hk, ⟨_, cutPoint_mem_cutBody j⟩⟩, rfl⟩

/-- A face on a band end is over the base or in a cell that is no room. -/
theorem exists_overFace_of_mem_endFaces {k : Fin 3} {C : Finset (Fin N → ℝ)}
    (hC : C ∈ endFaces V x k) :
    (∃ c : Σ t, Position x t, IsCore c.2 ∧
      IsFaceOf positionSides positionPoint (fun a : Σ t, Position x t => placeMap V a.1) c C) ∨
      ∃ (φ : RoomFlag x) (b : Bool), C = φ.overFace V k (some b) := by
  obtain ⟨⟨c, hc⟩, hband, hcard⟩ := hC
  by_cases hcore : IsCore c.2
  · exact Or.inl ⟨c, hcore, hc⟩
  obtain ⟨r, rfl⟩ := exists_room_of_not_isCore hc hcore
  obtain ⟨φ, -, k', l, rfl⟩ := exists_overFace_of_isFaceOf h r hc
  rw [card_faceSupport_overFace h] at hcard
  obtain rfl : k' = k := Fin.ext (by omega)
  obtain ⟨b, rfl⟩ :=
    Option.ne_none_iff_exists'.1 ((centreOf_overFace_mem_band_iff h φ k' l).1 hband)
  exact Or.inr ⟨φ, b, rfl⟩

end LowDimensionalTopology.Tower
