/-
The faces of the parallel cells over the cells of their base.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.FlatFlags

/-!
# Faces over the cells of the base

Over the vertex, the edge and the face of a flag a room has a face at each end and one across.
These are all its faces, and such a face tells the kind of its cell and whether it lies across.
A cell that is no room has its whole body in no room, and two rooms with one polygon are one.

## Main definitions and results

* `LowDimensionalTopology.Tower.RoomFlag.overFace`: the face over a cell of a flag at a level.
* `LowDimensionalTopology.Tower.exists_overFace_of_isFaceOf`, `exists_flag_of_nested`: faces of a room are
  over cells, nested ones over those of one flag.
* `LowDimensionalTopology.Tower.exists_cell_across`: a side seen from the tetrahedron across it.
-/

open Set NormalSurface NormalSurfaces NormalSurfaces.Retriangulate TetrahedralGluing

noncomputable section

namespace LowDimensionalTopology.Tower

variable {τ : Type} {x : τ × Fin 10 → ℕ} {N : ℕ} {V : τ → Fin 4 → Fin N}

/-- The ends at a level. -/
def levelEnds : Bundle.Level → Finset Bool
  | none => Finset.univ
  | some b => {b}

/-- A level has an end. -/
theorem levelEnds_nonempty (l : Bundle.Level) : (levelEnds l).Nonempty := by
  cases l <;> simp [levelEnds]

/-- The ends of a turned level. -/
theorem mem_levelEnds_flipLevel : ∀ (ε s : Bool) (l : Bundle.Level),
    s ∈ levelEnds (Bundle.flipLevel ε l) ↔ xor s ε ∈ levelEnds l := by
  decide

/-- A level in the ends of another is that level or lies in the whole. -/
private theorem eq_or_of_levelEnds_subset : ∀ l l' : Bundle.Level,
    levelEnds l ⊆ levelEnds l' → l' = none ∨ l = l' := by
  decide

/-- The number of ends tells whether a level is the whole. -/
private theorem none_iff_of_card_levelEnds : ∀ l l' : Bundle.Level,
    (levelEnds l).card = (levelEnds l').card → (l = none ↔ l' = none) := by
  decide

/-- The corners of the middle polygon in the cell of a kind of a flag. -/
def RoomFlag.corners (φ : RoomFlag x) (k : Fin 3) : Finset (CrossingEdge φ.room.typ) :=
  if k = 0 then {φ.edge} else if k = 1 then {φ.edge, φ.otherEdge} else Finset.univ

/-- The face over the cell of a kind of a flag at a level. -/
def RoomFlag.overFace (V : τ → Fin 4 → Fin N) (φ : RoomFlag x) (k : Fin 3) (l : Bundle.Level) :
    Finset (Fin N → ℝ) :=
  (φ.corners k ×ˢ levelEnds l).image (fibreEnd V φ.room.pos φ.room.typ)

/-- A middle polygon has three corners at least. -/
theorem three_le_card_crossingEdge : ∀ k : Fin 7, 3 ≤ Fintype.card (CrossingEdge k) := by
  decide +kernel

namespace RoomFlag

variable (φ : RoomFlag x) {k k' : Fin 3}

/-- The number of corners of a cell. -/
theorem card_corners_cases :
    (φ.corners 0).card = 1 ∧ (φ.corners 1).card = 2 ∧ 3 ≤ (φ.corners 2).card :=
  ⟨rfl, Finset.card_pair φ.otherEdge_spec.1.symm, three_le_card_crossingEdge φ.room.typ⟩

/-- The kind is known from the number of corners. -/
theorem eq_of_card_corners {ψ : RoomFlag x} (h : (φ.corners k).card = (ψ.corners k').card) :
    k = k' := by
  obtain ⟨a₀, a₁, a₂⟩ := φ.card_corners_cases
  obtain ⟨b₀, b₁, b₂⟩ := ψ.card_corners_cases
  fin_cases k <;> fin_cases k' <;> simp at h ⊢ <;> omega

/-- Cells grow with their kind. -/
theorem corners_mono (hk : k ≤ k') : φ.corners k ⊆ φ.corners k' := by
  fin_cases k <;> fin_cases k' <;> simp [corners] at hk ⊢

/-- A cell has a corner. -/
theorem corners_nonempty (k : Fin 3) : (φ.corners k).Nonempty :=
  ⟨φ.edge, φ.corners_mono (Fin.zero_le k) (Finset.mem_singleton_self _)⟩

/-- The cells of a flag are faces of the middle polygon. -/
theorem exists_baseFace_eq (k : Fin 3) : ∃ R, baseFace φ.room.typ R = φ.corners k := by
  fin_cases k
  · refine ⟨{φ.face, φ.otherFace}, Finset.ext fun e => ?_⟩
    simp only [baseFace, corners, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or, Fin.zero_eta, if_true]
    refine ⟨fun g => ?_, fun g => ?_⟩
    · rcases φ.otherEdge_spec.2.2.2 e (Ne.symm g.1.1) (Ne.symm g.2.1) with e' | e'
      · exact e'
      · exfalso
        obtain ⟨-, hav, hcov, -⟩ := φ.otherEdge_spec
        obtain ⟨hne, hav', -⟩ := φ.otherFace_spec
        rcases hcov φ.otherFace with c | c | c | c | c
        · exact hne c
        · exact hav'.1 c
        · exact hav'.2 c
        · exact g.1.2 (by rw [e', c])
        · exact g.2.2 (by rw [e', c])
    · subst g
      exact ⟨⟨φ.ne_left.symm, φ.otherFace_spec.2.1.1.symm⟩,
        φ.ne_right.symm, φ.otherFace_spec.2.1.2.symm⟩
  · refine ⟨{φ.face}, Finset.ext fun e => ?_⟩
    simp only [baseFace, corners, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.mk_one, show (1 : Fin 3) ≠ 0 by decide, if_false, if_true]
    refine ⟨fun g => φ.otherEdge_spec.2.2.2 e (Ne.symm g.1) (Ne.symm g.2), fun g => ?_⟩
    rcases g with rfl | rfl
    exacts [⟨φ.ne_left.symm, φ.ne_right.symm⟩,
      ⟨φ.otherEdge_spec.2.1.1.symm, φ.otherEdge_spec.2.1.2.symm⟩]
  · exact ⟨∅, by simp [baseFace, corners]⟩

/-- The middles of the corners of the cell of a kind. -/
def midSet (V : τ → Fin 4 → Fin N) (k : Fin 3) : Finset (Fin N → ℝ) :=
  (φ.corners k).image (fibreMid V φ.room.pos φ.room.typ)

theorem midSet_zero : φ.midSet V 0 = {φ.mid V} :=
  Finset.image_singleton _ _

theorem midSet_one : φ.midSet V 1 = {φ.mid V, φ.otherMid V} := by
  rw [midSet, corners, if_neg (by decide), if_pos rfl, Finset.image_insert, Finset.image_singleton]
  rfl

theorem midSet_one_changeVertex : φ.changeVertex.midSet V 1 = φ.midSet V 1 := by
  rw [midSet_one, midSet_one, otherMid_changeVertex, Finset.pair_comm]
  rfl

/-- Flags of one room have one face. -/
theorem midSet_two_eq {φ ψ : RoomFlag x} (hr : φ.room = ψ.room) :
    φ.midSet V 2 = ψ.midSet V 2 := by
  obtain ⟨r, e, a, p₁, p₂⟩ := φ
  obtain ⟨r', e', a', q₁, q₂⟩ := ψ
  obtain rfl : r = r' := hr
  rfl

/-- A face over a cell has a point. -/
theorem overFace_nonempty (k : Fin 3) (l : Bundle.Level) : (φ.overFace V k l).Nonempty :=
  ((φ.corners_nonempty k).product (levelEnds_nonempty l)).image _

/-- Incidence of faces over one flag. -/
theorem overFace_mono {l l' : Bundle.Level} (h : Bundle.IsBelow (k, l) (k', l')) :
    φ.overFace V k l ⊆ φ.overFace V k' l' := by
  obtain ⟨hk, hl⟩ := h
  refine Finset.image_subset_image (Finset.product_subset_product (φ.corners_mono hk) ?_)
  rcases hl with hl | hl <;> simp only at hl <;> subst hl
  exacts [Finset.subset_univ _, subset_rfl]

end RoomFlag

variable (h : IsLabelledNumbers V x)
include h

/-- A point of a room in another cell of its tetrahedron puts that cell between the discs. -/
theorem eq_pos_of_mem {t : τ} {p q : Position x t} {k : Fin 7} (hk : IsBetween p k) {y : Fin 4 → ℝ}
    (hy : y ∈ cutBody (positionCuts p)) (hy' : y ∈ cutBody (positionCuts q)) : p = q := by
  have hl := (cutBody_subset_room hk hy).2
  have hpq : (q k : ℕ) = p k := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with g | g
    · have h₁ := hy'.2 (.inr ⟨(k, false), Nat.lt_of_lt_of_le g (Nat.le_of_lt_succ (p k).isLt)⟩)
      rw [cutForm_positionCuts q _ hy'.1] at h₁
      simp only [Bool.false_eq_true, if_false] at h₁
      have : ((q k : ℕ) : ℝ) + 1 ≤ (p k : ℕ) := by exact_mod_cast g
      linarith [hl.1]
    · have h₁ := hy'.2 (.inr ⟨(k, true), show 0 < (q k : ℕ) by omega⟩)
      rw [cutForm_positionCuts q _ hy'.1] at h₁
      simp only [if_true] at h₁
      have : ((p k : ℕ) : ℝ) + 1 ≤ (q k : ℕ) := by exact_mod_cast g
      linarith [hl.2]
  exact eq_of_between h.numbers hk (Fin.ext hpq.symm) ⟨y, hy⟩ ⟨y, hy'⟩

/-- An end of a segment is a corner of its cell. -/
theorem fibreEnd_mem_cell (r : Room x) (c : CrossingEdge r.typ × Bool) :
    fibreEnd V r.pos r.typ c ∈ cutMarks V x ∧ fibreEnd V r.pos r.typ c ∈
      cell positionForm (fun _ => sumOne) (fun a : Σ t, Position x t => placeMap V a.1)
        ⟨r.tet, r.pos⟩ := by
  rw [fibreEnd_eq h r.between r.nonempty]
  exact (h.isCellFamily.corners ⟨r.tet, r.pos⟩).subset (mem_range_self _)

/-- A room through an end of a segment has the whole segment. -/
theorem exists_corner_of_mem (r : Room x) (c : CrossingEdge r.typ × Bool) (r' : Room x)
    (hm : fibreEnd V r.pos r.typ c ∈ cell positionForm (fun _ => sumOne)
      (fun a : Σ t, Position x t => placeMap V a.1) ⟨r'.tet, r'.pos⟩) :
    ∃ c' : CrossingEdge r'.typ × Bool, fibreEnd V r'.pos r'.typ c' = fibreEnd V r.pos r.typ c ∧
      fibreMid V r'.pos r'.typ c'.1 = fibreMid V r.pos r.typ c.1 := by
  obtain ⟨j, hj⟩ := (h.isCellFamily.corners ⟨r'.tet, r'.pos⟩).superset
    ⟨(fibreEnd_mem_cell h r c).1, hm⟩
  obtain ⟨c', rfl⟩ := (betweenCorner_bijective h.numbers r'.between r'.nonempty).2 j
  have he := (fibreEnd_eq h r'.between r'.nonempty c').trans hj
  exact ⟨c', he, fibreMid_eq_of_fibreEnd_eq h r'.between he⟩

namespace RoomFlag

variable (φ ψ : RoomFlag x)

/-- The segments over cells are in the faces. -/
theorem fibreEnd_mem_overFace_iff {k : Fin 3} {l : Bundle.Level}
    {c : CrossingEdge φ.room.typ × Bool} :
    fibreEnd V φ.room.pos φ.room.typ c ∈ φ.overFace V k l ↔
      c.1 ∈ φ.corners k ∧ c.2 ∈ levelEnds l :=
  ((fibreEnd_injective h φ.room.between φ.room.nonempty).mem_finset_image).trans
    Finset.mem_product

/-- Faces over one flag are nested as their cells and levels are. -/
theorem isBelow_of_overFace_subset {k k' : Fin 3} {l l' : Bundle.Level}
    (hs : φ.overFace V k l ⊆ φ.overFace V k' l') : Bundle.IsBelow (k, l) (k', l') := by
  obtain ⟨e, he⟩ := φ.corners_nonempty k
  obtain ⟨s, hs₀⟩ := levelEnds_nonempty l
  have hmem : ∀ e ∈ φ.corners k, ∀ s ∈ levelEnds l, e ∈ φ.corners k' ∧ s ∈ levelEnds l' :=
    fun e he s hs' => (fibreEnd_mem_overFace_iff h φ (c := (e, s))).1
      (hs ((fibreEnd_mem_overFace_iff h φ).2 ⟨he, hs'⟩))
  refine ⟨?_, ?_⟩
  · by_contra g
    rw [not_le] at g
    have h₁ : φ.corners k ⊆ φ.corners k' := fun e he => (hmem e he s hs₀).1
    have := φ.eq_of_card_corners (k := k) (k' := k') (ψ := φ)
      (congrArg Finset.card (h₁.antisymm (φ.corners_mono g.le)))
    exact g.ne' this
  · exact eq_or_of_levelEnds_subset l l' fun s hs' => (hmem e he s hs').2

/-- The face is a face of the cell. -/
theorem isFaceOf_overFace (k : Fin 3) (l : Bundle.Level) :
    IsFaceOf positionSides positionPoint (fun a : Σ t, Position x t => placeMap V a.1)
      ⟨φ.room.tet, φ.room.pos⟩ (φ.overFace V k l) := by
  classical
  obtain ⟨R, hR⟩ := φ.exists_baseFace_eq k
  refine (isFaceOf_iff_of_between h φ.room.between φ.room.nonempty _).2
    ⟨R, levelEnds l, levelEnds_nonempty l, hR ▸ φ.corners_nonempty k, ?_⟩
  rw [hR, overFace]

/-- Faces over different cells or levels of one flag are different. -/
theorem overFace_injective {k k' : Fin 3} {l l' : Bundle.Level}
    (he : φ.overFace V k l = φ.overFace V k' l') : k = k' ∧ l = l' := by
  obtain ⟨h₁, h₂⟩ := φ.isBelow_of_overFace_subset h he.subset
  obtain ⟨h₃, h₄⟩ := φ.isBelow_of_overFace_subset h he.superset
  refine ⟨le_antisymm h₁ h₃, ?_⟩
  rcases h₂ with g | g <;> rcases h₄ with g' | g' <;> simp only at g g'
  exacts [g'.trans g.symm, g'.symm, g, g]

variable {φ ψ}

/-- A face in another has its middles there. -/
theorem midSet_subset {k k' : Fin 3} {l l' : Bundle.Level}
    (hs : φ.overFace V k l ⊆ ψ.overFace V k' l') : φ.midSet V k ⊆ ψ.midSet V k' := by
  intro m hm
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hm
  obtain ⟨s, hs'⟩ := levelEnds_nonempty l
  obtain ⟨c, hc, hce⟩ := Finset.mem_image.1
    (hs ((fibreEnd_mem_overFace_iff h φ (c := (e, s))).2 ⟨he, hs'⟩))
  exact Finset.mem_image.2 ⟨c.1, (Finset.mem_product.1 hc).1,
    fibreMid_eq_of_fibreEnd_eq h ψ.room.between hce⟩

/-- The number of middles is the number of corners. -/
theorem card_midSet (k : Fin 3) : (φ.midSet V k).card = (φ.corners k).card :=
  Finset.card_image_of_injective _ (fibreMid_injective h φ.room)

/-- In one room a cell in a smaller one is that. -/
theorem midSet_subset_of_le {k k' : Fin 3} (hr : φ.room = ψ.room) (hk : k ≤ k')
    (hs : ψ.midSet V k' ⊆ φ.midSet V k) : φ.midSet V k ⊆ ψ.midSet V k' := by
  refine (Finset.eq_of_subset_of_card_le hs ?_).symm.subset
  rw [card_midSet h, card_midSet h]
  obtain ⟨r, e, a, p₁, p₂⟩ := φ
  obtain ⟨r', e', a', q₁, q₂⟩ := ψ
  obtain rfl : r = r' := hr
  obtain ⟨a₀, a₁, a₂⟩ := card_corners_cases (⟨r, e, a, p₁, p₂⟩ : RoomFlag x)
  obtain ⟨b₀, b₁, b₂⟩ := card_corners_cases (⟨r, e', a', q₁, q₂⟩ : RoomFlag x)
  refine le_trans (Finset.card_le_card (corners_mono _ hk)) (le_of_eq ?_)
  rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) k' with rfl | rfl | rfl
  exacts [a₀.trans b₀.symm, a₁.trans b₁.symm, rfl]

/-- Faces over cells with the same middles at one level are one. -/
theorem overFace_eq_of_midSet_eq {k k' : Fin 3} (hr : φ.room = ψ.room)
    (hm : φ.midSet V k = ψ.midSet V k') (l : Bundle.Level) :
    φ.overFace V k l = ψ.overFace V k' l := by
  obtain ⟨r, e, a, p₁, p₂⟩ := φ
  obtain ⟨r', e', a', q₁, q₂⟩ := ψ
  obtain rfl : r = r' := hr
  rw [overFace, overFace, Finset.image_injective (fibreMid_injective h r) hm]

/-- **A common face tells the middles of its segments and whether it lies across.** -/
theorem image_mid_eq_of_overFace_eq {k k' : Fin 3} {l l' : Bundle.Level}
    (he : φ.overFace V k l = ψ.overFace V k' l') :
    φ.midSet V k = ψ.midSet V k' ∧ k = k' ∧ (l = none ↔ l' = none) := by
  have hmid := (midSet_subset h he.subset).antisymm (midSet_subset h he.superset)
  have hcard := congrArg Finset.card hmid
  rw [card_midSet h, card_midSet h] at hcard
  refine ⟨hmid, φ.eq_of_card_corners hcard, ?_⟩
  have hc := congrArg Finset.card he
  rw [overFace, overFace, Finset.card_image_of_injective _
      (fibreEnd_injective h φ.room.between φ.room.nonempty),
    Finset.card_image_of_injective _ (fibreEnd_injective h ψ.room.between ψ.room.nonempty),
    Finset.card_product, Finset.card_product, hcard] at hc
  exact none_iff_of_card_levelEnds l l'
    (Nat.eq_of_mul_eq_mul_left (Finset.card_pos.2 (ψ.corners_nonempty k')) hc)

end RoomFlag

/-- **A face of a room is over a cell of a flag of it.** -/
theorem exists_overFace_of_isFaceOf (r : Room x) {C : Finset (Fin N → ℝ)}
    (hC : IsFaceOf positionSides positionPoint (fun a : Σ t, Position x t => placeMap V a.1)
      ⟨r.tet, r.pos⟩ C) : ∃ φ : RoomFlag x, φ.room = r ∧ ∃ k l, C = φ.overFace V k l := by
  classical
  obtain ⟨R, U, hU, ⟨e₀, he₀⟩, rfl⟩ := (isFaceOf_iff_of_between h r.between r.nonempty C).1 hC
  obtain ⟨l, rfl⟩ : ∃ l, levelEnds l = U :=
    (by decide : ∀ U : Finset Bool, U.Nonempty → ∃ l, levelEnds l = U) U hU
  simp only [baseFace, Finset.mem_filter, Finset.mem_univ, true_and] at he₀
  rcases R.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · obtain ⟨a, ha₁, ha₂⟩ :=
      (by decide : ∀ b c : Fin 4, ∃ a, a ≠ b ∧ a ≠ c) e₀.1.1 e₀.1.2
    exact ⟨⟨r, e₀, a, ha₁, ha₂⟩, rfl, 2, l, by simp [RoomFlag.overFace, RoomFlag.corners, baseFace]⟩
  let φ : RoomFlag x := ⟨r, e₀, a, fun g => he₀.1 (g ▸ ha), fun g => he₀.2 (g ▸ ha)⟩
  have honly : ∀ e ∈ baseFace r.typ R, e = e₀ ∨ e = φ.otherEdge := fun e he => by
    simp only [baseFace, Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact φ.otherEdge_spec.2.2.2 e (fun g => he.1 (g ▸ ha)) fun g => he.2 (g ▸ ha)
  refine ⟨φ, rfl, ?_⟩
  have hmem : e₀ ∈ baseFace r.typ R := by simp [baseFace, he₀]
  by_cases ho : φ.otherEdge ∈ baseFace r.typ R
  · refine ⟨1, l, ?_⟩
    rw [RoomFlag.overFace]
    congr 2
    refine Finset.ext fun e => ?_
    simp only [RoomFlag.corners, show (1 : Fin 3) ≠ 0 by decide, if_false, if_true,
      Finset.mem_insert, Finset.mem_singleton]
    exact ⟨honly e, fun g => g.elim (fun g => g ▸ hmem) fun g => g ▸ ho⟩
  · refine ⟨0, l, ?_⟩
    rw [RoomFlag.overFace]
    congr 2
    refine Finset.ext fun e => ?_
    simp only [RoomFlag.corners, if_true, Finset.mem_singleton]
    exact ⟨fun he => (honly e he).resolve_right fun g => ho (g ▸ he), fun g => g ▸ hmem⟩

/-- **Nested faces of a room are over the cells of one flag.** -/
theorem exists_flag_of_nested (r : Room x) {φ₀ : RoomFlag x} (hr₀ : φ₀.room = r)
    (s : Set (Finset (Fin N → ℝ)))
    (hface : ∀ C ∈ s, IsFaceOf positionSides positionPoint
      (fun a : Σ t, Position x t => placeMap V a.1) ⟨r.tet, r.pos⟩ C)
    (hnest : ∀ C ∈ s, ∀ D ∈ s, C ⊆ D ∨ D ⊆ C) :
    ∃ φ : RoomFlag x, φ.room = r ∧ ∀ C ∈ s, ∃ k l, C = φ.overFace V k l := by
  classical
  have hover := fun C (hC : C ∈ s) => exists_overFace_of_isFaceOf h r (hface C hC)
  choose ψ hψr k l hψ using hover
  suffices ∃ φ : RoomFlag x, φ.room = r ∧
      ∀ C (hC : C ∈ s), φ.midSet V (k C hC) = (ψ C hC).midSet V (k C hC) by
    obtain ⟨φ, hφr, hφ⟩ := this
    refine ⟨φ, hφr, fun C hC => ⟨k C hC, l C hC, (hψ C hC).trans ?_⟩⟩
    exact RoomFlag.overFace_eq_of_midSet_eq h ((hψr C hC).trans hφr.symm) (hφ C hC).symm _
  -- faces over cells of one kind are over one cell
  have hsub : ∀ C (hC : C ∈ s) D (hD : D ∈ s), k C hC ≤ k D hD →
      (ψ C hC).midSet V (k C hC) ⊆ (ψ D hD).midSet V (k D hD) := by
    intro C hC D hD hk
    have hr := (hψr C hC).trans (hψr D hD).symm
    rcases hnest C hC D hD with g | g <;> rw [hψ C hC, hψ D hD] at g
    · exact RoomFlag.midSet_subset h g
    · exact RoomFlag.midSet_subset_of_le h hr hk (RoomFlag.midSet_subset h g)
  have hone : ∀ C (hC : C ∈ s) D (hD : D ∈ s), k C hC = k D hD →
      (ψ C hC).midSet V (k C hC) = (ψ D hD).midSet V (k D hD) := fun C hC D hD hk =>
    (hsub C hC D hD hk.le).antisymm (hsub D hD C hC hk.ge)
  have htop : ∀ (φ : RoomFlag x), φ.room = r → ∀ C (hC : C ∈ s), k C hC = 2 →
      φ.midSet V (k C hC) = (ψ C hC).midSet V (k C hC) := fun φ hφ C hC hk => by
    rw [hk]
    exact RoomFlag.midSet_two_eq (hφ.trans (hψr C hC).symm)
  have hkind : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  by_cases h₁ : ∃ D, ∃ hD : D ∈ s, k D hD = 1
  · obtain ⟨D, hD, hkD⟩ := h₁
    -- a flag of the side at the corner, if one occurs
    obtain ⟨φ, hφr, hφ₁, hφ₀⟩ : ∃ φ : RoomFlag x, φ.room = r ∧
        φ.midSet V 1 = (ψ D hD).midSet V 1 ∧
        ∀ C (hC : C ∈ s), k C hC = 0 → φ.midSet V 0 = (ψ C hC).midSet V 0 := by
      by_cases h₀ : ∃ C, ∃ hC : C ∈ s, k C hC = 0
      · obtain ⟨C, hC, hkC⟩ := h₀
        have hrest : ∀ φ : RoomFlag x, φ.mid V = (ψ C hC).mid V → ∀ C' (hC' : C' ∈ s),
            k C' hC' = 0 → φ.midSet V 0 = (ψ C' hC').midSet V 0 := by
          intro φ hm C' hC' hk'
          have := hone C hC C' hC' (hkC.trans hk'.symm)
          rw [hkC, hk'] at this
          rw [← this, RoomFlag.midSet_zero, RoomFlag.midSet_zero, hm]
        have := hsub C hC D hD (hkC ▸ hkD ▸ Fin.zero_le _)
        rw [hkC, hkD, RoomFlag.midSet_zero, RoomFlag.midSet_one, Finset.singleton_subset_iff,
          Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with g | g
        · exact ⟨ψ D hD, hψr D hD, rfl, hrest _ g.symm⟩
        · exact ⟨(ψ D hD).changeVertex, hψr D hD, RoomFlag.midSet_one_changeVertex _,
            hrest _ g.symm⟩
      · exact ⟨ψ D hD, hψr D hD, rfl, fun C hC g => absurd ⟨C, hC, g⟩ h₀⟩
    refine ⟨φ, hφr, fun C hC => ?_⟩
    rcases hkind (k C hC) with g | g | g
    · rw [g]; exact hφ₀ C hC g
    · have := hone C hC D hD (g.trans hkD.symm)
      rw [g, hkD] at this
      rw [g, this, hφ₁]
    · exact htop φ hφr C hC g
  by_cases h₀ : ∃ C, ∃ hC : C ∈ s, k C hC = 0
  · obtain ⟨D, hD, hkD⟩ := h₀
    refine ⟨ψ D hD, hψr D hD, fun C hC => ?_⟩
    rcases hkind (k C hC) with g | g | g
    · have := hone C hC D hD (g.trans hkD.symm)
      rw [g, hkD] at this
      rw [g, this]
    · exact absurd ⟨C, hC, g⟩ h₁
    · exact htop _ (hψr D hD) C hC g
  refine ⟨φ₀, hr₀, fun C hC => ?_⟩
  rcases hkind (k C hC) with g | g | g
  exacts [absurd ⟨C, hC, g⟩ h₀, absurd ⟨C, hC, g⟩ h₁, htop φ₀ hr₀ C hC g]

omit h in
/-- The weights at the labels of the end of a segment. -/
theorem fibreEnd_apply_pos (h : IsLabelledNumbers V x) (r : Room x)
    (c : CrossingEdge r.typ × Bool) :
    0 < fibreEnd V r.pos r.typ c (V r.tet c.1.1.1) ∧
      0 < fibreEnd V r.pos r.typ c (V r.tet c.1.1.2) := by
  have hr : cornerRatio r.pos r.typ c ∈ Ioo (0 : ℝ) 1 :=
    gapRatio_mem_Ioo h r.between c.1 (σ := if c.2 then 1 / 4 else 3 / 4)
      (by split_ifs <;> norm_num)
  rw [fibreEnd, placeMap_edgePoint]
  have hne := (h.label_injective r.tet).ne c.1.ne
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm,
    add_zero, zero_add]
  exact ⟨by linarith [hr.2], hr.1⟩

/-- A tetrahedron whose cell has an end of a segment has both labels of its edge. -/
theorem mem_range_of_fibreEnd_mem (r : Room x) (c : CrossingEdge r.typ × Bool) {w : τ}
    {q : Position x w}
    (hm : fibreEnd V r.pos r.typ c ∈ cell positionForm (fun _ => sumOne)
      (fun a : Σ t, Position x t => placeMap V a.1) ⟨w, q⟩) :
    V r.tet c.1.1.1 ∈ range (V w) ∧ V r.tet c.1.1.2 ∈ range (V w) := by
  obtain ⟨y, -, hy⟩ := hm
  obtain ⟨h₁, h₂⟩ := fibreEnd_apply_pos h r c
  have key : ∀ v, 0 < fibreEnd V r.pos r.typ c v → v ∈ range (V w) := fun v hv => by
    by_contra g
    rw [← hy] at hv
    simp only at hv
    rw [placeMap_apply_of_notMem _ _ fun b hb => g ⟨b, hb⟩] at hv
    exact lt_irrefl _ hv
  exact ⟨key _ h₁, key _ h₂⟩

/-- **A room is the only cell in its tetrahedra with all segments at one end.** -/
theorem eq_of_forall_fibreEnd_mem (r : Room x) (s : Bool) {w : τ} {q : Position x w}
    (hm : ∀ e : CrossingEdge r.typ, fibreEnd V r.pos r.typ (e, s) ∈ cell positionForm
      (fun _ => sumOne) (fun a : Σ t, Position x t => placeMap V a.1) ⟨w, q⟩) :
    (⟨w, q⟩ : Σ t, Position x t) = ⟨r.tet, r.pos⟩ := by
  have hrange : range (V r.tet) ⊆ range (V w) := by
    rintro _ ⟨b, rfl⟩
    obtain ⟨e, he⟩ := (by decide : ∀ (k : Fin 7) (b : Fin 4),
      ∃ e : CrossingEdge k, e.1.1 = b ∨ e.1.2 = b) r.typ b
    have := mem_range_of_fibreEnd_mem h r (e, s) (hm e)
    rcases he with rfl | rfl
    exacts [this.1, this.2]
  obtain rfl : w = r.tet := by
    refine (h.eq_of_range_eq _ _ (Set.eq_of_subset_of_ncard_le hrange ?_)).symm
    rw [Set.ncard_range_of_injective (h.label_injective _),
      Set.ncard_range_of_injective (h.label_injective _)]
  obtain ⟨e, -⟩ := (by decide : ∀ (k : Fin 7), ∃ e : CrossingEdge k, e = e) r.typ
  obtain ⟨y, hy, hye⟩ := hm e
  obtain ⟨-, z, hz, hze⟩ := fibreEnd_mem_cell h r (e, s)
  obtain rfl : y = z := placeMap_injective h.label_injective _ (hye.trans hze.symm)
  exact congrArg (Sigma.mk r.tet) (eq_pos_of_mem h r.between hz hy).symm

/-- **A side seen from a tetrahedron across it lies in one cell there.** -/
theorem exists_cell_across (r : Room x) (cs : Finset (CrossingEdge r.typ × Bool)) {w : τ}
    (hw : ∀ c ∈ cs, V r.tet c.1.1.1 ∈ range (V w) ∧ V r.tet c.1.1.2 ∈ range (V w)) :
    ∃ q : Position x w, ∀ c ∈ cs, fibreEnd V r.pos r.typ c ∈
      cell positionForm (fun _ => sumOne) (fun a : Σ t, Position x t => placeMap V a.1)
        ⟨w, q⟩ := by
  classical
  rcases cs.eq_empty_or_nonempty with rfl | ⟨c₀, hc₀⟩
  · exact ⟨fun k => 0, by simp⟩
  -- the ends as points of the other tetrahedron
  have hpt : ∀ c ∈ cs, ∃ y : stdSimplex ℝ (Fin 4), ∃ z ∈ cutBody (positionCuts r.pos),
      placeMap V w (y : Fin 4 → ℝ) = fibreEnd V r.pos r.typ c ∧
        placeMap V r.tet z = fibreEnd V r.pos r.typ c := by
    intro c hc
    obtain ⟨⟨a', ha'⟩, b', hb'⟩ := hw c hc
    obtain ⟨-, z, hz, hze⟩ := fibreEnd_mem_cell h r c
    have hr : cornerRatio r.pos r.typ c ∈ Ioo (0 : ℝ) 1 :=
      gapRatio_mem_Ioo h r.between c.1 (σ := if c.2 then 1 / 4 else 3 / 4)
        (by split_ifs <;> norm_num)
    refine ⟨⟨edgePoint a' b' (cornerRatio r.pos r.typ c), fun d => ?_, ?_⟩, z, hz, ?_, hze⟩
    · simp only [edgePoint, Pi.add_apply, Pi.single_apply]
      split_ifs <;> linarith [hr.1, hr.2]
    · simp [edgePoint, Finset.sum_add_distrib]
    · show placeMap V w (edgePoint a' b' (cornerRatio r.pos r.typ c)) = _
      rw [placeMap_edgePoint, ha', hb', fibreEnd, placeMap_edgePoint]
  choose! y z hz hy hzy using hpt
  have hoff : ∀ (u : stdSimplex ℝ (Fin 4)) (v : Fin 4 → ℝ), v ∈ cutBody (positionCuts r.pos) →
      placeMap V w (u : Fin 4 → ℝ) = placeMap V r.tet v →
        u ∉ flatBand x w {s | |s| < 1 / 4} := fun u v hv he =>
    h.notMem_flatBand_of_mem_cell (y := ⟨v, mem_stdSimplex_of_mem_cutBody hv⟩) hv he.symm
  obtain ⟨q, hq⟩ := exists_position (hoff (y c₀) (z c₀) (hz c₀ hc₀)
    ((hy c₀ hc₀).trans (hzy c₀ hc₀).symm))
  refine ⟨q, fun c hc => ⟨(y c : Fin 4 → ℝ), ?_, hy c hc⟩⟩
  have hmem := mem_cutBody_of_segment (y := y c₀) (z := y c) hq fun u s hs hu => ?_
  · exact ⟨hmem.1, hmem.2⟩
  refine hoff u ((1 - s) • z c₀ + s • z c) ?_ ?_
  · refine ⟨sumOne_line_mem _ (hz c₀ hc₀).1 _ (hz c hc).1 s, fun i => ?_⟩
    rw [isAffineForm_cutForm]
    exact add_nonneg (mul_nonneg (by linarith [hs.2]) ((hz c₀ hc₀).2 i))
      (mul_nonneg hs.1 ((hz c hc).2 i))
  · rw [hu, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hy c₀ hc₀, hy c hc,
      hzy c₀ hc₀, hzy c hc]

end LowDimensionalTopology.Tower
