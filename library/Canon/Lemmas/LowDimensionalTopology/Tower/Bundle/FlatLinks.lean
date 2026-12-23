/-
The cells of the base are known from their middles.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.FlatFaces

/-!
# The cells of the base

The flag across a side has the faces of the flag over it, the ends perhaps exchanged, both corners
alike.  Flags with the same middles have one cell of their base, unless a corner is seen from a
cell that is no room: such a cell has its whole body in no room.

## Main definitions and results

* `LowDimensionalTopology.Tower.RoomFlag.exists_turn`: the flag across turns both ends of a side alike.
* `LowDimensionalTopology.Tower.RoomFlag.cellOf_two_eq`, `cellOf_one_eq`, `cellOf_zero_eq_or_core`: cells
  with common middles.
* `LowDimensionalTopology.Tower.RoomFlag.eq_or_eq_se`: a vertex and a face have two flags at most.
-/

open Set NormalSurface NormalSurfaces NormalSurfaces.Retriangulate TetrahedralGluing

noncomputable section

namespace LowDimensionalTopology.Tower

variable {τ : Type} {x : τ × Fin 10 → ℕ} {N : ℕ} {V : τ → Fin 4 → Fin N}

/-- The position is no room. -/
def IsCore {t : τ} (q : Position x t) : Prop :=
  ∀ k, ¬IsBetween q k

variable (h : IsLabelledNumbers V x)
include h

/-- **A cell with its body in that of a room is the room.** -/
theorem eq_of_corners_mem (r : Room x) {c : Σ t, Position x t}
    (hj : ∃ w : Fin N → ℝ, w ∈ Retriangulate.faceSet positionSides positionPoint
      (fun a : Σ t, Position x t => placeMap V a.1) c ∅)
    (hsub : ∀ w ∈ Retriangulate.faceSet positionSides positionPoint
      (fun a : Σ t, Position x t => placeMap V a.1) c ∅, w ∈ cell positionForm (fun _ => sumOne)
        (fun a : Σ t, Position x t => placeMap V a.1) ⟨r.tet, r.pos⟩) :
    c = ⟨r.tet, r.pos⟩ := by
  classical
  obtain ⟨w, q⟩ := c
  obtain ⟨z, hz⟩ := hj
  have hrange : range (V w) ⊆ range (V r.tet) := by
    rintro _ ⟨b, rfl⟩
    by_contra g
    obtain ⟨j, hj, -⟩ := Finset.mem_image.1 hz
    refine Finset.notMem_empty (Sum.inl b) ((h.isCellFamily.mem_iff_forall_corner
      (p := ⟨w, q⟩) (S := ∅) ⟨j, Finset.empty_subset _⟩).2 fun i hi => ?_)
    obtain ⟨y, -, hy⟩ := hsub _ (Finset.mem_image_of_mem _ hi)
    have e := congrFun hy (V w b)
    simp only at e
    rw [placeMap_apply_of_notMem _ _ fun b' hb' => g ⟨b', hb'⟩,
      placeMap_apply_label h.label_injective] at e
    exact e.symm
  obtain rfl : w = r.tet := h.eq_of_range_eq _ _ (Set.eq_of_subset_of_ncard_le hrange (by
    rw [Set.ncard_range_of_injective (h.label_injective _),
      Set.ncard_range_of_injective (h.label_injective _)]))
  obtain ⟨-, y', hy', hye'⟩ := h.isCellFamily.mem_of_mem_faceSet hz
  obtain ⟨y, hy, hye⟩ := hsub z hz
  obtain rfl : y = y' := placeMap_injective h.label_injective _ (hye.trans hye'.symm)
  exact congrArg (Sigma.mk r.tet) (eq_pos_of_mem h r.between hy hy').symm

namespace RoomFlag

variable {φ ψ : RoomFlag x}

/-- The labels of the edge at a corner are those of any tetrahedron through it. -/
theorem mem_range_of_mid_eq (hm : φ.mid V = ψ.mid V) :
    V φ.room.tet φ.edge.1.1 ∈ range (V ψ.room.tet) ∧
      V φ.room.tet φ.edge.1.2 ∈ range (V ψ.room.tet) := by
  rcases eq_or_swap_of_edgePoint_eq h.label_injective φ.edge.ne ψ.edge.ne
    (gapRatio_mem_Ioo h φ.room.between φ.edge (σ := 1 / 2) (by norm_num)) hm with g | g <;>
    exact ⟨⟨_, g.1.symm⟩, ⟨_, g.2.1.symm⟩⟩

/-- **The flag across turns both ends of its side alike.** -/
theorem exists_turn (hacr : φ.IsAcross ψ V) :
    ∃ ε : Bool, ∀ k : Fin 3, k ≠ 2 → ∀ l,
      ψ.overFace V k l = φ.overFace V k (Bundle.flipLevel ε l) := by
  classical
  obtain ⟨R, hR⟩ := φ.exists_baseFace_eq 1
  obtain ⟨ε, hε⟩ := exists_flip_of_face h φ.room.between φ.room.nonempty ψ.room.between
    ψ.room.nonempty (hR ▸ φ.corners_nonempty 1) fun e he => by
      rw [hR] at he
      simp only [corners, show (1 : Fin 3) ≠ 0 by decide, if_false, if_true, Finset.mem_insert,
        Finset.mem_singleton] at he
      rcases he with rfl | rfl
      exacts [⟨ψ.edge, hacr.2.1.symm⟩, ⟨ψ.otherEdge, hacr.2.2.symm⟩]
  have key : ∀ e ∈ φ.corners 1, ∀ e', fibreMid V φ.room.pos φ.room.typ e =
      fibreMid V ψ.room.pos ψ.room.typ e' → ∀ s, fibreEnd V ψ.room.pos ψ.room.typ (e', s) =
        fibreEnd V φ.room.pos φ.room.typ (e, xor s ε) := by
    intro e he e' hm s
    obtain ⟨e₂, he₂⟩ := hε e (hR ▸ he)
    obtain rfl : e' = e₂ := fibreMid_injective h ψ.room
      (hm.symm.trans (fibreMid_eq_of_fibreEnd_eq h φ.room.between (he₂ false)))
    rw [he₂ (xor s ε), Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  have k₀ := key φ.edge (φ.corners_mono (Fin.zero_le 1) (Finset.mem_singleton_self _)) ψ.edge
    hacr.2.1.symm
  have k₁ := key φ.otherEdge (by simp [corners]) ψ.otherEdge hacr.2.2.symm
  refine ⟨ε, fun k hk l => Finset.ext fun w => ?_⟩
  have hs : ∀ s, s ∈ levelEnds l ↔ xor s ε ∈ levelEnds (Bundle.flipLevel ε l) := fun s => by
    rw [mem_levelEnds_flipLevel, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  simp only [overFace, Finset.mem_image, Finset.mem_product, Prod.exists]
  have hsplit : ∀ {k : Fin 3}, k ≠ 2 → k = 0 ∨ k = 1 := by decide
  constructor
  · rintro ⟨e, s, ⟨he, hsl⟩, rfl⟩
    rcases hsplit hk with rfl | rfl
    · simp only [corners, if_true, Finset.mem_singleton] at he
      exact ⟨φ.edge, _, ⟨by simp [corners], (hs s).1 hsl⟩, by rw [he, k₀]⟩
    · simp only [corners, show (1 : Fin 3) ≠ 0 by decide, if_false, if_true, Finset.mem_insert,
        Finset.mem_singleton] at he
      rcases he with he | he
      exacts [⟨φ.edge, _, ⟨by simp [corners], (hs s).1 hsl⟩, by rw [he, k₀]⟩,
        ⟨φ.otherEdge, _, ⟨by simp [corners], (hs s).1 hsl⟩, by rw [he, k₁]⟩]
  · rintro ⟨e, s, ⟨he, hsl⟩, rfl⟩
    have hsl' : xor s ε ∈ levelEnds l := (mem_levelEnds_flipLevel ε s l).1 hsl
    have hback : xor (xor s ε) ε = s := by rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    rcases hsplit hk with rfl | rfl
    · simp only [corners, if_true, Finset.mem_singleton] at he
      exact ⟨ψ.edge, _, ⟨by simp [corners], hsl'⟩, by rw [k₀, hback, he]⟩
    · simp only [corners, show (1 : Fin 3) ≠ 0 by decide, if_false, if_true, Finset.mem_insert,
        Finset.mem_singleton] at he
      rcases he with he | he
      exacts [⟨ψ.edge, _, ⟨by simp [corners], hsl'⟩, by rw [k₀, hback, he]⟩,
        ⟨ψ.otherEdge, _, ⟨by simp [corners], hsl'⟩, by rw [k₁, hback, he]⟩]

variable (htwo : IsTriangleAtMostTwo V)
include htwo

/-- Flags of one room at one corner have one cell, but perhaps not the side. -/
theorem cellOf_eq_of_edge_eq {r : Room x} {e : CrossingEdge r.typ} {a a' : Fin 4}
    {p₁ : a ≠ e.1.1} {p₂ : a ≠ e.1.2} {q₁ : a' ≠ e.1.1} {q₂ : a' ≠ e.1.2} {k : Fin 3}
    (hk : k ≠ 1) :
    (baseSurface h htwo).cellOf k ⟨r, e, a, p₁, p₂⟩ =
      (baseSurface h htwo).cellOf k ⟨r, e, a', q₁, q₂⟩ := by
  let χ : RoomFlag x := ⟨r, e, a, p₁, p₂⟩
  rcases χ.otherFace_spec.2.2 a' q₁ q₂ with g | g
  · subst g; rfl
  · refine (Bundle.FlagSurface.cellOf_eq_iff _).2 (.rel _ _ (Or.inr (Or.inl ⟨hk, ?_⟩)))
    subst g
    rfl

/-- Flags of one room on one side have one cell, but perhaps not the corner. -/
theorem cellOf_eq_of_face_eq {r : Room x} {e e' : CrossingEdge r.typ} {a : Fin 4}
    {p₁ : a ≠ e.1.1} {p₂ : a ≠ e.1.2} {q₁ : a ≠ e'.1.1} {q₂ : a ≠ e'.1.2} {k : Fin 3}
    (hk : k ≠ 0) :
    (baseSurface h htwo).cellOf k ⟨r, e, a, p₁, p₂⟩ =
      (baseSurface h htwo).cellOf k ⟨r, e', a, q₁, q₂⟩ := by
  let χ : RoomFlag x := ⟨r, e, a, p₁, p₂⟩
  rcases χ.otherEdge_spec.2.2.2 e' q₁ q₂ with g | g
  · subst g; rfl
  · refine (Bundle.FlagSurface.cellOf_eq_iff _).2 (.rel _ _ (Or.inl ⟨hk, ?_⟩))
    subst g
    rfl

/-- Flags of one room have one face. -/
theorem cellOf_two_eq (hr : φ.room = ψ.room) :
    (baseSurface h htwo).cellOf 2 φ = (baseSurface h htwo).cellOf 2 ψ := by
  obtain ⟨r, e, a, p₁, p₂⟩ := φ
  obtain ⟨r', e', a', q₁, q₂⟩ := ψ
  obtain rfl : r = r' := hr
  obtain ⟨e₂, c, d, ⟨c₁, c₂, c₃, c₄⟩, d₁, d₂, d₃, d₄⟩ :=
    (by decide +kernel : ∀ (k : Fin 7) (e e' : CrossingEdge k), ∃ (e₂ : CrossingEdge k)
      (c d : Fin 4), (c ≠ e.1.1 ∧ c ≠ e.1.2 ∧ c ≠ e₂.1.1 ∧ c ≠ e₂.1.2) ∧
        d ≠ e₂.1.1 ∧ d ≠ e₂.1.2 ∧ d ≠ e'.1.1 ∧ d ≠ e'.1.2) r.typ e e'
  calc (baseSurface h htwo).cellOf 2 ⟨r, e, a, p₁, p₂⟩
      = (baseSurface h htwo).cellOf 2 ⟨r, e, c, c₁, c₂⟩ :=
        cellOf_eq_of_edge_eq h htwo (by decide)
    _ = (baseSurface h htwo).cellOf 2 ⟨r, e₂, c, c₃, c₄⟩ :=
        cellOf_eq_of_face_eq h htwo (by decide)
    _ = (baseSurface h htwo).cellOf 2 ⟨r, e₂, d, d₁, d₂⟩ :=
        cellOf_eq_of_edge_eq h htwo (by decide)
    _ = (baseSurface h htwo).cellOf 2 ⟨r, e', d, d₃, d₄⟩ :=
        cellOf_eq_of_face_eq h htwo (by decide)
    _ = (baseSurface h htwo).cellOf 2 ⟨r, e', a', q₁, q₂⟩ :=
        cellOf_eq_of_edge_eq h htwo (by decide)

/-- **Sides with the same middles are one.** -/
theorem cellOf_one_eq (hm : φ.midSet V 1 = ψ.midSet V 1) :
    (baseSurface h htwo).cellOf 1 φ = (baseSurface h htwo).cellOf 1 ψ := by
  obtain ⟨ψ', hψ', hm', ho'⟩ : ∃ ψ' : RoomFlag x,
      (baseSurface h htwo).cellOf 1 ψ' = (baseSurface h htwo).cellOf 1 ψ ∧
        φ.mid V = ψ'.mid V ∧ φ.otherMid V = ψ'.otherMid V := by
    rw [midSet_one, midSet_one, ← Finset.coe_inj, Finset.coe_pair, Finset.coe_pair,
      Set.pair_eq_pair_iff] at hm
    rcases hm with g | g
    · exact ⟨ψ, rfl, g⟩
    · refine ⟨ψ.changeVertex, ((Bundle.FlagSurface.cellOf_eq_iff _).2
        (.rel _ _ (Or.inl ⟨by decide, rfl⟩))).symm, g.1, ?_⟩
      rw [otherMid_changeVertex]
      exact g.2
  rw [← hψ']
  by_cases ht : ψ'.room.tet = φ.room.tet
  · exact congrArg _ (eq_of_mid h (Room.eq_of_fibreMid_eq h ht hm').symm hm' ho')
  · exact (Bundle.FlagSurface.cellOf_eq_iff _).2 (.rel _ _ (Or.inr (Or.inr
      ⟨by decide, (across_eq h htwo ⟨ht, hm'.symm, ho'.symm⟩).symm⟩)))

/-- **A side seen from a cell that is no room is on the boundary.** -/
theorem across_eq_self_of_core (φ : RoomFlag x) {w : τ} {q : Position x w} (hq : IsCore q)
    (hw : ∀ b, b ≠ φ.face → V φ.room.tet b ∈ range (V w)) {s : Bool}
    (hmem : fibreEnd V φ.room.pos φ.room.typ (φ.edge, s) ∈ cell positionForm (fun _ => sumOne)
      (fun a : Σ t, Position x t => placeMap V a.1) ⟨w, q⟩) :
    φ.across V = φ := by
  -- a room with this point is the cell
  have key : ∀ (r : Room x) (c : CrossingEdge r.typ × Bool), r.tet = w →
      fibreEnd V r.pos r.typ c = fibreEnd V φ.room.pos φ.room.typ (φ.edge, s) → False := by
    rintro r c rfl he
    obtain ⟨y, hy, hye⟩ := hmem
    obtain ⟨-, z, hz, hze⟩ := fibreEnd_mem_cell h r c
    obtain rfl : z = y :=
      placeMap_injective h.label_injective _ (hze.trans (he.trans hye.symm))
    obtain rfl : r.pos = q := eq_pos_of_mem h r.between hz hy
    exact hq r.typ r.between
  refine (φ.across_cases V).elim (fun g => False.elim ?_) (fun g => g.1)
  obtain ⟨f, hf⟩ := exists_flip_of_fibreMid_eq h φ.room.between g.2.1.symm
  refine key _ _ (htwo φ.room.tet (φ.across V).room.tet w φ.face g.1
    (fun e => key φ.room (φ.edge, s) e.symm rfl)
    (fun b hb => mem_range_of_isAcross h g hb) hw) (hf s).symm

/-- Along tetrahedra joined at the edge a corner is carried, up to a cell that is no room. -/
theorem exists_flag_or_core_of_path (φ : RoomFlag x) {w : τ}
    (hw : Relation.ReflTransGen (fun w w' => ∃ a i j, i ≠ j ∧ i ≠ a ∧ j ≠ a ∧
      V w i = V φ.room.tet φ.edge.1.1 ∧ V w j = V φ.room.tet φ.edge.1.2 ∧ w ≠ w' ∧
        ∀ d, d ≠ a → V w d ∈ range (V w')) φ.room.tet w) :
    (∃ χ : RoomFlag x, χ.room.tet = w ∧ χ.mid V = φ.mid V ∧
        (baseSurface h htwo).cellOf 0 χ = (baseSurface h htwo).cellOf 0 φ) ∨
      ∃ η : RoomFlag x, (baseSurface h htwo).cellOf 0 η = (baseSurface h htwo).cellOf 0 φ ∧
        η.across V = η ∧ ∃ (w : τ) (q : Position x w), IsCore q ∧ ∀ s,
          fibreEnd V φ.room.pos φ.room.typ (φ.edge, s) ∈ cell positionForm (fun _ => sumOne)
            (fun a : Σ t, Position x t => placeMap V a.1) ⟨w, q⟩ := by
  classical
  set B := baseSurface h htwo
  induction hw with
  | refl => exact Or.inl ⟨φ, rfl, rfl, rfl⟩
  | @tail w w' _ hstep ih =>
    rcases ih with ⟨χ, hχt, hχm, hχc⟩ | hcore
    swap
    · exact Or.inr hcore
    subst hχt
    obtain ⟨a, i, j, -, hia, hja, hi, hj, hne, ha⟩ := hstep
    -- the side of the triangle
    have hinj := h.label_injective χ.room.tet
    have ha' : a ≠ χ.edge.1.1 ∧ a ≠ χ.edge.1.2 := by
      rcases eq_or_swap_of_edgePoint_eq h.label_injective χ.edge.ne φ.edge.ne
        (gapRatio_mem_Ioo h χ.room.between χ.edge (σ := 1 / 2) (by norm_num)) hχm with
        ⟨g₁, g₂, -⟩ | ⟨g₁, g₂, -⟩
      · rw [hinj (g₁.trans hi.symm), hinj (g₂.trans hj.symm)]
        exact ⟨hia.symm, hja.symm⟩
      · rw [hinj (g₁.trans hj.symm), hinj (g₂.trans hi.symm)]
        exact ⟨hja.symm, hia.symm⟩
    let η : RoomFlag x := ⟨χ.room, χ.edge, a, ha'.1, ha'.2⟩
    have hηc : B.cellOf 0 η = B.cellOf 0 φ := by
      rw [← hχc]
      exact cellOf_eq_of_edge_eq h htwo (by decide)
    obtain ⟨q, hq⟩ := exists_cell_across h χ.room (η.corners 1 ×ˢ Finset.univ) (w := w')
      fun c hc => by
        have : ∀ d, a ≠ d → V χ.room.tet d ∈ range (V w') := fun d hd => ha d hd.symm
        have hcor := (Finset.mem_product.1 hc).1
        simp only [corners, show (1 : Fin 3) ≠ 0 by decide, if_false, if_true, Finset.mem_insert,
          Finset.mem_singleton] at hcor
        rcases hcor with g | g <;> rw [g]
        exacts [⟨this _ ha'.1, this _ ha'.2⟩,
          ⟨this _ η.otherEdge_spec.2.1.1, this _ η.otherEdge_spec.2.1.2⟩]
    by_cases hbet : ∃ k, IsBetween q k
    · left
      obtain ⟨k, hk⟩ := hbet
      have hmem : ∀ e ∈ η.corners 1, fibreEnd V χ.room.pos χ.room.typ (e, true) ∈
          cell positionForm (fun _ => sumOne) (fun a : Σ t, Position x t => placeMap V a.1)
            ⟨w', q⟩ := fun e he =>
        hq (e, true) (Finset.mk_mem_product he (Finset.mem_univ _))
      obtain ⟨y, hy, -⟩ := hmem χ.edge (η.corners_mono (Fin.zero_le 1)
        (Finset.mem_singleton_self _))
      let r' : Room x := ⟨w', q, k, hk, ⟨y, hy⟩⟩
      obtain ⟨c₁, -, hc₁⟩ := exists_corner_of_mem h χ.room (χ.edge, true) r'
        (hmem χ.edge (η.corners_mono (Fin.zero_le 1) (Finset.mem_singleton_self _)))
      obtain ⟨c₂, -, hc₂⟩ := exists_corner_of_mem h χ.room (η.otherEdge, true) r'
        (hmem η.otherEdge (by simp [corners]))
      -- the corner of the new tetrahedron off the triangle
      obtain ⟨a', ha''⟩ : ∃ a', V w' a' ∉ range (V χ.room.tet) := by
        by_contra g
        push Not at g
        exact hne (h.eq_of_range_eq _ _ (Set.eq_of_subset_of_ncard_le
          (range_subset_iff.2 g) (by
            rw [Set.ncard_range_of_injective (h.label_injective _),
              Set.ncard_range_of_injective (h.label_injective _)]))).symm
      have hav : ∀ (d : CrossingEdge k) (e : CrossingEdge χ.room.typ),
          fibreMid V q k d = fibreMid V χ.room.pos χ.room.typ e → a' ≠ d.1.1 ∧ a' ≠ d.1.2 := by
        intro d e hde
        rcases eq_or_swap_of_edgePoint_eq h.label_injective d.ne e.ne
          (gapRatio_mem_Ioo h hk d (σ := 1 / 2) (by norm_num)) hde with g | g <;>
          exact ⟨fun e' => ha'' (e' ▸ ⟨_, g.1.symm⟩), fun e' => ha'' (e' ▸ ⟨_, g.2.1.symm⟩)⟩
      let η' : RoomFlag x := ⟨r', c₁.1, a', (hav _ _ hc₁).1, (hav _ _ hc₁).2⟩
      refine ⟨η', rfl, hc₁.trans hχm, ?_⟩
      have hne' : c₂.1 ≠ c₁.1 := fun e => η.otherEdge_spec.1
        (fibreMid_injective h χ.room (hc₂.symm.trans ((congrArg _ e).trans hc₁)))
      have hother : η'.otherEdge = c₂.1 :=
        ((η'.otherEdge_spec.2.2.2 _ (hav _ _ hc₂).1 (hav _ _ hc₂).2).resolve_left hne').symm
      have hacr : η.IsAcross η' V := ⟨hne.symm, hc₁, by
        show fibreMid V q k η'.otherEdge = _
        rw [hother]
        exact hc₂⟩
      rw [← hηc]
      exact ((Bundle.FlagSurface.cellOf_eq_iff _).2 (.rel _ _ (Or.inr (Or.inr
        ⟨by decide, (across_eq h htwo hacr).symm⟩)))).symm
    · right
      refine ⟨η, hηc, across_eq_self_of_core h htwo η (not_exists.1 hbet) ha
        (hq (χ.edge, true) (Finset.mk_mem_product (η.corners_mono (Fin.zero_le 1)
          (Finset.mem_singleton_self _)) (Finset.mem_univ _))), w', q, not_exists.1 hbet,
        fun s => ?_⟩
      obtain ⟨f, hf⟩ := exists_flip_of_fibreMid_eq h φ.room.between hχm.symm
      rw [hf s]
      exact hq _ (Finset.mk_mem_product (η.corners_mono (Fin.zero_le 1)
        (Finset.mem_singleton_self _)) (Finset.mem_univ _))

/-- **Corners with one middle are one, unless a cell that is no room sees them.** -/
theorem cellOf_zero_eq_or_core (hlink : IsEdgeLinked V) (hm : φ.mid V = ψ.mid V) :
    (baseSurface h htwo).cellOf 0 φ = (baseSurface h htwo).cellOf 0 ψ ∨
      ∃ (w : τ) (q : Position x w), IsCore q ∧ ∀ s, fibreEnd V φ.room.pos φ.room.typ (φ.edge, s) ∈
        cell positionForm (fun _ => sumOne) (fun a : Σ t, Position x t => placeMap V a.1)
          ⟨w, q⟩ := by
  -- the labels of the edge
  obtain ⟨⟨b₁, hb₁⟩, b₂, hb₂⟩ := mem_range_of_mid_eq h hm
  refine (exists_flag_or_core_of_path h htwo φ (hlink φ.room.tet ψ.room.tet φ.edge.1.1 φ.edge.1.2
    b₁ b₂ φ.edge.ne hb₁.symm hb₂.symm)).imp ?_ fun ⟨_, _, _, g⟩ => g
  rintro ⟨χ, hχt, hχm, hχc⟩
  rw [← hχc]
  obtain ⟨r, e, a, p₁, p₂⟩ := χ
  obtain ⟨r', e', a', q₁, q₂⟩ := ψ
  obtain rfl : r' = r := Room.eq_of_fibreMid_eq h hχt.symm (hχm.trans hm)
  obtain rfl : e = e' := fibreMid_injective h r' (hχm.trans hm)
  exact cellOf_eq_of_edge_eq h htwo (by decide)

omit htwo in
/-- Flags of one room at one middle are one or lie on the two sides at the corner. -/
theorem eq_or_eq_changeEdge (hr : φ.room = ψ.room) (hm : φ.mid V = ψ.mid V) :
    φ = ψ ∨ ψ = φ.changeEdge := by
  obtain ⟨r, e, a, p₁, p₂⟩ := φ
  obtain ⟨r', e', a', q₁, q₂⟩ := ψ
  obtain rfl : r = r' := hr
  obtain rfl : e = e' := fibreMid_injective h r hm
  rcases (otherFace_spec ⟨r, e, a, p₁, p₂⟩).2.2 a' q₁ q₂ with g | g <;> subst g
  exacts [Or.inl rfl, Or.inr rfl]

/-- **Flags with one vertex and one face of the base are one or partners at the corner.** -/
theorem eq_or_eq_se (h₀ : (baseSurface h htwo).cellOf 0 φ = (baseSurface h htwo).cellOf 0 ψ)
    (h₂ : (baseSurface h htwo).cellOf 2 φ = (baseSurface h htwo).cellOf 2 ψ) :
    φ = ψ ∨ ψ = (baseSurface h htwo).se φ := by
  have inv : ∀ {α : Type} (F : RoomFlag x → α) {R : RoomFlag x → RoomFlag x → Prop},
      (∀ a b, R a b → F a = F b) → ∀ {a b}, Relation.EqvGen R a b → F a = F b := by
    intro α F R hR a b hab
    induction hab with
    | rel a b hab => exact hR a b hab
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  refine eq_or_eq_changeEdge h (inv room ?_ ((Bundle.FlagSurface.cellOf_eq_iff _).1 h₂))
    (inv (fun a => a.mid V) ?_ ((Bundle.FlagSurface.cellOf_eq_iff _).1 h₀))
  · rintro a b (⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨hk, -⟩)
    exacts [rfl, rfl, absurd rfl hk]
  · rintro a b (⟨hk, -⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩)
    exacts [absurd rfl hk, rfl,
      ((a.across_cases V).elim (fun g => g.2.1) fun g => congrArg (fun c => c.mid V) g.1).symm]

end RoomFlag

end LowDimensionalTopology.Tower
