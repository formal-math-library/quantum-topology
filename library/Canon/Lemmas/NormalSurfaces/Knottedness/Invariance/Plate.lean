/-
Good stages keep their properties when plates take the place of parts.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.CellSurface
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Marks
import Canon.Lemmas.NormalSurfaces.Knottedness.Purge
import Canon.Lemmas.NormalSurfaces.Pattern.Birth

/-!
# Invariants through plating

The plated complex consists of kept cells and of prisms, so its cells are spheres with capped
corners, and no edge has one region on both sides when every plate has two sides at least. The
other properties of a good stage need that the plates fit: round a region that receives a side the
neighbours are lakes at the two ends and continue as the plate does on the two other edges, with
marked seams where the plate turns into a lake.

## Main definitions

* `PlateData.bare`: the plates alone, all their sides lakes.
* `PlateData.IsFitting`: the plates fit into their surroundings.

## Main results

* `PlateData.isSpherical_plated`, `PlateData.isVertexCapped_plated`,
  `PlateData.isBridgeless_plated`.
* `PlateData.IsFitting.hasSteadyBridges_plated`, `PlateData.IsFitting.hasSeparateCaps_plated`,
  `PlateData.marksOnSeams_plated`, `PlateData.IsFitting.hasClosedMarks_plated`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.PlateData

open Equiv StateCircles FlagSurface

variable {C : PatternedComplex} {D : C.PlateData}

/-- The rotation in the plated complex. -/
@[simp]
theorem plated_rot_apply (u : D.PlateDart) :
    (C.plated D).rot (D.dartNumber u) = D.dartNumber (D.plateNext (D.plateFlip u)) :=
  congrArg (fun v => D.dartNumber (D.plateNext (D.plateFlip v))) (D.dartNumber.symm_apply_apply u)

/-- The flip in the plated complex. -/
@[simp]
theorem plated_flip_apply (u : D.PlateDart) :
    (C.plated D).flip (D.dartNumber u) = D.dartNumber (D.plateFlip u) :=
  congrArg (fun v => D.dartNumber (D.plateFlip v)) (D.dartNumber.symm_apply_apply u)

/-- The gluing in the plated complex. -/
@[simp]
theorem plated_glue_apply (u : D.PlateDart) :
    (C.plated D).glue (D.dartNumber u) = D.dartNumber (D.plateGlue u) :=
  congrArg (fun v => D.dartNumber (D.plateGlue v)) (D.dartNumber.symm_apply_apply u)

/-- The kinds in the plated complex by darts. -/
@[simp]
theorem plated_kind_apply (u : D.PlateDart) :
    (C.plated D).kind (D.dartNumber u) = D.plateKind u :=
  congrArg D.plateKind (D.dartNumber.symm_apply_apply u)

/-- The marks in the plated complex by darts. -/
@[simp]
theorem plated_mark_apply (u : D.PlateDart) :
    (C.plated D).mark (D.dartNumber u) = D.plateMark u :=
  congrArg D.plateMark (D.dartNumber.symm_apply_apply u)

/-- The rims in the plated complex. -/
theorem plated_next_apply (u : D.PlateDart) :
    (C.plated D).next (D.dartNumber u) = D.dartNumber (D.plateNext u) := by
  rw [PatternedComplex.next_apply, plated_flip_apply, plated_rot_apply, D.plateFlip_plateFlip]

variable (D)

/-- The plates alone, with all sides lakes and without lines. -/
abbrev bare : C.PlateData where
  kept := ∅
  sides := D.sides
  succ := D.succ
  side _ := none
  line _ := false
  rot_mem d h := absurd h (Finset.notMem_empty d)
  flip_mem d h := absurd h (Finset.notMem_empty d)
  rim _ _ h := by simp at h
  corner_injective _ _ _ _ h := by simp at h
  side_mem _ _ h := by simp at h
  side_glued _ _ h := by simp at h
  glue_mem d h := absurd h (Finset.notMem_empty d)
  glue_side_not_mem _ _ _ h := by simp at h
  mark_side _ _ _ h := by simp at h
  line_spec _ h := by simp at h

/-- The plates alone have no old darts. -/
theorem not_mem_bare (d : D.bare.kept) : False :=
  Finset.notMem_empty _ d.2

/-- A value kept by a permutation is constant on its cycles. -/
private theorem eq_of_sameCycle {α β : Type*} [Finite α] {σ : Perm α} {f : α → β}
    (hf : ∀ x, f (σ x) = f x) {x y : α} (h : σ.SameCycle x y) : f x = f y := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Perm.mul_apply, hf, ← ih]

/-- An equivalence that joins each point to its image joins the whole cycle. -/
private theorem sameCycle_le {α : Type*} [Finite α] {σ : Perm α} {r : Setoid α}
    (hr : ∀ x, r x (σ x)) {x y : α} (h : σ.SameCycle x y) : r x y := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact r.refl' x
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact r.trans' ih (hr _)

/-- The corners of the prisms, two for each side. -/
theorem card_corners_bare : Nat.card (Quotient (Perm.SameCycle.setoid (C.plated D.bare).rot)) =
    Nat.card (Fin D.sides × Bool) := by
  let f : D.bare.PlateDart → Fin D.sides × Bool := fun
    | .old d => (D.not_mem_bare d).elim
    | .side (i, j) => (![(D.succ i, false), (i, true), (D.succ.symm i, true), (i, false)] :
        Fin 4 → Fin D.sides × Bool) j
    | .cover i b => (i, b)
  refine (card_quotient_eq_of_maps (t := (⊥ : Setoid (Fin D.sides × Bool)))
    (fun x => f (D.bare.dartNumber.symm x))
    (fun y => D.bare.dartNumber (.cover y.1 y.2)) (fun x y h => ?_) (fun x y h => ?_)
    (fun y => by simp [f]) fun x => ?_).trans (Nat.card_congr
      ⟨Quotient.lift id fun _ _ h => h, Quotient.mk _,
        fun q => Quotient.inductionOn q fun _ => rfl, fun _ => rfl⟩)
  · show f _ = f _
    refine eq_of_sameCycle (σ := (C.plated D.bare).rot)
      (f := fun x => f (D.bare.dartNumber.symm x)) (fun z => ?_) h
    obtain ⟨u, rfl⟩ := D.bare.dartNumber.surjective z
    simp only [plated_rot_apply, Equiv.symm_apply_apply]
    rcases u with d | ⟨i, j⟩ | ⟨i, _ | _⟩
    · exact (D.not_mem_bare d).elim
    · fin_cases j <;> simp [f, plateFlip, plateNext]
    · simp [f, plateFlip, plateNext]
    · simp [f, plateFlip, plateNext]
  · obtain rfl : x = y := h
    exact Perm.SameCycle.refl _ _
  · obtain ⟨u, rfl⟩ := D.bare.dartNumber.surjective x
    simp only [Equiv.symm_apply_apply]
    rcases u with d | ⟨i, j⟩ | ⟨i, b⟩
    · exact (D.not_mem_bare d).elim
    · fin_cases j
      · exact Perm.SameCycle.symm ⟨1, by simp [f, plateFlip, plateNext]⟩
      · exact ⟨1, by simp [f, plateFlip, plateNext]⟩
      · exact Perm.SameCycle.symm ⟨1, by simp [f, plateFlip, plateNext]⟩
      · exact ⟨1, by simp [f, plateFlip, plateNext]; rfl⟩
    · exact Perm.SameCycle.refl _ _

/-- The region of a dart of the plates and of the kept cells, as a value kept along rims. -/
def regionLabel : D.PlateDart →
    Quotient (Perm.SameCycle.setoid C.next) ⊕ Fin D.sides ⊕
      Quotient (Perm.SameCycle.setoid D.succ) × Bool
  | .old d => .inl ⟦d.1⟧
  | .side x => .inr (.inl x.1)
  | .cover i b => .inr (.inr (⟦i⟧, b))

/-- Darts of one region have one label. -/
theorem regionLabel_eq_of_sameRegion {u v : D.PlateDart}
    (h : (C.plated D).SameRegion (D.dartNumber u) (D.dartNumber v)) :
    D.regionLabel u = D.regionLabel v := by
  have := eq_of_sameCycle (σ := (C.plated D).next)
    (f := fun x => D.regionLabel (D.dartNumber.symm x)) (fun z => ?_) h
  · simpa using this
  · obtain ⟨w, rfl⟩ := D.dartNumber.surjective z
    simp only [plated_next_apply, Equiv.symm_apply_apply]
    rcases w with d | ⟨i, j⟩ | ⟨i, _ | _⟩
    · exact congrArg Sum.inl (Quotient.sound
        (Perm.SameCycle.symm ⟨1, by simp⟩))
    · rfl
    · exact congrArg (fun q => Sum.inr (Sum.inr (q, false)))
        (Quotient.sound (Perm.SameCycle.symm ⟨1, by simp⟩))
    · exact congrArg (fun q => Sum.inr (Sum.inr (q, true))) (Quotient.sound ⟨1, by simp⟩)

/-- The regions of the prisms: the sides, and two ends for each cycle of sides. -/
theorem card_regions_bare : Nat.card (Quotient (Perm.SameCycle.setoid (C.plated D.bare).next)) =
    Nat.card (Fin D.sides ⊕ Quotient (Perm.SameCycle.setoid D.succ) × Bool) := by
  let f : D.bare.PlateDart → Fin D.sides ⊕ Quotient (Perm.SameCycle.setoid D.succ) × Bool := fun
    | .old d => (D.not_mem_bare d).elim
    | .side x => .inl x.1
    | .cover i b => .inr (⟦i⟧, b)
  let g : Fin D.sides ⊕ Quotient (Perm.SameCycle.setoid D.succ) × Bool → D.bare.PlateDart :=
    Sum.elim (fun i => .side (i, 0)) fun q => .cover q.1.out q.2
  refine (card_quotient_eq_of_maps (t := (⊥ : Setoid _))
    (fun x => f (D.bare.dartNumber.symm x)) (fun y => D.bare.dartNumber (g y))
    (fun x y h => ?_) (fun x y h => ?_) (fun y => ?_) fun x => ?_).trans (Nat.card_congr
      ⟨Quotient.lift id fun _ _ h => h, Quotient.mk _,
        fun q => Quotient.inductionOn q fun _ => rfl, fun _ => rfl⟩)
  · show f _ = f _
    refine eq_of_sameCycle (σ := (C.plated D.bare).next)
      (f := fun x => f (D.bare.dartNumber.symm x)) (fun z => ?_) h
    obtain ⟨u, rfl⟩ := D.bare.dartNumber.surjective z
    simp only [plated_next_apply, Equiv.symm_apply_apply]
    rcases u with d | ⟨i, j⟩ | ⟨i, _ | _⟩
    · exact (D.not_mem_bare d).elim
    · rfl
    · exact congrArg (fun q => Sum.inr (q, false))
        (Quotient.sound (Perm.SameCycle.symm ⟨1, by simp⟩))
    · exact congrArg (fun q => Sum.inr (q, true)) (Quotient.sound ⟨1, by simp⟩)
  · obtain rfl : x = y := h
    exact Perm.SameCycle.refl _ _
  · show f (D.bare.dartNumber.symm (D.bare.dartNumber (g y))) = y
    rcases y with i | ⟨q, b⟩ <;> simp [f, g]
  · obtain ⟨u, rfl⟩ := D.bare.dartNumber.surjective x
    simp only [Equiv.symm_apply_apply]
    rcases u with d | ⟨i, j⟩ | ⟨i, b⟩
    · exact (D.not_mem_bare d).elim
    · have step : ∀ k : Fin 4, (C.plated D.bare).next.SameCycle
          (D.bare.dartNumber (.side (i, k))) (D.bare.dartNumber (.side (i, k - 1))) := fun k =>
        ⟨1, by rw [zpow_one, plated_next_apply]; rfl⟩
      fin_cases j
      · exact Perm.SameCycle.refl _ _
      · exact ((step 0).trans (step 3)).trans (step 2)
      · exact (step 0).trans (step 3)
      · exact step 0
    · have h : D.succ.SameCycle (⟦i⟧ : Quotient (Perm.SameCycle.setoid D.succ)).out i :=
        Quotient.mk_out (s := Perm.SameCycle.setoid D.succ) i
      refine sameCycle_le (r := (Perm.SameCycle.setoid (C.plated D.bare).next).comap
        fun k => D.bare.dartNumber (.cover k b)) (fun k => ?_) h
      rw [Setoid.comap_rel]
      cases b
      · exact ⟨1, by rw [zpow_one, plated_next_apply]; rfl⟩
      · exact Perm.SameCycle.symm ⟨1, by rw [zpow_one, plated_next_apply]; simp [bare, plateNext]⟩

/-- The prisms are the cycles of sides. -/
theorem card_cells_bare : numCircles (C.plated D.bare).rot (C.plated D.bare).flip =
    Nat.card (Quotient (Perm.SameCycle.setoid D.succ)) := by
  let f : D.bare.PlateDart → Fin D.sides := fun
    | .old d => (D.not_mem_bare d).elim
    | .side x => x.1
    | .cover i _ => i
  set S := (circleSetoid (C.plated D.bare).rot (C.plated D.bare).flip).comap
    (fun u => D.bare.dartNumber u) with hS
  have hflip : ∀ u, S u (D.bare.plateFlip u) := fun u => by
    rw [hS, Setoid.comap_rel, ← plated_flip_apply]
    exact circleSetoid_right _ _ _
  have hnext : ∀ u, S u (D.bare.plateNext u) := fun u => by
    refine Setoid.trans' S (hflip u) ?_
    have := circleSetoid_left (C.plated D.bare).rot (C.plated D.bare).flip
      (D.bare.dartNumber (D.bare.plateFlip u))
    rwa [plated_rot_apply, D.bare.plateFlip_plateFlip] at this
  refine card_quotient_eq_of_maps (fun x => f (D.bare.dartNumber.symm x))
    (fun i => D.bare.dartNumber (.cover i false)) (fun x y h => ?_) (fun i k h => ?_)
    (fun i => by simp [f]) fun x => ?_
  · have hs : ∀ i, D.succ.SameCycle i (D.succ i) := fun i => ⟨1, by simp⟩
    have hp : ∀ i, D.succ.SameCycle i (D.succ.symm i) := fun i =>
      Perm.SameCycle.symm ⟨1, by simp⟩
    refine circleSetoid_le (r := (Perm.SameCycle.setoid D.succ).comap
      fun x => f (D.bare.dartNumber.symm x)) (fun z => ?_) (fun z => ?_) h <;>
      obtain ⟨u, rfl⟩ := D.bare.dartNumber.surjective z <;>
      simp only [Setoid.comap_rel, plated_rot_apply, plated_flip_apply,
        Equiv.symm_apply_apply] <;>
      rcases u with d | ⟨i, j⟩ | ⟨i, _ | _⟩
    all_goals first
      | exact (D.not_mem_bare d).elim
      | skip
    all_goals first
      | (fin_cases j <;> first
        | exact Perm.SameCycle.refl _ _
        | exact hs _
        | exact hp _)
      | exact Perm.SameCycle.refl _ _
  · exact sameCycle_le (r := S.comap fun k => (.cover k false : D.bare.PlateDart))
      (fun k => hnext (.cover k false)) h
  · obtain ⟨u, rfl⟩ := D.bare.dartNumber.surjective x
    simp only [Equiv.symm_apply_apply]
    change S (.cover (f u) false) u
    rcases u with d | ⟨i, j⟩ | ⟨i, b⟩
    · exact (D.not_mem_bare d).elim
    · have h0 : S (.cover i false) (.side (i, 0)) := hflip (.cover i false)
      fin_cases j
      · exact h0
      · exact Setoid.trans' S (Setoid.trans' S (Setoid.trans' S h0 (hnext _)) (hnext _)) (hnext _)
      · exact Setoid.trans' S (Setoid.trans' S h0 (hnext _)) (hnext _)
      · exact Setoid.trans' S h0 (hnext _)
    · cases b
      · exact Setoid.refl' S _
      · exact Setoid.trans' S (Setoid.trans' S (Setoid.trans' S (hflip (.cover i false))
          (hnext _)) (hnext _)) (hflip _)

/-- The edges of the prisms, three for each side. -/
theorem card_edges_bare : numCircles (C.plated D.bare).flip (C.plated D.bare).flip =
    Nat.card (Fin D.sides × Fin 3) := by
  let f : D.bare.PlateDart → Fin D.sides × Fin 3 := fun
    | .old d => (D.not_mem_bare d).elim
    | .side (i, j) => (![(i, 0), (i, 1), (i, 2), (D.succ.symm i, 1)] :
        Fin 4 → Fin D.sides × Fin 3) j
    | .cover i b => (i, if b then 2 else 0)
  refine (card_quotient_eq_of_maps (t := (⊥ : Setoid (Fin D.sides × Fin 3)))
    (fun x => f (D.bare.dartNumber.symm x))
    (fun y => D.bare.dartNumber (.side (y.1, y.2.castSucc))) (fun x y h => ?_) (fun x y h => ?_)
    (fun y => ?_) fun x => ?_).trans (Nat.card_congr
      ⟨Quotient.lift id fun _ _ h => h, Quotient.mk _,
        fun q => Quotient.inductionOn q fun _ => rfl, fun _ => rfl⟩)
  · refine circleSetoid_le (r := Setoid.ker fun x => f (D.bare.dartNumber.symm x)) (fun z => ?_)
      (fun z => ?_) h <;>
    · obtain ⟨u, rfl⟩ := D.bare.dartNumber.surjective z
      change f _ = f _
      simp only [plated_flip_apply, Equiv.symm_apply_apply]
      rcases u with d | ⟨i, j⟩ | ⟨i, _ | _⟩
      · exact (D.not_mem_bare d).elim
      · fin_cases j <;> simp [f, plateFlip]
      · simp [f, plateFlip]
      · simp [f, plateFlip]
  · obtain rfl : x = y := h
    exact Setoid.refl' _ _
  · obtain ⟨i, k⟩ := y
    show f (D.bare.dartNumber.symm (D.bare.dartNumber _)) = (i, k)
    rw [Equiv.symm_apply_apply]
    fin_cases k <;> rfl
  · obtain ⟨u, rfl⟩ := D.bare.dartNumber.surjective x
    simp only [Equiv.symm_apply_apply]
    have hflip : ∀ u, circleSetoid (C.plated D.bare).flip (C.plated D.bare).flip
        (D.bare.dartNumber u) (D.bare.dartNumber (D.bare.plateFlip u)) := fun u => by
      rw [← plated_flip_apply]
      exact circleSetoid_left _ _ _
    rcases u with d | ⟨i, j⟩ | ⟨i, _ | _⟩
    · exact (D.not_mem_bare d).elim
    · fin_cases j
      · exact Setoid.refl' _ _
      · exact Setoid.refl' _ _
      · exact Setoid.refl' _ _
      · exact Setoid.symm' _ (hflip (.side (i, 3)))
    · exact hflip (.side (i, 0))
    · exact hflip (.side (i, 2))

/-- The prisms are bounded by spheres. -/
theorem isSpherical_bare : (C.plated D.bare).IsSpherical := by
  unfold IsSpherical
  rw [D.card_corners_bare, D.card_regions_bare, D.card_cells_bare, D.card_edges_bare]
  simp only [Nat.card_prod, Nat.card_sum, Nat.card_fin,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  push_cast
  ring

/-- The flags at old darts of the plated complex. -/
private def oldFlags : Set (Fin (C.plated D).size × Bool) :=
  {φ | ∃ d, D.dartNumber.symm φ.1 = .old d}

variable {D}

/-- A flag of the plated complex is at the number of a dart. -/
private theorem exists_eq_dartNumber (φ : Fin (C.plated D).size × Bool) :
    ∃ u b, φ = (D.dartNumber u, b) :=
  ⟨D.dartNumber.symm φ.1, φ.2, by simp⟩

/-- The dart before along a rim of the plated complex. -/
private theorem next_symm_plated {u v : D.PlateDart} (h : D.plateNext v = u) :
    (C.plated D).next.symm (D.dartNumber u) = D.dartNumber v := by
  rw [Equiv.symm_apply_eq, plated_next_apply, h]

/-- Away from the old darts the plated complex is that of the plates alone. -/
private theorem defect_bare_eq (D : C.PlateData)
    (p₀ : ∀ φ, (C.plated D).cellEnd φ ∈ D.oldFlags ↔ φ ∈ D.oldFlags)
    (p₁ : ∀ φ, (C.plated D).cellCorner φ ∈ D.oldFlags ↔ φ ∈ D.oldFlags)
    (p₂ : ∀ φ, (C.plated D).cellMate φ ∈ D.oldFlags ↔ φ ∈ D.oldFlags) :
    FlagMove.defect (C.plated D.bare).cellEnd (C.plated D.bare).cellCorner
      (C.plated D.bare).cellMate = FlagMove.defect
      ((C.plated D).cellEnd.subtypePerm (FlagMove.apply_mem_compl_iff p₀))
      ((C.plated D).cellCorner.subtypePerm (FlagMove.apply_mem_compl_iff p₁))
      ((C.plated D).cellMate.subtypePerm (FlagMove.apply_mem_compl_iff p₂)) := by
  let lift : D.bare.PlateDart → D.PlateDart := fun
    | .old d => (D.not_mem_bare d).elim
    | .side x => .side x
    | .cover i b => .cover i b
  have hlift : ∀ u b, (D.dartNumber (lift u), b) ∉ oldFlags D := fun u b => by
    rcases u with d | x | ⟨i, c⟩
    · exact (D.not_mem_bare d).elim
    · simp [oldFlags, lift]
    · simp [oldFlags, lift]
  let e : Fin (C.plated D.bare).size × Bool → ((oldFlags D)ᶜ : Set _) := fun φ =>
    ⟨(D.dartNumber (lift (D.bare.dartNumber.symm φ.1)), φ.2), hlift _ _⟩
  have hflip : ∀ u, D.plateFlip (lift u) = lift (D.bare.plateFlip u) := by
    rintro (d | ⟨i, j⟩ | ⟨i, _ | _⟩)
    · exact (D.not_mem_bare d).elim
    · fin_cases j <;> rfl
    · rfl
    · rfl
  have hnext : ∀ u, D.plateNext (lift u) = lift (D.bare.plateNext u) := by
    rintro (d | ⟨i, j⟩ | ⟨i, _ | _⟩)
    · exact (D.not_mem_bare d).elim
    · rfl
    · rfl
    · rfl
  have he : Function.Bijective e := by
    refine ⟨fun φ ψ h => ?_, fun ψ => ?_⟩
    · simp only [e, Subtype.mk.injEq, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
      refine Prod.ext (D.bare.dartNumber.symm.injective ?_) h.2
      revert h
      rcases D.bare.dartNumber.symm φ.1 with d | x | ⟨i, b⟩ <;>
        rcases D.bare.dartNumber.symm ψ.1 with d' | y | ⟨k, c⟩
      all_goals first
        | exact (D.not_mem_bare d).elim
        | exact (D.not_mem_bare d').elim
        | simp +contextual [lift]
    · obtain ⟨φ, hφ⟩ := ψ
      obtain ⟨u, b, rfl⟩ := exists_eq_dartNumber φ
      rcases u with d | x | ⟨i, c⟩
      · exact absurd ⟨d, Equiv.symm_apply_apply _ _⟩ hφ
      · exact ⟨(D.bare.dartNumber (.side x), b), Subtype.ext (by simp [e, lift])⟩
      · exact ⟨(D.bare.dartNumber (.cover i c), b), Subtype.ext (by simp [e, lift])⟩
  refine FlagMove.defect_congr (Equiv.ofBijective e he) (fun _ => rfl) ?_ ?_ <;>
    rintro ⟨x, b⟩ <;> obtain ⟨u, rfl⟩ := D.bare.dartNumber.surjective x <;>
    refine Subtype.ext ?_
  · cases b
    · obtain ⟨v, hv⟩ := D.bare.dartNumber.surjective
        ((C.plated D.bare).next.symm (D.bare.dartNumber u))
      have h := (C.plated D.bare).next.apply_symm_apply (D.bare.dartNumber u)
      rw [← hv, plated_next_apply] at h
      refine Prod.ext ?_ rfl
      simp only [e, Equiv.ofBijective_apply, cellCorner_false, Perm.subtypePerm_apply, ← hv,
        Equiv.symm_apply_apply]
      exact (next_symm_plated
        ((hnext v).trans (congrArg lift (D.bare.dartNumber.injective h)))).symm
    · refine Prod.ext ?_ rfl
      simp only [e, Equiv.ofBijective_apply, cellCorner_true, Perm.subtypePerm_apply,
        plated_next_apply, Equiv.symm_apply_apply, hnext]
  · refine Prod.ext ?_ rfl
    simp [e, hflip]

/-- **The cells of the plated complex are bounded by spheres.** -/
theorem isSpherical_plated (hC : C.IsSpherical) : (C.plated D).IsSpherical := by
  have hiff : ∀ X : PatternedComplex, X.IsSpherical ↔
      FlagMove.defect X.cellEnd X.cellCorner X.cellMate = 0 := fun X => by
    simp only [IsSpherical, FlagMove.defect, card_flagSetoid_cell, eulerChar, numCircles_corner,
      numCircles_edge, numCircles_region]
    omega
  rw [hiff] at hC ⊢
  have hC0 := D.isSpherical_bare
  rw [hiff] at hC0
  let K : Set (Fin C.size × Bool) := {φ | φ.1 ∈ D.kept}
  have hsymm : ∀ d, C.next.symm d ∈ D.kept ↔ d ∈ D.kept := fun d => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simpa [-PatternedComplex.next_apply] using D.next_mem h
    · rw [show C.next.symm d = C.flip (C.rot (C.rot d)) from
        C.next.symm_apply_eq.2 (next_flip_rot_rot d).symm]
      exact D.flip_mem _ (D.rot_mem _ (D.rot_mem _ h))
  have k₀ : ∀ φ, C.cellEnd φ ∈ K ↔ φ ∈ K := fun _ => Iff.rfl
  have k₁ : ∀ φ, C.cellCorner φ ∈ K ↔ φ ∈ K := by
    rintro ⟨d, _ | _⟩
    · exact hsymm d
    · simpa [K, -PatternedComplex.next_apply] using (hsymm (C.next d)).symm
  have k₂ : ∀ φ, C.cellMate φ ∈ K ↔ φ ∈ K := fun φ =>
    ⟨fun h => by simpa [K, C.flip_flip] using D.flip_mem _ h, fun h => D.flip_mem _ h⟩
  let K' : Set (Fin (C.plated D).size × Bool) := {φ | ∃ d, D.dartNumber.symm φ.1 = .old d}
  have cases' : ∀ φ : Fin (C.plated D).size × Bool, ∃ u b, φ = (D.dartNumber u, b) := fun φ =>
    ⟨D.dartNumber.symm φ.1, φ.2, by simp⟩
  have hnextSymm : ∀ u v, D.plateNext v = u →
      (C.plated D).next.symm (D.dartNumber u) = D.dartNumber v := fun u v h => by
    rw [Equiv.symm_apply_eq, plated_next_apply, h]
  have p₀ : ∀ φ, (C.plated D).cellEnd φ ∈ K' ↔ φ ∈ K' := fun _ => Iff.rfl
  have p₁ : ∀ φ, (C.plated D).cellCorner φ ∈ K' ↔ φ ∈ K' := by
    have h : ∀ u, (∃ d, D.plateNext u = .old d) ↔ ∃ d, u = .old d := by
      rintro (d | ⟨i, j⟩ | ⟨i, _ | _⟩) <;> simp [plateNext]
    intro φ
    obtain ⟨u, _ | _, rfl⟩ := cases' φ
    · obtain ⟨v, hv⟩ := D.dartNumber.surjective ((C.plated D).next.symm (D.dartNumber u))
      have e := (C.plated D).next.apply_symm_apply (D.dartNumber u)
      rw [← hv, plated_next_apply] at e
      simp only [K', Set.mem_ofPred_eq, cellCorner_false, ← hv, Equiv.symm_apply_apply]
      rw [← h v, D.dartNumber.injective e]
    · simpa [K', plated_next_apply, -PatternedComplex.next_apply] using h u
  have p₂ : ∀ φ, (C.plated D).cellMate φ ∈ K' ↔ φ ∈ K' := by
    intro φ
    obtain ⟨u, b, rfl⟩ := cases' φ
    simp only [K', Set.mem_ofPred_eq, cellMate_apply, plated_flip_apply, Equiv.symm_apply_apply]
    rcases u with d | ⟨i, j⟩ | ⟨i, _ | _⟩
    · simp [plateFlip]
    · fin_cases j <;> simp [plateFlip]
    · simp [plateFlip]
    · simp [plateFlip]
  have hold : FlagMove.defect (C.cellEnd.subtypePerm k₀) (C.cellCorner.subtypePerm k₁)
      (C.cellMate.subtypePerm k₂) = FlagMove.defect ((C.plated D).cellEnd.subtypePerm p₀)
      ((C.plated D).cellCorner.subtypePerm p₁) ((C.plated D).cellMate.subtypePerm p₂) := by
    let e : K → K' := fun φ => ⟨(D.dartNumber (.old ⟨φ.1.1, φ.2⟩), φ.1.2),
      ⟨⟨φ.1.1, φ.2⟩, Equiv.symm_apply_apply _ _⟩⟩
    have he : Function.Bijective e := by
      refine ⟨fun φ ψ h => ?_, fun ψ => ?_⟩
      · simp only [e, Subtype.mk.injEq, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq,
          PlateDart.old.injEq] at h
        exact Subtype.ext (Prod.ext h.1 h.2)
      · obtain ⟨⟨x, b⟩, d, hd⟩ := ψ
        refine ⟨⟨(d.1, b), d.2⟩, Subtype.ext (Prod.ext ?_ rfl)⟩
        exact (D.dartNumber.symm_apply_eq.1 hd).symm
    refine FlagMove.defect_congr (Equiv.ofBijective e he) (fun _ => rfl) ?_ ?_
    · rintro ⟨⟨d, _ | _⟩, hd⟩ <;> refine Subtype.ext ?_
      · refine Prod.ext (hnextSymm _ _ ?_).symm rfl
        simp [plateNext, -PatternedComplex.next_apply]
      · exact Prod.ext (plated_next_apply (PlateDart.old ⟨d, hd⟩)).symm rfl
    · rintro ⟨⟨d, b⟩, hd⟩
      exact Subtype.ext (Prod.ext (plated_flip_apply (PlateDart.old ⟨d, hd⟩)).symm rfl)
  have hnew : FlagMove.defect (C.plated D.bare).cellEnd (C.plated D.bare).cellCorner
      (C.plated D.bare).cellMate = FlagMove.defect
      ((C.plated D).cellEnd.subtypePerm (FlagMove.apply_mem_compl_iff p₀))
      ((C.plated D).cellCorner.subtypePerm (FlagMove.apply_mem_compl_iff p₁))
      ((C.plated D).cellMate.subtypePerm (FlagMove.apply_mem_compl_iff p₂)) :=
    D.defect_bare_eq p₀ p₁ p₂
  have h₁ := FlagMove.defect_eq_add k₀ k₁ k₂
  have h₂ := FlagMove.defect_eq_add p₀ p₁ p₂
  have h₃ := FlagMove.defect_nonneg
    (FlagMove.isFlagSurface_subtypePerm C.isFlagSurface_cell k₀ k₁ k₂)
  have h₄ := FlagMove.defect_nonneg (FlagMove.isFlagSurface_subtypePerm C.isFlagSurface_cell
    (FlagMove.apply_mem_compl_iff k₀) (FlagMove.apply_mem_compl_iff k₁)
    (FlagMove.apply_mem_compl_iff k₂))
  omega

/-- **Every corner of a plate is on an end.** -/
theorem isVertexCapped_plated (hC : C.IsVertexCapped) : (C.plated D).IsVertexCapped := by
  intro z
  obtain ⟨u, rfl⟩ := D.dartNumber.surjective z
  simp only [plated_rot_apply, plated_kind_apply]
  rcases u with ⟨d, hd⟩ | ⟨i, j⟩ | ⟨i, _ | _⟩
  · simpa [plateFlip, plateNext, plateKind, C.flip_flip] using hC d
  · fin_cases j <;> simp [plateFlip, plateNext, plateKind]
  · simp [plateFlip, plateNext, plateKind]
  · simp [plateFlip, plateNext, plateKind]

/-- No edge has one region on both sides when no side follows itself. -/
theorem isBridgeless_plated (hC : C.IsBridgeless) (hsucc : ∀ i, D.succ i ≠ i) :
    (C.plated D).IsBridgeless := by
  intro z
  obtain ⟨u, rfl⟩ := D.dartNumber.surjective z
  rw [plated_flip_apply]
  intro h
  have e := regionLabel_eq_of_sameRegion D h
  rcases u with ⟨d, hd⟩ | ⟨i, j⟩ | ⟨i, _ | _⟩
  · exact hC d (Quotient.exact (Sum.inl.inj e))
  · fin_cases j <;> simp [regionLabel, plateFlip] at e
    · exact hsucc i e.symm
    · exact hsucc (D.succ.symm i) (by rw [Equiv.apply_symm_apply]; exact e)
  · simp [regionLabel, plateFlip] at e
  · simp [regionLabel, plateFlip] at e

variable (D)

/-- The plates fit into their surroundings: round a region that receives a side the two edges at
the ends of the plate lead to lakes, each other edge to a glued region or to a lake as the plate
goes on there, and where it goes on as a lake the seams at both ends of that edge are marked. -/
structure IsFitting : Prop where
  /-- Beyond the ends are lakes. -/
  kind_end : ∀ i d, D.side i = some d →
    C.kind (C.flip d) = .lake ∧ C.kind (C.flip (C.next (C.next d))) = .lake
  /-- Beyond the edge to the next glued side is a glued region. -/
  kind_succ : ∀ i d, D.side i = some d → D.side (D.succ i) ≠ none →
    C.kind (C.flip (C.next d)) = .glued
  /-- Beyond the edge to the glued side before is a glued region. -/
  kind_pred : ∀ i d, D.side i = some d → D.side (D.succ.symm i) ≠ none →
    C.kind (C.flip (C.next (C.next (C.next d)))) = .glued
  /-- Beyond the edge to a next side in a lake is a lake, with marked seams at both ends. -/
  succ_lake : ∀ i d, D.side i = some d → D.side (D.succ i) = none →
    C.kind (C.flip (C.next d)) = .lake ∧ C.mark (C.rot (C.next d)) = true ∧
      C.mark (C.rot (C.next (C.next d))) = true
  /-- Beyond the edge to a side in a lake before is a lake, with marked seams at both ends. -/
  pred_lake : ∀ i d, D.side i = some d → D.side (D.succ.symm i) = none →
    C.kind (C.flip (C.next (C.next (C.next d)))) = .lake ∧
      C.mark (C.rot (C.next (C.next (C.next d)))) = true ∧ C.mark (C.rot d) = true

variable {D}

/-- The kinds beyond the edges of a receiving region are those beyond the side. -/
theorem IsFitting.kind_flip_corner (hD : D.IsFitting) {y : Fin D.sides × Fin 4} {c : Fin C.size}
    (h : D.IsCorner y c) : C.kind (C.flip c) = D.plateKind (D.plateFlip (.side y)) := by
  obtain ⟨i, j⟩ := y
  obtain ⟨d, hd, rfl⟩ := h
  fin_cases j
  · simpa [plateFlip, plateKind] using (hD.kind_end i d hd).1
  · simp only [plateFlip, plateKind]
    show C.kind (C.flip (C.next d)) = if (D.side (D.succ i)).isSome then .glued else .lake
    cases e : D.side (D.succ i) with
    | none => simpa using (hD.succ_lake i d hd e).1
    | some a => simpa using hD.kind_succ i d hd (by simp [e])
  · simpa [plateFlip, plateKind] using (hD.kind_end i d hd).2
  · simp only [plateFlip, plateKind]
    show C.kind (C.flip (C.next (C.next (C.next d)))) =
      if (D.side (D.succ.symm i)).isSome then .glued else .lake
    cases e : D.side (D.succ.symm i) with
    | none => simpa using (hD.pred_lake i d hd e).1
    | some a => simpa using hD.kind_pred i d hd (by simp [e])

/-- **Bridges stay steady.** -/
theorem IsFitting.hasSteadyBridges_plated (hD : D.IsFitting) (hC : C.HasSteadyBridges) :
    (C.plated D).HasSteadyBridges := by
  intro z hz
  obtain ⟨u, rfl⟩ := D.dartNumber.surjective z
  simp only [plated_glue_apply, plated_flip_apply, plated_kind_apply] at hz ⊢
  rcases u with ⟨d, hd⟩ | y | ⟨i, b⟩
  · by_cases h : ∃ y, D.IsCorner y d
    · obtain ⟨y, hy⟩ := h
      rw [D.plateGlue_corner hy, ← hD.kind_flip_corner hy]
      rfl
    · rw [D.plateGlue_old hd h]
      exact hC d hz
  · rcases D.exists_isCorner_or_none y with ⟨c, hc⟩ | hn
    · rw [D.plateGlue_side hc, ← hD.kind_flip_corner hc]
      rfl
    · simp [plateKind, hn] at hz
  · cases hz

/-- No lake of the plated complex meets a cap inside a cell. -/
theorem kind_flip_ne_cap_plated (h : ∀ d, C.kind d = .lake → C.kind (C.flip d) ≠ .cap)
    (z : Fin (C.plated D).size) (hz : (C.plated D).kind z = .lake) :
    (C.plated D).kind ((C.plated D).flip z) ≠ .cap := by
  obtain ⟨u, rfl⟩ := D.dartNumber.surjective z
  simp only [plated_flip_apply, plated_kind_apply] at hz ⊢
  rcases u with ⟨d, hd⟩ | ⟨i, j⟩ | ⟨i, _ | _⟩
  · exact h d hz
  · fin_cases j <;> simp [plateFlip, plateKind] <;> split_ifs <;> simp
  · simp only [plateFlip, plateKind]
    split_ifs <;> simp
  · simp only [plateFlip, plateKind]
    split_ifs <;> simp

/-- **Caps stay separate.** -/
theorem IsFitting.hasSeparateCaps_plated (hD : D.IsFitting) (hs : C.HasSteadyBridges)
    (hC : C.HasSeparateCaps) : (C.plated D).HasSeparateCaps :=
  (hD.hasSteadyBridges_plated hs).hasSeparateCaps
    (kind_flip_ne_cap_plated fun _ => hC.kind_flip_ne_cap)

/-- **Marks stay on seams.** -/
theorem marksOnSeams_plated
    (hC : ∀ d, C.mark d = true → C.kind d = .lake ∧ C.kind (C.flip d) = .lake)
    (z : Fin (C.plated D).size) (hz : (C.plated D).mark z = true) :
    (C.plated D).kind z = .lake ∧ (C.plated D).kind ((C.plated D).flip z) = .lake := by
  obtain ⟨u, rfl⟩ := D.dartNumber.surjective z
  simp only [plated_flip_apply, plated_kind_apply, plated_mark_apply] at hz ⊢
  rcases u with ⟨d, hd⟩ | ⟨i, j⟩ | ⟨i, _ | _⟩
  · exact hC d hz
  · have hl : ∀ k, D.line k = true → D.side k = none ∧ D.side (D.succ k) = none := D.line_spec
    fin_cases j
    · simp_all [plateMark, plateKind, plateFlip]
    · have := hl i (by simpa [plateMark] using hz)
      simp [plateKind, plateFlip, this.1, this.2]
    · simp_all [plateMark, plateKind, plateFlip]
    · have := hl _ (by simpa [plateMark] using hz : D.line (D.succ.symm i) = true)
      rw [Equiv.apply_symm_apply] at this
      simp [plateKind, plateFlip, this.1, this.2]
  · simp_all [plateMark, plateKind, plateFlip]
  · simp_all [plateMark, plateKind, plateFlip]

/-- Where a corner of the plates lies in three lakes the marks there do not end. -/
theorem mark_rot_plated_of_lakes (u : D.PlateDart) (hold : ∀ d, u ≠ .old d)
    (hu : D.plateMark u = true) (hk : D.plateKind (D.plateNext (D.plateFlip
      (D.plateNext (D.plateFlip u)))) = .lake) :
    D.plateMark (D.plateNext (D.plateFlip u)) = true ∨
      D.plateMark (D.plateNext (D.plateFlip (D.plateNext (D.plateFlip u)))) = true := by
  have hl : ∀ k, D.line k = true → D.side k = none ∧ D.side (D.succ k) = none := D.line_spec
  rcases u with d | ⟨i, j⟩ | ⟨i, _ | _⟩
  · exact absurd rfl (hold d)
  · fin_cases j
    · simp_all [plateMark, plateKind, plateFlip, plateNext]
    · have := hl i (by simpa [plateMark] using hu)
      simp [plateMark, plateFlip, plateNext, this.2]
    · simp_all [plateMark, plateKind, plateFlip, plateNext]
    · have := hl _ (by simpa [plateMark] using hu : D.line (D.succ.symm i) = true)
      simp [plateMark, plateFlip, plateNext, this.1]
  · simp_all [plateMark, plateKind, plateFlip, plateNext]
  · simp_all [plateMark, plateKind, plateFlip, plateNext]

/-- Where a plate takes over at a corner with two lakes its seam is marked, as is the old one. -/
theorem IsFitting.mark_corner (hD : D.IsFitting) {i : Fin D.sides} {j : Fin 4} {c : Fin C.size}
    (h : D.IsCorner (i, j) c) (h₁ : C.kind (C.flip c) = .lake)
    (h₂ : C.kind (C.rot (C.rot c)) = .lake) :
    C.mark (C.rot c) = true ∧
      D.plateMark (D.plateNext (D.plateFlip (.side (i, j - 1)))) = true := by
  obtain ⟨d, hd, rfl⟩ := h
  have hrr : ∀ y, C.rot (C.rot (C.next y)) = C.flip y := fun y => by
    rw [PatternedComplex.next_apply, C.rot_rot_rot]
  have hsucc : C.kind (C.flip (C.next d)) = .lake → D.side (D.succ i) = none := fun hk => by
    by_contra he
    rw [hD.kind_succ i d hd he] at hk
    cases hk
  have hpred : C.kind (C.flip (C.next (C.next (C.next d)))) = .lake →
      D.side (D.succ.symm i) = none := fun hk => by
    by_contra he
    rw [hD.kind_pred i d hd he] at hk
    cases hk
  fin_cases j
  · have hk : C.kind (C.flip (C.next (C.next (C.next d)))) = .lake := by
      rw [← hrr, D.rim i d hd]
      exact h₂
    exact ⟨(hD.pred_lake i d hd (hpred hk)).2.2,
      by simp [plateMark, plateFlip, plateNext, hpred hk]⟩
  · exact ⟨(hD.succ_lake i d hd (hsucc h₁)).2.1,
      by simp [plateMark, plateFlip, plateNext, hsucc h₁]⟩
  · have hk : C.kind (C.flip (C.next d)) = .lake := by
      rw [← hrr]
      exact h₂
    exact ⟨(hD.succ_lake i d hd (hsucc hk)).2.2,
      by simp [plateMark, plateFlip, plateNext, hsucc hk]⟩
  · exact ⟨(hD.pred_lake i d hd (hpred h₁)).2.1,
      by simp [plateMark, plateFlip, plateNext, hpred h₁]⟩

/-- **The pattern keeps no loose end.** -/
theorem IsFitting.hasClosedMarks_plated (hD : D.IsFitting) (hs : C.HasSteadyBridges)
    (hm : ∀ d, C.mark d = true → C.kind d = .lake ∧ C.kind (C.flip d) = .lake)
    (hc : C.HasSeparateCaps) (hC : C.HasClosedMarks) : (C.plated D).HasClosedMarks := by
  obtain ⟨hthree, htwo⟩ := (hs.hasClosedMarks_iff hm fun _ => hc.kind_flip_ne_cap).1 hC
  refine ((hD.hasSteadyBridges_plated hs).hasClosedMarks_iff (marksOnSeams_plated hm)
    (kind_flip_ne_cap_plated fun _ => hc.kind_flip_ne_cap)).2 ⟨fun z hz hk => ?_,
    fun z hz h₁ h₂ hmk => ?_⟩
  · obtain ⟨u, rfl⟩ := D.dartNumber.surjective z
    simp only [plated_rot_apply, plated_kind_apply, plated_mark_apply] at hz hk ⊢
    rcases u with ⟨d, hd⟩ | y | ⟨i, b⟩
    · simp only [plateFlip, plateNext, plateKind, plateMark, PatternedComplex.next_apply,
        C.flip_flip] at hz hk ⊢
      exact hthree d hz hk
    · exact mark_rot_plated_of_lakes _ (fun _ => nofun) hz hk
    · exact mark_rot_plated_of_lakes _ (fun _ => nofun) hz hk
  · obtain ⟨u, rfl⟩ := D.dartNumber.surjective z
    simp only [plated_rot_apply, plated_flip_apply, plated_kind_apply, plated_mark_apply,
      plated_glue_apply, plated_next_apply] at hz h₁ h₂ hmk ⊢
    rcases u with ⟨d, hd⟩ | ⟨i, j⟩ | ⟨i, b⟩
    · simp only [plateFlip, plateNext, plateKind, plateMark, PatternedComplex.next_apply,
        C.flip_flip] at hz h₁ h₂ hmk
      by_cases h : ∃ y, D.IsCorner y d
      · obtain ⟨⟨i, j⟩, hy⟩ := h
        rw [D.plateGlue_corner hy]
        exact (hD.mark_corner hy h₁ h₂).2
      · rw [D.plateGlue_old hd h]
        simpa [plateFlip, plateNext, plateMark, C.flip_flip] using htwo d hz h₁ h₂ hmk
    · rcases D.exists_isCorner_or_none (i, j) with ⟨c, hc'⟩ | hn
      · rw [D.plateGlue_side hc']
        simp only [plateNext, plateFlip, plateMark, PatternedComplex.next_apply, C.flip_flip]
        have hnext := hc'.next
        rw [PatternedComplex.next_apply] at hnext
        refine (hD.mark_corner hnext ?_ ?_).1
        · have e := hD.kind_flip_corner hnext
          rw [e]
          revert h₂
          fin_cases j <;> simp [plateFlip, plateNext, plateKind]
        · rw [C.rot_rot_rot, hD.kind_flip_corner hc', h₁]
      · simp [plateKind, hn] at hz
    · cases hz

end NormalSurfaces.Knottedness.PatternedComplex.PlateData
