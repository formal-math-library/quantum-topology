/-
Where the cells of a purged complex come from.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PieceGrowth.Counts
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PieceGrowth.PlatedCells
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.PlateGroups

/-!
# The cells of a purged complex

Each cell of a purged complex is a kept cell outside the product part, or a plate.  A kept cell
gains no weight, no bridge and no glued dart: ungluing turns glued darts into lakes and truncation
trades a bridge dart for three darts.  A plate belongs to one record; its weight is at most twelve
times its receivers and one more, and below twenty-four with one receiver.

## Main results

* `PatternedComplex.PlateData.IsPlateOf.exists_block_sides`: the sides round a plate are those of
  one listed plate.
* `PatternedComplex.IsPurgedBy.exists_pieceOrigin`: the cells of a purged complex.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function

open scoped Classical

variable {C C' : PatternedComplex}

/-- The sides round a plate are those of one listed plate in their order. -/
theorem PlateData.IsPlateOf.exists_block_sides {D : C.PlateData} {kept : Finset (Fin C.size)}
    {plates : List (List (Fin C.size) × ℕ)} (h : D.IsPlateOf kept plates) (i : Fin D.sides) :
    ∃ p ∈ plates, ∃ f : Fin (p.1.length + p.2) → Fin D.sides,
      (∀ k, D.side (f k) = p.1[(k : ℕ)]?) ∧
      (∀ k, D.succ (f k) = f ⟨(k.1 + 1) % (p.1.length + p.2), Nat.mod_lt _ k.pos⟩) ∧
      ∀ j, D.succ.SameCycle i j ↔ ∃ k, f k = j := by
  obtain ⟨p, hp, off, m, hm, he, hrow⟩ :=
    exists_block_plateRows plates 0 i (by simp [← h.rows_eq])
  simp only [Nat.zero_add] at hrow
  obtain ⟨f, hside, hnext, hf⟩ := h.exists_sides hrow
  have hfm : f ⟨m, hm⟩ = i := Fin.ext ((hf _).trans he.symm)
  refine ⟨p, hp, f, hside, hnext, fun j => ⟨fun hj => ?_, ?_⟩⟩
  · obtain ⟨n, rfl⟩ := hj.exists_nat_pow_eq
    clear hj
    induction n with
    | zero => exact ⟨_, hfm⟩
    | succ n ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨_, by rw [pow_succ', Perm.mul_apply, ← hk]; exact (hnext k).symm⟩
  · rintro ⟨k, rfl⟩
    have hall : ∀ t, D.succ.SameCycle i
        (f ⟨(m + t) % (p.1.length + p.2), Nat.mod_lt _ k.pos⟩) := by
      intro t
      induction t with
      | zero => simp [Nat.mod_eq_of_lt hm, hfm, Perm.SameCycle.refl]
      | succ t ih =>
        have h' := ih.apply_right
        rw [hnext] at h'
        simpa only [Nat.mod_add_mod, Nat.add_assoc] using h'
    have ht := hall (p.1.length + p.2 - m + k.1)
    have e : (m + (p.1.length + p.2 - m + k.1)) % (p.1.length + p.2) = k.1 := by
      rw [show m + (p.1.length + p.2 - m + k.1) = p.1.length + p.2 + k.1 by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt k.2]
    simpa only [e] using ht

/-- **The weight of a plate**: at most twelve for each side glued and one more, and below
twenty-four with one such side. -/
theorem PlateData.IsPlateOf.weight_plate_le {D : C.PlateData} {kept : Finset (Fin C.size)}
    {plates : List (List (Fin C.size) × ℕ)} (h : D.IsPlateOf kept plates)
    (hl : ∀ p ∈ plates, p.1 ≠ [] ∧ p.2 ≤ 2) (i : Fin D.sides) :
    ∃ p ∈ plates, (∃ k, D.succ.SameCycle i k ∧ D.side k = p.1[0]?) ∧
      weight (C := C.plated D) (D.plateDarts i) ≤ 12 * (p.1.length + 1) ∧
      (p.1.length = 1 → weight (C := C.plated D) (D.plateDarts i) < 24) := by
  obtain ⟨p, hp, f, hside, hnext, hcyc⟩ := h.exists_block_sides i
  obtain ⟨hne, hlak⟩ := hl p hp
  have hpos := List.length_pos_of_ne_nil hne
  refine ⟨p, hp, ⟨f ⟨0, by omega⟩, (hcyc _).2 ⟨_, rfl⟩, hside _⟩, ?_⟩
  let n := p.1.length + p.2
  have hcard : (D.plateDarts i).card ≤ 6 * n := by
    let code : Fin n × (Fin 4 ⊕ Bool) → Fin (C.plated D).size := fun x => match x.2 with
      | .inl j => D.dartNumber (.side (f x.1, j))
      | .inr b => D.dartNumber (.cover (f x.1) b)
    refine (Finset.card_le_card (t := Finset.univ.image code) fun v hv => ?_).trans
      (Finset.card_image_le.trans (by simp [mul_comm]))
    obtain ⟨u, rfl⟩ := D.dartNumber.surjective v
    rcases D.mem_plateDarts_iff.1 hv with ⟨k, j, hk, rfl⟩ | ⟨k, b, hk, rfl⟩ <;>
      obtain ⟨x, rfl⟩ := (hcyc k).1 hk
    · exact Finset.mem_image.2 ⟨(x, .inl j), Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.2 ⟨(x, .inr b), Finset.mem_univ _, rfl⟩
  -- a bridge dart is a vertical between two glued sides
  have hbridge : ∀ v ∈ bridgeDarts (C := C.plated D) (D.plateDarts i),
      ∃ (k : Fin n) (j : Fin 4), v = D.dartNumber (.side (f k, j)) ∧ k.1 < p.1.length ∧
        ((j = 1 ∧ (D.side (D.succ (f k))).isSome = true) ∨
          (j = 3 ∧ (D.side (D.succ.symm (f k))).isSome = true)) := by
    intro v hv
    simp only [bridgeDarts, Finset.mem_filter] at hv
    obtain ⟨hv, hk₁, hk₂⟩ := hv
    obtain ⟨u, rfl⟩ := D.dartNumber.surjective v
    rcases D.mem_plateDarts_iff.1 hv with ⟨k, j, hk, rfl⟩ | ⟨k, b, hk, rfl⟩
    · obtain ⟨x, rfl⟩ := (hcyc k).1 hk
      rw [PlateData.plated_kind_apply] at hk₁
      rw [PlateData.plated_flip_apply, PlateData.plated_kind_apply] at hk₂
      have hx : x.1 < p.1.length := by
        by_contra hx
        simp [plateKind, hside, List.getElem?_eq_none (Nat.le_of_not_lt hx)] at hk₁
      refine ⟨x, j, rfl, hx, ?_⟩
      fin_cases j <;>
        simp [PlateData.plateFlip, PlateData.plateKind, Option.isSome_iff_ne_none] at hk₂ ⊢ <;>
        exact hk₂
    · rw [PlateData.plated_kind_apply] at hk₁
      simp [plateKind] at hk₁
  have hb : (bridgeDarts (C := C.plated D) (D.plateDarts i)).card ≤ 2 * p.1.length := by
    let code : Fin p.1.length × Bool → Fin (C.plated D).size := fun x =>
      D.dartNumber (.side (f ⟨x.1.1, by omega⟩, if x.2 then 1 else 3))
    refine (Finset.card_le_card (t := Finset.univ.image code) fun v hv => ?_).trans
      (Finset.card_image_le.trans (by simp [mul_comm]))
    obtain ⟨k, j, rfl, hk, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := hbridge v hv
    · exact Finset.mem_image.2 ⟨(⟨k.1, hk⟩, true), Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.2 ⟨(⟨k.1, hk⟩, false), Finset.mem_univ _, rfl⟩
  simp only [weight]
  refine ⟨by omega, fun hone => ?_⟩
  by_cases h0 : p.2 = 0
  · omega
  -- a lake follows the only glued side on both hands
  have hnone : bridgeDarts (C := C.plated D) (D.plateDarts i) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun v hv => by
      obtain ⟨k, j, -, hk, h'⟩ := hbridge v hv
      have hk0 : k.1 = 0 := by omega
      rcases h' with ⟨-, hs⟩ | ⟨-, hs⟩
      · rw [hnext, hside, List.getElem?_eq_none (by
          simp only [hk0, zero_add, Nat.mod_eq_of_lt (show 1 < p.1.length + p.2 by omega)]
          omega)] at hs
        simp at hs
      · obtain ⟨x, hx⟩ := (hcyc (D.succ.symm (f k))).1
          (Perm.sameCycle_symm_apply_right.2 ((hcyc _).2 ⟨k, rfl⟩))
        rw [← hx, hside] at hs
        by_cases hx0 : x.1 = 0
        · -- then the side would follow itself
          have he := congrArg D.succ hx
          rw [apply_symm_apply, hnext] at he
          have h₁ := (congrArg D.side he).symm.trans (hside _)
          rw [hside, List.getElem?_eq_none (l := p.1) (i := (x.1 + 1) % (p.1.length + p.2)) (by
            simp only [hx0, zero_add, Nat.mod_eq_of_lt (show 1 < p.1.length + p.2 by omega)]
            omega), List.getElem?_eq_getElem (by omega)] at h₁
          simp at h₁
        · simp [List.getElem?_eq_none (show p.1.length ≤ x.1 by omega)] at hs
  rw [hnone, Finset.card_empty]
  omega

/-- A plate receives the sides of one listed record and weighs at most what that record gives. -/
theorem exists_plateRecord {V : Finset (Fin C.size)} {rs : List C.CapRecord}
    (hrs : C.IsCollapseList V rs) {D : C.PlateData}
    (hplates : D.IsPlateOf (C.keptDarts rs) (C.receivedPlates rs)) (i : Fin D.sides) :
    ∃ r ∈ rs, (∃ k, D.succ.SameCycle i k ∧ D.side k = r.receiver) ∧
      weight (C := C.plated D) (D.plateDarts i) ≤ 12 * (r.out.length + 1) ∧
      (r.out.length = 1 → weight (C := C.plated D) (D.plateDarts i) < 24) := by
  obtain ⟨p, hp, hside, hw⟩ := hplates.weight_plate_le (fun p hp => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
    refine ⟨fun e => ?_, Nat.le_of_lt_succ r.lakes.2⟩
    have := hrs.receiver r hr
    simp [CapRecord.isInto, CapRecord.receiver, List.map_eq_nil_iff.1 e] at this) i
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
  refine ⟨r, hr, ?_, by simpa using hw⟩
  simpa [CapRecord.receiver, List.head?_eq_getElem?, List.getElem?_map] using hside

/-- **The cells of a purged complex**: kept cells outside the product part with no more weight,
bridge darts and glued darts, and plates, one for a record. -/
theorem IsPurgedBy.exists_pieceOrigin {V : Finset (Fin C.size)} {rs : List C.CapRecord}
    (h : C.IsPurgedBy V rs C') :
    ∃ ψ : Fin C'.size → Fin C.size ⊕ C.CapRecord, HasPieceOrigins V rs ψ := by
  obtain ⟨D, hplates, o, ho⟩ := h.exists_platedOrigins
  obtain ⟨-, hrs, -⟩ := h
  have hold := fun x : D.kept => D.exists_isCellMap_old x
  -- the record of a plate
  have hrec := fun i => exists_plateRecord hrs hplates i
  choose rec hrec using hrec
  let name : D.PlateDart → Fin C.size ⊕ C.CapRecord := fun v => match v with
    | .old x => .inl x.1
    | .side (i, _) => .inr (rec i)
    | .cover i _ => .inr (rec i)
  let at' : Fin C'.size → D.PlateDart := fun e => D.dartNumber.symm (o e)
  have hat : ∀ e, D.dartNumber (at' e) = o e := fun e => D.dartNumber.apply_symm_apply _
  have hcell : ∀ e e', (C.plated D).cellSetoid (D.dartNumber (at' e)) (D.dartNumber (at' e')) →
      C'.cellSetoid e e' := fun e e' he => by
    rw [hat, hat] at he
    exact (ho.cell_iff e e').1 he
  -- the plates
  have hplate : ∀ e r, name (at' e) = .inr r → ∃ i, r = rec i ∧
      cellDarts (C := C.plated D) (D.dartNumber (at' e)) = D.plateDarts i ∧
      ((∃ j, at' e = .side (i, j)) ∨ ∃ f, at' e = .cover i f) := fun e r he => by
    rcases hv : at' e with x | ⟨i, j⟩ | ⟨i, f⟩ <;> rw [hv] at he
    · cases he
    all_goals
      refine ⟨i, (Sum.inr.inj he).symm, ?_, by simp⟩
      rw [← D.cellDarts_plate i]
      refine cellDarts_eq_of_cellSetoid (mem_cellDarts.1 ?_)
      rw [← cellDarts_eq_of_mem (d := D.dartNumber (.cover i false)) ?_]
      · exact mem_cellDarts.2 (Setoid.refl' _ _)
    · rw [D.cellDarts_plate, D.mem_plateDarts_iff]
      exact .inl ⟨i, j, Perm.SameCycle.refl _ _, rfl⟩
    · rw [D.cellDarts_plate, D.mem_plateDarts_iff]
      exact .inr ⟨i, f, Perm.SameCycle.refl _ _, rfl⟩
  have hkept : ∀ e u, name (at' e) = .inl u → ∃ hu : u ∈ D.kept, at' e = .old ⟨u, hu⟩ := by
    intro e u he
    rcases hv : at' e with x | ⟨i, j⟩ | ⟨i, f⟩ <;> rw [hv] at he <;> cases he
    exact ⟨x.2, rfl⟩
  refine ⟨fun e => name (at' e), fun e _ u he => ?_, fun e _ r he => ?_,
    fun e hp e' hp' u u' he he' hu => eq_of_mem_cellReps hp hp' ?_,
    fun e hp e' hp' r he he' => eq_of_mem_cellReps hp hp' ?_⟩
  · obtain ⟨hu, hv⟩ := hkept e u he
    obtain ⟨g, hgu, hg⟩ := hold ⟨u, hu⟩
    have c₁ := ho.weight_le e
    have c₂ := ho.card_bridgeDarts_le e
    have c₃ := ho.card_glued_le e
    rw [← hat, hv, ← hgu u hu] at c₁ c₂ c₃
    refine ⟨hplates.kept_eq ▸ hu, fun hprod => ?_, c₁.trans hg.weight_le,
      c₂.trans hg.card_bridgeDarts_le, c₃.trans hg.card_glued_le⟩
    have hnot : D.dartNumber (at' e) ∉ (C.plated D).productDarts
        ((D.verticals V (C.productDarts V)).map D.dartNumber.toEmbedding) := by
      rw [hat e]
      exact ho.not_mem e
    rw [hv] at hnot
    exact hnot ((D.mem_productDarts_old _).2 hprod)
  · obtain ⟨i, rfl, hi, hv⟩ := hplate e r he
    obtain ⟨hr, ⟨k, hk, hs⟩, hw₁, hw₂⟩ := hrec i
    have c₁ := ho.weight_le e
    rw [← hat, hi] at c₁
    refine ⟨hr, c₁.trans hw₁, fun h1 => c₁.trans_lt (hw₂ h1), ?_⟩
    have hinto := hrs.receiver _ hr
    rcases hx : (rec i).receiver with _ | x
    · simp [CapRecord.isInto, hx] at hinto
    refine ⟨x, rfl, by simpa [CapRecord.isInto, hx] using hinto, fun hprod =>
      ho.not_mem e ?_⟩
    rw [← hat e]
    exact (D.mem_productDarts_side _ i hv).2 ⟨k, hk, x, hs.trans hx, hprod⟩
  · obtain ⟨hu₁, hv⟩ := hkept e u he
    obtain ⟨hu₂, hv'⟩ := hkept e' u' he'
    refine hcell e e' ?_
    obtain ⟨g, hgu, hg⟩ := hold ⟨u, hu₁⟩
    have hm := Finset.mem_image_of_mem g (mem_cellDarts.2 hu)
    rw [← hg.cellDarts_eq, hgu u hu₁, hgu u' hu₂] at hm
    rw [hv, hv']
    exact mem_cellDarts.1 hm
  · obtain ⟨i, rfl, hi, -⟩ := hplate e r he
    obtain ⟨i', hi₂, hi', -⟩ := hplate e' _ he'
    obtain ⟨hr, ⟨k, hk, hs⟩, -⟩ := hrec i
    obtain ⟨-, ⟨k', hk', hs'⟩, -⟩ := hrec i'
    rw [← hi₂] at hs'
    have hinto := hrs.receiver _ hr
    rcases hx : (rec i).receiver with _ | x
    · simp [CapRecord.isInto, hx] at hinto
    rw [hx] at hs hs'
    have hkk : k = k' := congrArg Prod.fst (D.corner_injective (k, 0) (k', 0) x x hs hs' rfl)
    refine hcell e e' (mem_cellDarts.1 ?_)
    rw [hi, ← D.cellDarts_plate i]
    have hii : cellDarts (C := C.plated D) (D.dartNumber (.cover i false)) =
        cellDarts (D.dartNumber (.cover i' false)) := by
      refine cellDarts_eq_of_cellSetoid (mem_cellDarts.1 ?_)
      rw [D.cellDarts_plate, D.mem_plateDarts_iff]
      exact .inr ⟨i', false, hk.trans (hkk ▸ hk'.symm), rfl⟩
    rw [hii, D.cellDarts_plate i', ← hi']
    exact mem_cellDarts.2 (Setoid.refl' _ _)

end NormalSurfaces.Knottedness.PatternedComplex
