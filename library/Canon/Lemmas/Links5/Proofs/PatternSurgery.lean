/-
Surgery along a disc with its rim on regions in the boundary of a patterned complex.
-/
import Canon.Lemmas.Links5.Proofs.DrawnSurface
import Canon.Lemmas.Links5.Proofs.FlagSurgery
import Canon.Lemmas.NormalSurfaces.Knottedness.CompressedRegions
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Moves.LakeData

/-!
# Surgery along the disc of a pattern

Let the disc of a pattern have its rim on some regions in the boundary of a patterned complex.
Surgery along the disc turns the surface parallel to these regions into the surface parallel to
their pieces and the two copies of the disc.

## Main definitions

* `Links5.pieces`: the pieces of a set of regions in the cut complex.

## Main results

* `Links5.isDiscSurgery_compressedRegions`: the surgery.
-/

open Equiv Set Topology
open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex
open NormalSurfaces.Knottedness.PatternedComplex.Pattern

namespace Links5

variable {C : PatternedComplex} {D : C.Pattern}

variable (D) in
/-- The darts of the pieces of a set of regions in the complex cut along a surface. -/
def IsPieceDart (S : Finset (Fin C.size)) : D.CutDart → Prop
  | .seg x => x.1 ∈ S
  | .along q => q.1 ∈ S
  | .beside _ => False

open Classical in
variable (D) in
/-- The pieces of a set of regions in the complex cut along a surface. -/
noncomputable def pieces (S : Finset (Fin C.size)) : Finset (Fin (C.cut D).size) :=
  Finset.univ.filter fun u => IsPieceDart D S ((cutEquiv D).symm u)

variable {S : Finset (Fin C.size)}

/-- Membership in the pieces. -/
@[simp]
theorem mem_pieces {u : D.CutDart} : cutEquiv D u ∈ pieces D S ↔ IsPieceDart D S u := by
  simp [pieces]

/-- Off the copies of the surface the gluing is that of the cut complex. -/
theorem across_eq {u : D.CutDart} (h : ∀ q, u ≠ .beside q) : across D u = D.cutGlue u := by
  rcases u with x | q | q
  exacts [rfl, rfl, absurd rfl (h q)]

/-- Regions that can be pushed off are seen alike when the surface sees them alike. -/
theorem seesAlike_drawnGlue {L : Finset (Fin (C.cut D).size)} (hL : (C.cut D).IsPushable L)
    (h : ∀ q, cutEquiv D (.beside (D.arc q)) ∈ L ↔ cutEquiv D (.beside q) ∈ L)
    (h' : ∀ q, cutEquiv D (.along (D.arc q)) ∈ L ↔ cutEquiv D (.along q) ∈ L) :
    SeesAlike (drawnGlue D) L := by
  have hglue : ∀ {u : D.CutDart}, (∀ q, u ≠ .beside q) →
      drawnGlue D (cutEquiv D u) = (C.cut D).glue (cutEquiv D u) := fun {u} hu => by
    rw [drawnGlue_cutEquiv, across_eq hu, cut_glue]
  refine ⟨fun d => ?_, fun d hd => ?_, hL.next_mem, fun d => ?_, fun d => ?_⟩ <;>
    obtain ⟨u, rfl⟩ := (cutEquiv D).surjective d <;>
    by_cases hu : ∀ q, u ≠ .beside q
  · rw [drawnGlue_cutEquiv, drawnGlue_cutEquiv, across_across]
  · rw [drawnGlue_cutEquiv, drawnGlue_cutEquiv, across_across]
  · rw [hglue hu] at hd ⊢
    rw [(seesAlike_glue hL).next_inv _ hd, cut_next, hglue (D.sameRegion_origin_cutNext hu).2]
  · push Not at hu
    obtain ⟨q, rfl⟩ := hu
    refine (C.cut D).next.symm_apply_eq.2 ?_
    rw [cut_next, drawnGlue_cutEquiv, drawnGlue_cutEquiv, cut_next]
    show _ = cutEquiv D (D.cutNext (.beside (D.arc (D.arc (D.flipPoint q)))))
    rw [D.arc_arc, cutNext.eq_3, D.flipPoint_flipPoint]
    rfl
  · rw [hglue hu, (seesAlike_glue hL).mem]
  · push Not at hu
    obtain ⟨q, rfl⟩ := hu
    rw [drawnGlue_cutEquiv]
    exact h q
  · rw [hglue hu, hL.flip_glue_mem]
  · push Not at hu
    obtain ⟨q, rfl⟩ := hu
    rw [drawnGlue_cutEquiv, cut_flip, cut_flip]
    exact h' q

/-- The pieces of regions that can be pushed off can be pushed off. -/
theorem isPushable_pieces (hS : C.IsPushable S) : (C.cut D).IsPushable (pieces D S) := by
  refine ⟨fun d => ?_, fun d hd => ?_, fun d hd => ?_, fun d => ?_⟩ <;>
    obtain ⟨u, rfl⟩ := (cutEquiv D).surjective d
  · rw [cut_next, mem_pieces, mem_pieces]
    rcases u with x | q | q
    · by_cases h : x.2.1 < D.count x.1
      · rw [cutNext, dif_pos h]
        rfl
      · rw [cutNext, dif_neg h]
        exact hS.next_mem x.1
    · exact hS.mem_iff_of_sameRegion (D.sameRegion_arc q)
    · exact Iff.rfl
  · rw [mem_pieces] at hd
    rw [cut_kind]
    rcases u with x | q | q
    exacts [hS.not_glued _ hd, hS.not_glued _ hd, hd.elim]
  · rw [cut_kind] at hd
    rw [cut_flip, mem_pieces]
    rcases u with x | q | q
    · exact hS.flip_notMem_of_cap _ hd
    · exact id
    · cases hd
  · rw [cut_glue, cut_flip, cut_flip, mem_pieces, mem_pieces]
    rcases u with x | q | q
    · by_cases h : C.kind x.1 = .glued
      · simp only [cutGlue, if_pos h, cutFlip, IsPieceDart]
        exact hS.flip_glue_mem x.1
      · simp only [cutGlue, if_neg h]
    · by_cases h : C.kind q.1 = .glued
      · simp only [cutGlue, if_pos h, cutFlip, IsPieceDart]
      · simp only [cutGlue, if_neg h]
    · exact Iff.rfl

/-- The pieces of regions in the boundary are seen alike. -/
theorem seesAlike_pieces (hS : C.IsPushable S) : SeesAlike (drawnGlue D) (pieces D S) :=
  seesAlike_drawnGlue (isPushable_pieces hS) (fun q => by rw [mem_pieces, mem_pieces]; rfl)
    fun q => by
      rw [mem_pieces, mem_pieces]
      exact hS.mem_iff_of_sameRegion (D.sameRegion_arc q)

/-- So are they with the copies of the surface. -/
theorem seesAlike_compressedRegions (hS : C.IsPushable S) :
    SeesAlike (drawnGlue D) (D.compressedRegions S) :=
  seesAlike_drawnGlue (isPushable_compressedRegions hS)
    (fun q => by rw [mem_compressedRegions, mem_compressedRegions]; rfl) fun q => by
      rw [mem_compressedRegions, mem_compressedRegions]
      exact hS.mem_iff_of_sameRegion (D.sameRegion_arc q)

/-- The level of a flag in terms of the regions at its end. -/
theorem regionLevel_cutEquiv (L : Finset (Fin (C.cut D).size)) {u v : D.CutDart}
    (h : D.cutNext u = v) :
    (regionLevel L (cutEquiv D u, true) = if cutEquiv D u ∈ L then 3 else
      if cutEquiv D (D.cutFlip u) ∈ L then 2 else
        if cutEquiv D (D.cutFlip v) ∈ L then 1 else 0) ∧
    (regionLevel L (cutEquiv D v, false) = if cutEquiv D v ∈ L then 3 else
      if cutEquiv D (D.cutFlip v) ∈ L then 2 else
        if cutEquiv D (D.cutFlip u) ∈ L then 1 else 0) := by
  have e : (C.cut D).next (cutEquiv D u) = cutEquiv D v := by rw [cut_next, h]
  have e' : (C.cut D).next⁻¹ (cutEquiv D v) = cutEquiv D u := (C.cut D).next.symm_apply_eq.2 e.symm
  constructor
  · simp only [regionLevel, if_true, e, cut_flip]
  · simp only [regionLevel, Bool.false_eq_true, if_false, e', cut_flip]

/-- Regions in the boundary on which a disc ends are straight near it. -/
theorem isStraight_pieces (hS : C.IsPushable S) (hD : ∀ q : Point D.count, C.kind q.1 ≠ .glued →
    q.1 ∈ S) (σ : Point D.count → Bool) : IsStraight D.flipPoint D.gluePoint
      (fun j q c => collarFlag D j q (c ^^ σ q)) (regionLevel (pieces D S)) := by
  have hfix : ∀ q : Point D.count, D.gluePoint q = q ↔ q.1 ∈ S := fun q => by
    refine ⟨fun e => hD q fun hk => (C.glue_ne_iff q.1).2 hk ?_, fun e =>
      D.gluePoint_eq_self fun hk => hS.not_glued _ e hk⟩
    rw [← D.fst_gluePoint, e]
  have harc : ∀ q : Point D.count, (D.arc q).1 ∈ S ↔ q.1 ∈ S := fun q =>
    hS.mem_iff_of_sameRegion (D.sameRegion_arc q)
  have hnext : ∀ q : Point D.count, D.cutNext (.beside (D.flipPoint q)) = .beside (D.arc q) :=
    fun q => by rw [cutNext.eq_3, D.flipPoint_flipPoint]
  have hseg : ∀ q : Point D.count, D.cutNext (.seg (D.gapBefore q)) = .along q := fun q =>
    D.cutNext_seg_eq_along rfl rfl
  have halong : ∀ q : Point D.count, D.cutNext (.along (D.arc q)) = .seg q.place := fun q => by
    rw [cutNext.eq_2, D.arc_arc]
  have key : ∀ j q b, regionLevel (pieces D S) (collarFlag D j q b) =
      if q.1 ∈ S then (if j = 2 then 2 else 3) else if C.flip q.1 ∈ S then (if j = 0 then 2 else 1)
        else 0 := by
    intro j q b
    match j, b with
    | 0, true =>
      refine (regionLevel_cutEquiv _ (hseg q)).1.trans ?_
      simp [IsPieceDart, cutFlip, gapBefore]
    | 0, false =>
      refine (regionLevel_cutEquiv _ (halong q)).2.trans ?_
      simp [IsPieceDart, cutFlip, Point.place]
    | 1, true =>
      refine (regionLevel_cutEquiv _ (hseg q)).2.trans ?_
      simp [IsPieceDart, cutFlip, gapBefore]
    | 1, false =>
      refine (regionLevel_cutEquiv _ (halong q)).1.trans ?_
      simp [IsPieceDart, cutFlip, Point.place, harc]
    | 2, true =>
      refine (regionLevel_cutEquiv _ (cutNext.eq_3 D q)).1.trans ?_
      simp [IsPieceDart, cutFlip, harc]
    | 2, false =>
      refine (regionLevel_cutEquiv _ (hnext q)).2.trans ?_
      simp [IsPieceDart, cutFlip, harc]
  refine ⟨fun j q c h => ?_, fun j q c h h' => ?_, fun j q c h h' => ?_⟩
  · rw [key, if_pos ((hfix q).1 h)]
  · have e := (hfix _).1 h'
    rw [D.fst_flipPoint] at e
    rw [key, if_neg fun e => h ((hfix q).2 e), if_pos e]
  · rw [key, if_neg fun e => h ((hfix q).2 e), if_neg fun e => h' ((hfix _).2 (by
      rwa [D.fst_flipPoint]))]

/-- The copies of the surface and the pieces of a set have the cells of both. -/
theorem regionLevel_compressedRegions {σ : Point D.count → Bool} (hσ : D.IsCoorientation σ)
    (x : Fin (C.cut D).size × Bool) : regionLevel (D.compressedRegions S) x =
      max (regionLevel (pieces D S) x)
        (collarLevel (fun j q c => collarFlag D j q (c ^^ σ q)) x) := by
  have hcollar : ∀ {x} j q b, collarFlag D j q b = x →
      collarLevel (fun j q c => collarFlag D j q (c ^^ σ q)) x = j.1 + 1 := by
    rintro _ j q b rfl
    have := (isCollar_collarFlag hσ).collarLevel_apply j q (b ^^ σ q)
    rwa [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at this
  obtain ⟨d, e⟩ := x
  obtain ⟨u, rfl⟩ := (cutEquiv D).surjective d
  rcases u with x | q | q
  · cases e
    · by_cases hx : 0 < x.2.1
      · obtain ⟨q, rfl⟩ : ∃ q : Point D.count, q.place = x :=
          ⟨⟨x.1, ⟨x.2.1 - 1, by omega⟩⟩, Place.ext_val rfl (Nat.sub_add_cancel hx)⟩
        have h : D.cutNext (.along (D.arc q)) = .seg q.place := by rw [cutNext.eq_2, D.arc_arc]
        rw [(regionLevel_cutEquiv _ h).2, (regionLevel_cutEquiv _ h).2,
          hcollar (x := (cutEquiv D (.seg q.place), false)) 0 q false rfl]
        simp only [mem_compressedRegions, mem_pieces, IsCompressedDart, IsPieceDart, cutFlip]
        split_ifs <;> simp
      · have h : D.cutNext (.seg ⟨C.next⁻¹ x.1, Fin.last _⟩) = .seg x :=
          D.cutNext_seg_eq_seg rfl (C.next.apply_symm_apply x.1).symm (by omega)
        rw [(regionLevel_cutEquiv _ h).2, (regionLevel_cutEquiv _ h).2, collarLevel_eq_zero
          fun j q c e => ?_, max_eq_left (Nat.zero_le _)]
        · simp only [mem_compressedRegions, mem_pieces, IsCompressedDart, IsPieceDart, cutFlip]
        · generalize (c ^^ σ q) = b at e
          match j, b with
          | 0, false =>
            have := CutDart.seg.inj ((cutEquiv D).injective (congrArg Prod.fst e))
            exact hx (this ▸ Nat.succ_pos _)
          | 0, true | 1, true | 1, false | 2, true | 2, false => simp [collarFlag] at e
    · by_cases hx : x.2.1 < D.count x.1
      · have h : D.cutNext (.seg x) = .along ⟨x.1, ⟨x.2.1, hx⟩⟩ := dif_pos hx
        rw [(regionLevel_cutEquiv _ h).1, (regionLevel_cutEquiv _ h).1,
          hcollar (x := (cutEquiv D (.seg x), true)) 0 ⟨x.1, ⟨x.2.1, hx⟩⟩ true rfl]
        simp only [mem_compressedRegions, mem_pieces, IsCompressedDart, IsPieceDart, cutFlip]
        split_ifs <;> simp
      · have h : D.cutNext (.seg x) = .seg ⟨C.next x.1, 0⟩ := dif_neg hx
        rw [(regionLevel_cutEquiv _ h).1, (regionLevel_cutEquiv _ h).1, collarLevel_eq_zero
          fun j q c e => ?_, max_eq_left (Nat.zero_le _)]
        · simp only [mem_compressedRegions, mem_pieces, IsCompressedDart, IsPieceDart, cutFlip]
        · generalize (c ^^ σ q) = b at e
          match j, b with
          | 0, true =>
            have := CutDart.seg.inj ((cutEquiv D).injective (congrArg Prod.fst e))
            exact hx (this ▸ q.2.2)
          | 0, false | 1, true | 1, false | 2, true | 2, false => simp [collarFlag] at e
  · rw [show collarLevel _ (cutEquiv D (.along q), e) = 1 + 1 by
      cases e
      · exact hcollar 1 q true rfl
      · exact hcollar 1 (D.arc q) false (by rw [collarFlag, D.arc_arc])]
    have h : regionLevel (D.compressedRegions S) (cutEquiv D (.along q), e) =
        if q.1 ∈ S then 3 else 2 := by
      simp [regionLevel, cut_flip, cutFlip, IsCompressedDart]
    rw [h]
    split_ifs with hq
    · rw [regionLevel, if_pos (mem_pieces.2 (show IsPieceDart D S (.along q) from hq))]
      rfl
    · refine (max_eq_right (not_lt.1 fun h => ?_)).symm
      have := one_lt_regionLevel.1 (lt_trans (by norm_num) h)
      rw [cut_flip, mem_pieces, mem_pieces] at this
      exact this.elim hq id
  · rw [show collarLevel _ (cutEquiv D (.beside q), e) = 2 + 1 by
      cases e
      · exact hcollar 2 (D.arc q) false (by rw [collarFlag, D.arc_arc])
      · exact hcollar 2 q true rfl, max_eq_right (regionLevel_le _)]
    exact if_pos (mem_compressedRegions.2 (by trivial))

/-- No region at all can be pushed off. -/
theorem isPushable_empty : C.IsPushable ∅ := ⟨by simp, by simp, by simp, by simp⟩

/-- **Surgery along a disc with its rim on regions in the boundary.** The surface parallel to the
regions, surgered along the disc, is the surface parallel to the pieces of the regions and the two
copies of the disc. -/
theorem isDiscSurgery_compressedRegions (hS : C.IsPushable S) (hA : C.IsApart S) (hD : D.IsDisc)
    (hrim : ∀ q : Point D.count, C.kind q.1 ≠ .glued → q.1 ∈ S) :
    Published5.IsDiscSurgery {p | nearness (seesAlike_pieces (D := D) hS).isLevel p = 1 / 2}
      {p | nearness (seesAlike_compressedRegions (D := D) isPushable_empty).isLevel p = 1 ∧
        nearness (seesAlike_pieces (D := D) hS).isLevel p ≤ 1 / 2}
      {p | nearness (seesAlike_compressedRegions (D := D) hS).isLevel p = 1 / 2} := by
  obtain ⟨σ, hσ⟩ := hD.exists_isCoorientation
  have hcol := isCollar_collarFlag hσ
  have hcongr : ∀ {l l' : Fin (C.cut D).size × Bool → ℕ}
      {h : IsLevel (dartChanges (C.cut D) (drawnGlue D)) l}
      {h' : IsLevel (dartChanges (C.cut D) (drawnGlue D)) l'}, l = l' → nearness h = nearness h' :=
    fun {l l' h h'} e => by subst e; rfl
  have hpieces : ∀ x, regionLevel (pieces D ∅) x = 0 := fun x => by
    have : pieces D ∅ = ∅ := by
      ext d
      obtain ⟨u, rfl⟩ := (cutEquiv D).surjective d
      rw [mem_pieces]
      rcases u with x | q | q <;> simp [IsPieceDart]
    simp [this, regionLevel]
  obtain ⟨hconn, hχ, q₀, hq₀⟩ := hD
  have hfix : ∀ q : Point D.count, D.gluePoint q = q → q.1 ∈ S := fun q e =>
    hrim q fun hk => (C.glue_ne_iff q.1).2 hk (by rw [← D.fst_gluePoint, e])
  have key := isDiscSurgery_nearness hcol D.isBorderedSurface
    ⟨fun q hq e => hA _ (hfix q hq) (D.fst_flipPoint q ▸ hfix _ e), fun q hq => ?_⟩ hconn.flags hχ
    (D.gluePoint_eq_self (p := q₀) (by rw [hq₀]; decide)) (seesAlike_pieces hS).isLevel
    (isStraight_pieces hS hrim σ)
  · have e : nearness ((seesAlike_pieces (D := D) hS).isLevel.max hcol.isLevel) =
        nearness (seesAlike_compressedRegions (D := D) hS).isLevel :=
      hcongr (funext fun x => (regionLevel_compressedRegions hσ x).symm)
    have e' : nearness hcol.isLevel =
        nearness (seesAlike_compressedRegions (D := D) isPushable_empty).isLevel :=
      hcongr (funext fun x => by rw [regionLevel_compressedRegions hσ x, hpieces, Nat.zero_max])
    rw [← e, ← e']
    exact key
  · refine D.gluePoint_eq_self fun hk => hS.not_glued _ ?_ hk
    rw [D.fst_flipPoint, D.fst_gluePoint, hS.flip_glue_mem, D.fst_flipPoint, C.flip_flip]
    exact hfix q hq

end Links5
