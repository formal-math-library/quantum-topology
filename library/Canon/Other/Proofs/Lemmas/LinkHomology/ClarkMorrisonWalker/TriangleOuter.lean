import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.Contraction
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.StateCylinder
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.TriangleCount
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.TriangleEnds

/-!
# The strands outside a triangle

Cut a diagram at the corners of a triangle and at the crossings that a state resolves in the
disoriented way. From each way out of the triangle a strand leads to one other way out, of the
other direction, or to a seam outside; its sides are strands of their own.

## Main results

* `ClarkMorrisonWalker.IsFramedEnd.exists_wayPairing`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open UnorientedVirtualTangleDiagram UnorientedVirtualTangleDiagram.Triangle
open Function Relation

variable {D : LinkDiagram} {B : Finset (Fin D.numCrossings)} {F : Frame} {π : Pair}
  {v : Fin 3 ↪ Fin D.numCrossings} {base : Fin 3 → Fin 4}

variable (D B v) in
/-- The crossing is a corner or has the disoriented resolution. -/
def IsCutCrossing (c : Fin D.numCrossings) : Prop :=
  (∃ k, v k = c) ∨ IsDisorientedAt D B c

variable (D B v) in
/-- The crossing is no corner and has the disoriented resolution. -/
def IsOuterMark (c : Fin D.numCrossings) : Prop :=
  (∀ k, v k ≠ c) ∧ IsDisorientedAt D B c

/-- The cut crossings of a strand: none, or two with opposite directions. -/
theorem existsUnique_otherEnd (P : Fin D.numCrossings → Prop) {x : Fin D.numCrossings × Fin 4}
    (hx : P x.1) :
    ∃ z, z ≠ x ∧ P z.1 ∧ cutSetoid D P (.inl x) (.inl z) ∧ D.isOutgoing z = !D.isOutgoing x ∧
      ∀ u, P u.1 → cutSetoid D P (.inl x) (.inl u) → u = x ∨ u = z := by
  let ι : {u : Fin D.numCrossings × Fin 4 // P u.1} → Fin D.numCrossings × Fin 4 := Subtype.val
  let h : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4 :=
    fun a => if P a.1 then a else orientedPartner D a
  have H : IsStopAt (orientedPartner D) h ι :=
    ⟨fun u => if_pos u.2, fun a ha => if_neg fun hP => ha ⟨⟨a, hP⟩, rfl⟩,
      fun u => ⟨⟨_, (orientedPartner_fst u.1).symm ▸ u.2⟩, rfl⟩⟩
  obtain ⟨z, ⟨hne, hz⟩, huniq⟩ := H.existsUnique_exit Subtype.val_injective D.edge_edge D.edge_ne
    orientedPartner_involutive orientedPartner_ne ⟨x, hx⟩
  refine ⟨z.1, fun e => hne (Subtype.ext e), z.2, cutSetoid_inl_iff.2 hz,
    H.colour_exit Subtype.val_injective D.edge_edge D.edge_ne orientedPartner_involutive
      orientedPartner_ne D.isOutgoing_edge isOutgoing_orientedPartner hne hz, fun u hu hxu => ?_⟩
  exact or_iff_not_imp_left.2 fun hne' => congrArg Subtype.val
    (huniq ⟨u, hu⟩ ⟨fun e => hne' (congrArg Subtype.val e), cutSetoid_inl_iff.1 hxu⟩)

variable (hE : IsFramedEnd D B F π false v base)
include hE

/-- The other ways out and seams that strands lead to from the triangle. -/
theorem IsFramedEnd.exists_wayPairing :
    ∃ E : Way → Way, Involutive E ∧ (∀ y, E y ≠ y → (E y).2 = !y.2) ∧
      (∀ x x', cutSetoid D (IsCutCrossing D B v) (.inl (cornerSlot F.clockwise v base x))
          (.inl (cornerSlot F.clockwise v base x')) ↔
        x' = x ∨ (¬IsOut x ∧ x' = side x) ∨ ∃ y, x = F.wayOut y ∧ x' = F.wayOut (E y)) ∧
      ∀ x, (∃ z, IsOuterMark D B v z.1 ∧
          cutSetoid D (IsCutCrossing D B v) (.inl (cornerSlot F.clockwise v base x)) (.inl z)) ↔
        ∃ y, x = F.wayOut y ∧ E y = y := by
  set P := IsCutCrossing D B v
  set slot := cornerSlot F.clockwise v base
  have hP : ∀ x, P (slot x).1 := fun x => .inl ⟨x.1, rfl⟩
  choose other hne hPz hrel hflip huniq using fun x => existsUnique_otherEnd P (hP x)
  have houtgoing : ∀ x, D.isOutgoing (slot x) = F.outgoing x := fun x =>
    (hE.isOutgoing_eq x).trans (by simp [Frame.outgoingAt])
  -- a side is a strand of its own
  have hside : ∀ x, ¬IsOut x → other x = slot (side x) := fun x hx => by
    refine ((huniq x _ (hP _) (by
      have h := cutSetoid_edge (P := P) (slot x)
      rwa [hE.edge_eq x hx] at h)).resolve_left fun e => ?_).symm
    exact (by decide : ∀ x : Slot, ¬IsOut x → side x ≠ x) x hx (cornerSlot_injective e)
  have houtend : ∀ x x', IsOut x → other x = slot x' → IsOut x' := fun x x' hx e => by
    by_contra hx'
    rcases huniq x' _ (hP x) (Setoid.symm' _ (e ▸ hrel x)) with h' | h'
    · exact hx' (cornerSlot_injective h' ▸ hx)
    · rw [hside x' hx'] at h'
      exact hx' (isOut_side.1 (cornerSlot_injective h' ▸ hx))
  have hE' : ∀ y : Way, ∃ y' : Way, (∀ z, other (F.wayOut y) = slot (F.wayOut z) → y' = z) ∧
      ((∀ z, other (F.wayOut y) ≠ slot (F.wayOut z)) → y' = y) := fun y => by
    by_cases hy : ∃ z, other (F.wayOut y) = slot (F.wayOut z)
    · obtain ⟨z, hz⟩ := hy
      exact ⟨z, fun z' hz' => F.wayOut_injective (cornerSlot_injective (hz.symm.trans hz')),
        fun h' => absurd hz (h' z)⟩
    · exact ⟨y, fun z hz => absurd ⟨z, hz⟩ hy, fun _ => rfl⟩
  choose E hEway hEstop using hE'
  have hstop : ∀ y, E y ≠ y → other (F.wayOut y) = slot (F.wayOut (E y)) := fun y hy => by
    by_contra h'
    exact hy (hEstop y fun z hz => h' (by rw [hEway y z hz]; exact hz))
  have hinv : Involutive E := fun y => by
    by_cases hy : E y = y
    · rw [hy, hy]
    refine hEway _ y ((huniq _ _ (hP _) ?_).resolve_left fun e => hy ?_).symm
    · exact Setoid.symm' _ (hstop y hy ▸ hrel _)
    · exact (F.wayOut_injective (cornerSlot_injective e)).symm
  refine ⟨E, hinv, fun y hy => ?_, fun x x' => ⟨fun hxx => ?_, ?_⟩, fun x => ⟨?_, ?_⟩⟩
  · have := hflip (F.wayOut y)
    rw [hstop y hy, houtgoing, houtgoing, (F.wayOut_spec _).2, (F.wayOut_spec _).2] at this
    exact this
  · rcases huniq x _ (hP x') hxx with h' | h'
    · exact .inl (cornerSlot_injective h')
    by_cases hx : IsOut x
    · obtain ⟨y, rfl⟩ := F.exists_wayOut_eq x hx
      obtain ⟨y', rfl⟩ := F.exists_wayOut_eq x' (houtend _ _ hx h'.symm)
      exact .inr (.inr ⟨y, rfl, congrArg _ (hEway y y' h'.symm).symm⟩)
    · exact .inr (.inl ⟨hx, cornerSlot_injective (h'.trans (hside x hx))⟩)
  · rintro (rfl | ⟨hx, rfl⟩ | ⟨y, rfl, rfl⟩)
    · exact Setoid.refl' _ _
    · exact hside x hx ▸ hrel x
    · by_cases hy : E y = y
      · rw [hy]
      · exact hstop y hy ▸ hrel _
  · rintro ⟨z, ⟨hzv, hzd⟩, hxz⟩
    rcases huniq x z (.inr hzd) hxz with rfl | rfl
    · exact absurd rfl (hzv x.1)
    by_cases hx : IsOut x
    · obtain ⟨y, rfl⟩ := F.exists_wayOut_eq x hx
      exact ⟨y, rfl, hEstop y fun z hz => hzv (F.wayOut z).1 (congrArg Prod.fst hz).symm⟩
    · exact absurd (congrArg Prod.fst (hside x hx)).symm (hzv _)
  · rintro ⟨y, rfl, hy⟩
    refine ⟨other (F.wayOut y), ?_, hrel _⟩
    have hno : ∀ k, v k ≠ (other (F.wayOut y)).1 := fun k hk => by
      obtain ⟨x', hx'⟩ := exists_cornerSlot_eq F.clockwise v base hk
      obtain ⟨y', rfl⟩ := F.exists_wayOut_eq x' (houtend _ _ (F.wayOut_spec y).1 hx'.symm)
      have h' := hEway y y' hx'.symm
      rw [hy] at h'
      subst h'
      exact hne _ hx'.symm
    exact ⟨hno, (hPz (F.wayOut y)).resolve_left fun ⟨k, hk⟩ => hno k hk⟩

end Canon.ClarkMorrisonWalker
