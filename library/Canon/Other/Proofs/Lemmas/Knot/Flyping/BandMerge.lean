import Canon.Other.Proofs.Lemmas.Knot.Flyping.FacePotential
import Canon.Other.Proofs.Lemmas.Knot.Flyping.FlipBound

/-!
# The ties of bands in a flip

At each band on a leaf a flip ties its two band points. Round a white face on the leaf that has
bands only at its corners and no endpoints on its sides, all but one of these ties imply the
remaining one. So the flipped lower sphere gains a curve for each such face; the piece of such a
face is then a class by itself.
-/

namespace Canon.Flyping

open Relation

/-- If every nonempty set of the cycles `J` has a tie that is in none of the others and follows
from the other ties of its own cycle, then as many ties as there are cycles follow from the
rest. -/
theorem exists_subset_eqvGen {α ι η : Type*} [DecidableEq ι] [DecidableEq η]
    (r : α → α → Prop) (a b : ι → α) (inc : η → Finset ι) (K : Finset ι) (J : Finset η)
    (hK : ∀ h ∈ J, inc h ⊆ K)
    (hJ : ∀ J' ⊆ J, J'.Nonempty → ∃ h ∈ J', ∃ i ∈ inc h, (∀ h' ∈ J', i ∈ inc h' → h' = h) ∧
      EqvGen (fun x y => r x y ∨ ∃ j ∈ inc h, j ≠ i ∧ a j = x ∧ b j = y) (a i) (b i)) :
    ∃ K' ⊆ K, K'.card + J.card ≤ K.card ∧
      ∀ i ∈ K, EqvGen (fun x y => r x y ∨ ∃ j ∈ K', a j = x ∧ b j = y) (a i) (b i) := by
  induction J using Finset.strongInduction generalizing K with
  | H J ih =>
    rcases J.eq_empty_or_nonempty with rfl | hne
    · exact ⟨K, subset_rfl, by simp, fun i hi => .rel _ _ (.inr ⟨i, hi, rfl, rfl⟩)⟩
    · obtain ⟨h, hh, i, hi, honly, hfollow⟩ := hJ J subset_rfl hne
      obtain ⟨K', hK', hcard, hall⟩ := ih (J.erase h) (Finset.erase_ssubset hh) (K.erase i)
        (fun h' hh' j hj => Finset.mem_erase.2 ⟨fun e =>
          (Finset.mem_erase.1 hh').1 (honly h' (Finset.mem_erase.1 hh').2 (e ▸ hj)),
          hK h' (Finset.mem_erase.1 hh').2 hj⟩)
        fun J' hJ' => hJ J' (hJ'.trans (Finset.erase_subset _ _))
      refine ⟨K', hK'.trans (Finset.erase_subset _ _), ?_, fun j hj => ?_⟩
      · have h₁ := Finset.card_erase_add_one hh
        have h₂ := Finset.card_erase_add_one (hK h hh hi)
        omega
      · by_cases e : j = i
        · subst e
          refine Setoid.eqvGen_le (s := EqvGen.setoid _) ?_ hfollow
          rintro x y (hxy | ⟨m, hm, hne', rfl, rfl⟩)
          · exact .rel _ _ (.inl hxy)
          · exact hall m (Finset.mem_erase.2 ⟨hne', hK h hh hm⟩)
        · exact hall j (Finset.mem_erase.2 ⟨e, hj⟩)

namespace State

variable {C : Type*} {F : Frame C} (S : State F)

/-- The ties of the bands on a region in a flip: the two band points of each. -/
def bandTies (T : S.TopRegion) :
    Set ((S.Point ⊕ S.RegionPiece T) × (S.Point ⊕ S.RegionPiece T)) :=
  {e | ∃ (c : C) (h : S.band c = true), S.regionAt (.corner (c, true) 0) = T ∧
    e = (.inl (.inr ⟨(c, false), h⟩), .inl (.inr ⟨(c, true), h⟩))}

/-- A white face with all corners at bands on a region and no endpoints on its sides. -/
def IsBandFace (T : S.TopRegion) (w : F.WhiteFace) : Prop :=
  ∀ k, F.whiteFace k = w → S.band k.1 = true ∧ S.regionAt (.corner k 0) = T ∧
    S.numEnds (F.under.symm k) = 0

variable {S} in
/-- Round a band face the tie at one of its crossings that it meets once follows from the ties at
the others. -/
theorem IsBandFace.eqvGen_tie [Finite C] {T : S.TopRegion} {γ : S.TopNode} {w : F.WhiteFace}
    (hw : S.IsBandFace T w) {k : C × Bool} (hk : F.whiteFace k = w)
    (hone : F.whiteFace (Frame.flip k) ≠ w) :
    EqvGen (fun x y => S.FlipStep T γ ∅ x y ∨
        ∃ (c : C) (h : S.band c = true), c ≠ k.1 ∧ (∃ b, F.whiteFace (c, b) = w) ∧
          x = .inl (.inr ⟨(c, false), h⟩) ∧ y = .inl (.inr ⟨(c, true), h⟩))
      (.inl (.inr ⟨k, (hw k hk).1⟩)) (.inl (.inr ⟨Frame.flip k, (hw k hk).1⟩)) := by
  set R := EqvGen fun x y : S.Point ⊕ S.RegionPiece T => S.FlipStep T γ ∅ x y ∨
    ∃ (c : C) (h : S.band c = true), c ≠ k.1 ∧ (∃ b, F.whiteFace (c, b) = w) ∧
      x = .inl (.inr ⟨(c, false), h⟩) ∧ y = .inl (.inr ⟨(c, true), h⟩)
  let B : ∀ l : C × Bool, S.band l.1 = true → S.Point ⊕ S.RegionPiece T :=
    fun l h => .inl (.inr ⟨l, h⟩)
  have hnext : ∀ l, F.whiteFace l = w → F.whiteFace (F.whiteNext l) = w := fun l hl =>
    (F.whiteFace_whiteNext l).trans hl
  -- the band point of a corner runs under the crossing to that across from the next corner
  have hbot : ∀ l (hl : F.whiteFace l = w),
      R (B l (hw l hl).1) (B (Frame.flip (F.whiteNext l)) (hw _ (hnext l hl)).1) := by
    intro l hl
    have hu : S.band (F.under.symm l).1 = true := (hw _ (hnext l hl)).1
    have hlen : S.listLength (F.under.symm l) = 1 := by
      rw [S.listLength_band hu, (hw l hl).2.2]
    have hlast : S.lastPoint (F.under.symm l) = .inr ⟨F.under.symm l, hu⟩ := by
      simp [Marks.lastPoint, Marks.listPoint, hlen, hu]
    have hlink : S.BottomLink (S.lastPoint (F.under.symm l)) (.inr ⟨l, (hw l hl).1⟩) :=
      .toBand l (hw l hl).1
    rw [hlast] at hlink
    refine .trans _ (B (F.under.symm l) hu) _ (.symm _ _ (.rel _ _ (.inl (.link hlink)))) ?_
    convert EqvGen.refl (B (F.under.symm l) hu) using 2
    simp [Frame.whiteNext]
  have hiter : ∀ m, F.whiteFace (F.whiteNext^[m] k) = w := fun m => by
    induction m with
    | zero => exact hk
    | succ m ihm => rw [Function.iterate_succ_apply']; exact hnext _ ihm
  have hmerge : ∀ l (h : S.band (Frame.flip l).1 = true) (hl : F.whiteFace l = w),
      l.1 ≠ k.1 → R (B (Frame.flip l) h) (B l (hw l hl).1) := by
    rintro ⟨c, b⟩ h hl hne
    cases b
    · exact .symm _ _ (.rel _ _ (.inr ⟨c, h, hne, ⟨false, hl⟩, rfl, rfl⟩))
    · exact .rel _ _ (.inr ⟨c, h, hne, ⟨true, hl⟩, rfl, rfl⟩)
  have hmain : ∀ n,
      (∃ h : S.band (Frame.flip (F.whiteNext^[n + 1] k)).1 = true,
        R (B k (hw k hk).1) (B (Frame.flip (F.whiteNext^[n + 1] k)) h)) ∨
      R (B k (hw k hk).1) (B (Frame.flip k) (hw k hk).1) := by
    intro n
    induction n with
    | zero => exact .inl ⟨(hw _ (hnext k hk)).1, hbot k hk⟩
    | succ n ih =>
      rcases ih with ⟨h, hR⟩ | hR
      swap
      · exact .inr hR
      have hl := hiter (n + 1)
      rw [Function.iterate_succ_apply' F.whiteNext (n + 1)]
      generalize F.whiteNext^[n + 1] k = l at h hR hl
      by_cases hc : l.1 = k.1
      · right
        have hlk : l = k := by
          obtain ⟨c, b⟩ := k
          obtain ⟨c', b'⟩ := l
          obtain rfl : c' = c := hc
          cases b <;> cases b' <;> first | rfl | exact absurd hl hone
        subst hlk
        exact hR
      · exact .inl ⟨(hw _ (hnext l hl)).1,
          .trans _ (B l (hw l hl).1) _ (.trans _ _ _ hR (hmerge l h hl hc)) (hbot l hl)⟩
  obtain ⟨m, hm, hper⟩ := F.whiteNext.injective.mem_periodicPts k
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm.ne'
  rcases hmain m with ⟨h, hR⟩ | hR
  · change F.whiteNext^[m + 1] k = k at hper
    generalize F.whiteNext^[m + 1] k = l at h hR hper
    subst hper
    exact hR
  · exact hR

open Classical in
/-- **The bound of a flip with bands.** With the ties of the bands on a leaf the flipped lower
sphere has at least one curve and one for each band face more than the old one, less the chords
of the leaf's curve in black faces; and one more for each dimension of cycles `d` among the ties
of those chords. -/
theorem numBottom_add_card_bandFace_le [Fintype C] (hF : F.IsSpherical) (hS : S.IsNonCrossing)
    {T : S.TopRegion} {γ : S.TopNode} (hT : ∀ x, S.regionAt (S.before x) = T → S.node x = γ)
    {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (d : M →ₗ[ZMod 2] (S.LeafChord T → ZMod 2))
    (hd : ∀ g, ∀ f : S.Point ⊕ S.RegionPiece T → ZMod 2,
      (∀ a b, S.BottomStep a b → f (.inl a) = f (.inl b)) →
        ∑ i, d g i * (f (S.chordTie T i).1 + f (S.chordTie T i).2) = 0) :
    S.numBottom + 1 + Nat.card {w // S.IsBandFace T w} +
        Module.finrank (ZMod 2) (LinearMap.range d) ≤
      classCount (S.FlipStep T γ (S.bandTies T)) +
        Nat.card {q // S.regionAt (S.holeBefore q) = T} := by
  classical
  let Band := {c : C // S.band c = true ∧ S.regionAt (.corner (c, true) 0) = T}
  let a : Band → S.Point ⊕ S.RegionPiece T := fun c => .inl (.inr ⟨(c.1, false), c.2.1⟩)
  let b : Band → S.Point ⊕ S.RegionPiece T := fun c => .inl (.inr ⟨(c.1, true), c.2.1⟩)
  let inc : F.WhiteFace → Finset Band := fun w =>
    Finset.univ.filter fun c => ∃ i, F.whiteFace (c.1, i) = w
  obtain ⟨K', -, hcard, hall⟩ := exists_subset_eqvGen (S.FlipStep T γ ∅) a b inc Finset.univ
    (Finset.univ.filter (S.IsBandFace T)) (fun _ _ => Finset.subset_univ _) (by
      intro J' hJ' hne
      obtain ⟨k, hk, hk'⟩ :
          ∃ k, F.whiteFace k ∈ J' ∧ F.whiteFace (Frame.flip k) ∉ J' := by
        by_contra hc
        push Not at hc
        obtain ⟨w, hw⟩ := hne
        induction w using Quotient.inductionOn with | _ k₀ => ?_
        have hflip : ∀ k, F.whiteFace (Frame.flip k) ∈ J' ↔ F.whiteFace k ∈ J' := fun k =>
          ⟨fun h => by simpa only [Frame.flip_flip] using hc _ h, hc k⟩
        have hnext : ∀ k, F.whiteNext (F.under k) = Frame.flip k := fun k => by
          simp [Frame.whiteNext]
        have hunder : ∀ k, F.whiteFace (F.under k) ∈ J' ↔ F.whiteFace k ∈ J' := fun k => by
          rw [← F.whiteFace_whiteNext (F.under k), hnext, hflip]
        have hall : ∀ k, S.IsBandFace T (F.whiteFace k) := fun k =>
          (Finset.mem_filter.1 (hJ' ((Frame.eq_of_invariant hF
            (fun k => F.whiteFace k ∈ J') (fun k => propext (hunder k))
            (fun k => propext (hflip k)) k₀ k).mp hw))).2
        have hband : ∀ k : C × Bool, S.band k.1 = true := fun k => (hall k k rfl).1
        have hends : ∀ e : C × Bool, S.numEnds e = 0 := fun e => by
          simpa using (hall (F.under e) _ rfl).2.2
        obtain ⟨⟨⟨e, i⟩ | ⟨k, j⟩⟩ | ⟨e, i⟩, -⟩ := Quotient.exists_rep γ
        · exact absurd i.isLt (by simp [hends e])
        · exact absurd j.isLt (by simp [S.numEvents_eq_zero k.1 (hband k)])
        · exact absurd i.isLt (by simp [S.numLetters_of_band (hband e), hends e])
      have hw : S.IsBandFace T (F.whiteFace k) := (Finset.mem_filter.1 (hJ' hk)).2
      obtain ⟨hb, hcorner, -⟩ := hw k rfl
      have hT' : S.regionAt (.corner (k.1, true) 0) = T := by
        obtain ⟨c, b⟩ := k
        cases b
        · rwa [← S.regionAt_corner_of_band c hb]
        · exact hcorner
      refine ⟨F.whiteFace k, hk, ⟨k.1, hb, hT'⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, k.2, rfl⟩, ?_, ?_⟩
      · intro w' hw' hmem
        obtain ⟨i, rfl⟩ := (Finset.mem_filter.1 hmem).2
        obtain ⟨c, b⟩ := k
        cases b <;> cases i
        exacts [rfl, (hk' hw').elim, (hk' hw').elim, rfl]
      · have h := hw.eqvGen_tie (γ := γ) rfl fun e => hk' (e ▸ hk)
        have h' : EqvGen (fun x y => S.FlipStep T γ ∅ x y ∨
            ∃ j ∈ inc (F.whiteFace k), j ≠ ⟨k.1, hb, hT'⟩ ∧ a j = x ∧ b j = y)
            (.inl (.inr ⟨k, hb⟩)) (.inl (.inr ⟨Frame.flip k, hb⟩)) := by
          refine h.mono ?_
          rintro x y (hxy | ⟨c, hc, hne, ⟨i, hi⟩, rfl, rfl⟩)
          · exact .inl hxy
          · obtain ⟨-, hci, -⟩ := hw (c, i) hi
            have hTc : S.regionAt (.corner (c, true) 0) = T := by
              cases i
              · rwa [← S.regionAt_corner_of_band c hc]
              · exact hci
            exact .inr ⟨⟨c, hc, hTc⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hi⟩,
              fun e => hne (congrArg Subtype.val e), rfl, rfl⟩
        obtain ⟨c, i⟩ := k
        cases i
        · exact h'
        · exact h'.symm)
  let E : Set ((S.Point ⊕ S.RegionPiece T) × (S.Point ⊕ S.RegionPiece T)) :=
    (fun c => (a c, b c)) '' ↑K'
  have hE : Nat.card E ≤ K'.card := by
    rw [Nat.card_coe_set_eq]
    exact (Set.ncard_image_le K'.finite_toSet).trans (Set.ncard_coe_finset K').le
  have h₁ := S.numBottom_add_one_le hF hS hT E d hd
  have h₂ : classCount (S.FlipStep T γ E) ≤ classCount (S.FlipStep T γ (S.bandTies T)) := by
    refine classCount_le_of_forall fun x y h => ?_
    cases h with
    | link h => exact .rel _ _ (.link h)
    | faceChord p h => exact .rel _ _ (.faceChord p h)
    | holeChord q h => exact .rel _ _ (.holeChord q h)
    | faceEnd p g hg h => exact .rel _ _ (.faceEnd p g hg h)
    | holeEnd q g hg h => exact .rel _ _ (.holeEnd q g hg h)
    | empty k hb h0 h => exact .rel _ _ (.empty k hb h0 h)
    | extra h =>
      obtain ⟨c, hc, hTc, he⟩ := h
      cases he
      refine Setoid.eqvGen_le (s := EqvGen.setoid _) ?_
        (hall ⟨c, hc, hTc⟩ (Finset.mem_univ _))
      rintro x y (h | ⟨j, hj, rfl, rfl⟩)
      · cases h with
        | link h => exact .rel _ _ (.link h)
        | faceChord p h => exact .rel _ _ (.faceChord p h)
        | holeChord q h => exact .rel _ _ (.holeChord q h)
        | faceEnd p g hg h => exact .rel _ _ (.faceEnd p g hg h)
        | holeEnd q g hg h => exact .rel _ _ (.holeEnd q g hg h)
        | empty k hb h0 h => exact .rel _ _ (.empty k hb h0 h)
        | extra h => exact h.elim
      · exact .rel _ _ (.extra ⟨j, hj, rfl⟩)
  have hband : Nat.card Band = (Finset.univ : Finset Band).card := by
    rw [Nat.card_eq_fintype_card, Finset.card_univ]
  have hfaces : Nat.card {w // S.IsBandFace T w} =
      (Finset.univ.filter (S.IsBandFace T)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  change _ ≤ _ at h₁
  have hB : Nat.card {c // S.band c = true ∧ S.regionAt (.corner (c, true) 0) = T} =
      Nat.card Band := rfl
  omega

end State

end Canon.Flyping
