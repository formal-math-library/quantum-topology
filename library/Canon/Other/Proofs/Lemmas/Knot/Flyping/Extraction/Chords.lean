import Canon.Other.Proofs.Lemmas.Knot.Flyping.ChordCount
import Canon.Other.Proofs.Lemmas.Knot.Flyping.TopRotation

/-!
# Chords with parities do not cross

Round each face the gaps between its points follow each other in a cycle. If every chord has a
parity on the gaps that jumps at its ends alone and agrees at the two ends of every other chord,
then the chords do not cross.

## Main results

* `Canon.Flyping.ArcSystem.isNonCrossing_of_parity`: for the white faces.
* `Canon.Flyping.State.classCount_holeStep_of_parity`: for the black faces.
-/

namespace Canon.Flyping

open Relation

variable {C : Type*} {F : Frame C}

/-- Classes correspond along maps that are inverse up to the relations. -/
theorem classCount_eq_of_maps {α β : Type*} {r : α → α → Prop} {s : β → β → Prop} (f : α → β)
    (g : β → α) (hf : ∀ a a', r a a' → EqvGen s (f a) (f a'))
    (hg : ∀ b b', s b b' → EqvGen r (g b) (g b')) (hgf : ∀ a, EqvGen r (g (f a)) a)
    (hfg : ∀ b, EqvGen s (f (g b)) b) : classCount r = classCount s := by
  refine Nat.card_congr
    { toFun := Quotient.lift (fun a => Quotient.mk _ (f a)) fun a a' h => Quotient.sound ?_
      invFun := Quotient.lift (fun b => Quotient.mk _ (g b)) fun b b' h => Quotient.sound ?_
      left_inv := fun q => ?_
      right_inv := fun q => ?_ }
  · induction h with
    | rel a a' h => exact hf a a' h
    | refl => exact .refl _
    | symm a a' _ ih => exact ih.symm
    | trans a a' a'' _ _ ih ih' => exact ih.trans _ _ _ ih'
  · induction h with
    | rel a a' h => exact hg a a' h
    | refl => exact .refl _
    | symm a a' _ ih => exact ih.symm
    | trans a a' a'' _ _ ih ih' => exact ih.trans _ _ _ ih'
  · induction q using Quotient.ind with
    | _ a => exact Quotient.sound (hgf a)
  · induction q using Quotient.ind with
    | _ b => exact Quotient.sound (hfg b)

namespace ArcSystem

variable (S : ArcSystem F)

/-- The gap after another going round a white face. -/
def faceNext : {g // S.IsFaceGap g} → {g // S.IsFaceGap g}
  | ⟨.corner k i, _⟩ =>
    Fin.lastCases ⟨.whiteSide (F.under.symm k) (Fin.last _), trivial⟩
      (fun j => ⟨.corner k j.succ, trivial⟩) i
  | ⟨.whiteSide e i, _⟩ =>
    i.cases ⟨.corner (Frame.flip e) 0, trivial⟩ fun j => ⟨.whiteSide e j.castSucc, trivial⟩
  | ⟨.blackSide _ _, h⟩ => False.elim h

/-- The gap before a point of a white face. -/
def beforeGap : S.FaceItem → {g // S.IsFaceGap g}
  | .inl p => ⟨S.faceBefore (.inl p), trivial⟩
  | .inr v => ⟨S.faceBefore (.inr v), trivial⟩

/-- The gap before a point is that in the state. -/
theorem beforeGap_val (p : S.FaceItem) : (S.beforeGap p).1 = S.faceBefore p := by
  rcases p with p | v <;> rfl

/-- After the gap before a point comes the gap after it. -/
theorem faceNext_beforeGap (p : S.FaceItem) :
    (S.faceNext (S.beforeGap p)).1 = S.faceAfter p := by
  rcases p with p | v
  · simp [beforeGap, faceNext, Marks.faceBefore, Marks.faceAfter]
  · simp [beforeGap, faceNext, Marks.faceBefore, Marks.faceAfter]

/-- A gap before no point is followed across a seam. -/
theorem faceSeam_faceNext (g : {g // S.IsFaceGap g}) :
    (∃ p, S.beforeGap p = g) ∨ S.FaceSeam g.1 (S.faceNext g).1 := by
  obtain ⟨g | g | g, hg⟩ := g
  · rename_i i
    induction i using Fin.lastCases with
    | last => right; simpa [faceNext] using Marks.FaceSeam.under g
    | cast j => left; exact ⟨.inr ⟨g, j⟩, rfl⟩
  · rename_i i
    induction i using Fin.cases with
    | zero =>
      right
      have h := Marks.FaceSeam.over (S := S.toMarks) (Frame.flip g)
      rw [S.whiteSide_flip_flip] at h
      simpa [faceNext] using h
    | succ j => left; exact ⟨.inl ⟨g, j⟩, rfl⟩
  · exact hg.elim

/-- Distinct points have distinct gaps before them. -/
theorem beforeGap_injective : Function.Injective S.beforeGap := by
  intro p q h
  have := congrArg Subtype.val h
  rcases p with ⟨e, i⟩ | ⟨k, i⟩ <;> rcases q with ⟨e', i'⟩ | ⟨k', i'⟩ <;>
    simp only [beforeGap, Marks.faceBefore, Marks.Gap.whiteSide.injEq, Marks.Gap.corner.injEq,
      reduceCtorEq] at this
  · obtain ⟨rfl, h⟩ := this
    rw [heq_eq_eq, Fin.succ_inj] at h
    rw [h]
  · obtain ⟨rfl, h⟩ := this
    rw [heq_eq_eq, Fin.castSucc_inj] at h
    rw [h]

/-- The gap after one across a seam is the one it joins. -/
theorem faceNext_of_faceSeam {g g' : {g // S.IsFaceGap g}} (h : S.FaceSeam g.1 g'.1) :
    S.faceNext g = g' := by
  have key : ∀ a b, S.FaceSeam a b → ∀ ha : S.IsFaceGap a, (S.faceNext ⟨a, ha⟩).1 = b := by
    intro a b h ha
    cases h
    · simp [faceNext]
    · simp only [faceNext, Fin.cases_zero]
      exact S.corner_flip_flip _
  exact Subtype.ext (key _ _ h g.2)

/-- A gap before a point is not followed across a seam. -/
theorem beforeGap_ne_of_faceSeam {g' : S.Gap} (p : S.FaceItem) :
    ¬ S.FaceSeam (S.beforeGap p).1 g' := by
  have key : ∀ a b, S.FaceSeam a b → a ≠ S.faceBefore p := by
    intro a b h he
    rcases p with ⟨e, i⟩ | ⟨k, i⟩ <;> cases h <;>
      simp only [Marks.faceBefore, Marks.Gap.whiteSide.injEq, Marks.Gap.corner.injEq,
        reduceCtorEq] at he <;>
      obtain ⟨rfl, he⟩ := he
    · exact Fin.succ_ne_zero _ (eq_of_heq he).symm
    · exact (Fin.castSucc_lt_last i).ne (eq_of_heq he).symm
  exact fun h => key _ _ h (S.beforeGap_val p)

/-- The gap before another going round a white face. -/
def facePrev : {g // S.IsFaceGap g} → {g // S.IsFaceGap g}
  | ⟨.corner k i, _⟩ =>
    i.cases ⟨.whiteSide (Frame.flip k) 0, trivial⟩ fun j => ⟨.corner k j.castSucc, trivial⟩
  | ⟨.whiteSide e i, _⟩ =>
    Fin.lastCases ⟨.corner (F.under e) (Fin.last _), trivial⟩
      (fun j => ⟨.whiteSide e j.succ, trivial⟩) i
  | ⟨.blackSide _ _, h⟩ => False.elim h

/-- The gaps round white faces follow each other injectively. -/
theorem faceNext_injective : Function.Injective S.faceNext := by
  refine Function.LeftInverse.injective (g := S.facePrev) ?_
  rintro ⟨g | g | g, hg⟩
  · rename_i i
    induction i using Fin.lastCases with
    | last =>
      refine Subtype.ext ?_
      simp only [faceNext, facePrev, Fin.lastCases_last]
      exact S.corner_under_symm g
    | cast j => simp [faceNext, facePrev]
  · rename_i i
    induction i using Fin.cases with
    | zero =>
      refine Subtype.ext ?_
      simp only [faceNext, facePrev, Fin.cases_zero]
      exact S.whiteSide_flip_flip g
    | succ j => simp [faceNext, facePrev]
  · exact hg.elim

/-- The gaps along a corner are on one face. -/
theorem faceGap_joined_corner (k : C × Bool) (i : Fin (S.numEvents k.1 + 1)) :
    EqvGen (fun g g' => S.faceNext g = g')
      (⟨.corner k 0, trivial⟩ : {g // S.IsFaceGap g}) ⟨.corner k i, trivial⟩ := by
  induction i using Fin.induction with
  | zero => exact .refl _
  | succ i ih => exact ih.trans _ _ _ (.rel _ _ (by simp [faceNext]))

/-- The gaps along a side are on the face of the corner at its under end. -/
theorem faceGap_joined_side (e : C × Bool) (i : Fin (S.numEnds e + 1)) :
    EqvGen (fun g g' => S.faceNext g = g')
      (⟨.corner (F.under e) 0, trivial⟩ : {g // S.IsFaceGap g}) ⟨.whiteSide e i, trivial⟩ := by
  induction i using Fin.reverseInduction with
  | last =>
    refine (S.faceGap_joined_corner _ (Fin.last _)).trans _ _ _ (.rel _ _ ?_)
    have := S.faceNext_of_faceSeam (g := ⟨.corner (F.under e) (Fin.last _), trivial⟩)
      (g' := ⟨.whiteSide (F.under.symm (F.under e)) (Fin.last _), trivial⟩)
      (Marks.FaceSeam.under _)
    rw [this]
    exact Subtype.ext (S.whiteSide_symm_under e)
  | cast i ih => exact ih.trans _ _ _ (.rel _ _ (by simp [faceNext]))

/-- The corners of one face have gaps on one cycle. -/
theorem faceGap_joined_face {k l : C × Bool}
    (h : EqvGen (fun a b => F.whiteNext a = b) k l) :
    EqvGen (fun g g' => S.faceNext g = g')
      (⟨.corner k 0, trivial⟩ : {g // S.IsFaceGap g}) ⟨.corner l 0, trivial⟩ := by
  induction h with
  | rel k l hkl =>
    subst hkl
    have h := S.faceGap_joined_side (F.under.symm k) 0
    rw [Equiv.apply_symm_apply] at h
    refine h.trans _ _ _ (.rel _ _ ?_)
    simp [faceNext, Frame.whiteNext]
    rfl
  | refl => exact .refl _
  | symm k l _ ih => exact ih.symm
  | trans k l j _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- The cycles of the gaps are the white faces. -/
theorem classCount_faceNext :
    classCount (fun g g' => S.faceNext g = g') = F.numWhite := by
  let key : {g // S.IsFaceGap g} → C × Bool := fun g => match g with
    | ⟨.corner k _, _⟩ => k
    | ⟨.whiteSide e _, _⟩ => F.under e
    | ⟨.blackSide _ _, h⟩ => False.elim h
  refine classCount_eq_of_maps key (fun k => ⟨.corner k 0, trivial⟩) ?_
    (fun k l h => S.faceGap_joined_face (.rel _ _ h)) ?_ (fun k => .refl _)
  · rintro ⟨g | g | g, hg⟩ _ rfl
    · rename_i i
      induction i using Fin.lastCases with
      | last => simpa [key, faceNext] using EqvGen.refl _
      | cast j => simpa [key, faceNext] using EqvGen.refl _
    · rename_i i
      induction i using Fin.cases with
      | zero =>
        refine .rel _ _ ?_
        simp [key, faceNext, Frame.whiteNext]
      | succ j => simpa [key, faceNext] using EqvGen.refl _
    · exact hg.elim
  · rintro ⟨g | g | g, hg⟩
    · exact S.faceGap_joined_corner g _
    · exact S.faceGap_joined_side g _
    · exact hg.elim

/-- **Chords with parities do not cross.** -/
theorem isNonCrossing_of_parity [Finite C]
    (hparity : ∀ p, ∃ x : S.Gap → ZMod 2,
      x (S.faceAfter p) = x (S.faceBefore p) + 1 ∧
      x (S.faceAfter (S.faceMate p)) = x (S.faceBefore (S.faceMate p)) + 1 ∧
      (∀ g g', S.FaceSeam g g' → x g = x g') ∧
      ∀ q, q ≠ p → q ≠ S.faceMate p → x (S.faceAfter q) = x (S.faceBefore q) ∧
        x (S.faceBefore (S.faceMate q)) = x (S.faceBefore q)) :
    S.IsNonCrossing := by
  classical
  have : Finite S.Gap := Finite.of_equiv _ S.gapEquiv.symm
  let σ : Equiv.Perm {g // S.IsFaceGap g} :=
    Equiv.ofBijective S.faceNext (Finite.injective_iff_bijective.1 S.faceNext_injective)
  have hseam' : ∀ g g' : {g // S.IsFaceGap g}, S.FaceSeam g.1 g'.1 ↔
      σ g = g' ∧ ∀ p, S.beforeGap p ≠ g := fun g g' =>
    ⟨fun h => ⟨S.faceNext_of_faceSeam h, fun p hp => S.beforeGap_ne_of_faceSeam p (hp ▸ h)⟩,
      fun ⟨hg', hg⟩ => hg' ▸ (S.faceSeam_faceNext g).resolve_left fun ⟨p, hp⟩ => hg p hp⟩
  have hstep : (fun g g' : {g // S.IsFaceGap g} => S.FaceStep g.1 g'.1) = fun g g' =>
      S.FaceSeam g.1 g'.1 ∨ ∃ p, g = S.beforeGap p ∧ g' = σ (S.beforeGap (S.faceMate p)) := by
    ext g g'
    refine or_congr Iff.rfl (exists_congr fun p => and_congr ?_ ?_)
    · rw [← S.beforeGap_val, Subtype.ext_iff]
    · rw [Subtype.ext_iff, show (σ (S.beforeGap (S.faceMate p))).1 = _ from
        S.faceNext_beforeGap _]
  rw [IsNonCrossing, hstep, ← S.classCount_faceNext]
  refine two_mul_classCount_step_eq σ S.beforeGap_injective hseam' S.faceMate_mate S.faceMate_ne
    (fun p => ?_) fun p => ?_
  · -- the ends of a chord are on one face
    have hcorner : ∀ q : S.FaceItem, EqvGen (fun g g' => σ g = g')
        (⟨.corner (S.faceCorner q) 0, trivial⟩ : {g // S.IsFaceGap g}) (S.beforeGap q) := by
      rintro (⟨e, i⟩ | ⟨k, i⟩)
      · exact S.faceGap_joined_side e i.succ
      · exact S.faceGap_joined_corner k i.castSucc
    exact (hcorner p).symm.trans _ _ _
      ((S.faceGap_joined_face (S.faceMate_same p)).trans _ _ _ (hcorner _))
  · obtain ⟨x, h1, h2, hseam, hq⟩ := hparity p
    refine ⟨fun g => x g.1, ?_, ?_, fun g g' h => hseam _ _ h, fun q hqp hqm => ⟨?_, ?_⟩⟩
    · show x (S.faceNext _).1 = x (S.beforeGap p).1 + 1
      rw [S.faceNext_beforeGap, S.beforeGap_val, h1]
    · show x (S.faceNext _).1 = x (S.beforeGap _).1 + 1
      rw [S.faceNext_beforeGap, S.beforeGap_val, h2]
    · show x (S.faceNext _).1 = x (S.beforeGap q).1
      rw [S.faceNext_beforeGap, S.beforeGap_val]
      exact (hq q hqp hqm).1
    · show x (S.beforeGap _).1 = x (S.beforeGap q).1
      rw [S.beforeGap_val, S.beforeGap_val]
      exact (hq q hqp hqm).2

end ArcSystem

namespace State

variable (S : State F)

/-- The gap after another going round a black face. -/
def holeNext : {g // S.IsHoleGap g} → {g // S.IsHoleGap g}
  | ⟨.corner k i, _⟩ =>
    i.cases ⟨.blackSide k 0, trivial⟩ fun j => ⟨.corner k j.castSucc, trivial⟩
  | ⟨.blackSide k i, _⟩ =>
    Fin.lastCases ⟨.corner (F.under k) (Fin.last _), trivial⟩
      (fun j => ⟨.blackSide k j.succ, trivial⟩) i
  | ⟨.whiteSide _ _, h⟩ => False.elim h

/-- The gap before another going round a black face. -/
def holePrev : {g // S.IsHoleGap g} → {g // S.IsHoleGap g}
  | ⟨.corner k i, _⟩ =>
    Fin.lastCases ⟨.blackSide (F.under.symm k) (Fin.last _), trivial⟩
      (fun j => ⟨.corner k j.succ, trivial⟩) i
  | ⟨.blackSide k i, _⟩ =>
    i.cases ⟨.corner k 0, trivial⟩ fun j => ⟨.blackSide k j.castSucc, trivial⟩
  | ⟨.whiteSide _ _, h⟩ => False.elim h

/-- The gaps round black faces follow each other injectively. -/
theorem holeNext_injective : Function.Injective S.holeNext := by
  refine Function.LeftInverse.injective (g := S.holePrev) ?_
  rintro ⟨g | g | g, hg⟩
  · rename_i i
    induction i using Fin.cases with
    | zero => simp [holeNext, holePrev]
    | succ j => simp [holeNext, holePrev]
  · exact hg.elim
  · rename_i i
    induction i using Fin.lastCases with
    | last =>
      refine Subtype.ext ?_
      simp only [holeNext, holePrev, Fin.lastCases_last]
      have : ∀ e (_ : e = g), (Marks.Gap.blackSide e (Fin.last _) : S.Gap) =
          .blackSide g (Fin.last _) := by rintro _ rfl; rfl
      exact this _ (F.under.symm_apply_apply g)
    | cast j => simp [holeNext, holePrev]

/-- The gap before a point of a black face. -/
def beforeHole : S.HoleItem → {g // S.IsHoleGap g}
  | .inl l => ⟨S.holeBefore (.inl l), trivial⟩
  | .inr v => ⟨S.holeBefore (.inr v), trivial⟩

/-- The gap before a point is that in the state. -/
theorem beforeHole_val (p : S.HoleItem) : (S.beforeHole p).1 = S.holeBefore p := by
  rcases p with p | v <;> rfl

/-- After the gap before a point comes the gap after it. -/
theorem holeNext_beforeHole (p : S.HoleItem) :
    (S.holeNext (S.beforeHole p)).1 = S.holeAfter p := by
  rcases p with p | v <;> simp [beforeHole, holeNext, Marks.holeBefore, Marks.holeAfter]

/-- Distinct points have distinct gaps before them. -/
theorem beforeHole_injective : Function.Injective S.beforeHole := by
  intro p q h
  have := congrArg Subtype.val h
  rcases p with ⟨e, i⟩ | ⟨k, i⟩ <;> rcases q with ⟨e', i'⟩ | ⟨k', i'⟩ <;>
    simp only [beforeHole, Marks.holeBefore, Marks.Gap.blackSide.injEq, Marks.Gap.corner.injEq,
      reduceCtorEq] at this
  · obtain ⟨rfl, h⟩ := this
    rw [heq_eq_eq, Fin.castSucc_inj] at h
    rw [h]
  · obtain ⟨rfl, h⟩ := this
    rw [heq_eq_eq, Fin.succ_inj] at h
    rw [h]

/-- A gap is followed across a seam exactly when no point comes after it. -/
theorem holeSeam_iff (g g' : {g // S.IsHoleGap g}) :
    S.HoleSeam g.1 g'.1 ↔ S.holeNext g = g' ∧ ∀ p, S.beforeHole p ≠ g := by
  have key : ∀ a b, S.HoleSeam a b → (∀ ha : S.IsHoleGap a, (S.holeNext ⟨a, ha⟩).1 = b) ∧
      ∀ p, a ≠ S.holeBefore p := by
    intro a b h
    refine ⟨fun ha => ?_, fun p he => ?_⟩
    · cases h <;> simp [holeNext]
    · rcases p with ⟨e, i⟩ | ⟨k, i⟩ <;> cases h <;>
        simp only [Marks.holeBefore, Marks.Gap.blackSide.injEq, Marks.Gap.corner.injEq,
          reduceCtorEq] at he <;>
        obtain ⟨rfl, he⟩ := he
      · exact (Fin.castSucc_lt_last i).ne (eq_of_heq he).symm
      · exact Fin.succ_ne_zero _ (eq_of_heq he).symm
  constructor
  · exact fun h => ⟨Subtype.ext ((key _ _ h).1 g.2),
      fun p hp => (key _ _ h).2 p ((congrArg Subtype.val hp).symm.trans (S.beforeHole_val p))⟩
  · rintro ⟨rfl, hg⟩
    obtain ⟨g | g | g, hgg⟩ := g
    · rename_i i
      induction i using Fin.cases with
      | zero => simpa [holeNext] using Marks.HoleSeam.over (S := S.toMarks) g
      | succ j => exact absurd rfl (hg (.inr ⟨g, j⟩))
    · exact hgg.elim
    · rename_i i
      induction i using Fin.lastCases with
      | last => simpa [holeNext] using Marks.HoleSeam.under (S := S.toMarks) g
      | cast j => exact absurd rfl (hg (.inl ⟨g, j⟩))

/-- The gaps along a corner are on one face. -/
theorem holeGap_joined_corner (k : C × Bool) (i : Fin (S.numEvents k.1 + 1)) :
    EqvGen (fun g g' => S.holeNext g = g')
      (⟨.corner k 0, trivial⟩ : {g // S.IsHoleGap g}) ⟨.corner k i, trivial⟩ := by
  induction i using Fin.induction with
  | zero => exact .refl _
  | succ i ih => exact ih.trans _ _ _ (.symm _ _ (.rel _ _ (by simp [holeNext])))

/-- The gaps along a side are on the face of the corner at its over end. -/
theorem holeGap_joined_side (k : C × Bool) (i : Fin (S.numLetters k + 1)) :
    EqvGen (fun g g' => S.holeNext g = g')
      (⟨.corner k 0, trivial⟩ : {g // S.IsHoleGap g}) ⟨.blackSide k i, trivial⟩ := by
  induction i using Fin.induction with
  | zero => exact .rel _ _ (by simp [holeNext])
  | succ i ih => exact ih.trans _ _ _ (.rel _ _ (by simp [holeNext]))

/-- The corners of one black face have gaps on one cycle. -/
theorem holeGap_joined_face {k l : C × Bool} (h : EqvGen (fun a b => F.under a = b) k l) :
    EqvGen (fun g g' => S.holeNext g = g')
      (⟨.corner k 0, trivial⟩ : {g // S.IsHoleGap g}) ⟨.corner l 0, trivial⟩ := by
  induction h with
  | rel k l hkl =>
    subst hkl
    exact ((S.holeGap_joined_side k (Fin.last _)).trans _ _ _ (.rel _ _ (show S.holeNext _ =
      (⟨.corner (F.under k) (Fin.last _), trivial⟩ : {g // S.IsHoleGap g}) by
      simp [holeNext]))).trans
      _ _ _ (S.holeGap_joined_corner _ _).symm
  | refl => exact .refl _
  | symm k l _ ih => exact ih.symm
  | trans k l j _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- The cycles of the gaps are the black faces. -/
theorem classCount_holeNext :
    classCount (fun g g' => S.holeNext g = g') = F.numBlack := by
  let key : {g // S.IsHoleGap g} → C × Bool := fun g => match g with
    | ⟨.corner k _, _⟩ => k
    | ⟨.blackSide k _, _⟩ => k
    | ⟨.whiteSide _ _, h⟩ => False.elim h
  refine classCount_eq_of_maps key (fun k => ⟨.corner k 0, trivial⟩) ?_
    (fun k l h => S.holeGap_joined_face (.rel _ _ h)) ?_ (fun k => .refl _)
  · rintro ⟨g | g | g, hg⟩ _ rfl
    · rename_i i
      induction i using Fin.cases with
      | zero => simpa [key, holeNext] using EqvGen.refl _
      | succ j => simpa [key, holeNext] using EqvGen.refl _
    · exact hg.elim
    · rename_i i
      induction i using Fin.lastCases with
      | last => exact .rel _ _ (by simp [key, holeNext])
      | cast j => simpa [key, holeNext] using EqvGen.refl _
  · rintro ⟨g | g | g, hg⟩
    · exact S.holeGap_joined_corner g _
    · exact hg.elim
    · exact S.holeGap_joined_side g _

/-- **Chords with parities do not cross** in the black faces. -/
theorem classCount_holeStep_of_parity [Finite C]
    (hparity : ∀ p, ∃ x : S.Gap → ZMod 2,
      x (S.holeAfter p) = x (S.holeBefore p) + 1 ∧
      x (S.holeAfter (S.holeMate p)) = x (S.holeBefore (S.holeMate p)) + 1 ∧
      (∀ g g', S.HoleSeam g g' → x g = x g') ∧
      ∀ q, q ≠ p → q ≠ S.holeMate p → x (S.holeAfter q) = x (S.holeBefore q) ∧
        x (S.holeBefore (S.holeMate q)) = x (S.holeBefore q)) :
    2 * classCount (fun g g' : {g // S.IsHoleGap g} => S.HoleStep g.1 g'.1) =
      Nat.card S.HoleItem + 2 * F.numBlack := by
  have : Finite S.Gap := Finite.of_equiv _ S.gapEquiv.symm
  let σ : Equiv.Perm {g // S.IsHoleGap g} :=
    Equiv.ofBijective S.holeNext (Finite.injective_iff_bijective.1 S.holeNext_injective)
  have hstep : (fun g g' : {g // S.IsHoleGap g} => S.HoleStep g.1 g'.1) = fun g g' =>
      S.HoleSeam g.1 g'.1 ∨ ∃ p, g = S.beforeHole p ∧ g' = σ (S.beforeHole (S.holeMate p)) := by
    ext g g'
    refine or_congr Iff.rfl (exists_congr fun p => and_congr ?_ ?_)
    · rw [← S.beforeHole_val, Subtype.ext_iff]
    · rw [Subtype.ext_iff, show (σ (S.beforeHole (S.holeMate p))).1 = _ from
        S.holeNext_beforeHole _]
  have hcorner : ∀ q : S.HoleItem, EqvGen (fun g g' => σ g = g')
      (⟨.corner (S.holeCorner q) 0, trivial⟩ : {g // S.IsHoleGap g}) (S.beforeHole q) := by
    rintro (⟨k, i⟩ | ⟨k, i⟩)
    · exact S.holeGap_joined_side k i.castSucc
    · exact S.holeGap_joined_corner k i.succ
  rw [hstep, ← S.classCount_holeNext]
  refine two_mul_classCount_step_eq σ S.beforeHole_injective S.holeSeam_iff S.holeMate_mate
    S.holeMate_ne (fun p => (hcorner p).symm.trans _ _ _
      ((S.holeGap_joined_face (S.holeMate_same p)).trans _ _ _ (hcorner _))) fun p => ?_
  obtain ⟨x, h1, h2, hseam, hq⟩ := hparity p
  refine ⟨fun g => x g.1, ?_, ?_, fun g g' h => hseam _ _ h, fun q hqp hqm => ⟨?_, ?_⟩⟩
  · show x (S.holeNext _).1 = x (S.beforeHole p).1 + 1
    rw [S.holeNext_beforeHole, S.beforeHole_val, h1]
  · show x (S.holeNext _).1 = x (S.beforeHole _).1 + 1
    rw [S.holeNext_beforeHole, S.beforeHole_val, h2]
  · show x (S.holeNext _).1 = x (S.beforeHole q).1
    rw [S.holeNext_beforeHole, S.beforeHole_val]
    exact (hq q hqp hqm).1
  · show x (S.beforeHole _).1 = x (S.beforeHole q).1
    rw [S.beforeHole_val, S.beforeHole_val]
    exact (hq q hqp hqm).2

end State

end Canon.Flyping
