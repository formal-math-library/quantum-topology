import Canon.Other.Proofs.Lemmas.Knot.Flyping.FlipNodes
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Pieces
import Canon.Other.Proofs.Lemmas.Knot.Flyping.PushedUnion
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Rigidity

/-!
# The sides of the copies of the arcs of a system

When the excess is as large as it can be, the pieces in the two spheres at a point of an arc that
counts in the code differ. So an arc through events passes between two pieces alternately, and
at the end of a run one of them is the piece of the curve of the leaf. The copy of such an arc is
put on the side whose sign is that of the leaf where the upper piece comes first, with the piece
of the curve before all others, and on the other side elsewhere.

## Main results

* `Canon.Flyping.ArcSystem.PiecePotential.row_eq_zero_of_jump`: an arc without jumps at its ends
  has no row.
* `Canon.Flyping.State.not_pieceStep_of_systemArc`: on an arc that counts in the code the pieces
  in the two spheres differ.
* `Canon.Flyping.Leaf.exists_copySide`: the sides of the copies exist.
-/

namespace Canon.Flyping

open Relation

variable {C : Type} {F : Frame C}

namespace ArcSystem.PiecePotential

open Finset
open scoped Classical

variable [Fintype C] {S : ArcSystem F} {P : Type*} [Fintype P]

/-- An arc at whose ends no piece jumps has no row. -/
theorem row_eq_zero_of_jump (V : S.PiecePotential P) {a : S.Arc}
    (h : ∀ i e, S.arcOf (.inl e) = a → V.jump i (.inl e) = 0) : S.row a = 0 := by
  by_cases ha : S.HasEnd a
  swap
  · exact V.row_eq_zero ha
  obtain ⟨t, t₁, t₂, t₃, -, -⟩ := S.exists_sign
  let s : S.FaceItem → ℤ := fun p => if S.arcOf p = a then t p else 0
  have h₁ : ∀ p, s (S.faceMate p) = -s p := fun p => by
    simp only [s, arcOf_faceMate, t₁]
    split_ifs <;> simp
  have h₂ : ∀ v, s (.inr (S.eventFlip v)) = s (.inr v) := fun v => by
    simp only [s, arcOf_eventFlip, t₂]
  have hzero : ∑ p, s p = 0 := by
    have := Equiv.sum_comp S.faceMate s
    simp only [h₁, sum_neg_distrib] at this
    omega
  have hw : (fun R => ∑ p, if F.blackFace (S.blackCorner p) = R then s p else 0) = 0 := by
    refine V.separates_int _ (by rw [sum_comm]; simpa using hzero) fun j => ?_
    simp only [sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    simp only [sum_ite_eq, mem_univ, if_true]
    have := V.two_mul_sum_mul_hole j h₁ h₂
    rw [Fintype.sum_eq_zero (fun e : S.Endpoint => s (.inl e) * V.jump j (.inl e)) fun e => by
      simp only [s]
      split_ifs with he
      · simp [h j e he]
      · simp] at this
    omega
  funext r
  have hr := congrArg (Int.cast : ℤ → ZMod 2) (congrFun hw (F.blackFace r))
  simp only [Int.cast_sum, Pi.zero_apply, Int.cast_zero] at hr
  refine Eq.trans ?_ hr
  simp only [ArcSystem.row, Nat.card_eq_fintype_card, Fintype.card_subtype, natCast_card_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : S.arcOf p = a ∧ F.blackFace (S.blackCorner p) = F.blackFace r
  · rw [if_pos ⟨hp.1, Quotient.exact hp.2⟩, if_pos hp.2]
    simp only [s, if_pos hp.1]
    rcases t₃ p (hp.1 ▸ ha) with e | e <;> simp [e, ZMod.neg_eq_self_mod_two]
  · rw [if_neg fun h' => hp ⟨h'.1, Quotient.sound h'.2⟩]
    simp only [s]
    split_ifs with h₃ h₄
    · exact absurd ⟨h₄, h₃⟩ hp
    · simp
    · simp

end ArcSystem.PiecePotential

namespace State

variable [Fintype C] {S : State F}

/-- On an arc that counts in the code the pieces in the two spheres differ. -/
theorem not_pieceStep_of_systemArc (hF : F.IsSpherical) (hS : S.IsNonCrossing)
    (he : (F.numBlack : ℤ) - 1 ≤ S.excess) {p : S.FaceItem}
    (hp : S.toArcSystem.systemArc p = true) :
    ¬ EqvGen S.PieceStep (.inl (.inl p)) (.inr (.inl (.inl p))) := by
  intro h
  simp only [ArcSystem.systemArc, decide_eq_true_eq] at hp
  obtain ⟨P, _, V, hV⟩ := exists_piecePotential_jump hF hS he
  refine hp.2 (V.row_eq_zero_of_jump fun i e hea => ?_)
  let Q := Quotient (EqvGen.setoid S.PieceStep)
  let pc : S.TopPoint ⊕ S.Point → Q := fun a => Quotient.mk _ a
  have hstep : ∀ {a b}, S.PieceStep a b → pc a = pc b := fun h => Quotient.sound (.rel _ _ h)
  have key : (pc (.inl (.inl (.inl e))) = pc (.inr (.inl (.inl (.inl e))))) =
      (pc (.inl (.inl p)) = pc (.inr (.inl (.inl p)))) := by
    refine S.toArcSystem.eq_of_arcOf_eq
      (fun q => pc (.inl (.inl q)) = pc (.inr (.inl (.inl q)))) (fun q => ?_) (fun v => ?_) hea
    · rw [hstep (a := .inl (.inl (S.faceMate q))) (b := .inl (.inl q))
          (.inl ⟨S.faceMate q, rfl, by rw [S.faceMate_mate]⟩),
        hstep (a := .inr (.inl (.inl (S.faceMate q)))) (b := .inr (.inl (.inl q)))
          (.inl ⟨S.faceMate q, rfl, by rw [S.faceMate_mate]⟩)]
    · have h1 : ∀ v, pc (.inl (.inl (.inr (S.eventFlip v)))) = pc (.inr (.inl (.inl (.inr v)))) :=
        fun v => by
          refine (hstep (a := .inl (S.holeTop (.inr (S.eventFlip v))))
            (b := .inr (.inl (S.holeBottom (.inr (S.eventFlip v)))))
            ⟨.inr (S.eventFlip v), rfl, rfl⟩).trans ?_
          simp [Marks.holeBottom, Marks.eventFlip_eventFlip]
      have h2 := h1 (S.eventFlip v)
      rw [Marks.eventFlip_eventFlip] at h2
      rw [h1, ← h2]
      exact propext eq_comm
  have hend := hV i (.inl e) (Quotient.exact (key.mpr (Quotient.sound h)))
  simp only [ArcSystem.PiecePotential.jump, ArcSystem.PiecePotential.total]
  omega

end State

namespace Leaf

variable [Fintype C] {S : State F} {L : Leaf S} {T : S.TopRegion} {γ : S.TopNode}

omit [Fintype C] in
/-- The curve of a leaf on one region consists of the points on the boundary of that region. -/
theorem onCurve_iff_node (hL : ∀ g, L.Region g ↔ S.regionAt g = T) (hγ : S.IsBoundary T γ)
    (k : C × Bool) (j : Fin (S.numEvents k.1)) :
    L.OnCurve k j ↔ S.node (.inl (.inr ⟨k, j⟩)) = γ := by
  have h := L.face_apart (.inr ⟨k, j⟩)
  rw [hγ, show L.OnCurve k j ↔ _ from L.face_iff (.inr ⟨k, j⟩)]
  simp only [hL, Marks.before, Marks.after, Sum.elim_inl] at h ⊢
  tauto

/-- **The sides of the copies.** At maximal excess the arcs that count in the code have a side
for their copies beside the pushed system of a leaf on one region. -/
theorem exists_copySide (hF : F.IsSpherical) (hS : S.IsNonCrossing)
    (he : (F.numBlack : ℤ) - 1 ≤ S.excess) (hL : ∀ g, L.Region g ↔ S.regionAt g = T)
    (hγ : S.IsBoundary T γ) : Nonempty (L.CopySide S.toArcSystem.systemArc) := by
  classical
  obtain ⟨σ, hσ⟩ := State.exists_parity hF hS
  let ε : S.Gap → ℤ := fun g => 1 - 2 * σ g
  have hε : S.IsSign ε := hσ
  let τ : ℤ := Quotient.liftOn T ε fun a b hab =>
    congrArg (Quot.lift ε hε.region) (Quot.eqvGen_sound hab)
  have hτ : ∀ {g}, L.Region g → ε g = τ := fun {g} hg => by
    obtain rfl := (hL g).1 hg
    rfl
  have hunit : ∀ g, ε g = 1 ∨ ε g = -1 := fun g =>
    Int.eq_one_or_neg_one_of_mul_eq_one (hε.mul_self g)
  have hτ1 : τ = 1 ∨ τ = -1 := by
    obtain ⟨g, rfl⟩ := Quotient.exists_rep T
    exact hunit g
  let Q := Quotient (EqvGen.setoid S.PieceStep)
  let pc : S.TopPoint ⊕ S.Point → Q := fun a => Quotient.mk _ a
  have hstep : ∀ {a b}, S.PieceStep a b → pc a = pc b := fun h => Quotient.sound (.rel _ _ h)
  let c₀ : Q := pc (.inl γ.out)
  have hcurve : ∀ (k : C × Bool) (j : Fin (S.numEvents k.1)), L.OnCurve k j →
      pc (.inl (.inl (.inr ⟨k, j⟩))) = c₀ := by
    intro k j h
    have hnode : EqvGen (fun a b : S.TopPoint => S.TopStep (.inl a) (.inl b))
        (.inl (.inr ⟨k, j⟩)) γ.out := Quotient.exact (((onCurve_iff_node hL hγ k j).1 h).trans
      (Quotient.out_eq γ).symm)
    exact congrArg (Quot.lift (fun a => pc (.inl a))
      fun a b hab => hstep (a := .inl a) (b := .inl b) hab) (Quot.eqvGen_sound hnode)
  let top : S.FaceItem → Q := fun p => pc (.inl (.inl p))
  let bot : S.FaceItem → Q := fun p => pc (.inr (.inl (.inl p)))
  have hflip : ∀ v, top (.inr (S.eventFlip v)) = bot (.inr v) := fun v => by
    refine (hstep (a := .inl (S.holeTop (.inr (S.eventFlip v))))
      (b := .inr (.inl (S.holeBottom (.inr (S.eventFlip v)))))
      ⟨.inr (S.eventFlip v), rfl, rfl⟩).trans ?_
    simp [bot, Marks.holeBottom, Marks.eventFlip_eventFlip]
  have hne : ∀ p, S.toArcSystem.systemArc p = true → top p ≠ bot p := fun p hp h =>
    State.not_pieceStep_of_systemArc hF hS he hp (Quotient.exact h)
  let rank : Q → ℕ := fun q => if q = c₀ then 0 else Fintype.equivFin Q q + 1
  have hrank : Function.Injective rank := fun q q' h => by
    simp only [rank] at h
    split_ifs at h with h1 h2 h2
    · exact h1.trans h2.symm
    · exact (Fintype.equivFin Q).injective (Fin.ext (by omega))
  let b : S.FaceItem → Bool := fun p => decide (rank (top p) ≤ rank (bot p))
  let target : S.FaceItem → ℤ := fun p => if b p then τ else -τ
  refine ⟨{
    side := fun p => decide (ε (S.faceAfter p) = target p)
    side_faceMate := fun p => ?_
    isArcLabel := S.toArcSystem.isArcLabel_systemArc
    side_eventFlip := fun v hv => ?_
    side_runEnd := fun k j hk hend hsurv => ?_
    not_both := fun k j hk ⟨h1, h2⟩ => ?_ }⟩
  · have e1 : top (S.faceMate p) = top p :=
      hstep (.inl ⟨S.faceMate p, rfl, by rw [S.faceMate_mate]⟩)
    have e2 : bot (S.faceMate p) = bot p :=
      hstep (.inl ⟨S.faceMate p, rfl, by rw [S.faceMate_mate]⟩)
    have e3 : ε (S.faceAfter (S.faceMate p)) = -ε (S.faceAfter p) := by
      rw [hε.face, hε.face, hε.faceMate]
    simp only [target, b, e1, e2, e3]
    rcases hunit (S.faceAfter p) with e | e <;> rcases hτ1 with e' | e' <;>
      simp only [e, e'] <;> split_ifs <;> simp
  · have e1 := hflip v
    have e2 := hflip (S.eventFlip v)
    rw [Marks.eventFlip_eventFlip] at e2
    have e3 : ε (S.faceAfter (.inr (S.eventFlip v))) = -ε (S.faceAfter (.inr v)) := by
      rw [hε.face, hε.face, hε.eventFlip]
    have e4 : rank (top (.inr v)) ≠ rank (bot (.inr v)) := fun h => hne _ hv (hrank h)
    have e5 : b (.inr (S.eventFlip v)) = !b (.inr v) := by
      simp only [b, e1, ← e2]
      by_cases h : rank (top (.inr v)) ≤ rank (bot (.inr v)) <;>
        simp [h] <;> omega
    simp only [target, e3, e5]
    rcases hunit (S.faceAfter (.inr v)) with e | e <;> rcases hτ1 with e' | e' <;>
      rcases Bool.eq_false_or_eq_true (b (.inr v)) with e'' | e'' <;> simp [e, e', e'']
  · have hb := S.band_eq_false j
    have hoff : ¬ L.OnCurve k j ∧ L.OnCurve (k.1, !k.2) j := by
      obtain ⟨c, _ | _⟩ := k <;> simp only [IsRunEnd, survivor] at hend hsurv ⊢ <;>
        simp at hsurv ⊢ <;> tauto
    have hbot : bot (.inr ⟨k, j⟩) = c₀ := (hflip ⟨k, j⟩).symm.trans (hcurve (k.1, !k.2) j hoff.2)
    have htarget : target (.inr ⟨k, j⟩) = -τ := by
      have h0 : top (.inr ⟨k, j⟩) ≠ c₀ := fun h => hne _ hk (h.trans hbot.symm)
      simp [target, b, hbot, rank, h0]
    have hreg : L.Region (.corner k j.castSucc) ↔ L.Region (.corner k j.succ) :=
      not_not.1 ((L.onCurve_iff k j).not.1 hoff.1)
    have hreg' := (L.onCurve_iff (k.1, !k.2) j).1 hoff.2
    have hnot : ∀ i, ¬ (L.Region (.corner k i) ∧ L.Region (.corner (k.1, !k.2) i)) := by
      intro i
      obtain ⟨c, _ | _⟩ := k
      exacts [L.not_both c hb i, fun h => L.not_both c hb i h.symm]
    have hrun : ∀ i, L.InRun k.1 i ↔
        ¬ (L.Region (.corner k i) ↔ L.Region (.corner (k.1, !k.2) i)) := by
      intro i
      obtain ⟨c, _ | _⟩ := k
      exacts [Iff.rfl, not_congr iff_comm]
    have hk0 : ¬ L.Region (.corner k j.castSucc) := fun h => by
      have h1 := hnot j.castSucc
      have h2 := hnot j.succ
      tauto
    show decide (ε (.corner k j.succ) = _) = _
    rw [htarget]
    refine decide_eq_decide.2 ⟨fun h => ⟨hend, ?_⟩, fun ⟨_, h⟩ => ?_⟩
    · rw [hrun]
      intro hiff
      have hT : L.Region (.corner (k.1, !k.2) j.castSucc) := by tauto
      have e1 : ε (.corner (k.1, !k.2) j.castSucc) = τ := hτ hT
      have e2 := hε.corner_flip_open hb j.castSucc
      have e3 := hε.corner_succ k j
      rcases hτ1 with e' | e' <;> omega
    · rw [hrun] at h
      have hT : L.Region (.corner (k.1, !k.2) j.succ) := by tauto
      have e1 : ε (.corner (k.1, !k.2) j.succ) = τ := hτ hT
      have e2 := hε.corner_flip_open hb j.succ
      omega
  · have e1 : top (.inr ⟨k, j⟩) = c₀ := hcurve k j h1
    have e2 : bot (.inr ⟨k, j⟩) = c₀ := (hflip ⟨k, j⟩).symm.trans (hcurve (Frame.flip k) j h2)
    exact hne _ hk (e1.trans e2.symm)

end Leaf

end Canon.Flyping
