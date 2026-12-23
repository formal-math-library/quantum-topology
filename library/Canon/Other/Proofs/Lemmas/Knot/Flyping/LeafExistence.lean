import Canon.Other.Proofs.Lemmas.Knot.Flyping.FlipNodes
import Canon.Other.Proofs.Lemmas.Knot.Flyping.LeafRegion
import Canon.Other.Proofs.Lemmas.Knot.Flyping.PushedState

/-!
# Every state with a curve has a leaf

A region of the upper sphere with one curve on its boundary is a leaf: its two sides differ at
each point of that curve, and on the vertical arc of a crossing it lies on one side at most
exactly when the crossing is open.

## Main results

* `Canon.Flyping.State.exists_leaf_region`
* `Canon.Flyping.Leaf.size_pushed_add_lt`: a flip lowers the size plus the open crossings.
-/

namespace Canon.Flyping.State

variable {C : Type} {F : Frame C} [Fintype C] (S : State F)

/-- A state with a curve in the upper sphere has a leaf, the gaps of one region with the curve on
its boundary. -/
theorem exists_leaf_region (hF : F.IsSpherical) (hS : S.IsNonCrossing) [Nonempty S.TopPoint] :
    ∃ (T : S.TopRegion) (γ : S.TopNode) (L : Leaf S),
      S.IsBoundary T γ ∧ ∀ g, L.Region g ↔ S.regionAt g = T := by
  obtain ⟨T, γ, hγ⟩ := S.exists_leaf hF hS
  refine ⟨T, γ,
    { Region := fun g => S.regionAt g = T
      Curve := fun a => (⟦a⟧ : S.TopNode) = γ
      region_step := fun g g' h => by rw [show S.regionAt g = S.regionAt g' from
        Quotient.sound (.rel _ _ h)]
      curve_step := fun p q h => by rw [show (⟦p⟧ : S.TopNode) = ⟦q⟧ from
        Quotient.sound (.rel _ _ h)]
      curve_nonempty := ?_
      face_iff := fun p => ?_
      hole_iff := fun q => ?_
      face_apart := fun p h => S.regionAt_before_ne_after hF hS (.inl p) (h.1.trans h.2.symm)
      not_both := fun c hc i h => S.regionAt_corner_ne hF hS c hc i (h.1.trans h.2.symm)
      band_iff := fun c hc i => ?_ }, hγ, fun g => Iff.rfl⟩
  · exact Quotient.inductionOn γ fun a => ⟨a, rfl⟩
  · have := S.regionAt_before_ne_after hF hS (.inl p)
    show S.node (.inl p) = γ ↔ _
    rw [hγ]
    simp only [Marks.before, Marks.after, Sum.elim_inl] at this ⊢
    grind
  · have := S.regionAt_before_ne_after hF hS (.inr q)
    show S.node (.inr q) = γ ↔ _
    rw [hγ]
    simp only [Marks.before, Marks.after, Sum.elim_inr] at this ⊢
    grind
  · have h0 := S.numEvents_eq_zero c hc
    obtain rfl : i = 0 := Fin.ext (by have := i.isLt; simp only [Fin.val_zero] at this ⊢; omega)
    rw [S.regionAt_corner_of_band c hc]

end Canon.Flyping.State

namespace Canon.Flyping.Leaf

variable {C : Type} {F : Frame C} [Finite C] {S : State F} (L : Leaf S)

/-- A flip lowers the size plus the number of open crossings: when no endpoint or event is on the
curve, an edge without endpoints is crossed by it and its crossing becomes a band. -/
theorem size_pushed_add_lt :
    L.pushed.size + Nat.card {c // L.pushed.band c = false} <
      S.size + Nat.card {c // S.band c = false} := by
  classical
  have hband : ∀ c, L.pushed.band c = false → S.band c = false ∧ ¬ L.BecomesBand c := by
    intro c hc
    have hb : ¬ L.BecomesBand c := of_decide_eq_false hc
    exact ⟨Bool.eq_false_iff.2 fun h => hb (.inl h), hb⟩
  have hopen : Nat.card {c // L.pushed.band c = false} ≤ Nat.card {c // S.band c = false} :=
    Nat.card_le_card_of_injective (fun c => ⟨c.1, (hband c.1 c.2).1⟩)
      fun a b h => Subtype.ext (congrArg (fun c : {c // S.band c = false} => c.1) h)
  by_cases hp : ∃ p, L.Curve (.inl p)
  · obtain ⟨p, hp⟩ := hp
    exact Nat.add_lt_add_of_lt_of_le (L.card_faceItem_pushedSystem_lt hp) hopen
  · obtain ⟨a | ⟨e, i⟩, ha⟩ := L.curve_nonempty
    · exact absurd ⟨a, ha⟩ hp
    push Not at hp
    have hi : ¬ (i : ℕ) + 1 < S.listLength e := fun h => by
      have hlink : S.TopStep (.inl (.inr ⟨e, i⟩)) (S.listPoint e ⟨i + 1, h⟩) :=
        .inr (.inl (.rung ⟨e, i⟩ h))
      simp only [Marks.listPoint, Nat.succ_ne_zero] at hlink
      split at hlink
      · exact hp _ ((L.curve_step _ _ hlink).1 ha)
      · exact hp _ ((L.curve_step _ _ hlink).1 ha)
    have hb : S.band e.1 = false := by
      refine Bool.eq_false_iff.2 fun hb => hi ?_
      have := i.isLt
      have := S.numLetters_of_band hb
      have hl : S.listLength e = 1 + S.numEnds e := by simp [Marks.listLength, hb]
      omega
    have hm : S.numEnds e = 0 := by
      by_contra h0
      have := i.isLt
      have := S.numLetters_of_open hb
      rw [if_neg h0] at this
      exact hi (by rw [S.listLength_open hb]; omega)
    have hl : S.numLetters e = 1 := by rw [S.numLetters_of_open hb, if_pos hm]
    have hlast : (Marks.Gap.blackSide e i.succ : S.Gap) = .blackSide e (Fin.last _) := by
      congr; have := i.isLt; exact Fin.ext (by simp; omega)
    have hzero : (Marks.Gap.blackSide e i.castSucc : S.Gap) = .blackSide e 0 := by
      congr; have := i.isLt; exact Fin.ext (by simp; omega)
    have hside : (Marks.Gap.whiteSide e (Fin.last _) : S.Gap) =
        .whiteSide (Frame.flip (Frame.flip e)) 0 := by
      rw [S.whiteSide_flip_flip e]; congr; exact Fin.ext (by simp [hm])
    have hrun : L.InRun e.1 0 := by
      have h := (L.hole_iff (.inl ⟨e, i⟩)).1 ha
      simp only [Marks.holeBefore, Marks.holeAfter, hlast, hzero] at h
      rw [← L.region_step _ _ (.inr (.inl (.inl (.over e)))),
        L.region_step _ _ (.inr (.inr (.last e))), hside,
        L.region_step _ _ (.inl (.inl (.over (Frame.flip e))))] at h
      obtain ⟨c, b⟩ := e
      cases b
      · exact h
      · exact fun h' => h h'.symm
    have hbecome : L.BecomesBand e.1 := .inr ⟨hrun, Finset.filter_eq_empty_iff.2 fun j _ he =>
      he (iff_of_false (hp _) (hp _))⟩
    refine Nat.add_lt_add_of_le_of_lt L.size_pushed_le ?_
    have := Fintype.ofFinite C
    simp only [Nat.card_eq_fintype_card]
    refine Fintype.card_lt_of_injective_of_notMem
      (fun c => (⟨c.1, (hband c.1 c.2).1⟩ : {c // S.band c = false}))
      (fun a b h => Subtype.ext (congrArg (fun c : {c // S.band c = false} => c.1) h))
      (b := ⟨e.1, hb⟩) ?_
    rintro ⟨c, hc⟩
    exact (hband c.1 c.2).2 ((congrArg Subtype.val hc).symm ▸ hbecome)

end Canon.Flyping.Leaf
