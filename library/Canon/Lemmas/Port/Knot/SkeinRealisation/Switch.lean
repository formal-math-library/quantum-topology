import Canon.Lemmas.Port.Notions.Knot.Diagram.Drawing
import Canon.Lemmas.Port.Notions.Knot.Diagram.Smoothing
import Canon.Lemmas.Port.Knot.SkeinRealisation.Height

/-!
# Switching a crossing of a projection

Pushing the upper branch of a crossing below the lower one gives a link whose code is the switched
diagram.
-/

noncomputable section

open scoped ContDiff

namespace Port.LinkDiagram

variable {D : LinkDiagram}

/-- The outgoing slots after a switch, turned back, are those of the exchanged branches. -/
lemma outSlot_switchCrossing (c d : Fin D.numCrossings) (b : Bool) :
    (D.switchCrossing c).outSlot d b
        + (if d = c then (if D.isPositive c then 3 else 1) else 0 : Fin 4) =
      D.outSlot d (if d = c then !b else b) := by
  by_cases h : d = c
  · subst h
    rcases hb : D.isPositive d <;> cases b <;> simp [outSlot, switchCrossing, hb]
  · simp [outSlot, switchCrossing, h]

/-- The incoming slots after a switch, turned back, are those of the exchanged branches. -/
lemma inSlot_switchCrossing (c d : Fin D.numCrossings) (b : Bool) :
    (D.switchCrossing c).inSlot d b
        + (if d = c then (if D.isPositive c then 3 else 1) else 0 : Fin 4) =
      D.inSlot d (if d = c then !b else b) := by
  by_cases h : d = c
  · subst h
    rcases hb : D.isPositive d <;> cases b <;> simp [inSlot, switchCrossing, hb]
  · simp [inSlot, switchCrossing, h]

/-- The branch of the switched crossing that comes from a branch of the old one. -/
def switchVisit (c : Fin D.numCrossings) (x : Fin D.numCrossings × Bool) :
    Fin D.numCrossings × Bool :=
  (x.1, if x.1 = c then !x.2 else x.2)

/-- Exchanging the branches of a crossing twice changes nothing. -/
lemma switchVisit_involutive (c : Fin D.numCrossings) :
    Function.Involutive (switchVisit c) := fun x => by
  by_cases h : x.1 = c <;> simp [switchVisit, h]; exact Prod.ext h.symm rfl

variable {L : Link}

/-- A crossing of a projection is switched by new heights on the component of its upper branch:
the link with these heights, the other components unchanged, projects to the switched diagram,
the branches at the crossing exchanged. -/
theorem Visits.exists_switchCrossing (V : D.Visits L) (c : Fin D.numCrossings) :
    ∃ (f : Fin L.numComponents → ℝ → ℝ) (hf : ∀ k, ContDiff ℝ ∞ (f k))
      (hp : ∀ k, Function.Periodic (f k) 1) (hsep : L.SeparatesDoublePoints f)
      (V' : (D.switchCrossing c).Visits (L.withHeight V.generic f hf hp hsep)),
      (∀ k ≠ (V.strand (c, true)).1, ∀ t, f k t = L.curve k t 2) ∧
        ∀ x, V'.strand x = V.strand (switchVisit c x) := by
  obtain ⟨hg, strand, hinj, hrange, hmeets, hhigher, hpositive, hedge, hfree⟩ := V
  have hcross := fun d => And.intro (hmeets d) (And.intro (hhigher d) (hpositive d))
  have hmem : ∀ x, (strand x).2 ∈ Set.Ico (0 : ℝ) 1 ∧ L.IsDoublePoint (strand x) := fun x =>
    (hrange _).1 ⟨x, rfl⟩
  set i := (strand (c, true)).1 with hi
  -- the other visits of the component of the upper branch
  let F : Set ℝ := (fun x => (strand x).2) ''
    {x | x ≠ (c, true) ∧ (strand x).1 = i}
  obtain ⟨β, hβs, hβp, hβ1, hβ0⟩ := exists_periodic_bump (F := F) (Set.toFinite _)
    (s := (strand (c, true)).2) (by
      rintro _ ⟨x, ⟨hne, hxi⟩, rfl⟩ ⟨k, hk⟩
      have h₁ := (hmem x).1
      have h₂ := (hmem (c, true)).1
      simp only [Set.mem_Ico] at h₁ h₂
      have : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
      have : ((-1 : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith
      rw [Int.cast_lt] at *
      obtain rfl : k = 0 := by omega
      exact hne (hinj (Prod.ext hxi (by simpa using hk))))
  set zo := L.curve i (strand (c, true)).2 2
  set zu := L.curve (strand (c, false)).1 (strand (c, false)).2 2
  let f : Fin L.numComponents → ℝ → ℝ := fun k r =>
    L.curve k r 2 + if k = i then (zu - zo - 1) * β r else 0
  have hfo : f i (strand (c, true)).2 = zu - 1 := by simp [f, hβ1, zo]; ring
  have hfother : ∀ x, x ≠ (c, true) →
      f (strand x).1 (strand x).2 = L.curve (strand x).1 (strand x).2 2 := by
    intro x hx
    by_cases hk : (strand x).1 = i
    · simp [f, hk, hβ0 _ ⟨x, ⟨hx, hk⟩, rfl⟩]
    · simp [f, hk]
  have hsep : L.SeparatesDoublePoints f := by
    intro p q hp hq hsh hfq
    by_contra hne
    have hdp : ∀ p q : Fin L.numComponents × ℝ, p.2 ∈ Set.Ico (0 : ℝ) 1 →
        q.2 ∈ Set.Ico (0 : ℝ) 1 → p ≠ q → L.shadow p.1 p.2 = L.shadow q.1 q.2 →
        ∃ x, strand x = p := by
      intro p q hp hq hne hsh
      refine (hrange p).2 ⟨hp, q, hq, fun ⟨h, k, hk⟩ => ?_, hsh.symm⟩
      have : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hp.2, hq.1]
      have : ((-1 : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith [hp.1, hq.2]
      rw [Int.cast_lt] at *
      obtain rfl : k = 0 := by omega
      exact hne (Prod.ext h.symm (by simpa using hk))
    obtain ⟨x, rfl⟩ := hdp p q hp hq hne hsh
    obtain ⟨y, rfl⟩ := hdp q _ hq hp (Ne.symm hne) hsh.symm
    -- the only other branch over a crossing is its partner
    have hy : y = (x.1, !x.2) := by
      have hx : L.shadow (strand x).1 (strand x).2 =
          L.shadow (strand (x.1, !x.2)).1 (strand (x.1, !x.2)).2 := by
        obtain ⟨d, b⟩ := x
        cases b <;> simp [(hcross d).1]
      rcases hg.double (strand x) (strand y) (strand (x.1, !x.2)) hp hq (hmem _).1 hsh hx with
        h | h | h
      · exact absurd h hne
      · exact absurd (congrArg Prod.snd (hinj h)) (by simp)
      · exact hinj h
    subst hy
    obtain ⟨d, b⟩ := x
    by_cases hd : d = c
    · subst hd
      have hu := hfother (d, false) (by simp)
      have ho : f (strand (d, true)).1 (strand (d, true)).2 =
          L.curve (strand (d, false)).1 (strand (d, false)).2 2 - 1 := hfo
      cases b <;> simp only [Bool.not_false, Bool.not_true] at hfq <;> linarith
    · rw [hfother _ (by simp [hd]), hfother _ (by simp [hd])] at hfq
      have := (hcross d).2.1
      cases b <;> simp at hfq <;> linarith
  have hfs : ∀ k, ContDiff ℝ ∞ (f k) := fun k => by
    refine (contDiff_euclidean.1 (L.smooth k) 2).add ?_
    split_ifs
    · exact contDiff_const.mul hβs
    · exact contDiff_const
  have hfp : ∀ k, Function.Periodic (f k) 1 := fun k r => by
    simp [f, L.periodic k r, hβp r]
  have hσ := switchVisit_involutive c
  suffices h : (D.switchCrossing c).IsProjectionVia (L.withHeight hg f hfs hfp hsep)
      fun x => strand (switchVisit c x) from
    ⟨f, hfs, hfp, hsep,
      ⟨Link.isGeneric_withHeight, _, h.1, h.2.1, fun d => (h.2.2.1 d).1,
        fun d => (h.2.2.1 d).2.1, fun d => (h.2.2.1 d).2.2, h.2.2.2.1, h.2.2.2.2⟩,
      fun k hk t => by simp [f, show k ≠ i from hk], fun _ => rfl⟩
  refine ⟨hinj.comp hσ.injective, fun p => ?_,
    fun (d : Fin D.numCrossings) => ?_, fun (d : Fin D.numCrossings) b => ?_, ?_⟩
  · exact ((Iff.of_eq (congrArg (p ∈ ·) (hσ.surjective.range_comp strand))).trans
      (hrange p)).trans (and_congr_right fun _ => (Link.isDoublePoint_withHeight (L := L) p).symm)
  · obtain ⟨h₁, h₂, h₃⟩ := hcross d
    simp only [switchVisit, Link.shadow_withHeight,
      Link.withHeight_apply_two, switchCrossing]
    by_cases hd : d = c
    · subst hd
      simp only [if_true, Bool.not_true, Bool.not_false]
      refine ⟨h₁.symm, ?_, ?_⟩
      · rw [hfother (d, false) (by simp)]
        exact hfo.trans_lt (sub_one_lt zu)
      · have hne := hg.transverse (strand (d, true)) (strand (d, false)) (hmem _).1 (hmem _).1
          (hinj.ne fun h => by simpa using congrArg Prod.snd h) h₁
        have hanti : ∀ u v : ℝ × ℝ, Link.planeCross v u = -Link.planeCross u v :=
          fun u v => by simp [Link.planeCross]; ring
        rw [hanti, Left.neg_pos_iff, Bool.not_eq_true', ← Bool.not_eq_true, h₃, not_lt]
        exact ⟨fun h => lt_of_le_of_ne h hne, le_of_lt⟩
    · simp only [hd, if_false]
      refine ⟨h₁, ?_, h₃⟩
      rw [hfother _ (by simp [hd]), hfother _ (by simp [hd])]
      exact h₂
  · obtain ⟨c', b', he, h₂⟩ := hedge d (switchVisit c (d, b)).2
    refine ⟨c', (switchVisit c (c', b')).2, ?_, ?_⟩
    · let k : Fin D.numCrossings → Fin 4 :=
        fun d => if d = c then (if D.isPositive c then 3 else 1) else 0
      show (D.rotateSlots k).symm (D.edge (D.rotateSlots k (d, (D.switchCrossing c).outSlot d b))) =
        (c', (D.switchCrossing c).inSlot c' (switchVisit c (c', b')).2)
      rw [Equiv.symm_apply_eq]
      show D.edge (d, (D.switchCrossing c).outSlot d b + k d) =
        (c', (D.switchCrossing c).inSlot c' (switchVisit c (c', b')).2 + k c')
      refine ((congrArg (fun x => D.edge (d, x)) (outSlot_switchCrossing c d b)).trans he).trans ?_
      refine Prod.ext rfl ((inSlot_switchCrossing c c' _).trans (congrArg (D.inSlot c') ?_)).symm
      exact congrArg Prod.snd (hσ (c', b'))
    · have key : strand (switchVisit c (c', (switchVisit c (c', b')).2)) = strand (c', b') :=
        congrArg strand (hσ (c', b'))
      obtain ⟨e₁, δ, e₂, e₃, ⟨m, hm⟩, e₅⟩ := h₂
      exact ⟨(congrArg Prod.fst key).trans e₁, δ, e₂, e₃,
        ⟨m, hm.trans (congrArg (fun p => Prod.snd p + (m : ℝ)) key).symm⟩,
        fun u hu h => e₅ u hu ((Link.isDoublePoint_withHeight (L := L) _).1 h)⟩
  · refine hfree.trans (Nat.card_congr (Equiv.subtypeEquivRight fun k => ?_))
    exact hσ.surjective.forall

/-- A crossing of a projection can be switched: a link in general position with the same shadow
projects to the switched diagram. -/
theorem IsProjectionOf.exists_switchCrossing (hD : D.IsProjectionOf L)
    (c : Fin D.numCrossings) : ∃ L' : Link, (D.switchCrossing c).IsProjectionOf L' :=
  let ⟨V⟩ := hD.nonempty_visits
  let ⟨_, _, _, _, V', _⟩ := V.exists_switchCrossing c
  ⟨_, V'.isProjectionOf⟩

end Port.LinkDiagram
