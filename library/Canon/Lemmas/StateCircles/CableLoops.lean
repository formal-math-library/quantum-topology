import Canon.Lemmas.StateCircles.CableRuns

/-!
# The closed curve formed by two capped copies of a cut cable

In the setting of `Canon.Lemmas.StateCircles.CableRuns`: the strands of the closed-up
`(k + 2)`-th cable that do not meet the smaller cable.  The copies `j` and `j + 1`, joined by the
cap at `d₀`, form such a strand exactly when the pairing also joins their other ends, and there
is no other.

* `StateCircles.Cable.card_strands_not_meeting_embed`: the count.
-/

namespace StateCircles

namespace Cable

open TemperleyLiebB Sum

variable {H : Type*} {α a b : H → H} {t : H → Bool} (h : IsBase α a b t) {out : H → Bool}
  (ho_α : ∀ d, out (α d) = !out d) (ho_ab : ∀ d, out (a (b d)) = !out d) {k j : ℕ} (hj : j ≤ k)
  (d₀ : H) (κ : Fin (k + 2) ⊕ Fin (k + 2) → Fin (k + 2) ⊕ Fin (k + 2))

include h in
/-- The darts of a row of a grid lie on one strand. -/
theorem circleSetoid_row (d : H) (R S S' : Fin (k + 2)) :
    circleSetoid (cutEdge α a b t out (k + 2) d₀ κ) (pairA a (k + 2) ∘ pairB b (k + 2))
      (d, R, S) (d, R, S') := by
  have key : ∀ (c : ℕ) (hc : c < k + 2),
      circleSetoid (cutEdge α a b t out (k + 2) d₀ κ) (pairA a (k + 2) ∘ pairB b (k + 2))
        (d, R, ⟨c, hc⟩) (d, R, ⟨0, Nat.succ_pos _⟩) := by
    intro c
    induction c with
    | zero => exact fun _ => Setoid.refl' _ _
    | succ c ih =>
      intro hc
      have hne : (((d, R, ⟨c + 1, hc⟩) : H × Fin (k + 2) × Fin (k + 2)).2.2 : ℕ) ≠ 0 :=
        Nat.succ_ne_zero c
      have e1 : strandPerm h (k + 2) (d, R, ⟨c + 1, hc⟩) = (d, R, ⟨c, by omega⟩) :=
        strandPerm_of_ne_zero h (k + 2) d R _ hne
      have e2 : (pairA a (k + 2) ∘ pairB b (k + 2))
          (cutEdge α a b t out (k + 2) d₀ κ (d, R, ⟨c + 1, hc⟩)) = (d, R, ⟨c, by omega⟩) := by
        rw [cutEdge_of_ne_zero (k + 2) d₀ κ _ hne, ← e1, strandPerm_apply]
        rfl
      have r1 := circleSetoid_apply_left (cutEdge α a b t out (k + 2) d₀ κ)
        (pairA a (k + 2) ∘ pairB b (k + 2)) (d, R, ⟨c + 1, hc⟩)
      have r2 := circleSetoid_apply_right (cutEdge α a b t out (k + 2) d₀ κ)
        (pairA a (k + 2) ∘ pairB b (k + 2))
        (cutEdge α a b t out (k + 2) d₀ κ (d, R, ⟨c + 1, hc⟩))
      rw [e2] at r2
      exact Setoid.trans' _ (Setoid.trans' _ r1 r2) (ih (by omega))
  exact Setoid.trans' _ (key S S.isLt) (Setoid.symm' _ (key S' S'.isLt))

include h hj in
/-- Every dart that is not on the rows of the two copies lies on a strand of the smaller cable. -/
theorem exists_circleSetoid_embed (x : H × Fin (k + 2) × Fin (k + 2))
    (hx : ¬ RailRow t out k j x) :
    ∃ x', circleSetoid (cutEdge α a b t out (k + 2) d₀ κ) (pairA a (k + 2) ∘ pairB b (k + 2))
      x (embed a t out k j x') := by
  obtain ⟨d, R, S⟩ := x
  have h1 : (R : ℕ) ≠ railPos t out k j d := fun e => hx (Or.inl e)
  have h2 : (R : ℕ) ≠ railPos t out k j d + 1 := fun e => hx (Or.inr e)
  obtain ⟨r, hr⟩ := exists_skipTwo_eq (railPos_le hj d) h1 h2
  refine ⟨(d, r, ⟨0, r.pos⟩), ?_⟩
  show circleSetoid _ _ (d, R, S)
    (d, skipTwo (railPos t out k j d) r, skipTwo (railPos t out k j (a d)) ⟨0, r.pos⟩)
  rw [hr]
  exact circleSetoid_row h d₀ κ d R S _

include h ho_α ho_ab hj in
/-- The arcs of the cable stay on the rows of the two copies. -/
theorem railRow_edge (x : H × Fin (k + 2) × Fin (k + 2)) :
    RailRow t out k j (edge α a b t (k + 2) x) ↔ RailRow t out k j x := by
  rw [railRow_iff hj, railRow_iff hj]
  obtain ⟨d, r, s⟩ := x
  by_cases hs : (s : ℕ) = 0
  · have e : edge α a b t (k + 2) (d, r, s) = (α d, flip α t (k + 2) d r, s) := dif_pos hs
    rw [e]
    show (strandIdx t out (k + 2) (α d) (flip α t (k + 2) d r) : ℕ) = j ∨
      (strandIdx t out (k + 2) (α d) (flip α t (k + 2) d r) : ℕ) = j + 1 ↔ _
    rw [strandIdx_flip (k + 2) ho_α]
  · have e : edge α a b t (k + 2) (d, r, s) = (a (b d), r.rev,
        ⟨k + 2 - s, Nat.sub_lt s.pos (Nat.pos_of_ne_zero hs)⟩) := dif_neg hs
    rw [e]
    show (strandIdx t out (k + 2) (a (b d)) r.rev : ℕ) = j ∨
      (strandIdx t out (k + 2) (a (b d)) r.rev : ℕ) = j + 1 ↔ _
    rw [strandIdx_ab_rev h (k + 2) ho_ab]

include hj in
/-- The ends of the copies `j` and `j + 1` are the free ends on their rows. -/
theorem railRow_cutDart (q : Fin (k + 2) ⊕ Fin (k + 2)) :
    RailRow t out k j (cutDart α t out (k + 2) d₀ q) ↔
      Sum.elim Fin.val Fin.val q = j ∨
        Sum.elim Fin.val Fin.val q = j + 1 := by
  rw [railRow_iff hj]
  rcases q with i | i
  · show (strandIdx t out (k + 2) d₀ (strandIdx t out (k + 2) d₀ i) : ℕ) = j ∨
      (strandIdx t out (k + 2) d₀ (strandIdx t out (k + 2) d₀ i) : ℕ) = j + 1 ↔ _
    rw [strandIdx_strandIdx]
    rfl
  · show (strandIdx t out (k + 2) (α d₀) (strandIdx t out (k + 2) (α d₀) i) : ℕ) = j ∨
      (strandIdx t out (k + 2) (α d₀) (strandIdx t out (k + 2) (α d₀) i) : ℕ) = j + 1 ↔ _
    rw [strandIdx_strandIdx]
    rfl

section Rails

variable (hκ : ∀ p, κ (κ p) = p) (hκne : ∀ p, κ p ≠ p)
  (hcap : κ (inl ⟨j, by omega⟩) = inl ⟨j + 1, by omega⟩)

include h ho_α ho_ab hκ hcap in
/-- When the pairing joins the far ends of the two copies as well, the rewired arcs stay on the
rows of the two copies. -/
theorem railRow_cutEdge (hcl : κ (inr ⟨j, by omega⟩) = inr ⟨j + 1, by omega⟩)
    (x : H × Fin (k + 2) × Fin (k + 2)) :
    RailRow t out k j (cutEdge α a b t out (k + 2) d₀ κ x) ↔ RailRow t out k j x := by
  by_cases hx : ∃ q, cutDart α t out (k + 2) d₀ q = x
  · obtain ⟨q, rfl⟩ := hx
    have e : cutEdge α a b t out (k + 2) d₀ κ (cutDart α t out (k + 2) d₀ q) =
        cutDart α t out (k + 2) d₀ (κ q) := rewire_att _ (cutDart_injective h (k + 2) d₀) κ q
    rw [e, railRow_cutDart hj, railRow_cutDart hj]
    have hj0 : j < k + 2 := by omega
    have hj1 : j + 1 < k + 2 := by omega
    have hcap' : κ (inl ⟨j + 1, by omega⟩) = inl ⟨j, by omega⟩ := by rw [← hcap, hκ]
    have hcl' : κ (inr ⟨j + 1, by omega⟩) = inr ⟨j, by omega⟩ := by rw [← hcl, hκ]
    have key : ∀ q : Fin (k + 2) ⊕ Fin (k + 2),
        (Sum.elim Fin.val Fin.val q = j ∨
          Sum.elim Fin.val Fin.val q = j + 1) →
        (Sum.elim Fin.val Fin.val (κ q) = j ∨
          Sum.elim Fin.val Fin.val (κ q) = j + 1) := by
      rintro (i | i) (hi | hi)
      · obtain rfl : i = ⟨j, hj0⟩ := Fin.ext hi
        rw [hcap]
        exact Or.inr rfl
      · obtain rfl : i = ⟨j + 1, hj1⟩ := Fin.ext hi
        rw [hcap']
        exact Or.inl rfl
      · obtain rfl : i = ⟨j, hj0⟩ := Fin.ext hi
        rw [hcl]
        exact Or.inr rfl
      · obtain rfl : i = ⟨j + 1, hj1⟩ := Fin.ext hi
        rw [hcl']
        exact Or.inl rfl
    constructor
    · intro hq
      have := key (κ q) hq
      rwa [hκ] at this
    · exact key q
  · have e : cutEdge α a b t out (k + 2) d₀ κ x = edge α a b t (k + 2) x :=
      rewire_of_forall_ne _ κ fun q hq => hx ⟨q, hq⟩
    rw [e, railRow_edge h ho_α ho_ab hj]

variable {Q : ℕ} (hQ : 0 < Q) (hlast : (baseStrandPerm h ^ (Q - 1)) (a (b d₀)) = α d₀)
  (hinj : ∀ q q', q < Q → q' < Q →
    (baseStrandPerm h ^ q) (a (b d₀)) = (baseStrandPerm h ^ q') (a (b d₀)) → q = q')
  (hsurj : ∀ d, out d = out (a (b d₀)) → ∃ q < Q, (baseStrandPerm h ^ q) (a (b d₀)) = d)

include ho_α ho_ab hlast hinj hsurj hcap in
/-- The darts on the rows of the two copies all lie on one strand. -/
theorem circleSetoid_rail (x : H × Fin (k + 2) × Fin (k + 2)) (hx : RailRow t out k j x) :
    circleSetoid (cutEdge α a b t out (k + 2) d₀ κ) (pairA a (k + 2) ∘ pairB b (k + 2)) x
      (rail h (k + 2) out d₀ ⟨j, by omega⟩ 0) := by
  have hfw : ∀ (j₁ : Fin (k + 2)), (j₁ : ℕ) = j ∨ (j₁ : ℕ) = j + 1 → ∀ i, i < Q * (k + 2) →
      circleSetoid (cutEdge α a b t out (k + 2) d₀ κ) (pairA a (k + 2) ∘ pairB b (k + 2))
        (rail h (k + 2) out d₀ j₁ 0) (rail h (k + 2) out d₀ j₁ i) := fun j₁ hj₁ i hi =>
    (passes_rail_forward h ho_α ho_ab hj d₀ κ hlast hinj j₁ hj₁ i hi).circleSetoid_rel
  have hopp : ∀ y, circleSetoid (cutEdge α a b t out (k + 2) d₀ κ)
      (pairA a (k + 2) ∘ pairB b (k + 2)) y (pairA a (k + 2) (pairB b (k + 2) y)) := fun y =>
    circleSetoid_apply_right _ _ y
  have h01 : circleSetoid (cutEdge α a b t out (k + 2) d₀ κ)
      (pairA a (k + 2) ∘ pairB b (k + 2)) (rail h (k + 2) out d₀ ⟨j, by omega⟩ 0)
      (rail h (k + 2) out d₀ ⟨j + 1, by omega⟩ 0) := by
    have r1 := hopp (rail h (k + 2) out d₀ ⟨j, by omega⟩ 0)
    have r2 := circleSetoid_apply_left (cutEdge α a b t out (k + 2) d₀ κ)
      (pairA a (k + 2) ∘ pairB b (k + 2))
      (pairA a (k + 2) (pairB b (k + 2) (rail h (k + 2) out d₀ ⟨j, by omega⟩ 0)))
    have e : cutEdge α a b t out (k + 2) d₀ κ
        (pairA a (k + 2) (pairB b (k + 2) (rail h (k + 2) out d₀ ⟨j, by omega⟩ 0))) =
        pairA a (k + 2) (pairB b (k + 2) (rail h (k + 2) out d₀ ⟨j + 1, by omega⟩ 0)) := by
      rw [rail_zero h (k + 2) ho_ab, rail_zero h (k + 2) ho_ab, pairA_pairB_pairA_pairB h,
        pairA_pairB_pairA_pairB h]
      exact (rewire_att _ (cutDart_injective h (k + 2) d₀) κ (inl ⟨j, by omega⟩)).trans
        (congrArg (cutDart α t out (k + 2) d₀) hcap)
    rw [e] at r2
    exact Setoid.trans' _ (Setoid.trans' _ r1 r2)
      (Setoid.symm' _ (hopp (rail h (k + 2) out d₀ ⟨j + 1, by omega⟩ 0)))
  rw [railRow_iff hj] at hx
  rcases hx with hx | hx
  · have hx' : strandIdx t out (k + 2) x.1 x.2.1 = ⟨j, by omega⟩ := Fin.ext hx
    obtain ⟨i, hi, e | e⟩ := exists_rail_eq h (k + 2) ho_ab d₀ hsurj _ x hx'
    · rw [e]
      exact Setoid.symm' _ (hfw _ (Or.inl rfl) i hi)
    · rw [e]
      exact Setoid.trans' _ (Setoid.symm' _ (hopp _)) (Setoid.symm' _ (hfw _ (Or.inl rfl) i hi))
  · have hx' : strandIdx t out (k + 2) x.1 x.2.1 = ⟨j + 1, by omega⟩ := Fin.ext hx
    obtain ⟨i, hi, e | e⟩ := exists_rail_eq h (k + 2) ho_ab d₀ hsurj _ x hx'
    · rw [e]
      exact Setoid.trans' _ (Setoid.symm' _ (hfw _ (Or.inr rfl) i hi)) (Setoid.symm' _ h01)
    · rw [e]
      exact Setoid.trans' _ (Setoid.trans' _ (Setoid.symm' _ (hopp _))
        (Setoid.symm' _ (hfw _ (Or.inr rfl) i hi))) (Setoid.symm' _ h01)

include ho_α ho_ab hQ hlast hinj hsurj hκ hκne hcap in
/-- **The strands of the larger cable that do not meet the smaller one.**  There is one, formed
by the copies `j` and `j + 1`, when the pairing joins their far ends, and none otherwise. -/
theorem card_strands_not_meeting_embed :
    Nat.card (Quotient ((circleSetoid (cutEdge α a b t out (k + 2) d₀ κ)
        (pairA a (k + 2) ∘ pairB b (k + 2))).comap
      (Subtype.val : {x // ∀ x', ¬ circleSetoid (cutEdge α a b t out (k + 2) d₀ κ)
        (pairA a (k + 2) ∘ pairB b (k + 2)) x (embed a t out k j x')} →
          H × Fin (k + 2) × Fin (k + 2)))) =
      if κ (inr ⟨j, by omega⟩) = inr ⟨j + 1, by omega⟩ then 1 else 0 := by
  have hrail := circleSetoid_rail h ho_α ho_ab hj d₀ κ hcap hlast hinj hsurj
  have hj0 : j < k + 2 := by omega
  have hj1 : j + 1 < k + 2 := by omega
  by_cases hcl : κ (inr ⟨j, by omega⟩) = inr ⟨j + 1, by omega⟩
  · rw [if_pos hcl]
    have hsat : (circleSetoid (cutEdge α a b t out (k + 2) d₀ κ)
        (pairA a (k + 2) ∘ pairB b (k + 2))).IsSaturated {x | RailRow t out k j x} :=
      isSaturated_circleSetoid
        (fun x => (railRow_cutEdge h ho_α ho_ab hj d₀ κ hκ hcap hcl x).symm)
        (fun x => (railRow_pairA_pairB h ho_ab hj x).symm)
    have hmem : ∀ x, RailRow t out k j x → ∀ x', ¬ circleSetoid
        (cutEdge α a b t out (k + 2) d₀ κ) (pairA a (k + 2) ∘ pairB b (k + 2)) x
        (embed a t out k j x') := by
      intro x hx x'
      refine hsat.not_rel hx ?_
      have := (mem_range_embed (a := a) (t := t) (out := out) hj (embed a t out k j x')).1
        ⟨x', rfl⟩
      exact fun hr => this (Or.inl hr)
    rw [Nat.card_eq_one_iff_unique]
    constructor
    · constructor
      intro p q
      induction p using Quotient.inductionOn with | _ p => ?_
      induction q using Quotient.inductionOn with | _ q => ?_
      apply Quotient.sound
      have hp : RailRow t out k j p.1 := by
        by_contra hp
        obtain ⟨x', hx'⟩ := exists_circleSetoid_embed h hj d₀ κ p.1 hp
        exact p.2 x' hx'
      have hq : RailRow t out k j q.1 := by
        by_contra hq
        obtain ⟨x', hx'⟩ := exists_circleSetoid_embed h hj d₀ κ q.1 hq
        exact q.2 x' hx'
      show circleSetoid (cutEdge α a b t out (k + 2) d₀ κ)
        (pairA a (k + 2) ∘ pairB b (k + 2)) p.1 q.1
      exact Setoid.trans' _ (hrail p.1 hp) (Setoid.symm' _ (hrail q.1 hq))
    · exact ⟨Quotient.mk _ ⟨rail h (k + 2) out d₀ ⟨j, by omega⟩ 0,
        hmem _ (railRow_rail h hj d₀ _ (Or.inl rfl) 0)⟩⟩
  · rw [if_neg hcl]
    have hn : Q * (k + 2) - 1 < Q * (k + 2) := by
      have : 0 < Q * (k + 2) := Nat.mul_pos hQ (Nat.succ_pos _)
      omega
    -- the far end of the copy `j` is joined to an end of the smaller cable
    have hend : ¬ RailRow t out k j (cutDart α t out (k + 2) d₀ (κ (inr ⟨j, by omega⟩))) := by
      rw [railRow_cutDart hj]
      have hcap' : κ (inl ⟨j + 1, by omega⟩) = inl ⟨j, by omega⟩ := by rw [← hcap, hκ]
      rcases hq : κ (inr ⟨j, hj0⟩) with i | i
      · rintro (hi | hi)
        · obtain rfl : i = ⟨j, hj0⟩ := Fin.ext hi
          have := congrArg κ hq
          rw [hκ, hcap] at this
          exact Sum.inr_ne_inl this
        · obtain rfl : i = ⟨j + 1, hj1⟩ := Fin.ext hi
          have := congrArg κ hq
          rw [hκ, hcap'] at this
          exact Sum.inr_ne_inl this
      · rintro (hi | hi)
        · obtain rfl : i = ⟨j, hj0⟩ := Fin.ext hi
          exact hκne _ hq
        · obtain rfl : i = ⟨j + 1, hj1⟩ := Fin.ext hi
          exact hcl hq
    obtain ⟨x', hx'⟩ := exists_circleSetoid_embed h hj d₀ κ _ hend
    have r1 := (passes_rail_forward h ho_α ho_ab hj d₀ κ hlast hinj ⟨j, by omega⟩ (Or.inl rfl)
      _ hn).circleSetoid_rel
    rw [rail_last h (k + 2) d₀ hlast hQ] at r1
    have r2 := circleSetoid_apply_left (cutEdge α a b t out (k + 2) d₀ κ)
      (pairA a (k + 2) ∘ pairB b (k + 2)) (cutDart α t out (k + 2) d₀ (inr ⟨j, by omega⟩))
    have e : cutEdge α a b t out (k + 2) d₀ κ (cutDart α t out (k + 2) d₀ (inr ⟨j, by omega⟩)) =
        cutDart α t out (k + 2) d₀ (κ (inr ⟨j, by omega⟩)) :=
      rewire_att _ (cutDart_injective h (k + 2) d₀) κ _
    rw [e] at r2
    have hall : ∀ x, ∃ x', circleSetoid (cutEdge α a b t out (k + 2) d₀ κ)
        (pairA a (k + 2) ∘ pairB b (k + 2)) x (embed a t out k j x') := by
      intro x
      by_cases hx : RailRow t out k j x
      · exact ⟨x', Setoid.trans' _ (hrail x hx) (Setoid.trans' _ r1 (Setoid.trans' _ r2 hx'))⟩
      · exact exists_circleSetoid_embed h hj d₀ κ x hx
    have hempty : IsEmpty {x // ∀ x', ¬ circleSetoid (cutEdge α a b t out (k + 2) d₀ κ)
        (pairA a (k + 2) ∘ pairB b (k + 2)) x (embed a t out k j x')} :=
      ⟨fun p => by
        obtain ⟨x', hx'⟩ := hall p.1
        exact p.2 x' hx'⟩
    exact Nat.card_of_isEmpty

end Rails

end Cable

end StateCircles
