import Canon.Other.Proofs.Lemmas.Braid.Closure.Components
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.ClosedUp
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Visits

/-!
# The order of the crossings along a closed braid on one circle

In the closed-up diagram of a braid word the circle goes down the strands one after the other, so
it meets the crossings strand by strand, and on each strand from the top.

## Main definitions

* `Canon.BraidWord.visitStrand`: the bottom end of the strand through a visit.
* `Canon.BraidWord.visitRank`: the place of a visit in going down the closure.
-/

namespace Canon

/-- Two parameters in order as seen from `r` are as far apart round the circle as their
distances from `r`. -/
theorem circleGap_eq_fract_sub {a b r : ℝ} (h : Int.fract (a - r) < Int.fract (b - r)) :
    circleGap a b = Int.fract (b - r) - Int.fract (a - r) :=
  circleGap_eq (sub_pos.2 h) (by linarith [Int.fract_nonneg (a - r), Int.fract_lt_one (b - r)])
    ⟨⌊a - r⌋ - ⌊b - r⌋, by simp only [Int.fract]; push_cast; ring⟩

/-- Finitely many points of the circle, ranked so that each point but the last is followed
directly by the one of next rank, increase as seen from the first. -/
theorem exists_fract_sub_lt_of_successor {α : Type*} [Finite α] (p : α → ℝ)
    (hp : ∀ x y, (∃ k : ℤ, p x = p y + k) → x = y) {K : α → ℕ} (hK : Function.Injective K)
    (hsucc : ∀ u z, K u < K z → ∃ y, K u < K y ∧ K y ≤ K z ∧
      ∀ z', circleGap (p u) (p y) ≤ circleGap (p u) (p z')) :
    ∃ r, ∀ u u', K u < K u' → Int.fract (p u - r) < Int.fract (p u' - r) := by
  classical
  rcases isEmpty_or_nonempty α with h | h
  · exact ⟨0, fun u => h.elim u⟩
  have := Fintype.ofFinite α
  obtain ⟨u₀, -, hu₀⟩ := (Finset.univ : Finset α).exists_min_image K Finset.univ_nonempty
  refine ⟨p u₀, fun u => ?_⟩
  induction hn : K u using Nat.strong_induction_on generalizing u with | _ n ih => ?_
  subst hn
  intro u' hlt
  have hne : ∀ x z, x ≠ z → Int.fract (p x - p u₀) ≠ Int.fract (p z - p u₀) := fun x z hxz e =>
    hxz (by
      obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 e
      exact hp x z ⟨k, by linarith⟩)
  rcases eq_or_ne u u₀ with rfl | hu
  · have := hne u' u fun e => hlt.ne (congrArg K e).symm
    rw [sub_self, Int.fract_zero] at this ⊢
    exact (Int.fract_nonneg _).lt_of_ne this.symm
  obtain ⟨v, hv, hmax⟩ := (Finset.univ.filter fun x => K x < K u).exists_max_image K
    ⟨u₀, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (hu₀ u (Finset.mem_univ _)).lt_of_ne fun e => hu (hK e).symm⟩⟩
  replace hv := (Finset.mem_filter.1 hv).2
  obtain ⟨y, hy₁, hy₂, hgap⟩ := hsucc v u hv
  obtain rfl : y = u := hK (hy₂.antisymm (not_lt.1 fun h =>
    (hmax y (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)).not_gt hy₁))
  have h₁ := ih _ hv v rfl y hv
  have h₂ := ih _ hv v rfl u' (hv.trans hlt)
  have := hgap u'
  rw [circleGap_eq_fract_sub h₁, circleGap_eq_fract_sub h₂] at this
  exact (by linarith : Int.fract (p y - p u₀) ≤ Int.fract (p u' - p u₀)).lt_of_ne
    (hne _ _ fun e => hlt.ne (congrArg K e))

namespace BraidWord

open BraidGroup FiniteType

variable {n : ℕ} {w : BraidWord n}

/-- The position in which a visit leaves its crossing, `true` being the upper strand. -/
def visitExit (w : BraidWord n) (u : Fin w.length × Bool) : Fin n :=
  if u.2 = (w.get u.1).2 then left (w.get u.1).1 else right (w.get u.1).1

/-- The bottom end of the strand through a visit. -/
def visitStrand (w : BraidWord n) (u : Fin w.length × Bool) : Fin n :=
  (toPerm (ofWord w)).symm (topOf w (u.1 + 1) (w.visitExit u))

/-- The place of a visit in going down the closure from the strand with bottom end `i₀`. -/
def visitRank (w : BraidWord n) (i₀ : Fin n) (u : Fin w.length × Bool) : ℕ :=
  (closureStrands (toPerm (ofWord w)) i₀).idxOf (w.visitStrand u) * w.length + u.1

/-- A visit leaves in a position that its crossing touches. -/
theorem touches_visitExit (u : Fin w.length × Bool) : w.Touches u.1 (w.visitExit u) := by
  unfold visitExit Touches
  split <;> simp

/-- A visit leaves by the outgoing slot in its position. -/
theorem slotOf_visitExit (u : Fin w.length × Bool) :
    ((u.1, w.closureDiagram.outSlot u.1 u.2) : Fin w.length × Fin 4) =
      slotOf w u.1 true (w.visitExit u) := by
  obtain ⟨c, b⟩ := u
  cases b <;> cases hs : (w.get c).2 <;>
    simp [visitExit, LinkDiagram.outSlot, slotOf, slotAt, closureDiagram, left_ne_right] <;>
    simp_all [List.get_eq_getElem]

/-- A visit is followed by the next crossing in the position in which it leaves. -/
theorem edge_visitExit (u : Fin w.length × Bool) :
    w.closureDiagram.edge (u.1, w.closureDiagram.outSlot u.1 u.2) =
      slotOf w (w.nextCrossing (w.visitExit u) u.1) false (w.visitExit u) :=
  (congrArg w.closureDiagram.edge (slotOf_visitExit u)).trans
    (edge_slotOf_out (touches_visitExit u))

/-- A visit enters in the other position. -/
theorem slotPos_inSlot (u : Fin w.length × Bool) :
    w.slotPos (u.1, w.closureDiagram.inSlot u.1 u.2) =
      Equiv.swap (left (w.get u.1).1) (right (w.get u.1).1) (w.visitExit u) := by
  obtain ⟨c, b⟩ := u
  cases b <;> cases hs : (w.get c).2 <;>
    simp [visitExit, LinkDiagram.inSlot, slotPos, slotIsRight, closureDiagram] <;>
    simp_all [List.get_eq_getElem]

/-- The top end of the strand through a visit, read just above its crossing. -/
theorem apply_visitStrand (u : Fin w.length × Bool) :
    toPerm (ofWord w) (w.visitStrand u) =
      topOf w u.1 (Equiv.swap (left (w.get u.1).1) (right (w.get u.1).1) (w.visitExit u)) := by
  rw [visitStrand, Equiv.apply_symm_apply, topOf_succ]

/-- A visit is on the strand in its position above the crossing: the position is touched. -/
theorem touches_of_topOf_eq (z : Fin w.length × Bool) {p : Fin n}
    (h : toPerm (ofWord w) (w.visitStrand z) = topOf w z.1 p) : w.Touches z.1 p := by
  rw [apply_visitStrand] at h
  exact (toPerm (ofWord (w.take z.1))).injective h ▸ touches_swap (touches_visitExit z)

/-- Going down one cycle the place grows by one from each strand to the next. -/
theorem idxOf_symm_apply {π : Equiv.Perm (Fin n)} (hπ : ∀ i j, π.SameCycle i j) (i₀ i : Fin n)
    (h : (closureStrands π i₀).idxOf i + 1 < n) :
    (closureStrands π i₀).idxOf (π.symm i) = (closureStrands π i₀).idxOf i + 1 := by
  set l := closureStrands π i₀
  have hlen : l.length = n := by simp [l, closureStrands]
  have hmem : i ∈ l := mem_closureStrands hπ i₀ i
  have hnd : l.Nodup := (perm_closureStrands hπ i₀).nodup_iff.2 (List.nodup_finRange _)
  have hget : ∀ k (hk : k < l.length), l[k] = π.symm^[k] i₀ := fun k hk =>
    List.getElem_iterate ..
  have hi : π.symm^[l.idxOf i] i₀ = i := by
    rw [← hget _ (List.idxOf_lt_length_of_mem hmem)]
    exact List.getElem_idxOf _
  have := hnd.idxOf_getElem (l.idxOf i + 1) (by omega)
  rwa [hget _ (by omega), Function.iterate_succ_apply', hi] at this

/-- The visits of a closed braid on one circle increase along it, seen from a suitable origin,
in the order in which one meets them going down the closure. -/
theorem exists_fract_sub_lt_visitRank {ι : Type*} [Subsingleton ι]
    {v : Fin w.length × Bool → ι × ℝ} (hv : w.closureDiagram.FollowsOrder v)
    (hπ : ∀ i j, (toPerm (ofWord w)).SameCycle i j) (i₀ : Fin n) :
    ∃ r, ∀ u u', w.visitRank i₀ u < w.visitRank i₀ u' →
      Int.fract ((v u).2 - r) < Int.fract ((v u').2 - r) := by
  set π := toPerm (ofWord w) with hπdef
  set idx : Fin w.length × Bool → ℕ := fun u => (closureStrands π i₀).idxOf (w.visitStrand u)
  have hrank : ∀ u, w.visitRank i₀ u = idx u * w.length + u.1 := fun u => rfl
  have hidx : ∀ u, idx u < n := fun u => by
    simpa [closureStrands, idx] using List.idxOf_lt_length_of_mem (mem_closureStrands hπ i₀
      (w.visitStrand u))
  have hlt : ∀ u u', w.visitRank i₀ u < w.visitRank i₀ u' ↔
      idx u < idx u' ∨ (idx u = idx u' ∧ u.1 < u'.1) := fun u u' => by
    rw [hrank, hrank]
    have := u.1.isLt
    have := u'.1.isLt
    constructor
    · intro h
      rcases lt_trichotomy (idx u) (idx u') with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨h', Fin.lt_def.2 (by rw [h'] at h; omega)⟩
      · nlinarith
    · rintro (h' | ⟨h', h''⟩)
      · nlinarith
      · rw [h']
        exact Nat.add_lt_add_left h'' _
  have hsame : ∀ {u u'}, idx u = idx u' → w.visitStrand u = w.visitStrand u' := fun h =>
    (List.idxOf_inj (mem_closureStrands hπ i₀ _)).1 h
  refine exists_fract_sub_lt_of_successor (fun u => (v u).2)
    (fun x y => hv.1 x y (Subsingleton.elim _ _)) (fun u u' h => ?_) fun u z hz => ?_
  · obtain ⟨c, b⟩ := u
    obtain ⟨c', b'⟩ := u'
    rcases lt_trichotomy (idx (c, b)) (idx (c', b')) with h' | h' | h'
    · exact absurd h ((hlt _ _).2 (Or.inl h')).ne
    · obtain rfl : c = c' := Fin.ext (by
        have := hrank (c, b) ▸ hrank (c', b') ▸ h
        simp only at this h'
        rw [h'] at this
        omega)
      refine Prod.ext rfl ?_
      have := (toPerm (ofWord (w.take ((c : ℕ) + 1)))).injective (π.symm.injective (hsame h'))
      unfold visitExit at this
      cases b <;> cases b' <;> cases hs : (w.get c).2 <;>
        simp_all [left_ne_right, (left_ne_right _).symm]
    · exact absurd h ((hlt _ _).2 (Or.inl h')).ne'
  obtain ⟨y, he, -, hgap⟩ := hv.2 u
  obtain ⟨c', b'⟩ := y
  replace he := (edge_visitExit u).symm.trans he
  obtain rfl : w.nextCrossing (w.visitExit u) u.1 = c' := congrArg Prod.fst he
  set c' := w.nextCrossing (w.visitExit u) u.1
  set p := w.visitExit u
  have hp : Equiv.swap (left (w.get c').1) (right (w.get c').1) (w.visitExit (c', b')) = p := by
    have := congrArg w.slotPos he
    rw [slotPos_slotOf (w.touches_nextCrossing (touches_visitExit u))] at this
    exact (slotPos_inSlot (c', b')).symm.trans this.symm
  refine ⟨(c', b'), ?_, ?_, fun z' => hgap z' (Subsingleton.elim _ _)⟩
  all_goals rcases nextCrossing_spec (touches_visitExit u) with ⟨hcc, hbet⟩ | ⟨hbelow, habove⟩
  all_goals have hy := apply_visitStrand (w := w) (c', b')
  all_goals rw [hp] at hy
  · refine (hlt _ _).2 (Or.inr
      ⟨congrArg (List.idxOf · (closureStrands π i₀)) (π.injective ?_), hcc⟩)
    rw [hy, topOf_eq_of_untouched (k := (u.1 : ℕ) + 1) hcc c'.isLt.le p
      fun d h₁ h₂ => hbet d h₁ h₂]
    exact Equiv.apply_symm_apply _ _
  · have hu : w.visitStrand u = p := by
      rw [visitStrand, ← topOf_eq_of_untouched (k := (u.1 : ℕ) + 1) u.1.isLt le_rfl p
        fun d h₁ _ => hbelow d h₁, topOf_length, Equiv.symm_apply_apply]
    rw [topOf_eq_of_untouched (Nat.zero_le _) c'.isLt.le p fun d _ h₂ => habove d h₂,
      topOf_zero] at hy
    have hnext : w.visitStrand (c', b') = π.symm p := π.injective (by
      rw [hy, Equiv.apply_symm_apply])
    have hi : idx u + 1 < n := by
      rcases (hlt u z).1 hz with h | ⟨h, h'⟩
      · have := hidx z; omega
      · refine absurd (touches_of_topOf_eq z ?_) (hbelow z.1 h')
        rw [← hsame h, hu, ← topOf_eq_of_untouched z.1.isLt.le le_rfl p
          fun d h₁ _ => hbelow d (h'.trans_le h₁), topOf_length]
    refine (hlt _ _).2 (Or.inl ?_)
    simp only [idx, hnext, hu] at hi ⊢
    rw [idxOf_symm_apply hπ i₀ p hi]
    exact Nat.lt_succ_self _
  · have hsu : w.visitStrand (c', b') = w.visitStrand u := π.injective (by
      rw [hy, topOf_eq_of_untouched (k := (u.1 : ℕ) + 1) hcc c'.isLt.le p
        fun d h₁ h₂ => hbet d h₁ h₂]
      exact (Equiv.apply_symm_apply _ _).symm)
    refine not_lt.1 fun hzy => ?_
    rcases (hlt u z).1 hz with h | ⟨h, h'⟩
    · rcases (hlt z _).1 hzy with g | ⟨g, -⟩ <;> simp only [idx, hsu] at h g <;> omega
    rcases (hlt z _).1 hzy with g | ⟨-, g'⟩
    · simp only [idx, hsu] at h g; omega
    refine hbet z.1 h' g' (touches_of_topOf_eq z ?_)
    rw [← hsame h, visitStrand, Equiv.apply_symm_apply,
      topOf_eq_of_untouched (k := (u.1 : ℕ) + 1) h' z.1.isLt.le p
        fun d h₁ h₂ => hbet d h₁ (lt_trans h₂ g')]
  · have hu : w.visitStrand u = p := by
      rw [visitStrand, ← topOf_eq_of_untouched (k := (u.1 : ℕ) + 1) u.1.isLt le_rfl p
        fun d h₁ _ => hbelow d h₁, topOf_length, Equiv.symm_apply_apply]
    rw [topOf_eq_of_untouched (Nat.zero_le _) c'.isLt.le p fun d _ h₂ => habove d h₂,
      topOf_zero] at hy
    have hnext : w.visitStrand (c', b') = π.symm p := π.injective (by
      rw [hy, Equiv.apply_symm_apply])
    have hi : idx u + 1 ≤ idx z := by
      rcases (hlt u z).1 hz with h | ⟨h, h'⟩
      · exact h
      · refine absurd (touches_of_topOf_eq z ?_) (hbelow z.1 h')
        rw [← hsame h, hu, ← topOf_eq_of_untouched z.1.isLt.le le_rfl p
          fun d h₁ _ => hbelow d (h'.trans_le h₁), topOf_length]
    have hidx' : idx (c', b') = idx u + 1 := by
      have := hidx z
      simp only [idx, hnext, hu] at hi this ⊢
      exact idxOf_symm_apply hπ i₀ p (by omega)
    refine not_lt.1 fun hzy => ?_
    rcases (hlt z _).1 hzy with g | ⟨g, g'⟩
    · omega
    refine habove z.1 g' (touches_of_topOf_eq z ?_)
    rw [hsame g, hy, topOf_eq_of_untouched (Nat.zero_le _) z.1.isLt.le p
      fun d _ h₂ => habove d (lt_trans h₂ g'), topOf_zero]

end BraidWord

end Canon
