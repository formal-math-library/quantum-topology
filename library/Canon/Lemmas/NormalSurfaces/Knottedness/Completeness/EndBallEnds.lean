/-
The ends that a split of the end lakes of a least surface leaves out.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndPush.Complement
import Canon.Lemmas.NormalSurfaces.Knottedness.OneCrossing

/-!
# The ends left out of a split of end lakes

Push a least surface off one component of its end lakes. What that split leaves out is counted:
its unmarked ends at the lakes pair off with the vertical points, with the marks at the lakes and
with one another.

## Main definitions

* `PatternedComplex.Pattern.IsEndLakes.unmarkedEnds`: the unmarked ends that are left out.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles Finset

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool} {b : Bool}
  {K : Finset (Fin C.size)} {W : Point P.count → Prop}

/-- Outside the one class with one member the classes are pairs. -/
theorem two_dvd_card_off_class {α β : Type*} [DecidableEq β] (F : Finset α) (c : α → β)
    (q : α) (hle : ∀ p ∈ F, (F.filter fun x => c x = c p).card ≤ 2)
    (hone : ∀ p ∈ F, (F.filter fun x => c x = c p).card = 1 → c p = c q) :
    2 ∣ (F.filter fun p => ¬ c p = c q).card := by
  rw [card_eq_sum_card_image c]
  refine dvd_sum fun b hb => ?_
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hb
  obtain ⟨hp, hne⟩ := mem_filter.1 hp
  rw [filter_filter, filter_congr fun x _ => (⟨fun h => h.2, fun h => ⟨h ▸ hne, h⟩⟩ :
    (¬ c x = c q ∧ c x = c p) ↔ c x = c p)]
  have h1 : (F.filter fun x => c x = c p).card ≠ 1 := fun h => hne (hone p hp h)
  have h0 : 0 < (F.filter fun x => c x = c p).card := card_pos.2 ⟨p, mem_filter.2 ⟨hp, rfl⟩⟩
  have := hle p hp
  omega

/-- A set is counted by two properties. -/
theorem card_eq_filter_add_filter {α : Type*} (F : Finset α) (a b : α → Prop) [DecidablePred a]
    [DecidablePred b] :
    F.card = (F.filter a).card + (F.filter fun x => ¬ a x ∧ b x).card +
      (F.filter fun x => ¬ a x ∧ ¬ b x).card := by
  rw [← filter_filter, ← filter_filter, add_assoc, card_filter_add_card_filter_not,
    card_filter_add_card_filter_not]

/-- Two disjoint sets are counted one by one. -/
private theorem card_or {T : Type*} [Finite T] {A B R : T → Prop} (hd : ∀ x, A x → ¬ B x) :
    Nat.card {x // (A x ∨ B x) ∧ R x} = Nat.card {x // A x ∧ R x} + Nat.card {x // B x ∧ R x} := by
  classical
  have := Fintype.ofFinite T
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← card_union_of_disjoint (disjoint_filter.2 fun x _ ha hb => hd x ha.1 hb.1)]
  congr 1
  ext x
  simp [or_and_right]

/-- A component of the other curves misses a split that it is not in. -/
theorem IsEndSplit.not_mem_of_endClass (hW : P.IsEndSplit K W) {p q : Point P.count}
    (hp : ¬ W p) (h : P.endClass K p q) : ¬ W q := by
  suffices ∀ x y, Relation.EqvGen (P.IsOffEndStep K) x y → (W x ↔ W y) from
    fun hq => hp ((this p q h).2 hq)
  intro x y hxy
  induction hxy with
  | rel x y h =>
    obtain ⟨hx, hy, rfl | rfl | rfl⟩ := h
    · exact (hW.arc x).symm
    · exact (hW.flip x).symm
    · refine ⟨fun h => by_contra fun h' => hy (hW.glue x h h'), fun h => by_contra fun h' => hx ?_⟩
      simpa [P.gluePoint_gluePoint] using hW.glue _ h (by rwa [P.gluePoint_gluePoint])
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

namespace IsEndLakes

variable (hK : P.IsEndLakes s b K) (hG : C.IsGoodStage) (h : P.IsLeastSurface)
  (hs : P.IsCoorientation s)
include hK hG h hs

/-- **Some component costs more when pushed.** -/
theorem exists_split_endBound (hn : ¬ C.IsNull (P.signedCount s)) :
    ∃ W, P.IsEndSplit K W ∧ (∃ p, W p) ∧ 2 * P.linearCost + 2 ≤ P.endBound K W := by
  obtain ⟨p, hp, t, ht, htn⟩ := hK.exists_component hG.steady hG.separateCaps hs hn
  have hW := hK.isEndSplit_endClass hp
  have hne : ∃ q, P.endClass K p q := ⟨p, Relation.EqvGen.refl _⟩
  obtain ⟨q, hq⟩ := hW.exists_frontier_compl hK h.isConnected hne
  have hlt := hW.linearCost_lt hK hG.steady hG.separateCaps hs hG h
    (hK.isConnected_part_endKeep hG.steady hG.separateCaps hs hp) ht htn
    ⟨P.gluePoint q, not_not.1 hq.2, by rw [P.gluePoint_gluePoint]; exact hq.1⟩
  have hle := hW.two_mul_linearCost_part_le hK hG.steady hG.separateCaps hs
  exact ⟨_, hW, hne, by omega⟩

/-- **A component that reaches the lakes beside the split** has two nearest points in lakes, and
pushed it is a disc, so it never crosses the pattern once. -/
theorem pocket (hW : P.IsEndSplit K W) (hB : 2 * P.linearCost + 2 ≤ P.endBound K W)
    {q : Point P.count} (hq : ¬ W q) (hA : ¬ P.IsEndPoint K q) (hk : C.kind q.1 = .lake)
    (hv : P.IsVerticalPoint K q) :
    Nat.card {p : Point P.count //
        P.endClass K q p ∧ C.kind p.1 = .lake ∧ P.IsVerticalPoint K p} = 2 ∧
      Nat.card {p : Point P.count //
          P.endClass K q p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true} +
        2 * Nat.card {p : Point P.count //
          P.endClass K q p ∧ C.kind p.1 = .lake ∧ P.IsVerticalPoint K p ∧
            C.mark (P.seam K p) = true} ≠ 2 := by
  classical
  have hS := hG.steady
  have hcap := hG.separateCaps
  have hm := hG.marksOnSeams
  have hY := hK.isEndSplit_endClass hA
  have hd : ∀ x, W x → ¬ P.endClass K q x := fun x hx e => hW.not_mem_of_endClass hq e hx
  have hX := hW.union hY
  have hqq : P.endClass K q q := Relation.EqvGen.refl _
  have hb := hX.endBound_add_le hK hS hcap hs hm
  have ho := hX.openEuler_compl_le_one hK h.isConnected ⟨q, Or.inr hqq⟩
  rw [endBound_union hK hW hY hd, card_or hd, card_or hd] at hb
  set T := part (hY.isPartition_endKeep hK hS hcap hs) with hT
  obtain ⟨x, hx⟩ : ∃ x : Point T.count, C.kind x.1 = .lake :=
    hY.exists_lake_part hK hS hcap hs hqq hk hv
  have hconn : T.IsConnected := hK.isConnected_part_endKeep hS hcap hs hA
  have hχ : T.eulerChar ≤ 1 := T.isBorderedSurface.eulerChar_le_one hconn.flags (φ₀ := x)
    (T.gluePoint_eq_self (by rw [hx]; decide))
  have hc := hY.two_mul_crossings_part hK hS hcap hs hm
  rw [← hT] at hc
  have hTB : 2 * T.linearCost ≤ P.endBound K (P.endClass K q) :=
    hY.two_mul_linearCost_part_le hK hS hcap hs
  rw [linearCost] at hTB
  have hpos : 0 < Nat.card {p : Point P.count //
      P.endClass K q p ∧ C.kind p.1 = .lake ∧ P.IsVerticalPoint K p} := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.2 ⟨⟨q, hqq, hk, hv⟩⟩
  have heven := hY.two_dvd_card_lakeVertical hS hcap
  have hn₁ : Nat.card {p : Point P.count // W p ∧ C.kind p.1 = .lake ∧ P.IsVerticalPoint K p ∧
      C.mark (P.seam K p) = true} ≤
      Nat.card {p : Point P.count // W p ∧ C.kind p.1 = .lake ∧ P.IsVerticalPoint K p} :=
    Nat.card_le_card_of_injective (fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1⟩)
      fun p p' e => Subtype.ext (congrArg Subtype.val e :)
  have htwo : Nat.card {p : Point P.count //
      P.endClass K q p ∧ C.kind p.1 = .lake ∧ P.IsVerticalPoint K p} = 2 := by
    omega
  refine ⟨htwo, fun e => ?_⟩
  have hone : T.eulerChar = 1 := by omega
  exact hG.crossings_ne_one (P := T) ⟨hconn, hone, x, hx⟩ (by omega)

variable (P K W) in
open scoped Classical in
/-- The ends in lakes outside a split whose seams are not marked. -/
noncomputable def unmarkedEnds : Finset (Point P.count) :=
  univ.filter fun p => ¬ W p ∧ C.kind p.1 = .lake ∧ P.IsVerticalPoint K p ∧
    C.mark (P.seam K p) = false

omit hK hG h hs in
/-- An end in a lake outside a split with unmarked seam. -/
theorem mem_unmarkedEnds {p : Point P.count} : p ∈ unmarkedEnds P K W ↔
    ¬ W p ∧ C.kind p.1 = .lake ∧ P.IsVerticalPoint K p ∧ C.mark (P.seam K p) = false := by
  simp [unmarkedEnds]

omit h in
/-- Along the point of the surface the seams at the lakes change at marks only. -/
theorem mark_seam_lakeMate {p : Point P.count} (hp : C.kind p.1 = .lake)
    (hv : P.IsVerticalPoint K p) :
    (C.kind (C.flip p.1) = .glued → C.mark (P.lakeMate p).1 = false) ∧
      (C.mark p.1 = false →
        C.mark (P.seam K (P.lakeMate p)) = C.mark (P.seam K p)) := by
  have hS := hG.steady
  have hcap := hG.separateCaps
  have hm := hG.marksOnSeams
  by_cases hg : C.kind (C.flip p.1) = .glued
  · obtain ⟨-, -, hz, -, -⟩ := hK.mark_seam_of_glued hS hcap hs hm hG.closedMarks hp hv hg
    refine ⟨fun _ => Bool.eq_false_iff.2 fun e => ?_, fun _ => ?_⟩
    · have := (hm _ e).2
      rw [lakeMate, if_pos hg, fst_flipPoint, C.flip_flip, fst_gluePoint, C.kind_glue,
        fst_flipPoint, hg] at this
      cases this
    · rw [lakeMate, if_pos hg]
      exact hz
  · refine ⟨fun e => absurd e hg, fun e => ?_⟩
    rw [lakeMate, if_neg hg]
    exact (hK.mark_seam_of_lake hS hcap hs hm hG.closedMarks hp hv hg).2.1 e

omit hs in
open scoped Classical in
/-- With no ends in lakes on a split the lake sides outside it would be a circle of their own. -/
theorem lakeVertical_nonempty (hW : P.IsEndSplit K W) (hne : ∃ p, W p)
    (hone : P.openEuler (fun q => ¬ W q) = 1) {p₀ : Point P.count}
    (hAa : P.IsEndPoint K p₀) (hka : C.kind p₀.1 = .lake) :
    (univ.filter fun p : Point P.count =>
      W p ∧ C.kind p.1 = .lake ∧ P.IsVerticalPoint K p).card ≠ 0 := by
  have hS := hG.steady
  have hcap := hG.separateCaps
  have hclosed := @fun S => not_closedBoundary (A := fun p => ¬ W p) (S := S)
    (fun p => not_congr (hW.arc p))
    (fun p => not_congr (hW.flip p)) (hW.connected_compl hK h.isConnected)
    (hW.exists_frontier_compl hK h.isConnected hne) hone
  intro h0
  refine hclosed (fun p => ¬ W p ∧ C.kind p.1 = .lake) (fun p hp => hp)
    (fun p hp => ⟨fun e => hp.1 ((hW.arc p).1 e), by rw [P.kind_arc]; exact hp.2⟩)
    (fun p x hp hx => ?_) p₀ ⟨hW.not_isEndPoint _ hAa, hka⟩
  have hin : ∀ y, circleSetoid P.flipPoint P.gluePoint p y → ¬ W y := fun y hy hWy => by
    have hrim : P.IsRim (fun q => ¬ W q) p :=
      ⟨⟨p, Setoid.refl' _ p, hp.1⟩, y, hy, fun e => e hWy⟩
    have hWm := (hW.isRim_compl_iff hS hp.2 hp.1).1 hrim
    refine (filter_eq_empty_iff.1 (card_eq_zero.1 h0)) (mem_univ (P.lakeMate p))
      ⟨hWm, kind_lakeMate hS hcap hp.2, (isVerticalPoint_lakeMate hS hp.2).2 ?_⟩
    by_contra hv
    exact hp.1 ((hW.lakeMate_iff hS hp.2 hv).1 hWm)
  exact ⟨fun hfr => hfr.2 (hin _ (Setoid.trans' _ hx (circleSetoid_right _ _ x))),
    fun hkx => ⟨hin x hx, hkx⟩⟩

omit h in
open scoped Classical in
/-- Unmarked seams whose points end on the split are among the unmarked seams on it. -/
theorem card_unmarked_mate_add (hW : P.IsEndSplit K W) :
    ((unmarkedEnds P K W).filter fun p => W (P.lakeMate p)).card +
        (univ.filter fun p : Point P.count => W p ∧ C.kind p.1 = .lake ∧
          P.IsVerticalPoint K p ∧ C.mark (P.seam K p) = true).card ≤
      (univ.filter fun p : Point P.count =>
        W p ∧ C.kind p.1 = .lake ∧ P.IsVerticalPoint K p).card := by
  have hS := hG.steady
  have hcap := hG.separateCaps
  have hm := hG.marksOnSeams
  have mF := @mem_unmarkedEnds (C := C) (P := P) (K := K) (W := W)
  set V := univ.filter fun p : Point P.count =>
    W p ∧ C.kind p.1 = .lake ∧ P.IsVerticalPoint K p with hV
  set N := univ.filter fun p : Point P.count => W p ∧ C.kind p.1 = .lake ∧
    P.IsVerticalPoint K p ∧ C.mark (P.seam K p) = true with hN₀
  set F := unmarkedEnds P K W
  set G₀ := F.filter fun p => W (P.lakeMate p)
  have hs₀ : G₀.card ≤ (V.filter fun p => ¬ C.mark (P.seam K p) = true).card := by
    refine card_le_card_of_injOn P.lakeMate (fun p hp => ?_) fun p hp p' hp' e => ?_
    · obtain ⟨hp, hw⟩ := mem_filter.1 hp
      obtain ⟨-, hkp, hvp, hfp⟩ := mF.1 hp
      have hkm := kind_lakeMate hS hcap hkp
      have hvm := (isVerticalPoint_lakeMate hS hkp).2 hvp
      refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hw, hkm, hvm⟩, ?_⟩
      obtain ⟨hg, -⟩ := hW.isEndPoint_lakeMate hK hS hw hkm hvm
      have hzf : C.mark (P.lakeMate p).1 = false := Bool.eq_false_iff.2 fun e => by
        have := (hm _ e).2
        rw [hg] at this
        cases this
      have h := (hK.mark_seam_lakeMate hG hs hkm hvm).2 hzf
      rw [(lakeMate_spec hS hkp).2.1, hfp] at h
      simp [← h]
    · have hk₁ := (mF.1 (mem_filter.1 (mem_coe.1 hp)).1).2.1
      have hk₂ := (mF.1 (mem_filter.1 (mem_coe.1 hp')).1).2.1
      rw [← (lakeMate_spec hS hk₁).2.1, e, (lakeMate_spec hS hk₂).2.1]
  have hN : N = V.filter fun p => C.mark (P.seam K p) = true := by
    ext p
    simp [N, hV, and_assoc]
  have := card_filter_add_card_filter_not (s := V) fun p => C.mark (P.seam K p) = true
  rw [← hN] at this
  omega

omit h in
open scoped Classical in
/-- Unmarked seams at marks outside the split pair off with the marks there. -/
theorem two_mul_card_unmarked_mark (hW : P.IsEndSplit K W) :
    2 * ((unmarkedEnds P K W).filter fun p =>
        ¬ W (P.lakeMate p) ∧ C.mark p.1 = true).card ≤
      (univ.filter fun p : Point P.count =>
        ¬ W p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true).card := by
  have hS := hG.steady
  have hcap := hG.separateCaps
  have hm := hG.marksOnSeams
  have mF := @mem_unmarkedEnds (C := C) (P := P) (K := K) (W := W)
  set M := univ.filter fun p : Point P.count => ¬ W p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true
  set F := unmarkedEnds P K W
  set G₁ := F.filter fun p => ¬ W (P.lakeMate p) ∧ C.mark p.1 = true
  have hd : Disjoint G₁ (G₁.image P.flipPoint) := by
    refine disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨p', hp₂, rfl⟩ := mem_image.1 hp'
    obtain ⟨hf, -, hmk⟩ := mem_filter.1 hp₂
    obtain ⟨-, hkp, hvp, hfp⟩ := mF.1 hf
    have := (mF.1 (mem_filter.1 hp).1).2.2.2
    have hg : C.kind (C.flip p'.1) ≠ .glued := by rw [(hm _ hmk).2]; decide
    rcases (hK.mark_seam_of_lake hS hcap hs hm hG.closedMarks hkp hvp hg).2.2 hmk with h | h
    · rw [hfp] at h
      cases h
    · rw [this] at h
      cases h
  calc 2 * G₁.card = (G₁ ∪ G₁.image P.flipPoint).card := by
        rw [card_union_of_disjoint hd, card_image_of_injective _ P.flipPoint.injective, two_mul]
    _ ≤ M.card := card_le_card fun p hp => by
      rcases mem_union.1 hp with hp | hp
      · obtain ⟨hf, -, hmk⟩ := mem_filter.1 hp
        exact mem_filter.2 ⟨mem_univ _, (mF.1 hf).1, (mF.1 hf).2.1, hmk⟩
      · obtain ⟨p, hp', rfl⟩ := mem_image.1 hp
        obtain ⟨hf, -, hmk⟩ := mem_filter.1 hp'
        exact mem_filter.2 ⟨mem_univ _, fun e => (mF.1 hf).1 ((hW.flip p).1 e),
          by rw [fst_flipPoint]; exact (hm _ hmk).2, by rw [fst_flipPoint, C.mark_flip, hmk]⟩

omit h in
open scoped Classical in
/-- The other unmarked seams outside the split come in pairs. -/
theorem two_dvd_card_unmarked_rest :
    2 ∣ ((unmarkedEnds P K W).filter fun p =>
      ¬ W (P.lakeMate p) ∧ ¬ C.mark p.1 = true).card := by
  have hS := hG.steady
  have hcap := hG.separateCaps
  have mF := @mem_unmarkedEnds (C := C) (P := P) (K := K) (W := W)
  set F := unmarkedEnds P K W
  let g : Point P.count → Point P.count :=
    fun p => if C.kind p.1 = .lake then P.lakeMate p else p
  refine (Equiv.Perm.even_card_of_involutive (f := g) (fun p _ => ?_) (fun p hp => ?_)
    fun p hp => ?_).two_dvd
  · by_cases hkp : C.kind p.1 = .lake
    · simp [g, hkp, kind_lakeMate hS hcap hkp, (lakeMate_spec hS hkp).2.1]
    · simp [g, hkp]
  rotate_left
  · obtain ⟨hp, hw, hmk⟩ := mem_filter.1 hp
    obtain ⟨hWp, hkp, hvp, hfp⟩ := mF.1 hp
    simp only [g, if_pos hkp]
    refine mem_filter.2 ⟨mF.2 ⟨hw, kind_lakeMate hS hcap hkp,
      (isVerticalPoint_lakeMate hS hkp).2 hvp, ?_⟩, ?_, ?_⟩
    · rw [(hK.mark_seam_lakeMate hG hs hkp hvp).2 (by simpa using hmk), hfp]
    · rwa [(lakeMate_spec hS hkp).2.1]
    · by_cases hg : C.kind (C.flip p.1) = .glued
      · rw [(hK.mark_seam_lakeMate hG hs hkp hvp).1 hg]
        decide
      · rw [lakeMate, if_neg hg, fst_flipPoint, C.mark_flip]
        exact hmk
  · obtain ⟨hp, -, -⟩ := mem_filter.1 hp
    simpa [g, (mF.1 hp).2.1] using (lakeMate_spec hS (mF.1 hp).2.1).1

end IsEndLakes

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
