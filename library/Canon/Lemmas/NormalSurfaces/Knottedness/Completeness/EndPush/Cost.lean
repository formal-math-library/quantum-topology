/-
What pushing a split off end lakes costs.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndPush.OpenCount
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndPush.PartClasses

/-!
# The cost of a pushed split

The pushed surface of a split has the curves of the split, its inner points and its new ones. Its
crossings less four times its Euler characteristic are bounded by a number that is additive over
splits and that differs from that of the old surface by the open Euler characteristic of what is
left out, its ends in the lakes and the marks there. Beside a least surface the pushed component of
non-zero class costs more, as it has fewer points in glued regions and none more on bridges.

## Main definitions

* `PatternedComplex.Pattern.endBound`: the bound, additive over splits.

## Main results

* `IsEndSplit.two_mul_linearCost_part_le`, `endBound_union`, `IsEndSplit.endBound_le`.
* `IsEndSplit.linearCost_lt`: the strict inequality beside a least surface.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles Finset

variable {C : PatternedComplex} (P : C.Pattern) (K : Finset (Fin C.size))
  (W : Point P.count → Prop)

open Classical in
/-- The bound on twice the crossings less eight times the Euler characteristic of a pushed
split. -/
noncomputable def endBound : ℤ :=
  ∑ d with C.mark d ∧ C.kind d = .lake,
      ((partCount (P.IsInner W) d + P.newCount K W d : ℕ) : ℤ) -
    2 * C.linKey (fun d => partCount (P.IsInner W) d + P.newCount K W d) -
    8 * (Nat.card (Quotient ((circleSetoid P.arc P.flipPoint).comap
      (Subtype.val : {p // W p} → _))) : ℤ)

variable {P K W} {s : Point P.count → Bool} {b : Bool}

namespace IsEndSplit

variable (hW : P.IsEndSplit K W) (hK : P.IsEndLakes s b K) (hS : C.HasSteadyBridges)
  (hcap : C.HasSeparateCaps) (hs : P.IsCoorientation s)
include hW hK hS hcap hs

/-- The numbers of points of the pushed split. -/
theorem count_part_endKeep :
    (part (hW.isPartition_endKeep hK hS hcap hs)).count =
      fun d => partCount (P.IsInner W) d + P.newCount K W d :=
  funext fun d => hW.partCount_endKeep hK hS hcap hs d

/-- Glued edges carry the same new points. -/
theorem newCount_glue (d : Fin C.size) : P.newCount K W (C.glue d) = P.newCount K W d := by
  have hk : ∀ p, P.IsInner W (P.gluePoint p) ↔ P.IsInner W p := fun p =>
    (isInner_congr (circleSetoid_right P.flipPoint P.gluePoint p)).symm
  obtain ⟨hc', -⟩ := oldPoint_reversePoint (P.IsInner W) (hf := C.glue_glue)
    (hc := P.count_glue) hk
  have h₁ := (part (hW.isPartition_endKeep hK hS hcap hs)).count_glue d
  rw [hW.count_part_endKeep hK hS hcap hs] at h₁
  have := hc' d
  dsimp only at h₁
  omega

omit hW in
/-- An edge with a new point is on the boundary. -/
theorem kind_ne_glued_of_newCount {d : Fin C.size} (h : P.newCount K W d ≠ 0) :
    C.kind d = .lake ∨ C.kind (C.flip d) = .lake := by
  classical
  by_cases h₁ : P.IsNewIn K W d
  · obtain ⟨v, -, ⟨-, h⟩ | ⟨-, h⟩⟩ := hK.exists_of_isNewEnd hS hcap hs h₁.1
    exacts [Or.inr h, Or.inl h]
  · by_cases h₂ : P.IsNewIn K W (C.flip d)
    · obtain ⟨v, -, ⟨-, h⟩ | ⟨-, h⟩⟩ := hK.exists_of_isNewEnd hS hcap hs h₂.1
      · rw [C.flip_flip] at h
        exact Or.inl h
      · exact Or.inr h
    · exact absurd (by simp [newCount, h₁, h₂]) h

/-- The key of the new points. -/
theorem linKey_newCount :
    C.linKey (P.newCount K W) = -∑ d with C.kind d = .glued, (P.newCount K W d : ℤ) := by
  refine linKey_eq_neg (fun d e hde => ?_) fun d hd => ?_
  · refine circleSetoid_le (r := Setoid.ker (P.newCount K W)) (fun x => ?_)
      (fun x => (hW.newCount_glue hK hS hcap hs x).symm) hde
    show P.newCount K W x = P.newCount K W (C.flip x)
    rw [newCount, newCount, C.flip_flip, add_comm]
  · rcases kind_ne_glued_of_newCount hK hS hcap hs hd with h | h
    · exact ⟨d, Setoid.refl' _ d, by simp [h]⟩
    · exact ⟨C.flip d, circleSetoid_left _ _ d, by simp [h]⟩

/-- **The new points in glued regions come from sides within the split.** -/
theorem sum_newCount_glued_le :
    ∑ d with C.kind d = .glued, P.newCount K W d ≤ Nat.card {p : Point P.count //
      C.kind p.1 = .glued ∧ W p ∧ W (P.gluePoint p) ∧ ¬ P.IsInner W p} := by
  classical
  let A₁ := univ.filter fun d => C.kind d = .glued ∧ P.IsNewIn K W d
  let A₂ := univ.filter fun d => C.kind d = .glued ∧ P.IsNewIn K W (C.flip d)
  have hsum : ∑ d with C.kind d = .glued, P.newCount K W d = A₁.card + A₂.card := by
    simp only [newCount, sum_add_distrib, A₁, A₂, ← filter_filter, ← card_filter]
  have hfirst : ∀ e, P.IsNewIn K W e → ∀ v, IsEndVertical K v →
      (e = C.rot v ∨ e = C.rot (C.rot v)) → ∀ a : 0 < P.count v,
      W ⟨v, ⟨0, a⟩⟩ ∧ s ⟨v, ⟨0, a⟩⟩ = b ∧ ¬ P.IsInner W ⟨v, ⟨0, a⟩⟩ := by
    rintro e ⟨-, q, hq, hWq⟩ v hv he a
    refine ⟨(hW.iff_of_curve (Option.some_injective _ (hq.symm.trans ?_))).1 hWq,
      hK.sign_first hS hcap hs rfl hv, fun hi => ?_⟩
    · rw [hK.endOwner_eq hS hcap hs hv (Or.inr he), firstCurve_of_pos a]
    · obtain ⟨r, hr, hA⟩ := hK.exists_isEndPoint (p := ⟨v, ⟨0, a⟩⟩) (Or.inl ⟨rfl, hv⟩)
      exact hW.not_isEndPoint r hA (hi r hr)
  have h₁ : ∀ d ∈ A₁, ∃ p : Point P.count, (C.kind p.1 = .glued ∧ W p ∧ W (P.gluePoint p) ∧
      ¬ P.IsInner W p) ∧ ¬ s p = b ∧ C.rot (C.flip p.1) = d := fun d hd => by
    obtain ⟨hk, hn⟩ := (mem_filter.1 hd).2
    obtain ⟨v, hv, ⟨rfl, -⟩ | ⟨rfl, hl⟩⟩ := hK.exists_of_isNewEnd hS hcap hs hn.1
    swap
    · rw [hl] at hk
      cases hk
    obtain ⟨-, -, a, -⟩ := hK.of_isEndVertical hS hcap hs hv
    obtain ⟨hWv, hsv, hni⟩ := hfirst _ hn v hv (Or.inl rfl) a
    have hkv : C.kind (C.flip v) = .glued := by rwa [← kind_rot]
    refine ⟨P.flipPoint ⟨v, ⟨0, a⟩⟩, ⟨?_, (hW.flip _).2 hWv, ?_, fun hi => hni fun q hq =>
      hi q (Setoid.trans' _ (Setoid.symm' _ (circleSetoid_left _ _ _)) hq)⟩, ?_, ?_⟩
    · rw [fst_flipPoint]
      exact hkv
    · by_contra hg
      set y := C.glue (C.flip v) with hy
      have hky : C.kind y = .glued := (C.kind_glue _).trans hkv
      have hvy : IsEndVertical K y :=
        (isEndVertical_flip_glue hky).1 (by rwa [hy, C.glue_glue, C.flip_flip])
      have a' : 0 < P.count y := by rwa [hy, P.count_glue, P.count_flip]
      have hgy := gluePoint_flipPoint_first hkv a a'
      rw [hgy] at hg
      have hr := hW.isEndRim_of_not_iff hK hS hcap hs hvy hky a' fun e => hg (e.2 (by
        rw [← hgy, P.gluePoint_gluePoint]
        exact (hW.flip _).2 hWv))
      have hyy : C.rot (C.rot y) = C.flip (C.glue (C.rot v)) := by
        have h := C.next_glue_next (C.flip v) hkv
        simp only [C.flip_flip] at h
        rw [hy, ← h, C.rot_rot_rot]
      rw [hyy, isEndRim_flip, isEndRim_glue] at hr
      exact hn.1.2.2 hr
    · rw [hs.flip, hsv]
      simp
    · rw [fst_flipPoint, C.flip_flip]
  have h₂ : ∀ d ∈ A₂, ∃ p : Point P.count, (C.kind p.1 = .glued ∧ W p ∧ W (P.gluePoint p) ∧
      ¬ P.IsInner W p) ∧ s p = b ∧ C.flip (C.rot (C.rot p.1)) = d := fun d hd => by
    obtain ⟨hk, hn⟩ := (mem_filter.1 hd).2
    obtain ⟨v, hv, ⟨he, hfl⟩ | ⟨he, -⟩⟩ := hK.exists_of_isNewEnd hS hcap hs hn.1
    · rw [C.flip_flip, hk] at hfl
      cases hfl
    have hd : d = C.flip (C.rot (C.rot v)) := by rw [← he, C.flip_flip]
    obtain ⟨-, -, a, -⟩ := hK.of_isEndVertical hS hcap hs hv
    obtain ⟨hWv, hsv, hni⟩ := hfirst _ hn v hv (Or.inr he) a
    have hkv : C.kind v = .glued := by rwa [hd, kind_flip_rot_rot] at hk
    refine ⟨⟨v, ⟨0, a⟩⟩, ⟨hkv, hWv, by_contra fun hg => hn.1.2.2 ?_, hni⟩, hsv, hd.symm⟩
    rw [he]
    exact hW.isEndRim_of_not_iff hK hS hcap hs hv hkv a fun e => hg (e.1 hWv)
  rw [hsum, Nat.card_eq_fintype_card, Fintype.card_subtype,
    ← card_filter_add_card_filter_not (s := univ.filter fun p : Point P.count =>
      C.kind p.1 = .glued ∧ W p ∧ W (P.gluePoint p) ∧ ¬ P.IsInner W p) fun p => ¬ s p = b]
  refine add_le_add (card_le_card_of_surjOn (fun p => C.rot (C.flip p.1)) fun d hd => ?_)
    (card_le_card_of_surjOn (fun p => C.flip (C.rot (C.rot p.1))) fun d hd => ?_)
  · obtain ⟨p, hp, hsp, hpd⟩ := h₁ d (mem_coe.1 hd)
    exact ⟨p, mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hp⟩, hsp⟩), hpd⟩
  · obtain ⟨p, hp, hsp, hpd⟩ := h₂ d (mem_coe.1 hd)
    exact ⟨p, mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hp⟩, not_not.2 hsp⟩), hpd⟩

open Classical in
/-- **The cost of a pushed split is within the bound.** -/
theorem two_mul_linearCost_part_le :
    2 * (part (hW.isPartition_endKeep hK hS hcap hs)).linearCost ≤ P.endBound K W := by
  set T := part (hW.isPartition_endKeep hK hS hcap hs)
  have hc := congrArg (Nat.cast : ℕ → ℤ) T.two_mul_crossings
  push_cast at hc
  have hχ := T.four_mul_eulerChar_eq
  have hF : Nat.card (Quotient ((circleSetoid P.arc P.flipPoint).comap
      (Subtype.val : {p // W p} → _))) ≤ numCircles T.arc T.flipPoint := by
    have hex : ∀ c : Quotient ((circleSetoid P.arc P.flipPoint).comap
        (Subtype.val : {p // W p} → _)), ∃ x : Point T.count,
        P.markOwner K ((liftPoint (hK.isOnSegments_endBand hS hcap hs)).symm
          (oldPoint (endKeep hK hS hcap hs W) x)) = some ⟦c.out.1⟧ := fun c => by
      obtain ⟨q, hq⟩ := hK.exists_markOwner_eq hS hcap hs
        (fun h => hW.not_isEndPoint _ h c.out.2)
      obtain ⟨x, hx⟩ := exists_oldPoint (endKeep hK hS hcap hs W)
        (p := liftPoint (hK.isOnSegments_endBand hS hcap hs) q)
        ⟨c.out.1, by rw [Equiv.symm_apply_apply]; exact hq, c.out.2⟩
      exact ⟨x, (congrArg (fun y => P.markOwner K
        ((liftPoint (hK.isOnSegments_endBand hS hcap hs)).symm y)) hx).trans (by
          rw [Equiv.symm_apply_apply]; exact hq)⟩
    choose f hf using hex
    refine Nat.card_le_card_of_injective (fun c =>
        Quotient.mk (circleSetoid T.arc T.flipPoint) (f c))
      fun c c' h => ?_
    have hinv : ∀ x y, circleSetoid T.arc T.flipPoint x y →
        P.markOwner K ((liftPoint (hK.isOnSegments_endBand hS hcap hs)).symm
          (oldPoint (endKeep hK hS hcap hs W) x)) =
        P.markOwner K ((liftPoint (hK.isOnSegments_endBand hS hcap hs)).symm
          (oldPoint (endKeep hK hS hcap hs W) y)) := by
      intro x y hxy
      have hown : ∀ q, P.markOwner K ((liftPoint (hK.isOnSegments_endBand hS hcap hs)).symm q) =
          P.markOwner K ((liftPoint (hK.isOnSegments_endBand hS hcap hs)).symm
            ((hK.endPush hS hcap hs).arc q)) ∧
          P.markOwner K ((liftPoint (hK.isOnSegments_endBand hS hcap hs)).symm q) =
          P.markOwner K ((liftPoint (hK.isOnSegments_endBand hS hcap hs)).symm
            ((hK.endPush hS hcap hs).flipPoint q)) := fun q => by
        obtain ⟨q, rfl⟩ := (liftPoint (hK.isOnSegments_endBand hS hcap hs)).surjective q
        rw [show (hK.endPush hS hcap hs).arc (liftPoint _ q) = liftPoint _ _ from lift_arc _ q,
          show (hK.endPush hS hcap hs).flipPoint (liftPoint _ q) = liftPoint _ _ from
            lift_flipPoint _ q, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
          Equiv.symm_apply_apply]
        exact ⟨(hK.markOwner_arc hS hcap hs q).symm, (congrArg (P.cutOwner K)
          ((hK.isEdgeBand hS hcap hs).isRunMarking.markEnd_flipPoint q)).symm⟩
      exact circleSetoid_le (r := Setoid.ker fun x => P.markOwner K
        ((liftPoint (hK.isOnSegments_endBand hS hcap hs)).symm
          (oldPoint (endKeep hK hS hcap hs W) x)))
        (fun z => (hown _).1.trans (congrArg (fun y => P.markOwner K
          ((liftPoint (hK.isOnSegments_endBand hS hcap hs)).symm y))
            (oldPoint_partArc (hW.isPartition_endKeep hK hS hcap hs) z)).symm)
        (fun z => (hown _).2.trans (congrArg (fun y => P.markOwner K
          ((liftPoint (hK.isOnSegments_endBand hS hcap hs)).symm y))
            (oldPoint_flipPoint (hW.isPartition_endKeep hK hS hcap hs) z)).symm) hxy
    have e := Option.some_injective _
      ((hf c).symm.trans ((hinv _ _ (Quotient.exact h)).trans (hf c')))
    rw [← Quotient.out_eq c, ← Quotient.out_eq c']
    exact Quotient.sound (show (circleSetoid P.arc P.flipPoint) c.out.1 c'.out.1 from
        Quotient.exact e)
  rw [linearCost, endBound]
  have hcount := hW.count_part_endKeep hK hS hcap hs
  rw [show C.linKey T.count = C.linKey (fun d => partCount (P.IsInner W) d + P.newCount K W d) from
    congrArg C.linKey hcount] at hχ
  rw [Finset.sum_congr rfl fun d _ => congrArg (Nat.cast : ℕ → ℤ) (congrFun hcount d)] at hc
  push_cast at hc ⊢
  have hF' := Int.ofNat_le.2 hF
  linarith

omit hK hS hcap hs in
open Classical in
/-- At a marked edge all points of the curves of the split are inner ones. -/
theorem sum_partCount_inner_marked
    (hm : ∀ d, C.mark d = true → C.kind d = .lake ∧ C.kind (C.flip d) = .lake) :
    ∑ d with C.mark d ∧ C.kind d = .lake, partCount (P.IsInner W) d =
      Nat.card {p : Point P.count // W p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true} := by
  have hinner : ∀ p : Point P.count, C.mark p.1 = true → (P.IsInner W p ↔ W p) := by
    intro p hp
    obtain ⟨hk, hkf⟩ := hm _ hp
    refine ⟨fun h => h p (Setoid.refl' _ p), fun hW₀ q hq => ?_⟩
    let T : Point P.count → Prop := fun q => q = p ∨ q = P.flipPoint p
    have hfix : ∀ q, T q → P.gluePoint q = q := by
      rintro q (rfl | rfl)
      · exact P.gluePoint_eq_self (by rw [hk]; decide)
      · exact P.gluePoint_eq_self (by rw [fst_flipPoint, hkf]; decide)
    have hT : T q := of_circleSetoid_of_step
      (fun z h => ⟨?_, (hfix z h).symm ▸ h⟩) hq (Or.inl rfl : T p)
    · rcases hT with rfl | rfl
      exacts [hW₀, (hW.flip p).2 hW₀]
    · rcases h with rfl | rfl
      exacts [Or.inr rfl, Or.inl (P.flipPoint_flipPoint p)]
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun p =>
    show (W p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true) ↔
      (C.mark p.1 = true ∧ C.kind p.1 = .lake) ∧ P.IsInner W p from
    ⟨fun h => ⟨⟨h.2.2, h.2.1⟩, (hinner p h.2.2).2 h.1⟩,
      fun h => ⟨(hinner p h.1.1).1 h.2, h.1.2, h.1.1⟩⟩)]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    card_eq_sum_card_fiberwise (f := fun p : Point P.count => p.1)
      (t := univ.filter fun d => C.mark d = true ∧ C.kind d = .lake) fun p hp => mem_filter.2
        ⟨mem_univ _, (mem_filter.1 hp).2.1⟩]
  refine sum_congr rfl fun d hd => ?_
  rw [partCount, keptNumbers]
  refine card_bij (fun i _ => ⟨d, i⟩) (fun i hi => ?_)
    (fun i _ j _ e => eq_of_heq (Sigma.mk.inj e).2) fun p hp => ?_
  · simp only [mem_filter, mem_univ, true_and] at hi hd ⊢
    exact ⟨⟨hd, hi⟩, trivial⟩
  · obtain ⟨⟨-, hi⟩, rfl⟩ : (_ ∧ P.IsInner W p) ∧ p.1 = d := by
      simpa only [mem_filter, mem_univ, true_and] using hp
    exact ⟨p.2, by simp [hi], rfl⟩

open Classical in
/-- **The bound beside the old surface**: less the open Euler characteristic of what is left out,
its ends in the lakes and the marks there, more the new marks. -/
theorem endBound_le (hm : ∀ d, C.mark d = true → C.kind d = .lake ∧ C.kind (C.flip d) = .lake) :
    P.endBound K W + 4 * P.lakeEnds (fun p => ¬ W p) +
        Nat.card {p : Point P.count // ¬ W p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true} ≤
      2 * P.linearCost + 8 * P.openEuler (fun p => ¬ W p) +
        ∑ d with C.mark d ∧ C.kind d = .lake, (P.newCount K W d : ℤ) := by
  have hopen := four_mul_eulerChar_le hW.arc hW.flip hS
  have hG := Int.ofNat_le.2 (hW.sum_newCount_glued_le hK hS hcap hs)
  have hkey : C.linKey (fun d => partCount (P.IsInner W) d + P.newCount K W d) =
      C.linKey (partCount (P.IsInner W)) - ∑ d with C.kind d = .glued, (P.newCount K W d : ℤ) := by
    rw [show (fun d => partCount (P.IsInner W) d + P.newCount K W d) =
      partCount (P.IsInner W) + P.newCount K W from rfl, linKey_add,
      hW.linKey_newCount hK hS hcap hs, ← sub_eq_add_neg]
  have hmarks : Nat.card {p : Point P.count // W p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true} +
      Nat.card {p : Point P.count // ¬ W p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true} =
      2 * P.crossings := by
    have hall : (Finset.univ.filter fun p : Point P.count =>
        C.kind p.1 = .lake ∧ C.mark p.1 = true).card = 2 * P.crossings := by
      rw [P.two_mul_crossings, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
        Nat.card_congr (Equiv.subtypeSigmaEquiv (fun d => Fin (P.count d))
          fun d => C.kind d = .lake ∧ C.mark d = true), Nat.card_sigma,
        Finset.sum_subtype (F := inferInstance) (p := fun d => C.kind d = .lake ∧ C.mark d = true)
          _ (by simp [and_comm])]
      simp
    rw [← hall, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Fintype.card_subtype, ← card_filter_add_card_filter_not (s := Finset.univ.filter
        fun p : Point P.count => C.kind p.1 = .lake ∧ C.mark p.1 = true) W, filter_filter,
      filter_filter]
    congr 1 <;> exact congrArg Finset.card (filter_congr fun p _ => by tauto)
  have hmarks' := congrArg (Nat.cast : ℕ → ℤ) hmarks
  have hin := congrArg (Nat.cast : ℕ → ℤ) (hW.sum_partCount_inner_marked hm)
  push_cast at hmarks' hG hin
  rw [endBound, linearCost, hkey]
  push_cast
  rw [Finset.sum_add_distrib]
  linarith

open Classical in
/-- **Beside a least surface the pushed component costs more**: it has fewer points in glued
regions and none more on bridges. -/
theorem linearCost_lt (hG : C.IsGoodStage) (h : P.IsLeastSurface)
    (hconn : (part (hW.isPartition_endKeep hK hS hcap hs)).IsConnected)
    {t : Point (part (hW.isPartition_endKeep hK hS hcap hs)).count → Bool}
    (ht : (part (hW.isPartition_endKeep hK hS hcap hs)).IsCoorientation t)
    (hn : ¬ C.IsNull ((part (hW.isPartition_endKeep hK hS hcap hs)).signedCount t))
    (hfr : ∃ p, W p ∧ ¬ W (P.gluePoint p)) :
    P.linearCost < (part (hW.isPartition_endKeep hK hS hcap hs)).linearCost := by
  set T := part (hW.isPartition_endKeep hK hS hcap hs)
  have hcost : T.cost = T.linearCost + 4 := cost_eq_linearCost_add hG hconn ht hn
  obtain ⟨σ, hσ, hσn⟩ := h.1
  have hP := cost_eq_linearCost_add hG h.isConnected hσ hσn
  by_contra hle
  refine h.false_of_rank_lt ht hn (rank_lt_of_weights_lt (show T.cost ≤ P.cost by omega) ?_)
  have hcount : ∀ d, T.count d = partCount (P.IsInner W) d + P.newCount K W d :=
    congrFun (hW.count_part_endKeep hK hS hcap hs)
  have hsub : ∀ d, partCount (P.IsInner W) d ≤ P.count d := fun d => by
    rw [partCount, keptNumbers]
    exact (card_filter_le _ _).trans (by simp)
  have hbridge : ∑ d with C.IsBridge d, T.count d ≤ ∑ d with C.IsBridge d, P.count d := by
    refine sum_le_sum fun d hd => ?_
    obtain ⟨hk, hkf⟩ := (mem_filter.1 hd).2
    rw [hcount]
    by_cases h0 : P.newCount K W d = 0
    · rw [h0, add_zero]
      exact hsub d
    · rcases kind_ne_glued_of_newCount hK hS hcap hs h0 with e | e
      · rw [hk] at e
        cases e
      · rw [hkf] at e
        cases e
  have hcard : ∀ (keep : Point P.count → Prop),
      ∑ d with C.kind d = .glued, partCount keep d =
        (univ.filter fun p : Point P.count => C.kind p.1 = .glued ∧ keep p).card := fun keep => by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      ← Nat.card_congr (((partEquiv keep).subtypeEquiv
        (p := fun q : Point (partCount keep) => C.kind q.1 = .glued)
        (q := fun p => C.kind p.1.1 = .glued) fun q => Iff.rfl).trans
          ((Equiv.subtypeSubtypeEquivSubtypeInter keep fun p => C.kind p.1 = .glued).trans
            (Equiv.subtypeEquivRight fun p => and_comm))),
      Nat.card_congr (Equiv.subtypeSigmaEquiv (fun d => Fin (partCount keep d))
        fun d => C.kind d = .glued), Nat.card_sigma,
      Finset.sum_subtype (F := inferInstance) (p := fun d => C.kind d = .glued) _ (by simp)]
    simp
  have hglued : ∑ d with C.kind d = .glued, T.count d <
      ∑ d with C.kind d = .glued, P.count d := by
    have hall : ∑ d with C.kind d = .glued, P.count d =
        (univ.filter fun p : Point P.count => C.kind p.1 = .glued).card := by
      have := hcard fun _ => True
      simp only [and_true] at this
      rw [← this]
      exact sum_congr rfl fun d _ => by simp [partCount, keptNumbers]
    have hnew := hW.sum_newCount_glued_le hK hS hcap hs
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hnew
    rw [sum_congr rfl fun d _ => hcount d, sum_add_distrib, hcard, hall]
    refine lt_of_le_of_lt (add_le_add le_rfl hnew) ?_
    rw [← card_union_of_disjoint (disjoint_filter.2 fun p _ h₁ h₂ => h₂.2.2.2 h₁.2)]
    obtain ⟨p, hp, hg⟩ := hfr
    have hk : C.kind p.1 = .glued := by
      by_contra hk
      exact hg (by rwa [P.gluePoint_eq_self hk])
    refine card_lt_card ((Finset.ssubset_iff_of_subset fun q hq => ?_).2
      ⟨p, mem_filter.2 ⟨mem_univ _, hk⟩, fun hq => ?_⟩)
    · simp only [mem_union, mem_filter, mem_univ, true_and] at hq ⊢
      exact hq.elim (·.1) (·.1)
    · simp only [mem_union, mem_filter, mem_univ, true_and] at hq
      rcases hq with ⟨-, hi⟩ | ⟨-, -, hWg, -⟩
      · exact hg (hi _ (circleSetoid_right _ _ p))
      · exact hg hWg
  refine Prod.Lex.toLex_lt_toLex.2 ?_
  rcases hbridge.lt_or_eq with h₁ | h₁
  · exact Or.inl h₁
  · exact Or.inr ⟨h₁, Prod.Lex.toLex_lt_toLex.2 (Or.inl hglued)⟩

end IsEndSplit

/-- Two splits make one. -/
theorem IsEndSplit.union {X Y : Point P.count → Prop} (hX : P.IsEndSplit K X)
    (hY : P.IsEndSplit K Y) : P.IsEndSplit K fun p => X p ∨ Y p where
  arc p := or_congr (hX.arc p) (hY.arc p)
  flip p := or_congr (hX.flip p) (hY.flip p)
  not_isEndPoint p hp h := h.elim (hX.not_isEndPoint p hp) (hY.not_isEndPoint p hp)
  glue p hp hg := hp.elim (fun h => hX.glue p h fun e => hg (Or.inl e))
    fun h => hY.glue p h fun e => hg (Or.inr e)

open Classical in
/-- **The bound is additive.** -/
theorem endBound_union (hK : P.IsEndLakes s b K) {X Y : Point P.count → Prop}
    (hX : P.IsEndSplit K X) (hY : P.IsEndSplit K Y) (hd : ∀ p, X p → ¬ Y p) :
    P.endBound K (fun p => X p ∨ Y p) = P.endBound K X + P.endBound K Y := by
  set Z := fun p => X p ∨ Y p
  have hZ := hX.union hY
  have hinner : ∀ p, P.IsInner Z p ↔ P.IsInner X p ∨ P.IsInner Y p := fun p => by
    refine ⟨fun h => ?_, fun h q hq => h.elim (fun e => Or.inl (e q hq)) fun e => Or.inr (e q hq)⟩
    have hv : ¬ P.IsVerticalPoint K p := fun hv => by
      obtain ⟨q, hq, hA⟩ := hK.exists_isEndPoint hv
      exact hZ.not_isEndPoint q hA (h q hq)
    exact (h p (Setoid.refl' _ p)).imp
      (fun e q hq => (hX.iff_of_not_isVerticalPoint hv hq).1 e)
      fun e q hq => (hY.iff_of_not_isVerticalPoint hv hq).1 e
  have hc : ∀ d, partCount (P.IsInner Z) d =
      partCount (P.IsInner X) d + partCount (P.IsInner Y) d := fun d => by
    simp only [partCount, keptNumbers]
    rw [← card_union_of_disjoint (disjoint_filter.2 fun i _ h₁ h₂ =>
      hd _ (h₁ _ (Setoid.refl' _ _)) (h₂ _ (Setoid.refl' _ _)))]
    congr 1
    ext i
    simp [hinner]
  have hnew : ∀ d, (if P.IsNewIn K Z d then 1 else 0 : ℕ) =
      (if P.IsNewIn K X d then 1 else 0) + if P.IsNewIn K Y d then 1 else 0 := fun d => by
    have hor : P.IsNewIn K Z d ↔ P.IsNewIn K X d ∨ P.IsNewIn K Y d :=
      ⟨fun ⟨h, p, hp, e⟩ => e.imp (fun e => ⟨h, p, hp, e⟩) fun e => ⟨h, p, hp, e⟩,
        fun e => e.elim (fun ⟨h, p, hp, e⟩ => ⟨h, p, hp, Or.inl e⟩)
          fun ⟨h, p, hp, e⟩ => ⟨h, p, hp, Or.inr e⟩⟩
    have hno : P.IsNewIn K X d → ¬ P.IsNewIn K Y d := fun ⟨_, p, hp, e⟩ ⟨_, q, hq, e'⟩ =>
      hd q ((hX.iff_of_curve (Option.some_injective _ (hp.symm.trans hq))).1 e) e'
    by_cases h₁ : P.IsNewIn K X d <;> by_cases h₂ : P.IsNewIn K Y d
    · exact absurd h₂ (hno h₁)
    all_goals simp [hor, h₁, h₂]
  have hn : ∀ d, P.newCount K Z d = P.newCount K X d + P.newCount K Y d := fun d => by
    simp only [newCount, hnew]
    omega
  let r := circleSetoid P.arc P.flipPoint
  let ι : ∀ {A B : Point P.count → Prop}, (∀ p, A p → B p) →
      Quotient (r.comap (Subtype.val : {p // A p} → _)) →
      Quotient (r.comap (Subtype.val : {p // B p} → _)) :=
    fun h => Quotient.map (fun p => ⟨p.1, h p.1 p.2⟩) fun _ _ e => e
  have hF : Nat.card (Quotient (r.comap (Subtype.val : {p // Z p} → _))) =
      Nat.card (Quotient (r.comap (Subtype.val : {p // X p} → _))) +
        Nat.card (Quotient (r.comap (Subtype.val : {p // Y p} → _))) := by
    rw [← Nat.card_sum]
    have key : ∀ p q : {p // Z p}, Quotient.mk (r.comap (Subtype.val : {p // Z p} → _)) p =
        Quotient.mk _ q → r p.1 q.1 := fun p q h =>
            (Quotient.exact h : (r.comap (Subtype.val : {p // Z p} → _)) p q)
    refine (Nat.card_eq_of_bijective
      (Sum.elim (ι fun p => Or.inl) (ι fun p => Or.inr)) ⟨?_, ?_⟩).symm
    · rintro (p | p) (q | q) e <;> obtain ⟨p⟩ := p <;> obtain ⟨q⟩ := q
      · exact congrArg Sum.inl (Quotient.sound (key ⟨p.1, Or.inl p.2⟩ ⟨q.1, Or.inl q.2⟩ e))
      · exact absurd ((hX.iff_of_curve (Quotient.sound
          (key ⟨p.1, Or.inl p.2⟩ ⟨q.1, Or.inr q.2⟩ e))).1 p.2)
          fun h => hd _ h q.2
      · exact absurd ((hX.iff_of_curve (Quotient.sound
          (key ⟨p.1, Or.inr p.2⟩ ⟨q.1, Or.inl q.2⟩ e))).2 q.2)
          fun h => hd _ h p.2
      · exact congrArg Sum.inr (Quotient.sound (key ⟨p.1, Or.inr p.2⟩ ⟨q.1, Or.inr q.2⟩ e))
    · rintro ⟨p⟩
      rcases p.2 with h | h
      exacts [⟨Sum.inl (Quotient.mk _ ⟨p.1, h⟩), rfl⟩, ⟨Sum.inr (Quotient.mk _ ⟨p.1, h⟩), rfl⟩]
  have hlin : (fun d => partCount (P.IsInner Z) d + P.newCount K Z d) =
      (fun d => partCount (P.IsInner X) d + P.newCount K X d) +
        fun d => partCount (P.IsInner Y) d + P.newCount K Y d := funext fun d => by
    simp only [Pi.add_apply, hc, hn]
    omega
  simp only [endBound, r] at hF ⊢
  rw [hlin, linKey_add, hF, Finset.sum_congr rfl fun d _ =>
    congrArg (Nat.cast : ℕ → ℤ) (congrFun hlin d)]
  simp only [Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib]
  ring

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
