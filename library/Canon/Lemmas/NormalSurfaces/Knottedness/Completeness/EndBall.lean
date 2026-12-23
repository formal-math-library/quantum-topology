/-
The end ball beside every component of end lakes of a least surface.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallEnds

/-!
# End balls of least surfaces

Push a least surface off one component of its end lakes. One component of what is pushed has a
class that is not zero, so it costs more than the surface. So what that split leaves out is an open
disc with few ends in lakes and few marks: an end ball. A second component that reaches the lakes
gives two ends at most, and then it is a disc, which never crosses the pattern once. By parity no
seam at the lakes is left unmarked: the unmarked ones would bound a circle of their own.

## Main results

* `PatternedComplex.Pattern.IsEndLakes.exists_isEndBall`: **completeness of end balls.**
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles Finset

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool} {b : Bool}
  {K : Finset (Fin C.size)} {W : Point P.count → Prop}

namespace IsEndLakes

variable (hK : P.IsEndLakes s b K) (hG : C.IsGoodStage) (h : P.IsLeastSurface)
  (hs : P.IsCoorientation s)

include hK hG h hs

open scoped Classical in
/-- A component beside the split has two ends at most with unmarked seams: with one it holds the
two marks outside the split, with two none of its seams at the lakes is marked. -/
private theorem unmarkedEnds_class (hW : P.IsEndSplit K W)
    (hB : 2 * P.linearCost + 2 ≤ P.endBound K W)
    (hM : (univ.filter fun p : Point P.count =>
      ¬ W p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true).card ≤ 2) {q : Point P.count}
    (hq : q ∈ unmarkedEnds P K W) (hA : ¬ P.IsEndPoint K q) :
    let f := (unmarkedEnds P K W).filter fun p => ¬ P.IsEndPoint K p ∧
      Quotient.mk (Relation.EqvGen.setoid (P.IsOffEndStep K)) p =
        Quotient.mk (Relation.EqvGen.setoid (P.IsOffEndStep K)) q
    let M := univ.filter fun p : Point P.count =>
      ¬ W p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true
    f.card ≤ 2 ∧ (f.card = 1 → M.card = 2 ∧ ∀ p ∈ M, P.endClass K q p) ∧
      (f.card = 2 → ∀ p, P.endClass K q p → C.kind p.1 = .lake → P.IsVerticalPoint K p →
        C.mark (P.seam K p) = false) := by
  intro f M
  change M.card ≤ 2 at hM
  have hm := hG.marksOnSeams
  have hcard : ∀ T : Point P.count → Prop,
      Nat.card {p // T p} = (univ.filter fun p => T p).card := fun T => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have mF := @mem_unmarkedEnds (C := C) (P := P) (K := K) (W := W)
  have hclass : ∀ {x y : Point P.count}, P.endClass K x y → (¬ P.IsEndPoint K x) →
      ¬ P.IsEndPoint K y := fun {x y} hxy hA hy =>
    (hK.isEndSplit_endClass hA).not_isEndPoint y hy hxy
  obtain ⟨hWq, hkq, hvq, -⟩ := mF.1 hq
  obtain ⟨htwo, hone⟩ := hK.pocket hG h hs hW hB hWq hA hkq hvq
  simp only [hcard] at htwo hone
  set J := univ.filter fun p : Point P.count =>
    P.endClass K q p ∧ C.kind p.1 = .lake ∧ P.IsVerticalPoint K p with hJ
  set Q := univ.filter fun p : Point P.count =>
    P.endClass K q p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true with hQ
  set N' := univ.filter fun p : Point P.count => P.endClass K q p ∧ C.kind p.1 = .lake ∧
    P.IsVerticalPoint K p ∧ C.mark (P.seam K p) = true
  replace htwo : J.card = 2 := by convert htwo
  replace hone : Q.card + 2 * N'.card ≠ 2 := by convert hone
  have hmem : ∀ p, Quotient.mk (Relation.EqvGen.setoid (P.IsOffEndStep K)) p =
      Quotient.mk (Relation.EqvGen.setoid (P.IsOffEndStep K)) q ↔ P.endClass K q p := fun p =>
    ⟨fun e => Setoid.symm' _ (Quotient.exact e), fun e => Quotient.sound (Setoid.symm' _ e)⟩
  have hf : f = J.filter fun p => ¬ C.mark (P.seam K p) = true := by
    ext p
    simp only [f, hJ, mem_filter, mem_univ, true_and, mF, hmem, Bool.not_eq_true]
    exact ⟨fun ⟨⟨_, hk, hv, hf⟩, _, hc⟩ => ⟨⟨hc, hk, hv⟩, hf⟩,
      fun ⟨⟨hc, hk, hv⟩, hf⟩ =>
        ⟨⟨hW.not_mem_of_endClass hWq hc, hk, hv, hf⟩, hclass hc hA, hc⟩⟩
  have hsum := card_filter_add_card_filter_not (s := J) fun p => C.mark (P.seam K p) = true
  rw [← hf, show J.filter (fun p => C.mark (P.seam K p) = true) = N' by
    ext p; simp [hJ, N', and_assoc]] at hsum
  refine ⟨by omega, fun e => ?_, fun e p hc hk hv => ?_⟩
  · have hsub : Q ⊆ M := fun p hp => by
      obtain ⟨-, hc, hk, hmk⟩ := mem_filter.1 hp
      exact mem_filter.2 ⟨mem_univ _, hW.not_mem_of_endClass hWq hc, hk, hmk⟩
    have hQ2 : 2 ∣ Q.card :=
      (Equiv.Perm.even_card_of_involutive (fun p _ => P.flipPoint_flipPoint p)
        (fun p _ => P.flipPoint_ne p) fun p hp => by
        obtain ⟨-, hc, hk, hmk⟩ := mem_filter.1 hp
        exact mem_filter.2 ⟨mem_univ _, ((hK.isEndSplit_endClass hA).flip p).2 hc,
          by rw [fst_flipPoint]; exact (hm _ hmk).2,
          by rw [fst_flipPoint, C.mark_flip, hmk]⟩).two_dvd
    have heq : Q = M := by
      have := card_le_card hsub
      refine eq_of_subset_of_card_le hsub ?_
      omega
    refine ⟨?_, fun p hp => (mem_filter.1 (heq ▸ hp)).2.1⟩
    have := congrArg Finset.card heq
    omega
  · have hall : f = J := eq_of_subset_of_card_le (hf ▸ filter_subset _ _) (by omega)
    have : p ∈ f := hall ▸ mem_filter.2 ⟨mem_univ _, hc, hk, hv⟩
    exact (mF.1 (mem_filter.1 this).1).2.2.2

omit h in
open scoped Classical in
/-- The unmarked ends at end points come in pairs. -/
private theorem two_dvd_card_unmarked_endPoints (hW : P.IsEndSplit K W) :
    2 ∣ ((unmarkedEnds P K W).filter fun p => P.IsEndPoint K p).card :=
  (Equiv.Perm.even_card_of_involutive (fun p _ => P.arc_arc p) (fun p _ => P.arc_ne p)
    fun p hp => by
    obtain ⟨hp, hA⟩ := mem_filter.1 hp
    obtain ⟨hWp, hkp, -, hfp⟩ := mem_unmarkedEnds.1 hp
    have hA' := hK.isEndPoint_arc hA
    exact mem_filter.2 ⟨mem_unmarkedEnds.2 ⟨fun e => hWp ((hW.arc p).1 e), by rwa [P.kind_arc],
      isVerticalPoint_of_isEndPoint hA',
      by rw [(hK.mark_seam_arc hG.steady hG.separateCaps hs hA).2, hfp]⟩, hA'⟩).two_dvd

open scoped Classical in
/-- **The count of the unmarked seams**: outside a costly split the surface is an open disc, no
unmarked seam there is at a mark or has its point ending on the split, and a component with such a
seam has all its seams at the lakes unmarked. -/
private theorem unmarkedEnds_spec (hW : P.IsEndSplit K W) (hne : ∃ p, W p)
    (hB : 2 * P.linearCost + 2 ≤ P.endBound K W) {p₀ : Point P.count}
    (hAa : P.IsEndPoint K p₀) (hka : C.kind p₀.1 = .lake) :
    P.openEuler (fun q => ¬ W q) = 1 ∧
      (∀ p ∈ unmarkedEnds P K W, ¬ W (P.lakeMate p) ∧ C.mark p.1 = false) ∧
      ∀ q ∈ unmarkedEnds P K W, ¬ P.IsEndPoint K q → ∀ p, P.endClass K q p →
        C.kind p.1 = .lake → P.IsVerticalPoint K p → C.mark (P.seam K p) = false := by
  have hS := hG.steady
  have hcap := hG.separateCaps
  have hm := hG.marksOnSeams
  have hcard : ∀ T : Point P.count → Prop,
      Nat.card {p // T p} = (univ.filter fun p => T p).card := fun T => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hb := hW.endBound_add_le hK hS hcap hs hm
  have ho := hW.openEuler_compl_le_one hK h.isConnected hne
  have heven := hW.two_dvd_card_lakeVertical hS hcap
  simp only [hcard] at hb heven
  set V := univ.filter fun p : Point P.count =>
    W p ∧ C.kind p.1 = .lake ∧ P.IsVerticalPoint K p with hV
  set N := univ.filter fun p : Point P.count => W p ∧ C.kind p.1 = .lake ∧
    P.IsVerticalPoint K p ∧ C.mark (P.seam K p) = true
  set M := univ.filter fun p : Point P.count => ¬ W p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true
  replace hb : P.endBound K W + 4 * (V.card : ℤ) + M.card ≤
      2 * P.linearCost + 8 * P.openEuler (fun q => ¬ W q) + 2 * (N.card : ℤ) := by convert hb
  replace heven : 2 ∣ V.card := by convert heven
  have hNV : N.card ≤ V.card := card_le_card fun p hp => by
    obtain ⟨-, hw, hkp, hvp, -⟩ := mem_filter.1 hp
    exact mem_filter.2 ⟨mem_univ _, hw, hkp, hvp⟩
  have hone : P.openEuler (fun q => ¬ W q) = 1 := by omega
  have hVne : V.card ≠ 0 := by convert hK.lakeVertical_nonempty hG h hW hne hone hAa hka
  have mF := @mem_unmarkedEnds (C := C) (P := P) (K := K) (W := W)
  set F := unmarkedEnds P K W with hF
  set G₀ := F.filter fun p => W (P.lakeMate p)
  set G₁ := F.filter fun p => ¬ W (P.lakeMate p) ∧ C.mark p.1 = true
  have hGV : G₀.card + N.card ≤ V.card := hK.card_unmarked_mate_add hG hs hW
  have hGM : 2 * G₁.card ≤ M.card := hK.two_mul_card_unmarked_mark hG hs hW
  have hrest := hK.two_dvd_card_unmarked_rest hG hs (W := W)
  rw [← hF] at hrest
  have hsplit : F.card =
      G₀.card + G₁.card + (F.filter fun p => ¬ W (P.lakeMate p) ∧ ¬ C.mark p.1 = true).card :=
    card_eq_filter_add_filter F (fun p => W (P.lakeMate p)) fun p => C.mark p.1 = true
  have hAeven : 2 ∣ (F.filter fun p => P.IsEndPoint K p).card :=
    hK.two_dvd_card_unmarked_endPoints hG hs hW
  let r : Setoid (Point P.count) := Relation.EqvGen.setoid (P.IsOffEndStep K)
  have hclass : ∀ {x y : Point P.count}, P.endClass K x y → (¬ P.IsEndPoint K x) →
      ¬ P.IsEndPoint K y := fun {x y} hxy hA hy =>
    (hK.isEndSplit_endClass hA).not_isEndPoint y hy hxy
  have hM₂ : M.card ≤ 2 := by omega
  have hfib : ∀ q ∈ F, ¬ P.IsEndPoint K q →
      let f := (F.filter fun p => ¬ P.IsEndPoint K p ∧ Quotient.mk r p = Quotient.mk r q)
      f.card ≤ 2 ∧ (f.card = 1 → M.card = 2 ∧ ∀ p ∈ M, P.endClass K q p) ∧
        (f.card = 2 → ∀ p, P.endClass K q p → C.kind p.1 = .lake → P.IsVerticalPoint K p →
          C.mark (P.seam K p) = false) := fun q hq hA => by
    convert hK.unmarkedEnds_class hG h hs hW hB (by convert hM₂) hq hA
  have hno : ∀ q ∈ F, ¬ P.IsEndPoint K q →
      (F.filter fun p => ¬ P.IsEndPoint K p ∧ Quotient.mk r p = Quotient.mk r q).card ≠ 1 := by
    intro q hq hA hone
    obtain ⟨-, hone', -⟩ := hfib q hq hA
    obtain ⟨hM2, hMq⟩ := hone' hone
    have hG₁ : G₁.card = 0 := card_eq_zero.2 <| filter_eq_empty_iff.2 fun p hp ⟨_, hmk⟩ => by
      obtain ⟨hWp, hkp, hvp, -⟩ := mF.1 hp
      have hg : C.kind (C.flip p.1) ≠ .glued := by rw [(hm _ hmk).2]; decide
      exact hclass (hMq p (mem_filter.2 ⟨mem_univ _, hWp, hkp, hmk⟩)) hA
        (hK.mark_seam_of_lake hS hcap hs hm hG.closedMarks hkp hvp hg).1
    have hothers : 2 ∣ ((F.filter fun p => ¬ P.IsEndPoint K p).filter
        fun p => ¬ Quotient.mk r p = Quotient.mk r q).card := by
      refine two_dvd_card_off_class _ _ q (fun p hp => ?_) fun p hp h1 => ?_ <;>
        obtain ⟨hpF, hpA⟩ := mem_filter.1 hp
      · rw [filter_filter]
        exact (hfib p hpF hpA).1
      · rw [filter_filter] at h1
        obtain ⟨hM, hMp⟩ := (hfib p hpF hpA).2.1 h1
        obtain ⟨m, hmM⟩ := card_pos.1 (by omega : 0 < M.card)
        exact Quotient.sound (Setoid.trans' r (hMp m hmM) (Setoid.symm' r (hMq m hmM)))
    have h₁ := card_filter_add_card_filter_not (s := F) fun p => P.IsEndPoint K p
    have h₂ := card_filter_add_card_filter_not (s := F.filter fun p => ¬ P.IsEndPoint K p)
      fun p => Quotient.mk r p = Quotient.mk r q
    rw [filter_filter] at h₂
    omega
  have hPeven : 2 ∣ (F.filter fun p => ¬ P.IsEndPoint K p).card := by
    rw [card_eq_sum_card_image (Quotient.mk r)]
    refine dvd_sum fun c hc => ?_
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hc
    obtain ⟨hpF, hpA⟩ := mem_filter.1 hp
    have := (hfib p hpF hpA).1
    have := hno p hpF hpA
    rw [filter_filter]
    omega
  have h₁ := card_filter_add_card_filter_not (s := F) fun p => P.IsEndPoint K p
  have hG₀ : G₀.card = 0 := by omega
  have hG₁ : G₁.card = 0 := by omega
  refine ⟨hone, fun p hp => ?_, fun q hq hqA => ?_⟩
  · have hWm : ¬ W (P.lakeMate p) := (filter_eq_empty_iff.1 (card_eq_zero.1 hG₀)) hp
    exact ⟨hWm, Bool.eq_false_iff.2 fun e =>
      (filter_eq_empty_iff.1 (card_eq_zero.1 hG₁)) hp ⟨hWm, e⟩⟩
  · obtain ⟨hle, -, hfull⟩ := hfib q hq hqA
    have := hno q hq hqA
    have hpos : 0 < (F.filter fun x => ¬ P.IsEndPoint K x ∧
        Quotient.mk r x = Quotient.mk r q).card :=
      card_pos.2 ⟨q, mem_filter.2 ⟨hq, hqA, rfl⟩⟩
    exact hfull (by omega)

/-- **The seams at the lakes are marked**: otherwise the unmarked ones would bound a circle of
their own. -/
private theorem mark_eq_true (hW : P.IsEndSplit K W) (hne : ∃ p, W p)
    (hB : 2 * P.linearCost + 2 ≤ P.endBound K W) {e : Fin C.size} (he : e ∈ K)
    (hk : C.kind (C.flip e) = .lake) : C.mark e = true := by
  by_contra hef
  have hS := hG.steady
  have hcap := hG.separateCaps
  obtain ⟨a, hka, hAa, hfa⟩ := hK.mark_seam_endPoint he hk
  set p₀ : Point P.count := ⟨C.rot e, ⟨0, a⟩⟩
  obtain ⟨hone, hmF, hfull⟩ := hK.unmarkedEnds_spec hG h hs hW hne hB hAa hka
  have hclosed := @fun S => not_closedBoundary (A := fun p => ¬ W p) (S := S)
    (fun p => not_congr (hW.arc p))
    (fun p => not_congr (hW.flip p)) (hW.connected_compl hK h.isConnected)
    (hW.exists_frontier_compl hK h.isConnected hne) hone
  have mF := @mem_unmarkedEnds (C := C) (P := P) (K := K) (W := W)
  set F := unmarkedEnds P K W
  let S : Point P.count → Prop := fun p => ¬ W p ∧ C.kind p.1 = .lake ∧
    ((P.IsEndPoint K p ∧ C.mark (P.seam K p) = false) ∨
      (¬ P.IsEndPoint K p ∧ ∃ q ∈ F, ¬ P.IsEndPoint K q ∧ P.endClass K q p))
  refine hclosed S (fun p hp => ⟨hp.1, hp.2.1⟩) (fun p hp => ?_) ?_ p₀
    ⟨hW.not_isEndPoint _ hAa, hka, Or.inl ⟨hAa, by rw [hfa]; simpa using hef⟩⟩
  · obtain ⟨hWp, hkp, hp⟩ := hp
    refine ⟨fun e => hWp ((hW.arc p).1 e), by rwa [P.kind_arc], ?_⟩
    rcases hp with ⟨hA, hf⟩ | ⟨hA, q, hq, hqA, hc⟩
    · exact Or.inl ⟨hK.isEndPoint_arc hA, by rw [(hK.mark_seam_arc hS hcap hs hA).2, hf]⟩
    · exact Or.inr ⟨fun e => hA ((hK.isEndPoint_arc_iff p).1 e), q, hq, hqA,
        ((hK.isEndSplit_endClass hqA).arc p).2 hc⟩
  intro p x hp hx
  obtain ⟨hWp, hkp, hp⟩ := hp
  obtain ⟨hmne, hm₂, hpm, hall⟩ := lakeMate_spec hS hkp
  have key : ¬ W (P.lakeMate p) ∧ S (P.lakeMate p) := by
    by_cases hv : P.IsVerticalPoint K p
    · have hf : C.mark (P.seam K p) = false := by
        rcases hp with ⟨-, hf⟩ | ⟨-, q, hq, hqA, hc⟩
        · exact hf
        · exact hfull q hq hqA p hc hkp hv
      have hpF : p ∈ F := mF.2 ⟨hWp, hkp, hv, hf⟩
      obtain ⟨hWm, hmk⟩ := hmF p hpF
      have hfm := ((hK.mark_seam_lakeMate hG hs hkp hv).2 hmk).trans hf
      have hvm := (isVerticalPoint_lakeMate hS hkp).2 hv
      have hkm := kind_lakeMate hS hcap hkp
      refine ⟨hWm, hWm, hkm, ?_⟩
      by_cases hA : P.IsEndPoint K (P.lakeMate p)
      · exact Or.inl ⟨hA, hfm⟩
      · exact Or.inr ⟨hA, _, mF.2 ⟨hWm, hkm, hvm, hfm⟩, hA, Relation.EqvGen.refl _⟩
    · obtain ⟨hA, -⟩ | ⟨hA, q, hq, hqA, hc⟩ := hp
      · exact absurd (isVerticalPoint_of_isEndPoint hA) hv
      · have hWm : ¬ W (P.lakeMate p) := fun e => hWp ((hW.lakeMate_iff hS hkp hv).1 e)
        exact ⟨hWm, hWm, kind_lakeMate hS hcap hkp, Or.inr ⟨fun e => hv
          ((isVerticalPoint_lakeMate hS hkp).1 (isVerticalPoint_of_isEndPoint e)), q, hq, hqA,
          ((hK.isEndSplit_endClass hqA).lakeMate_iff hS hkp hv).2 hc⟩⟩
  have hin : ∀ y, circleSetoid P.flipPoint P.gluePoint p y → ¬ W y := fun y hy => by
    rcases hall y hy with rfl | rfl | rfl | rfl
    exacts [hWp, fun e => hWp ((hW.flip p).1 e), fun e => key.1 ((hW.flip _).1 e), key.1]
  refine ⟨fun hfr => hfr.2 (hin _ (Setoid.trans' _ hx (circleSetoid_right _ _ x))), fun hkx => ?_⟩
  rcases hall x hx with rfl | rfl | rfl | rfl
  · exact ⟨hWp, hkp, hp⟩
  · have hg : ¬ C.kind (C.flip p.1) = .glued := by
      rw [fst_flipPoint] at hkx
      rw [hkx]
      decide
    simpa [lakeMate, if_neg hg] using key.2
  · by_cases hg : C.kind (C.flip p.1) = .glued
    · rw [lakeMate, if_pos hg, P.flipPoint_flipPoint, fst_gluePoint, C.kind_glue,
        fst_flipPoint, hg] at hkx
      cases hkx
    · rw [lakeMate, if_neg hg, P.flipPoint_flipPoint]
      exact ⟨hWp, hkp, hp⟩
  · exact key.2

/-- **Completeness of end balls**: beside every component of end lakes of a least surface of
non-zero class lies an end ball. -/
theorem exists_isEndBall (hn : ¬ C.IsNull (P.signedCount s)) :
    ∃ U, P.IsEndBall s K b U := by
  classical
  obtain ⟨W, hW, hne, hB⟩ := hK.exists_split_endBound hG h hs hn
  have hS := hG.steady
  have hcap := hG.separateCaps
  have hb := hW.endBound_add_le hK hS hcap hs hG.marksOnSeams
  have ho := hW.openEuler_compl_le_one hK h.isConnected hne
  have hn₁ : Nat.card {p : Point P.count // W p ∧ C.kind p.1 = .lake ∧ P.IsVerticalPoint K p ∧
      C.mark (P.seam K p) = true} ≤
      Nat.card {p : Point P.count // W p ∧ C.kind p.1 = .lake ∧ P.IsVerticalPoint K p} :=
    Nat.card_le_card_of_injective (fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1⟩)
      fun p p' e => Subtype.ext (congrArg Subtype.val e :)
  have hk₁ : Nat.card {p : Point P.count //
      ¬ W p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true ∧ P.IsInner (fun q => ¬ W q) p} ≤
      Nat.card {p : Point P.count // ¬ W p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true} :=
    Nat.card_le_card_of_injective (fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1⟩)
      fun p p' e => Subtype.ext (congrArg Subtype.val e :)
  exact ⟨fun p => ¬ W p,
    { isEndLakes := hK
      arc := fun p => not_congr (hW.arc p)
      flip := fun p => not_congr (hW.flip p)
      of_isEndPoint := hW.not_isEndPoint
      connected := hW.connected_compl hK h.isConnected
      exists_frontier := hW.exists_frontier_compl hK h.isConnected hne
      frontier := fun p hp => hW.isEndSide_of_isFrontier hK hp
      openEuler_eq := by omega
      full := fun e he hk => hK.mark_eq_true hG h hs hW hne hB he hk
      crossings_le := by
        rw [hW.lakeEnds_compl hK hS hcap, innerMarks]
        omega }⟩

end IsEndLakes

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
