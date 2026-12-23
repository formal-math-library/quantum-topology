import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.Cylinders
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.SecondMove
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.Tubes
import Canon.Other.Proofs.Lemmas.LinkHomology.ReidemeisterTwo.Homology

/-!
# Twin second moves

A second move at switched crossings is, seen in the twin diagrams, a second move with the two new
crossings in exchanged order. The maps of the two are twins: the straight smoothing and the one
with the small circle are balanced, and moving the `1` between the two crossings keeps the gauge.

## Main results

* `LinkHomology.switchGauge_append`: two switched crossings added at the end;
* `LinkHomology.carriesPair_two`, `LinkHomology.carriesPair_retract`;
* `LinkHomology.Twin.IsTwoStep.isTwinMap`, `LinkHomology.Twin.IsTwoStep.isTwinMap_retract`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory Finset
open VirtualTangleDiagram (ofLinkDiagram)

/-- Two switched crossings added after all others, the second `1`-smoothed, change the gauge by
the switched `0`-smoothed crossings, up to a sign. -/
theorem switchGauge_append {n n' m m' : ℕ} {π : Fin n → Fin n'} {π' : Fin m → Fin m'}
    {ι : Fin n → Fin m} {ι' : Fin n' → Fin m'} (hι : StrictMono ι) (hι' : StrictMono ι')
    {a b : Fin m} (hall : ∀ x, x = a ∨ x = b ∨ ∃ y, ι y = x) (hab : a < b) (hιa : ∀ x, ι x < a)
    (hπ : ∀ x, π' (ι x) = ι' (π x)) (hπa : ∀ x, ι' x < π' a) (hπb : ∀ x, ι' x < π' b)
    {arc : Finset (Fin n)} {odd : Fin n → Bool} {odd' : Fin m → Bool}
    (hodd : ∀ x ∈ arc, odd' (ι x) = odd x) (B : Finset (Fin n)) :
    switchGauge π' (insert a (insert b (arc.image ι))) odd' (insert b (B.image ι)) =
      switchGauge π arc odd B + ((arc \ B).card : ZMod 2) + 1 + bit (odd' b) := by
  classical
  have hιb : ∀ x, ι x < b := fun x => (hιa x).trans hab
  have huniv : (Finset.univ : Finset (Fin m)) = insert a (insert b (Finset.univ.image ι)) := by
    ext x
    simpa using hall x
  have hsum : ∀ g : Fin m → ZMod 2, ∑ x, g x = g a + (g b + ∑ y, g (ι y)) := fun g => by
    rw [huniv, Finset.sum_insert, Finset.sum_insert,
      Finset.sum_image fun _ _ _ _ e => hι.injective e]
    · simpa using fun y => (hιb y).ne
    · simpa [hab.ne] using fun y => (hιa y).ne
  have mem_arc : ∀ x, ι x ∈ insert a (insert b (arc.image ι)) ↔ x ∈ arc := fun x => by
    simp [(hιa x).ne, (hιb x).ne, hι.injective.eq_iff]
  have mem_B : ∀ x, ι x ∈ insert b (B.image ι) ↔ x ∈ B := fun x => by
    simp [(hιb x).ne, hι.injective.eq_iff]
  have haB : a ∉ insert b (B.image ι) := by
    simpa [hab.ne] using fun y _ => (hιa y).ne
  have hold : ∀ x y, pairTerm π' (insert a (insert b (arc.image ι))) (insert b (B.image ι))
      (ι x) (ι y) = pairTerm π arc B x y := fun x y => by
    simp only [pairTerm, mem_arc, mem_B, hπ, hι'.lt_iff_lt, hι.lt_iff_lt]
  have holda : ∀ x, pairTerm π' (insert a (insert b (arc.image ι))) (insert b (B.image ι))
      (ι x) a = 0 := fun x => by
    simp only [pairTerm, mem_arc, mem_B, haB, hπ, hιa, (hπa _).not_gt]
    cases decide (x ∈ arc) <;> cases decide (x ∈ B) <;> simp [pairGauge, bit]
  have holdb : ∀ x, pairTerm π' (insert a (insert b (arc.image ι))) (insert b (B.image ι))
      (ι x) b = bit (decide (x ∈ arc) && !decide (x ∈ B)) := fun x => by
    simp only [pairTerm, mem_arc, mem_B, hπ, hιb, (hπb _).not_gt]
    cases decide (x ∈ arc) <;> cases decide (x ∈ B) <;> simp [pairGauge, bit]
  have hnew : pairTerm π' (insert a (insert b (arc.image ι))) (insert b (B.image ι)) a b = 1 := by
    simp [pairTerm, hab, haB, pairGauge, bit]
  have hzero : ∀ {x y}, ¬x < y →
      pairTerm π' (insert a (insert b (arc.image ι))) (insert b (B.image ι)) x y = 0 :=
    fun h => if_neg h
  have hcard : ((arc \ B).card : ZMod 2) = ∑ x, bit (decide (x ∈ arc) && !decide (x ∈ B)) := by
    simp only [bit, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    rw [Finset.sum_boole]
    congr 2
    ext x
    simp
  have hodd' : ∀ x, bit (decide (x ∈ arc) && decide (x ∈ B) && odd' (ι x)) =
      bit (decide (x ∈ arc) && decide (x ∈ B) && odd x) := fun x => by
    by_cases hx : x ∈ arc
    · rw [hodd x hx]
    · simp [hx]
  rw [switchGauge, switchGauge, hsum, hsum, hsum (fun y => pairTerm π' _ _ b y),
    hsum fun x => bit (decide (x ∈ insert a (insert b (arc.image ι))) &&
      decide (x ∈ insert b (B.image ι)) && odd' x)]
  simp only [hsum (fun y => pairTerm π' _ _ (ι _) y), hold, holda, holdb, hnew,
    hzero (lt_irrefl a), hzero (lt_irrefl b), hzero hab.not_gt,
    fun y => hzero (hιa y).not_gt, fun y => hzero (hιb y).not_gt, mem_arc, mem_B, hodd',
    Finset.mem_insert_self, Finset.mem_insert_of_mem, haB, decide_true, decide_false,
    Bool.and_false, Bool.false_and, Bool.true_and, Finset.sum_add_distrib,
    Finset.sum_const_zero, hcard]
  simp only [bit, Bool.false_eq_true, if_false]
  ring

variable {k : Type*} [CommRing k] {D E : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
  {hE : (ofLinkDiagram E).IsPlanar} (M : ReidemeisterTwoData D E)
  {p q : MarkedPoint D.toUnorientedDiagram} {p' q' : MarkedPoint E.toUnorientedDiagram}

private theorem mem_straight {a : MarkedPoint D.toUnorientedDiagram}
    {a' : MarkedPoint E.toUnorientedDiagram} (ha : ∀ B,
      markedCircle a' (M.liftState B) = markedCircle (M.identify a) (M.liftState B))
    (B : Finset (Fin D.numCrossings)) :
    markedCircle (M.identify a) (insert M.crossingB (B.image M.old)) =
      markedCircle a' (insert M.crossingB (B.image M.old)) := by
  rw [← show M.liftState B = insert M.crossingB (B.image M.old) from Finset.union_singleton ..]
  exact (ha B).symm

private theorem not_small {a' : MarkedPoint E.toUnorientedDiagram} (ha : ¬M.IsInnerPoint a')
    (B : Finset (Fin D.numCrossings)) :
    markedCircle a' (insert M.crossingA (B.image M.old)) ≠
      markedCircle (.inl (M.crossingA, M.s)) (insert M.crossingA (B.image M.old)) := fun e =>
  ha ((M.markedCircle_small (Finset.mem_insert_self _ _)
    (by simp [M.crossingA_ne_crossingB.symm, M.old_ne_crossingB])).1 e)

/-- A second move carries points to the points off the bigon on their straight circles. -/
theorem carriesPair_two (hp' : ¬M.IsInnerPoint p') (hq' : ¬M.IsInnerPoint q')
    (hp : ∀ B, markedCircle p' (M.liftState B) = markedCircle (M.identify p) (M.liftState B))
    (hq : ∀ B, markedCircle q' (M.liftState B) = markedCircle (M.identify q) (M.liftState B)) :
    CarriesPair (M.formalEntry k hD hE : allStates k hD ⟶ allStates k hE) p q p' q' := by
  classical
  refine carriesPair_of_entries fun (B : Finset (Fin D.numCrossings))
    (C : Finset (Fin E.numCrossings)) => ?_
  suffices ∀ a b a' b', ¬M.IsInnerPoint a' → ¬M.IsInnerPoint b' →
      (∀ B, markedCircle a' (M.liftState B) = markedCircle (M.identify a) (M.liftState B)) →
      (∀ B, markedCircle b' (M.liftState B) = markedCircle (M.identify b) (M.liftState B)) →
      tubeEnd k hD B a b ≫ M.formalEntry k hD hE B C =
        M.formalEntry k hD hE B C ≫ tubeEnd k hE C a' b' from
    ⟨this p p p' p' hp' hp' hp hp, this p q p' q' hp' hq' hp hq,
      this q q q' q' hq' hq' hq hq⟩
  intro a b a' b' ha' hb' ha hb
  simp only [ReidemeisterTwoData.formalEntry]
  split_ifs with h₁ h₂
  · subst h₁
    exact tubeEnd_comp_pointSurface ⟨a, M.identify a, rfl, rfl, mem_straight M ha B⟩
      ⟨b, M.identify b, rfl, rfl, mem_straight M hb B⟩
  · subst h₂
    exact tubeEnd_comp_pointSurface ⟨a, a', ⟨mem_straight M ha B, not_small M ha' B⟩, rfl, rfl⟩
      ⟨b, b', ⟨mem_straight M hb B, not_small M hb' B⟩, rfl, rfl⟩
  · simp

/-- The retraction of a second move carries them back. -/
theorem carriesPair_retract (hp' : ¬M.IsInnerPoint p') (hq' : ¬M.IsInnerPoint q')
    (hp : ∀ B, markedCircle p' (M.liftState B) = markedCircle (M.identify p) (M.liftState B))
    (hq : ∀ B, markedCircle q' (M.liftState B) = markedCircle (M.identify q) (M.liftState B)) :
    CarriesPair (M.retractEntry k hD hE : allStates k hE ⟶ allStates k hD) p' q' p q := by
  classical
  refine carriesPair_of_entries fun (C : Finset (Fin E.numCrossings))
    (B : Finset (Fin D.numCrossings)) => ?_
  suffices ∀ a b a' b', ¬M.IsInnerPoint a' → ¬M.IsInnerPoint b' →
      (∀ B, markedCircle a' (M.liftState B) = markedCircle (M.identify a) (M.liftState B)) →
      (∀ B, markedCircle b' (M.liftState B) = markedCircle (M.identify b) (M.liftState B)) →
      tubeEnd k hE C a' b' ≫ M.retractEntry k hD hE C B =
        M.retractEntry k hD hE C B ≫ tubeEnd k hD B a b from
    ⟨this p p p' p' hp' hp' hp hp, this p q p' q' hp' hq' hp hq,
      this q q q' q' hq' hq' hq hq⟩
  intro a b a' b' ha' hb' ha hb
  simp only [ReidemeisterTwoData.retractEntry]
  split_ifs with h₁ h₂
  · subst h₁
    exact tubeEnd_comp_pointSurface ⟨M.identify a, a, rfl, mem_straight M ha B, rfl⟩
      ⟨M.identify b, b, rfl, mem_straight M hb B, rfl⟩
  · subst h₂
    simp only [Preadditive.comp_neg, Preadditive.neg_comp]
    exact congrArg Neg.neg (tubeEnd_comp_pointSurface
      ⟨a', a, ⟨mem_straight M ha B, not_small M ha' B⟩, rfl, rfl⟩
      ⟨b', b, ⟨mem_straight M hb B, not_small M hb' B⟩, rfl, rfl⟩)
  · simp

namespace Twin

variable {k : Type*} [CommRing k] {D D' E E' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar} {hE : (ofLinkDiagram E).IsPlanar}
  {hE' : (ofLinkDiagram E').IsPlanar}

/-- Two second moves between twins that add two switched crossings next to each other on the arc,
in exchanged order, and agree on the rest. -/
structure IsTwoStep (τ : Twin D D') (τ' : Twin E E') (M : ReidemeisterTwoData D E)
    (M' : ReidemeisterTwoData D' E') : Prop where
  /-- The old crossings correspond as before. -/
  crossing_old : ∀ c, τ'.crossing (M.old c) = M'.old (τ.crossing c)
  /-- The first new crossing becomes the second. -/
  crossing_crossingA : τ'.crossing M.crossingA = M'.crossingB
  /-- The second new crossing becomes the first. -/
  crossing_crossingB : τ'.crossing M.crossingB = M'.crossingA
  /-- Both are switched. -/
  arc_eq : τ'.arc = insert M.crossingA (insert M.crossingB (τ.arc.image M.old))
  /-- The old crossings keep the parity of their places. -/
  odd_old : ∀ c ∈ τ.arc, τ'.odd (M.old c) = τ.odd c
  /-- The new ones lie at places of both parities. -/
  odd_ne : τ'.odd M.crossingA ≠ τ'.odd M.crossingB
  /-- Identified points correspond, up to their circles. -/
  identify : ∀ B p, markedCircle (τ'.point (M.identify p)) (M'.liftState (τ.state B)) =
    markedCircle (M'.identify (τ.point p)) (M'.liftState (τ.state B))
  /-- The small circles correspond. -/
  inner : M'.IsInnerPoint (τ'.point (.inl (M.crossingA, M.s)))

namespace IsTwoStep

variable {τ : Twin D D'} {τ' : Twin E E'} {M : ReidemeisterTwoData D E}
  {M' : ReidemeisterTwoData D' E'} (h : IsTwoStep τ τ' M M') (B : Finset (Fin D.numCrossings))
include h

theorem old_mem_arc_iff (c : Fin D.numCrossings) : M.old c ∈ τ'.arc ↔ c ∈ τ.arc := by
  simp [h.arc_eq, M.old_ne_crossingA, M.old_ne_crossingB, M.old_injective.eq_iff]

theorem crossingA_mem : M.crossingA ∈ τ'.arc := by simp [h.arc_eq]

theorem crossingB_mem : M.crossingB ∈ τ'.arc := by simp [h.arc_eq]

/-- With one of the new crossings `1`-smoothed the other is so in the twin. -/
theorem state_insert {x y : Fin E.numCrossings}
    (hxy : x = M.crossingA ∧ y = M.crossingB ∨ x = M.crossingB ∧ y = M.crossingA) :
    τ'.state (insert x (B.image M.old)) =
      insert (τ'.crossing y) ((τ.state B).image M'.old) := by
  have hne := M.crossingA_ne_crossingB
  have e : symmDiff (insert x (B.image M.old)) τ'.arc =
      insert y ((symmDiff B τ.arc).image M.old) := by
    ext z
    simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_image]
    by_cases hA : z = M.crossingA
    · subst hA
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [h.crossingA_mem, hne, M.old_ne_crossingA]
    by_cases hB : z = M.crossingB
    · subst hB
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [h.crossingB_mem, hne.symm, M.old_ne_crossingB]
    obtain ⟨w, rfl⟩ := M.exists_old_of_ne hA hB
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [h.old_mem_arc_iff, hA, hB, M.old_injective.eq_iff]
  rw [state_apply, e, Finset.map_insert, state_apply, Finset.map_eq_image, Finset.map_eq_image,
    Finset.image_image, Finset.image_image, Equiv.coe_toEmbedding, Equiv.coe_toEmbedding]
  exact congrArg _ (Finset.image_congr fun c _ => h.crossing_old c)

theorem state_straight : τ'.state (insert M.crossingB (B.image M.old)) =
    insert M'.crossingB ((τ.state B).image M'.old) := by
  rw [h.state_insert B (.inr ⟨rfl, rfl⟩), h.crossing_crossingA]

theorem state_small : τ'.state (insert M.crossingA (B.image M.old)) =
    insert M'.crossingA ((τ.state B).image M'.old) := by
  rw [h.state_insert B (.inl ⟨rfl, rfl⟩), h.crossing_crossingB]

theorem restHeight_insert {x : Fin E.numCrossings} (hx : x = M.crossingA ∨ x = M.crossingB) :
    restHeight τ'.arc (insert x (B.image M.old)) = restHeight τ.arc B := by
  classical
  have e : B.image M.old \ τ'.arc = (B \ τ.arc).image M.old := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨⟨c, hc, rfl⟩, hz⟩
      exact ⟨c, ⟨hc, fun hc' => hz ((h.old_mem_arc_iff c).2 hc')⟩, rfl⟩
    · rintro ⟨c, ⟨hc, hc'⟩, rfl⟩
      exact ⟨⟨c, hc, rfl⟩, fun hz => hc' ((h.old_mem_arc_iff c).1 hz)⟩
  rw [restHeight, restHeight, Finset.insert_sdiff_of_mem _
    (by rcases hx with rfl | rfl; exacts [h.crossingA_mem, h.crossingB_mem]), e,
    card_image_of_injective _ M.old_injective]

theorem isBalanced_insert_iff {x : Fin E.numCrossings}
    (hx : x = M.crossingA ∨ x = M.crossingB) :
    τ'.IsBalanced (insert x (B.image M.old)) ↔ τ.IsBalanced B := by
  classical
  have hnot : ∀ X : Finset (Fin D.numCrossings), M.crossingA ∉ X.image M.old ∧
      M.crossingB ∉ X.image M.old := fun X => by
    simp [M.old_ne_crossingA, M.old_ne_crossingB]
  have hfilter : (τ'.arc.filter fun c => E.isPositive c = false).card =
      (τ.arc.filter fun c => D.isPositive c = false).card + 1 := by
    have e : (τ.arc.image M.old).filter (fun c => E.isPositive c = false) =
        (τ.arc.filter fun c => D.isPositive c = false).image M.old := by
      rw [Finset.filter_image]
      exact congrArg _ (Finset.filter_congr fun c _ => by rw [M.isPositive_eq c]; rfl)
    have hsign : E.isPositive M.crossingB = !E.isPositive M.crossingA :=
      E.isPositive_of_isBigon M.isBigon
    rw [h.arc_eq, Finset.filter_insert, Finset.filter_insert, e]
    cases hA : E.isPositive M.crossingA <;>
      simp [hsign, hA, (hnot _).1, (hnot _).2, card_image_of_injective _ M.old_injective]
  have hinter : (insert x (B.image M.old) ∩ τ'.arc).card = (B ∩ τ.arc).card + 1 := by
    have e : B.image M.old ∩ τ'.arc = (B ∩ τ.arc).image M.old := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_image]
      constructor
      · rintro ⟨⟨c, hc, rfl⟩, hz⟩
        exact ⟨c, ⟨hc, (h.old_mem_arc_iff c).1 hz⟩, rfl⟩
      · rintro ⟨c, ⟨hc, hc'⟩, rfl⟩
        exact ⟨⟨c, hc, rfl⟩, (h.old_mem_arc_iff c).2 hc'⟩
    rw [Finset.insert_inter_of_mem
      (by rcases hx with rfl | rfl; exacts [h.crossingA_mem, h.crossingB_mem]), e,
      card_insert_of_notMem, card_image_of_injective _ M.old_injective]
    rcases hx with rfl | rfl
    exacts [(hnot _).1, (hnot _).2]
  rw [IsBalanced, hfilter, hinter]
  exact Nat.add_right_cancel_iff

/-- The gauges of a balanced state and of the two states over it differ by a constant. -/
theorem gauge_add_gauge {x : Fin E.numCrossings} (hx : x = M.crossingA ∨ x = M.crossingB)
    (hB : τ.IsBalanced B) :
    τ.gauge B + τ'.gauge (insert x (B.image M.old)) = (τ.arc.card : ZMod 2) +
      (τ.arc.filter fun c => D.isPositive c = false).card + 1 + bit (τ'.odd M.crossingB) := by
  classical
  have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
  have hπa : ∀ x, M'.old x < τ'.crossing M.crossingA := fun x => by
    rw [h.crossing_crossingA]
    exact (M'.old_lt_crossingA x).trans M'.crossingA_lt_crossingB
  have hπb : ∀ x, M'.old x < τ'.crossing M.crossingB := fun x => by
    rw [h.crossing_crossingB]
    exact M'.old_lt_crossingA x
  have hst : τ'.gauge (insert M.crossingB (B.image M.old)) = τ.gauge B +
      ((τ.arc \ B).card : ZMod 2) + 1 + bit (τ'.odd M.crossingB) := by
    rw [gauge, h.arc_eq]
    exact switchGauge_append (ι := M.old) (ι' := M'.old) (fun _ _ h => h) (fun _ _ h => h)
      (fun z => (em (z = M.crossingA)).imp_right fun h₁ => (em (z = M.crossingB)).imp_right
        fun h₂ => M.exists_old_of_ne h₁ h₂)
      M.crossingA_lt_crossingB M.old_lt_crossingA h.crossing_old hπa hπb h.odd_old B
  have hswap : τ'.gauge (insert x (B.image M.old)) =
      τ'.gauge (insert M.crossingB (B.image M.old)) := by
    rcases hx with rfl | rfl
    swap
    · rfl
    have e : insert M.crossingB ((insert M.crossingA (B.image M.old)).erase M.crossingA) =
        insert M.crossingB (B.image M.old) := by
      rw [Finset.erase_insert (by simp [M.old_ne_crossingA])]
    rw [← e]
    refine (switchGauge_swap τ'.crossing τ'.arc τ'.odd M.crossingA_lt_crossingB h.crossingA_mem
      h.crossingB_mem h.odd_ne (fun z h₁ h₂ => ?_) (Finset.mem_insert_self _ _)
      (by simp [M.crossingA_ne_crossingB.symm, M.old_ne_crossingB])).symm
    obtain ⟨y, rfl⟩ := M.exists_old_of_ne h₁ h₂
    have l := M.old_lt_crossingA y
    rw [h.crossing_old]
    exact ⟨iff_of_true l (l.trans M.crossingA_lt_crossingB), iff_of_true (hπa _) (hπb _),
      iff_of_false (hπa _).not_gt (hπb _).not_gt⟩
  have hcard : ((τ.arc \ B).card : ZMod 2) = (τ.arc.card : ZMod 2) +
      (τ.arc.filter fun c => D.isPositive c = false).card := by
    rw [← hB, Finset.inter_comm, ← card_sdiff_add_card_inter τ.arc B, Nat.cast_add]
    linear_combination -(h2 ((τ.arc ∩ B).card : ZMod 2))
  rw [hswap, hst, hcard]
  linear_combination h2 (τ.gauge B)

/-- A point lies on the straight circle of an identified one as in the twin. -/
theorem identify_iff (p : MarkedPoint D.toUnorientedDiagram)
    (q : MarkedPoint E.toUnorientedDiagram) :
    markedCircle (M.identify p) (insert M.crossingB (B.image M.old)) =
        markedCircle q (insert M.crossingB (B.image M.old)) ↔
      markedCircle (M'.identify (τ.point p)) (insert M'.crossingB ((τ.state B).image M'.old)) =
        markedCircle (τ'.point q) (insert M'.crossingB ((τ.state B).image M'.old)) := by
  have e := h.identify B p
  rw [show M'.liftState (τ.state B) = insert M'.crossingB ((τ.state B).image M'.old) from
    Finset.union_singleton ..] at e
  rw [← e, ← h.state_straight]
  exact (τ'.markedCircle_point _ _ _).symm

theorem formalEntry_straight :
    (τ.cylinder k B ≫ M'.formalEntry k hD' hE' (τ.state B)
        (τ'.state (insert M.crossingB (B.image M.old))) : StateHom k hD hE' B _) =
      M.formalEntry k hD hE B (insert M.crossingB (B.image M.old)) ≫ τ'.cylinder k _ := by
  rw [show M'.formalEntry k hD' hE' (τ.state B) (τ'.state (insert M.crossingB (B.image M.old))) = _
      from if_pos (h.state_straight B),
    show M.formalEntry k hD hE B (insert M.crossingB (B.image M.old)) = _ from if_pos rfl]
  refine pointSurface_comp_eq_comp k hD hD' hE hE' (τ.markedCircle_point B) τ.point.surjective
    (τ'.markedCircle_point _) τ'.point.surjective (fun p q e => ⟨τ.point p, _, rfl, rfl, ?_⟩)
    fun p q e => ⟨τ.point.symm p, _, rfl, by rw [Equiv.apply_symm_apply], ?_⟩
  · rw [e, h.state_straight]
    exact (h.identify_iff B p (M.identify p)).1 rfl
  · rw [e, h.state_straight]
    exact ((h.identify_iff B (τ.point.symm p) (M.identify (τ.point.symm p))).1 rfl).symm.trans
      (by rw [Equiv.apply_symm_apply]; rfl)

theorem formalEntry_small :
    (τ.cylinder k B ≫ M'.formalEntry k hD' hE' (τ.state B)
        (τ'.state (insert M.crossingA (B.image M.old))) : StateHom k hD hE' B _) =
      M.formalEntry k hD hE B (insert M.crossingA (B.image M.old)) ≫ τ'.cylinder k _ := by
  have hne₁ : insert M.crossingA (B.image M.old) ≠ insert M.crossingB (B.image M.old) := fun e => by
    have := e ▸ Finset.mem_insert_self M.crossingA (B.image M.old)
    simp [M.crossingA_ne_crossingB, M.old_ne_crossingA] at this
  have hne₂ : τ'.state (insert M.crossingA (B.image M.old)) ≠
      insert M'.crossingB ((τ.state B).image M'.old) := by
    rw [← h.state_straight]
    exact fun e => hne₁ (τ'.state.injective e)
  rw [show M'.formalEntry k hD' hE' (τ.state B) (τ'.state (insert M.crossingA (B.image M.old))) = _
      from (if_neg hne₂).trans (if_pos (h.state_small B)),
    show M.formalEntry k hD hE B (insert M.crossingA (B.image M.old)) = _ from
      (if_neg hne₁).trans (if_pos rfl)]
  have hl : markedCircle (τ'.point (.inl (M.crossingA, M.s)))
      (τ'.state (insert M.crossingA (B.image M.old))) =
      markedCircle (.inl (M'.crossingA, M'.s))
        (τ'.state (insert M.crossingA (B.image M.old))) := by
    rw [h.state_small]
    exact (M'.markedCircle_small (Finset.mem_insert_self _ _)
      (by simp [M'.crossingA_ne_crossingB.symm, M'.old_ne_crossingB])).2 h.inner
  refine pointSurface_comp_eq_comp k hD hD' hE hE' (τ.markedCircle_point B) τ.point.surjective
    (τ'.markedCircle_point _) τ'.point.surjective
    (fun p q e => ⟨τ.point p, τ'.point q, ⟨(h.identify_iff B p q).1 e.1, fun h' => e.2 ?_⟩,
      rfl, rfl⟩)
    fun p q e => ⟨τ.point.symm p, τ'.point.symm q, ⟨(h.identify_iff B _ _).2 ?_, fun h' => e.2 ?_⟩,
      by rw [Equiv.apply_symm_apply], by rw [Equiv.apply_symm_apply]⟩
  · exact (τ'.markedCircle_point (insert M.crossingA (B.image M.old)) _ _).1 (h'.trans hl.symm)
  · rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact e.1
  · have := (τ'.markedCircle_point (insert M.crossingA (B.image M.old)) _ _).2 h'
    rw [Equiv.apply_symm_apply] at this
    exact this.trans hl

/-- The maps of twin second moves are twins. -/
theorem isTwinMap : IsTwinMap τ τ' k (M.formalEntry k hD hE : allStates k hD ⟶ allStates k hE)
    (M'.formalEntry k hD' hE') := by
  classical
  have hzero : ∀ B C, M.formalEntry k hD hE B C ≠ 0 →
      C = insert M.crossingB (B.image M.old) ∨ C = insert M.crossingA (B.image M.old) :=
    fun B C hne => by
    by_contra hC
    simp only [not_or] at hC
    exact hne ((if_neg hC.1).trans (if_neg hC.2))
  have hzero' : ∀ B C, M'.formalEntry k hD' hE' (τ.state B) (τ'.state C) ≠ 0 →
      C = insert M.crossingB (B.image M.old) ∨ C = insert M.crossingA (B.image M.old) :=
    fun B C hne => by
    by_contra hC
    simp only [not_or] at hC
    exact hne ((if_neg fun e => hC.1 (τ'.state.injective (e.trans (h.state_straight B).symm))).trans
      (if_neg fun e => hC.2 (τ'.state.injective (e.trans (h.state_small B).symm))))
  have hcases : ∀ {B : Finset (Fin D.numCrossings)} {C : Finset (Fin E.numCrossings)},
      C = insert M.crossingB (B.image M.old) ∨
      C = insert M.crossingA (B.image M.old) → ∃ x, (x = M.crossingA ∨ x = M.crossingB) ∧
        C = insert x (B.image M.old) := by
    rintro B C (e | e)
    exacts [⟨_, .inr rfl, e⟩, ⟨_, .inl rfl, e⟩]
  refine ⟨fun B C hlt => ?_, fun B C hlt => ?_, fun B C hB _ hC => ?_, (-1) ^
    ((τ.arc.card : ZMod 2) + (τ.arc.filter fun c => D.isPositive c = false).card + 1 +
      bit (τ'.odd M.crossingB)).val, fun B C hB _ => ?_⟩
  · by_contra hne
    obtain ⟨x, hx, rfl⟩ := hcases (hzero B C hne)
    exact lt_irrefl _ (h.restHeight_insert B hx ▸ hlt)
  · obtain ⟨B, rfl⟩ := τ.state.surjective B
    obtain ⟨C, rfl⟩ := τ'.state.surjective C
    by_contra hne
    obtain ⟨x, hx, rfl⟩ := hcases (hzero' B C hne)
    rw [restHeight_state, restHeight_state, h.restHeight_insert B hx] at hlt
    exact lt_irrefl _ hlt
  · by_contra hne
    obtain ⟨x, hx, rfl⟩ := hcases (hzero B C hne)
    exact hC ((h.isBalanced_insert_iff B hx).2 hB)
  by_cases hC : C = insert M.crossingB (B.image M.old) ∨ C = insert M.crossingA (B.image M.old)
  swap
  · rw [show M.formalEntry k hD hE B C = 0 from not_not.1 fun hne => hC (hzero B C hne),
      show M'.formalEntry k hD' hE' (τ.state B) (τ'.state C) = 0 from
        not_not.1 fun hne => hC (hzero' B C hne)]
    simp
  obtain ⟨x, hx, e⟩ := hcases hC
  rw [sign_eq B C (e ▸ h.gauge_add_gauge B hx hB)]
  push_cast
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
  rcases hC with rfl | rfl
  exacts [h.formalEntry_straight B, h.formalEntry_small B]

theorem retractEntry_straight :
    (τ'.cylinder k (insert M.crossingB (B.image M.old)) ≫
        M'.retractEntry k hD' hE' (τ'.state (insert M.crossingB (B.image M.old))) (τ.state B) :
          StateHom k hE hD' _ (τ.state B)) =
      M.retractEntry k hD hE (insert M.crossingB (B.image M.old)) B ≫ τ.cylinder k B := by
  rw [show M'.retractEntry k hD' hE' (τ'.state (insert M.crossingB (B.image M.old))) (τ.state B) = _
      from if_pos (h.state_straight B),
    show M.retractEntry k hD hE (insert M.crossingB (B.image M.old)) B = _ from if_pos rfl]
  refine pointSurface_comp_eq_comp k hE hE' hD hD' (τ'.markedCircle_point _) τ'.point.surjective
    (τ.markedCircle_point B) τ.point.surjective (fun q p e => ⟨_, τ.point p, rfl, ?_, rfl⟩)
    fun q p e => ⟨_, τ.point.symm p, rfl, ?_, by rw [Equiv.apply_symm_apply]⟩
  · rw [e, h.state_straight]
    exact (h.identify_iff B p (M.identify p)).1 rfl
  · rw [e, h.state_straight]
    exact ((h.identify_iff B (τ.point.symm p) (M.identify (τ.point.symm p))).1 rfl).symm.trans
      (by rw [Equiv.apply_symm_apply]; rfl)

theorem retractEntry_small :
    (τ'.cylinder k (insert M.crossingA (B.image M.old)) ≫
        M'.retractEntry k hD' hE' (τ'.state (insert M.crossingA (B.image M.old))) (τ.state B) :
          StateHom k hE hD' _ (τ.state B)) =
      M.retractEntry k hD hE (insert M.crossingA (B.image M.old)) B ≫ τ.cylinder k B := by
  have hne₁ : insert M.crossingA (B.image M.old) ≠ insert M.crossingB (B.image M.old) := fun e => by
    have := e ▸ Finset.mem_insert_self M.crossingA (B.image M.old)
    simp [M.crossingA_ne_crossingB, M.old_ne_crossingA] at this
  have hne₂ : τ'.state (insert M.crossingA (B.image M.old)) ≠
      insert M'.crossingB ((τ.state B).image M'.old) := by
    rw [← h.state_straight]
    exact fun e => hne₁ (τ'.state.injective e)
  rw [show M'.retractEntry k hD' hE' (τ'.state (insert M.crossingA (B.image M.old))) (τ.state B) = _
      from (if_neg hne₂).trans (if_pos (h.state_small B)),
    show M.retractEntry k hD hE (insert M.crossingA (B.image M.old)) B = _ from
      (if_neg hne₁).trans (if_pos rfl), Preadditive.comp_neg, Preadditive.neg_comp]
  refine congrArg Neg.neg ?_
  have hl : markedCircle (τ'.point (.inl (M.crossingA, M.s)))
      (τ'.state (insert M.crossingA (B.image M.old))) =
      markedCircle (.inl (M'.crossingA, M'.s))
        (τ'.state (insert M.crossingA (B.image M.old))) := by
    rw [h.state_small]
    exact (M'.markedCircle_small (Finset.mem_insert_self _ _)
      (by simp [M'.crossingA_ne_crossingB.symm, M'.old_ne_crossingB])).2 h.inner
  refine pointSurface_comp_eq_comp k hE hE' hD hD' (τ'.markedCircle_point _) τ'.point.surjective
    (τ.markedCircle_point B) τ.point.surjective
    (fun q p e => ⟨τ'.point q, τ.point p, ⟨(h.identify_iff B p q).1 e.1, fun h' => e.2 ?_⟩,
      rfl, rfl⟩)
    fun q p e => ⟨τ'.point.symm q, τ.point.symm p, ⟨(h.identify_iff B _ _).2 ?_, fun h' => e.2 ?_⟩,
      by rw [Equiv.apply_symm_apply], by rw [Equiv.apply_symm_apply]⟩
  · exact (τ'.markedCircle_point (insert M.crossingA (B.image M.old)) _ _).1 (h'.trans hl.symm)
  · rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact e.1
  · have := (τ'.markedCircle_point (insert M.crossingA (B.image M.old)) _ _).2 h'
    rw [Equiv.apply_symm_apply] at this
    exact this.trans hl

/-- The retractions of twin second moves are twins. -/
theorem isTwinMap_retract : IsTwinMap τ' τ k
    (M.retractEntry k hD hE : allStates k hE ⟶ allStates k hD) (M'.retractEntry k hD' hE') := by
  classical
  have hcases : ∀ C B, M.retractEntry k hD hE C B ≠ 0 →
      ∃ x, (x = M.crossingA ∨ x = M.crossingB) ∧ C = insert x (B.image M.old) := fun C B hne => by
    by_contra hC
    exact hne ((if_neg fun e => hC ⟨_, .inr rfl, e⟩).trans (if_neg fun e => hC ⟨_, .inl rfl, e⟩))
  have hcases' : ∀ C B, M'.retractEntry k hD' hE' (τ'.state C) (τ.state B) ≠ 0 →
      ∃ x, (x = M.crossingA ∨ x = M.crossingB) ∧ C = insert x (B.image M.old) := fun C B hne => by
    by_contra hC
    exact hne ((if_neg fun e =>
      hC ⟨_, .inr rfl, τ'.state.injective (e.trans (h.state_straight B).symm)⟩).trans
      (if_neg fun e => hC ⟨_, .inl rfl, τ'.state.injective (e.trans (h.state_small B).symm)⟩))
  refine ⟨fun C B hlt => ?_, fun C B hlt => ?_, fun C B hC _ hB => ?_, (-1) ^
    ((τ.arc.card : ZMod 2) + (τ.arc.filter fun c => D.isPositive c = false).card + 1 +
      bit (τ'.odd M.crossingB)).val, fun C B hC _ => ?_⟩
  · by_contra hne
    obtain ⟨x, hx, rfl⟩ := hcases C B hne
    exact lt_irrefl _ (h.restHeight_insert B hx ▸ hlt)
  · obtain ⟨C, rfl⟩ := τ'.state.surjective C
    obtain ⟨B, rfl⟩ := τ.state.surjective B
    by_contra hne
    obtain ⟨x, hx, rfl⟩ := hcases' C B hne
    rw [restHeight_state, restHeight_state, h.restHeight_insert B hx] at hlt
    exact lt_irrefl _ hlt
  · by_contra hne
    obtain ⟨x, hx, rfl⟩ := hcases C B hne
    exact hB ((h.isBalanced_insert_iff B hx).1 hC)
  by_cases hcase : ∃ x, (x = M.crossingA ∨ x = M.crossingB) ∧ C = insert x (B.image M.old)
  swap
  · rw [show M.retractEntry k hD hE C B = 0 from not_not.1 fun hne => hcase (hcases C B hne),
      show M'.retractEntry k hD' hE' (τ'.state C) (τ.state B) = 0 from
        not_not.1 fun hne => hcase (hcases' C B hne)]
    simp
  obtain ⟨x, hx, rfl⟩ := hcase
  rw [sign_eq _ B ((add_comm _ _).trans
    (h.gauge_add_gauge B hx ((h.isBalanced_insert_iff B hx).1 hC)))]
  push_cast
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
  rcases hx with rfl | rfl
  exacts [h.retractEntry_small B, h.retractEntry_straight B]

end IsTwoStep

end Twin

end Canon.LinkHomology

end
