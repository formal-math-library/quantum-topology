/-
The parts of one side of a cut.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Compression.Complexity
import Canon.Lemmas.NormalSurfaces.Knottedness.Components
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.CompressedClasses

/-!
# The parts of one side of a cut

A part of the new lakes on one side of the cut along a two-sided surface comes from a union of
its components: those with their new lake of that side in the part. The surface parallel to the
part has the numbers of points of these components, so its key is at most their crossings less
four times their Euler characteristic. A part joined in itself comes from one component.

## Main definitions

* `PatternedComplex.Pattern.sheetDart`: the dart at a point among the new lakes of the side.
* `PatternedComplex.Pattern.sheetKeep`: the points whose dart of the side is in a set.

## Main results

* `PatternedComplex.Pattern.IsCoorientation.isPartition_sheetKeep`,
  `PatternedComplex.Pattern.IsCoorientation.joined_of_sheetKeep`.
* `PatternedComplex.Pattern.IsCoorientation.pushoffKey_sheetPart_le`: the key of a part.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv Function StateCircles FlagSurface FlagMove

variable {C : PatternedComplex} {P : C.Pattern}

/-- The Euler characteristic of a component, as that of a part. -/
theorem eulerChar_part_eq_classEuler {keep : Point P.count → Prop} (hk : P.IsPartition keep)
    {p₀ : Point P.count} (hiff : ∀ p, keep p ↔ flagSetoid P.arc P.flipPoint P.gluePoint p₀ p) :
    (Pattern.part hk).eulerChar = classEuler P.arc P.flipPoint P.gluePoint p₀ := by
  let e : Point (Pattern.part hk).count ≃ Component P.arc P.flipPoint P.gluePoint p₀ :=
    Equiv.ofBijective (fun u => ⟨oldPoint keep u, (hiff _).1 (keep_oldPoint keep u)⟩)
      ⟨fun u v e => oldPoint_injective keep (congrArg Subtype.val e), fun v => by
        obtain ⟨u, hu⟩ := exists_oldPoint keep ((hiff v.1).2 v.2)
        exact ⟨u, Subtype.ext hu⟩⟩
  have h₀ : ∀ u, e ((Pattern.part hk).arc u) = componentPerm₀ _ _ _ p₀ (e u) := fun u =>
    Subtype.ext (oldPoint_partArc hk u)
  have h₁ : ∀ u, e ((Pattern.part hk).flipPoint u) = componentPerm₁ _ _ _ p₀ (e u) := fun u =>
    Subtype.ext (oldPoint_flipPoint hk u)
  have h₂ : ∀ u, e ((Pattern.part hk).gluePoint u) = componentPerm₂ _ _ _ p₀ (e u) := fun u =>
    Subtype.ext (oldPoint_gluePoint hk u)
  show FlagSurface.eulerChar _ _ _ = _
  simp only [classEuler, FlagSurface.eulerChar, NormalSurfaces.numCircles_congr e h₁ h₂,
    NormalSurfaces.numCircles_congr e h₀ h₂, NormalSurfaces.numCircles_congr e h₀ h₁]

variable (P) (s : Point P.count → Bool) (b : Bool)

/-- The dart at a point among the new lakes `P.sheetLakes s b`: the one beside the end of its arc
where `s` is `b`.  `OnSide` counts a new lake by the value of `s` at the other end, so there these
lakes are on the side `!b`. -/
noncomputable def sheetDart (p : Point P.count) : Fin (C.cut P).size :=
  cutEquiv P (.beside (if s p = b then p else P.arc p))

/-- The points whose dart among the new lakes `P.sheetLakes s b` is in a set. -/
def sheetKeep (M : Finset (Fin (C.cut P).size)) (p : Point P.count) : Prop :=
  P.sheetDart s b p ∈ M

variable {P s b}

namespace IsCoorientation

variable (hs : P.IsCoorientation s)
include hs

/-- The two points of an arc give one dart. -/
theorem sheetDart_arc (p : Point P.count) : P.sheetDart s b (P.arc p) = P.sheetDart s b p := by
  unfold sheetDart
  rw [hs.arc, P.arc_arc]
  cases s p <;> cases b <;> rfl

/-- The darts at the two ends of an edge follow each other. -/
theorem next_sheetDart (p : Point P.count) :
    (C.cut P).next (P.sheetDart s b p) = P.sheetDart s b (P.flipPoint p) ∨
      (C.cut P).next (P.sheetDart s b (P.flipPoint p)) = P.sheetDart s b p := by
  unfold sheetDart
  rw [hs.flip]
  by_cases h : s p = b
  · refine Or.inl ?_
    rw [if_pos h, if_neg (by rw [← h]; cases s p <;> decide), cut_next]
    rfl
  · refine Or.inr ?_
    rw [if_neg h, if_pos (by revert h; cases s p <;> cases b <;> decide), cut_next]
    simp only [cutNext, P.flipPoint_flipPoint]

/-- Across a glued region lies the dart of the glued point. -/
theorem flip_glue_flip_sheetDart (p : Point P.count) :
    C.kind p.1 = .glued → (C.cut P).flip ((C.cut P).glue ((C.cut P).flip (P.sheetDart s b p))) =
      P.sheetDart s b (P.gluePoint p) := by
  intro hk
  unfold sheetDart
  rw [hs.glue p hk, cut_flip, cut_glue, cut_flip]
  by_cases h : s p = b
  · rw [if_pos h, if_neg (by rw [← h]; cases s p <;> decide), P.arc_gluePoint]
    simp only [cutFlip, cutGlue, if_pos hk]
  · rw [if_neg h, if_pos (by revert h; cases s p <;> cases b <;> decide)]
    simp only [cutFlip, cutGlue, if_pos ((P.kind_arc p).trans hk), P.arc_arc]

/-- The dart lies in the new lakes of the side. -/
theorem sheetDart_mem (p : Point P.count) : P.sheetDart s b p ∈ P.sheetLakes s b := by
  refine mem_sheetLakes.2 ?_
  show s _ = b
  by_cases h : s p = b
  · rwa [if_pos h]
  · rw [if_neg h, hs.arc]
    revert h
    cases s p <;> cases b <;> simp

variable {M : Finset (Fin (C.cut P).size)} (hM : (C.cut P).IsPushablePart (P.sheetLakes s b) M)
include hM

/-- **A part comes from a union of components.** -/
theorem isPartition_sheetKeep : P.IsPartition (P.sheetKeep s b M) where
  arc p := by rw [sheetKeep, sheetKeep, hs.sheetDart_arc]
  flip p := by
    unfold sheetKeep
    rcases hs.next_sheetDart (b := b) p with e | e
    · rw [← e, hM.next_mem]
    · rw [← e, hM.next_mem]
  glue p := by
    by_cases hk : C.kind p.1 = .glued
    swap
    · rw [P.gluePoint_eq_self hk]
    have key : ∀ r : Point P.count, C.kind r.1 = .glued → P.sheetKeep s b M r →
        P.sheetKeep s b M (P.gluePoint r) := fun r hr hm => by
      have := hM.glue_mem ((C.cut P).flip (P.sheetDart s b r))
        (by rw [(C.cut P).flip_flip]; exact hm)
      rwa [hs.flip_glue_flip_sheetDart r hr] at this
    exact ⟨fun hm => P.gluePoint_gluePoint p ▸
      key _ (by rw [fst_gluePoint, C.kind_glue, hk]) hm, key p hk⟩

omit hs in
/-- A part joined in itself comes from one component. -/
theorem joined_of_sheetKeep (hj : ∀ u v, IsJoined M u v) {p q : Point P.count}
    (hp : P.sheetKeep s b M p) (hq : P.sheetKeep s b M q) :
    flagSetoid P.arc P.flipPoint P.gluePoint p q := by
  classical
  let S := flagSetoid P.arc P.flipPoint P.gluePoint
  let cls : P.CutDart → Point P.count
    | .seg _ => p
    | .along r | .beside r => r
  have hbeside : ∀ d : {d // d ∈ M}, ∃ r, d.1 = cutEquiv P (.beside r) := by
    rintro ⟨d, hd⟩
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
    have := mem_sheetLakes.1 (hM.subset hd)
    rcases u with x | r | r
    exacts [this.elim, this.elim, ⟨r, rfl⟩]
  have hall : ∀ u v : {d // d ∈ M}, S (cls ((cutEquiv P).symm u.1))
      (cls ((cutEquiv P).symm v.1)) := fun u v => by
    induction hj u v with
    | rel u v e =>
      obtain ⟨r, hr⟩ := hbeside u
      obtain ⟨r', hr'⟩ := hbeside v
      rw [hr, hr', Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      show S r r'
      rw [hr, hr'] at e
      rcases e with e | e | e
      · rw [cut_next] at e
        obtain rfl : r' = P.arc (P.flipPoint r) := by simpa [cutNext] using e
        exact Setoid.trans' _ (flagSetoid_apply₁ _ _ _ r) (flagSetoid_apply₀ _ _ _ _)
      · rw [cut_flip] at e
        exact absurd ((cutEquiv P).injective e) (by simp [cutFlip])
      · rw [cut_flip, cut_glue, cut_flip] at e
        have e' := (cutEquiv P).injective e
        simp only [cutFlip, cutGlue] at e'
        by_cases hk : C.kind r.1 = .glued
        · simp only [if_pos hk, CutDart.beside.injEq] at e'
          rw [e']
          exact Setoid.trans' _ (flagSetoid_apply₀ _ _ _ r) (flagSetoid_apply₂ _ _ _ _)
        · simp only [if_neg hk, CutDart.beside.injEq] at e'
          rw [e']
    | refl u => exact Setoid.refl' _ _
    | symm u v _ ih => exact Setoid.symm' _ ih
    | trans u v w _ _ ih ih' => exact Setoid.trans' _ ih ih'
  have hcls : ∀ r, S r (cls ((cutEquiv P).symm (P.sheetDart s b r))) := fun r => by
    rw [sheetDart, Equiv.symm_apply_apply]
    split_ifs
    · exact Setoid.refl' _ _
    · exact flagSetoid_apply₀ _ _ _ r
  exact Setoid.trans' _ (hcls p)
    (Setoid.trans' _ (hall ⟨_, hp⟩ ⟨_, hq⟩) (Setoid.symm' _ (hcls q)))

/-- The surface parallel to a part stays on the segments. -/
theorem isOnSegments_pushoff_sheetPart :
    IsOnSegments (pushoff (hM.pushable hs.isLakeSheet_sheetLakes.pushable)) := fun q => by
  have h := isOnSegments_pushoff_sheetLakes (b := b) hs q
  rw [hM.count_pushoff_add hs.isLakeSheet_sheetLakes.pushable] at h
  omega

/-- The points of the surface parallel to a part are those of its components. -/
theorem liftCount_pushoff_sheetPart (d : Fin C.size) :
    (Pattern.lift (hs.isOnSegments_pushoff_sheetPart hM)).count d =
      partCount (P.sheetKeep s b M) d := by
  classical
  have hS := (hs.isLakeSheet_sheetLakes (b := b)).pushable
  have hMp := hM.pushable hS
  show ∑ i, markCount (IsTailMark M) (IsHeadMark M) (cutEquiv P (.seg ⟨d, i⟩)) = _
  have hhead : ∀ v, IsHeadMark M v → IsHeadMark (P.sheetLakes s b) v := fun v e =>
    (hM.isHeadMark_iff hS v).2 (.inl e)
  have hzero : ¬ IsTailMark M (cutEquiv P (.seg ⟨d, 0⟩)) := fun e =>
    not_isTailMark_sheetLakes_zero hs d ((hM.isTailMark_iff hS _).2 (.inl e))
  have hlast : ¬ IsHeadMark M (cutEquiv P (.seg ⟨d, Fin.last _⟩)) := fun e =>
    not_isHeadMark_sheetLakes_last d (hhead _ e)
  have hlt : ∀ (e : Fin C.size) (i : Fin (P.count e + 1)) (h : i.1 < P.count e),
      IsHeadMark M (cutEquiv P (.seg ⟨e, i⟩)) ↔
        s ⟨e, ⟨i.1, h⟩⟩ = b ∧ P.sheetKeep s b M ⟨e, ⟨i.1, h⟩⟩ := by
    intro e i h
    have hflip : (C.cut P).flip ((C.cut P).next (cutEquiv P (.seg ⟨e, i⟩))) =
        cutEquiv P (.beside ⟨e, ⟨i.1, h⟩⟩) := by
      rw [cut_next, P.cutNext_seg_eq_along (q := ⟨e, ⟨i.1, h⟩⟩) rfl rfl, cut_flip]
      rfl
    constructor
    · intro he
      have hb' := (isHeadMark_sheetLakes_of_lt (P := P) (s := s) (b := b) i h).1 (hhead _ he)
      refine ⟨hb', ?_⟩
      rw [sheetKeep, sheetDart, if_pos hb', ← hflip]
      exact he.2.2
    · rintro ⟨hb', hk⟩
      obtain ⟨h₁, h₂, -⟩ := (isHeadMark_sheetLakes_of_lt (P := P) (s := s) (b := b) i h).2 hb'
      refine ⟨fun e => h₁ (hM.subset e), fun e => h₂ (hM.subset e), ?_⟩
      rw [sheetKeep, sheetDart, if_pos hb'] at hk
      rwa [hflip]
  have hsucc : ∀ i : Fin (P.count d), IsTailMark M (cutEquiv P (.seg ⟨d, i.succ⟩)) ↔
      ¬ s ⟨d, i⟩ = b ∧ P.sheetKeep s b M ⟨d, i⟩ := by
    intro i
    have hi := i.2
    have hc := P.count_flip d
    rw [← hMp.isHeadMark_flip, cut_flip]
    refine (hlt (C.flip d) ⟨P.count d - (i.1 + 1), by omega⟩
      (by show P.count d - (i.1 + 1) < _; omega)).trans ?_
    have : (⟨C.flip d, ⟨P.count d - (i.1 + 1), by omega⟩⟩ : Point P.count) = P.flipPoint ⟨d, i⟩ :=
      Point.ext_val (by simp) (by rw [val_flipPoint]; dsimp only; omega)
    rw [this, hs.flip]
    refine and_congr ?_ ((hs.isPartition_sheetKeep hM).flip _)
    cases s ⟨d, i⟩ <;> cases b <;> simp
  simp only [markCount, Finset.sum_add_distrib]
  rw [Fin.sum_univ_succ (f := fun i => if IsTailMark _ _ then 1 else 0),
    Fin.sum_univ_castSucc (f := fun i => if IsHeadMark _ _ then 1 else 0)]
  simp only [hzero, hlast, hsucc, if_false, zero_add, add_zero, ← Finset.sum_add_distrib]
  rw [partCount, keptNumbers, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := hlt d i.castSucc i.2
  simp only [Fin.val_castSucc, Fin.eta] at this
  rw [if_congr this rfl rfl]
  by_cases hb' : s ⟨d, i⟩ = b <;> by_cases hk : P.sheetKeep s b M ⟨d, i⟩ <;> simp [hb', hk]

/-- **The key of a part is at most the weight of its components.** -/
theorem pushoffKey_sheetPart_le :
    pushoffKey (hM.pushable hs.isLakeSheet_sheetLakes.pushable) ≤
      (Pattern.part (hs.isPartition_sheetKeep hM)).crossings -
        4 * (Pattern.part (hs.isPartition_sheetKeep hM)).eulerChar := by
  classical
  set hk := hs.isPartition_sheetKeep hM
  have hQ := hs.isOnSegments_pushoff_sheetPart hM
  have hMp := hM.pushable hs.isLakeSheet_sheetLakes.pushable
  have hc : (Pattern.lift hQ).count = (Pattern.part hk).count :=
    funext (hs.liftCount_pushoff_sheetPart hM)
  have hlin : (C.cut P).linKey (pushoff hMp).count = C.linKey (Pattern.part hk).count := by
    rw [← linKey_lift hQ, hc]
  have hcr : (pushoff hMp).crossings = (Pattern.part hk).crossings := by
    have h1 := (Pattern.lift hQ).two_mul_crossings
    have h2 := (Pattern.part hk).two_mul_crossings
    simp only [hc] at h1
    rw [crossings_lift hQ] at h1
    omega
  have hI0 : (C.cut P).innerEdgeEnds M = 0 :=
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun d hd e =>
      hs.isLakeSheet_sheetLakes.apart d (hM.subset hd) (hM.subset e))
  have hR : numCircles (Pattern.part hk).flipPoint (Pattern.part hk).arc ≤
      (C.cut P).regionCount M := by
    have hb : ∀ v : {v // v ∈ M}, ∃ u : Point (Pattern.part hk).count,
        v.1 = cutEquiv P (.beside (oldPoint (P.sheetKeep s b M) u)) := by
      rintro ⟨v, hv⟩
      obtain ⟨u, rfl⟩ := (cutEquiv P).surjective v
      have hu := mem_sheetLakes.1 (hM.subset hv)
      rcases u with x | p | p
      · exact hu.elim
      · exact hu.elim
      · obtain ⟨w, hw⟩ := exists_oldPoint (P.sheetKeep s b M) (p := p) (by
          rw [sheetKeep, sheetDart, if_pos (show s p = b from hu)]
          exact hv)
        exact ⟨w, by rw [hw]⟩
    choose g hg using hb
    have hgp : ∀ w hw, g ⟨cutEquiv P (.beside (oldPoint _ w)), hw⟩ = w := fun w hw =>
      oldPoint_injective _ (by
        simpa using ((cutEquiv P).injective (hg ⟨cutEquiv P (.beside (oldPoint _ w)), hw⟩)).symm)
    have key : ∀ n (w : Point (Pattern.part hk).count), ∃ w',
        P.cutNext^[n] (.beside (oldPoint (P.sheetKeep s b M) w)) =
          .beside (oldPoint (P.sheetKeep s b M) w') ∧
        circleSetoid (Pattern.part hk).flipPoint (Pattern.part hk).arc w w' := by
      intro n w
      induction n with
      | zero => exact ⟨w, rfl, Setoid.refl' _ _⟩
      | succ n ih =>
        obtain ⟨q, hq, hwq⟩ := ih
        refine ⟨(Pattern.part hk).arc ((Pattern.part hk).flipPoint q), ?_, Setoid.trans' _ hwq
          (Setoid.trans' _ (circleSetoid_left _ _ q) (circleSetoid_right _ _ _))⟩
        rw [iterate_succ_apply', hq]
        refine congrArg CutDart.beside (Eq.symm ?_)
        exact (oldPoint_partArc hk _).trans (congrArg P.arc (oldPoint_flipPoint hk q))
    refine Nat.card_le_card_of_surjective (Quotient.map g fun v w h => ?_) fun q => ?_
    · change (C.cut P).next.SameCycle v.1 w.1 at h
      obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
      rw [hg v, hg w, Perm.coe_pow, iterate_cut_next] at hn
      obtain ⟨q, hq, hvq⟩ := key n (g v)
      rw [hq] at hn
      have e : q = g w := oldPoint_injective _ (by simpa using (cutEquiv P).injective hn)
      exact e ▸ hvq
    induction q using Quotient.inductionOn with | _ w => ?_
    have hw := keep_oldPoint (P.sheetKeep s b M) w
    by_cases h : s (oldPoint (P.sheetKeep s b M) w) = b
    · rw [sheetKeep, sheetDart, if_pos h] at hw
      exact ⟨⟦⟨_, hw⟩⟧, congrArg _ (hgp w hw)⟩
    · rw [sheetKeep, sheetDart, if_neg h] at hw
      have harc : oldPoint (P.sheetKeep s b M) ((Pattern.part hk).arc w) =
          P.arc (oldPoint (P.sheetKeep s b M) w) := oldPoint_partArc hk w
      rw [← harc] at hw
      refine ⟨⟦⟨_, hw⟩⟧, ?_⟩
      rw [Quotient.map_mk, hgp _ hw]
      exact Quotient.sound (Setoid.symm' _ (circleSetoid_right _ _ w))
  have hχ := (Pattern.part hk).four_mul_eulerChar_eq
  rw [Contraction.numCircles_comm (Pattern.part hk).arc (Pattern.part hk).flipPoint] at hχ
  simp only [pushoffKey, hlin, hcr, hI0]
  push_cast
  linarith [Int.ofNat_le.2 hR]

end IsCoorientation

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
