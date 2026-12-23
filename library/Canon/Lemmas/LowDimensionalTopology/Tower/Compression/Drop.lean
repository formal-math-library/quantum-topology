/-
Compressions lower the complexity.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Compression.PartPushoff
import Canon.Lemmas.LowDimensionalTopology.Tower.Compression.Push
import Canon.Lemmas.LowDimensionalTopology.Tower.Compression.SegRegions
import Canon.Lemmas.LowDimensionalTopology.Tower.Compression.SheetParts
import Canon.Lemmas.NormalSurfaces.Knottedness.Band

/-!
# Compressions lower the complexity

The regions pushed off by a compression fall into the segments on the sheets of the components
that the disc does not meet and the compressed sheet of the one that it meets. The first add no
more than these components; the key of the second is at least eight below the weight of its
component, and it is joined or has one copy of the disc in each of two parts, neither of key below
minus four when the rim is not null in the surface.

## Main results

* `PatternedComplex.Pattern.IsCompressor.pushSet_eq`: the regions pushed off.
* `PatternedComplex.Pattern.IsCompressor.complexity_compressed_lt_of_forall_key`: the drop.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv Function StateCircles FlagSurface FlagMove

variable {C : PatternedComplex} {P : C.Pattern} {D : (C.cut P).Pattern}
  {s : Point P.count → Bool} {b : Bool}

/-- Lifting keeps the complexity. -/
theorem complexity_lift {Q : (C.cut P).Pattern} (hQ : IsOnSegments Q) :
    (Pattern.lift hQ).complexity = Q.complexity :=
  (flagComplexity_congr (liftPoint hQ) (fun u => (lift_arc hQ u).symm)
    (fun u => (lift_flipPoint hQ u).symm) fun u => (lift_gluePoint hQ u).symm).symm

open Classical in
/-- The complexity of the components met by a set of new lakes. -/
noncomputable def sheetWeight (P : C.Pattern) (s : Point P.count → Bool) (b : Bool)
    (N : Finset (Fin (C.cut P).size)) : ℕ :=
  ∑ᶠ q : Quotient (flagSetoid P.arc P.flipPoint P.gluePoint),
    if P.sheetKeep s b N q.out then (1 - classEuler P.arc P.flipPoint P.gluePoint q.out).toNat
    else 0

variable {N M : Finset (Fin (C.cut P).size)}

/-- A part joined in itself has the weight of its component, and the rest the others. -/
theorem IsCoorientation.sheetWeight_eq_add (hs : P.IsCoorientation s)
    (hN : (C.cut P).IsPushablePart (P.sheetLakes s b) N)
    (hM : (C.cut P).IsPushablePart N M) (hj : ∀ u v, IsJoined M u v) {p₀ : Point P.count}
    (hp₀ : P.sheetKeep s b M p₀) :
    P.sheetWeight s b N = (1 - classEuler P.arc P.flipPoint P.gluePoint p₀).toNat +
      P.sheetWeight s b (N \ M) := by
  classical
  let S := flagSetoid P.arc P.flipPoint P.gluePoint
  have := Fintype.ofFinite (Quotient S)
  simp only [sheetWeight, finsum_eq_sum_of_fintype]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Quotient.mk S p₀)),
    ← Finset.add_sum_erase _
      (fun q : Quotient S => if P.sheetKeep s b (N \ M) q.out then _ else _)
      (Finset.mem_univ (Quotient.mk S p₀))]
  have hM' := hN.trans hM
  have hmk : ∀ q : Quotient S, P.sheetKeep s b M q.out ↔ q = Quotient.mk S p₀ := fun q => by
    refine ⟨fun h => q.out_eq.symm.trans (Quotient.sound (joined_of_sheetKeep hM' hj h hp₀)),
      fun h => ?_⟩
    subst h
    have hle : S ≤ Setoid.ker (P.sheetKeep s b M) :=
      flagSetoid_le (fun p => propext ((hs.isPartition_sheetKeep hM').arc p).symm)
        (fun p => propext ((hs.isPartition_sheetKeep hM').flip p).symm)
        fun p => propext ((hs.isPartition_sheetKeep hM').glue p).symm
    exact (iff_of_eq (hle (Quotient.mk_out (s := S) p₀))).2 hp₀
  have h₀ := (hmk (Quotient.mk S p₀)).2 rfl
  rw [if_pos (show P.sheetKeep s b N _ from hM.subset h₀),
    if_neg (show ¬ P.sheetKeep s b (N \ M) _ from fun e => (Finset.mem_sdiff.1 e).2 h₀),
    zero_add, classEuler_eq (Quotient.mk_out (s := S) p₀)]
  refine congrArg _ (Finset.sum_congr rfl fun q hq => if_congr ?_ rfl rfl)
  exact ⟨fun e => Finset.mem_sdiff.2 ⟨e, fun e' => Finset.ne_of_mem_erase hq ((hmk q).1 e')⟩,
    fun e => (Finset.mem_sdiff.1 e).1⟩

/-- The key of a joined part of one side is at most minus four times the Euler characteristic of
its component. -/
theorem IsCoorientation.exists_key_le (hs : P.IsCoorientation s) (hmark : ∀ d, C.mark d = false)
    (hM : (C.cut P).IsPushablePart (P.sheetLakes s b) M) (hj : ∀ u v, IsJoined M u v)
    {d : Fin (C.cut P).size} (hd : d ∈ M) :
    ∃ p₀, P.sheetKeep s b M p₀ ∧
      pushoffKey (hM.pushable hs.isLakeSheet_sheetLakes.pushable) ≤
        -4 * classEuler P.arc P.flipPoint P.gluePoint p₀ := by
  classical
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  have hu := mem_sheetLakes.1 (hM.subset hd)
  rcases u with x | p | p
  · exact hu.elim
  · exact hu.elim
  have hp : P.sheetKeep s b M p := by
    rw [sheetKeep, sheetDart, if_pos (show s p = b from hu)]
    exact hd
  have hk := hs.isPartition_sheetKeep hM
  refine ⟨p, hp, (hs.pushoffKey_sheetPart_le hM).trans (le_of_eq ?_)⟩
  have hle : flagSetoid P.arc P.flipPoint P.gluePoint ≤ Setoid.ker (P.sheetKeep s b M) :=
    flagSetoid_le (fun p => propext (hk.arc p).symm) (fun p => propext (hk.flip p).symm)
      fun p => propext (hk.glue p).symm
  rw [eulerChar_part_eq_classEuler hk
    fun q => ⟨fun e => joined_of_sheetKeep hM hj hp e, fun e => (iff_of_eq (hle e)).1 hp⟩]
  have h0 := (Pattern.part hk).two_mul_crossings
  rw [Finset.filter_false_of_mem fun d _ e => by simp [hmark d] at e, Finset.sum_empty] at h0
  omega

/-- The new lakes on the side `b` of a compression are those of the sheet `!b`: beside a point `p`
the first counts `!s p` and the second `s p`. -/
theorem onSide_iff_mem_sheetLakes (v : P.CutDart) :
    OnSide s b v ↔ cutEquiv P v ∈ P.sheetLakes s (!b) := by
  rw [mem_sheetLakes]
  rcases v with x | p | p
  · exact Iff.rfl
  · exact Iff.rfl
  · show (!s p) = b ↔ s p = !b
    cases s p <;> cases b <;> simp

namespace IsCompressor

variable (h : IsCompressor D s b)
include h

/-- The regions pushed off are the compressed sheet of one side. -/
theorem pushSet_eq : pushSet D s b = D.compressedRegions (P.sheetLakes s (!b)) := by
  ext e
  obtain ⟨u, rfl⟩ := (cutEquiv D).surjective e
  rw [mem_pushSet, mem_compressedRegions]
  rcases u with y | q | q
  · show OnSide s b ((cutEquiv P).symm y.1) ↔ y.1 ∈ _
    rw [onSide_iff_mem_sheetLakes, Equiv.apply_symm_apply]
  · show OnSide s b (cutDart q) ↔ q.1 ∈ _
    rw [onSide_iff_mem_sheetLakes, cutEquiv_cutDart]
  · exact Iff.rfl

/-- The disc crosses no mark. -/
theorem crossings_eq_zero (hmark : ∀ d, C.mark d = false) : D.crossings = 0 := by
  classical
  have h2 := D.two_mul_crossings
  rw [Finset.sum_eq_zero fun d hd => ?_] at h2
  · omega
  obtain ⟨-, hm, hk⟩ := Finset.mem_filter.1 hd
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  rw [cut_mark] at hm
  rw [cut_kind] at hk
  rcases u with x | p | p
  · simp [cutMark, hmark] at hm
  · by_contra hne
    obtain ⟨p', hp'⟩ := h.lake ⟨cutEquiv P (.along p), ⟨0, Nat.pos_of_ne_zero hne⟩⟩
      (by rw [cut_kind, hk]; decide)
    simp at hp'
  · have hk' : C.kind p.1 = .lake := of_decide_eq_true hm
    rw [← D.count_flip, cut_flip]
    by_contra hne
    obtain ⟨p', hp'⟩ := h.lake ⟨cutEquiv P (.along p), ⟨0, Nat.pos_of_ne_zero hne⟩⟩
      (by rw [cut_kind]; show C.kind p.1 ≠ .glued; rw [hk']; decide)
    simp at hp'

/-- A point of the disc in a lake is in the sheet of the side. -/
theorem mem_sheetLakes_of_lake {q : Point D.count} (hq : (C.cut P).kind q.1 ≠ .glued) :
    q.1 ∈ P.sheetLakes s (!b) := by
  obtain ⟨p, hp⟩ := h.lake q hq
  rw [hp, mem_sheetLakes]
  show s p = !b
  rw [← h.side q p hp, Bool.not_not]

/-- All points of the disc in lakes are in one part of the sheet, joined in itself. -/
theorem exists_touched_part (hD : D.IsDisc) : ∃ M,
    (C.cut P).IsPushablePart (P.sheetLakes s (!b)) M ∧ (∀ u v, IsJoined M u v) ∧
      (∃ d ∈ M, D.count d ≠ 0) ∧ ∀ d ∈ P.sheetLakes s (!b) \ M, D.count d = 0 := by
  classical
  obtain ⟨hconn, hχ, q₁, hq₁⟩ := hD
  have hS := (h.coorientation.isLakeSheet_sheetLakes (b := !b))
  have hk₁ : (C.cut P).kind q₁.1 ≠ .glued := by rw [hq₁]; decide
  obtain ⟨M, hM, hy, hj⟩ := exists_isPushablePart hS.pushable (h.mem_sheetLakes_of_lake hk₁)
  refine ⟨M, hM, hj, ⟨q₁.1, hy, Nat.ne_zero_of_lt q₁.2.2⟩, fun d hd => ?_⟩
  obtain ⟨hdS, hdM⟩ := Finset.mem_sdiff.1 hd
  by_contra hne
  let q : Point D.count := ⟨d, ⟨0, Nat.pos_of_ne_zero hne⟩⟩
  have hkq : (C.cut P).kind q.1 ≠ .glued := hS.pushable.not_glued _ hdS
  have hMp := hM.pushable hS.pushable
  let K : Fin (C.cut P).size → Prop := fun x => x ∈ M ∨ (C.cut P).flip x ∈ M
  have hK : circleSetoid (C.cut P).flip (C.cut P).glue ≤ Setoid.ker K := by
    refine circleSetoid_le (fun x => propext ?_) fun x => propext ?_
    · show K x ↔ K ((C.cut P).flip x)
      simp only [K, (C.cut P).flip_flip, or_comm]
    · show K x ↔ K ((C.cut P).glue x)
      by_cases hx : (C.cut P).kind x = .glued
      · have h₁ : x ∉ M := fun e => hMp.not_glued _ e hx
        have h₂ : (C.cut P).glue x ∉ M := fun e =>
          hMp.not_glued _ e (by rw [(C.cut P).kind_glue, hx])
        simp only [K, h₁, h₂, false_or, hMp.flip_glue_mem]
      · rw [(C.cut P).glue_eq_self hx]
  have hedge : ∀ u v : Point D.count, circleSetoid D.flipPoint D.gluePoint u v →
      circleSetoid (C.cut P).flip (C.cut P).glue u.1 v.1 := fun u v e =>
    (circleSetoid_le (r := (circleSetoid (C.cut P).flip (C.cut P).glue).comap Sigma.fst)
      (fun z => by
        rw [Setoid.comap_rel, D.fst_flipPoint]
        exact circleSetoid_left _ _ _)
      (fun z => by
        rw [Setoid.comap_rel, fst_gluePoint]
        exact circleSetoid_right _ _ _)) e
  have hlake : ∀ u : Point D.count, D.gluePoint u = u → u.1 ∈ P.sheetLakes s (!b) := fun u hu =>
    h.mem_sheetLakes_of_lake fun e => gluePoint_ne e hu
  have hall : ∀ u v, Knottedness.boundarySetoid D.arc D.flipPoint D.gluePoint u v →
      (D.gluePoint u = u ∨ D.gluePoint v = v → (u.1 ∈ M ↔ v.1 ∈ M)) := fun u v e => by
    induction e with
    | rel u v e =>
      intro _
      obtain ⟨hu, hv, rfl | e⟩ := e
      · exact (hMp.mem_iff_of_sameRegion (D.sameRegion_arc u)).symm
      · have hiff := iff_of_eq (hK (hedge u v e))
        have huS := hlake u hu
        have hvS := hlake v hv
        exact ⟨fun e => (hiff.1 (Or.inl e)).resolve_right fun e' => hS.apart _ hvS (hM.subset e'),
          fun e => (hiff.2 (Or.inl e)).resolve_right fun e' => hS.apart _ huS (hM.subset e')⟩
    | refl u => exact fun _ => Iff.rfl
    | symm u v _ ih => exact fun hh => (ih hh.symm).symm
    | trans u v w e₁ e₂ ih ih' =>
      intro hh
      have key : ∀ {a c}, Knottedness.boundarySetoid D.arc D.flipPoint D.gluePoint a c →
          (D.gluePoint a = a ↔ D.gluePoint c = c) := fun {a c} e => by
        induction e with
        | rel a c e => exact iff_of_true e.1 e.2.1
        | refl a => rfl
        | symm a c _ ih => exact ih.symm
        | trans a c f _ _ ih ih' => exact ih.trans ih'
      have hv : D.gluePoint v = v := hh.elim (key e₁).1 (key e₂).2
      exact (ih (Or.inr hv)).trans (ih' (Or.inl hv))
  have := hall q₁ q (D.isBorderedSurface.boundarySetoid_of_eulerChar_eq_one hconn.flags hχ
    (D.gluePoint_eq_self hk₁) (D.gluePoint_eq_self hkq)) (Or.inl (D.gluePoint_eq_self hk₁))
  exact hdM (this.1 hy)

/-- **A compression lowers the complexity**, when no part of the regions pushed off, joined in
itself and with one copy of a point of the disc but not the other, has key below minus four. -/
theorem complexity_compressed_lt_of_forall_key (hD : D.IsDisc) (hmark : ∀ d, C.mark d = false)
    (hkeys : ∀ (M : Finset (Fin ((C.cut P).cut D).size))
      (hp : ((C.cut P).cut D).IsPushablePart (pushSet D s b) M), (∀ u v, IsJoined M u v) →
      ∀ q₀, cutEquiv D (.beside q₀) ∈ M → cutEquiv D (.beside (D.flipPoint q₀)) ∉ M →
      -4 ≤ pushoffKey (hp.pushable h.isPushable)) :
    h.compressed.complexity < P.complexity := by
  classical
  have hs := h.coorientation
  have hS := (hs.isLakeSheet_sheetLakes (b := !b))
  have hfree := fun d => free_compressedRegions (D := D) hS.pushable hS.apart d
  have hL := isPushable_compressedRegions (D := D) hS.pushable
  have hcr := h.crossings_eq_zero hmark
  have hcongr : ∀ {A B : Finset (Fin ((C.cut P).cut D).size)}
      (hA : ((C.cut P).cut D).IsPushable A) (hB : ((C.cut P).cut D).IsPushable B), A = B →
      (pushoff hA).complexity = (pushoff hB).complexity ∧ pushoffKey hA = pushoffKey hB := by
    rintro A B hA hB rfl
    exact ⟨rfl, rfl⟩
  rw [compressed, complexity_lift, complexity_lift, (hcongr h.isPushable hL h.pushSet_eq).1]
  obtain ⟨M₀, hM₀, hj₀, hmeet, hzero⟩ := h.exists_touched_part hD
  set R := P.sheetLakes s (!b) \ M₀ with hR
  have hRp := hM₀.compl hS.pushable
  -- the components away from the disc
  have huntouched : ∀ N, (C.cut P).IsPushablePart (P.sheetLakes s (!b)) N → N ⊆ R →
      ∀ hN : ((C.cut P).cut D).IsPushable (D.segRegions N),
        (pushoff hN).complexity ≤ P.sheetWeight s (!b) N := by
    intro N
    induction N using Finset.strongInduction with
    | _ N ih =>
      intro hN hNR hLN
      rcases N.eq_empty_or_nonempty with rfl | ⟨d, hd⟩
      · have hempty : IsEmpty (Point (pushoff hLN).count) := ⟨fun z => by
          have e : D.segRegions (∅ : Finset (Fin (C.cut P).size)) = ∅ :=
            Finset.eq_empty_of_forall_notMem fun v hv => by
              obtain ⟨u, rfl⟩ := (cutEquiv D).surjective v
              have := mem_segRegions.1 hv
              rcases u with x | q | q <;> simp [IsSegOn] at this
          rcases eq_tailPoint_or_headPoint z with ⟨d, hd, -⟩ | ⟨d, hd, -⟩ <;>
            exact absurd hd.2.2 (e ▸ Finset.notMem_empty _)⟩
        exact (finsum_of_isEmpty _).le.trans (Nat.zero_le _)
      obtain ⟨M, hM, hdM, hj⟩ := exists_isPushablePart (hN.pushable hS.pushable) hd
      have hMS := hN.trans hM
      have hM0 : ∀ d ∈ M, D.count d = 0 := fun d hd => hzero d (hNR (hM.subset hd))
      have hrest := hN.trans (hM.compl (hN.pushable hS.pushable))
      have hseg : ((C.cut P).cut D).IsPushablePart (D.segRegions N) (D.segRegions M) :=
        (isPushablePart_segRegions hS.apart hMS hM0).mono
          (isPushablePart_segRegions hS.apart hN fun d hd => hzero d (hNR hd)).subset
          (segRegions_subset hM.subset)
      rw [hseg.complexity_pushoff_add hLN,
        (hcongr ((hseg.compl hLN).pushable hLN)
          ((isPushablePart_segRegions hS.apart hrest fun d hd =>
            hzero d (hNR (Finset.mem_sdiff.1 hd).1)).pushable hL) (segRegions_sdiff N M)).1]
      obtain ⟨p₀, hp₀, hkey⟩ := hs.exists_key_le hmark hMS hj hdM
      rw [hs.sheetWeight_eq_add hN hM hj hp₀]
      refine Nat.add_le_add ?_ (ih _ (Finset.sdiff_ssubset hM.subset ⟨d, hdM⟩) hrest
        (Finset.sdiff_subset.trans hNR) _)
      have h4 := ((hseg.pushable hLN).four_mul_complexity_pushoff_le
        ((isPushablePart_segRegions hS.apart hMS hM0).free hfree)
        (isJoined_segRegions hM0 hj)).1
      have hk := pushoffKey_segRegions_le (hS.part hMS) hM0 hD hcr (hseg.pushable hLN)
      change _ ≤ pushoffKey (hMS.pushable hS.pushable) at hk
      omega
  -- the component at the disc
  have hsegR := isPushablePart_segRegions (D := D) hS.apart hRp hzero
  rw [hsegR.complexity_pushoff_add hL]
  have hself : P.sheetLakes s (!b) \ R = M₀ := Finset.sdiff_sdiff_eq_self hM₀.subset
  have hL₀ := isPushable_compressedRegions (D := D) (hM₀.pushable hS.pushable)
  have hsd : D.compressedRegions (P.sheetLakes s (!b)) \ D.segRegions R =
      D.compressedRegions M₀ := by rw [compressedRegions_sdiff_segRegions hzero, hself]
  rw [(hcongr ((hsegR.compl hL).pushable hL) hL₀ hsd).1]
  obtain ⟨d, hd, hdne⟩ := hmeet
  obtain ⟨p₀, hp₀, hkey⟩ := hs.exists_key_le hmark hM₀ hj₀ hd
  have hSS : (C.cut P).IsPushablePart (P.sheetLakes s (!b)) (P.sheetLakes s (!b)) :=
    ⟨subset_rfl, hS.pushable.next_mem, fun d _ e => e, fun d e => (hS.pushable.flip_glue_mem d).2 e⟩
  have hP : P.sheetWeight s (!b) (P.sheetLakes s (!b)) = P.complexity :=
    finsum_congr fun q => if_pos (hs.sheetDart_mem q.out)
  rw [← hP, hs.sheetWeight_eq_add hSS hM₀ hj₀ hp₀, Nat.add_comm]
  refine Nat.add_lt_add_of_lt_of_le ?_ (huntouched R hRp subset_rfl _)
  have hkey₀ := D.pushoffKey_compressed_le (hS.part hM₀)
  have hsub : D.compressedRegions M₀ ⊆ D.compressedRegions (P.sheetLakes s (!b)) :=
    hsd ▸ Finset.sdiff_subset
  have hfree₀ := fun d => free_compressedRegions (D := D) (hM₀.pushable hS.pushable)
    (hS.part hM₀).apart d
  rw [hcr, hD.2.1] at hkey₀
  change pushoffKey hL₀ ≤ pushoffKey (hM₀.pushable hS.pushable) + _ - _ at hkey₀
  rcases isJoined_compressed_or_exists_part (hM₀.pushable hS.pushable) (hS.part hM₀).apart hj₀
    hD.1 ⟨d, hd, hdne⟩ with hj | ⟨K, hK, hKj, hRj, hiff⟩
  · obtain ⟨h4, h8⟩ := hL₀.four_mul_complexity_pushoff_le hfree₀ hj
    omega
  · rw [hK.complexity_pushoff_add hL₀]
    obtain ⟨h4, h8⟩ := (hK.pushable hL₀).four_mul_complexity_pushoff_le (hK.free hfree₀) hKj
    obtain ⟨h4', h8'⟩ := ((hK.compl hL₀).pushable hL₀).four_mul_complexity_pushoff_le
      ((hK.compl hL₀).free hfree₀) hRj
    rw [hK.pushoffKey_add hL₀] at hkey₀
    obtain ⟨q₁, hq₁⟩ : ∃ q : Point D.count, (C.cut P).kind q.1 = .lake := hD.2.2
    have hLpart : ((C.cut P).cut D).IsPushablePart (pushSet D s b) (D.compressedRegions M₀) := by
      have := hsd ▸ hsegR.compl hL
      rw [h.pushSet_eq]
      exact this
    have null : ∀ {K' : Finset (Fin ((C.cut P).cut D).size)}
        (hK' : ((C.cut P).cut D).IsPushablePart (D.compressedRegions M₀) K'),
        (∀ u v, IsJoined K' u v) → (∀ q, (besideDart D M₀ (D.flipPoint q)).1 ∈ K' ↔
          (besideDart D M₀ q).1 ∉ K') → -4 ≤ pushoffKey (hK'.pushable hL₀) := by
      intro K' hK' hK'j hiff'
      by_cases hq : (besideDart D M₀ q₁).1 ∈ K'
      · exact hkeys K' (hLpart.trans hK') hK'j q₁ hq fun e => (hiff' q₁).1 e hq
      · exact hkeys K' (hLpart.trans hK') hK'j (D.flipPoint q₁) ((hiff' q₁).2 hq)
          (by rw [D.flipPoint_flipPoint]; exact hq)
    have n₁ := null hK hKj hiff
    have n₂ := null (hK.compl hL₀) hRj fun q => by
      have m₁ := (besideDart D M₀ (D.flipPoint q)).2
      have m₂ := (besideDart D M₀ q).2
      simp only [Finset.mem_sdiff, m₁, m₂, true_and, hiff q]
    omega

end IsCompressor

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
