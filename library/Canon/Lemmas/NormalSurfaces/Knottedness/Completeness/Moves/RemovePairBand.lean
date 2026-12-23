/-
A pattern without a settled pair.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Moves.RemovePairGaps

/-!
# The pattern without a settled pair

A band at the mate joins a pair that is settled at all darts of its edge into a component of
its own. The rest is a pattern with two points fewer on that edge. It keeps a disc boundary,
and its colourings give colourings of the pattern with the pair.

## Main definitions

* `PatternedComplex.Pattern.withoutPair`: what is left without the pair.

## Main results

* `PatternedComplex.Pattern.hasDiscBoundary_withoutPair`.
* `PatternedComplex.Pattern.exists_colouring_of_withoutPair`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles FlagMove

variable {C : PatternedComplex}

namespace Pattern

variable {P : C.Pattern} {x : Fin C.size} {j : Fin C.size → ℕ}

section Band

variable (hj : IsPairFamily P.count x j) (hsep : C.HasSeparateCaps) (hx : C.kind x = .lake)
  (hpx : IsSettled P x j x)
  (ha : P.arc (pairLow hj (circleSetoid_boundaryMate x)) ≠
    pairHigh hj (circleSetoid_boundaryMate x))
  (hall : ∀ e, circleSetoid C.flip C.glue x e →
    IsSettled (bandPair (p := pairLow hj (circleSetoid_boundaryMate x))
      (q := pairHigh hj (circleSetoid_boundaryMate x)) rfl rfl ha) x j e)

/-- The band that joins the pair at the mate. -/
noncomputable abbrev mateBand : C.Pattern :=
  { bandPair (p := pairLow hj (circleSetoid_boundaryMate x))
      (q := pairHigh hj (circleSetoid_boundaryMate x)) rfl rfl ha with
    count := P.count }

/-- What is left without the pair. -/
noncomputable abbrev withoutPair : C.Pattern :=
  { part (isPartition_isPairPoint (P := mateBand hj ha) hj hall).compl with
    count := partCount fun z => ¬ P.IsPairPoint x j z }

include hsep hx

/-- At the mate the band exchanges the two arcs. -/
theorem arc_mateBand : (mateBand hj ha).arc =
    repair P.arc (pairLow hj (circleSetoid_boundaryMate x))
    (pairHigh hj (circleSetoid_boundaryMate x)) :=
  arc_bandPair (p := pairLow hj (circleSetoid_boundaryMate x))
    (q := pairHigh hj (circleSetoid_boundaryMate x)) rfl rfl ha (hsep _ hx)

/-- Away from the pair the band keeps the arcs in the lakes, up to the far ends of its arcs at the
mate. -/
theorem arc_mateBand_of_ne {z : Point P.count}
    (h₁ : ¬ P.IsPairPoint x j z) (h₂ : ¬ P.IsPairPoint x j (P.arc z)) :
    (mateBand hj ha).arc z = P.arc z := by
  rw [arc_mateBand hj hsep hx ha]
  exact repair_of_ne P.arc_arc (fun e => h₁ (e ▸ ⟨circleSetoid_boundaryMate x, Or.inl rfl⟩))
    (fun e => h₂ (by rw [e, P.arc_arc]; exact ⟨circleSetoid_boundaryMate x, Or.inl rfl⟩))
    (fun e => h₁ (e ▸ ⟨circleSetoid_boundaryMate x, Or.inr rfl⟩))
    fun e => h₂ (by rw [e, P.arc_arc]; exact ⟨circleSetoid_boundaryMate x, Or.inr rfl⟩)

omit hsep hx in
/-- A point left, among the old points, and its arc. -/
theorem oldPoint_arc_withoutPair (b : Point (withoutPair hj ha hall).count) :
    oldPoint (fun z => ¬ P.IsPairPoint x j z) ((withoutPair hj ha hall).arc b) =
      (mateBand hj ha).arc (oldPoint (fun z => ¬ P.IsPairPoint x j z) b) :=
  oldPoint_partArc (isPartition_isPairPoint (P := mateBand hj ha) hj hall).compl b

/-- **The deletion of the pair changes only its edge.** -/
theorem isPairRemoved_withoutPair : (withoutPair hj ha hall).IsPairRemoved P x := by
  classical
  refine ⟨fun d hd => ?_, fun d => ?_, fun a b hal h₁ h₂ h₃ h₄ hb hb' => ?_⟩
  · have h : partCount (fun z => ¬ P.IsPairPoint x j z) d +
        (if circleSetoid C.flip C.glue x d then 2 else 0) = P.count d := partCount_not_pair hj d
    rw [← h]
    refine congrArg (partCount (fun z => ¬ P.IsPairPoint x j z) d + ·) (if_congr ?_ rfl rfl)
    refine ⟨eq_or_eq_mate_of_edge hx hd, ?_⟩
    rintro (rfl | rfl)
    · exact Setoid.refl' _ _
    · exact circleSetoid_boundaryMate x
  · exact Nat.le.intro (partCount_not_pair hj d)
  · have hoff : ∀ {d : Fin C.size}, C.kind d = .lake → d ≠ x → d ≠ C.boundaryMate x →
        ¬ circleSetoid C.flip C.glue x d := fun hd n₁ n₂ h =>
      (eq_or_eq_mate_of_edge hx hd h).elim n₁ n₂
    have hkb : C.kind (P.arc a).1 = .lake := (P.kind_arc a).trans hal
    have hab : oldPoint (fun z => ¬ P.IsPairPoint x j z) b = a := by
      refine Point.ext_val hb ?_
      rw [val_oldPoint_not_pair hj b, if_neg (fun h => hoff hal h₁ h₂ (hb ▸ h.1))]
      exact hb'
    have e : oldPoint (fun z => ¬ P.IsPairPoint x j z) ((withoutPair hj ha hall).arc b) = P.arc a :=
      (oldPoint_arc_withoutPair hj ha hall b).trans ((congrArg _ hab).trans
        (arc_mateBand_of_ne hj hsep hx ha (fun h => hoff hal h₁ h₂ h.1)
          fun h => hoff hkb h₃ h₄ h.1))
    have e₁ : ((withoutPair hj ha hall).arc b).1 = (P.arc a).1 := congrArg Sigma.fst e
    refine ⟨e₁, ?_⟩
    have e₂ := congrArg (fun u : Point P.count => u.2.1) e
    simp only [val_oldPoint_not_pair hj] at e₂
    rwa [if_neg fun h => hoff hkb h₃ h₄ (e₁ ▸ h.1)] at e₂

include hpx ha

/-- The far ends of the arcs at the mate are not in the pair. -/
theorem not_isPairPoint_arc_mate :
    ¬ P.IsPairPoint x j (P.arc (pairLow hj (circleSetoid_boundaryMate x))) ∧
      ¬ P.IsPairPoint x j (P.arc (pairHigh hj (circleSetoid_boundaryMate x))) := by
  obtain ⟨_, he, hpe⟩ := hpx
  set p := pairLow hj (circleSetoid_boundaryMate x)
  set q := pairHigh hj (circleSetoid_boundaryMate x)
  have hne : C.boundaryMate x ≠ x := boundaryMate_ne (ne_glued_of_lake hx)
  have hnot : ∀ z : Point P.count, z.1 = C.boundaryMate x → ∀ w : Point P.count,
      w.1 = x → (w.2.1 = j x ∨ w.2.1 = j x + 1) → P.arc z ≠ w := fun z hz w hw hor e => by
    have : z = P.arc w := by rw [← e, P.arc_arc]
    rcases hor with h | h
    · rw [show w = pairLow hj he from Point.ext_val hw h, hpe] at this
      exact hne (hz.symm.trans (congrArg Sigma.fst this))
    · rw [show w = pairHigh hj he from Point.ext_val hw h, ← hpe, P.arc_arc] at this
      exact hne (hz.symm.trans (congrArg Sigma.fst this))
  constructor <;> intro h
  · obtain ⟨hd, hor⟩ := eq_of_isPairPoint (P := P) hx ((P.kind_arc p).trans (hsep _ hx)) h
    rcases hd with e | e
    · exact hnot p rfl _ e (by have := congrArg j e; omega) rfl
    · rcases hor with h' | h'
      · exact P.arc_ne p (Point.ext_val e (h'.trans (congrArg j e)))
      · exact ha (Point.ext_val e (h'.trans (congrArg (fun d => j d + 1) e)))
  · obtain ⟨hd, hor⟩ := eq_of_isPairPoint (P := P) hx ((P.kind_arc q).trans (hsep _ hx)) h
    rcases hd with e | e
    · exact hnot q rfl _ e (by have := congrArg j e; omega) rfl
    · rcases hor with h' | h'
      · have e' : P.arc q = p := Point.ext_val e (h'.trans (congrArg j e))
        exact ha (by rw [← e', P.arc_arc])
      · exact P.arc_ne q (Point.ext_val e (h'.trans (congrArg (fun d => j d + 1) e)))

/-- **One circle is left in the lakes.** -/
theorem hasDiscBoundary_withoutPair (hb : P.HasDiscBoundary)
    (hdef : (mateBand hj ha).doubleDefect = 0) :
    (withoutPair hj ha hall).HasDiscBoundary := by
  classical
  set R := withoutPair hj ha hall
  obtain ⟨hn₁, hn₂⟩ := not_isPairPoint_arc_mate hj hsep hx hpx ha
  set p := pairLow hj (circleSetoid_boundaryMate x)
  set q := pairHigh hj (circleSetoid_boundaryMate x)
  have hkp : C.kind (P.arc p).1 = .lake := (P.kind_arc p).trans (hsep _ hx)
  let keep : Point P.count → Prop := fun z => ¬ P.IsPairPoint x j z
  let rep : Point P.count → Point P.count := fun z =>
    if P.IsPairPoint x j z then P.arc p else z
  have hrep : ∀ z, keep (rep z) := fun z => by
    by_cases h : P.IsPairPoint x j z
    · simp only [rep, if_pos h]; exact hn₁
    · simp only [rep, if_neg h]; exact h
  choose φ hφ using fun z => exists_oldPoint keep (hrep z)
  have hφk : ∀ z, C.kind z.1 = .lake → C.kind (φ z).1 = .lake := fun z hz => by
    rw [show (φ z).1 = (rep z).1 from congrArg Sigma.fst (hφ z)]
    by_cases h : P.IsPairPoint x j z
    · simp only [rep, if_pos h]; exact hkp
    · simp only [rep, if_neg h]; exact hz
  have harcR : ∀ {b c : Point R.count}, C.kind b.1 = .lake →
      repair P.arc p q (oldPoint keep b) = oldPoint keep c → R.LakeJoined b c :=
    fun {b c} hb e => Relation.EqvGen.rel _ _ ⟨hb, Or.inl (oldPoint_injective keep
      ((e.symm.trans (DFunLike.congr_fun (arc_mateBand hj hsep hx ha).symm _)).trans
        (oldPoint_arc_withoutPair hj ha hall b).symm))⟩
  have hjump : repair P.arc p q (P.arc p) = P.arc q :=
    (repair_apply P.arc_arc P.arc_ne (ne_upper rfl)).2.2.1
  have hto : ∀ z, C.kind z.1 = .lake → ¬ P.IsPairPoint x j z → P.IsPairPoint x j (P.arc z) →
      R.LakeJoined (φ z) (φ (P.arc z)) := by
    intro z hz hzM haM
    have hpz : rep (P.arc z) = P.arc p := if_pos haM
    have hzz : rep z = z := if_neg hzM
    obtain ⟨hd, hor⟩ := eq_of_isPairPoint hx ((P.kind_arc z).trans hz) haM
    rcases hd with e | e
    · exfalso
      obtain ⟨_, he, hpe⟩ := hpx
      rcases hor with h' | h'
      · have e' : P.arc z = pairLow hj he := Point.ext_val e (h'.trans (congrArg j e))
        refine hzM ?_
        rw [← P.arc_arc z, e', hpe]
        exact ⟨he, Or.inr rfl⟩
      · have e' : P.arc z = pairHigh hj he :=
          Point.ext_val e (h'.trans (congrArg (fun d => j d + 1) e))
        refine hzM ?_
        rw [← P.arc_arc z, e', ← hpe, P.arc_arc]
        exact ⟨he, Or.inl rfl⟩
    · rcases hor with h' | h'
      · have e' : P.arc z = p := Point.ext_val e (h'.trans (congrArg j e))
        have : φ z = φ (P.arc z) := oldPoint_injective keep (by
          rw [hφ, hφ, hpz, hzz, ← e', P.arc_arc])
        rw [this]
      · have e' : P.arc z = q := Point.ext_val e (h'.trans (congrArg (fun d => j d + 1) e))
        refine Setoid.symm' _ (harcR (hφk _ ((P.kind_arc z).trans hz)) ?_)
        rw [hφ, hφ, hpz, hzz, hjump, ← e', P.arc_arc]
  have key : ∀ u v, P.LakeJoined u v → R.LakeJoined (φ u) (φ v) := by
    intro u v h
    induction h with
    | rel u v h =>
      obtain ⟨hu, rfl | rfl⟩ := h
      · by_cases h₁ : P.IsPairPoint x j u <;> by_cases h₂ : P.IsPairPoint x j (P.arc u)
        · have : φ u = φ (P.arc u) := oldPoint_injective keep (by
            rw [hφ, hφ]
            simp only [rep, if_pos h₁, if_pos h₂])
          rw [this]
        · have := hto (P.arc u) ((P.kind_arc u).trans hu) h₂ (by rwa [P.arc_arc])
          rw [P.arc_arc] at this
          exact Setoid.symm' _ this
        · exact hto u hu h₁ h₂
        · refine harcR (hφk u hu) ?_
          rw [hφ, hφ]
          simp only [rep, if_neg h₁, if_neg h₂]
          exact (DFunLike.congr_fun (arc_mateBand hj hsep hx ha).symm u).trans
            (arc_mateBand_of_ne hj hsep hx ha h₁ h₂)
      · have hm := isPairPoint_matePoint_iff hj hu
        by_cases h₁ : P.IsPairPoint x j u
        · have : φ u = φ (P.matePoint u) := oldPoint_injective keep (by
            rw [hφ, hφ]
            simp only [rep, if_pos h₁, if_pos (hm.2 h₁)])
          rw [this]
        · refine Relation.EqvGen.rel _ _ ⟨hφk u hu, Or.inr ?_⟩
          have hk' := ne_glued_of_lake (hφk u hu)
          have hc := (R.circleSetoid_iff_matePoint (p := φ u) (q := R.matePoint (φ u)) hk'
            (by rw [R.fst_matePoint]; exact kind_boundaryMate_ne hk')).2 (Or.inr rfl)
          have hout : circleSetoid P.flipPoint P.gluePoint (oldPoint keep (φ u))
              (oldPoint keep (R.matePoint (φ u))) :=
            circleSetoid_le (r := Setoid.comap (oldPoint keep)
                (circleSetoid P.flipPoint P.gluePoint))
              (fun b => by
                show circleSetoid P.flipPoint P.gluePoint _ (oldPoint keep (R.flipPoint b))
                rw [show oldPoint keep (R.flipPoint b) = P.flipPoint (oldPoint keep b) from
                  oldPoint_flipPoint
                    (isPartition_isPairPoint (P := mateBand hj ha) hj hall).compl b]
                exact circleSetoid_left _ _ _)
              (fun b => by
                show circleSetoid P.flipPoint P.gluePoint _ (oldPoint keep (R.gluePoint b))
                rw [show oldPoint keep (R.gluePoint b) = P.gluePoint (oldPoint keep b) from
                  oldPoint_gluePoint
                    (isPartition_isPairPoint (P := mateBand hj ha) hj hall).compl b]
                exact circleSetoid_right _ _ _) hc
          have hur : oldPoint keep (φ u) = u := (hφ u).trans (if_neg h₁)
          rw [hur] at hout
          rcases (P.circleSetoid_iff_matePoint (ne_glued_of_lake hu)
            (q := oldPoint keep (R.matePoint (φ u))) (by
              show C.kind (R.matePoint (φ u)).1 ≠ .glued
              rw [R.fst_matePoint]
              exact kind_boundaryMate_ne hk')).1 hout with e | e
          · exfalso
            have e' : R.matePoint (φ u) = φ u := oldPoint_injective keep (e.trans hur.symm)
            exact boundaryMate_ne hk' (by rw [← R.fst_matePoint, e'])
          · refine oldPoint_injective keep ?_
            rw [hφ, e]
            exact if_neg fun h => h₁ (hm.1 h)
    | refl => exact Setoid.refl' _ _
    | symm _ _ _ ih => exact Setoid.symm' _ ih
    | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'
  obtain ⟨p₀, hp₀⟩ := hb.exists_lake
  refine ⟨?_, ⟨φ p₀, hφk p₀ hp₀⟩, fun b c hbk hck => ?_⟩
  · have hd := doubleDefect_eq_add (isPartition_isPairPoint (P := mateBand hj ha) hj hall)
    have := (part (isPartition_isPairPoint (P := mateBand hj ha) hj hall)).doubleDefect_nonneg
    have := (withoutPair hj ha hall).doubleDefect_nonneg
    have e : (withoutPair hj ha hall).doubleDefect =
        (part (isPartition_isPairPoint (P := mateBand hj ha) hj hall).compl).doubleDefect := rfl
    show (withoutPair hj ha hall).doubleDefect = 0
    omega
  · have hback : ∀ b : Point R.count, φ (oldPoint keep b) = b := fun b => oldPoint_injective keep
      ((hφ _).trans (if_neg (keep_oldPoint keep b)))
    have := key _ _ (hb.joined (oldPoint keep b) (oldPoint keep c) hbk hck)
    rwa [hback, hback] at this

omit hsep hpx in
/-- Merged mates are mates. -/
theorem mergeGap_mateGap {z : Place P.count} (hz : C.kind z.1 = .lake)
    (hzm : ¬ P.IsMiddle x j z) :
    mergeGap hj (P.mateGap z) = (withoutPair hj ha hall).mateGap (mergeGap hj z) := by
  classical
  let R := withoutPair hj ha hall
  have hkey := pairNumber_mate hj hx
  refine Place.ext_val rfl ?_
  rw [val_mergeGap, P.val_mateGap, R.val_mateGap, val_mergeGap]
  show (if circleSetoid C.flip C.glue x (C.boundaryMate z.1) ∧
      j (C.boundaryMate z.1) < P.count z.1 - z.2.1 then P.count z.1 - z.2.1 - 2
    else P.count z.1 - z.2.1) = partCount (fun u => ¬ P.IsPairPoint x j u) z.1 - _
  have hc := partCount_not_pair hj z.1
  have := z.2.2
  have hclass : circleSetoid C.flip C.glue x (C.boundaryMate z.1) ↔
      circleSetoid C.flip C.glue x z.1 :=
    ⟨fun h => Setoid.trans' _ h (Setoid.symm' _ (circleSetoid_boundaryMate z.1)),
      fun h => Setoid.trans' _ h (circleSetoid_boundaryMate z.1)⟩
  simp only [hclass]
  by_cases he : circleSetoid C.flip C.glue x z.1
  · have hd := eq_or_eq_mate_of_edge hx hz he
    have hk : z.2.1 ≠ j z.1 + 1 := fun e => hzm ⟨hd, e⟩
    have hjj : j (C.boundaryMate z.1) + j z.1 + 2 = P.count z.1 := by
      rcases hd with e | e <;> rw [e]
      · exact hkey
      · rw [boundaryMate_boundaryMate, P.count_boundaryMate, add_comm (j x)]
        exact hkey
    simp only [he, true_and, if_true] at hc ⊢
    split_ifs <;> omega
  · simp only [he, false_and, if_false] at hc ⊢
    omega

omit hpx in
/-- **The colours without the pair give colours with it**: off the middle the merged colour, there
the other one. -/
theorem exists_colouring_of_withoutPair {colR : Place (withoutPair hj ha hall).count → Bool}
    (hR' : (withoutPair hj ha hall).IsColouring colR) :
    ∃ (col : Place P.count → Bool) (g : Bool), P.IsColouring col ∧
      (∀ z : Place P.count, C.kind z.1 = .lake → ¬ P.IsMiddle x j z →
        col z = colR (mergeGap hj z)) ∧
      (∀ z : Place P.count, P.IsMiddle x j z → col z = !g) ∧
      ∀ e (he : circleSetoid C.flip C.glue x e), C.kind e = .lake →
        colR (mergeGap hj (P.gapBefore (pairLow hj he))) = g := by
  classical
  let R := withoutPair hj ha hall
  set q₀ := C.boundaryMate x with hq₀
  have hx' : C.kind q₀ = .lake := hsep _ hx
  have hkey := pairNumber_mate hj hx
  have he₀ : circleSetoid C.flip C.glue x x := Setoid.refl' _ x
  have he₁ : circleSetoid C.flip C.glue x q₀ := circleSetoid_boundaryMate x
  let low : ∀ e, circleSetoid C.flip C.glue x e → Place P.count := fun e he =>
    P.gapBefore (pairLow hj he)
  let high : ∀ e, circleSetoid C.flip C.glue x e → Place P.count := fun e he =>
    (pairHigh hj he).place
  let g : Bool := colR (mergeGap hj (low x he₀))
  let f : Place P.count → Bool := fun z =>
    if P.IsMiddle x j z then !g else colR (mergeGap hj z)
  obtain ⟨col, hseg, hcol⟩ := exists_segment_colour (P := P) f fun z hz _ => by
    by_cases hzm : P.IsMiddle x j z
    · simp only [f, if_pos hzm, if_pos ((isMiddle_mateGap_iff hj hx z).2 hzm)]
    · simp only [f, if_neg hzm, if_neg fun h => hzm ((isMiddle_mateGap_iff hj hx z).1 h),
        mergeGap_mateGap hj hx ha hall hz hzm]
      exact hR'.apply_mateGap (x := mergeGap hj z) hz
  have hout : ∀ z : Place P.count, C.kind z.1 = .lake → ¬ P.IsMiddle x j z →
      col z = colR (mergeGap hj z) := fun z hz hzm => by rw [hcol z hz]; exact if_neg hzm
  have hmid : ∀ z : Place P.count, P.IsMiddle x j z → col z = !g := fun z hzm => by
    rw [hcol z (by rcases hzm.1 with e | e <;> rw [e] <;> assumption)]
    exact if_pos hzm
  have hlowhigh : ∀ e (he : circleSetoid C.flip C.glue x e),
      mergeGap hj (low e he) = mergeGap hj (high e he) := fun e he =>
    mergeGap_gapBefore_pairLow hj he
  have hlow : ∀ e (he : circleSetoid C.flip C.glue x e), ¬ P.IsMiddle x j (low e he) :=
    fun e he => not_isMiddle_gapBefore_pairLow hj he
  have hhigh : ∀ e (he : circleSetoid C.flip C.glue x e), ¬ P.IsMiddle x j (high e he) :=
    fun e he => not_isMiddle_place_pairHigh hj he
  have hg₁ : colR (mergeGap hj (low q₀ he₁)) = g := by
    have e : P.mateGap (low x he₀) = high q₀ he₁ := Place.ext_val rfl (by
      rw [val_mateGap]
      show P.count x - j x = j q₀ + 2
      rw [hq₀]
      omega)
    rw [hlowhigh q₀ he₁, ← e, mergeGap_mateGap hj hx ha hall (z := low x he₀) hx (hlow x he₀)]
    exact hR'.apply_mateGap (x := mergeGap hj (low x he₀)) hx
  have hgap : ∀ e (he : circleSetoid C.flip C.glue x e), C.kind e = .lake →
      colR (mergeGap hj (low e he)) = g := fun e he hk => by
    rcases eq_or_eq_mate_of_edge hx hk he with rfl | rfl
    · rfl
    · exact hg₁
  have hnml : ∀ d, ¬ P.IsMiddle x j ⟨d, Fin.last _⟩ := fun d h => by
    obtain ⟨hd, hv⟩ := h
    have : j d + 1 < P.count d := hj.lt d (by
      rcases hd with e | e <;> change d = _ at e <;> rw [e]
      exact he₁)
    simp only [Fin.val_last] at hv
    omega
  have hpoint : ∀ z : Point P.count, C.kind z.1 = .lake →
      col z.place = !col (P.gapBefore z) := by
    intro z hz
    obtain ⟨d, k⟩ := z
    by_cases he : circleSetoid C.flip C.glue x d
    · have hd := eq_or_eq_mate_of_edge hx hz he
      have hlo : ∀ (h : k.1 = j d), P.gapBefore ⟨d, k⟩ = low d he := fun h =>
        Place.ext_val rfl h
      by_cases h₁ : k.1 = j d
      · rw [hmid _ ⟨hd, show k.1 + 1 = j d + 1 by omega⟩, hlo h₁, hout _ hz (hlow d he),
          hgap d he hz]
      by_cases h₂ : k.1 = j d + 1
      · have hp : Point.place (⟨d, k⟩ : Point P.count) = high d he :=
          Place.ext_val rfl (show k.1 + 1 = j d + 2 by omega)
        rw [hmid (P.gapBefore ⟨d, k⟩) ⟨hd, h₂⟩, hp, hout _ hz (hhigh d he), ← hlowhigh d he,
          hgap d he hz, Bool.not_not]
      have hc := partCount_not_pair hj d
      rw [if_pos he] at hc
      have := k.2
      have := hj.lt d he
      let b : Point R.count := ⟨d, ⟨if j d < k.1 then k.1 - 2 else k.1, by
        show _ < partCount (fun u => ¬ P.IsPairPoint x j u) d
        split_ifs <;> omega⟩⟩
      rw [hout _ hz fun h => by have := h.2; change k.1 + 1 = j d + 1 at this; omega,
        hout (P.gapBefore ⟨d, k⟩) hz fun h => h₂ h.2]
      refine Eq.trans ?_ ((hR'.point b hz).trans ?_)
      · refine congrArg colR (Place.ext_val rfl ?_)
        rw [val_mergeGap]
        show (if circleSetoid C.flip C.glue x d ∧ j d < k.1 + 1 then k.1 + 1 - 2 else k.1 + 1) =
          (if j d < k.1 then k.1 - 2 else k.1) + 1
        simp only [he, true_and]
        split_ifs <;> omega
      · refine congrArg (fun u => !colR u) (Place.ext_val rfl ?_)
        rw [val_mergeGap]
        show (if j d < k.1 then k.1 - 2 else k.1) =
          if circleSetoid C.flip C.glue x d ∧ j d < k.1 then k.1 - 2 else k.1
        simp only [he, true_and]
    · have hnm : ∀ u : Place P.count, u.1 = d → ¬ P.IsMiddle x j u := fun u hu h => by
        refine he ?_
        rcases h.1 with e | e <;> rw [hu] at e <;> rw [e]
        exact he₁
      have hc := partCount_not_pair hj d
      rw [if_neg he] at hc
      let b : Point R.count := ⟨d, ⟨k.1, by
        show k.1 < partCount (fun u => ¬ P.IsPairPoint x j u) d
        have := k.2
        omega⟩⟩
      rw [hout _ hz (hnm _ rfl), hout (P.gapBefore ⟨d, k⟩) hz (hnm _ rfl)]
      refine Eq.trans ?_ ((hR'.point b hz).trans ?_)
      · exact congrArg colR (Place.ext_val rfl (if_neg fun h => he h.1))
      · exact congrArg (fun u => !colR u) (Place.ext_val rfl (if_neg fun h => he h.1).symm)
  have hcolP : P.IsColouring col := isColouring_of_steps hseg (fun d hd => by
    rw [hout ⟨C.next d, 0⟩ ((C.kind_next d).trans hd) (not_isMiddle_zero _), mergeGap_zero,
      hout ⟨d, Fin.last _⟩ hd (hnml _), mergeGap_last]
    exact hR'.corner d hd) hpoint
  exact ⟨col, g, hcolP, hout, hmid, hgap⟩

omit hsep hpx in
/-- **The next gap away from the two ends of the pair** merges to the next gap. -/
theorem mergeGap_nextGap_mateBand {z : Place P.count} (hz : C.kind z.1 = .lake)
    (hzm : ¬ P.IsMiddle x j z) (hzl : ¬ (circleSetoid C.flip C.glue x z.1 ∧ z.2.1 = j z.1)) :
    mergeGap hj ((mateBand hj ha).nextGap z) =
      (withoutPair hj ha hall).nextGap (mergeGap hj z) := by
  classical
  let R := withoutPair hj ha hall
  set T := mateBand hj ha
  have hc := partCount_not_pair hj z.1
  have := z.2.2
  by_cases hlt : z.2.1 < P.count z.1
  · have hnot : ¬ P.IsPairPoint x j ⟨z.1, ⟨z.2.1, hlt⟩⟩ := fun h => by
      rcases h.2 with e | e
      · exact hzl ⟨h.1, e⟩
      · exact hzm ⟨eq_or_eq_mate_of_edge hx hz h.1, e⟩
    obtain ⟨b, hb⟩ := exists_oldPoint (fun u => ¬ P.IsPairPoint x j u) hnot
    have hb₁ : b.1 = z.1 := congrArg Sigma.fst hb
    have hb₂ := congrArg (fun u : Point P.count => u.2.1) hb
    simp only [val_oldPoint_not_pair hj] at hb₂
    have hbz : R.gapBefore b = mergeGap hj z := by
      refine Place.ext_val hb₁ ?_
      rw [val_mergeGap]
      show b.2.1 = _
      by_cases he : circleSetoid C.flip C.glue x z.1
      · have hk : z.2.1 ≠ j z.1 + 1 := fun e => hzm ⟨eq_or_eq_mate_of_edge hx hz he, e⟩
        have hk' : z.2.1 ≠ j z.1 := fun e => hzl ⟨he, e⟩
        simp only [hb₁, he, true_and] at hb₂ ⊢
        split_ifs at hb₂ ⊢ <;> omega
      · simp only [hb₁, he, false_and, if_false] at hb₂ ⊢
        exact hb₂
    have e₁ : T.nextGap z = (T.arc ⟨z.1, ⟨z.2.1, hlt⟩⟩).place := dif_pos hlt
    rw [e₁, ← hbz, nextGap_gapBefore R b, ← hb, ← oldPoint_arc_withoutPair hj ha hall b]
    refine Place.ext_val rfl ?_
    rw [val_mergeGap]
    set c := R.arc b
    have hv := val_oldPoint_not_pair hj c
    change (if circleSetoid C.flip C.glue x c.1 ∧
      j c.1 < (oldPoint (fun u => ¬ P.IsPairPoint x j u) c).2.1 + 1
      then (oldPoint (fun u => ¬ P.IsPairPoint x j u) c).2.1 + 1 - 2
      else (oldPoint (fun u => ¬ P.IsPairPoint x j u) c).2.1 + 1) = c.2.1 + 1
    rw [hv]
    by_cases he : circleSetoid C.flip C.glue x c.1
    · have hnot' := keep_oldPoint (fun u => ¬ P.IsPairPoint x j u) c
      have hne₁ : (oldPoint (fun u => ¬ P.IsPairPoint x j u) c).2.1 ≠ j c.1 :=
        fun e => hnot' ⟨he, Or.inl e⟩
      rw [hv] at hne₁
      simp only [he, true_and] at hne₁ ⊢
      split_ifs at hne₁ ⊢ <;> omega
    · simp only [he, false_and, if_false]
  · have hl : z = ⟨z.1, Fin.last _⟩ := Place.ext_val rfl (by
      simp only [Fin.val_last]
      omega)
    have e₁ : T.nextGap z = ⟨C.next z.1, 0⟩ := dif_neg hlt
    rw [e₁, mergeGap_zero, hl, mergeGap_last]
    refine Eq.symm ?_
    exact dif_neg (show ¬ (Fin.last (R.count z.1)).1 < R.count z.1 from Nat.lt_irrefl _)

omit hsep hpx in
/-- The next gap of a raised gap is not between the pair. -/
theorem not_isMiddle_nextGap_splitGap (y : Place (withoutPair hj ha hall).count)
    (hy : C.kind y.1 = .lake) :
    ¬ P.IsMiddle x j ((mateBand hj ha).nextGap (splitGap hj y)) := fun h => by
  set T := mateBand hj ha
  have he₁ : circleSetoid C.flip C.glue x (C.boundaryMate x) := circleSetoid_boundaryMate x
  obtain ⟨hd, hm⟩ := h
  rw [nextGap] at hd hm
  split at hd
  · next hlt =>
    rw [dif_pos hlt] at hm
    set z : Point P.count := ⟨(splitGap hj y).1, ⟨(splitGap hj y).2.1, hlt⟩⟩
    have he : circleSetoid C.flip C.glue x (T.arc z).1 := by
      rcases hd with e | e <;> change (T.arc z).1 = _ at e <;> rw [e]
      exact he₁
    have : P.IsPairPoint x j z := (isPartition_isPairPoint (P := T) hj hall).arc z |>.1
      ⟨he, Or.inl (Nat.succ_injective hm :)⟩
    rcases this.2 with e | e
    · exact splitGap_ne_low hj y ⟨this.1, e⟩
    · exact not_isMiddle_splitGap hj y ⟨eq_or_eq_mate_of_edge hx hy this.1, e⟩
  · next hlt =>
    rw [dif_neg hlt] at hm
    simp at hm

end Band

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
