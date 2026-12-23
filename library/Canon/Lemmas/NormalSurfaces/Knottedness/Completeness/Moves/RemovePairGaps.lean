/-
The gaps around a pair of neighbours in a lake.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Moves.SettledPair

/-!
# The gaps around a pair

Let two neighbouring points be chosen on every dart of an edge in a lake. Deleting them merges
the three gaps around them into one. We define the merged gaps and the way back, and show that a
pair settled at the mate leaves a trivial boundary when the arcs close up.

## Main definitions

* `PatternedComplex.Pattern.IsPairRemoved`: the counts and arcs in the lakes after the deletion.
* `PatternedComplex.Pattern.mergeGap`, `PatternedComplex.Pattern.splitGap`: merging and back.

## Main results

* `PatternedComplex.Pattern.hasTrivialBoundary_of_settled_mate`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles FlagMove

variable {C : PatternedComplex}

namespace Pattern

/-- Two points fewer on an edge of a lake, the arcs away from it as they were. -/
structure IsPairRemoved (Q P : C.Pattern) (x : Fin C.size) : Prop where
  /-- The lakes have two points fewer at the edge. -/
  count_lake : ∀ d, C.kind d = .lake →
    P.count d = Q.count d + if d = x ∨ d = C.boundaryMate x then 2 else 0
  /-- No edge has more points. -/
  count_le : ∀ d, Q.count d ≤ P.count d
  /-- The arcs away from the edge join the old numbers. -/
  arc : ∀ (a : Point P.count) (b : Point Q.count), C.kind a.1 = .lake → a.1 ≠ x →
    a.1 ≠ C.boundaryMate x → (P.arc a).1 ≠ x → (P.arc a).1 ≠ C.boundaryMate x → b.1 = a.1 →
    b.2.1 = a.2.1 → (Q.arc b).1 = (P.arc a).1 ∧ (Q.arc b).2.1 = (P.arc a).2.1

variable {P : C.Pattern} {x : Fin C.size}

/-- A copy in the lakes of a surface without a pair lacks the pair as well. -/
theorem IsPairRemoved.of_isLakeCopy {R Q : C.Pattern} (h : R.IsPairRemoved P x)
    (hQ : Q.IsLakeCopy R) (hle : ∀ d, Q.count d ≤ R.count d) : Q.IsPairRemoved P x where
  count_lake d hd := by rw [hQ.count d hd, h.count_lake d hd]
  count_le d := (hle d).trans (h.count_le d)
  arc a b ha h₁ h₂ h₃ h₄ hb hb' := by
    let r : Point R.count :=
      ⟨b.1, ⟨b.2.1, by rw [← hQ.count _ (hb ▸ ha)]; exact b.2.2⟩⟩
    obtain ⟨e₁, e₂⟩ := h.arc a r ha h₁ h₂ h₃ h₄ hb hb'
    obtain ⟨f₁, f₂⟩ := hQ.arc b r (hb ▸ ha) rfl rfl
    exact ⟨f₁.trans e₁, f₂.trans e₂⟩

variable {j : Fin C.size → ℕ}

/-- The gap between the two points of a pair. -/
def IsMiddle (P : C.Pattern) (x : Fin C.size) (j : Fin C.size → ℕ) (z : Place P.count) : Prop :=
  (z.1 = x ∨ z.1 = C.boundaryMate x) ∧ z.2.1 = j z.1 + 1

section Pair

variable (hj : IsPairFamily P.count x j) (hsep : C.HasSeparateCaps) (hx : C.kind x = .lake)
include hj hsep hx

omit hj hsep in
/-- A point of the pair in a lake is on one of the two lake darts. -/
theorem eq_of_isPairPoint {z : Point P.count} (hz : C.kind z.1 = .lake)
    (h : P.IsPairPoint x j z) :
    (z.1 = x ∨ z.1 = C.boundaryMate x) ∧ (z.2.1 = j z.1 ∨ z.2.1 = j z.1 + 1) :=
  ⟨eq_or_eq_mate_of_edge hx hz h.1, h.2⟩

omit hsep in
/-- The mate of the middle gap is one. -/
theorem isMiddle_mateGap_iff (z : Place P.count) :
    P.IsMiddle x j (P.mateGap z) ↔ P.IsMiddle x j z := by
  have key := pairNumber_mate hj hx
  have hfwd : ∀ z : Place P.count, P.IsMiddle x j z → P.IsMiddle x j (P.mateGap z) := by
    rintro z ⟨hzd, hzv⟩
    rcases hzd with e | e
    · refine ⟨Or.inr (by rw [fst_mateGap, e]), ?_⟩
      rw [val_mateGap, fst_mateGap, hzv, e]
      omega
    · refine ⟨Or.inl (by rw [fst_mateGap, e, boundaryMate_boundaryMate]), ?_⟩
      rw [val_mateGap, fst_mateGap, hzv, e, boundaryMate_boundaryMate, P.count_boundaryMate]
      omega
  exact ⟨fun h => by simpa [P.mateGap_mateGap] using hfwd _ h, hfwd z⟩

/-- **Two returns in lakes are a trivial boundary.** -/
theorem hasTrivialBoundary_of_settled_mate (hb : P.HasDiscBoundary) (hpx : IsSettled P x j x)
    (hpx' : IsSettled P x j (C.boundaryMate x)) : P.HasTrivialBoundary := by
  classical
  have hx' : C.kind (C.boundaryMate x) = .lake := hsep _ hx
  have hxx' : C.boundaryMate x ≠ x := boundaryMate_ne (ne_glued_of_lake hx)
  obtain ⟨_, he₀, a₀⟩ := hpx
  obtain ⟨_, he₁, a₁⟩ := hpx'
  have hclosed : ∀ z : Point P.count, C.kind z.1 = .lake →
      (P.IsPairPoint x j (P.arc z) ↔ P.IsPairPoint x j z) := by
    have hfwd : ∀ z : Point P.count, C.kind z.1 = .lake → P.IsPairPoint x j z →
        P.IsPairPoint x j (P.arc z) := fun z hz h => by
      obtain ⟨hd, hor⟩ := eq_of_isPairPoint hx hz h
      obtain ⟨d, k⟩ := z
      rcases hd with e | e <;> change d = _ at e <;> subst e <;> rcases hor with e | e
      · rw [show (⟨d, k⟩ : Point P.count) = pairLow hj he₀ from Point.ext_val rfl e, a₀]
        exact ⟨he₀, Or.inr rfl⟩
      · rw [show (⟨d, k⟩ : Point P.count) = pairHigh hj he₀ from Point.ext_val rfl e, ← a₀,
          P.arc_arc]
        exact ⟨he₀, Or.inl rfl⟩
      · rw [show (⟨C.boundaryMate x, k⟩ : Point P.count) = pairLow hj he₁ from
          Point.ext_val rfl e, a₁]
        exact ⟨he₁, Or.inr rfl⟩
      · rw [show (⟨C.boundaryMate x, k⟩ : Point P.count) = pairHigh hj he₁ from
          Point.ext_val rfl e, ← a₁, P.arc_arc]
        exact ⟨he₁, Or.inl rfl⟩
    exact fun z hz => ⟨fun h => P.arc_arc z ▸ hfwd _ ((P.kind_arc z).trans hz) h, hfwd z hz⟩
  have hpair : ∀ z : Point P.count, C.kind z.1 = .lake → P.IsPairPoint x j z := by
    intro z hz
    have key : ∀ u v, P.LakeJoined u v → (P.IsPairPoint x j u ↔ P.IsPairPoint x j v) := by
      intro u v h
      induction h with
      | rel u v h =>
        obtain ⟨hu, rfl | rfl⟩ := h
        · exact (hclosed u hu).symm
        · exact (isPairPoint_matePoint_iff hj hu).symm
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    exact (key (pairLow hj he₀) z (hb.joined _ _ hx hz)).1 ⟨he₀, Or.inl rfl⟩
  obtain ⟨col, hseg, hcol⟩ := exists_segment_colour (P := P) (fun z => decide (P.IsMiddle x j z))
    fun z _ _ => decide_eq_decide.2 (isMiddle_mateGap_iff hj hx z)
  have hmid : ∀ z : Place P.count, C.kind z.1 = .lake → (col z = true ↔ P.IsMiddle x j z) :=
    fun z hz => by rw [hcol z hz, decide_eq_true_eq]
  have hfalse : ∀ z : Place P.count, C.kind z.1 = .lake → (z.2.1 = 0 ∨ z.2.1 = P.count z.1) →
      col z = false := fun z hz h => Bool.eq_false_iff.2 fun e => by
    obtain ⟨hd, hv⟩ := (hmid z hz).1 e
    have hlt : j z.1 + 1 < P.count z.1 := hj.lt _ (by
      rcases hd with e' | e' <;> rw [e']
      · exact circleSetoid_boundaryMate x)
    omega
  have hcolP : P.IsColouring col := isColouring_of_steps hseg
    (fun d hd => by
      rw [hfalse ⟨C.next d, 0⟩ ((C.kind_next d).trans hd) (Or.inl rfl),
        hfalse ⟨d, Fin.last _⟩ hd (Or.inr rfl)])
    fun z hz => by
      obtain ⟨hd, hor⟩ := eq_of_isPairPoint hx hz (hpair z hz)
      rcases hor with e | e
      · rw [(hmid z.place hz).2 ⟨hd, show z.2.1 + 1 = j z.1 + 1 by omega⟩,
          Bool.eq_false_iff.2 fun h => absurd ((hmid (P.gapBefore z) hz).1 h).2
            (show z.2.1 ≠ _ + 1 by show z.2.1 ≠ j z.1 + 1; omega)]
        rfl
      · rw [(hmid (P.gapBefore z) hz).2 ⟨hd, e⟩,
          Bool.eq_false_iff.2 fun h => absurd ((hmid z.place hz).1 h).2
            (show z.2.1 + 1 ≠ j z.1 + 1 by omega)]
        rfl
  let mid : ∀ e, circleSetoid C.flip C.glue x e → Place P.count := fun e he =>
    ⟨e, ⟨j e + 1, (hj.lt e he).trans (Nat.lt_succ_self _)⟩⟩
  have hm₀ : C.kind (mid x he₀).1 = .lake ∧ col (mid x he₀) = true :=
    ⟨hx, (hmid (mid x he₀) hx).2 ⟨Or.inl rfl, rfl⟩⟩
  have hm₁ : C.kind (mid _ he₁).1 = .lake ∧ col (mid _ he₁) = true :=
    ⟨hx', (hmid (mid _ he₁) hx').2 ⟨Or.inr rfl, rfl⟩⟩
  let u : P.sideGaps col := ⟨_, hm₀⟩
  let w : P.sideGaps col := ⟨_, hm₁⟩
  have huw : u ≠ w := fun e => hxx' (congrArg (fun t : P.sideGaps col => t.1.1) e).symm
  have honly : ∀ z : P.sideGaps col, z = u ∨ z = w := fun z => by
    obtain ⟨⟨d, k⟩, hd, hc⟩ := z
    obtain ⟨hd', hk⟩ := (hmid ⟨d, k⟩ hd).1 hc
    rcases hd' with e | e <;> change d = _ at e <;> subst e
    · exact Or.inl (Subtype.ext (Place.ext_val rfl hk))
    · exact Or.inr (Subtype.ext (Place.ext_val rfl hk))
  have hfix : sidePerm hcolP = 1 := by
    refine Equiv.ext fun z => Subtype.ext ((val_sidePerm hcolP z).trans ?_)
    have hgen : ∀ e (he : circleSetoid C.flip C.glue x e), P.arc (pairLow hj he) = pairHigh hj he →
        P.nextGap (mid e he) = mid e he := fun e he a => by
      rw [show mid e he = P.gapBefore (pairHigh hj he) from Place.ext_val rfl rfl,
        nextGap_gapBefore P, show P.arc (pairHigh hj he) = pairLow hj he by rw [← a, P.arc_arc]]
      exact Place.ext_val rfl rfl
    rcases honly z with rfl | rfl
    · exact hgen x he₀ a₀
    · exact hgen _ he₁ a₁
  have hcard : Nat.card (P.sideGaps col) = 2 :=
    Nat.card_eq_two_iff.2 ⟨u, w, huw, Set.eq_univ_of_forall fun z => honly z⟩
  refine ⟨col, hcolP, isDiscSide_iff.2 ⟨fun a b => ?_, ?_⟩, fun d e hd => ?_, fun A hA _ => ?_⟩
  · have huw' : sideMate hcolP hsep u = w := by
      refine Subtype.ext (Place.ext_val rfl ?_)
      show (P.mateGap u.1).2.1 = _
      rw [val_mateGap]
      show P.count x - (j x + 1) = j (C.boundaryMate x) + 1
      have := pairNumber_mate hj hx
      omega
    have h := sideJoined_sideMate hcolP hsep u
    rw [huw'] at h
    rcases honly a with rfl | rfl <;> rcases honly b with rfl | rfl
    exacts [Relation.EqvGen.refl _, h, Relation.EqvGen.symm _ _ h, Relation.EqvGen.refl _]
  · have hE := two_mul_card_segments hcolP hsep
    have hV : P.innerVertices col = 0 := by
      have : IsEmpty {d // C.kind d = .lake ∧ col ⟨d, 0⟩ = true} := ⟨fun d => by
        have h := d.2.2
        rw [hfalse ⟨d.1, 0⟩ d.2.1 (Or.inl rfl)] at h
        cases h⟩
      exact Nat.card_of_isEmpty
    rw [hcard] at hE
    rw [sideEuler, hV, card_faces_eq hcolP, hfix, Perm.card_cycles_one, hcard]
    omega
  · obtain ⟨-, hk, hc⟩ := hd.1
    rw [hfalse ⟨d, 0⟩ hk (Or.inl rfl)] at hc
    cases hc
  · refine Set.eq_empty_iff_forall_notMem.2 fun d hd => ?_
    obtain ⟨⟨-, hk, hc⟩, -⟩ := hA d hd
    rw [hfalse ⟨d, 0⟩ hk (Or.inl rfl)] at hc
    cases hc

end Pair

/-- The numbers of gaps once a pair is deleted: the gaps on both sides of it become one. -/
theorem mergeNumber_lt (hj : IsPairFamily P.count x j) (z : Place P.count) :
    (open Classical in if circleSetoid C.flip C.glue x z.1 ∧ j z.1 < z.2.1 then z.2.1 - 2
      else z.2.1) < partCount (fun u => ¬ P.IsPairPoint x j u) z.1 + 1 := by
  classical
  have hc := partCount_not_pair hj z.1
  have := z.2.2
  by_cases he : circleSetoid C.flip C.glue x z.1
  · have := hj.lt _ he
    rw [if_pos he] at hc
    split_ifs with h
    · omega
    · have : ¬ j z.1 < z.2.1 := fun e => h ⟨he, e⟩
      omega
  · rw [if_neg he] at hc
    rw [if_neg fun h => he h.1]
    omega

/-- A gap as one of the surface without the pair. -/
noncomputable def mergeGap (hj : IsPairFamily P.count x j) (z : Place P.count) :
    Place (partCount fun u => ¬ P.IsPairPoint x j u) :=
  ⟨z.1, ⟨_, mergeNumber_lt hj z⟩⟩

open Classical in
/-- A gap of the surface without the pair, the merged one as the upper of its two. -/
noncomputable def splitGap (hj : IsPairFamily P.count x j)
    (y : Place (partCount fun u => ¬ P.IsPairPoint x j u)) : Place P.count :=
  ⟨y.1, ⟨if circleSetoid C.flip C.glue x y.1 ∧ j y.1 ≤ y.2.1 then y.2.1 + 2 else y.2.1, by
    have hc := partCount_not_pair hj y.1
    have := y.2.2
    by_cases he : circleSetoid C.flip C.glue x y.1
    · rw [if_pos he] at hc
      split_ifs <;> omega
    · rw [if_neg he] at hc
      rw [if_neg fun h => he h.1]
      omega⟩⟩

open Classical in
/-- The number of a gap without the pair. -/
theorem val_mergeGap (hj : IsPairFamily P.count x j) (z : Place P.count) :
    (mergeGap hj z).2.1 =
      if circleSetoid C.flip C.glue x z.1 ∧ j z.1 < z.2.1 then z.2.1 - 2 else z.2.1 :=
  rfl

open Classical in
/-- The number of a raised gap. -/
theorem val_splitGap (hj : IsPairFamily P.count x j)
    (y : Place (partCount fun u => ¬ P.IsPairPoint x j u)) :
    (splitGap hj y).2.1 =
      if circleSetoid C.flip C.glue x y.1 ∧ j y.1 ≤ y.2.1 then y.2.1 + 2 else y.2.1 :=
  rfl

/-- Lowering a raised gap gives it back. -/
theorem mergeGap_splitGap (hj : IsPairFamily P.count x j)
    (y : Place (partCount fun u => ¬ P.IsPairPoint x j u)) :
    mergeGap hj (splitGap hj y) = y := by
  classical
  refine Place.ext_val rfl ?_
  rw [val_mergeGap, val_splitGap]
  show (if circleSetoid C.flip C.glue x y.1 ∧ _ then _ else _) = _
  by_cases h : circleSetoid C.flip C.glue x y.1 ∧ j y.1 ≤ y.2.1
  · simp only [if_pos h]
    rw [if_pos ⟨h.1, show j y.1 < y.2.1 + 2 by omega⟩]
    omega
  · simp only [if_neg h]
    rw [if_neg fun h' => h ⟨h'.1, h'.2.le⟩]

/-- Raised gaps are not between the pair. -/
theorem not_isMiddle_splitGap (hj : IsPairFamily P.count x j)
    (y : Place (partCount fun u => ¬ P.IsPairPoint x j u)) :
    ¬ P.IsMiddle x j (splitGap hj y) := by
  classical
  rintro ⟨hd, hv⟩
  rw [val_splitGap] at hv
  have he : circleSetoid C.flip C.glue x y.1 := by
    rcases hd with e | e <;> change y.1 = _ at e <;> rw [e]
    exact circleSetoid_boundaryMate x
  change _ = j y.1 + 1 at hv
  split_ifs at hv with h
  · omega
  · exact h ⟨he, by omega⟩

/-- Two gaps with one gap without the pair are equal or on its two sides. -/
theorem eq_or_of_mergeGap_eq (hj : IsPairFamily P.count x j) (hx : C.kind x = .lake)
    {z w : Place P.count} (hz : C.kind z.1 = .lake) (hzm : ¬ P.IsMiddle x j z)
    (hwm : ¬ P.IsMiddle x j w) (h : mergeGap hj z = mergeGap hj w) :
    z = w ∨ circleSetoid C.flip C.glue x z.1 ∧
      (z.2.1 = j z.1 ∧ w.2.1 = j z.1 + 2 ∨ z.2.1 = j z.1 + 2 ∧ w.2.1 = j z.1) := by
  classical
  obtain ⟨d, k⟩ := z
  obtain ⟨d', k'⟩ := w
  obtain rfl : d = d' := congrArg Sigma.fst h
  have hv := congrArg (fun u : Place (partCount fun u => ¬ P.IsPairPoint x j u) => u.2.1) h
  simp only [val_mergeGap] at hv
  by_cases he : circleSetoid C.flip C.glue x d
  · have hd := eq_or_eq_mate_of_edge hx hz he
    have hk : k.1 ≠ j d + 1 := fun e => hzm ⟨hd, e⟩
    have hk' : k'.1 ≠ j d + 1 := fun e => hwm ⟨hd, e⟩
    simp only [he, true_and] at hv ⊢
    by_cases e : k.1 = k'.1
    · exact Or.inl (Place.ext_val rfl e)
    · right
      split_ifs at hv <;> omega
  · simp only [he, false_and, if_false] at hv
    exact Or.inl (Place.ext_val rfl hv)

/-- The gap before a lowest point stays. -/
theorem mergeGap_zero (hj : IsPairFamily P.count x j) (d : Fin C.size) :
    mergeGap hj (⟨d, 0⟩ : Place P.count) =
      (⟨d, 0⟩ : Place (partCount fun u => ¬ P.IsPairPoint x j u)) := by
  refine Place.ext_val rfl ?_
  rw [val_mergeGap]
  simp

/-- The gap after a highest point stays one. -/
theorem mergeGap_last (hj : IsPairFamily P.count x j) (d : Fin C.size) :
    mergeGap hj (⟨d, Fin.last _⟩ : Place P.count) =
      (⟨d, Fin.last _⟩ : Place (partCount fun u => ¬ P.IsPairPoint x j u)) := by
  classical
  refine Place.ext_val rfl ?_
  rw [val_mergeGap]
  show _ = partCount (fun u => ¬ P.IsPairPoint x j u) d
  have hc := partCount_not_pair hj d
  simp only [Fin.val_last]
  by_cases he : circleSetoid C.flip C.glue x d
  · have := hj.lt d he
    simp only [he, true_and, if_true] at hc ⊢
    split_ifs <;> omega
  · simp only [he, false_and, if_false] at hc ⊢
    omega

/-- The gaps on both sides of a pair become one. -/
theorem mergeGap_gapBefore_pairLow (hj : IsPairFamily P.count x j) {e : Fin C.size}
    (he : circleSetoid C.flip C.glue x e) :
    mergeGap hj (P.gapBefore (pairLow hj he)) = mergeGap hj (pairHigh hj he).place := by
  classical
  refine Place.ext_val rfl ?_
  rw [val_mergeGap, val_mergeGap]
  show (if circleSetoid C.flip C.glue x e ∧ j e < j e then _ else j e) =
    if circleSetoid C.flip C.glue x e ∧ j e < j e + 2 then j e + 2 - 2 else _
  rw [if_neg (by omega), if_pos ⟨he, by omega⟩]
  omega

/-- The gap below a pair is not between it. -/
theorem not_isMiddle_gapBefore_pairLow (hj : IsPairFamily P.count x j) {e : Fin C.size}
    (he : circleSetoid C.flip C.glue x e) : ¬ P.IsMiddle x j (P.gapBefore (pairLow hj he)) :=
  fun h => by
    have := h.2
    change j e = j e + 1 at this
    omega

/-- The gap above a pair is not between it. -/
theorem not_isMiddle_place_pairHigh (hj : IsPairFamily P.count x j) {e : Fin C.size}
    (he : circleSetoid C.flip C.glue x e) : ¬ P.IsMiddle x j (pairHigh hj he).place :=
  fun h => by
    have := h.2
    change j e + 1 + 1 = j e + 1 at this
    omega

/-- A lowest gap is not between a pair. -/
theorem not_isMiddle_zero (d : Fin C.size) : ¬ P.IsMiddle x j ⟨d, 0⟩ := fun h => by
  have := h.2
  simp at this

/-- Raised gaps are not below a pair. -/
theorem splitGap_ne_low (hj : IsPairFamily P.count x j)
    (y : Place (partCount fun u => ¬ P.IsPairPoint x j u)) :
    ¬ (circleSetoid C.flip C.glue x (splitGap hj y).1 ∧
      (splitGap hj y).2.1 = j (splitGap hj y).1) := fun h => by
  classical
  obtain ⟨he, hv⟩ := h
  rw [val_splitGap] at hv
  change circleSetoid C.flip C.glue x y.1 at he
  change _ = j y.1 at hv
  simp only [he, true_and] at hv
  split_ifs at hv <;> omega

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
