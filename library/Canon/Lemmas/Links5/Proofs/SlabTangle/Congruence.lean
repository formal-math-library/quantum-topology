/-
Congruence of tangles in the slab and `C_k`-equivalence of their string links.
-/
import Canon.Lemmas.Links5.Proofs.SlabTangle.BoxMoves

/-!
# Congruence of tangles and `C_k`-equivalence

Tangles in the slab are congruent modulo a weight when braids of trees of at least this weight
join them. String links are `C_k`-equivalent when braids of trees with `k + 1` leaves do. String
links that are `C_k`-equivalent are those of tangles that are congruent modulo the weight `2 * k`.
If there are no fixed lines then the converse holds as well.

## Main results

- `Links5.isCongruent_of_isCkEquivalent`: tangles with `C_k`-equivalent string links are congruent
  modulo `2 * k`;
- `Links5.isCongruent_iff_isCkEquivalent`: without fixed lines the two relations agree.
-/

open Set
open Canon (SlabTangle BraidWord)
open Canon.SlabTangle (IsCongruent IsBoxMove)
open Clasper (fromEnd)
open Clasper.Link (arc_end_eq_of_isIsotopic isIsotopic_toProperLink_ofProperLink)
open scoped Manifold ContDiff

noncomputable section

namespace Links5

variable {n h k : ℕ}

/-- **Tangles with ambient isotopic string links are isotopic.** -/
theorem equivalent_tangleLink_iff {X Y : SlabTangle n h} :
    (tangleLink X).Equivalent (tangleLink Y) ↔ X.IsIsotopic Y := by
  rw [← isotopic_verticalEquiv_iff, isotopic_iff_equivalent, ← equivalent_spaceLink_iff]
  rfl

/-- The ends of the link of a tangle. -/
theorem arc_end_tangleLink (X : SlabTangle n h) (i : Fin n) (b : Bool) :
    (tangleLink X).toProperLink.arc i (fromEnd b 0) =
      ((feet n h i : planeOffLines n h), if b then 1 else 0) := by
  cases b <;> simp [fromEnd, (tangleLink X).arc_zero, (tangleLink X).arc_one]

/-- **Tangles whose string links differ by braids of trees are congruent.** -/
theorem isCongruent_of_isCkEquivalent (hk : 1 ≤ k) {X Y : SlabTangle n h}
    (hXY : (tangleLink X).toProperLink.IsCkEquivalent
      (spaceOrientation (planeOrientation n h)).toOther k (tangleLink Y).toProperLink) :
    IsCongruent (2 * k) X Y := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hk
  -- tangles read in isotopic links are isotopic
  have hiso : ∀ {X Y : SlabTangle n h} {A},
      Canon.ProperLink.IsIsotopic A (tangleLink X).toProperLink →
      Canon.ProperLink.IsIsotopic A (tangleLink Y).toProperLink →
        IsCongruent (2 * (N + 1)) X Y := fun h h' =>
    (equivalent_tangleLink_iff.1 (.of_isIsotopic (.trans _ _ _ (.symm _ _ h) h'))).isCongruent _
  -- a braid of a tree that is put into a ball
  have hbox : ∀ {w : BraidWord (N + 2)} {g g'}, BraidWord.IsTreeWord N w →
      Canon.ProperLink.ReplacesBraid (spaceOrientation (planeOrientation n h)).toOther w g g' →
      ∀ {X Y : SlabTangle n h}, g.IsIsotopic (tangleLink X).toProperLink →
        g'.IsIsotopic (tangleLink Y).toProperLink → IsCongruent (2 * (N + 1)) X Y := by
    intro w g g' hw hr X Y hX hY
    obtain ⟨Y', X', hm, hg', hg⟩ := exists_isBoxMove hw hr fun i b =>
      (arc_end_eq_of_isIsotopic hY i b).trans (arc_end_tangleLink Y i b)
    exact .trans _ _ _ (hiso hX hg) (.trans _ _ _ (.symm _ _ (.rel _ _ (.inl hm))) (hiso hg' hY))
  have key : ∀ A B, Canon.ProperLink.IsCkEquivalent
      (spaceOrientation (planeOrientation n h)).toOther (N + 1) A B →
      (∀ i b, A.arc i (fromEnd b 0) = B.arc i (fromEnd b 0)) ∧
      ∀ X Y : SlabTangle n h, A.IsIsotopic (tangleLink X).toProperLink →
        B.IsIsotopic (tangleLink Y).toProperLink → IsCongruent (2 * (N + 1)) X Y := by
    intro A B h
    induction h with
    | refl => exact ⟨fun _ _ => rfl, fun X Y => hiso⟩
    | symm _ _ _ ih =>
      exact ⟨fun i b => (ih.1 i b).symm, fun X Y hX hY => .symm _ _ (ih.2 Y X hY hX)⟩
    | trans A B C _ _ ih ih' =>
      refine ⟨fun i b => (ih.1 i b).trans (ih'.1 i b), fun X Y hX hY => ?_⟩
      have hB : ∀ i b, B.arc i (fromEnd b 0) =
          ((feet n h i : planeOffLines n h), if b then 1 else 0) := fun i b =>
        (ih.1 i b).symm.trans ((arc_end_eq_of_isIsotopic hX i b).trans (arc_end_tangleLink X i b))
      obtain ⟨Z, hZ⟩ := exists_equivalent_tangleLink ((tangleLink X).ofProperLink B hB)
      have hBZ : B.IsIsotopic (tangleLink Z).toProperLink :=
        .trans _ _ _ (.symm _ _ (isIsotopic_toProperLink_ofProperLink _ B hB))
          hZ.isIsotopic_toProperLink
      exact .trans _ _ _ (ih.2 X Z hX hBZ) (ih'.2 Z Y hBZ hY)
    | rel A B h =>
      rcases h with ⟨g, g', hg, hg', w, hw, hr⟩ | h
      · have hgg : ∀ i b, g.arc i (fromEnd b 0) = g'.arc i (fromEnd b 0) := fun i b =>
          hr.elim (fun hr => arc_end_eq_of_replacesBraid hr i b)
            fun hr => (arc_end_eq_of_replacesBraid hr i b).symm
        refine ⟨fun i b => (arc_end_eq_of_isIsotopic hg i b).trans ((hgg i b).trans
          (arc_end_eq_of_isIsotopic hg' i b)), fun X Y hX hY => ?_⟩
        have hX' := Relation.EqvGen.trans _ _ _ (.symm _ _ hg) hX
        have hY' := Relation.EqvGen.trans _ _ _ hg' hY
        rcases hr with hr | hr
        · exact hbox hw hr hX' hY'
        · exact .symm _ _ (hbox hw hr hY' hX')
      · exact ⟨arc_end_eq_of_isIsotopic h, fun X Y hX hY => hiso hX (.trans _ _ _ h hY)⟩
  exact (key _ _ hXY).2 X Y (.refl _) (.refl _)

section NoLines

/-- **The middle half of the thickened plane is the slab of a chart**, which the trivial string link
crosses in straight segments. -/
theorem exists_isSlabChart_straight (n : ℕ) : ∃ e : Space → planeOffLines n 0 × unitInterval,
    (∀ p : Space, p 2 ∈ Icc (0 : ℝ) 1 →
      e p = slabPoint n 0 (spacePoint !₂[p 0, p 1] (1 / 4 + p 2 / 2))) ∧
    Canon.IsSlabChart (spaceOrientation (planeOrientation n 0)).toOther n e
      (tangleLink (SlabTangle.straight n 0)).toProperLink := by
  obtain ⟨f, hf, hf', hfI, hfid⟩ := Canon.YGraphModel.exists_lineSqueeze (1 / 2)
    (b := 1 / 4) (B := 1 / 2) (by norm_num) (by norm_num)
  set m : Space → Space := fun p => spacePoint !₂[p 0, p 1] (f (1 / 4 + p 2 / 2)) with hm
  have hmd : ∀ p, m p ∈ Canon.slabDomain n 0 := fun p => by
    have := hfI (1 / 4 + p 2 / 2)
    refine ⟨⟨?_, ?_⟩, fun ⟨j, _⟩ => j.elim0⟩
    · show 0 < f _
      linarith [this.1]
    · show f _ < 1
      linarith [this.2]
  have hpos : Canon.Clasper.IsPositiveEmbeddingOn (Canon.standardOrientation 3) univ m := by
    have h := Canon.SplitModel.isPositiveEmbeddingOn_triangular (f := id) (g := id)
      (k := fun t => f (1 / 4 + t / 2)) (u := fun _ => 1) (w := fun _ => 1)
      (fun t => ⟨1, one_pos, hasDerivAt_id t⟩) (fun t => ⟨1, one_pos, hasDerivAt_id t⟩)
      (fun t => ?_) contDiff_id contDiff_id (by fun_prop) contDiff_const contDiff_const
      (fun _ => one_pos) fun _ => one_pos
    · convert h using 2
      ext i
      fin_cases i <;> simp [hm]
    · obtain ⟨d, hd, h⟩ := hf' (1 / 4 + t / 2)
      exact ⟨d * (1 / 2), by positivity, h.comp t (((hasDerivAt_id t).div_const 2).const_add _)⟩
  have he := (slabMap n 0).isOpenPush.isPositiveEmbeddingOn_comp isOpen_univ hpos fun p _ => hmd p
  obtain ⟨h1, h2, h3, h4⟩ := he
  refine ⟨slabPoint n 0 ∘ m, fun p hp => ?_, ⟨h1.comp (Homeomorph.Set.univ _).symm.isOpenEmbedding,
    contMDiffOn_univ.1 h2, h3, fun p => h4 p (mem_univ p)⟩, ?_⟩
  · show slabPoint n 0 (spacePoint _ (f _)) = _
    rw [hfid _ (abs_le.2 ⟨by linarith [hp.1], by linarith [hp.2]⟩)]
  have hmem : ∀ p (A : Set Space), (slabPoint n 0 ∘ m) p ∈ {q : planeOffLines n 0 × unitInterval |
      spacePoint q.1 q.2 ∈ A} ↔ m p ∈ A := fun p A => by
    rw [mem_ofPred_eq, Function.comp_apply,
      spacePoint_slabPoint (hmd p).2 (Ioo_subset_Icc_self (hmd p).1)]
  rw [Clasper.Link.image_toProperLink, carrier_tangleLink]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨hq, p, hp, rfl⟩
    obtain ⟨i, t, -, hit⟩ := mem_iUnion.1 ((hmem p _).1 hq)
    refine ⟨p, mem_iUnion.2 ⟨i, p 2, hp, ?_⟩, rfl⟩
    have h0 := congrArg (fun v : Space => v 0) hit
    have h1 := congrArg (fun v : Space => v 1) hit
    rw [BraidWord.strand_nil]
    ext j
    fin_cases j
    · simpa [hm] using h0
    · simpa [hm] using h1
    · simp
  · rintro _ ⟨_, hp, rfl⟩
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hp
    refine ⟨?_, _, ?_, rfl⟩
    · refine (hmem _ _).2 (mem_iUnion.2
        ⟨i, f (1 / 4 + z / 2), Ioo_subset_Icc_self (hmd !₂[0, 0, z]).1, ?_⟩)
      simp [hm, BraidWord.strand_nil, SlabTangle.straight, spacePoint]
    · simpa [BraidWord.strand_two] using hz

/-- **A tangle read in the middle half of the trivial string link is its string link.** -/
theorem isIsotopic_linkOf_tangleLink {e : Space → planeOffLines n 0 × unitInterval}
    (he : ∀ p : Space, p 2 ∈ Icc (0 : ℝ) 1 →
      e p = slabPoint n 0 (spacePoint !₂[p 0, p 1] (1 / 4 + p 2 / 2)))
    (hch : Canon.IsSlabChart (spaceOrientation (planeOrientation n 0)).toOther n e
      (tangleLink (SlabTangle.straight n 0)).toProperLink) (X : SlabTangle n 0) :
    (hch.linkOf X).IsIsotopic (tangleLink X).toProperLink := by
  set Z := (verticalEquiv n 0).symm ((verticalEquiv n 0 X).rescale (1 / 4) (1 / 2) (by norm_num)
    (by norm_num) (by norm_num)) with hZ
  have hZX : (tangleLink Z).Equivalent (tangleLink X) := by
    rw [equivalent_tangleLink_iff, ← isotopic_verticalEquiv_iff, hZ, Equiv.apply_symm_apply]
    exact Clasper.VerticalStringLink.isotopic_rescale _ _ _ _
  refine .trans _ _ _ (Canon.ProperLink.isIsotopic_of_eqOn (fun j => j.elim0) fun i t ht => ?_)
    hZX.isIsotopic_toProperLink
  show Canon.IsSlabChart.place e X ((tangleLink (SlabTangle.straight n 0)).arc i
    (projIcc 0 1 zero_le_one t)) = (tangleLink Z).arc i (projIcc 0 1 zero_le_one t)
  rw [arc_tangleLink, arc_tangleLink, projIcc_of_mem _ ht]
  set s := (t - 1 / 4) / (1 / 2) with hs
  have hst : 1 / 4 + s / 2 = t := by rw [hs]; ring
  have hZt : Z.toFun i t =
      spacePoint !₂[X.toFun i s 0, X.toFun i s 1] (1 / 4 + X.toFun i s 2 / 2) := by
    rw [hZ, verticalEquiv_symm_toFun]
    refine congrArg₂ spacePoint rfl ?_
    rw [Clasper.VerticalStringLink.rescale_height, verticalEquiv_height]
    ring
  have hline : ∀ u : ℝ, (SlabTangle.straight n 0).toFun i u = BraidWord.strand [] i u := fun u => by
    rw [BraidWord.strand_nil]
    rfl
  have hstr : (SlabTangle.straight n 0).toFun i t = spacePoint
      !₂[(BraidWord.strand [] i s : Space) 0, (BraidWord.strand [] i s : Space) 1]
      (1 / 4 + (BraidWord.strand [] i s : Space) 2 / 2) := by
    rw [hline, BraidWord.strand_nil, BraidWord.strand_nil, ← hst]
    simp [spacePoint]
  by_cases hs' : s ∈ Icc (0 : ℝ) 1
  · have h2 := he (BraidWord.strand [] i s) (by simpa [BraidWord.strand_two] using hs')
    rw [hstr, ← h2, hch.place_strand X i hs', he _ (X.toFun_mem_slab i hs'), hZt]
  · rw [Canon.IsSlabChart.place_of_notMem, hZt, X.toFun_eq_strand_nil i fun h =>
      hs' (Ioo_subset_Icc_self h), hstr]
    rintro ⟨p, hp, hpt⟩
    rw [he p hp] at hpt
    have h2 : projIcc (0 : ℝ) 1 zero_le_one (1 / 4 + p 2 / 2) = projIcc 0 1 zero_le_one t :=
      congrArg Prod.snd hpt
    rw [projIcc_of_mem _ ht, projIcc_of_mem _ ⟨by linarith [hp.1], by linarith [hp.2]⟩] at h2
    have h3 : 1 / 4 + p 2 / 2 = t := congrArg Subtype.val h2
    exact hs' ((by linarith : p 2 = s) ▸ hp)

/-- **Congruence of tangles without fixed lines is `C_k`-equivalence of string links.** -/
theorem isCongruent_iff_isCkEquivalent (hk : 1 ≤ k) {X Y : SlabTangle n 0} :
    IsCongruent (2 * k) X Y ↔ (tangleLink X).toProperLink.IsCkEquivalent
      (spaceOrientation (planeOrientation n 0)).toOther k (tangleLink Y).toProperLink := by
  refine ⟨fun h => ?_, isCongruent_of_isCkEquivalent hk⟩
  obtain ⟨e, he, hch⟩ := exists_isSlabChart_straight n
  exact .trans _ _ _ (.rel _ _ (.inr (.symm _ _ (isIsotopic_linkOf_tangleLink he hch X))))
    (.trans _ _ _ (hch.isCkEquivalent_of_isCongruent le_rfl h)
      (.rel _ _ (.inr (isIsotopic_linkOf_tangleLink he hch Y))))

end NoLines

end Links5
