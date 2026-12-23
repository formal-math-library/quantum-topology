import Canon.Other.Proofs.Knot.Diagram.Drawing
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Runs
import Canon.Other.Proofs.Lemmas.Knot.ProjectionComponents

/-!
# A drawing as a piece of the picture

The code of a drawn link diagram is the piece of the link in a disc that contains the whole
picture, with a hole at each crossing: a slot is the end of a strand at the crossing, and a free
circle is its component.

## Main results

* `LinkDiagram.Drawing.isTangleIn_ofLinkDiagram`
-/

noncomputable section

open Set Function

namespace Canon

/-- The picture of a link lies in some round disc. -/
lemma Link.exists_openRoundDisc_shadow (L : Link) :
    ∃ r : ℝ, 0 < r ∧ ∀ i s, L.shadow i s ∈ openRoundDisc (0, 0) r := by
  have hK : IsCompact (⋃ i, L.shadow i '' Icc 0 1) :=
    isCompact_iUnion fun i => isCompact_Icc.image (L.contDiff_shadow_infty i).continuous
  obtain ⟨M, hM, hbound⟩ := hK.isBounded.exists_pos_norm_le
  refine ⟨2 * M + 1, by linarith, fun i s => ?_⟩
  have hmem : L.shadow i s ∈ ⋃ i, L.shadow i '' Icc 0 1 := by
    refine mem_iUnion.2 ⟨i, Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩
    rw [Int.fract, sub_eq_add_neg, ← Int.cast_neg, L.shadow_add_int]
  have h := hbound _ hmem
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at h
  show ((L.shadow i s).1 - 0) ^ 2 + ((L.shadow i s).2 - 0) ^ 2 < (2 * M + 1) ^ 2
  nlinarith [sq_abs (L.shadow i s).1, sq_abs (L.shadow i s).2,
    pow_le_pow_left₀ (abs_nonneg _) h.1 2, pow_le_pow_left₀ (abs_nonneg _) h.2 2]

namespace LinkDiagram.Drawing

variable {D : LinkDiagram} {L : Link} (V : D.Drawing L)

/-- The end of a strand at a slot. -/
def slotEnd (x : Fin D.numCrossings) (s : Fin 4) : PictureEnd :=
  (L.curve (V.strand (x, isUpper (x, s))).1 (V.strand (x, isUpper (x, s))).2,
    D.isOutgoing (x, s))

/-- The points of a free circle. -/
def circleSet (a : Fin D.numFreeCircles) : Set (EuclideanSpace ℝ (Fin 3)) :=
  range (L.curve (V.freeCircle a).1)

/-- Distinct free circles have distinct sets of points. -/
theorem circleSet_injective : Injective V.circleSet := fun a b h => by
  obtain ⟨s, hs⟩ := h.subset ⟨0, rfl⟩
  exact V.freeCircle.injective (Subtype.ext (L.eq_imp _ _ _ _ hs).1.symm)

lemma strand_mem (y : Fin D.numCrossings × Bool) : (V.strand y).2 ∈ Ico (0 : ℝ) 1 :=
  ((V.mem_range _).1 ⟨y, rfl⟩).1

lemma shadow_strand (x : Fin D.numCrossings) (b : Bool) :
    L.shadow (V.strand (x, b)).1 (V.strand (x, b)).2 = V.crossingPoint x := by
  cases b
  · exact (V.meets x).symm
  · rfl

/-- A parameter over a crossing is that of one of its two strands. -/
lemma exists_strand_of_shadow_eq {i : Fin L.numComponents} {s : ℝ} {x : Fin D.numCrossings}
    (h : L.shadow i s = V.crossingPoint x) :
    ∃ b, (V.strand (x, b)).1 = i ∧ ∃ n : ℤ, s = (V.strand (x, b)).2 + n := by
  have hf : Int.fract s ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩
  have hsh : L.shadow i (Int.fract s) = V.crossingPoint x := by
    rw [← h, Int.fract, sub_eq_add_neg, ← Int.cast_neg, L.shadow_add_int]
  have hs : s = Int.fract s + (⌊s⌋ : ℤ) := (Int.fract_add_floor s).symm
  rcases V.generic.double (i, Int.fract s) (V.strand (x, true)) (V.strand (x, false)) hf
      (V.strand_mem _) (V.strand_mem _) (hsh.trans (V.shadow_strand x true).symm)
      (hsh.trans (V.shadow_strand x false).symm) with e | e | e
  · exact ⟨true, by rw [← e], ⌊s⌋, by rw [← e]; exact hs⟩
  · exact ⟨false, by rw [← e], ⌊s⌋, by rw [← e]; exact hs⟩
  · simpa using V.injective e

lemma crossingPoint_injective : Injective V.crossingPoint := by
  intro x y h
  obtain ⟨b, h₁, n, hn⟩ := V.exists_strand_of_shadow_eq (i := (V.strand (x, true)).1)
    (s := (V.strand (x, true)).2) h
  have hx := V.strand_mem (x, true)
  have hy := V.strand_mem (y, b)
  have hlo : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith [hx.1, hy.2]
  have hhi : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hx.2, hy.1]
  rw [Int.cast_lt] at hlo hhi
  obtain rfl : n = 0 := by omega
  exact (congrArg Prod.fst (V.injective (Prod.ext h₁ (by simpa using hn.symm)))).symm

/-- The slots at a crossing are numbered ends there. -/
theorem isSlotList_slotEnd (x : Fin D.numCrossings) :
    L.IsSlotList (V.crossingPoint x) (V.slotEnd x) := by
  refine ⟨rfl, V.strand (x, true), V.strand (x, false), D.isPositive x,
    V.shadow_strand x true, V.shadow_strand x false, V.higher x,
    V.generic.transverse _ _ (V.strand_mem _) (V.strand_mem _)
      (V.injective.ne (by simp)) (V.meets x),
    V.positive x, fun i s hs => ?_, fun j => ?_⟩
  · obtain ⟨b, hb, n, hn⟩ := V.exists_strand_of_shadow_eq hs
    subst hb
    rw [hn, L.curve_add_int]
    cases b <;> simp
  · fin_cases j <;> simp [slotEnd, isUpper, LinkDiagram.isOutgoing]

/-- The code of a drawn diagram is the tangle of the link over a disc that contains the
picture. -/
theorem isTangleIn_ofLinkDiagram {c : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (hdisc : ∀ i s, L.shadow i s ∈ openRoundDisc c r) :
    L.IsTangleIn c r (VirtualTangleDiagram.ofLinkDiagram D) V.crossingPoint V.slotEnd
      (fun o => o.elim0) V.circleSet := by
  have hint : ∀ i s, L.shadow i s ∈
      (show PictureRegion D.numCrossings from ⟨c, r, fun x => .crossing (V.crossingPoint
          x)⟩).interior ↔
        ∀ x, L.shadow i s ≠ V.crossingPoint x := fun i s => by
    simp [PictureRegion.interior, PictureHole.carrier, hdisc, eq_comm]
  have hedge_eq : ∀ (x : Fin D.numCrossings) (s : Fin 4),
      (ArcCode.crossingPointEquiv D.numCrossings 0).symm
        ((VirtualTangleDiagram.ofLinkDiagram D).edge
          (ArcCode.crossingPointEquiv D.numCrossings 0 (Sum.inl ⟨x, s⟩))) =
        Sum.inl ⟨(D.edge (x, s)).1, (D.edge (x, s)).2⟩ := fun _ _ => rfl
  refine ⟨⟨⟨hr, fun i c' r' h => (PictureHole.noConfusion h),
      fun x P hP => by
        obtain rfl : P = V.crossingPoint x := hP
        exact hdisc _ _,
      fun x y hxy => Set.disjoint_singleton.2 (V.crossingPoint_injective.ne hxy)⟩,
    fun x => V.isSlotList_slotEnd x,
    ⟨fun o => o.elim0, fun i s hs => absurd hs (hdisc i s).ne, fun o => o.elim0,
      fun o => o.elim0, fun o => o.elim0, fun o => o.elim0⟩,
    fun i j s t hs hst => ?_, fun x => ?_, fun x => ?_, fun x hx => ?_, fun a b hab => ?_, ?_⟩,
    fun x => ?_, fun o => o.elim0⟩
  · have hs := (hint i s).1 hs
    by_contra hne
    have hp : L.IsDoublePoint (i, Int.fract s) := L.isDoublePoint_of_eq (q := (j, t)) (by
      rw [Int.fract, sub_eq_add_neg, ← Int.cast_neg, L.shadow_add_int, hst]) fun ⟨hij, n, hn⟩ =>
      hne (by
        obtain rfl : j = i := hij
        rw [show s = t + ((n + ⌊s⌋ : ℤ) : ℝ) by
          push_cast; linarith [Int.fract_add_floor s], L.curve_add_int])
    obtain ⟨⟨x, b⟩, hx⟩ := (V.mem_range _).2 ⟨⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, hp⟩
    refine hs x ?_
    have := V.shadow_strand x b
    rwa [hx, Int.fract, sub_eq_add_neg, ← Int.cast_neg, L.shadow_add_int] at this
  · refine (ArcCode.crossingPointEquiv _ 0).symm_apply_eq.2 ?_
    rw [Equiv.apply_symm_apply, (VirtualTangleDiagram.ofLinkDiagram D).edge_edge]
  · rcases x with ⟨x, s⟩ | o
    · refine (congrArg (fun z => (setsOff (fun x => V.slotEnd x) (fun o => o.elim0) z).2)
        (hedge_eq x s)).trans ?_
      exact D.isOutgoing_edge (x, s)
    · exact o.elim0
  · rcases x with ⟨x, s⟩ | o
    swap
    · exact o.elim0
    have he := eq_outSlot_of_isOutgoing (x := (x, s)) hx
    obtain ⟨x', b', hedge, hcomp, δ, hδ, -, ⟨n, hn⟩, hgap⟩ := V.next x (isUpper (x, s))
    rw [← he] at hedge
    set p := V.strand (x, isUpper (x, s))
    refine ⟨p.1, p.2, δ, hδ, rfl, ?_, ?_, ?_, fun u hu => (hint _ _).2 fun y hy => ?_⟩
    · refine Eq.trans ?_ (congrArg
        (fun z => (setsOff (fun x => V.slotEnd x) (fun o => o.elim0) z).1) (hedge_eq x s)).symm
      show L.curve p.1 (p.2 + δ) = (V.slotEnd (D.edge (x, s)).1 (D.edge (x, s)).2).1
      rw [hedge]
      simp only [slotEnd, isUpper_inSlot]
      rw [hn, L.curve_add_int, hcomp]
    · exact fun h => (hint _ _).1 h x (V.shadow_strand x _)
    · refine fun h => (hint _ _).1 h x' ?_
      rw [hn, L.shadow_add_int, ← hcomp]
      exact V.shadow_strand x' b'
    · obtain ⟨b, hb, m, hm⟩ := V.exists_strand_of_shadow_eq hy
      refine hgap u hu ?_
      rw [hm, ← hb]
      exact (L.isDoublePoint_iff_of_eq_add_int _ _ m).2 ((V.mem_range _).1 ⟨(y, b), rfl⟩).2
  · refine V.freeCircle.injective (Subtype.ext ?_)
    obtain ⟨t, ht⟩ : L.curve (V.freeCircle a).1 0 ∈ range (L.curve (V.freeCircle b).1) :=
      (show range (L.curve (V.freeCircle a).1) = range (L.curve (V.freeCircle b).1) from hab) ▸
        mem_range_self (0 : ℝ)
    exact (L.eq_imp _ _ _ _ ht).1.symm
  · ext X
    refine ⟨?_, ?_⟩
    · rintro ⟨a, rfl⟩
      refine ⟨(V.freeCircle a).1, rfl, fun s => (hint _ _).2 fun x hx => ?_⟩
      obtain ⟨b, hb, -⟩ := V.exists_strand_of_shadow_eq hx
      exact (V.freeCircle a).2 _ hb
    · rintro ⟨i, rfl, hi⟩
      have hfree : ∀ y, (V.strand y).1 ≠ i := fun y hy =>
        (hint _ _).1 (hi (V.strand y).2) y.1 (by rw [← hy]; exact V.shadow_strand y.1 y.2)
      exact ⟨V.freeCircle.symm ⟨i, hfree⟩, by simp [circleSet]⟩
  · simp [slotEnd, VirtualTangleDiagram.ofLinkDiagram, LinkDiagram.isOutgoing]

end LinkDiagram.Drawing

end Canon
