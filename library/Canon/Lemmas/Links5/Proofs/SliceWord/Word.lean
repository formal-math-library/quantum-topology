import Canon.Lemmas.Links5.Proofs.SliceWord.Coupon
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.GeneralPosition

/-!
# The word of a layout is read off its drawing

The word `Canon.Skein.RibbonLevel.Layout.word` of a polygonal ribbon graph is computed from its
vertices and coupons. The word `Published5.IsSliceWord` of a ribbon graph is read off its drawing.
The two words are isotopic.

## Main statements

* `Links5.SliceWord.wordIsotopic_of_isSliceWord`
-/

noncomputable section

open CategoryTheory Set

namespace Links5.SliceWord

universe u v

open Canon Canon.Skein.RibbonLevel Published5 SlicedTangle Autonomous.WordCat
open RibbonGraphB (unitSquare)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {S : Shape V (CouponColour V)} {L : Layout S}
  {κ : Fin S.numCoupons → unitSquare → ℝ × ℝ × ℝ} {ε : ℝ} {C : Chart V}
  {strand : Fin S.numSegments → Fin C.size}

section Chart

variable (hL : L.IsAdmissible) (hs : L.HasSlopes) (hC : IsStrandChart L C strand)
  (hκ : IsThickening L κ ε)
include hL hs hC hκ

/-- A slice of the drawing is a slice of the chart. -/
theorem isSlice_of_sliceWith {p s c d r q : ℝ} {σ : Slab (ribbonSig V)}
    {A N B M M' : List (LevelStrand V)} {K : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow V)}
    (h : SliceWith (figure L κ ε) s c d r σ A N B K) (hM : SliceEnds N K s c d r σ.gen M M')
    (hp : p ≤ s) (hcalm : IsCalm L C p s) (hq : q ∈ Ioc d r) :
    C.IsSlice L.coupon S.label (slice σ) p q := by
  have hφ := exists_track_of_sliceWith h hM hL hs hC hκ
  refine ⟨strands C A, strands C B, ?_, ?_, fun i hi => ?_, fun t ht => ?_, ?_⟩
  · rw [map_strands fun a ha => hφ a (by simp [ha]), h.left.1]
    rfl
  · rw [map_strands fun a ha => hφ a (by simp [ha]), h.right.1]
    rfl
  · rw [← strands_append] at hi
    obtain ⟨a, ha, hi⟩ := mem_strands.1 hi
    have hT := tracks_of_track hi
    have hend : a.lo = s ∧ a.hi = r := (List.mem_append.1 ha).elim (h.left.2.1 a) (h.right.2.1 a)
    exact ⟨(lo_le_of_mem h hM hp hcalm (by simp at ha ⊢; tauto) hend.1 hi).1,
      hq.2.trans (hend.2.ge.trans hT.le_hi)⟩
  · have := isOrdered_append h hM hC hp hcalm ⟨ht.1, ht.2.trans hq.2⟩ (D := []) (by simp) .nil
    rwa [List.append_nil, strands_append] at this
  · have hg := h.piece
    change C.IsGenerator L.coupon S.label p q _ _ (letter σ.gen)
    generalize σ.gen = g at hg ⊢
    rcases g with g | a | a
    · cases g using RibbonBox.cases with
      | crossing front a b => exact isGenerator_crossing h hM hL hs hC hκ hp hcalm hq hg
      | coupon X Y f => exact isGenerator_coupon h hM hL hs hC hκ hp hcalm hq hg
    · exact isGenerator_cup h hM hL hs hC hκ hp hcalm hq hg
    · exact isGenerator_cap h hM hL hs hC hκ hp hcalm hq hg

/-- A stack of slices of the drawing is a word of the chart. -/
theorem isWord_of_isSliceStack {s t : ℝ} {X Y : List (ribbonSig V).Label}
    {w : List (Slab (ribbonSig V))} (h : IsSliceStack (figure L κ ε) s t X w Y) :
    ∀ {p}, p ≤ s → p < t → IsCalm L C p s →
      (s = t → ∃ l, IsRow C s l ∧ l.map C.strandEnd = X.map ULift.down) →
      C.IsWord L.coupon S.label (w.map slice) (X.map ULift.down) p t := by
  induction h with
  | nil t X =>
    intro p hp hpt hcalm hrow
    obtain ⟨l, hl, hX⟩ := hrow rfl
    have hspan : ∀ i ∈ l, C.lo i ≤ p ∧ t ≤ C.hi i := fun i hi =>
      hcalm.through i ((hl.mem_iff i).1 hi).1 (hp.trans ((hl.mem_iff i).1 hi).2)
    exact ⟨hcalm.noCoupon, l, hX, ⟨nodup_of_isOrdered hl.ordered, fun i h₁ h₂ =>
      (hl.mem_iff i).2 ⟨h₁, (hcalm.through i h₁ h₂).2⟩⟩, hspan,
      hcalm.isOrdered hC.isGraphs hspan hl.ordered⟩
  | @strands s r t M X Y w hsr hM hF _ ih =>
    intro p hp hpt hcalm _
    obtain ⟨h₁, h₂, h₃⟩ := isCalm_of_drawsRow hL hs hC hκ hsr ⟨by rwa [hM.1], hF⟩
    exact ih (hp.trans hsr.le) hpt (hcalm.trans h₁ hC.lo_lt_hi) fun _ =>
      ⟨_, h₃ r (right_mem_Icc.2 hsr.le), by rw [map_strands h₂, hM.1]⟩
  | @slice s r t σ w Y hσ hw ih =>
    intro p hp hpt hcalm _
    obtain ⟨c, d, A, N, B, K, h⟩ := hσ.exists_sliceWith
    obtain ⟨M, M', hM, -⟩ := h.exists_ends
    obtain ⟨q, hdq, hqr⟩ := exists_between h.top_lt
    obtain ⟨h₁, h₂, h₃⟩ := isCalm_of_drawsRow hL hs hC hκ hqr (h.above hM hdq le_rfl)
    refine ⟨q, ⟨hp.trans_lt (h.lt_low.trans_le (hM.le.trans hdq.le)), hqr.trans_le hw.le⟩,
      isSlice_of_sliceWith hL hs hC hκ h hM hp hcalm ⟨hdq, hqr.le⟩, ?_⟩
    rw [tgt_slice]
    exact ih hqr.le (hqr.trans_le hw.le) h₁ fun _ =>
      ⟨_, h₃ r (right_mem_Icc.2 hqr.le), by rw [map_strands h₂, h.map_above hM]⟩

omit hκ in
/-- No strand begins at a vertex that is passed. -/
theorem lo_ne_height (hreg : L.IsRegular) {a : S.EventNode} {x : TangleEnd V}
    (hg : (L.eventAt a).event = .pass x) (i : Fin C.size) : C.lo i ≠ L.height a := fun h => by
  obtain ⟨⟨n, hn, hn'⟩, -⟩ := hC.exists_nodes hs i
  obtain rfl : Shape.eventNode a = n := by
    obtain ⟨b, rfl⟩ | ⟨b, rfl⟩ := S.exists_eventNode_or_end n
    · rw [h, ← L.height_eq] at hn
      rw [hreg hn]
    · have := hL.height_mem a
      rw [← h, ← hn] at this
      rcases b with b | b <;> simp [Layout.pos] at this
  have hlt : 0 < (L.eventAt a).event.src.length := by rw [hg]; exact Nat.one_pos
  have hk := (hL.mem_below_iff (fun k _ _ => hs k) _).1 ⟨⟨0, hlt⟩, rfl⟩
  set k := (L.eventAt a).below ⟨0, hlt⟩
  have hlow := L.pos_lowNode_lt_highNode (hs k)
  have hreach : L.Reaches k (L.pos (L.highNode k) 1) := (L.reaches_iff (hs k)).2 ⟨hlow.le, le_rfl⟩
  have hp := hC.place k _ hreach
  have hlo := hC.lo_le k
  rw [Layout.highNode, point_node hs, ← Layout.highNode] at hp
  rw [hk, hn] at hp hreach hlow
  rcases hC.apart (hC.mem_strand hreach) (left_mem_Icc.2 (hC.lo_lt_hi i).le)
    (hp.symm.trans hn') with e | e | e | ⟨c, hc⟩
  · rw [e] at hlo
    exact (hlo.trans_lt hlow).false
  · exact ((hlo.trans_lt hlow).trans_eq e.1).false
  · exact (hC.lo_lt_hi i).ne e.2
  · have := hL.pos_injective (hp.trans hc : L.pos (Shape.eventNode a) = L.pos (.inr (.inl c)))
    rcases a with v | b
    · cases this
    · cases hg

end Chart

/-- **The word of a layout is read off its drawing**: if the figure of the layout reads as the word
`w`, then the word of the layout is isotopic to `w`. The layout is regular and framed to the left,
and it is in general position: at the height of a vertex that is passed, the segments that pass this
height differ in `x` from one another and from the vertex. -/
theorem wordIsotopic_of_isSliceWord (hL : L.IsAdmissible) (hreg : L.IsRegular)
    (hD : L.IsFramedLeft) (hgp : ∀ a x, (L.eventAt a).event = .pass x →
      Function.Injective (fun k => (L.levelAt (L.height a) k).1.1) ∧
        ∀ k, (L.levelAt (L.height a) k).1.1 ≠ L.pos (Shape.eventNode a) 0)
    (hκ : IsThickening L κ ε) {X Y : List (ribbonSig V).Label} {w : List (Slab (ribbonSig V))}
    (h : IsSliceWord (figure L κ ε) (-1) 1 X w Y) :
    WordIsotopic (levelEnds S.bottom L.bottom) (levelEnds S.top L.top) L.word (w.map slice) := by
  have hs := hL.hasSlopes hreg
  obtain ⟨C, strand, hC⟩ := exists_isStrandChart hs hL
  refine hC.toIsRead.wordIsotopic_word hL hs hD hreg hC.lo_lt_hi hC.isGraphs (fun a x hx =>
    hC.toIsRead.isApart_height hL hs hreg hx (lo_ne_height hL hs hC hreg hx) (hgp a x hx).1
      (hgp a x hx).2) (isWord_of_isSliceStack hL hs hC hκ h.isSliceStack le_rfl (by norm_num)
    ⟨fun i h₁ h₂ => ⟨h₁, h₂⟩, fun y hy => (hy.1.not_gt hy.2).elim, fun c hc => ?_⟩ (by norm_num))
  exact (hL.coupon_mem c).1.not_ge hc.2

end Links5.SliceWord
