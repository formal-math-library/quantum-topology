import Canon.Lemmas.Links5.Proofs.SliceWord.Events
import Canon.Lemmas.Links5.Proofs.SliceWord.Pieces

/-!
# Slices where two segments cross

## Main statements

* `Links5.SliceWord.reads_of_pair`: a slab of the figure of a layout where two segments cross reads
  as a word.
-/

noncomputable section

open CategoryTheory Set

namespace Links5.SliceWord

universe u v

open Canon Canon.Skein.RibbonLevel Published5 Autonomous.WordCat
open RibbonGraphB (unitSquare)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {S : Shape V (CouponColour V)} {L : Layout S}
  {κ : Fin S.numCoupons → unitSquare → ℝ × ℝ × ℝ} {ε : ℝ} {C : Chart V}
  {strand : Fin S.numSegments → Fin C.size}

/-- Where two segments cross, a slab of the figure reads as a word. -/
theorem reads_of_pair (hL : L.IsAdmissible) (hreg : L.IsRegular) (hG : IsGeneral L)
    (hC : IsStrandChart L C strand) (hκ : IsThickening L κ ε)
    (hup : ∀ c, IsUprightSquare (κ c) (L.coupon c 1 - ε) (L.coupon c 1 + ε)) {s e t : ℝ}
    (hS : IsSlab C s e t) (hε : ∀ b, L.coupon b 1 ≠ e → ∀ y ∈ Icc s t, ε < |y - L.coupon b 1|)
    {k l : L.Crossing e} (hkl : k ≠ l) (hx : (L.levelAt e k).1.1 = (L.levelAt e l).1.1) :
    Reads L κ ε C s t := by
  have hs := hL.hasSlopes hreg
  wlog hm : L.dir l.1 0 / L.dir l.1 1 < L.dir k.1 0 / L.dir k.1 1 generalizing k l
  · exact this hkl.symm hx.symm (lt_of_le_of_ne (not_lt.1 hm) (hG.slopes e k l hkl hx))
  have hne : ∀ a, L.height a ≠ e := fun a ha => by
    subst ha
    exact hkl ((hG.event a).1 hx)
  have hk := L.reaches_of_crossing k
  have hl := L.reaches_of_crossing l
  have hi := hC.toIsRead.mem_strand hk
  have hj := hC.toIsRead.mem_strand hl
  have hxp : C.place (strand k.1) e 0 = C.place (strand l.1) e 0 := by
    rw [← hC.place _ _ hk, ← hC.place _ _ hl]
    exact hx
  have hN := isPiece_crossing hL hreg hG hC hkl hx
  have hkI := (L.crossing_iff (hs k.1)).1 k.2
  have hlI := (L.crossing_iff (hs l.1)).1 l.2
  have hend : ∀ i, C.lo i ≠ e ∧ C.hi i ≠ e := fun i => by
    have he : e ∈ Ioo (-1 : ℝ) 1 :=
      ⟨(hL.pos_mem_Icc _).1.trans_lt hkI.1, hkI.2.trans_le (hL.pos_mem_Icc _).2⟩
    constructor <;> intro h
    · obtain ⟨a, ha, -⟩ := exists_height_eq hC hs he (.inl h)
      exact hne a ha
    · obtain ⟨a, ha, -⟩ := exists_height_eq hC hs he (.inr h)
      exact hne a ha
  have hrun : ∀ i, e ∈ Icc (C.lo i) (C.hi i) → C.lo i ≤ s ∧ t ≤ C.hi i := fun i hi => by
    constructor <;> by_contra! h
    exacts [(hend i).1 (hS.lo i ⟨h, hi.1.trans hS.gt.le⟩),
      (hend i).2 (hS.hi i ⟨hS.lt.le.trans hi.2, h⟩)]
  have hmem : through C e (C.place (strand k.1) e 0) = {strand k.1, strand l.1} := by
    ext i
    constructor
    · rintro ⟨h, h'⟩
      rcases eq_or_isEvent hL hreg hG hC h hi h' with h | ⟨k', l', rfl, -, h₁, h₂⟩ | ⟨a, ha, -⟩
      · exact .inl h
      · rcases hG.pair e k l k' l' hkl hx h₁ h₂ with ⟨rfl, -⟩ | ⟨rfl, -⟩
        exacts [.inl rfl, .inr rfl]
      · exact absurd ha (hne a)
    · rintro (rfl | rfl)
      exacts [⟨hi, rfl⟩, ⟨hj, hxp.symm⟩]
  have hline : ∀ k y, L.point k (L.paramAt k y) 0 =
      L.point k (L.paramAt k e) 0 + (y - e) * (L.dir k 0 / L.dir k 1) := fun k y => by
    simp [Layout.point, Layout.paramAt]
    ring
  refine reads_of_crossing hs hC hκ hup hS hN hε (fun b => hne (.inr b)) hmem (hrun _ hi)
    (hrun _ hj) (fun h => ?_) ?_ ?_
  · have hp : C.place (strand k.1) e = C.place (strand l.1) e := by
      ext i
      fin_cases i
      exacts [hxp, ((hC.isGraphs _).2.2 e hi).trans ((hC.isGraphs _).2.2 e hj).symm, h]
    rcases hC.apart hi hj hp with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨c, h⟩
    · exact hkl (Subtype.ext (hC.toIsRead.strand_injective hL hk hl hne h))
    · exact (hend _).1 h.symm
    · exact (hend _).2 h.symm
    · exact hne (.inr c) (by rw [← (hC.isGraphs _).2.2 e hi, h]; rfl)
  · obtain ⟨y, hy, hye⟩ := exists_between (max_lt (max_lt hkI.1 hlI.1) hS.lt)
    simp only [max_lt_iff] at hy
    have hky : L.Reaches k.1 y := (L.reaches_iff (hs _)).2 ⟨hy.1.1.le, (hye.trans hkI.2).le⟩
    have hly : L.Reaches l.1 y := (L.reaches_iff (hs _)).2 ⟨hy.1.2.le, (hye.trans hlI.2).le⟩
    refine hS.place_lt_of_side hC.isGraphs (y := y) ⟨hy.2.le, (hye.trans hS.gt).le⟩
      (left_mem_Icc.2 (hS.lt.trans hS.gt).le) (fun h => ?_) (hC.toIsRead.mem_strand hky)
      (hC.toIsRead.mem_strand hly) ⟨(hrun _ hi).1, hS.lt.le.trans hi.2⟩
      ⟨(hrun _ hj).1, hS.lt.le.trans hj.2⟩ ?_
    · rw [uIcc_of_ge hy.2.le] at h
      exact h.2.not_gt hye
    · rw [← hC.place _ _ hky, ← hC.place _ _ hly, hline k.1 y, hline l.1 y, hC.place _ _ hk,
        hC.place _ _ hl, hxp]
      exact add_lt_add_right (mul_lt_mul_of_neg_left hm (sub_neg.2 hye)) _
  · obtain ⟨y, hye, hy⟩ := exists_between (lt_min (lt_min hkI.2 hlI.2) hS.gt)
    simp only [lt_min_iff] at hy
    have hky : L.Reaches k.1 y := (L.reaches_iff (hs _)).2 ⟨(hkI.1.trans hye).le, hy.1.1.le⟩
    have hly : L.Reaches l.1 y := (L.reaches_iff (hs _)).2 ⟨(hlI.1.trans hye).le, hy.1.2.le⟩
    refine hS.place_lt_of_side hC.isGraphs (y := y) ⟨(hS.lt.trans hye).le, hy.2.le⟩
      (right_mem_Icc.2 (hS.lt.trans hS.gt).le) (fun h => ?_) (hC.toIsRead.mem_strand hly)
      (hC.toIsRead.mem_strand hky) ⟨hj.1.trans hS.gt.le, (hrun _ hj).2⟩
      ⟨hi.1.trans hS.gt.le, (hrun _ hi).2⟩ ?_
    · rw [uIcc_of_le hy.2.le] at h
      exact h.1.not_gt hye
    · rw [← hC.place _ _ hky, ← hC.place _ _ hly, hline k.1 y, hline l.1 y, hC.place _ _ hk,
        hC.place _ _ hl, hxp]
      exact add_lt_add_right (mul_lt_mul_of_pos_left hm (sub_pos.2 hye)) _

end Links5.SliceWord
