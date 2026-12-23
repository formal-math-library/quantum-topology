import Canon.Lemmas.Links5.Proofs.SliceWord.Legs
import Canon.Lemmas.Links5.Proofs.SliceWord.Letters
import Canon.Lemmas.Links5.Proofs.SliceWord.Pieces

/-!
# Slices with a coupon

## Main statements

* `Links5.SliceWord.reads_of_coupon`: a slab of the figure of a layout with one coupon reads as a
  word.
-/

noncomputable section

open CategoryTheory Set

namespace Links5.SliceWord

universe u v

open Canon Canon.Skein.RibbonLevel Published5 Autonomous.WordCat
open RibbonGraphB (unitSquare outward)
open RibbonSkein.OtherBridge

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The colour of a coupon is that of a coupon of a drawing. -/
theorem exists_mk_eq_labelArrow (l : CouponLabel V (CouponColour V))
    {X Y : List (ribbonSig V).Label} (hX : X.map ULift.down = l.bottom)
    (hY : Y.map ULift.down = l.top) :
    ∃ f : RibbonGraphB.tensorList (X.map fun a => RibbonDiagramB.signedObj a.down) ⟶
      RibbonGraphB.tensorList (Y.map fun a => RibbonDiagramB.signedObj a.down),
      Arrow.mk f = labelArrow l := by
  refine ⟨eqToHom (by simp [← hX, lineObj, Function.comp_def]) ≫ labelColour l ≫
    eqToHom (by simp [← hY, lineObj, Function.comp_def]), ?_⟩
  rw [Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom, labelArrow]

variable {S : Shape V (CouponColour V)} {L : Layout S}
  {κ : Fin S.numCoupons → unitSquare → ℝ × ℝ × ℝ} {ε w : ℝ} {C : Chart V}
  {strand : Fin S.numSegments → Fin C.size}

/-- A slab with a coupon reads as a word. -/
theorem reads_of_coupon (hL : L.IsAdmissible) (hs : L.HasSlopes) (hC : IsStrandChart L C strand)
    (hκ : IsThickening L κ ε)
    (hup : ∀ c, IsUprightSquare (κ c) (L.coupon c 1 - ε) (L.coupon c 1 + ε) ∧
      ∀ q, |(κ c q).2.1 - L.coupon c 0| ≤ w ∧ (κ c q).2.2 = L.coupon c 1 + ε * (2 * q.1.2 - 1))
    {s t : ℝ} {c : Fin S.numCoupons} (hS : IsSlab C s (L.coupon c 1) t)
    (hN : IsPiece C (L.coupon c 1) (L.coupon c 0) {i | i ∈ legsBelow strand c ∨
      i ∈ legsAbove strand c})
    (hε : ∀ b, L.coupon b 1 ≠ L.coupon c 1 → ∀ y ∈ Icc s t, ε < |y - L.coupon b 1|)
    (hsε : s < L.coupon c 1 - ε) (htε : L.coupon c 1 + ε < t)
    (hside : ∀ i, L.coupon c 1 ∈ Icc (C.lo i) (C.hi i) →
      ∀ y ∈ Icc (L.coupon c 1 - ε) (L.coupon c 1 + ε),
        (C.place i (L.coupon c 1) 0 < L.coupon c 0 → C.place i y 0 < L.coupon c 0 - w) ∧
        (L.coupon c 0 < C.place i (L.coupon c 1) 0 → L.coupon c 0 + w < C.place i y 0)) :
    Reads L κ ε C s t := by
  have hpos := hκ.pos
  have hst := hS.lt.trans hS.gt
  have hB : (labels C (legsBelow strand c)).map ULift.down = (S.label c).bottom := by
    rw [← map_legsBelow hL hC c]
    simp [labels, Function.comp_def]
  have hT : (labels C (legsAbove strand c)).map ULift.down = (S.label c).top := by
    rw [← map_legsAbove hL hC c]
    simp [labels, Function.comp_def]
  obtain ⟨f, hf⟩ := exists_mk_eq_labelArrow (S.label c) hB hT
  have hbelow : ∀ i ∈ legsBelow strand c, C.hi i = L.coupon c 1 := fun i =>
    (mem_legsBelow hL hs hC hκ).1
  have habove : ∀ i ∈ legsAbove strand c, C.lo i = L.coupon c 1 := fun i =>
    (mem_legsAbove hL hs hC hκ).1
  have hlo : ∀ i ∈ legsBelow strand c, C.lo i ≤ s := fun i hi => by
    by_contra! h
    have := hC.lo_lt_hi i
    rw [hbelow i hi] at this
    exact this.ne (hS.lo i ⟨h, this.le.trans hS.gt.le⟩)
  have hhi : ∀ i ∈ legsAbove strand c, t ≤ C.hi i := fun i hi => by
    by_contra! h
    have := hC.lo_lt_hi i
    rw [habove i hi] at this
    exact this.ne' (hS.hi i ⟨hS.lt.le.trans this.le, h⟩)
  have hordB : ∀ y ∈ Icc s (L.coupon c 1 - ε), C.IsOrdered y (legsBelow strand c) :=
    fun y hy => by
      have hy' : y ∈ Icc s t := ⟨hy.1, by linarith [hy.2]⟩
      have h := (isOrdered_legsBelow hL hs hC hκ (c := c) (y := L.coupon c 1 - ε)
        ⟨le_rfl, by linarith⟩).1
      refine (List.Pairwise.and_mem.1 h).imp fun {i j} ⟨hi, hj, hij⟩ => ?_
      have mem : ∀ k ∈ legsBelow strand c, ∀ y ∈ Icc s (L.coupon c 1), y ∈ Icc (C.lo k) (C.hi k) :=
        fun k hk y hy => ⟨(hlo k hk).trans hy.1, hy.2.trans (hbelow k hk).ge⟩
      have h₁ : L.coupon c 1 - ε ∈ Icc s (L.coupon c 1) := ⟨hsε.le, by linarith⟩
      have h₂ : y ∈ Icc s (L.coupon c 1) := ⟨hy.1, by linarith [hy.2]⟩
      exact hS.place_lt_of_side hC.isGraphs ⟨hsε.le, by linarith⟩ hy' (fun h => by
        rw [uIcc_of_ge hy.2] at h
        linarith [h.2]) (mem i hi _ h₁) (mem j hj _ h₁) (mem i hi _ h₂) (mem j hj _ h₂) hij
  have hordT : ∀ y ∈ Icc (L.coupon c 1 + ε) t, C.IsOrdered y (legsAbove strand c) :=
    fun y hy => by
      have hy' : y ∈ Icc s t := ⟨by linarith [hy.1], hy.2⟩
      have h := (isOrdered_legsAbove hL hs hC hκ (c := c) (y := L.coupon c 1 + ε)
        ⟨by linarith, le_rfl⟩).1
      refine (List.Pairwise.and_mem.1 h).imp fun {i j} ⟨hi, hj, hij⟩ => ?_
      have mem : ∀ k ∈ legsAbove strand c, ∀ y ∈ Icc (L.coupon c 1) t, y ∈ Icc (C.lo k) (C.hi k) :=
        fun k hk y hy => ⟨(habove k hk).trans_le hy.1, hy.2.trans (hhi k hk)⟩
      have h₁ : L.coupon c 1 + ε ∈ Icc (L.coupon c 1) t := ⟨by linarith, htε.le⟩
      have h₂ : y ∈ Icc (L.coupon c 1) t := ⟨by linarith [hy.1], hy.2⟩
      exact hS.place_lt_of_side hC.isGraphs ⟨by linarith, htε.le⟩ hy' (fun h => by
        rw [uIcc_of_le hy.1] at h
        linarith [h.1]) (mem i hi _ h₁) (mem j hj _ h₁) (mem i hi _ h₂) (mem j hj _ h₂) hij
  refine isSliceWord_of_isPiece (c := L.coupon c 1 - ε) (d := L.coupon c 1 + ε)
    (P := (legsBelow strand c).map (part C s (L.coupon c 1 - ε)) ++
      (legsAbove strand c).map (part C (L.coupon c 1 + ε) t)) (K := {(κ c, Arrow.mk f)})
    (g := .box (.coupon _ _ f)) (D := legsBelow strand c) (U := legsAbove strand c) hs hC hκ.far
    hS hN (fun b hb y hy => (hε b hb y hy).le) ⟨by linarith, κ c, _, _, rfl, (hup c).1, rfl,
      areParallel_part hordB, ?_, areParallel_part hordT, ?_⟩ hsε htε ?_ ?_ ?_ ?_ ?_
    (hordB s (left_mem_Icc.2 hsε.le)) rfl ?_ (hordT t (right_mem_Icc.2 htε.le)) rfl
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    obtain ⟨q, hq⟩ := (isOrdered_legsBelow hL hs hC hκ (c := c) (y := L.coupon c 1 - ε)
      ⟨le_rfl, by linarith⟩).2 i hi
    have hy := (hC.isGraphs i).2.2 (L.coupon c 1 - ε)
      ⟨(hlo i hi).trans hsε.le, by linarith [hbelow i hi]⟩
    refine ⟨q, ?_, hq.trans (Prod.ext rfl (Prod.ext rfl hy))⟩
    have h := ((hup c).2 q).2
    rw [hq] at h
    change C.place i _ 1 = _ at h
    rw [hy] at h
    exact (mul_eq_zero.1 (by linear_combination -h : ε * (2 * q.1.2) = 0)).resolve_left hpos.ne' |>
      fun h => by linarith
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    obtain ⟨q, hq⟩ := (isOrdered_legsAbove hL hs hC hκ (c := c) (y := L.coupon c 1 + ε)
      ⟨by linarith, le_rfl⟩).2 i hi
    have hy := (hC.isGraphs i).2.2 (L.coupon c 1 + ε)
      ⟨by linarith [habove i hi], htε.le.trans (hhi i hi)⟩
    refine ⟨q, ?_, hq.trans (Prod.ext rfl (Prod.ext rfl hy))⟩
    have h := ((hup c).2 q).2
    rw [hq] at h
    change C.place i _ 1 = _ at h
    rw [hy] at h
    exact (mul_eq_zero.1 (by linear_combination -h : ε * (2 * q.1.2 - 2) = 0)).resolve_left
      hpos.ne' |> fun h => by linarith
  · intro a ha
    rcases List.mem_append.1 ha with ha | ha <;> obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    · refine ⟨s, _, i, .inl hi, rfl, hlo i hi, by linarith [hbelow i hi], le_rfl, by linarith,
        fun y hy b _ => ?_⟩
      by_cases hb : L.coupon b 1 = L.coupon c 1
      · rw [hb, le_abs]
        exact .inr (by linarith [hy.2])
      · exact (hε b hb y ⟨hy.1, by linarith [hy.2]⟩).le
    · refine ⟨_, t, i, .inr hi, rfl, by linarith [habove i hi], hhi i hi, by linarith, le_rfl,
        fun y hy b _ => ?_⟩
      by_cases hb : L.coupon b 1 = L.coupon c 1
      · rw [hb, le_abs]
        exact .inl (by linarith [hy.1])
      · exact (hε b hb y ⟨by linarith [hy.1], hy.2⟩).le
  · rintro i (hi | hi) y hy hiy hv
    · have h := hv c (.inr (hbelow i hi))
      have h' := hiy.2.trans (hbelow i hi).le
      rw [abs_of_nonpos (by linarith)] at h
      exact ⟨s, _, List.mem_append_left _ (List.mem_map_of_mem hi), hy.1, by linarith⟩
    · have h := hv c (.inl (habove i hi))
      have h' := (habove i hi).symm.trans_le hiy.1
      rw [abs_of_nonneg (by linarith)] at h
      exact ⟨_, t, List.mem_append_right _ (List.mem_map_of_mem hi), by linarith, hy.2⟩
  · have hmem : ∀ b q, (κ b q).2.2 ∈ Icc s t → b = c := fun b q hq => by
      by_contra hne
      have hb : L.coupon b 1 ≠ L.coupon c 1 := fun h => hne (by
        simpa using eq_coupon hκ (n := .inr (.inl b)) h)
      have h := (hup b).1.2.2.1 q
      rcases lt_abs.1 (hε b hb _ hq) with h' | h' <;> linarith [h.1, h.2]
    ext v
    constructor
    · rintro rfl
      have h := (hup c).1.2.2.1 ⟨(0, 0), by simp [unitSquare]⟩
      exact ⟨c, by rw [hf], ⟨(0, 0), by simp [unitSquare]⟩, by linarith [h.1], by linarith [h.2]⟩
    · rintro ⟨b, rfl, q, hq⟩
      rw [hmem b q hq, mem_singleton_iff, hf]
  · rintro _ rfl q i hi
    obtain ⟨h₁, h₂⟩ := hside i hi _ ((hup c).1.2.2.1 q)
    have h := abs_le.1 ((hup c).2 q).1
    exact ⟨fun h' => by linarith [h₁ h', h.1], fun h' => by linarith [h₂ h', h.2]⟩
  · refine fun i => ⟨fun hi => ⟨.inl hi, (hC.lo_lt_hi i).trans_eq (hbelow i hi)⟩, ?_⟩
    rintro ⟨hi | hi, h⟩
    exacts [hi, absurd (habove i hi) h.ne]
  · refine fun i => ⟨fun hi => ⟨.inr hi, (habove i hi).symm.trans_lt (hC.lo_lt_hi i)⟩, ?_⟩
    rintro ⟨hi | hi, h⟩
    exacts [absurd (hbelow i hi) h.ne', hi]

end Links5.SliceWord
