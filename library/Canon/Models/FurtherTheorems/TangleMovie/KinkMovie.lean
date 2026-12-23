/-
The movie of a strand that makes a kink.
-/
import Canon.Models.FurtherTheorems.TangleMovie.Isotopy
import Canon.Models.FurtherTheorems.TangleMovie.KinkFrame
import Canon.Models.FurtherTheorems.TangleMovie.Trace
import Canon.Lemmas.Knot.Cobordism.SaddleProfile

/-!
# The first Reidemeister move

A strand makes a kink: the cobordism `kinkCobordism` is swept out by the tangles `kinkTangle κ`, and
the step `kinkStep` shows it.
-/

open Set Filter KhovanovRozansky
open scoped ContDiff Topology

namespace FurtherTheorems.TangleMovie

/-- The first parameter of the strand. -/
noncomputable def kinkStart : Icc (0 : ℝ) 2 := ⟨0, by norm_num, by norm_num⟩

/-- The parameter of the strand at the time `t`. -/
noncomputable def kinkTime (t : ℝ) : Icc (0 : ℝ) 2 :=
  ⟨16 / 15 * Knot.saddleTime t, by have := Knot.saddleTime_nonneg t; linarith, by
    have := Knot.saddleTime_le_one t
    linarith⟩

theorem kinkTime_of_le {t : ℝ} (h : t ≤ 1 / 4) : kinkTime t = kinkStart :=
  Subtype.ext (show 16 / 15 * Knot.saddleTime t = 0 by rw [Knot.saddleTime_of_le h, mul_zero])

theorem kinkTime_of_ge {t : ℝ} (h : 5 / 8 ≤ t) : kinkTime t = kinkEnd :=
  Subtype.ext (show 16 / 15 * Knot.saddleTime t = 16 / 15 by rw [Knot.saddleTime_of_ge h, mul_one])

theorem kinkTime_ne_one_iff {t : ℝ} : (kinkTime t : ℝ) ≠ 1 ↔ t ≠ 1 / 2 := by
  refine not_congr ?_
  show 16 / 15 * Knot.saddleTime t = 1 ↔ _
  rw [← Knot.saddleTime_eq_iff]
  constructor <;> intro h <;> linarith

/-- The strand makes a kink. -/
theorem isMotion_kink : IsMotion (kinkTangle kinkStart) (kinkTangle kinkEnd)
    (fun t => kinkTangle (kinkTime t)) (1 / 4) where
  pos := by norm_num
  isSmoothFamily := ⟨fun _ => rfl, fun _ => rfl, fun _ => ContDiff.comp
    (f := fun q : ℝ × ℝ => (16 / 15 * Knot.saddleTime q.1, q.2)) contDiff_kinkCurve
      ((contDiff_const.mul (Knot.contDiff_saddleTime.comp contDiff_fst)).prodMk contDiff_snd),
    fun j => j.elim0⟩
  hasStraightEnds := hasStraightEnds_kinkTangle
  before t ht := by rw [kinkTime_of_le ht.le]
  after t ht := by rw [kinkTime_of_ge (by linarith)]
  ends t i s hs := by
    have h : s ≤ 1 / 4 ∨ 3 / 4 ≤ s := hs.imp le_of_lt fun h => by linarith
    rw [kinkTangle_arc, kinkTangle_arc, kinkCurve_of_ge _ h, kinkCurve_of_ge _ h]

/-- The cobordism of a strand that makes a kink. -/
noncomputable def kinkCobordism : TangleCobordism (kinkTangle kinkStart) (kinkTangle kinkEnd) :=
  TangleCobordism.ofMotion isMotion_kink

/-- The frame of the strand before the kink appears, with a mark on either side. -/
noncomputable def bumpFrame : Frame strandSigns :=
  arcFrame (θ := ![1 / 8, 7 / 8]) (T := kinkTangle kinkStart) hasStraightEnds_kinkTangle
    (hasGenericProjection_kinkTangle.2 zero_ne_one) (crossings_kinkTangle_of_le zero_le_one)
    (congrArg (fun p => p.2.2) (kinkCurve_of_ge _ (Or.inl (by norm_num))))
    (congrArg (fun p => p.2.2) (kinkCurve_of_ge _ (Or.inr (by norm_num))))
    (strictMono_fin_two (by norm_num)) fun r => by fin_cases r <;> norm_num

/-- The part of the strand in the disc in which the kink appears. -/
theorem proj_kinkCurve_mem (κ : Icc (0 : ℝ) 2) (u : ℝ) :
    (TangleB.proj (kinkCurve κ u) ∈ disc (1, 1 / 2) (3 / 8) ↔ u ∈ Icc (1 / 8 : ℝ) (7 / 8)) ∧
      (TangleB.proj (kinkCurve κ u) ∈ openDisc (1, 1 / 2) (3 / 8) ↔
        u ∈ Ioo (1 / 8 : ℝ) (7 / 8)) := by
  by_cases h : u ≤ 1 / 4 ∨ 3 / 4 ≤ u
  · rw [kinkCurve_of_ge _ h]
    show ((1 - 1 : ℝ) ^ 2 + (u - 1 / 2) ^ 2 ≤ (3 / 8) ^ 2 ↔ _) ∧
      ((1 - 1 : ℝ) ^ 2 + (u - 1 / 2) ^ 2 < (3 / 8) ^ 2 ↔ _)
    refine ⟨⟨fun h => ⟨by nlinarith, by nlinarith⟩, fun h => by nlinarith [h.1, h.2]⟩,
      fun h => ⟨by nlinarith, by nlinarith⟩, fun h => by nlinarith [h.1, h.2]⟩
  · rw [not_or, not_le, not_le] at h
    have h1 : TangleB.proj (kinkCurve κ u) ∈ openDisc (1, 1 / 2) (3 / 8) := by
      have h0 := kinkBump_nonneg (4 * u - 2)
      have h1 := kinkBump_le_one (4 * u - 2)
      have h2 : 0 ≤ κ * kinkBump (4 * u - 2) := mul_nonneg κ.2.1 h0
      have h3 : κ * kinkBump (4 * u - 2) ≤ 2 := by nlinarith [κ.2.2]
      show (1 + kinkBump (4 * u - 2) / 4 - 1) ^ 2 + (1 / 2 + (4 * u - 2) *
        (1 - κ * kinkBump (4 * u - 2)) / 4 - 1 / 2) ^ 2 < (3 / 8 : ℝ) ^ 2
      generalize kinkBump (4 * u - 2) = b at h0 h1 h2 h3
      generalize (κ : ℝ) * b = c at h2 h3
      have h4 : (4 * u - 2) ^ 2 ≤ 1 := by nlinarith
      have h5 : (1 - c) ^ 2 ≤ 1 := by nlinarith
      have h6 : ((4 * u - 2) * (1 - c)) ^ 2 ≤ 1 := by
        rw [mul_pow]
        exact mul_le_one₀ h4 (sq_nonneg _) h5
      nlinarith
    exact ⟨iff_of_true (openDisc_subset_disc _ _ h1) ⟨by linarith, by linarith⟩,
      iff_of_true h1 ⟨by linarith, by linarith⟩⟩

/-- The points of the strand outside the disc that carry marks. -/
def kinkMarks : Set (ℝ × ℝ × ℝ) :=
  {p | ∃ u : ℝ, (u = 0 ∨ u = 1 / 8 ∨ u = 7 / 8 ∨ u = 1) ∧ p = (1, 0, u)}

theorem kinkCurve_mem_kinkMarks (κ : ℝ) {u : ℝ} (h : u = 0 ∨ u = 1 / 8 ∨ u = 7 / 8 ∨ u = 1) :
    kinkCurve κ u ∈ kinkMarks :=
  ⟨u, h, kinkCurve_of_ge κ (by rcases h with rfl | rfl | rfl | rfl <;> norm_num)⟩

theorem range_bumpFrame : range bumpFrame.place = kinkMarks := by
  ext p
  constructor
  · rintro ⟨(i | i) | ⟨d, r⟩ | ⟨j, -⟩, rfl⟩
    · exact kinkCurve_mem_kinkMarks _ (Or.inl rfl)
    · exact kinkCurve_mem_kinkMarks _ (Or.inr (Or.inr (Or.inr rfl)))
    · refine kinkCurve_mem_kinkMarks _ ?_
      fin_cases r
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · exact j.elim0
  · let m (r : Fin 2) : (strandCode 0 2).Mark := Sum.inr (Sum.inl ⟨⟨Sum.inr (Sum.inl 0), rfl⟩, r⟩)
    rintro ⟨u, rfl | rfl | rfl | rfl, rfl⟩
    · exact ⟨Sum.inl (Sum.inl 0), kinkCurve_of_ge _ (Or.inl (by norm_num))⟩
    · exact ⟨m 0, kinkCurve_of_ge _ (Or.inl (by norm_num))⟩
    · exact ⟨m 1, kinkCurve_of_ge _ (Or.inr (by norm_num))⟩
    · exact ⟨Sum.inl (Sum.inr 0), kinkCurve_of_ge _ (Or.inr (by norm_num))⟩

/-- The mark on the loop of the kink. -/
def loopMark : kinkCode.Mark := Sum.inr (Sum.inl ⟨⟨Sum.inl (0, 1), rfl⟩, 0⟩)

theorem arcs_kinkCode : kinkCode.arcs =
    [(Sum.inr (Sum.inl ⟨⟨Sum.inl (0, 2), rfl⟩, 0⟩), Sum.inl (Sum.inr 0)),
      (Sum.inl (Sum.inl 0), Sum.inr (Sum.inl ⟨⟨Sum.inr (Sum.inl 0), rfl⟩, 0⟩))] :=
  rfl

theorem kinkFrame_place (y : kinkCode.Mark) : y = loopMark ∨ kinkFrame.place y ∈ kinkMarks := by
  have hj : ∀ c j, kinkCode.orientation.out (Sum.inl (c, j)) = true → j = 1 ∨ j = 2 := by decide
  rcases y with (i | i) | ⟨⟨⟨c, j⟩ | i | i, hd⟩, r⟩ | ⟨j, -⟩
  · exact Or.inr (kinkCurve_mem_kinkMarks _ (Or.inl rfl))
  · exact Or.inr (kinkCurve_mem_kinkMarks _ (Or.inr (Or.inr (Or.inr rfl))))
  · rcases hj c j hd with rfl | rfl
    · left
      rw [loopMark, Subsingleton.elim r 0]
      rw! [Subsingleton.elim c 0]
      rfl
    · exact Or.inr (kinkCurve_mem_kinkMarks _
        (Or.inr (Or.inr (Or.inl ((kinkMark_inl c 2).trans (if_neg (by decide)))))))
  · exact Or.inr (kinkCurve_mem_kinkMarks _ (Or.inr (Or.inl rfl)))
  · have h1 : kinkCode.orientation.out (Sum.inr (Sum.inr i)) = false := kinkCode.out_eq _
    exact absurd (h1.symm.trans hd) (by decide)
  · exact j.elim0

theorem kinkMarks_subset : kinkMarks ⊆ range kinkFrame.place := by
  let m₁ : kinkCode.Mark := Sum.inr (Sum.inl ⟨⟨Sum.inr (Sum.inl 0), rfl⟩, 0⟩)
  let m₂ : kinkCode.Mark := Sum.inr (Sum.inl ⟨⟨Sum.inl (0, 2), rfl⟩, 0⟩)
  rintro _ ⟨u, rfl | rfl | rfl | rfl, rfl⟩
  · exact ⟨Sum.inl (Sum.inl 0), kinkCurve_of_ge _ (Or.inl (by norm_num))⟩
  · exact ⟨m₁, kinkCurve_of_ge (u := 1 / 8) _ (Or.inl (by norm_num))⟩
  · exact ⟨m₂, (congrArg (kinkCurve kinkEnd) ((kinkMark_inl 0 2).trans (if_neg (by decide)))).trans
      (kinkCurve_of_ge _ (Or.inr (by norm_num)))⟩
  · exact ⟨Sum.inl (Sum.inr 0), kinkCurve_of_ge _ (Or.inr (by norm_num))⟩

/-- The arc of the strand in the disc. -/
noncomputable def kinkArc (_ : Fin 1) : SubArc 1 0 := (Sum.inl 0, 1 / 8, 7 / 8)

theorem meetsDisc_kinkTangle (κ : Icc (0 : ℝ) 2) :
    MeetsDisc (kinkTangle κ) (1, 1 / 2) (3 / 8) kinkArc := by
  rintro (i | i) s
  · obtain ⟨h1, h2⟩ := proj_kinkCurve_mem κ s
    refine ⟨h1.trans ⟨fun h => ⟨0, ?_, s, h, rfl⟩, ?_⟩, h2.trans ⟨fun h => ⟨0, ?_, s, h, rfl⟩, ?_⟩⟩
    · rw [Subsingleton.elim i 0]
      rfl
    · rintro ⟨_, -, u, hu, hs⟩
      exact (show s = u from hs) ▸ hu
    · rw [Subsingleton.elim i 0]
      rfl
    · rintro ⟨_, -, u, hu, hs⟩
      exact (show s = u from hs) ▸ hu
  · exact i.elim0

/-- In the disc a kink is added. -/
theorem addsKink_kinkTangle :
    AddsKink (kinkTangle kinkStart) (kinkTangle kinkEnd) (1, 1 / 2) (3 / 8) := by
  have hc := kinkCrossing_mem
  refine ⟨kinkArc, meetsDisc_kinkTangle _, meetsDisc_kinkTangle _, ?_,
    (kinkCrossing, 1 - kinkCrossing), ?_⟩
  · refine eq_empty_iff_forall_notMem.2 ?_
    rintro p ⟨-, -, h, hp⟩
    have h1 : (0 : ℝ) * _ = 1 := (eq_one_sub_of_proj hp (h rfl).ne).2
    rw [zero_mul] at h1
    exact zero_ne_one h1
  · ext p
    constructor
    · rintro ⟨⟨h1, h2⟩, -, h, hp⟩
      have h3 : p.1 < p.2 := h rfl
      obtain ⟨h4, h5⟩ := eq_one_sub_of_proj hp h3.ne
      have h6 := (proj_kinkEnd_mem_crossings_iff ⟨(by norm_num : (0 : ℝ) ≤ 1 / 8).trans h1,
        h2.trans (by norm_num : (7 / 8 : ℝ) ≤ 1)⟩).1 ((proj_mem_crossings_iff
          ⟨(by norm_num : (0 : ℝ) ≤ 1 / 8).trans h1,
            h2.trans (by norm_num : (7 / 8 : ℝ) ≤ 1)⟩).2 ⟨h5, fun h => by linarith⟩)
      rcases h6 with h6 | h6
      · exact Prod.ext h6 (by rw [h4, h6])
      · linarith [hc.2]
    · rintro rfl
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, fun _ => ?_, kinkCrossing_pair.1.symm⟩
      · show 1 / 8 ≤ kinkCrossing
        linarith [hc.1]
      · show kinkCrossing ≤ 7 / 8
        linarith [hc.2]
      · show 1 / 8 ≤ 1 - kinkCrossing
        linarith [hc.2]
      · show 1 - kinkCrossing ≤ 7 / 8
        linarith [hc.1]
      · show kinkCrossing < 1 - kinkCrossing
        linarith [hc.2]

theorem proj_notMem_openDisc {p : ℝ × ℝ × ℝ} (hp : p ∈ kinkMarks) :
    TangleB.proj p ∉ openDisc (1, 1 / 2) (3 / 8) := by
  intro h
  obtain ⟨u, hu, rfl⟩ := hp
  have h' : (1 - 1 : ℝ) ^ 2 + (u - 1 / 2) ^ 2 < (3 / 8) ^ 2 := h
  rcases hu with rfl | rfl | rfl | rfl <;> norm_num at h'

theorem proj_loopMark_mem : TangleB.proj (kinkFrame.place loopMark) ∈ openDisc (1, 1 / 2) (3 / 8) :=
  (proj_kinkCurve_mem kinkEnd _).2.2 (by
    rw [kinkMark_inl, if_pos rfl]
    norm_num)

/-- The marks of the two frames agree outside the disc. -/
theorem agreeOff_kink : AgreeOff bumpFrame kinkFrame
    (fun x y => bumpFrame.place x = kinkFrame.place y) (disc (1, 1 / 2) (3 / 8))
    (openDisc (1, 1 / 2) (3 / 8)) := by
  have h1 : ∀ x, bumpFrame.place x ∈ kinkMarks := fun x => range_bumpFrame ▸ mem_range_self x
  refine ⟨fun x y => ⟨fun h => ⟨h, proj_notMem_openDisc (h1 x)⟩, And.left⟩, fun x _ => ?_,
    fun y hy => ?_, fun p hp hU => ?_⟩
  · exact (kinkMarks_subset (h1 x)).imp fun _ => Eq.symm
  · rcases kinkFrame_place y with rfl | h
    · exact (hy proj_loopMark_mem).elim
    · exact show kinkFrame.place y ∈ range bumpFrame.place from range_bumpFrame ▸ h
  · obtain ⟨u, -, rfl⟩ := mem_carrier_kinkTangle.1 hp
    obtain ⟨h2, h3⟩ := proj_kinkCurve_mem kinkStart u
    have h4 := h2.1 hU.1
    have h5 := mt h3.2 hU.2
    have h6 : u = 1 / 8 ∨ u = 7 / 8 := by
      by_contra hcon
      rw [not_or] at hcon
      exact h5 ⟨lt_of_le_of_ne h4.1 (Ne.symm hcon.1), lt_of_le_of_ne h4.2 hcon.2⟩
    exact show _ ∈ range bumpFrame.place from range_bumpFrame ▸
      kinkCurve_mem_kinkMarks _ (Or.inr (h6.imp_right Or.inl))

/-- The strand makes a kink by one Reidemeister move. -/
theorem isReidemeisterStep : IsReidemeisterStep kinkCobordism.carrier bumpFrame kinkFrame 0 1
    fun x y => bumpFrame.place x = kinkFrame.place y := by
  have h0 : kinkTangle (kinkTime 0) = kinkTangle kinkStart := by rw [kinkTime_of_le (by norm_num)]
  have h1 : kinkTangle (kinkTime 1) = kinkTangle kinkEnd := by rw [kinkTime_of_ge (by norm_num)]
  have h2 : ∀ x, TangleB.proj (bumpFrame.place x) ∉ openDisc (1, 1 / 2) (3 / 8) := fun x =>
    proj_notMem_openDisc (range_bumpFrame ▸ mem_range_self x)
  refine ⟨fun t => kinkTangle (kinkTime t), (1, 1 / 2), 3 / 8, 1 / 2, ⟨isMotion_kink.2, h0,
    ⟨Equiv.refl _, fun i => ?_⟩, fun τ _ => ⟨isMotion_kink.straight τ, fun x => Iff.rfl⟩⟩,
    by norm_num, fun x hx => ?_, fun τ _ => hasGenericProjection_kinkTangle.trans
      kinkTime_ne_one_iff, fun τ _ i s => ?_, Or.inl ?_, agreeOff_kink, fun e _ => ⟨h2 _, h2 _⟩,
    fun e he => ?_⟩
  · exact congrArg (fun T : TangleB 1 0 => T.curve i) h1
  · have h4 : (x.1 - 1) ^ 2 + (x.2 - 1 / 2) ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := hx
    exact ⟨⟨by nlinarith, show _ < (2 : ℝ) by nlinarith⟩, by nlinarith,
      show _ < (1 : ℝ) by nlinarith⟩
  · rcases i with i | i
    · obtain ⟨h4, -⟩ := proj_kinkCurve_mem kinkStart s
      obtain ⟨h5, -⟩ := proj_kinkCurve_mem (kinkTime τ) s
      refine ⟨fun h => ?_, fun h => h5.2 (h4.1 h)⟩
      have h6 : s ≤ 1 / 4 ∨ 3 / 4 ≤ s := by
        by_contra hcon
        rw [not_or, not_le, not_le] at hcon
        exact h (h4.2 ⟨by linarith, by linarith⟩)
      exact (kinkCurve_of_ge _ h6).trans (kinkCurve_of_ge _ h6).symm
    · exact i.elim0
  · show AddsKink (kinkTangle kinkStart) (kinkTangle (kinkTime 1)) _ _
    exact h1.symm ▸ addsKink_kinkTangle
  · rcases List.mem_pair.1 (arcs_kinkCode ▸ he) with rfl | rfl
    · exact ⟨proj_notMem_openDisc (kinkCurve_mem_kinkMarks _ (Or.inr (Or.inr (Or.inl
        ((kinkMark_inl 0 2).trans (if_neg (by decide))))))),
        proj_notMem_openDisc (kinkCurve_mem_kinkMarks _ (Or.inr (Or.inr (Or.inr rfl))))⟩
    · exact ⟨proj_notMem_openDisc (kinkCurve_mem_kinkMarks _ (Or.inl rfl)),
        proj_notMem_openDisc (kinkCurve_mem_kinkMarks _ (Or.inr (Or.inl rfl)))⟩

/-- Between the times `0` and `1` the cobordism shows that the strand makes a kink. -/
theorem shows_kink : kinkCobordism.Shows bumpFrame kinkFrame (some .reidemeister)
    (fun x y => bumpFrame.place x = kinkFrame.place y) 0 1 := by
  have h (τ : ℝ) : kinkCobordism.HasLevel (kinkTangle (kinkTime τ)) τ :=
    TangleCobordism.hasLevel_ofMotion isMotion_kink τ
  refine ⟨one_pos, ?_, ?_, isReidemeisterStep⟩
  · filter_upwards [isOpen_Iio.mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)] with τ hτ
    have h1 := h τ
    rw [kinkTime_of_le (le_of_lt hτ)] at h1
    exact h1
  · filter_upwards [isOpen_Ioi.mem_nhds (show (5 / 8 : ℝ) < 1 by norm_num)] with τ hτ
    have h1 := h τ
    rw [kinkTime_of_ge (le_of_lt hτ)] at h1
    exact h1

end FurtherTheorems.TangleMovie
