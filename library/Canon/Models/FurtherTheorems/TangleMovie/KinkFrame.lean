/-
The frame of a strand with a kink.
-/
import Canon.Models.FurtherTheorems.TangleMovie.KinkTangle

/-!
# The frame of a kink

The strand with a kink has one crossing.  Its diagram is the code `TangleB.PD.Example.curl`, with
one mark on the loop and one on either side of it.
-/

open Set KhovanovRozansky

namespace FurtherTheorems.TangleMovie

/-- The last parameter of the strand. -/
noncomputable def kinkEnd : Icc (0 : ℝ) 2 := ⟨16 / 15, by norm_num, by norm_num⟩

theorem exists_kinkCrossing :
    ∃ u ∈ Ioo (1 / 4 : ℝ) (1 / 2), kinkEnd * kinkBump (4 * u - 2) = 1 := by
  obtain ⟨s, hs, h⟩ := exists_kinkBump_eq (b := 15 / 16) (by norm_num) (by norm_num)
  refine ⟨(2 - s) / 4, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
  rw [show 4 * ((2 - s) / 4) - 2 = -s by ring, kinkBump_neg, h]
  norm_num [kinkEnd]

/-- The parameter at which the strand with a kink first passes the crossing. -/
noncomputable def kinkCrossing : ℝ := exists_kinkCrossing.choose

theorem kinkCrossing_mem : kinkCrossing ∈ Ioo (1 / 4 : ℝ) (1 / 2) :=
  exists_kinkCrossing.choose_spec.1

theorem kinkCrossing_spec : kinkEnd * kinkBump (4 * kinkCrossing - 2) = 1 :=
  exists_kinkCrossing.choose_spec.2

/-- The strand with a kink passes its crossing twice. -/
theorem proj_kinkEnd_mem_crossings_iff {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    TangleB.proj (kinkCurve kinkEnd u) ∈ (kinkTangle kinkEnd).crossings ↔
      u = kinkCrossing ∨ u = 1 - kinkCrossing := by
  have hc := kinkCrossing_mem
  have hs := kinkCrossing_spec
  have h0 : kinkBump (4 * kinkCrossing - 2) ≠ 0 := fun h => by
    rw [h] at hs
    norm_num at hs
  rw [proj_mem_crossings_iff hu]
  constructor
  · rintro ⟨h1, -⟩
    have h2 : (kinkEnd : ℝ) ≠ 0 := by norm_num [kinkEnd]
    have h3 := sq_eq_of_kinkBump_eq (mul_left_cancel₀ h2 (hs.trans h1.symm)) h0
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h4 | h4
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl)
    · exact ⟨hs, fun h => by linarith [hc.2]⟩
    · rw [show 4 * (1 - kinkCrossing) - 2 = -(4 * kinkCrossing - 2) by ring, kinkBump_neg]
      exact ⟨hs, fun h => by linarith [hc.2]⟩

/-- The parameters of the darts of the code of the kink on the strand. -/
noncomputable def kinkPar : (TangleB.PD.Example.curl true).Dart → ℝ :=
  Sum.elim (fun x => if x.2 = 0 ∨ x.2 = 2 then 1 - kinkCrossing else kinkCrossing)
    fun p => if p.isLeft then 0 else 1

theorem kinkPar_inl (c : Fin 1) (j : ZMod 4) : kinkPar (Sum.inl (c, j)) =
    if j = 0 ∨ j = 2 then 1 - kinkCrossing else kinkCrossing := rfl

/-- The two points of the strand over its crossing, and their velocities. -/
theorem kinkCrossing_pair :
    TangleB.proj (kinkCurve kinkEnd (1 - kinkCrossing)) =
      TangleB.proj (kinkCurve kinkEnd kinkCrossing) ∧
    (kinkCurve kinkEnd kinkCrossing).2.1 < (kinkCurve kinkEnd (1 - kinkCrossing)).2.1 ∧
    TangleB.det2 (TangleB.proj (deriv (kinkCurve kinkEnd) (1 - kinkCrossing)))
      (TangleB.proj (deriv (kinkCurve kinkEnd) kinkCrossing)) < 0 := by
  have hc := kinkCrossing_mem
  have h1 := kinkCrossing_spec
  have hs : 4 * (1 - kinkCrossing) - 2 = -(4 * kinkCrossing - 2) := by ring
  have h2 : kinkBump (4 * kinkCrossing - 2) ≠ 0 := fun h => by
    rw [h] at h1
    norm_num at h1
  have h3 : 4 * kinkCrossing - 2 < 0 := by linarith [hc.2]
  have h4 := deriv_kinkBump_ne_zero h3.ne h2
  have h5 : 0 < kinkBump (4 * kinkCrossing - 2) := (kinkBump_nonneg _).lt_of_ne h2.symm
  refine ⟨Prod.ext ?_ ?_, ?_, ?_⟩
  · show 1 + kinkBump (4 * (1 - kinkCrossing) - 2) / 4 = 1 + kinkBump (4 * kinkCrossing - 2) / 4
    rw [hs, kinkBump_neg]
  · show 1 / 2 + (4 * (1 - kinkCrossing) - 2) *
        (1 - kinkEnd * kinkBump (4 * (1 - kinkCrossing) - 2)) / 4 =
      1 / 2 + (4 * kinkCrossing - 2) * (1 - kinkEnd * kinkBump (4 * kinkCrossing - 2)) / 4
    rw [hs, kinkBump_neg, h1]
    ring
  · show (4 * kinkCrossing - 2) * kinkBump (4 * kinkCrossing - 2) / 4 <
      (4 * (1 - kinkCrossing) - 2) * kinkBump (4 * (1 - kinkCrossing) - 2) / 4
    rw [hs, kinkBump_neg]
    nlinarith
  · rw [(hasDerivAt_kinkCurve _ _).deriv, (hasDerivAt_kinkCurve _ _).deriv, hs, kinkBump_neg,
      deriv_kinkBump_neg]
    have h6 : 0 < deriv kinkBump (4 * kinkCrossing - 2) ^ 2 := by positivity
    have h7 : (0 : ℝ) < kinkEnd := by norm_num [kinkEnd]
    have h8 :
        2 * kinkEnd * (4 * kinkCrossing - 2) * deriv kinkBump (4 * kinkCrossing - 2) ^ 2 < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) h3) h6
    refine lt_of_eq_of_lt ?_ h8
    show -deriv kinkBump (4 * kinkCrossing - 2) * (1 - kinkEnd * (kinkBump (4 * kinkCrossing - 2) +
        (4 * kinkCrossing - 2) * deriv kinkBump (4 * kinkCrossing - 2))) -
      (1 - kinkEnd * (kinkBump (4 * kinkCrossing - 2) + -(4 * kinkCrossing - 2) *
        -deriv kinkBump (4 * kinkCrossing - 2))) * deriv kinkBump (4 * kinkCrossing - 2) = _
    linear_combination 2 * deriv kinkBump (4 * kinkCrossing - 2) * h1

/-- The strand with a kink has one crossing. -/
theorem crossings_kinkEnd : (kinkTangle kinkEnd).crossings =
    {TangleB.proj (kinkCurve kinkEnd kinkCrossing)} := by
  have hc := kinkCrossing_mem
  ext q
  constructor
  · intro hq
    obtain ⟨p, hp, -, -, -, rfl, -⟩ := id hq
    obtain ⟨u, hu, rfl⟩ := mem_carrier_kinkTangle.1 hp
    rcases (proj_kinkEnd_mem_crossings_iff hu).1 hq with rfl | rfl
    · rfl
    · exact kinkCrossing_pair.1
  · rintro rfl
    exact (proj_kinkEnd_mem_crossings_iff ⟨by linarith [hc.1], by linarith [hc.2]⟩).2 (Or.inl rfl)

theorem isMarking_kink : (TangleB.PD.Example.curl true).IsMarking (TangleB.PD.Example.curlUp true)
    (kinkTangle kinkEnd) (fun _ => Sum.inl 0) kinkPar := by
  have hc := kinkCrossing_mem
  obtain ⟨h1, h2, h3⟩ := kinkCrossing_pair
  have p0 : ∀ c : Fin 1, kinkPar (Sum.inl (c, 0)) = 1 - kinkCrossing := fun c =>
    (kinkPar_inl c 0).trans (if_pos (by decide))
  have p1 : ∀ c : Fin 1, kinkPar (Sum.inl (c, 1)) = kinkCrossing := fun c =>
    (kinkPar_inl c 1).trans (if_neg (by decide))
  have hcurve : (kinkTangle kinkEnd).curve (Sum.inl 0) = kinkCurve kinkEnd := rfl
  have hout : ∀ p : Fin 1 ⊕ Fin 1, (TangleB.PD.Example.curlUp true).out (Sum.inr p) = p.isLeft := by
    decide
  refine ⟨?_, ?_, fun c => ?_, fun c => ?_, fun c => ?_, ?_, ?_, Subsingleton.strictMono _, ?_, ?_,
    Subsingleton.strictMono _, ?_, ?_, ?_⟩
  · rintro ⟨c, j⟩
    have hj : ∀ j : ZMod 4, (j + 2 = 0 ∨ j + 2 = 2) ↔ (j = 0 ∨ j = 2) := by decide
    refine ⟨rfl, ?_⟩
    simp only [TangleB.PD.opp, kinkPar_inl, hj]
  · rintro (⟨c, j⟩ | p)
    · rw [kinkPar_inl]
      split_ifs <;> constructor <;> linarith [hc.1, hc.2]
    · show (if p.isLeft then (0 : ℝ) else 1) ∈ Icc (0 : ℝ) 1
      split_ifs <;> simp
  · rw [p0, p1, hcurve]
    exact ⟨fun h => h2.ne (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h).symm, h1⟩
  · rw [p0, p1, hcurve]
    exact iff_of_true rfl ⟨h1.symm, h2⟩
  · rw [p0, p1, hcurve]
    exact iff_of_false (by decide +revert) h3.not_gt
  · have hm : kinkCrossing ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hc.1], by linarith [hc.2]⟩
    refine ⟨fun c _ => ?_, fun c _ c' _ _ => Subsingleton.elim c c', fun q hq => ?_⟩
    · show TangleB.proj (kinkCurve kinkEnd (kinkPar (Sum.inl (c, 0)))) ∈ _
      rw [p0, h1]
      exact (proj_kinkEnd_mem_crossings_iff hm).2 (Or.inl rfl)
    · obtain ⟨p, hp, -, -, -, rfl, -⟩ := id hq
      obtain ⟨u, hu, rfl⟩ := mem_carrier_kinkTangle.1 hp
      refine ⟨0, mem_univ _, ?_⟩
      show TangleB.proj (kinkCurve kinkEnd (kinkPar (Sum.inl (0, 0)))) = _
      rw [p0]
      rcases (proj_kinkEnd_mem_crossings_iff hu).1 hq with rfl | rfl
      · exact h1
      · rfl
  · exact fun i => ⟨(0, false), rfl, rfl, hout _, by
      show (kinkCurve kinkEnd 0).2.2 = 0
      rw [kinkCurve_of_ge _ (Or.inl (by norm_num))]⟩
  · rintro ⟨i, _ | _⟩ h
    · exact ⟨0, by rw [Subsingleton.elim i 0]; rfl⟩
    · have h' : (kinkCurve kinkEnd 1).2.2 = 0 := h
      rw [kinkCurve_of_ge _ (Or.inr (by norm_num))] at h'
      exact absurd h' one_ne_zero
  · exact fun i => ⟨(0, true), rfl, rfl, hout _, by
      show (kinkCurve kinkEnd 1).2.2 = 1
      rw [kinkCurve_of_ge _ (Or.inr (by norm_num))]⟩
  · rintro ⟨i, _ | _⟩ h
    · have h' : (kinkCurve kinkEnd 0).2.2 = 1 := h
      rw [kinkCurve_of_ge _ (Or.inl (by norm_num))] at h'
      exact absurd h' zero_ne_one
    · exact ⟨0, by rw [Subsingleton.elim i 0]; rfl⟩
  · have key : ∀ (d : (TangleB.PD.Example.curl true).Dart) (a b : ℝ), kinkPar d = a →
        kinkPar ((TangleB.PD.Example.curl true).edge d) = b → 0 ≤ a → a < b → b ≤ 1 →
        kinkCrossing ∉ Ioo a b → 1 - kinkCrossing ∉ Ioo a b → ∃ δ > 0,
          (Sum.inl 0 : Fin 1 ⊕ Fin 0) = Sum.inl 0 ∧
          kinkPar ((TangleB.PD.Example.curl true).edge d) = kinkPar d + δ ∧ ∀ θ ∈ Ioo 0 δ,
            TangleB.proj (kinkCurve kinkEnd (kinkPar d + θ)) ∉ (kinkTangle kinkEnd).crossings := by
      intro d a b ha hb h0 hab h1 hn hn'
      rw [ha, hb]
      refine ⟨b - a, by linarith, rfl, by ring, fun θ hθ hmem => ?_⟩
      have hθ' : a + θ ∈ Ioo a b := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      rcases (proj_kinkEnd_mem_crossings_iff ⟨by linarith [hθ'.1], by linarith [hθ'.2]⟩).1 hmem with
        h | h
      · exact hn (h ▸ hθ')
      · exact hn' (h ▸ hθ')
    have hj : ∀ c j, (TangleB.PD.Example.curlUp true).out (Sum.inl (c, j)) = true →
        j = 1 ∨ j = 2 := by decide
    rintro (⟨c, j⟩ | i | i) hd
    · rw [Subsingleton.elim c 0] at hd ⊢
      rcases hj 0 j hd with rfl | rfl
      · exact key _ kinkCrossing (1 - kinkCrossing) (p1 _) (p0 0) (by linarith [hc.1])
          (by linarith [hc.2]) (by linarith [hc.1]) (fun h => h.1.ne rfl) fun h => h.2.ne rfl
      · exact key _ (1 - kinkCrossing) 1 ((kinkPar_inl _ _).trans (if_pos (by decide))) rfl
          (by linarith [hc.2]) (by linarith [hc.1]) le_rfl (fun h => by linarith [h.1, hc.2])
          fun h => h.1.ne rfl
    · rw [Subsingleton.elim i 0]
      exact key _ 0 kinkCrossing rfl ((kinkPar_inl _ _).trans (if_neg (by decide))) le_rfl
        (by linarith [hc.1]) (by linarith [hc.2]) (fun h => h.2.ne rfl)
        fun h => by linarith [h.2, hc.2]
    · rw [hout] at hd
      cases hd
  · simp

/-- The diagram of the strand with a kink, with one mark on the loop and one on either side. -/
abbrev kinkCode : MarkedCode strandSigns where
  code := TangleB.PD.Example.curl true
  orientation := TangleB.PD.Example.curlUp true
  marking := ⟨fun _ => 1, fun _ => rfl, fun _ _ _ => one_pos, fun _ => 1⟩
  out_eq := by decide

/-- The parameters of the marks of the strand with a kink. -/
noncomputable def kinkMark : kinkCode.code.Dart → ℝ :=
  Sum.elim (fun x => if x.2 = 1 then 1 / 2 else 7 / 8) fun _ => 1 / 8

theorem kinkMark_inl (c : Fin 1) (j : ZMod 4) :
    kinkMark (Sum.inl (c, j)) = if j = 1 then 1 / 2 else 7 / 8 :=
  rfl

/-- The frame of the strand with a kink. -/
noncomputable def kinkFrame : Frame strandSigns where
  numArcs := 1
  numCircles := 0
  tangle := kinkTangle kinkEnd
  diagram := kinkCode
  place := Sum.elim (fun p => kinkCurve kinkEnd (if p.isLeft then 0 else 1))
    (Sum.elim (fun x => kinkCurve kinkEnd (kinkMark x.1)) fun x => x.1.elim0)
  isPlaced := by
    have hc := kinkCrossing_mem
    refine ⟨hasStraightEnds_kinkTangle, hasGenericProjection_kinkTangle.2 (by norm_num [kinkEnd]),
      fun j => j.elim0, _, _, Equiv.equivOfIsEmpty _ _, isMarking_kink, fun p => rfl, ?_,
      fun j => j.elim0⟩
    have key : ∀ (d : kinkCode.code.Dart) (hd : kinkCode.orientation.out d = true) (a : ℝ),
        kinkPar d = a → 0 ≤ a → a < kinkMark d → kinkMark d < 1 →
        kinkCrossing ∉ Ioc a (kinkMark d) → 1 - kinkCrossing ∉ Ioc a (kinkMark d) →
        ∃ θ : Fin 1 → ℝ, StrictMono θ ∧ ∀ r, 0 < θ r ∧
          kinkCurve kinkEnd (kinkMark d) = kinkCurve kinkEnd (kinkPar d + θ r) ∧
          kinkCurve kinkEnd (kinkPar d + θ r) ∈ TangleB.openBox 2 1 ∧ ∀ s ∈ Ioc 0 (θ r),
            TangleB.proj (kinkCurve kinkEnd (kinkPar d + s)) ∉ (kinkTangle kinkEnd).crossings := by
      intro d hd a ha h0 h1 h2 hn hn'
      rw [ha]
      refine ⟨fun _ => kinkMark d - a, Subsingleton.strictMono _, fun _ => ⟨by linarith, ?_, ?_,
        fun s hs hmem => ?_⟩⟩
      · rw [add_sub_cancel]
      · rw [add_sub_cancel]
        exact (kinkTangle kinkEnd).arc_mem_openBox 0 _ ⟨by linarith, h2⟩
      · have hs' : a + s ∈ Ioc a (kinkMark d) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        rcases (proj_kinkEnd_mem_crossings_iff ⟨by linarith [hs'.1], by linarith [hs'.2]⟩).1 hmem
          with h | h
        · exact hn (h ▸ hs')
        · exact hn' (h ▸ hs')
    have hj : ∀ c j, kinkCode.orientation.out (Sum.inl (c, j)) = true → j = 1 ∨ j = 2 := by decide
    rintro ⟨⟨c, j⟩ | i | i, hd⟩
    · rcases hj c j hd with rfl | rfl
      · have h1 := (kinkMark_inl c 1).trans (if_pos rfl)
        refine key _ hd kinkCrossing ((kinkPar_inl _ _).trans (if_neg (by decide)))
          (by linarith [hc.1]) ?_ ?_ (fun h => h.1.ne rfl) fun h => ?_
        · rw [h1]
          exact hc.2
        · rw [h1]
          norm_num
        · rw [h1] at h
          linarith [h.2, hc.2]
      · have h1 := (kinkMark_inl c 2).trans (if_neg (by decide))
        refine key _ hd (1 - kinkCrossing) ((kinkPar_inl _ _).trans (if_pos (by decide)))
          (by linarith [hc.2]) ?_ ?_ (fun h => ?_) fun h => h.1.ne rfl
        · rw [h1]
          linarith [hc.1]
        · rw [h1]
          norm_num
        · linarith [h.1, hc.2]
    · have h1 : kinkMark (Sum.inr (Sum.inl i)) = 1 / 8 := rfl
      refine key _ hd 0 rfl le_rfl ?_ ?_ (fun h => ?_) fun h => ?_
      · rw [h1]
        norm_num
      · rw [h1]
        norm_num
      · rw [h1] at h
        linarith [h.2, hc.1]
      · rw [h1] at h
        linarith [h.2, hc.2]
    · have h1 : kinkCode.orientation.out (Sum.inr (Sum.inr i)) = false := kinkCode.out_eq _
      exact absurd (h1.symm.trans hd) (by decide)
  loopDir_iff j := j.elim0

end FurtherTheorems.TangleMovie
