import Canon.Other.Proofs.Lemmas.Knot.Alexander.Piece
import Canon.Other.Proofs.Lemmas.Knot.Alexander.Recombine

/-!
# Cutting a sliced surface into pieces with standard caps

A piece of a sliced surface is closed off by a standard cap near each of its cut circles, deeper
for inner circles. A piece with a circle is recombined from the two pieces on the sides of an
innermost one, so all capped pieces are roundable once those without circles are.

## Main definitions

* `Canon.Alexander.Slicing.capped`

## Main results

* `Canon.Alexander.Slicing.isRoundable_capped`
* `Canon.Alexander.Slicing.capped_self`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon.Alexander.Slicing

variable {S : Set (ℂ × ℝ)} (D : Slicing S)

/-- The number of circles inside a circle. -/
def count (j : Fin D.numCircles) : ℕ := {k | D.Inside k j}.ncard

/-- The depth of the cap at a circle: smaller for outer circles. -/
def depth (j : Fin D.numCircles) : ℝ := D.width / 8 ^ (D.count j + 1)

/-- The chart of space in which a circle is the unit circle and its cap has the standard heights. -/
def cutChart (j : Fin D.numCircles) : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) where
  toEquiv :=
    { toFun := fun p => (D.chart j p.1, D.height j + D.depth j / 2 * p.2)
      invFun := fun p => ((D.chart j).symm p.1, (p.2 - D.height j) / (D.depth j / 2))
      left_inv := fun p => by
        have h : D.depth j / 2 ≠ 0 := by simp [depth, D.width_pos.ne']
        simp [h]
      right_inv := fun p => by
        have h : D.depth j / 2 ≠ 0 := by simp [depth, D.width_pos.ne']
        simp [mul_div_cancel₀ _ h] }
  contMDiff_toFun := (((D.chart j).contDiff.comp contDiff_fst).prodMk
    (contDiff_const.add (contDiff_const.mul contDiff_snd))).contMDiff
  contMDiff_invFun := (((D.chart j).symm.contDiff.comp contDiff_fst).prodMk
    ((contDiff_snd.sub contDiff_const).div_const _)).contMDiff

/-- A piece without the neighbourhoods of its cut circles. -/
def trimmed (T : Set (ℂ × ℝ)) : Set (ℂ × ℝ) :=
  {p | p ∈ T ∧ ∀ j, ¬ D.circle j ⊆ T → p ∉ D.collar j (Ioo (-D.depth j) (D.depth j))}

/-- The caps of a piece at a circle. -/
def caps (T : Set (ℂ × ℝ)) (j : Fin D.numCircles) : Set (ℂ × ℝ) :=
  {p | ¬ D.circle j ⊆ T ∧ ((D.upper j ⊆ T ∧ p ∈ D.cutChart j '' capBelow 2) ∨
    (D.lower j ⊆ T ∧ p ∈ D.cutChart j '' capAbove (-2)))}

/-- A piece closed off by caps at its cut circles. -/
def capped (T : Set (ℂ × ℝ)) : Set (ℂ × ℝ) := D.trimmed T ∪ ⋃ j, D.caps T j

variable {D} {T : Set (ℂ × ℝ)} {j k : Fin D.numCircles}

/-- An inner circle has fewer circles inside it. -/
lemma count_lt (h : D.Inside k j) : D.count k < D.count j :=
  Set.ncard_lt_ncard ⟨fun _ hm => Inside.trans hm h, fun hsub => Inside.irrefl k (hsub h)⟩
    (Set.toFinite _)

variable (D)

/-- Depths are positive. -/
lemma depth_pos (j : Fin D.numCircles) : 0 < D.depth j := div_pos D.width_pos (by positivity)

/-- Depths are at most an eighth of the width. -/
lemma depth_le (j : Fin D.numCircles) : 8 * D.depth j ≤ D.width := by
  rw [depth, mul_div_assoc', div_le_iff₀ (by positivity), pow_succ]
  nlinarith [D.width_pos, one_le_pow₀ (M₀ := ℝ) (a := 8) (n := D.count j) (by norm_num)]

variable {D}

/-- An inner circle is at least eight times as deep. -/
lemma depth_le_of_inside (h : D.Inside k j) : 8 * D.depth j ≤ D.depth k := by
  rw [depth, depth, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have hp : (8 : ℝ) ^ (D.count k + 2) ≤ 8 ^ (D.count j + 1) :=
    pow_le_pow_right₀ (by norm_num) (by have := count_lt h; omega)
  rw [pow_succ] at hp
  nlinarith [D.width_pos]

variable (D)

/-- The chart of a circle in coordinates. -/
lemma cutChart_apply (j : Fin D.numCircles) (p : ℂ × ℝ) :
    D.cutChart j p = (D.chart j p.1, D.height j + D.depth j / 2 * p.2) := rfl

/-- Collars in the chart of their circle are cylinders. -/
lemma mem_collar_cutChart {j : Fin D.numCircles} {I : Set ℝ} {p : ℂ × ℝ} :
    D.cutChart j p ∈ D.collar j I ↔ ‖p.1‖ = 1 ∧ D.depth j / 2 * p.2 ∈ I := by
  simp [cutChart_apply, collar]

/-- Where the caps at a circle lie. -/
lemma caps_bounds {T : Set (ℂ × ℝ)} {j : Fin D.numCircles} {p : ℂ × ℝ} (hp : p ∈ D.caps T j) :
    p.1 ∈ D.chart j '' closedBall 0 1 ∧
      |p.2 - D.height j| ∈ Icc (D.depth j / 2) (D.depth j) ∧
      (0 < p.2 - D.height j → D.upper j ⊆ T ∧ p ∈ D.cutChart j '' capBelow 2) ∧
      (p.2 - D.height j < 0 → D.lower j ⊆ T ∧ p ∈ D.cutChart j '' capAbove (-2)) ∧
      (|p.2 - D.height j| = D.depth j → p.1 ∈ D.chart j '' sphere 0 1) := by
  have hd := D.depth_pos j
  obtain ⟨-, ⟨hu, q, hq, rfl⟩ | ⟨hl, q, hq, rfl⟩⟩ := hp
  · obtain ⟨⟨h1, h2⟩, h3⟩ := mem_capBelow_bounds hq
    simp only [cutChart_apply, add_sub_cancel_left]
    have hpos : 0 < D.depth j / 2 * q.2 := mul_pos (by linarith) (by linarith)
    rw [abs_of_pos hpos]
    refine ⟨⟨q.1, mem_closedBall_zero_iff.2 h3, rfl⟩, ⟨by nlinarith, by nlinarith⟩,
      fun _ => ⟨hu, q, hq, rfl⟩, fun h => absurd h (not_lt.2 hpos.le), fun h => ⟨q.1, ?_, rfl⟩⟩
    have e : q.2 = 2 := by nlinarith
    rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, hq.2, e,
      sub_self, capProfile_of_nonpos le_rfl]
  · obtain ⟨⟨h1, h2⟩, h3⟩ := mem_capAbove_bounds hq
    simp only [cutChart_apply, add_sub_cancel_left]
    have hneg : D.depth j / 2 * q.2 < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    rw [abs_of_neg hneg]
    refine ⟨⟨q.1, mem_closedBall_zero_iff.2 h3, rfl⟩, ⟨by nlinarith, by nlinarith⟩,
      fun h => absurd h (not_lt.2 hneg.le), fun _ => ⟨hl, q, hq, rfl⟩, fun h => ⟨q.1, ?_, rfl⟩⟩
    have e : q.2 = -2 := by nlinarith
    rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, hq.2, e,
      sub_self, capProfile_of_nonpos le_rfl]

/-- The trimmed piece is compact. -/
lemma isCompact_trimmed (hT : D.Piece T) : IsCompact (D.trimmed T) := by
  refine D.isCompact.of_isClosed_subset (isClosed_of_closure_subset fun p hp => ?_)
    fun p hp => hT.subset hp.1
  have hout : ∀ k, ¬ D.circle k ⊆ T → p ∉ D.collar k (Ioo (-D.depth k) (D.depth k)) := by
    intro k hk hmem
    obtain ⟨N, hN, hNS⟩ := D.exists_open_collar (I := Ioo (-D.depth k) (D.depth k)) isOpen_Ioo
      (fun t ht => ⟨by linarith [ht.1, D.depth_le k, D.depth_pos k],
        by linarith [ht.2, D.depth_le k, D.depth_pos k]⟩) k
    obtain ⟨q, hqN, hq⟩ := mem_closure_iff.1 hp N hN (hNS.symm.subset hmem).2
    exact hq.2 k hk (hNS.subset ⟨hT.subset hq.1, hqN⟩)
  refine ⟨?_, hout⟩
  rcases hT.closure_subset (closure_mono (fun q hq => hq.1) hp) with h | h
  · exact h
  · obtain ⟨k, hk⟩ := mem_iUnion.1 h
    by_contra hpT
    refine hout k (fun h => hpT (h hk)) ⟨hk.1, ?_⟩
    rw [show p.2 - D.height k = 0 from hk.2]
    exact ⟨by linarith [D.depth_pos k], D.depth_pos k⟩

/-- The standard cap is compact. -/
lemma isCompact_capBelow (a : ℝ) : IsCompact (capBelow a) :=
  ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_Icc (a := a - 1) (b := a))).of_isClosed_subset
    ((isClosed_le continuous_snd continuous_const).inter (isClosed_eq (continuous_fst.norm.pow 2)
      (contDiff_capProfile.continuous.comp (continuous_const.sub continuous_snd))))
    fun _ hp => ⟨mem_closedBall_zero_iff.2 (mem_capBelow_bounds hp).2, (mem_capBelow_bounds hp).1⟩

/-- The caps at a circle are compact. -/
lemma isCompact_caps (T : Set (ℂ × ℝ)) (j : Fin D.numCircles) : IsCompact (D.caps T j) := by
  classical
  have h : IsCompact (capAbove (-2 : ℝ)) := by
    rw [← image_flipSnd_capBelow]
    exact (isCompact_capBelow 2).image flipSnd.continuous
  have e : D.caps T j =
      (if ¬ D.circle j ⊆ T ∧ D.upper j ⊆ T then D.cutChart j '' capBelow 2 else ∅) ∪
      (if ¬ D.circle j ⊆ T ∧ D.lower j ⊆ T then D.cutChart j '' capAbove (-2) else ∅) := by
    ext p
    simp only [caps, mem_ofPred_eq, mem_union]
    split_ifs <;> simp_all
  rw [e]
  refine IsCompact.union ?_ ?_ <;> split_ifs
  exacts [(isCompact_capBelow 2).image (D.cutChart j).continuous, isCompact_empty,
    h.image (D.cutChart j).continuous, isCompact_empty]

variable {D}

/-- A point on a trimmed piece and on a cap is on the rim. -/
lemma Piece.eq_of_mem_caps (hT : D.Piece T) {p : ℂ × ℝ} (hk : p ∈ D.caps T k)
    (hp : p ∈ D.trimmed T) : p ∈ D.collar k {D.depth k} ∪ D.collar k {-D.depth k} := by
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5, h6⟩ := D.caps_bounds hk
  have hw := D.width_pos
  have hband : |p.2 - D.level (D.circleLevel k)| ≤ D.width := by
    show |p.2 - D.height k| ≤ _
    linarith [D.depth_le k, D.depth_pos k]
  obtain ⟨m, hm, hpm⟩ := D.exists_collar (D.circleLevel_le k) (hT.subset hp.1) hband
  have hmh : D.height m = D.height k := by rw [height, hm, height]
  rcases eq_or_ne m k with rfl | hmk
  · have heq : |p.2 - D.height m| = D.depth m := by
      by_contra hne
      exact hp.2 m hk.1 ⟨hpm.1, abs_lt.1 (lt_of_le_of_ne h3 hne)⟩
    rcases (abs_eq (D.depth_pos m).le).1 heq with h | h
    · exact Or.inl ⟨hpm.1, h⟩
    · exact Or.inr ⟨hpm.1, h⟩
  · have hins := inside_of_mem_disc hm hmk hpm.1 h1
    have hbord : D.upper k ⊆ T ∨ D.lower k ⊆ T := by
      rcases lt_trichotomy (p.2 - D.height k) 0 with h | h | h
      · exact Or.inr (h5 h).1
      · rw [h, abs_zero] at h2
        linarith [D.depth_pos k]
      · exact Or.inl (h4 h).1
    refine absurd ⟨hpm.1, ?_⟩ (hp.2 m (hT.not_inside k m hk.1 hbord hins))
    rw [hmh]
    exact abs_lt.1 (by linarith [depth_le_of_inside hins, D.depth_pos k])

/-- Caps at different circles are disjoint. -/
lemma disjoint_caps {T' : Set (ℂ × ℝ)} (hjk : j ≠ k) :
    Disjoint (D.caps T j) (D.caps T' k) := disjoint_left.2 fun p hp hp' => by
  obtain ⟨h1, ⟨h2, h3⟩, -⟩ := D.caps_bounds hp
  obtain ⟨h1', ⟨h2', h3'⟩, -⟩ := D.caps_bounds hp'
  have hl : D.circleLevel j = D.circleLevel k := D.circleLevel_eq
    (show |p.2 - D.height j| ≤ D.width by linarith [D.depth_le j, D.depth_pos j])
    (show |p.2 - D.height k| ≤ D.width by linarith [D.depth_le k, D.depth_pos k])
  have hh : D.height j = D.height k := by rw [height, hl, height]
  rw [hh] at h2 h3
  by_cases h : D.Inside j k
  · linarith [depth_le_of_inside h, D.depth_pos k]
  by_cases h' : D.Inside k j
  · linarith [depth_le_of_inside h', D.depth_pos j]
  exact disjoint_left.1 (disjoint_disc hl hjk h h') h1' h1

/-- Around a circle only inner circles come near its closed disc. -/
lemma exists_margin (j : Fin D.numCircles) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ k, D.circleLevel k = D.circleLevel j → k ≠ j → ¬ D.Inside k j →
      ∀ x ∈ D.chart j '' closedBall 0 (1 + κ),
        x ∉ D.chart k '' sphere 0 1 ∧ (x ∈ D.chart k '' closedBall 0 1 → D.Inside j k) := by
  classical
  let F : Fin D.numCircles → Set ℂ := fun k =>
    if D.circleLevel k = D.circleLevel j ∧ k ≠ j ∧ ¬ D.Inside k j then
      (if D.Inside j k then D.chart k '' sphere 0 1 else D.chart k '' closedBall 0 1) else ∅
  have hF : ∀ k, IsCompact (F k) := fun k => by
    simp only [F]
    split_ifs
    exacts [(isCompact_sphere _ _).image (D.chart k).continuous,
      (isCompact_closedBall _ _).image (D.chart k).continuous, isCompact_empty]
  have hd : Disjoint (closedBall (0 : ℂ) 1) (D.chart j ⁻¹' ⋃ k, F k) := by
    refine disjoint_left.2 fun w hw hmem => ?_
    obtain ⟨k, hk⟩ := mem_iUnion.1 hmem
    simp only [F] at hk
    split_ifs at hk with hc hin
    · obtain ⟨p, hp, e⟩ := hk
      exact hc.2.2 (inside_of_mem_disc hc.1 hc.2.1 ⟨p, hp, e⟩ ⟨w, hw, rfl⟩)
    · exact disjoint_left.1 (disjoint_disc hc.1 hc.2.1 hc.2.2 hin) ⟨w, hw, rfl⟩ hk
    · exact hk
  obtain ⟨δ, hδ, hdd⟩ := hd.exists_cthickenings (isCompact_closedBall _ _)
    ((isCompact_iUnion hF).isClosed.preimage (D.chart j).continuous)
  refine ⟨δ, hδ, fun k hl hne hin x hx => ?_⟩
  obtain ⟨w, hw, rfl⟩ := hx
  have hwF : D.chart j w ∉ F k := fun h => by
    have hw' : w ∈ cthickening δ (closedBall (0 : ℂ) 1) := by
      rw [cthickening_closedBall hδ.le zero_le_one, add_comm]
      exact hw
    exact disjoint_left.1 hdd hw' (self_subset_cthickening _ (mem_iUnion.2 ⟨k, h⟩))
  simp only [F, hl, hne, hin, ne_eq, not_false_eq_true, and_self, if_true] at hwF
  by_cases hjk : D.Inside j k
  · exact ⟨by rwa [if_pos hjk] at hwF, fun _ => hjk⟩
  · rw [if_neg hjk] at hwF
    exact ⟨fun h => hwF (image_mono sphere_subset_closedBall h), fun h => absurd h hwF⟩

/-- The rest of a capped piece, without the caps at one circle. -/
def rest (D : Slicing S) (T : Set (ℂ × ℝ)) (j : Fin D.numCircles) : Set (ℂ × ℝ) :=
  D.trimmed T ∪ ⋃ k ∈ {k | k ≠ j}, D.caps T k

/-- The caps of one part are among those of the whole, away from the circle cut. -/
lemma caps_subset {T₁ : Set (ℂ × ℝ)} (hsub : T₁ ⊆ T)
    (hfull : ∀ k, k ≠ j → D.circle k ⊆ T → (D.upper k ⊆ T₁ ∨ D.lower k ⊆ T₁) → D.circle k ⊆ T₁)
    (hk : k ≠ j) : D.caps T₁ k ⊆ D.caps T k := fun p ⟨hc, h⟩ => by
  refine ⟨fun hcT => hc (hfull k hk hcT (h.imp And.left And.left)), ?_⟩
  exact h.imp (fun h => ⟨h.1.trans hsub, h.2⟩) fun h => ⟨h.1.trans hsub, h.2⟩

/-- A piece with a circle is recombined from the two sides of an innermost one. -/
theorem isRoundable_capped_step (hT : D.Piece T) (hj : D.circle j ⊆ T)
    (hmin : ∀ k, D.Inside k j → ¬ D.circle k ⊆ T) {T₁ T₂ : Set (ℂ × ℝ)} (h1 : D.Piece T₁)
    (h2 : D.Piece T₂) (hd : Disjoint T₁ T₂) (hU : T₁ ∪ T₂ = T \ D.circle j)
    (hu : D.upper j ⊆ T₁) (hl : D.lower j ⊆ T₂) (hR1 : IsRoundable (D.capped T₁))
    (hR2 : IsRoundable (D.capped T₂)) : IsRoundable (D.capped T) := by
  have hsub1 : T₁ ⊆ T := fun p hp => (hU.subset (Or.inl hp)).1
  have hsub2 : T₂ ⊆ T := fun p hp => (hU.subset (Or.inr hp)).1
  have hw := D.width_pos
  have hdj := D.depth_pos j
  have hdw := D.depth_le j
  have hall := hT.collar_subset_of_circle hj
  have hc1 : ¬ D.circle j ⊆ T₁ := fun h => by
    have hq : (D.chart j 1, D.height j) ∈ D.circle j := ⟨⟨1, by simp, rfl⟩, sub_self _⟩
    exact (hU.subset (Or.inl (h hq))).2 hq
  have hc2 : ¬ D.circle j ⊆ T₂ := fun h => by
    have hq : (D.chart j 1, D.height j) ∈ D.circle j := ⟨⟨1, by simp, rfl⟩, sub_self _⟩
    exact (hU.subset (Or.inr (h hq))).2 hq
  have hnl1 : ¬ D.lower j ⊆ T₁ := fun h => by
    have hq : (D.chart j 1, D.height j - D.width) ∈ D.lower j := ⟨⟨1, by simp, rfl⟩, by simp [hw]⟩
    exact disjoint_left.1 hd (h hq) (hl hq)
  have hnu2 : ¬ D.upper j ⊆ T₂ := fun h => by
    have hq : (D.chart j 1, D.height j + D.width) ∈ D.upper j := ⟨⟨1, by simp, rfl⟩, by simp [hw]⟩
    exact disjoint_left.1 hd (hu hq) (h hq)
  -- a circle of the piece lies wholly in one part
  have hside : ∀ k, k ≠ j → D.circle k ⊆ T → D.collar k (Icc (-D.width) D.width) ⊆ T₁ ∨
      D.collar k (Icc (-D.width) D.width) ⊆ T₂ := fun k hk hkT => by
    rcases h1.circle_or k with h | h
    · exact Or.inl (h1.collar_subset_of_circle h)
    · refine Or.inr (h2.collar_subset_of_circle fun p hp => ?_)
      refine (hU.symm.subset ⟨hkT hp, ?_⟩).resolve_left (disjoint_left.1 h hp)
      exact disjoint_left.1 (D.collar_disjoint (by simp [hw.le]) (by simp [hw.le]) hk) hp
  have hzero : ∀ {k} {p : ℂ × ℝ}, p ∈ D.circle k → p.2 - D.height k ∈ Icc (-D.width) D.width :=
    fun hp => by rw [show _ = (0 : ℝ) from hp.2]; exact ⟨by linarith, hw.le⟩
  have hup : ∀ k, (D.chart k 1, D.height k + D.width) ∈ D.upper k := fun k =>
    ⟨⟨1, by simp, rfl⟩, by simp [hw]⟩
  have hlo : ∀ k, (D.chart k 1, D.height k - D.width) ∈ D.lower k := fun k =>
    ⟨⟨1, by simp, rfl⟩, by simp [hw]⟩
  have hfull : ∀ {T₁ T₂ : Set (ℂ × ℝ)}, Disjoint T₁ T₂ →
      (∀ k, k ≠ j → D.circle k ⊆ T → D.collar k (Icc (-D.width) D.width) ⊆ T₁ ∨
        D.collar k (Icc (-D.width) D.width) ⊆ T₂) →
      ∀ k, k ≠ j → D.circle k ⊆ T → (D.upper k ⊆ T₁ ∨ D.lower k ⊆ T₁) → D.circle k ⊆ T₁ := by
    intro T₁ T₂ hd hs k hk hkT hbord
    refine fun p hp => ((hs k hk hkT).resolve_right fun h => ?_) ⟨hp.1, hzero hp⟩
    rcases hbord with hb | hb
    · exact disjoint_left.1 hd (hb (hup k)) (h ⟨(hup k).1, D.Ioc_subset_band (hup k).2⟩)
    · exact disjoint_left.1 hd (hb (hlo k)) (h ⟨(hlo k).1, D.Ico_subset_band (hlo k).2⟩)
  have hf1 := hfull hd hside
  have hf2 := hfull hd.symm fun k hk hkT => (hside k hk hkT).symm
  -- the trimmed parts
  have htrim : ∀ {T₁ : Set (ℂ × ℝ)}, T₁ ⊆ T → D.trimmed T₁ ⊆ D.trimmed T := fun hs p hp =>
    ⟨hs hp.1, fun k hk => hp.2 k fun h => hk (h.trans hs)⟩
  have hcut : D.trimmed T = D.trimmed T₁ ∪ D.collar j (Icc (-D.depth j) (D.depth j)) ∪
      D.trimmed T₂ := by
    refine Subset.antisymm (fun p hp => ?_) (union_subset (union_subset (htrim hsub1) fun p hp =>
      ⟨hall ⟨hp.1, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩, fun k hk hmem => ?_⟩)
      (htrim hsub2))
    · by_cases hpj : p ∈ D.collar j (Icc (-D.depth j) (D.depth j))
      · exact Or.inl (Or.inr hpj)
      have hpc : p ∉ D.circle j := fun h => hpj ⟨h.1, by
        rw [show p.2 - D.height j = 0 from h.2]; exact ⟨by linarith, hdj.le⟩⟩
      have hkey : ∀ {T₁ : Set (ℂ × ℝ)}, p ∈ T₁ →
          (∀ k, k ≠ j → D.circle k ⊆ T → (D.upper k ⊆ T₁ ∨ D.lower k ⊆ T₁) → D.circle k ⊆ T₁) →
          D.Piece T₁ → p ∈ D.trimmed T₁ := fun hp1 hf h1 => ⟨hp1, fun k hk hmem => by
        rcases eq_or_ne k j with rfl | hkj
        · exact hpj ⟨hmem.1, Ioo_subset_Icc_self hmem.2⟩
        by_cases hkT : D.circle k ⊆ T
        · have hI : p ∈ D.collar k (Icc (-D.width) D.width) := ⟨hmem.1,
            ⟨by linarith [hmem.2.1, D.depth_le k, D.depth_pos k],
              by linarith [hmem.2.2, D.depth_le k, D.depth_pos k]⟩⟩
          rcases lt_trichotomy (p.2 - D.height k) 0 with h | h | h
          · exact hk (hf k hkj hkT (Or.inr ((h1.lower_or k).resolve_right fun hd =>
              disjoint_left.1 hd ⟨hI.1, hI.2.1, h⟩ hp1)))
          · exact hk ((h1.circle_or k).resolve_right fun hd =>
              disjoint_left.1 hd ⟨hI.1, h⟩ hp1)
          · exact hk (hf k hkj hkT (Or.inl ((h1.upper_or k).resolve_right fun hd =>
              disjoint_left.1 hd ⟨hI.1, h, hI.2.2⟩ hp1)))
        · exact hp.2 k hkT hmem⟩
      rcases hU.symm.subset ⟨hp.1, hpc⟩ with h | h
      · exact Or.inl (Or.inl (hkey h hf1 h1))
      · exact Or.inr (hkey h hf2 h2)
    · refine disjoint_left.1 (D.collar_disjoint ?_ ?_ (fun e => hk (e ▸ hj) : j ≠ k)) hp hmem
      · exact fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · exact fun t ht => ⟨by linarith [ht.1, D.depth_le k, D.depth_pos k],
          by linarith [ht.2, D.depth_le k, D.depth_pos k]⟩
  have hcapU : ∀ k, k ≠ j → D.caps T k = D.caps T₁ k ∪ D.caps T₂ k := fun k hk => by
    refine Subset.antisymm (fun p ⟨hc, h⟩ => ?_)
      (union_subset (caps_subset hsub1 hf1 hk) (caps_subset hsub2 hf2 hk))
    have hd' : ∀ {I}, I ⊆ Icc (-D.width) D.width → D.collar k I ⊆ T → ∀ q ∈ D.collar k I,
        q ∈ T₁ ∪ T₂ := fun hI hs q hq => hU.symm.subset
      ⟨hs hq, disjoint_left.1 (D.collar_disjoint hI (by simp [hw.le]) hk) hq⟩
    have hn1 : ¬ D.circle k ⊆ T₁ := fun h => hc (h.trans hsub1)
    have hn2 : ¬ D.circle k ⊆ T₂ := fun h => hc (h.trans hsub2)
    rcases h with ⟨hb, hp⟩ | ⟨hb, hp⟩
    · rcases hd' D.Ioc_subset_band hb _ (hup k) with h | h
      · exact Or.inl ⟨hn1, Or.inl ⟨(h1.upper_or k).resolve_right fun hd =>
          disjoint_left.1 hd (hup k) h, hp⟩⟩
      · exact Or.inr ⟨hn2, Or.inl ⟨(h2.upper_or k).resolve_right fun hd =>
          disjoint_left.1 hd (hup k) h, hp⟩⟩
    · rcases hd' D.Ico_subset_band hb _ (hlo k) with h | h
      · exact Or.inl ⟨hn1, Or.inr ⟨(h1.lower_or k).resolve_right fun hd =>
          disjoint_left.1 hd (hlo k) h, hp⟩⟩
      · exact Or.inr ⟨hn2, Or.inr ⟨(h2.lower_or k).resolve_right fun hd =>
          disjoint_left.1 hd (hlo k) h, hp⟩⟩
  have hjT : D.caps T j = ∅ := eq_empty_of_forall_notMem fun p hp => hp.1 hj
  set χ := D.cutChart j
  have hcap1 : D.caps T₁ j = χ '' capBelow 2 := by
    ext p; simp [caps, hc1, hu, hnl1, χ]
  have hcap2 : D.caps T₂ j = χ '' capAbove (-2) := by
    ext p; simp [caps, hc2, hl, hnu2, χ]
  have hcapd : ∀ T, D.capped T = D.rest T j ∪ D.caps T j := fun T => by
    ext p
    simp only [capped, rest, mem_union, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · rintro (h | ⟨k, hk⟩)
      · exact Or.inl (Or.inl h)
      · exact (eq_or_ne k j).elim (fun e => Or.inr (e ▸ hk)) fun hne => Or.inl (Or.inr ⟨k, hne, hk⟩)
    · rintro ((h | ⟨k, -, hk⟩) | h)
      exacts [Or.inl h, Or.inr ⟨k, hk⟩, Or.inr ⟨j, h⟩]
  -- what the box sees of the whole
  obtain ⟨κ, hκ, hmargin⟩ := D.exists_margin j
  have hbox : ∀ p ∈ χ '' cutBox κ, p ∈ D.capped T →
      p ∈ D.collar j (Icc (-(5 * D.depth j / 2)) (5 * D.depth j / 2)) := by
    rintro _ ⟨⟨w, t⟩, ⟨hwb, ht⟩, rfl⟩ hp
    have hh : |D.depth j / 2 * t| ≤ 5 * D.depth j / 2 :=
      abs_le.2 ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    have hh' : |(χ (w, t)).2 - D.height j| ≤ 5 * D.depth j / 2 := by
      simpa [χ, cutChart_apply] using hh
    have hx : (χ (w, t)).1 ∈ D.chart j '' closedBall 0 (1 + κ) := ⟨w, hwb, rfl⟩
    rcases hp with hp | hp
    · obtain ⟨m, hm, hpm⟩ := D.exists_collar (D.circleLevel_le j) (hT.subset hp.1)
        (by show |_ - D.height j| ≤ _; linarith : |(χ (w, t)).2 - D.level _| ≤ D.width)
      have hmh : D.height m = D.height j := by rw [height, hm, height]
      rcases eq_or_ne m j with rfl | hmj
      · exact ⟨hpm.1, abs_le.1 hh'⟩
      by_cases hins : D.Inside m j
      · refine absurd ⟨hpm.1, ?_⟩ (hp.2 m (hmin m hins))
        rw [hmh]
        exact abs_lt.1 (by linarith [depth_le_of_inside hins])
      · exact absurd hpm.1 (hmargin m hm hmj hins _ hx).1
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hp
      obtain ⟨hk1, ⟨hk2, hk3⟩, hk4, hk5, -⟩ := D.caps_bounds hk
      have hlk : D.circleLevel k = D.circleLevel j := D.circleLevel_eq
        (show |(χ (w, t)).2 - D.height k| ≤ D.width by linarith [D.depth_le k, D.depth_pos k])
        (show |(χ (w, t)).2 - D.height j| ≤ D.width by linarith)
      have hkh : D.height k = D.height j := by rw [height, hlk, height]
      rcases eq_or_ne k j with rfl | hkj
      · exact absurd hj hk.1
      by_cases hins : D.Inside k j
      · rw [hkh] at hk2
        linarith [depth_le_of_inside hins]
      · refine absurd hj (hT.not_inside k j hk.1 ?_ ((hmargin k hlk hkj hins _ hx).2 hk1))
        rcases lt_trichotomy ((χ (w, t)).2 - D.height k) 0 with h | h | h
        · exact Or.inr (hk5 h).1
        · rw [h, abs_zero] at hk2
          linarith [D.depth_pos k]
        · exact Or.inl (hk4 h).1
  have hrsub : ∀ {T₁ : Set (ℂ × ℝ)}, T₁ ⊆ T → (∀ k, k ≠ j → D.caps T₁ k ⊆ D.caps T k) →
      D.rest T₁ j ⊆ D.capped T := fun hs hc => union_subset
    ((htrim hs).trans subset_union_left)
    (iUnion₂_subset fun k hk => (hc k hk).trans ((subset_iUnion _ k).trans subset_union_right))
  have hr1 := hrsub hsub1 fun k hk => caps_subset hsub1 hf1 hk
  have hr2 := hrsub hsub2 fun k hk => caps_subset hsub2 hf2 hk
  have hnotin : ∀ {T₁ : Set (ℂ × ℝ)}, ¬ D.circle j ⊆ T₁ →
      (∀ k, k ≠ j → D.caps T₁ k ⊆ D.caps T k) → ∀ p, p ∈ D.rest T₁ j →
      p.1 ∈ D.chart j '' sphere 0 1 → |p.2 - D.height j| ≤ 5 * D.depth j / 2 →
      D.depth j ≤ |p.2 - D.height j| ∧ p ∈ T₁ := by
    intro T₁ hc hsub p hp hpj hb
    rcases hp with hp | hp
    · refine ⟨?_, hp.1⟩
      by_contra hlt
      exact hp.2 j hc ⟨hpj, abs_lt.1 (not_le.1 hlt)⟩
    · obtain ⟨k, hkj, hk⟩ := mem_iUnion₂.1 hp
      have hk := hsub k hkj hk
      obtain ⟨hk1, ⟨hk2, hk3⟩, hk4, hk5, -⟩ := D.caps_bounds hk
      have hlk : D.circleLevel k = D.circleLevel j := D.circleLevel_eq
        (show |p.2 - D.height k| ≤ D.width by linarith [D.depth_le k, D.depth_pos k])
        (show |p.2 - D.height j| ≤ D.width by linarith)
      have hins := inside_of_mem_disc hlk.symm (Ne.symm hkj) hpj hk1
      refine absurd hj (hT.not_inside k j hk.1 ?_ hins)
      rcases lt_trichotomy (p.2 - D.height k) 0 with h | h | h
      · exact Or.inr (hk5 h).1
      · rw [h, abs_zero] at hk2
        linarith [D.depth_pos k]
      · exact Or.inl (hk4 h).1
  have hsubc1 : ∀ k, k ≠ j → D.caps T₁ k ⊆ D.caps T k := fun k => caps_subset hsub1 hf1
  have hsubc2 : ∀ k, k ≠ j → D.caps T₂ k ⊆ D.caps T k := fun k => caps_subset hsub2 hf2
  have hcoord : ∀ q : ℂ × ℝ, (χ q).2 - D.height j = D.depth j / 2 * q.2 := fun q => by
    simp [χ, cutChart_apply]
  -- the two halves in the box
  have hP : χ ⁻¹' D.rest T₁ j ∩ cutBox κ = cylinder (Icc 2 5) := by
    refine Subset.antisymm (fun q ⟨hq, hqb⟩ => ?_) fun q hq => ?_
    · obtain ⟨hx, ht⟩ := hbox _ ⟨q, hqb, rfl⟩ (hr1 hq)
      have h5 := abs_le.2 ht
      obtain ⟨hd', hT1⟩ := hnotin hc1 hsubc1 _ hq hx h5
      have hpos : 0 < (χ q).2 - D.height j := by
        by_contra hn
        rcases (not_lt.1 hn).lt_or_eq with h | h
        · exact disjoint_left.1 hd hT1 (hl ⟨hx, by linarith [ht.1], h⟩)
        · rw [h, abs_zero] at hd'
          linarith
      rw [abs_of_pos hpos, hcoord] at hd'
      rw [hcoord, mem_Icc] at ht
      refine ⟨?_, by nlinarith, by nlinarith [ht.2]⟩
      obtain ⟨w, hw', e⟩ := hx
      exact (D.chart j).injective e ▸ mem_sphere_zero_iff_norm.1 hw'
    · have hmem : χ q ∈ D.collar j (Icc (D.depth j) (5 * D.depth j / 2)) :=
        D.mem_collar_cutChart.2 ⟨hq.1, by nlinarith [hq.2.1], by nlinarith [hq.2.2]⟩
      refine ⟨Or.inl ⟨hu ⟨hmem.1, by linarith [hmem.2.1], by linarith [hmem.2.2]⟩,
        fun k hk hk' => ?_⟩, mem_closedBall_zero_iff.2 (by linarith [hq.1]),
        by linarith [hq.2.1], hq.2.2⟩
      rcases eq_or_ne k j with rfl | hkj
      · linarith [hk'.2.2, hmem.2.1]
      · refine disjoint_left.1 (D.collar_disjoint ?_ ?_ hkj) hk' hmem
        · exact fun t ht => ⟨by linarith [ht.1, D.depth_le k, D.depth_pos k],
            by linarith [ht.2, D.depth_le k, D.depth_pos k]⟩
        · exact fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hQ : χ ⁻¹' D.rest T₂ j ∩ cutBox κ = cylinder (Icc (-5) (-2)) := by
    refine Subset.antisymm (fun q ⟨hq, hqb⟩ => ?_) fun q hq => ?_
    · obtain ⟨hx, ht⟩ := hbox _ ⟨q, hqb, rfl⟩ (hr2 hq)
      have h5 := abs_le.2 ht
      obtain ⟨hd', hT2⟩ := hnotin hc2 hsubc2 _ hq hx h5
      have hneg : (χ q).2 - D.height j < 0 := by
        by_contra hn
        rcases (not_lt.1 hn).lt_or_eq with h | h
        · exact disjoint_left.1 hd (hu ⟨hx, h, by linarith [ht.2]⟩) hT2
        · rw [← h, abs_zero] at hd'
          linarith
      rw [abs_of_neg hneg, hcoord] at hd'
      rw [hcoord, mem_Icc] at ht
      refine ⟨?_, by nlinarith [ht.1], by nlinarith⟩
      obtain ⟨w, hw', e⟩ := hx
      exact (D.chart j).injective e ▸ mem_sphere_zero_iff_norm.1 hw'
    · have hmem : χ q ∈ D.collar j (Icc (-(5 * D.depth j / 2)) (-D.depth j)) :=
        D.mem_collar_cutChart.2 ⟨hq.1, by nlinarith [hq.2.1], by nlinarith [hq.2.2]⟩
      refine ⟨Or.inl ⟨hl ⟨hmem.1, by linarith [hmem.2.1], by linarith [hmem.2.2]⟩,
        fun k hk hk' => ?_⟩, mem_closedBall_zero_iff.2 (by linarith [hq.1]),
        hq.2.1, by linarith [hq.2.2]⟩
      rcases eq_or_ne k j with rfl | hkj
      · linarith [hk'.2.1, hmem.2.2]
      · refine disjoint_left.1 (D.collar_disjoint ?_ ?_ hkj) hk' hmem
        · exact fun t ht => ⟨by linarith [ht.1, D.depth_le k, D.depth_pos k],
            by linarith [ht.2, D.depth_le k, D.depth_pos k]⟩
        · exact fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- the halves are disjoint and compact
  have hrim : ∀ {A B : Set (ℂ × ℝ)}, D.Piece A → D.Piece B → A ⊆ T → Disjoint A B →
      (∀ k, k ≠ j → D.caps B k ⊆ D.caps T k) → ∀ p ∈ D.trimmed A, ∀ k, k ≠ j →
      p ∈ D.caps B k → False := by
    intro A B hA hB hAT hAB hsub p hp k hk hpk
    obtain ⟨-, -, hk4, hk5, -⟩ := D.caps_bounds hpk
    rcases hT.eq_of_mem_caps (hsub k hk hpk) (htrim hAT hp) with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have hy' : p.2 - D.height k = D.depth k := hy
      have hpos : 0 < p.2 - D.height k := by rw [hy']; exact D.depth_pos k
      exact disjoint_left.1 hAB hp.1 ((hk4 hpos).1
        ⟨hx, hpos, by linarith [D.depth_le k, D.depth_pos k]⟩)
    · have hy' : p.2 - D.height k = -D.depth k := hy
      have hneg : p.2 - D.height k < 0 := by linarith [D.depth_pos k]
      exact disjoint_left.1 hAB hp.1 ((hk5 hneg).1
        ⟨hx, by linarith [D.depth_le k, D.depth_pos k], hneg⟩)
  have hdisj : Disjoint (D.rest T₁ j) (D.rest T₂ j) := by
    refine disjoint_left.2 fun p hp hp' => ?_
    rcases hp with hp | hp <;> rcases hp' with hp' | hp'
    · exact disjoint_left.1 hd hp.1 hp'.1
    · obtain ⟨k, hk, hpk⟩ := mem_iUnion₂.1 hp'
      exact hrim h1 h2 hsub1 hd hsubc2 p hp k hk hpk
    · obtain ⟨k, hk, hpk⟩ := mem_iUnion₂.1 hp
      exact hrim h2 h1 hsub2 hd.symm hsubc1 p hp' k hk hpk
    · obtain ⟨k, hk, hpk⟩ := mem_iUnion₂.1 hp
      obtain ⟨m, -, hpm⟩ := mem_iUnion₂.1 hp'
      rcases eq_or_ne k m with rfl | hkm
      · obtain ⟨-, ⟨hk2, -⟩, hk4, hk5, -⟩ := D.caps_bounds hpk
        obtain ⟨-, -, hm4, hm5, -⟩ := D.caps_bounds hpm
        rcases lt_trichotomy (p.2 - D.height k) 0 with h | h | h
        · exact disjoint_left.1 hd ((hk5 h).1 (hlo k)) ((hm5 h).1 (hlo k))
        · rw [h, abs_zero] at hk2
          linarith [D.depth_pos k]
        · exact disjoint_left.1 hd ((hk4 h).1 (hup k)) ((hm4 h).1 (hup k))
      · exact disjoint_left.1 (disjoint_caps hkm) hpk hpm
  have hcpt : ∀ {T₁ : Set (ℂ × ℝ)}, D.Piece T₁ → IsCompact (χ ⁻¹' D.rest T₁ j) := fun h => by
    exact χ.toHomeomorph.isCompact_preimage.2 ((D.isCompact_trimmed h).union
      ((Set.toFinite _).isCompact_biUnion fun k _ => D.isCompact_caps _ k))
  have hround : ∀ {A : Set (ℂ × ℝ)}, IsRoundable A → IsRoundable (χ ⁻¹' A) := fun {A} hA => by
    refine IsRoundable.of_image χ ?_
    rwa [show χ '' (χ ⁻¹' A) = A from Surjective.image_preimage χ.surjective A]
  have key := isRoundable_union hκ (hcpt h1) (hcpt h2) (hdisj.preimage χ) hP hQ
    (by
      have := hround hR1
      rwa [hcapd, hcap1, preimage_union,
        show χ ⁻¹' (χ '' capBelow 2) = capBelow 2 from χ.injective.preimage_image _] at this)
    (by
      have := hround hR2
      rwa [hcapd, hcap2, preimage_union,
        show χ ⁻¹' (χ '' capAbove (-2)) = capAbove (-2) from χ.injective.preimage_image _] at this)
  have himage : χ '' cylinder (Icc (-2) 2) = D.collar j (Icc (-D.depth j) (D.depth j)) := by
    ext p
    obtain ⟨q, rfl⟩ : ∃ q, χ q = p := χ.surjective p
    rw [D.mem_collar_cutChart, show χ q ∈ χ '' cylinder (Icc (-2) 2) ↔ q ∈ cylinder (Icc (-2) 2)
      from χ.injective.mem_set_image]
    exact and_congr_right fun _ => ⟨fun h => ⟨by nlinarith [h.1], by nlinarith [h.2]⟩,
      fun h => ⟨by nlinarith [h.1], by nlinarith [h.2]⟩⟩
  convert key.image χ using 1
  have hsurj : ∀ A, χ '' (χ ⁻¹' A) = A := fun A => Surjective.image_preimage χ.surjective A
  rw [image_union, image_union, hsurj, hsurj, himage, hcapd T, hjT, union_empty]
  have hu' : (⋃ k ∈ {k | k ≠ j}, D.caps T k) =
      (⋃ k ∈ {k | k ≠ j}, D.caps T₁ k) ∪ ⋃ k ∈ {k | k ≠ j}, D.caps T₂ k := by
    simp only [← iUnion_union_distrib]
    exact iUnion₂_congr fun k hk => hcapU k hk
  rw [rest, rest, rest, hcut, hu']
  ac_rfl

/-- Capped pieces are roundable once those without circles are. -/
theorem isRoundable_capped (hterm : ∀ T, D.Piece T → (∀ j, ¬ D.circle j ⊆ T) →
    IsRoundable (D.capped T)) (hT : D.Piece T) : IsRoundable (D.capped T) := by
  classical
  suffices h : ∀ n T, D.Piece T → {j | D.circle j ⊆ T}.ncard = n → IsRoundable (D.capped T) from
    h _ T hT rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T hT hn
    by_cases hne : ∃ j, D.circle j ⊆ T
    · obtain ⟨j, hj, hmin⟩ := (Set.toFinite {j | D.circle j ⊆ T}).exists_minimalFor D.count _ hne
      have hmin' : ∀ k, D.Inside k j → ¬ D.circle k ⊆ T := fun k hk hkT =>
        (count_lt hk).not_ge (hmin hkT (count_lt hk).le)
      obtain ⟨T₁, T₂, h1, h2, hd, hU, hu, hl⟩ := hT.exists_split hj hmin'
      have hlt : ∀ {T'}, T' ⊆ T \ D.circle j → {k | D.circle k ⊆ T'}.ncard < n := fun h => by
        rw [← hn]
        refine Set.ncard_lt_ncard ⟨fun k hk p hp => (h (hk hp)).1, fun hsub => ?_⟩ (Set.toFinite _)
        have hq : (D.chart j 1, D.height j) ∈ D.circle j := ⟨⟨1, by simp, rfl⟩, sub_self _⟩
        exact (h (hsub hj hq)).2 hq
      exact isRoundable_capped_step hT hj hmin' h1 h2 hd hU hu hl
        (ih _ (hlt (hU ▸ subset_union_left)) T₁ h1 rfl)
        (ih _ (hlt (hU ▸ subset_union_right)) T₂ h2 rfl)
    · exact hterm T hT (not_exists.1 hne)

variable (D) in
/-- The whole surface needs no caps. -/
theorem capped_self : D.capped S = S := by
  have h : ∀ j, D.circle j ⊆ S := fun j => D.collar_subset (by simp [D.width_pos.le]) j
  ext p
  simp [capped, trimmed, caps, h]

end Canon.Alexander.Slicing

end
