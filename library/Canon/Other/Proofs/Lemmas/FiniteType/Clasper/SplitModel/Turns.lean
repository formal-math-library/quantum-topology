import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.SplitModel.Cut

/-!
# The components of a cut edge in the standard chain

The two cuts carry the new ovals onto the placed knots of the standard chain, keep the old turn in
the hole, and put the other old turn where the slam-dunk of the chain takes it back from.

## Main results

* `Canon.SplitModel.image_cutOval`, `Canon.SplitModel.image_cut_false`
* `Canon.SplitModel.exists_arm_of_moved`, `Canon.SplitModel.exists_arm_of_old`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon

namespace SplitModel

open UnknotTube (V contDiff_coord)
open Clasper

/-- The component through a new leaf, before it is moved. -/
def cutOval (b : Bool) : Set V := leafPlace b '' hairpin ∪ edgeTurn (!b) '' hairpin

theorem mem_cutOval_false {p : V} : p ∈ cutOval false ↔
    p 1 = 0 ∧ p 2 ^ 2 = ovalFactor (p 0) * (169 / 4 - (p 0 - 5) ^ 2) := by
  constructor
  · rintro (⟨q, ⟨hq, hb, hz⟩, rfl⟩ | ⟨q, ⟨hq, hb, hz⟩, rfl⟩)
    · refine ⟨by simp [leafPlace, edgeTurn, joinMap, hz], ?_⟩
      simp [leafPlace, edgeTurn, joinMap, hb, ← ovalFactor_mul hq, ovalFactor_symm]
      exact .inl (by ring)
    · refine ⟨by simp [edgeTurn, hz], ?_⟩
      simp [edgeTurn, hb, ovalFactor_mul hq]
  · rintro ⟨h1, h2⟩
    rcases le_or_gt (p 0) 6 with h | h
    · refine .inr ⟨!₂[p 0, p 2, 0], ⟨by simpa using h, by simp [h2, ovalFactor_mul h], by simp⟩, ?_⟩
      ext i; fin_cases i <;> simp [edgeTurn, h1]
    · refine .inl ⟨!₂[10 - p 0, -p 2, 0], ⟨by simp; linarith, ?_, by simp⟩, ?_⟩
      · simp [h2, ← ovalFactor_mul (show 10 - p 0 ≤ 6 by linarith), ovalFactor_symm]
        exact .inl (by ring)
      · ext i; fin_cases i <;> simp [leafPlace, edgeTurn, joinMap, h1]

theorem mem_cutOval_true {p : V} : p ∈ cutOval true ↔
    p 2 = 0 ∧ p 1 ^ 2 = ovalFactor (-(p 0)) * (169 / 4 - (p 0 + 5) ^ 2) := by
  have key : ∀ a : ℝ, ovalFactor (10 + a) = ovalFactor (-a) := fun a => by
    rw [← ovalFactor_symm (-a), sub_neg_eq_add]
  constructor
  · rintro (⟨q, ⟨hq, hb, hz⟩, rfl⟩ | ⟨q, ⟨hq, hb, hz⟩, rfl⟩)
    · refine ⟨by simp [leafPlace, edgeTurn, joinMap, hz], ?_⟩
      simp [leafPlace, edgeTurn, joinMap, hb, ← ovalFactor_mul hq]
      rw [ovalFactor_symm]
      ring
    · refine ⟨by simp [edgeTurn, hz], ?_⟩
      simp [edgeTurn, hb, ← ovalFactor_mul hq]
      exact .inl (by ring)
  · rintro ⟨h2, h1⟩
    rcases le_or_gt (-(p 0)) 6 with h | h
    · refine .inr ⟨!₂[-p 0, p 1, 0], ⟨by simp; linarith, ?_, by simp⟩, ?_⟩
      · simp [h1, ← ovalFactor_mul h]
        exact .inl (by ring)
      · ext i; fin_cases i <;> simp [edgeTurn, h2]
    · refine .inl ⟨!₂[10 + p 0, -p 1, 0], ⟨by simp; linarith, ?_, by simp⟩, ?_⟩
      · simp [h1, ← ovalFactor_mul (show 10 + p 0 ≤ 6 by linarith), key]
        exact .inl (by ring)
      · ext i; fin_cases i <;> simp [leafPlace, edgeTurn, joinMap, h2]

variable {η ε : ℝ}

/-- The new ovals are the placed knots of the chain. -/
theorem image_cutOval (hη : 0 < η) (hη' : η ≤ 1) (b : Bool) :
    cut η ε b '' cutOval b = place '' coreCircle (sweptTube η ∘ SlamDunk.pairTube b) := by
  cases b
  · rw [coreCircle_false]
    have main : ∀ a c : ℝ, c ^ 2 = ovalFactor a * (169 / 4 - (a - 5) ^ 2) →
        (2 / 13 * a + -10 / 13) ^ 2 + (4 * (circleFactor a * c)) ^ 2 = 1 ∧
          cut η ε false !₂[a, 0, c] =
            place !₂[2 / 13 * a + -10 / 13, 0, 4 * (circleFactor a * c)] := by
      intro a c hc
      have hpos := ovalFactor_pos a
      have he : (4 * (circleFactor a * c)) ^ 2 = 4 / 169 * (169 / 4 - (a - 5) ^ 2) := by
        rw [circleFactor, mul_pow, mul_pow, div_pow, Real.sq_sqrt hpos.le, hc]
        field_simp
        ring
      have hsum : (2 / 13 * a + -10 / 13) ^ 2 + (4 * (circleFactor a * c)) ^ 2 = 1 := by
        rw [he]; ring
      have ha : -3 / 2 ≤ a := by
        nlinarith [sq_nonneg (4 * (circleFactor a * c))]
      refine ⟨hsum, ?_⟩
      rw [place_eq (by simp) (by
        simp only [Matrix.cons_val]
        exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (2 / 13 * a + -10 / 13)]) (by norm_num))]
      ext i
      fin_cases i
      · simp [cut, cutAxis_false_eq (show -3 ≤ a by linarith)]
      · simp [cut]
      · simp [cut, cutZ, blend_eq_right (show (-4 : ℝ) < -3 by norm_num) (show -3 ≤ a by linarith)]
    apply Subset.antisymm
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨h1, h2⟩ := mem_cutOval_false.1 hp
      rw [show p = !₂[p 0, 0, p 2] by ext i; fin_cases i <;> simp [h1]]
      obtain ⟨hs, he⟩ := main _ _ h2
      exact ⟨_, ⟨by simp, by simpa using hs⟩, he.symm⟩
    · rintro _ ⟨q, ⟨h1, h02⟩, rfl⟩
      set a := 13 / 2 * q 0 + 5 with ha
      set c := q 2 / (4 * circleFactor a)
      have hcf := circleFactor_pos a
      have hc : c ^ 2 = ovalFactor a * (169 / 4 - (a - 5) ^ 2) := by
        have h : q 2 ^ 2 = 1 - q 0 ^ 2 := by linarith
        rw [div_pow, h, circleFactor, mul_pow, div_pow, Real.sq_sqrt (ovalFactor_pos a).le, ha]
        field_simp
        ring
      refine ⟨!₂[a, 0, c], mem_cutOval_false.2 ⟨by simp, by simpa using hc⟩, ?_⟩
      rw [(main a c hc).2]
      congr 1
      ext i
      fin_cases i
      · simp [ha]; ring
      · simp [h1]
      · simp [c]; field_simp
  · rw [coreCircle_true hη.ne']
    have main : ∀ a c : ℝ, c ^ 2 = ovalFactor (-a) * (169 / 4 - (a + 5) ^ 2) →
        (meridianFactor η a * c) ^ 2 = η ^ 2 * (1 - ovalParam a ^ 2) ∧
          cut η ε true !₂[a, c, 0] = place !₂[radius (ovalParam a), meridianFactor η a * c, 0] := by
      intro a c hc
      set u := 2 / 13 * a + 10 / 13 with hu
      have hpos := ovalFactor_pos (-a)
      have hsq : (meridianFactor η a * c) ^ 2 = η ^ 2 * (1 - ovalParam a ^ 2) := by
        rw [ovalParam, ← hu, ← holeQuot_mul u, meridianFactor, ← hu, mul_pow, mul_pow,
          Real.sq_sqrt (div_nonneg (holeQuot_mem u).1.le hpos.le), hc, hu]
        field_simp
        ring
      have hm : |meridianFactor η a * c| ≤ 1 := abs_le_of_sq_le_sq (by
        rw [hsq]; nlinarith [sq_nonneg (ovalParam a), mul_le_mul hη' hη' hη.le zero_le_one])
        zero_le_one
      have ha : a ≤ 3 / 2 := by
        have : 0 ≤ 169 / 4 - (a + 5) ^ 2 := nonneg_of_mul_nonneg_right (hc ▸ sq_nonneg c) hpos
        nlinarith
      refine ⟨hsq, ?_⟩
      rw [place_eq (by simpa using hm) (by simp)]
      ext i
      fin_cases i
      · simp [cut, cutAxis_true_eq (show a ≤ 3 by linarith)]
      · simp [cut, cutY, blend_eq_left (show (3 : ℝ) < 4 by norm_num) (show a ≤ 3 by linarith)]
      · simp [cut]
    apply Subset.antisymm
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨h2, h1⟩ := mem_cutOval_true.1 hp
      rw [show p = !₂[p 0, p 1, 0] by ext i; fin_cases i <;> simp [h2]]
      obtain ⟨hs, he⟩ := main _ _ h1
      exact ⟨_, ⟨by simp, ovalParam (p 0), by simp, by simpa using hs⟩, he.symm⟩
    · rintro _ ⟨q, ⟨h2, r, h0, h1⟩, rfl⟩
      have hr : r ∈ Icc (-1 : ℝ) 1 := abs_le.1 ((sq_le_one_iff_abs_le_one r).1 (by
        nlinarith [sq_nonneg (q 1), mul_pos hη hη]))
      obtain ⟨a, -, hu⟩ := intermediate_value_Icc (show (-23 / 2 : ℝ) ≤ 3 / 2 by norm_num)
        ((contDiff_holeShift.comp (by fun_prop : ContDiff ℝ ∞ fun a : ℝ => 2 / 13 * a + 10 / 13)
          ).continuous.continuousOn) (show r ∈ Icc _ _ from ⟨le_of_eq_of_le (by
            rw [comp_apply, holeShift_eq_self (.inl (by norm_num))]; norm_num) hr.1,
          le_of_le_of_eq hr.2 (by
            rw [comp_apply, holeShift_eq_self (.inr (by norm_num))]; norm_num)⟩)
      change ovalParam a = r at hu
      set c := q 1 / meridianFactor η a with hcd
      have hmf := meridianFactor_pos hη a
      have hc : c ^ 2 = ovalFactor (-a) * (169 / 4 - (a + 5) ^ 2) := by
        have hpos := ovalFactor_pos (-a)
        have hq := (holeQuot_mem (2 / 13 * a + 10 / 13)).1
        rw [hcd, div_pow, h1, ← hu, ovalParam, ← holeQuot_mul, meridianFactor, mul_pow,
          Real.sq_sqrt (div_nonneg hq.le hpos.le)]
        generalize holeQuot (2 / 13 * a + 10 / 13) = Q at hq ⊢
        field_simp
        ring
      refine ⟨!₂[a, c, 0], mem_cutOval_true.2 ⟨by simp, by simpa using hc⟩, ?_⟩
      rw [(main a c hc).2]
      congr 1
      ext i
      fin_cases i
      · simp [hu, h0]
      · simp [hcd]; field_simp
      · simp [h2]

theorem mem_turn_false {p : V} : p ∈ edgeTurn false '' hairpin ↔
    p 2 = 0 ∧ -6 ≤ p 0 ∧ p 1 ^ 2 = hairpinProfile (-(p 0)) := by
  constructor
  · rintro ⟨q, ⟨hq, hb, hz⟩, rfl⟩
    simp [edgeTurn, hz, hb]
    linarith
  · rintro ⟨h2, h0, h1⟩
    refine ⟨!₂[-p 0, p 1, 0], ⟨by simp; linarith, by simpa using h1, by simp⟩, ?_⟩
    ext i; fin_cases i <;> simp [edgeTurn, h2]

theorem mem_turn_true {p : V} : p ∈ edgeTurn true '' hairpin ↔
    p 1 = 0 ∧ p 0 ≤ 6 ∧ p 2 ^ 2 = hairpinProfile (p 0) := by
  constructor
  · rintro ⟨q, ⟨hq, hb, hz⟩, rfl⟩
    simpa [edgeTurn, hz, hb] using hq
  · rintro ⟨h1, h0, h2⟩
    refine ⟨!₂[p 0, p 2, 0], ⟨by simpa using h0, by simpa using h2, by simp⟩, ?_⟩
    ext i; fin_cases i <;> simp [edgeTurn, h1]

theorem turn_le {a c : ℝ} (h : c ^ 2 = hairpinProfile a) : -3 / 2 ≤ a ∧ |c| ≤ 1 := by
  refine ⟨?_, abs_le_of_sq_le_sq (by linarith [profile_le_one a]) zero_le_one⟩
  by_contra hlt
  rw [profile_eq_of_le (by linarith)] at h
  nlinarith [sq_nonneg c]

/-- The cut at the side of the hole keeps the old turn in it. -/
theorem image_cut_false (η ε : ℝ) :
    cut η ε false '' (edgeTurn false '' hairpin) = edgeTurn false '' hairpin := by
  have hy : ∀ p : V, p 0 ≤ 3 / 2 → cut η ε false p 1 = p 1 := fun p hp => by
    simp [cut, cutY, blend_eq_left (show (2 : ℝ) < 3 by norm_num) (show p 0 ≤ 2 by linarith)]
  have hax : ∀ a : ℝ, a ≤ 3 / 2 →
      cutAxis false a ≤ 3 / 2 ∧ hairpinProfile (-(cutAxis false a)) = hairpinProfile (-a) := by
    intro a ha
    have h := strictMono_cutAxis false
    have hid : ∀ x, 1 / 2 ≤ x → x ≤ 3 / 2 → cutAxis false x = x := fun x h1 h2 => by
      rw [cutAxis_false_eq (by linarith), axisMap_eq_hole (by linarith) (by linarith)]; ring
    refine ⟨le_of_le_of_eq (h.monotone ha) (hid _ (by norm_num) le_rfl), ?_⟩
    rcases le_or_gt (1 / 2) a with h1 | h1
    · rw [hid a h1 ha]
    · rw [profile_eq_one (a := -a) (by linarith), profile_eq_one]
      have := h h1
      rw [hid _ le_rfl (by norm_num)] at this
      linarith
  apply Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨h2, h0, h1⟩ := mem_turn_false.1 hp
    have ha : p 0 ≤ 3 / 2 := by linarith [(turn_le h1).1]
    refine mem_turn_false.2 ⟨by simp [cut, h2], ?_, ?_⟩
    · refine le_of_eq_of_le (cutAxis_eq_self (b := false) (by norm_num)).symm ?_
      simpa [cut] using (strictMono_cutAxis false).monotone h0
    · rw [hy p ha, h1, show cut η ε false p 0 = cutAxis false (p 0) by simp [cut], (hax _ ha).2]
  · intro p hp
    obtain ⟨h2, h0, h1⟩ := mem_turn_false.1 hp
    have ha : p 0 ≤ 3 / 2 := by linarith [(turn_le h1).1]
    obtain ⟨a, hIa, hae⟩ := intermediate_value_Icc (show (-6 : ℝ) ≤ 3 / 2 by norm_num)
      (contDiff_cutAxis false).continuous.continuousOn (show p 0 ∈ Icc _ _ from
        ⟨le_of_eq_of_le (cutAxis_eq_self (b := false) (by norm_num)) h0,
          le_of_le_of_eq ha (by
            rw [cutAxis_false_eq (by norm_num), axisMap_eq_hole (by norm_num) (by norm_num)]
            norm_num)⟩)
    refine ⟨!₂[a, p 1, 0], mem_turn_false.2 ⟨by simp, by simpa using hIa.1, ?_⟩, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← (hax a hIa.2).2, hae, h1]
    · ext i
      fin_cases i
      · simp [cut, hae]
      · simpa using hy !₂[a, p 1, 0] (by simpa using hIa.2)
      · simp [cut, h2]

/-- Inside the box the turn in the hole is the placed hairpin through the hole. -/
theorem mem_throughHairpin {q : V} (h : place q ∈ edgeTurn false '' hairpin) :
    q ∈ throughHairpin := by
  obtain ⟨h2, -, h1⟩ := mem_turn_false.1 h
  obtain ⟨ha, hc⟩ := turn_le h1
  have hk := ClaspModel.injective_clamp (b := 1) (B := 2) (by norm_num) (by norm_num)
  have hfix : ∀ t : ℝ, |t| ≤ 1 → ClaspModel.clamp 1 2 t = t := fun t =>
    (ClaspModel.clamp_props (by norm_num) (by norm_num) t).1
  have e2 : q 2 = 0 := by
    have : q 2 / 4 = 0 := hk (by rw [hfix 0 (by simp)]; simpa [place] using h2)
    linarith
  have e1 : place q 1 = q 1 := by
    have : q 1 = place q 1 := hk (by rw [hfix _ hc]; simp [place])
    exact this.symm
  refine ⟨e2, ?_⟩
  rw [← e1, h1, show place q 0 = axisMap (q 0) by simp [place]]
  have hX : q 0 ≤ -7 / 13 := strictMono_axisMap.le_iff_le.1 (by
    rw [axisMap_eq_hole (X := -7 / 13) (by norm_num) le_rfl]
    have : place q 0 = axisMap (q 0) := by simp [place]
    linarith)
  rcases le_or_gt (-9 / 13) (q 0) with h3 | h3
  · rw [axisMap_eq_hole h3 hX]
    congr 1
    ring
  · have := strictMono_axisMap h3
    rw [axisMap_eq_hole le_rfl (by norm_num)] at this
    rw [profile_eq_one (a := -axisMap (q 0)) (by linarith),
      profile_eq_one (a := -(13 * q 0 / 2 + 5)) (by linarith)]

/-- The relation between a point of a hairpin of the plane and its place. -/
theorem place_planePoint {u v : ℝ} (hv : |v| ≤ 1 / 2) :
    place (planePoint ⟨u, v⟩) = !₂[axisMap (8 * u), 0, 2 * v] := by
  rw [place_eq (by simp [planePoint]) (by simp [planePoint, abs_mul]; linarith)]
  ext i
  fin_cases i <;> simp [planePoint]
  ring

theorem abs_le_half {u v : ℝ} (h : v ^ 2 = armProfile u) : |v| ≤ 1 / 2 :=
  abs_le_of_sq_le_sq (by
    have : armProfile u = hairpinProfile (13 * u / 2 - 5) / 4 := rfl
    nlinarith [profile_le_one (13 * u / 2 - 5)]) (by norm_num)

theorem ovalParam_of_turn {a : ℝ} (h : -3 / 2 ≤ a) :
    ovalParam a = 2 / 13 * a + 10 / 13 ∧
      radius (ovalParam a) = 8 * (2 / 13 * a + 10 / 13) := by
  have e : ovalParam a = 2 / 13 * a + 10 / 13 := holeShift_eq_self (.inr (by linarith))
  exact ⟨e, by rw [e]; exact radius_eq_eight (by linarith)⟩

/-- A point of the moved turn is placed by a point of the moving hairpin, or is beyond the box. -/
theorem exists_arm_of_moved {p : V} (hp : p ∈ edgeTurn true '' hairpin) :
    cut η ε true p ∈ place '' arm 0 ∨
      cut η ε true p ∉ range place ∧ cut η ε true p ∈ edgeTurn true '' hairpin := by
  obtain ⟨h1, h0, h2⟩ := mem_turn_true.1 hp
  obtain ⟨ha, hc⟩ := turn_le h2
  have e : cut η ε true p = !₂[cutAxis true (p 0), 0, p 2] := by
    ext i
    fin_cases i
    · simp [cut]
    · simp [cut, h1]
    · simp [cut, cutZ, blend_eq_right (show (-3 : ℝ) < -2 by norm_num)
        (show -2 ≤ p 0 by linarith)]
  have hv : |p 2 / 2| ≤ 1 / 2 := by rw [abs_div, abs_two]; linarith
  have harm : ∀ u, (p 2 / 2) ^ 2 = armProfile u → axisMap (8 * u) = cutAxis true (p 0) →
      cut η ε true p ∈ place '' arm 0 := fun u h hx =>
    ⟨planePoint ⟨u, p 2 / 2⟩, ⟨_, by simpa using h, rfl⟩, by
      rw [place_planePoint hv, e, hx, mul_div_cancel₀ _ two_ne_zero]⟩
  rcases le_or_gt (p 0) 3 with h3 | h3
  · refine .inl (harm (2 / 13 * p 0 + 10 / 13) ?_ ?_)
    · rw [div_pow, h2, armProfile]
      ring_nf
    · rw [cutAxis_true_eq h3, (ovalParam_of_turn ha).2]
  · rw [profile_eq_one (by linarith)] at h2
    have hge := (strictMono_cutAxis true).monotone h3.le
    rw [cutAxis_true_eq le_rfl, (ovalParam_of_turn (by norm_num)).2] at hge
    by_cases hr : cut η ε true p ∈ range place
    · obtain ⟨q, hq⟩ := hr
      have hx : axisMap (q 0) = cutAxis true (p 0) := by
        simpa [place, e] using congrArg (fun v : V => v 0) hq
      refine .inl (harm (q 0 / 8) ?_
        (by rw [mul_div_cancel₀ _ (by norm_num : (8 : ℝ) ≠ 0)]; exact hx))
      rw [← hx] at hge
      have := strictMono_axisMap.le_iff_le.1 hge
      rw [div_pow, h2, armProfile_eq (by linarith)]
      norm_num
    · refine .inr ⟨hr, mem_turn_true.2 ⟨by simp [e], ?_, ?_⟩⟩
      · rw [e]
        refine le_of_le_of_eq ?_ (cutAxis_eq_self (b := true) (a := 6) (by norm_num))
        simpa using (strictMono_cutAxis true).monotone h0
      · have : axisMap (-32 / 13) ≤ cutAxis true (p 0) :=
          le_trans (strictMono_axisMap.monotone (by norm_num)) hge
        rw [axisMap_eq_far (by norm_num) le_rfl] at this
        rw [e]
        simp only [Matrix.cons_val, Matrix.cons_val_zero]
        rw [h2, profile_eq_one (a := cutAxis true (p 0)) (by linarith)]

/-- The placed moved hairpin lies on the old turn, and the placed moving one on the moved turn. -/
theorem place_arm_subset :
    place '' arm (-1) ⊆ edgeTurn true '' hairpin ∧
      place '' arm 0 ⊆ cut η ε true '' (edgeTurn true '' hairpin) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨_, ⟨⟨u, v⟩, hw, rfl⟩, rfl⟩
    simp only [mem_ofPred_eq, sub_neg_eq_add] at hw
    have hu := turn_le_of_mem hw
    rw [place_planePoint (abs_le_half hw)]
    refine mem_turn_true.2 ⟨by simp, by simp; linarith [(axisMap_mem (8 * u)).2], ?_⟩
    simp only [Matrix.cons_val, Matrix.cons_val_zero]
    rw [mul_pow, hw, armProfile]
    rcases le_or_gt u (-4 / 13) with h | h
    · rw [axisMap_eq_far (by linarith) (by linarith)]
      ring_nf
    · have := strictMono_axisMap (show -32 / 13 < 8 * u by linarith)
      rw [axisMap_eq_far (by norm_num) le_rfl] at this
      rw [profile_eq_one (a := axisMap (8 * u)) (by linarith), profile_eq_one (by linarith)]
      norm_num
  · rintro _ ⟨_, ⟨⟨u, v⟩, hw, rfl⟩, rfl⟩
    simp only [mem_ofPred_eq, sub_zero] at hw
    have hu := turn_le_of_mem hw
    rw [place_planePoint (abs_le_half hw)]
    have mk : ∀ a, cutAxis true a = axisMap (8 * u) → -3 / 2 ≤ a → a ≤ 6 →
        hairpinProfile a = 4 * armProfile u →
        (!₂[axisMap (8 * u), 0, 2 * v] : V) ∈ cut η ε true '' (edgeTurn true '' hairpin) := by
      intro a he hlo hhi hprof
      refine ⟨!₂[a, 0, 2 * v], mem_turn_true.2 ⟨by simp, by simpa using hhi, ?_⟩, ?_⟩
      · simp only [Matrix.cons_val, Matrix.cons_val_zero]
        rw [mul_pow, hw, hprof]
        ring
      · ext i
        fin_cases i
        · simp [cut, he]
        · simp [cut]
        · simp [cut, cutZ, blend_eq_right (show (-3 : ℝ) < -2 by norm_num)
            (show -2 ≤ a by linarith)]
    rcases le_or_gt u (16 / 13) with h | h
    · refine mk (13 * u / 2 - 5) ?_ (by linarith) (by linarith) (by rw [armProfile]; ring)
      rw [cutAxis_true_eq (by linarith), (ovalParam_of_turn (by linarith)).2]
      congr 1
      ring
    · obtain ⟨a, ha, he⟩ := intermediate_value_Icc (show (3 : ℝ) ≤ 4 by norm_num)
        (contDiff_cutAxis true).continuous.continuousOn
        (show axisMap (8 * u) ∈ Icc _ _ from ⟨by
          rw [cutAxis_true_eq le_rfl, (ovalParam_of_turn (by norm_num)).2]
          exact strictMono_axisMap.monotone (by linarith), by
          rw [cutAxis_eq_self (b := true) (by norm_num)]
          linarith [(axisMap_mem (8 * u)).2]⟩)
      refine mk a he (by linarith [ha.1]) (by linarith [ha.2]) ?_
      rw [profile_eq_one (by linarith [ha.1]), armProfile_eq (by linarith)]
      norm_num

/-- A point of the old turn is placed by a point of the moved hairpin, or is beyond the box and on
the moved turn. -/
theorem exists_arm_of_old {p : V} (hp : p ∈ edgeTurn true '' hairpin) :
    p ∈ place '' arm (-1) ∨ p ∉ range place ∧ p ∈ cut η ε true '' (edgeTurn true '' hairpin) := by
  obtain ⟨h1, h0, h2⟩ := mem_turn_true.1 hp
  obtain ⟨ha, hc⟩ := turn_le h2
  have hv : |p 2 / 2| ≤ 1 / 2 := by rw [abs_div, abs_two]; linarith
  have hfar : axisMap (-48 / 13) = -3 / 2 := by
    rw [axisMap_eq_far le_rfl (by norm_num)]; norm_num
  have hmem : ∀ X, axisMap X = p 0 → p ∈ place '' arm (-1) := by
    intro X hX
    refine ⟨planePoint ⟨X / 8, p 2 / 2⟩, ⟨_, ?_, rfl⟩, ?_⟩
    · simp only [mem_ofPred_eq, sub_neg_eq_add]
      have hX0 : -48 / 13 ≤ X := strictMono_axisMap.le_iff_le.1 (by rw [hfar, hX]; exact ha)
      rw [div_pow, h2, armProfile, ← hX]
      rcases le_or_gt X (-32 / 13) with h | h
      · rw [axisMap_eq_far hX0 h]
        ring_nf
      · have := strictMono_axisMap h
        rw [axisMap_eq_far (by norm_num) le_rfl] at this
        rw [profile_eq_one (a := axisMap X) (by linarith), profile_eq_one (by linarith)]
        norm_num
    · rw [place_planePoint hv]
      ext i
      fin_cases i <;> simp [h1]
      · rw [mul_div_cancel₀ _ (by norm_num : (8 : ℝ) ≠ 0), hX]
      · ring
  by_cases hr : p ∈ range place
  · obtain ⟨q, rfl⟩ := hr
    exact .inl (hmem (q 0) (by simp [place]))
  by_cases h : p 0 < cutAxis true 3
  · refine .inl ?_
    rw [cutAxis_true_eq le_rfl, (ovalParam_of_turn (by norm_num)).2] at h
    obtain ⟨X, -, hX⟩ := intermediate_value_Icc
      (show (-48 / 13 : ℝ) ≤ 8 * (2 / 13 * 3 + 10 / 13) by norm_num)
      contDiff_axisMap.continuous.continuousOn (show p 0 ∈ Icc _ _ from
        ⟨le_of_eq_of_le hfar ha, h.le⟩)
    exact hmem X hX
  · refine .inr ⟨hr, ?_⟩
    push Not at h
    obtain ⟨a, ha', he⟩ := intermediate_value_Icc (show (3 : ℝ) ≤ 6 by norm_num)
      (contDiff_cutAxis true).continuous.continuousOn (show p 0 ∈ Icc _ _ from
        ⟨h, le_of_le_of_eq h0 (cutAxis_eq_self (b := true) (by norm_num)).symm⟩)
    have hp0 : -1 / 2 ≤ p 0 := by
      refine le_trans ?_ h
      rw [cutAxis_true_eq le_rfl, (ovalParam_of_turn (by norm_num)).2]
      refine le_of_eq_of_le ?_ (strictMono_axisMap.monotone
        (show -32 / 13 ≤ 8 * (2 / 13 * (3 : ℝ) + 10 / 13) by norm_num))
      rw [axisMap_eq_far (by norm_num) le_rfl]
      norm_num
    refine ⟨!₂[a, 0, p 2], mem_turn_true.2 ⟨by simp, by simpa using ha'.2, ?_⟩, ?_⟩
    · simp only [Matrix.cons_val, Matrix.cons_val_zero]
      rw [h2, profile_eq_one hp0, profile_eq_one (a := a) (by linarith [ha'.1])]
    · ext i
      fin_cases i
      · simp [cut, he]
      · simp [cut, h1]
      · simp [cut, cutZ, blend_eq_right (show (-3 : ℝ) < -2 by norm_num)
          (show -2 ≤ a by linarith [ha'.1])]

/-- The open set in which a new component has its plane in the planes of its two charts. -/
def cutWindow : Bool → Set V
  | false => {p | -3 < p 0 ∧ p 0 < 13 ∧ |p 1| < 2 ∧ |p 2| < 2 ∧ 1 / 4 < p 0 ^ 2 + p 2 ^ 2 ∧
      1 / 4 < (10 - p 0) ^ 2 + p 2 ^ 2}
  | true => {p | -13 < p 0 ∧ p 0 < 3 ∧ |p 1| < 2 ∧ |p 2| < 2 ∧ 1 / 4 < p 0 ^ 2 + p 1 ^ 2 ∧
      1 / 4 < (10 + p 0) ^ 2 + p 1 ^ 2}

theorem isOpen_cutWindow (b : Bool) : IsOpen (cutWindow b) := by
  have c := fun i : Fin 3 => (contDiff_coord i).continuous
  cases b
  · exact (isOpen_lt continuous_const (c 0)).inter ((isOpen_lt (c 0) continuous_const).inter
      ((isOpen_lt (c 1).abs continuous_const).inter ((isOpen_lt (c 2).abs continuous_const).inter
      ((isOpen_lt continuous_const (((c 0).pow 2).add ((c 2).pow 2))).inter
        (isOpen_lt continuous_const (((continuous_const.sub (c 0)).pow 2).add ((c 2).pow 2)))))))
  · exact (isOpen_lt continuous_const (c 0)).inter ((isOpen_lt (c 0) continuous_const).inter
      ((isOpen_lt (c 1).abs continuous_const).inter ((isOpen_lt (c 2).abs continuous_const).inter
      ((isOpen_lt continuous_const (((c 0).pow 2).add ((c 1).pow 2))).inter
        (isOpen_lt continuous_const (((continuous_const.add (c 0)).pow 2).add ((c 1).pow 2)))))))

theorem cutOval_subset_window (b : Bool) : cutOval b ⊆ cutWindow b := by
  obtain ⟨W, -, hsub, hbox, -, -⟩ := exists_goodSet
  rintro p (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
  all_goals
    obtain ⟨-, h1, -, hr⟩ := hbox q (hsub hq)
    have h0 := neg_three_half_le_of_mem hq
    obtain ⟨h6, -, hz⟩ := hq
    cases b <;> simp [cutWindow, leafPlace, edgeTurn, joinMap, hz, h1] <;>
      and_intros <;> nlinarith [sq_nonneg (q 1)]

/-- The planes of a new component in the window lie in the planes of its two charts. -/
theorem mem_planes {b : Bool} {p : V} (hp : p ∈ cutWindow b)
    (h : p (bif b then 2 else 1) = 0) :
    p ∈ leafPlace b '' framingPlane ∪ edgeTurn (!b) '' framingPlane := by
  cases b
  · obtain ⟨hlo, hhi, h1, h2, hr, hr'⟩ := hp
    change p 1 = 0 at h
    rw [abs_lt] at h2
    rcases le_or_gt (p 0) 6 with h6 | h6
    · refine .inr ⟨!₂[p 0, p 2, 0], ⟨⟨?_, ?_, ?_⟩, by simp, by simpa using hr.le⟩, ?_⟩
      · simpa using And.intro hlo.le h6
      · simpa using And.intro h2.1.le h2.2.le
      · simp
      · ext i; fin_cases i <;> simp [edgeTurn, h]
    · refine .inl ⟨!₂[10 - p 0, -p 2, 0], ⟨⟨?_, ?_, ?_⟩, by simp, by simpa using hr'.le⟩, ?_⟩
      · simp; constructor <;> linarith
      · simp; constructor <;> linarith
      · simp
      · ext i; fin_cases i <;> simp [leafPlace, edgeTurn, joinMap, h]
  · obtain ⟨hlo, hhi, h1, h2, hr, hr'⟩ := hp
    change p 2 = 0 at h
    rw [abs_lt] at h1
    rcases le_or_gt (-(p 0)) 6 with h6 | h6
    · refine .inr ⟨!₂[-p 0, p 1, 0], ⟨⟨?_, ?_, ?_⟩, by simp, by simpa using hr.le⟩, ?_⟩
      · simp; constructor <;> linarith
      · simpa using And.intro h1.1.le h1.2.le
      · simp
      · ext i; fin_cases i <;> simp [edgeTurn, h]
    · refine .inl ⟨!₂[10 + p 0, -p 1, 0], ⟨⟨?_, ?_, ?_⟩, by simp, by simpa using hr'.le⟩, ?_⟩
      · simp; constructor <;> linarith
      · simp; constructor <;> linarith
      · simp
      · ext i; fin_cases i <;> simp [leafPlace, edgeTurn, joinMap, h]

end SplitModel

end Canon
