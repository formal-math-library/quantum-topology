import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.PoincareStar.Gauge
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.PoincareStar.Star

/-!
# Potentials of the ovalSides.gauges along the longitudes of the twisted star

On the plane of an oval, beside it, the ovalSides.gauges have a potential. Going round the oval of a
node
the discs of a leaf and of two further parts of ovals of nodes are crossed, whose labels cancel.
Going round the oval of a leaf the disc of a node is crossed once, and at the twist the disc of
the leaf itself once in the opposite sense.

## Main results

* `Canon.PoincareStar.exists_potential_beside`
-/

noncomputable section

open Set Topology Filter

namespace Canon.PoincareStar

open Clasper ClasperModels
open UnknotTube (V)

/-- In the coordinates of an oval, positive inside it. -/
def planeSide (p : V) : ℝ := ovalSq (p 0) - p 1 ^ 2

theorem continuous_planeSide : Continuous planeSide :=
  (continuous_ovalSq.comp (PiLp.continuous_apply 2 _ 0)).sub (by fun_prop)

/-- The points of the plane of the oval near it and off it. -/
def beside : Set V := {p | p 2 = 0 ∧ planeSide p ≠ 0 ∧ |planeSide p| < 1 / 4}

/-- The oval. -/
theorem mem_oval_iff {p : V} : p ∈ widen '' roundOval ↔ p 2 = 0 ∧ planeSide p = 0 := by
  have hg := ovalFactor_pos (p 0)
  have key : ovalFactor (p 0) * (169 / 4 - (p 0 - 5) ^ 2) = ovalSq (p 0) := by
    rcases le_total (p 0) 5 with h | h
    · rw [ovalFactor_mul (by linarith), ovalSq_of_le (by linarith)]
    · rw [← ovalSq_mirror, ovalSq_of_le (by linarith), ← ovalFactor_mul (a := 10 - p 0)
        (by linarith), ovalFactor_symm]
      ring
  have hsq : ((√(ovalFactor (p 0)))⁻¹ * p 1) ^ 2 = p 1 ^ 2 / ovalFactor (p 0) := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hg.le]; ring
  rw [show widen '' roundOval = widen.symm ⁻¹' roundOval from
    widen.toEquiv.image_eq_preimage_symm _]
  show (!₂[p 0, (√(ovalFactor (p 0)))⁻¹ * p 1, p 2] : V) ∈ roundOval ↔ _
  simp only [roundOval, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, hsq, planeSide, sub_eq_zero, ← key]
  rw [and_congr_right_iff]
  intro _
  rw [← eq_sub_iff_add_eq', div_eq_iff hg.ne', eq_comm, mul_comm]

theorem beside_bounds {p : V} (hp : p ∈ beside) :
    (p 0 = 0 → 3 / 4 < p 1 ^ 2 ∧ p 1 ^ 2 < 5 / 4) ∧
      (p 1 = 0 → -7 / 4 < p 0 ∧ p 0 < -1 ∨ 11 < p 0 ∧ p 0 < 47 / 4) := by
  obtain ⟨-, -, h⟩ := hp
  rw [abs_lt] at h
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · simp only [planeSide, h0, ovalSq_zero] at h
    constructor <;> linarith
  · simp only [planeSide, h1, zero_pow two_ne_zero, sub_zero] at h
    have hb := mem_Icc_of_lt_ovalSq (by norm_num) h.1
    by_cases ha : p 0 < -1
    · exact .inl ⟨by linarith [hb.1], ha⟩
    · refine .inr ⟨lt_of_not_ge fun h' => ?_, by linarith [hb.2]⟩
      linarith [half_le_ovalSq (not_lt.1 ha) h']

/-! ### The oval of a node -/

/-- The potential beside the oval of a node. -/
def nodePotential (j : Fin 3) (p : V) : Equiv.Perm (Fin 5) :=
  if 0 < p 0 then (if 0 < p 1 then negLabel (j + 1) * posLabel j else negLabel (j + 1)) else 1

theorem nodeTurn_apply_add (j : Fin 3) (p : V) :
    nodeTurn j p j = p 0 ∧ nodeTurn j p (j + 1) = p 1 ∧ nodeTurn j p (j + 2) = p 2 := by
  simp [nodeTurn]

theorem nodePotential_eventually (j : Fin 3) {p : V} (hp : p ∈ beside) :
    ∀ᶠ q in 𝓝[beside] p, nodePotential j q =
      nodePotential j p * ovalSides.labelAt (nodeTurn j p) (octant (nodeTurn j q)) := by
  obtain ⟨hb0, hb1⟩ := beside_bounds hp
  obtain ⟨x0, x1, x2⟩ := nodeTurn_apply_add j p
  rw [hp.1] at x2
  have hcont : ContinuousAt (nodeTurn j) p := (ClasperModels.nodeTurnEquiv
      j).continuous.continuousAt
  have e : ∀ j : Fin 3, j + 1 + 1 = j + 2 ∧ j + 1 + 2 = j ∧ j + 2 + 1 = j := by decide
  have hsign : ∀ {i : Fin 3}, p i ≠ 0 → ∀ᶠ q in 𝓝[beside] p, (0 < q i ↔ 0 < p i) := fun {i} hi => by
    filter_upwards [eventually_octant_eq (f := id) nhdsWithin_le_nhds continuousAt_id hi] with q hq
    simpa [octant] using hq
  have hplane : ∀ {q : V}, q ∈ beside → octant (nodeTurn j q) (j + 2) =
      octant (nodeTurn j p) (j + 2) := fun {q} hq => by
    simp only [octant, (nodeTurn_apply_add j q).2.2, x2, hq.1]
  have h3 : ∀ (j i : Fin 3), i = j ∨ i = j + 1 ∨ i = j + 2 := by decide
  rcases eq_or_ne (p 0) 0 with h0 | h0
  · obtain ⟨hlo, hhi⟩ := hb0 h0
    have h1 : p 1 ≠ 0 := fun h => by rw [h] at hlo; norm_num at hlo
    have habs : |p 1| < 6 / 5 := abs_lt_of_sq_lt_sq (by norm_num; linarith) (by norm_num)
    rw [abs_lt] at habs
    filter_upwards [self_mem_nhdsWithin, hsign h1,
      eventually_octant_eq (f := nodeTurn j) nhdsWithin_le_nhds hcont (k := j + 1)
        (by rwa [x1])] with q hq hs1 ho1
    rw [ovalSides.labelAt_of_near j (x0.trans h0) fun i hi => by
      rcases (h3 j i).resolve_left hi with rfl | rfl
      exacts [ho1, hplane hq]]
    have hstep : ovalSides.step j (nodeTurn j p) (octant (nodeTurn j p) (j + 1)) =
        if 0 < p 1 then posLabel (j + 1) else negLabel (j + 1) := by
      have hn : 0 < nodeSide j (nodeTurn j p) := by
        simp only [nodeSide, x1, x2]
        have hF : 0 < ovalSq (p 1) := by
          rcases le_total (-1) (p 1) with h | h
          · linarith [half_le_ovalSq h (by linarith)]
          · rw [ovalSq_of_le_neg_one h]; linarith
        simpa using hF
      have hl : ¬ 0 < leafSide j (nodeTurn j p) := fun h => by
        simp only [leafSide, x2, x1, zero_sub] at h
        linarith [sq_nonneg (p 1), ovalSq_of_le_neg_one (show (-10 : ℝ) ≤ -1 by norm_num)]
      simp only [Sides.step, ovalSides_node, ovalSides_leaf, if_pos hn, if_neg hl, mul_one, octant,
          x1]
      split_ifs with h <;> simp [h]
    rw [hstep]
    simp only [nodePotential, h0, lt_irrefl, if_false, one_mul, octant,
      (nodeTurn_apply_add j q).1, decide_eq_true_eq, hs1]
    by_cases hq0 : 0 < q 0
    · simp only [if_pos hq0]
      split_ifs
      · exact (mul_inv_eq_one.1 (label_longitude j))
      · rfl
    · simp [hq0]
  · rcases eq_or_ne (p 1) 0 with h1 | h1
    · filter_upwards [self_mem_nhdsWithin, hsign h0,
        eventually_octant_eq (f := nodeTurn j) nhdsWithin_le_nhds hcont (k := j)
          (by rwa [x0])] with q hq hs0 ho0
      rw [ovalSides.labelAt_of_near (j + 1) (x1.trans h1) fun i hi => by
        rcases h3 j i with rfl | rfl | rfl
        exacts [ho0, absurd rfl hi, hplane hq]]
      have hn : ¬ 0 < nodeSide (j + 1) (nodeTurn j p) := fun h => by
        simp only [nodeSide, (e j).1, (e j).2.1, x2, x0, ovalSq_zero] at h
        rcases hb1 h1 with ⟨-, ha⟩ | ⟨ha, -⟩ <;> nlinarith
      have hstep : ovalSides.step (j + 1) (nodeTurn j p) (octant (nodeTurn j p) (j + 1 + 1)) =
          if 0 < p 0 then posLabel j else 1 := by
        simp only [Sides.step, ovalSides_node, ovalSides_leaf, if_neg hn, one_mul, leafSide,
            (e j).1, (e j).2.1, x2, x0]
        rcases hb1 h1 with ⟨-, ha⟩ | ⟨ha, ha'⟩
        · rw [if_neg (not_lt.2 (by linarith : p 0 ≤ 0)), if_neg fun h => ?_]
          rw [zero_pow two_ne_zero, sub_zero] at h
          linarith [(mem_Icc_of_lt_ovalSq le_rfl h).1]
        · rw [if_pos (show (0 : ℝ) < p 0 by linarith), if_pos]
          rw [zero_pow two_ne_zero, sub_zero]
          linarith [half_le_ovalSq (show (-1 : ℝ) ≤ p 0 - 10 by linarith) (by linarith)]
      rw [hstep]
      simp only [nodePotential, h1, lt_irrefl, if_false, octant, (nodeTurn_apply_add j q).2.1,
        decide_eq_true_eq, hs0]
      split_ifs <;> simp
    · filter_upwards [self_mem_nhdsWithin, hsign h0, hsign h1,
        eventually_octant_eq (f := nodeTurn j) nhdsWithin_le_nhds hcont (k := j) (by rwa [x0]),
        eventually_octant_eq (f := nodeTurn j) nhdsWithin_le_nhds hcont (k := j + 1)
          (by rwa [x1])] with q hq hs0 hs1 ho0 ho1
      rw [show octant (nodeTurn j q) = octant (nodeTurn j p) from funext fun i => by
        rcases h3 j i with rfl | rfl | rfl
        exacts [ho0, ho1, hplane hq], ovalSides.labelAt_octant, mul_one]
      simp only [nodePotential, hs0, hs1]

/-! ### The oval of a leaf -/

/-- The potential beside the oval of a leaf. -/
def leafPotential (j : Fin 3) (p : V) : Equiv.Perm (Fin 5) :=
  if p 0 < 0 then
    if twistAngle (p 1 / p 0) < (if 0 < planeSide p then 2 * Real.pi else Real.pi) then posLabel j
    else 1
  else if 0 < p 1 then posLabel j else 1

theorem starChart_apply (j : Fin 3) (q : V) :
    starChart j.succ q j = 20 - q 0 ∧ starChart j.succ q (j + 1) = q 2 ∧
      starChart j.succ q (j + 2) = q 1 := by
  rw [starChart_succ]
  simp [nodeTurn]

/-- Left of the axis of the leaf, the disc is where the radius is less than at the hairpin. -/
theorem planeSide_pos_iff {p : V} (ha : p 0 < 0) (ht : |p 1 / p 0| < 1 / 2) :
    (0 < planeSide p ↔ planeU p < 0) ∧ (planeSide p < 0 ↔ 0 < planeU p) := by
  set t := p 1 / p 0 with h
  have hb : p 1 = t * p 0 := by rw [h, div_mul_cancel₀ _ ha.ne]
  have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith [sq_abs t, abs_nonneg t]
  have hH := hairAt_le ht2
  have hH' := neg_three_half_le_hairAt t
  have he := hairAt_eq t
  have hlog₁ : planeU p < 0 ↔ hairAt t < p 0 := by
    rw [planeU, ← h, Real.log_neg_iff (div_pos_of_neg_of_neg ha (hairAt_neg _)),
      div_lt_one_of_neg (hairAt_neg _)]
  have hlog₂ : 0 < planeU p ↔ p 0 < hairAt t := by
    rw [planeU, ← h, Real.log_pos_iff (div_pos_of_neg_of_neg ha (hairAt_neg _)).le,
      one_lt_div_of_neg (hairAt_neg _)]
  rw [hlog₁, hlog₂]
  rcases le_or_gt (p 0) (-1) with h1 | h1
  · simp only [planeSide, ovalSq_of_le_neg_one h1, hb, mul_pow]
    refine ⟨⟨fun hh => ?_, fun hh => ?_⟩, ⟨fun hh => ?_, fun hh => ?_⟩⟩ <;>
      nlinarith [sq_nonneg t, mul_nonneg (sq_nonneg t) (neg_nonneg.2 ha.le),
        mul_nonneg (sq_nonneg t) (neg_nonneg.2 (hairAt_neg t).le)]
  · have hpos : 0 < planeSide p := by
      have h₂ := half_le_ovalSq h1.le (by linarith)
      simp only [planeSide, hb, mul_pow]
      nlinarith [mul_le_mul ht2 (show p 0 ^ 2 ≤ 1 by nlinarith) (sq_nonneg _) (by norm_num)]
    exact ⟨iff_of_true hpos (by linarith), iff_of_false (by linarith) (by linarith)⟩

theorem leafPotential_eventually_right (j : Fin 3) {p : V} (hp : p ∈ beside) (ha : 0 ≤ p 0) :
    ∀ᶠ q in 𝓝[beside] p, leafPotential j q = leafPotential j p *
      ovalSides.labelAt (starChart j.succ (twist (1 : ℤ) p))
          (octant (starChart j.succ (twist (1 : ℤ) q))) := by
  obtain ⟨hb0, hb1⟩ := beside_bounds hp
  have c0 : Continuous fun q : V => q 0 := PiLp.continuous_apply 2 _ 0
  have c1 : Continuous fun q : V => q 1 := PiLp.continuous_apply 2 _ 1
  have hfix : ∀ᶠ q in 𝓝[beside] p, twist (1 : ℤ) q = q ∧
      leafPotential j q = if 0 < q 1 then posLabel j else 1 := by
    rcases ha.lt_or_eq with h | h
    · filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const c0).mem_nhds h)]
        with q hq
      exact ⟨twist_eq_self 1 (.inl (le_of_lt hq)), if_neg (not_lt.2 (le_of_lt hq))⟩
    · have hlo := (hb0 h.symm).1
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt c0.neg (continuous_const.mul
        c1.abs)).mem_nhds (show -p 0 < 4 * |p 1| by
          rw [← h, neg_zero]
          have : p 1 ≠ 0 := fun h' => by rw [h'] at hlo; norm_num at hlo
          positivity))] with q hq
      refine ⟨twist_eq_self 1 (.inr (le_of_lt hq)), ?_⟩
      by_cases hq0 : q 0 < 0
      · have hq' : -q 0 < 4 * |q 1| := hq
        rw [leafPotential, if_pos hq0]
        have h1 : q 1 ≠ 0 := fun h => by rw [h] at hq'; simp at hq'; linarith
        rcases h1.lt_or_gt with h1 | h1
        · rw [abs_of_neg h1] at hq'
          rw [twistAngle_of_ge (by rw [le_div_iff_of_neg hq0]; linarith),
            if_neg (not_lt.2 h1.le), if_neg]
          split_ifs <;> linarith [Real.pi_pos]
        · rw [abs_of_pos h1] at hq'
          rw [twistAngle_of_le (by rw [div_le_iff_of_neg hq0]; linarith), if_pos h1, if_pos]
          split_ifs <;> linarith [Real.pi_pos]
      · rw [leafPotential, if_neg hq0]
  obtain ⟨hpf, hpp⟩ := hfix.self_of_nhdsWithin hp
  rw [hpf, hpp]
  obtain ⟨x0, x1, x2⟩ := starChart_apply j p
  rw [hp.1] at x1
  have hcont : ContinuousAt (starChart j.succ) p :=
    (continuous_const.add (starLinear j.succ).continuous).continuousAt
  have e : ∀ j : Fin 3, j + 2 + 1 = j ∧ j + 2 + 2 = j + 1 := by decide
  have h3 : ∀ (j i : Fin 3), i = j ∨ i = j + 1 ∨ i = j + 2 := by decide
  have hup : p 0 < 47 / 4 := by
    have := hp.2.2
    rw [abs_lt, planeSide] at this
    linarith [(mem_Icc_of_lt_ovalSq (x := p 0) (c := -1 / 4) (by norm_num)
      (by nlinarith [sq_nonneg (p 1)])).2]
  have hj : starChart j.succ p j ≠ 0 := by rw [x0]; linarith
  have hplane : ∀ {q : V}, q ∈ beside → octant (starChart j.succ q) (j + 1) =
      octant (starChart j.succ p) (j + 1) := fun {q} hq => by
    simp only [octant, (starChart_apply j q).2.1, x1, hq.1]
  rcases eq_or_ne (p 1) 0 with h1 | h1
  · filter_upwards [self_mem_nhdsWithin, hfix,
      eventually_octant_eq (f := starChart j.succ) nhdsWithin_le_nhds hcont hj] with q hq hqf ho0
    rw [hqf.1, hqf.2, ovalSides.labelAt_of_near (j + 2) (x2.trans h1) fun i hi => by
      rcases h3 j i with rfl | rfl | rfl
      exacts [ho0, hplane hq, absurd rfl hi]]
    rcases hb1 h1 with ⟨-, h⟩ | ⟨hl, -⟩
    · linarith
    have hn : 0 < nodeSide (j + 2) (starChart j.succ p) := by
      simp only [nodeSide, (e j).1, (e j).2, x0, x1, zero_pow two_ne_zero, sub_zero]
      linarith [half_le_ovalSq (x := 20 - p 0) (by linarith) (by linarith)]
    have hls : ¬ 0 < leafSide (j + 2) (starChart j.succ p) := fun h => by
      simp only [leafSide, (e j).1, (e j).2, x0, x1, zero_sub] at h
      linarith [sq_nonneg (20 - p 0), ovalSq_of_le_neg_one (show (-10 : ℝ) ≤ -1 by norm_num)]
    simp only [Sides.step, ovalSides_node, ovalSides_leaf, if_pos hn, if_neg hls, mul_one, h1,
        lt_irrefl, if_false, one_mul,
      (e j).1, octant, x0, (starChart_apply j q).2.2, decide_eq_true_eq,
      decide_eq_true (show 0 < 20 - p 0 by linarith), cond_true]
  · filter_upwards [self_mem_nhdsWithin, hfix,
      eventually_octant_eq (f := id) nhdsWithin_le_nhds continuousAt_id (a := p) (k := 1) h1,
      eventually_octant_eq (f := starChart j.succ) nhdsWithin_le_nhds hcont hj,
      eventually_octant_eq (f := starChart j.succ) nhdsWithin_le_nhds hcont (k := j + 2)
        (by rwa [x2])] with q hq hqf hs1 ho0 ho2
    rw [hqf.1, hqf.2, show octant (starChart j.succ q) = octant (starChart j.succ p) from
      funext fun i => by
        rcases h3 j i with rfl | rfl | rfl
        exacts [ho0, hplane hq, ho2], ovalSides.labelAt_octant, mul_one]
    simp only [octant, id, decide_eq_decide] at hs1
    simp only [hs1]

theorem leafPotential_eventually_left (j : Fin 3) {p : V} (hp : p ∈ beside) (ha : p 0 < 0) :
    ∀ᶠ q in 𝓝[beside] p, leafPotential j q = leafPotential j p *
      ovalSides.labelAt (starChart j.succ (twist (1 : ℤ) p))
          (octant (starChart j.succ (twist (1 : ℤ) q))) := by
  have c0 : Continuous fun q : V => q 0 := PiLp.continuous_apply 2 _ 0
  have hTc : ContinuousAt (twist (1 : ℤ)) p := (contDiffAt_twist 1 (.inl ha.ne)).continuousAt
  -- the image of a point of the plane
  have himg : ∀ {q : V}, q ∈ beside → q 0 < 0 → twist (1 : ℤ) q = twistFormula (1 : ℤ) q ∧
      twistFormula (1 : ℤ) q 2 / 3 = planeU q * Real.sin (twistAngle (q 1 / q 0)) ∧
      planeU (twistFormula (1 : ℤ) q) = planeU q * Real.cos (twistAngle (q 1 / q 0)) := by
    intro q hq h
    obtain ⟨-, -, hu, hv⟩ := twistFormula_coords (1 : ℤ) q
    refine ⟨by rw [twist, if_pos h], ?_, ?_⟩
    · rw [hv, hq.1]; simp
    · rw [hu, hq.1]; simp
  obtain ⟨hP, hPv, hPu⟩ := himg hp ha
  obtain ⟨hn, hPt, -, -⟩ := twistFormula_coords (1 : ℤ) p
  set P := twistFormula (1 : ℤ) p with hPdef
  set x := starChart j.succ P
  obtain ⟨x0, x1, x2⟩ : x j = 20 - P 0 ∧ x (j + 1) = P 2 ∧ x (j + 2) = P 1 := starChart_apply j P
  have hj : x j ≠ 0 := by rw [x0]; linarith
  have hxj : (20 : ℝ) < x j := by rw [x0]; linarith
  have e : ∀ j : Fin 3, j + 1 + 1 = j + 2 ∧ j + 1 + 2 = j ∧ j + 2 + 1 = j ∧ j + 2 + 2 = j + 1 := by
    decide
  have hno : ∀ {c : ℝ}, ¬ 0 < ovalSq c - x j ^ 2 := fun {c} h => by
    nlinarith [ovalSq_le_one c]
  -- only the disc of the leaf is met beyond the box of its edge
  have hlabel : ∀ s : Fin 3 → Bool, IsNear x s → ovalSides.labelAt x s =
      if x (j + 1) = 0 ∧ 0 < planeSide P ∧ s (j + 1) then posLabel j else 1 := by
    intro s hs
    have hstep2 : ∀ σ, x (j + 2) = 0 → ovalSides.step (j + 2) x σ = 1 := fun σ h => by
      have hn' : ¬ 0 < nodeSide (j + 2) x := fun h' => by
        simp only [nodeSide, (e j).2.2.1] at h'
        have hF : (0 : ℝ) < ovalSq (x j) := by linarith [sq_nonneg (x (j + 2 + 2))]
        linarith [(mem_Icc_of_lt_ovalSq le_rfl hF).2]
      have hl' : ¬ 0 < leafSide (j + 2) x := by
        simp only [leafSide, (e j).2.2.1]
        exact hno
      simp [Sides.step, ovalSides_node, ovalSides_leaf, if_neg hn', if_neg hl']
    have hstep1 : ∀ σ, x (j + 1) = 0 →
        ovalSides.step (j + 1) x σ = if 0 < planeSide P then posLabel j else 1 := fun σ h => by
      have hn' : ¬ 0 < nodeSide (j + 1) x := by
        simp only [nodeSide, (e j).2.1]
        exact hno
      simp only [Sides.step, ovalSides_node, ovalSides_leaf, if_neg hn', one_mul, leafSide, (e j).1,
          (e j).2.1, x0, x2, planeSide]
      rw [show 20 - P 0 - 10 = 10 - P 0 by ring, ovalSq_mirror]
      exact if_congr Iff.rfl rfl rfl
    have hoct : ∀ i, x i = 0 → octant x i = false := fun i h => by simp [octant, h]
    have h3 : ∀ (j i : Fin 3), i = j ∨ i = j + 1 ∨ i = j + 2 := by decide
    let s₁ := Function.update (octant x) (j + 1) (s (j + 1))
    have hs₁ : IsNear x s₁ := fun i hi => by
      by_cases h : i = j + 1
      · subst h; simp only [s₁, Function.update_self]; exact hs _ hi
      · simp [s₁, Function.update_of_ne h]
    have h₁ : ovalSides.labelAt x s₁ = if x (j + 1) = 0 ∧ 0 < planeSide P ∧ s (j + 1) then posLabel
        j
        else 1 := by
      by_cases hc : x (j + 1) = 0
      · rw [ovalSides.labelAt_of_near (j + 1) hc fun i hi => Function.update_of_ne hi _ _, hstep1 _
            hc]
        simp only [s₁, Function.update_self, hc, true_and]
        cases s (j + 1) <;> simp
      · rw [show s₁ = octant x from Function.update_eq_self_iff.2 (hs _ hc),
            ovalSides.labelAt_octant,
          if_neg fun h => hc h.1]
    have hne : j + 1 ≠ j + 2 := (by decide : ∀ j : Fin 3, j + 1 ≠ j + 2) j
    have hs_eq : s = Function.update s₁ (j + 2) (s (j + 2)) := funext fun i => by
      rcases h3 j i with rfl | rfl | rfl
      · have h1 := (by decide : ∀ i : Fin 3, i ≠ i + 1 ∧ i ≠ i + 2) i
        simp [s₁, hs i hj, h1.1, h1.2]
      · simp [s₁, hne]
      · simp
    rw [← h₁, hs_eq]
    by_cases hc : x (j + 2) = 0 ∧ s (j + 2) = true
    · have hf : s₁ (j + 2) = false := by
        simp [s₁, hne.symm, hoct _ hc.1]
      rw [hc.2, ovalSides.labelAt_update hs₁ (j + 2) hc.1 hf, hstep2 _ hc.1, mul_one]
    · have : Function.update s₁ (j + 2) (s (j + 2)) = s₁ := by
        refine Function.update_eq_self_iff.2 ?_
        simp only [s₁, Function.update_of_ne hne.symm]
        by_cases h : x (j + 2) = 0
        · rw [hoct _ h]; simpa [h] using hc
        · exact hs _ h
      rw [this]
  have hTP : ContinuousAt (fun q => starChart j.succ (twist (1 : ℤ) q)) p :=
    (continuous_const.add (starLinear j.succ).continuous).continuousAt.comp hTc
  have hnear : ∀ᶠ q in 𝓝[beside] p, IsNear x (octant (starChart j.succ (twist (1 : ℤ) q))) := by
    have h : ∀ i, ∀ᶠ q in 𝓝[beside] p, x i ≠ 0 →
        octant (starChart j.succ (twist (1 : ℤ) q)) i = octant x i := fun i => by
      by_cases hi : x i = 0
      · exact Eventually.of_forall fun q h => absurd hi h
      · have h' : starChart j.succ (twist (1 : ℤ) p) = x := by rw [hP]
        filter_upwards [eventually_octant_eq (f := fun q => starChart j.succ (twist (1 : ℤ) q))
          nhdsWithin_le_nhds hTP (k := i) (by rw [h']; exact hi)] with q hq _
        rwa [h'] at hq
    filter_upwards [eventually_all.2 h] with q hq using hq
  have ht_c : ContinuousAt (fun q : V => q 1 / q 0) p :=
    ((PiLp.continuous_apply 2 _ 1).continuousAt.div c0.continuousAt ha.ne)
  have hφ : ContinuousAt (fun q : V => twistAngle (q 1 / q 0)) p :=
    contDiff_twistAngle.continuous.continuousAt.comp ht_c
  have hside : ∀ᶠ q in 𝓝[beside] p, (0 < planeSide q ↔ 0 < planeSide p) := by
    rcases hp.2.1.lt_or_gt with h | h
    · filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_planeSide continuous_const).mem_nhds h)] with q hq
      exact iff_of_false (not_lt.2 (le_of_lt hq)) (not_lt.2 h.le)
    · filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_const continuous_planeSide).mem_nhds h)] with q hq
      exact iff_of_true hq h
  have hleft : ∀ᶠ q in 𝓝[beside] p, q 0 < 0 :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt c0 continuous_const).mem_nhds ha)
  set φ := twistAngle (p 1 / p 0) with hφdef
  have hmem := twistAngle_mem_Icc (p 1 / p 0)
  rcases le_or_gt (|p 1 / p 0|) (1 / 4) with ht | ht
  swap
  · -- outside the twist nothing is crossed
    filter_upwards [self_mem_nhdsWithin, hleft, hnear, hside,
      mem_nhdsWithin_of_mem_nhds (ht_c.abs.eventually (lt_mem_nhds ht)),
      mem_nhdsWithin_of_mem_nhds (ht_c.eventually (Metric.ball_mem_nhds _ (show (0 : ℝ) < 1 / 4 by
        norm_num)))] with q hq hq0 hqn hqs hqt hqb
    rw [hP, hlabel _ hqn]
    have hsin : Real.sin (twistAngle (q 1 / q 0)) = 0 ∧ twistAngle (q 1 / q 0) = φ := by
      rw [Real.dist_eq, abs_lt] at hqb
      rcases le_abs'.1 hqt.le with h | h <;> rcases le_abs'.1 ht.le with h' | h'
      · rw [hφdef, twistAngle_of_le (by linarith), twistAngle_of_le (by linarith)]; simp
      · linarith
      · linarith
      · rw [hφdef, twistAngle_of_ge h, twistAngle_of_ge h']; simp
    have hc : octant (starChart j.succ (twist (1 : ℤ) q)) (j + 1) = false := by
      obtain ⟨hQ, hQv, -⟩ := himg hq hq0
      rw [hsin.1, mul_zero] at hQv
      simp only [octant, (starChart_apply j _).2.1, hQ, decide_eq_false_iff_not, not_lt]
      exact ((div_eq_zero_iff.1 hQv).resolve_right three_ne_zero).le
    simp only [hc, leafPotential, if_pos hq0, if_pos ha, hsin.2, hqs, ← hφdef, Bool.false_eq_true,
      and_false, if_false, mul_one]
  have ht' : |p 1 / p 0| < 1 / 2 := by linarith
  obtain ⟨hpos, hneg⟩ := planeSide_pos_iff ha ht'
  have hu0 : planeU p ≠ 0 := by
    rcases hp.2.1.lt_or_gt with h | h
    · exact (hneg.1 h).ne'
    · exact (hpos.1 h).ne
  have hPside : 0 < planeSide P ↔ planeU p * Real.cos φ < 0 := by
    rw [(planeSide_pos_iff hn (by rw [hPt]; exact ht')).1, hPu]
  have hqu : ∀ᶠ q in 𝓝[beside] p, (0 < planeSide p → planeU q < 0) ∧
      (¬ 0 < planeSide p → 0 < planeU q) := by
    filter_upwards [self_mem_nhdsWithin, hleft, hside,
      mem_nhdsWithin_of_mem_nhds (ht_c.abs.eventually (gt_mem_nhds ht'))] with q hq hq0 hqs hqt
    obtain ⟨h₁, h₂⟩ := planeSide_pos_iff hq0 hqt
    exact ⟨fun h => h₁.1 (hqs.2 h),
      fun h => h₂.1 (lt_of_le_of_ne (not_lt.1 fun h' => h (hqs.1 h')) hq.2.1)⟩
  have hpi := Real.pi_pos
  -- the angle stays on the side of the two ends
  have hstab : ∀ T : ℝ, ∀ᶠ q in 𝓝[beside] p, φ ≠ T → (twistAngle (q 1 / q 0) < T ↔ φ < T) := by
    intro T
    rcases lt_trichotomy φ T with h | h | h
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (hφ.eventually (gt_mem_nhds h))] with q hq _
      exact iff_of_true hq h
    · exact Eventually.of_forall fun q h' => absurd h h'
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (hφ.eventually (lt_mem_nhds h))] with q hq _
      exact iff_of_false (not_lt.2 (le_of_lt hq)) (not_lt.2 h.le)
  filter_upwards [self_mem_nhdsWithin, hleft, hnear, hside, hqu, hstab Real.pi,
    hstab (2 * Real.pi), mem_nhdsWithin_of_mem_nhds (hφ.eventually (Metric.ball_mem_nhds _ hpi))]
    with q hq hq0 hqn hqs hqu' hstab₁ hstab₂ hqb
  obtain ⟨hQ, hQv, -⟩ := himg hq hq0
  set ψ := twistAngle (q 1 / q 0) with hψdef
  have hψ : ψ ∈ Icc 0 (2 * Real.pi) := twistAngle_mem_Icc _
  rw [Real.dist_eq, abs_lt] at hqb
  have hc : octant (starChart j.succ (twist (1 : ℤ) q)) (j + 1) =
      decide (0 < planeU q * Real.sin ψ) := by
    simp only [octant, (starChart_apply j _).2.1, hQ, ← hQv, decide_eq_decide]
    exact (div_pos_iff_of_pos_right three_pos).symm
  have hx1 : x (j + 1) = 0 ↔ Real.sin φ = 0 := by
    rw [x1, show P 2 = 3 * (P 2 / 3) by ring, hPv]
    simp [hu0]
  rw [hP, hlabel _ hqn, hc]
  simp only [leafPotential, if_pos hq0, if_pos ha, ← hφdef, ← hψdef, decide_eq_true_eq, hPside,
    hx1, hqs]
  by_cases hsin : Real.sin φ = 0
  swap
  · simp only [hsin, false_and, if_false, mul_one]
    have : φ ≠ Real.pi ∧ φ ≠ 2 * Real.pi :=
      ⟨fun h => hsin (by simp [h]), fun h => hsin (by simp [h])⟩
    by_cases h : 0 < planeSide p
    · simp only [if_pos h, hstab₂ this.2]
    · simp only [if_neg h, hstab₁ this.1]
  obtain ⟨n, hn'⟩ := Real.sin_eq_zero_iff.1 hsin
  have hn0 : (0 : ℝ) ≤ n := by nlinarith [hmem.1]
  have hn2 : (n : ℝ) ≤ 2 := by nlinarith [hmem.2]
  norm_cast at hn0 hn2
  have hsign : (0 < planeSide p ∧ planeU p < 0 ∧ planeU q < 0) ∨
      (¬ 0 < planeSide p ∧ 0 < planeU p ∧ 0 < planeU q) := by
    by_cases h : 0 < planeSide p
    · exact .inl ⟨h, hpos.1 h, hqu'.1 h⟩
    · exact .inr ⟨h, hneg.1 (lt_of_le_of_ne (not_lt.1 h) hp.2.1), hqu'.2 h⟩
  interval_cases n
  · -- the start
    have hφ0 : φ = 0 := by simpa using hn'.symm
    have hs : 0 ≤ Real.sin ψ := Real.sin_nonneg_of_nonneg_of_le_pi hψ.1 (by linarith)
    rcases hsign with ⟨h, hu, hu'⟩ | ⟨h, hu, hu'⟩
    · simp [h, hφ0, hu, hpi, not_lt.2 (mul_nonpos_of_nonpos_of_nonneg hu'.le hs),
        show ψ < 2 * Real.pi by linarith]
    · simp [h, hφ0, hpi, not_lt.2 hu.le, show ψ < Real.pi by linarith]
  · -- the middle
    have hφ1 : φ = Real.pi := by simpa using hn'.symm
    rcases hsign with ⟨h, hu, hu'⟩ | ⟨h, hu, hu'⟩
    · simp [h, hφ1, not_lt.2 hu.le, show ψ < 2 * Real.pi by linarith,
        show Real.pi < 2 * Real.pi by linarith]
    · by_cases hlt : ψ < Real.pi
      · have : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi (by linarith) hlt
        simp [h, hφ1, hu, hlt, mul_pos hu' this]
      · have : Real.sin ψ ≤ 0 := by
          have := Real.sin_nonneg_of_nonneg_of_le_pi (x := ψ - Real.pi) (by linarith) (by linarith)
          rw [Real.sin_sub_pi] at this
          linarith
        simp [h, hφ1, hu, hlt, not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hu'.le this)]
  · -- the end
    have hφ2 : φ = 2 * Real.pi := by simpa using hn'.symm
    rcases hsign with ⟨h, hu, hu'⟩ | ⟨h, hu, hu'⟩
    · by_cases hlt : ψ < 2 * Real.pi
      · have : Real.sin ψ < 0 := by
          have := Real.sin_pos_of_pos_of_lt_pi (x := ψ - Real.pi) (by linarith) (by linarith)
          rw [Real.sin_sub_pi] at this
          linarith
        simp [h, hφ2, hu, hlt, mul_pos_of_neg_of_neg hu' this]
      · have : ψ = 2 * Real.pi := le_antisymm hψ.2 (not_lt.1 hlt)
        simp [h, hφ2, hu, this]
    · simp [h, hφ2, not_lt.2 hu.le, show ¬ ψ < Real.pi by linarith,
        show ¬ 2 * Real.pi < Real.pi by linarith]

/-- Along a map into the points beside an oval the ovalSides.gauges have a potential. -/
theorem exists_potential_beside (i : Fin 3 × Bool) {Y : Type*} [TopologicalSpace Y] (g : C(Y, V))
    (hg : ∀ y, g y ∈ beside) (f : C(Y, ↥ovalSides.curvesᶜ)) (hf : ∀ y, (f y : V) = halfMap i (g y))
        :
    ∃ H : Y → Equiv.Perm (Fin 5), (ovalSides.gauges.comap f).IsPotential H := by
  obtain ⟨j, b⟩ := i
  let H : V → Equiv.Perm (Fin 5) := bif b then leafPotential j else nodePotential j
  refine ⟨fun y => H (g y), .of_exists fun y => ⟨f y, ovalSides.mem_gaugeSet_self (f y).2, ?_⟩⟩
  have key : ∀ᶠ q in 𝓝[beside] g y,
      H q = H (g y) * ovalSides.labelAt (halfMap (j, b) (g y)) (octant (halfMap (j, b) q)) := by
    cases b
    · exact nodePotential_eventually j (hg y)
    · rcases lt_or_ge (g y 0) 0 with ha | ha
      · exact leafPotential_eventually_left j (hg y) ha
      · exact leafPotential_eventually_right j (hg y) ha
  filter_upwards [(tendsto_nhdsWithin_iff.2
    ⟨g.continuous.continuousAt, Eventually.of_forall hg⟩).eventually key] with w hw
  show H (g w) * (ovalSides.labelAt (f y) (octant (f w)))⁻¹ =
    H (g y) * (ovalSides.labelAt (f y) (octant (f y)))⁻¹
  rw [hf, hf, hw, ovalSides.labelAt_octant]
  simp

end Canon.PoincareStar
