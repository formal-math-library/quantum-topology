import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockEnds

/-!
# Making the tubes of the last waypoint conical at the nodes

Thin tubes of any radii, the same affine ones near all nodes, are carried by rescaling across
their fibres onto the tubes that are cones at the nodes. The node regions are kept, and at all
nodes in the same node coordinates.

## Main definitions

* `Canon.CraneYetter.legGauge`, `endGauge`: the gauge of a conical tube in its fibres.

## Main results

* `Canon.CraneYetter.exists_radius_preimage`: the fibres of a conical tube by its lines;
* `Canon.CraneYetter.exists_conicalTubes`: the rescaling.
-/

open Set Metric Real
open scoped Topology

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The gauge of the conical tube of a leg in its cross sections. -/
def legGauge (c : ℝ) (m : Fin 4) (t : ℝ) (w : ℂ) : ℝ :=
  (‖w‖ - c * (1 - legQuarterTurn t) * legLevel t * levelTilt m w) / (c * min t 1)

variable {c : ℝ}

/-- The gauge of a conical tube is at least nearly the distance from its middle over its radius. -/
theorem legGauge_bounds (hc : c ∈ Ioc (0 : ℝ) (1 / 10000)) (m : Fin 4) {t : ℝ} (ht : 0 < t)
    (w : ℂ) : 99 / 100 * ‖w‖ / (c * min t 1) ≤ legGauge c m t w := by
  have hm : 0 < c * min t 1 := mul_pos hc.1 (lt_min ht one_pos)
  refine (div_le_div_iff_of_pos_right hm).2 ?_
  obtain ⟨q0, q1⟩ := legQuarterTurn_mem t
  obtain ⟨l0, l1⟩ := legLevel_mem t
  have h : |c * (1 - legQuarterTurn t) * legLevel t * levelTilt m w| ≤ 1 / 100 * ‖w‖ := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg hc.1.le (sub_nonneg.2 q1)) l0)]
    calc c * (1 - legQuarterTurn t) * legLevel t * |levelTilt m w| ≤ 1 / 10000 * 1 * 1 *
        (3 * ‖w‖) :=
          mul_le_mul (mul_le_mul (mul_le_mul hc.2 (by linarith) (sub_nonneg.2 q1) (by norm_num)) l1
            l0 (by norm_num)) (abs_levelTilt_le m w) (abs_nonneg _) (by norm_num)
      _ ≤ _ := by linarith [norm_nonneg w]
  linarith [(abs_le.1 h).2]

/-- The fibres of a conical tube are filled by the points of its lines. -/
theorem exists_radius_preimage (hc : c ∈ Ioc (0 : ℝ) (1 / 10000)) (m : Fin 4) {t : ℝ} (ht : 0 < t)
    {w : ℂ} (hw : ‖w‖ ≤ 1 / 10 * min t 1) :
    ∃ e : ℂ, legRadius c m t e • e = w ∧ (‖e‖ < 1 ↔ legGauge c m t w < 1) ∧
      (‖e‖ = 1 ↔ legGauge c m t w = 1) ∧ (legGauge c m t w ≤ 1 → ‖e‖ ≤ 1) := by
  rcases eq_or_ne w 0 with rfl | hw0
  · refine ⟨0, smul_zero _, ?_, ?_, ?_⟩ <;> simp [legGauge,
        show levelTilt m 0 = 0 by simp [levelTilt_eq]]
  obtain ⟨q0, q1⟩ := legQuarterTurn_mem t
  obtain ⟨l0, l1⟩ := legLevel_mem t
  set k := 1 - legQuarterTurn t with hk
  have k0 : 0 ≤ k := sub_nonneg.2 q1
  have k1 : k ≤ 1 := by linarith
  set T := levelTilt m w with hTdef
  have hT := abs_le.1 (abs_levelTilt_le m w)
  have hm : 0 < min t 1 := lt_min ht one_pos
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hkl : |k * (1 - legLevel t) * T| ≤ 3 * ‖w‖ := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg k0 (sub_nonneg.2 l1))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ k1 (sub_nonneg.2 l1)
      (by linarith))).trans (abs_levelTilt_le m w)
  have hkT : |k * T| ≤ 3 * ‖w‖ := by
    rw [abs_mul, abs_of_nonneg k0]
    exact (mul_le_of_le_one_left (abs_nonneg _) k1).trans (abs_levelTilt_le m w)
  set den := c * min t 1 - c * (k * (1 - legLevel t) * T) with hden
  have hden0 : 0 < den := by
    rw [hden, ← mul_sub]
    exact mul_pos hc.1 (by linarith [(abs_le.1 hkl).2])
  set num := ‖w‖ - c * (k * T) with hnum
  have hnum0 : 0 < num := by
    have : c * (k * T) ≤ 1 / 10000 * (3 * ‖w‖) :=
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hkT) hc.1.le).trans
        (mul_le_mul_of_nonneg_right hc.2 (by linarith))
    linarith
  set σ := num / (‖w‖ * den) with hσ
  have hσ0 : 0 < σ := div_pos hnum0 (mul_pos hn hden0)
  have hne : ‖σ • w‖ = num / den := by
    rw [norm_smul, Real.norm_of_nonneg hσ0.le, hσ]
    field_simp
  refine ⟨σ • w, ?_, ?_, ?_, ?_⟩
  · have hD : ‖σ • w‖ - c * ((1 - legQuarterTurn t) * (1 - (1 - legLevel t) * ‖σ • w‖)) *
        levelTilt m (σ • w) = c * min t 1 * ‖σ • w‖ * σ := by
      rw [levelTilt_smul, hne, ← hk, ← hTdef]
      have h1 : num / den * den = num := div_mul_cancel₀ _ hden0.ne'
      have h2 : σ * ‖w‖ = num / den := by rw [← hne, norm_smul, Real.norm_of_nonneg hσ0.le]
      rw [← h2] at h1 ⊢
      simp only [hden, hnum] at h1
      linear_combination (-σ) * h1
    rw [legRadius, hD, smul_smul, div_mul_eq_mul_div, div_self, one_smul]
    rw [hne]
    exact (mul_pos (mul_pos (mul_pos hc.1 hm) (div_pos hnum0 hden0)) hσ0).ne'
  all_goals rw [hne, legGauge]
  · rw [div_lt_one hden0, div_lt_one (mul_pos hc.1 hm)]
    simp only [hnum, hden, ← hk, ← hTdef]
    constructor <;> intro h <;> linarith
  · rw [div_eq_one_iff_eq hden0.ne', div_eq_one_iff_eq (mul_pos hc.1 hm).ne']
    simp only [hnum, hden, ← hk, ← hTdef]
    constructor <;> intro h <;> linarith
  · rw [div_le_one hden0, div_le_one (mul_pos hc.1 hm)]
    simp only [hnum, hden, ← hk, ← hTdef]
    intro h
    linarith

/-- The gauge of a conical tube of the last waypoint in its fibres, constant next to its ends. -/
def endGauge (c δ : ℝ) (j : Fin 10) (p : ℝ × ℂ) : ℝ :=
  if p.1 ≤ endLength / 2 then
    legGauge c (upSlot (arcEnd true j false).1 (arcEnd true j false).2) (max p.1 δ) p.2
  else legGauge c (upSlot (arcEnd true j true).1 (arcEnd true j true).2)
    (max (endLength - p.1) δ) p.2

/-- The gauge of a tube of the last waypoint is continuous. -/
theorem continuous_endGauge (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ) (j : Fin 10) :
    Continuous (endGauge c δ j) := by
  have hs : ∀ f : ℝ × ℂ → ℝ, Continuous f → Continuous fun p => smoothTransition (f p) :=
      fun f hf =>
    smoothTransition.continuous.comp hf
  have key : ∀ (m : Fin 4) (τ : ℝ × ℂ → ℝ), Continuous τ →
      Continuous fun p : ℝ × ℂ => legGauge c m (max (τ p) δ) p.2 := fun m τ hτ => by
    have h1 : Continuous fun p : ℝ × ℂ => legQuarterTurn (max (τ p) δ) := hs _ (by fun_prop)
    have h2 : Continuous fun p : ℝ × ℂ => legLevel (max (τ p) δ) := hs _ (by fun_prop)
    have h3 : Continuous fun p : ℝ × ℂ => levelTilt m p.2 := by simp only [levelTilt_eq]; fun_prop
    unfold legGauge
    exact Continuous.div (by fun_prop) (by fun_prop) fun p =>
      (mul_pos hc (lt_min (hδ.trans_le (le_max_right _ _)) one_pos)).ne'
  refine Continuous.if_le (key _ _ continuous_fst) (key _ _ (continuous_const.sub continuous_fst))
    continuous_fst continuous_const fun p hp => ?_
  have hq : ∀ x : ℝ, 2 ≤ x → legQuarterTurn x = 1 := fun x hx =>
    smoothTransition.one_of_one_le (by linarith)
  have hU : endLength = 585 / 2 := rfl
  have e1 : (2 : ℝ) ≤ max p.1 δ := le_max_of_le_left (by rw [hp, hU]; norm_num)
  have e2 : (2 : ℝ) ≤ max (endLength - p.1) δ := le_max_of_le_left (by rw [hp, hU]; norm_num)
  simp [legGauge, hq _ e1, hq _ e2, min_eq_right (show (1 : ℝ) ≤ max p.1 δ by linarith),
    min_eq_right (show (1 : ℝ) ≤ max (endLength - p.1) δ by linarith)]

/-- The gauge of a tube is positively homogeneous in the fibres. -/
theorem endGauge_smul (δ : ℝ) (j : Fin 10) (u : ℝ) (w : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    endGauge c δ j (u, r • w) = r * endGauge c δ j (u, w) := by
  simp only [endGauge, legGauge, levelTilt_smul, norm_smul, Real.norm_of_nonneg hr]
  split_ifs <;> ring

/-- The gauge of a tube is at least nearly the distance from its middle over its radius. -/
theorem endGauge_bounds (hc : c ∈ Ioc (0 : ℝ) (1 / 10000)) {δ : ℝ} (hδ : 0 < δ) (j : Fin 10)
    (u : ℝ) (w : ℂ) :
    99 / 100 * ‖w‖ / (c * min (max (min u (endLength - u)) δ) 1) ≤ endGauge c δ j (u, w) := by
  simp only [endGauge]
  split_ifs with h
  · rw [min_eq_left (show u ≤ endLength - u by linarith)]
    exact legGauge_bounds hc _ (hδ.trans_le (le_max_right _ _)) w
  · rw [min_eq_right (show endLength - u ≤ u by linarith)]
    exact legGauge_bounds hc _ (hδ.trans_le (le_max_right _ _)) w

/-- The fibres of the conical tubes of the last waypoint by their lines. -/
theorem exists_endRadius_preimage (hc : c ∈ Ioc (0 : ℝ) (1 / 10000)) {δ : ℝ} (hδ : 0 < δ)
    (j : Fin 10) {u : ℝ} (hu : u ∈ Icc δ (endLength - δ)) {w : ℂ}
    (hw : ‖w‖ ≤ 1 / 10 * min (min u (endLength - u)) 1) :
    ∃ e : ℂ, endRadius c j u e • e = w ∧ (‖e‖ < 1 ↔ endGauge c δ j (u, w) < 1) ∧
      (‖e‖ = 1 ↔ endGauge c δ j (u, w) = 1) ∧ (endGauge c δ j (u, w) ≤ 1 → ‖e‖ ≤ 1) := by
  simp only [endRadius, endGauge]
  split_ifs with h
  · rw [max_eq_left hu.1]
    rw [min_eq_left (show u ≤ endLength - u by linarith)] at hw
    exact exists_radius_preimage hc _ (hδ.trans_le hu.1) hw
  · rw [max_eq_left (show δ ≤ endLength - u by linarith [hu.2])]
    rw [min_eq_right (show endLength - u ≤ u by linarith)] at hw
    exact exists_radius_preimage hc _ (show 0 < endLength - u by linarith [hu.2]) hw

/-- The gauge of a point of a line is the size of its label. -/
theorem endGauge_endRadius (hc : c ∈ Ioc (0 : ℝ) (1 / 10000)) {δ : ℝ} (hδ : 0 < δ) (j : Fin 10)
    {u : ℝ} (hu : u ∈ Icc δ (endLength - δ)) {e : ℂ} (he : ‖e‖ ≤ 1) :
    (endGauge c δ j (u, endRadius c j u e • e) < 1 ↔ ‖e‖ < 1) ∧
      (endGauge c δ j (u, endRadius c j u e • e) = 1 ↔ ‖e‖ = 1) := by
  have key : ∀ m t, δ ≤ t → (legGauge c m t (legRadius c m t e • e) < 1 ↔ ‖e‖ < 1) ∧
      (legGauge c m t (legRadius c m t e • e) = 1 ↔ ‖e‖ = 1) := by
    intro m t ht
    rcases eq_or_ne e 0 with rfl | he0
    · simp [legGauge, show levelTilt m 0 = 0 by simp [levelTilt_eq]]
    have ht0 := hδ.trans_le ht
    have hm : 0 < c * min t 1 := mul_pos hc.1 (lt_min ht0 one_pos)
    have hk := radiusShare_mem (t := t) he
    have hD := (radius_denom (m := m) hc hk he0).2
    obtain ⟨q0, q1⟩ := legQuarterTurn_mem t
    obtain ⟨l0, l1⟩ := legLevel_mem t
    have hA : 0 < ‖e‖ - c * (1 - legQuarterTurn t) * legLevel t * levelTilt m e := by
      have := (radius_denom (m := m) hc (k := (1 - legQuarterTurn t) * legLevel t)
        ⟨mul_nonneg (sub_nonneg.2 q1) l0, mul_le_one₀ (by linarith) l0 l1⟩ he0).2
      simpa [mul_assoc] using this
    set D := ‖e‖ - c * ((1 - legQuarterTurn t) * (1 - (1 - legLevel t) * ‖e‖)) * levelTilt m e
      with hDdef
    set A := ‖e‖ - c * (1 - legQuarterTurn t) * legLevel t * levelTilt m e with hAdef
    have hρ : legRadius c m t e = c * min t 1 * ‖e‖ / D := rfl
    have hρ0 : 0 ≤ legRadius c m t e := (norm_legRadius_smul hc he ht0.le).1
    have hG : legGauge c m t (legRadius c m t e • e) = ‖e‖ * (A / D) := by
      simp only [legGauge, norm_smul, Real.norm_of_nonneg hρ0, levelTilt_smul]
      rw [hρ, hAdef]
      field_simp
      rw [mul_div_cancel_left₀ _ hc.1.ne']
    set k := (1 - legQuarterTurn t) * levelTilt m e with hkdef
    have hk2 : |k| ≤ 3 * ‖e‖ := by
      rw [hkdef, abs_mul, abs_of_nonneg (sub_nonneg.2 q1)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (abs_levelTilt_le m e)
    -- `‖e‖ * A - D` and `‖e‖ - 1` differ by a positive factor
    have hid : ‖e‖ * A - D = (‖e‖ - 1) * (‖e‖ - c * k) := by
      rw [hAdef, hDdef, hkdef]
      ring
    have hpos : 0 < ‖e‖ - c * k := by
      have hn := norm_pos_iff.2 he0
      have : c * k ≤ 1 / 10000 * (3 * ‖e‖) :=
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hk2) hc.1.le).trans
          (mul_le_mul_of_nonneg_right hc.2 (by linarith))
      linarith
    rw [hG, ← mul_div_assoc, div_lt_one hD, div_eq_one_iff_eq hD.ne', ← sub_neg, ← sub_eq_zero
      (a := ‖e‖ * A), hid]
    refine ⟨⟨fun h => ?_, fun h => mul_neg_of_neg_of_pos (sub_neg.2 h) hpos⟩, ?_⟩
    · exact sub_neg.1 (neg_of_mul_neg_left h hpos.le)
    · rw [mul_eq_zero, sub_eq_zero]
      exact ⟨fun h => h.resolve_right hpos.ne', Or.inl⟩
  simp only [endRadius, endGauge]
  split_ifs with h
  · rw [max_eq_left hu.1]
    exact key _ _ hu.1
  · rw [max_eq_left (show δ ≤ endLength - u by linarith [hu.2])]
    exact key _ _ (by linarith [hu.2])

/-- Nodes of different fingers are apart. -/
theorem endNode_inj {k k' : Fin 5} {x x' : E} (hx : |endLinear x 0| < 8)
    (hx' : |endLinear x' 0| < 8)
    (h : endNode k x = endNode k' x') : k = k' ∧ x = x' := by
  have h0 := congrArg (fun p : E => p 0) h
  obtain ⟨a, b⟩ := abs_lt.1 hx
  obtain ⟨a', b'⟩ := abs_lt.1 hx'
  have hk : (k : ℕ) = (k' : ℕ) := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have : ((k : ℕ) : ℝ) + 1 ≤ (k' : ℕ) := by exact_mod_cast hlt
      by_cases s : fingerSign true k <;> by_cases s' : fingerSign true k' <;>
        simp [endNode, endCentre, endSide, s, s'] at h0 <;> linarith
    · have : ((k' : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast hlt
      by_cases s : fingerSign true k <;> by_cases s' : fingerSign true k' <;>
        simp [endNode, endCentre, endSide, s, s'] at h0 <;> linarith
  obtain rfl := Fin.ext hk
  exact ⟨rfl, endLinear_injective ((endPlace k).injective h)⟩

/-- Small node scales are in the column of the finger. -/
theorem exists_small_endLinear :
    ∃ η : ℝ, 0 < η ∧ ∀ x : E, nodeScale x ≤ η → |endLinear x 0| < 8 := by
  obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) continuous_nodeScale.continuousOn
  have hpos := nodeScale_pos (ne_zero_of_mem_unit_sphere ⟨u₀, hu₀⟩)
  refine ⟨nodeScale u₀, hpos, fun x hx => ?_⟩
  have hn : ‖x‖ ≤ 1 := by
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    have := hmin (show ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 by simp [norm_smul, hx0])
    rw [mem_ofPred_eq, nodeScale_smul (inv_nonneg.2 (norm_nonneg x)),
      le_inv_mul_iff₀ (norm_pos_iff.2 hx0)] at this
    nlinarith
  obtain ⟨a1, b1⟩ := abs_le.1 ((PiLp.norm_apply_le x 1).trans hn)
  obtain ⟨a2, b2⟩ := abs_le.1 ((PiLp.norm_apply_le x 2).trans hn)
  rw [abs_lt]
  simp [endLinear]
  constructor <;> linarith

/-- A thin tube is next to its ends in the node charts, in linear coordinates. -/
theorem endTube_near_end (j : Fin 10) {u : ℝ} (hu : min u (endLength - u) ≤ 1 / 4)
    {w : ℂ} (hw : ‖w‖ ≤ min u (endLength - u)) :
    ∃ (e : Bool) (x : E), endTube j (u, w) = endNode (arcEnd true j e).1 x ∧
      nodeScale x = min u (endLength - u) ∧
      x = min u (endLength - u) • legDir (upSlot (arcEnd true j e).1 (arcEnd true j e).2) +
        legSection (upSlot (arcEnd true j e).1 (arcEnd true j e).2) w := by
  rcases le_total u (endLength - u) with h | h
  · rw [min_eq_left h] at hu hw ⊢
    exact ⟨false, _, endTube_of_le j hu w, nodeScale_leg _ hw, rfl⟩
  · rw [min_eq_right h] at hu hw ⊢
    exact ⟨true, _, endTube_of_ge j (by linarith) w, nodeScale_leg _ hw, rfl⟩

/-- **Conical tubes.** Thin tubes, near all nodes of one affine radius, are carried to the conical
tubes by a homeomorphism that keeps the node regions and moves all node spheres alike. -/
theorem exists_conicalTubes : ∃ R₁ : ℝ, 0 < R₁ ∧ R₁ ≤ 1 / 4 ∧ ∀ R ∈ Ioc (0 : ℝ) R₁,
    ∀ c ∈ Ioc (0 : ℝ) (1 / 40000), ∀ r : Fin 10 → ℝ → ℝ,
      (∀ j, ContinuousOn (r j) (Icc 0 endLength) ∧
        ∀ u ∈ Icc 0 endLength, r j u ∈ Ioc 0 (c * R / 8)) →
      (∃ r₀, ∀ j, r j R = r₀ ∧ r j (endLength - R) = r₀) →
      ∃ (B : E ≃ₜ E) (b : E → E),
        (∀ (P : ℝ → Prop), (∀ s, P s → s ≤ R) → ∀ k,
          B '' (endNode k '' {x | P (nodeScale x)}) = endNode k '' {x | P (nodeScale x)}) ∧
        (∀ k x, nodeScale x = R → B (endNode k x) = endNode k (b x)) ∧
        (∀ x, nodeScale x = R → nodeScale (b x) = R) ∧
        (∀ j, ∀ u ∈ Icc R (endLength - R), ∀ e : ℂ, ‖e‖ = 1 →
          B (endTube j (u, r j u • e)) = endLine c j e u) ∧
        ∀ j, B '' (endTube j '' {p | p.1 ∈ Icc R (endLength - R) ∧ ‖p.2‖ < r j p.1}) =
          ⋃ e ∈ ball (0 : ℂ) 1, endLine c j e '' Icc R (endLength - R) := by
  obtain ⟨δ₀, hδ₀, hsep⟩ := exists_separated_endLines
  obtain ⟨η, hη, hcol⟩ := exists_small_endLinear
  refine ⟨min (min δ₀ η) (1 / 4), lt_min (lt_min hδ₀ hη) (by norm_num), min_le_right _ _,
    fun R hR c hc r hr hr₀ => ?_⟩
  obtain ⟨r₀, hr₀⟩ := hr₀
  have hR0 := hR.1
  have hR4 : R ≤ 1 / 4 := hR.2.trans (min_le_right _ _)
  have hRη : R ≤ η := hR.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hRδ : R ≤ δ₀ := hR.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hU : endLength = 585 / 2 := rfl
  have hc1 : c ∈ Ioc (0 : ℝ) (1 / 10000) := ⟨hc.1, hc.2.trans (by norm_num)⟩
  have hc4 : 4 * c ∈ Ioc (0 : ℝ) (1 / 10000) := ⟨by linarith [hc.1], by linarith [hc.2]⟩
  -- four times as thick the tubes are still separated
  obtain ⟨hinj4, -⟩ := hsep (R / 4) ⟨by linarith, by linarith⟩ (4 * c) hc4
  obtain ⟨-, havoid⟩ := hsep R ⟨hR0, hRδ⟩ (4 * c) hc4
  set τ : ℝ → ℝ := fun u => max (min u (endLength - u)) (R / 4) with hτ
  have hτ0 : ∀ u, 0 < min (τ u) 1 := fun u =>
    lt_min (lt_of_lt_of_le (by linarith) (le_max_right _ _)) one_pos
  set lam : ℝ → ℝ := fun u => max 0 (min 1 ((min u (endLength - u) - R / 2) * (2 / R))) with hlam
  set rr : Fin 10 → ℝ → ℝ := fun j u => r j (projIcc 0 endLength (by norm_num [hU]) u) with hrr
  have hrrc : ∀ j, Continuous (rr j) := fun j =>
    (hr j).1.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun u =>
      (projIcc _ _ _ u).2
  have hrr0 : ∀ j u, rr j u ∈ Ioc 0 (c * R / 8) := fun j u => (hr j).2 _ (projIcc _ _ _ u).2
  have hrre : ∀ j, ∀ u ∈ Icc 0 endLength, rr j u = r j u := fun j u hu => by
    simp only [hrr, projIcc_of_mem _ hu]
  set N : ℝ × ℂ → ℝ := fun p => ‖p.2‖ / (3 / 2 * c * min (τ p.1) 1) with hN
  set g : Fin 10 → ℝ × ℂ → ℝ := fun j p => ‖p.2‖ / rr j p.1 with hg
  set g' : Fin 10 → ℝ × ℂ → ℝ := fun j p =>
    (1 - lam p.1) * g j p + lam p.1 * endGauge c (R / 4) j p with hg'
  have hlam01 : ∀ u, lam u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hres : ∀ j, ∃ W : ℝ × ℂ ≃ₜ ℝ × ℂ,
      (∀ p, ∃ s : ℝ, 0 < s ∧ W p = (p.1, s • p.2)) ∧
      (∀ p, g j p ≤ 1 → g' j (W p) = g j p) ∧ (∀ p, 1 < g j p → 1 < g' j (W p)) ∧
      (∀ p, 1 ≤ N p ∨ g j p = g' j p → W p = p) ∧
      ∀ p, W p = (p.1, rayFactor (g j p) (g' j p) (N p) • p.2) := fun j => by
    refine exists_rayRescale (continuous_snd.norm.div ((hrrc j).comp continuous_fst)
      fun p => (hrr0 j p.1).1.ne') ?_ ?_ (fun u w s hs => ?_) (fun u w s hs => ?_)
      (fun u w s hs => ?_) fun u w hw => ?_
    · have := hrrc j
      have := continuous_endGauge hc.1 (show 0 < R / 4 by linarith) j
      refine Continuous.add (Continuous.mul (by fun_prop) (continuous_snd.norm.div
        ((hrrc j).comp continuous_fst) fun p => (hrr0 j p.1).1.ne')) (by fun_prop)
    · exact Continuous.div (by fun_prop) (by fun_prop) fun p =>
        (mul_pos (by linarith [hc.1]) (hτ0 p.1)).ne'
    · simp only [hg, norm_smul, Real.norm_of_nonneg hs, mul_div_assoc]
    · simp only [hg', hg, endGauge_smul _ _ _ _ hs, norm_smul, Real.norm_of_nonneg hs]
      ring
    · simp only [hN, norm_smul, Real.norm_of_nonneg hs, mul_div_assoc]
    · have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
      have hm : 0 < 3 / 2 * c * min (τ u) 1 := mul_pos (by linarith [hc.1]) (hτ0 u)
      have hlow : c * (R / 4) ≤ c * min (τ u) 1 :=
        mul_le_mul_of_nonneg_left (le_min (le_max_right _ _) (by linarith)) hc.1.le
      have hcR : 0 < c * R := mul_pos hc.1 hR0
      have h1 : N (u, w) < g j (u, w) := by
        simp only [hN, hg]
        exact div_lt_div_of_pos_left hn (hrr0 j u).1 (by linarith [(hrr0 j u).2])
      have h2 : N (u, w) < endGauge c (R / 4) j (u, w) := by
        refine lt_of_lt_of_le ?_ (endGauge_bounds hc1 (show 0 < R / 4 by linarith) j u w)
        simp only [hN]
        rw [div_lt_div_iff₀ hm (mul_pos hc.1 (hτ0 u))]
        nlinarith [mul_pos hn (mul_pos hc.1 (hτ0 u))]
      refine ⟨div_pos hn hm, h1, ?_⟩
      obtain ⟨l0, l1⟩ := hlam01 u
      simp only [hg']
      rcases eq_or_lt_of_le l0 with h | h
      · rw [← h]; linarith
      · nlinarith [mul_lt_mul_of_pos_left h2 h, mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 l1)]
  choose W hW hWin hWout hWfix hWeq using hres
  have hW1 : ∀ j p, (W j p).1 = p.1 := fun j p => by obtain ⟨s, -, h⟩ := hW j p; rw [h]
  set V : Set (ℝ × ℂ) := {p | R / 4 < min p.1 (endLength - p.1) ∧
    ‖p.2‖ < 2 * c * min (τ p.1) 1} with hV
  set K : Set (ℝ × ℂ) := {p | R / 2 ≤ min p.1 (endLength - p.1) ∧
    ‖p.2‖ ≤ 3 / 2 * c * min (τ p.1) 1} with hK
  have hminc : Continuous fun p : ℝ × ℂ => min p.1 (endLength - p.1) := by fun_prop
  have hτc : Continuous fun p : ℝ × ℂ => min (τ p.1) 1 := by simp only [hτ]; fun_prop
  have hVopen : IsOpen V := (isOpen_lt continuous_const hminc).inter
    (isOpen_lt continuous_snd.norm (continuous_const.mul hτc))
  have hKV : K ⊆ V := fun p hp =>
    ⟨by linarith [hp.1], hp.2.trans_lt (by nlinarith [hτ0 p.1, hc.1])⟩
  have hout : ∀ j p, p ∉ K → W j p = p := fun j p hp => by
    simp only [hK, mem_ofPred_eq, not_and_or, not_le] at hp
    refine hWfix j p ?_
    rcases hp with hp | hp
    · refine .inr ?_
      have : lam p.1 = 0 := max_eq_left ((min_le_right _ _).trans
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))
      simp [hg', this]
    · exact .inl ((one_le_div (mul_pos (by linarith [hc.1]) (hτ0 p.1))).2 hp.le)
  have hKinv : ∀ j p, p ∈ K ↔ W j p ∈ K := fun j p => by
    constructor <;> intro h <;> by_contra h'
    · exact h' ((W j).injective (hout j _ h') |>.symm ▸ h)
    · rw [hout j p h'] at h
      exact h' h
  -- a point of a thick tube is on a line
  have hline : ∀ j, ∀ p ∈ V, ∃ e : ℂ, ‖e‖ ≤ 1 ∧ p.1 ∈ Icc (R / 4) (endLength - R / 4) ∧
      endLine (4 * c) j e p.1 = endTube j p ∧ endRadius (4 * c) j p.1 e • e = p.2 := by
    rintro j ⟨u, w⟩ ⟨h1, h2⟩
    simp only at h1 h2 ⊢
    have hu : u ∈ Icc (R / 4) (endLength - R / 4) := by
      obtain ⟨a, b⟩ := lt_min_iff.1 h1
      exact ⟨a.le, by linarith⟩
    have hτu : τ u = min u (endLength - u) := max_eq_left h1.le
    have hm0 := hτ0 u
    rw [hτu] at h2 hm0
    obtain ⟨e, he, -, -, hle⟩ := exists_endRadius_preimage hc4 (show 0 < R / 4 by linarith) j hu
      (w := w) (h2.le.trans (mul_le_mul_of_nonneg_right (by linarith [hc.2]) hm0.le))
    refine ⟨e, hle ?_, hu, by simp only [endLine, he], he⟩
    have hb : ∀ m t, R / 4 ≤ t → ‖w‖ ≤ 2 * c * min t 1 → legGauge (4 * c) m t w ≤ 1 :=
        fun m t ht hwt => by
      have hm : 0 < min t 1 := lt_min (by linarith) one_pos
      rw [legGauge, div_le_one (mul_pos (by linarith [hc.1]) hm)]
      obtain ⟨q0, q1⟩ := legQuarterTurn_mem t
      obtain ⟨l0, l1⟩ := legLevel_mem t
      have hT := abs_le.1 (abs_levelTilt_le m w)
      have hk : 0 ≤ (1 - legQuarterTurn t) * legLevel t := mul_nonneg (sub_nonneg.2 q1) l0
      have hk1 : (1 - legQuarterTurn t) * legLevel t ≤ 1 := mul_le_one₀ (by linarith) l0 l1
      have h := mul_le_mul (mul_le_mul hc4.2 hk1 hk (by norm_num : (0 : ℝ) ≤ 1 / 10000))
        (abs_levelTilt_le m w) (abs_nonneg _) (by norm_num)
      have hn := norm_nonneg w
      have hx : -(4 * c * ((1 - legQuarterTurn t) * legLevel t)) * levelTilt m w ≤
          4 * c * ((1 - legQuarterTurn t) * legLevel t) * |levelTilt m w| := by
        rw [neg_mul, ← mul_neg]
        exact mul_le_mul_of_nonneg_left (neg_le_abs _) (mul_nonneg (by linarith [hc.1]) hk)
      nlinarith
    simp only [endGauge]
    split_ifs with hh
    · rw [max_eq_left hu.1]
      rw [min_eq_left (show u ≤ endLength - u by linarith)] at h2
      exact hb _ _ hu.1 h2.le
    · rw [max_eq_left (show R / 4 ≤ endLength - u by linarith [hu.2])]
      rw [min_eq_right (show endLength - u ≤ u by linarith)] at h2
      exact hb _ _ (by linarith [hu.2]) h2.le
  have hVinj : ∀ i j, ∀ p ∈ V, ∀ q ∈ V, endTube i p = endTube j q → i = j ∧ p = q := by
    intro i j p hp q hq h
    obtain ⟨e, he, hu, e1, e2⟩ := hline i p hp
    obtain ⟨e', he', hu', e1', e2'⟩ := hline j q hq
    rw [← e1, ← e1'] at h
    obtain ⟨rfl, rfl, huu⟩ := hinj4 i j e e' he he' _ hu _ hu' h
    exact ⟨rfl, Prod.ext huu (by rw [← e2, ← e2', huu])⟩
  have hext : ∀ j, ∃ ψ : E ≃ₜ E, (∀ p : V, ψ (endTube j p) = endTube j (W j p)) ∧
      ∀ y ∉ endTube j '' K, ψ y = y := fun j => by
    have hinvV : ∀ p, p ∈ V ↔ W j p ∈ V := fun p => by
      by_cases hp : p ∈ K
      · exact iff_of_true (hKV hp) (hKV ((hKinv j p).1 hp))
      · rw [hout j p hp]
    obtain ⟨ψ, h1, h2⟩ := exists_homeomorph_extend
      (isOpenEmbedding_restrict hVopen (contDiff_endTube j).continuous
        fun p hp q hq h => (hVinj j j p hp q hq h).2)
      ((W j).subtype hinvV) (K := Subtype.val ⁻¹' K)
      (Subtype.isCompact_iff.2 (by
        rw [Subtype.image_preimage_coe, inter_eq_right.2 hKV]
        refine IsCompact.of_isClosed_subset (isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) 1))
          ((isClosed_le continuous_const hminc).inter
            (isClosed_le continuous_snd.norm (continuous_const.mul hτc)))
          (s := Icc 0 endLength ×ˢ closedBall (0 : ℂ) 1) fun p hp => ?_
        obtain ⟨a, b⟩ := le_min_iff.1 hp.1
        refine ⟨⟨by linarith, by linarith⟩, mem_closedBall_zero_iff.2 (hp.2.trans ?_)⟩
        nlinarith [hc.2, hc.1, min_le_right (τ p.1) 1, hτ0 p.1]))
      fun p hp => Subtype.ext (hout j p hp)
    refine ⟨ψ, fun p => h1 p, fun y hy => h2 y ?_⟩
    rintro ⟨p, hp, rfl⟩
    exact hy ⟨p, hp, rfl⟩
  choose ψ hψ hψ' using hext
  obtain ⟨B, hB, hB'⟩ := exists_homeomorph_of_disjoint_supports ψ (fun j => endTube j '' K)
    (fun i j hij => disjoint_left.2 fun y hy hy' => by
      obtain ⟨p, hp, rfl⟩ := hy
      obtain ⟨q, hq, e⟩ := hy'
      exact hij (hVinj j i q (hKV hq) p (hKV hp) e).1.symm) hψ'
  have happ : ∀ j, ∀ p ∈ V, B (endTube j p) = endTube j (W j p) := fun j p hp => by
    by_cases hy : endTube j p ∈ endTube j '' K
    · rw [hB j _ hy]; exact hψ j ⟨p, hp⟩
    rw [hB' _ fun i hi => ?_, hout j p fun h => hy (mem_image_of_mem _ h)]
    obtain ⟨q, hq, e⟩ := hi
    obtain ⟨rfl, rfl⟩ := hVinj i j q (hKV hq) p hp e
    exact hy (mem_image_of_mem _ hq)
  -- a point of a closed node region in a thick tube is at the end of that tube
  have hnear : ∀ k x, nodeScale x ≤ R → ∀ j, ∀ p ∈ K, endTube j p = endNode k x →
      ∃ e, k = (arcEnd true j e).1 ∧ min p.1 (endLength - p.1) = nodeScale x ∧
        p.1 = (if e then endLength - nodeScale x else nodeScale x) ∧
        x = nodeScale x • legDir (upSlot (arcEnd true j e).1 (arcEnd true j e).2) +
          legSection (upSlot (arcEnd true j e).1 (arcEnd true j e).2) p.2 := by
    intro k x hx j p hp hpx
    obtain ⟨e', he', hu, e1, -⟩ := hline j p (hKV hp)
    have hend : min p.1 (endLength - p.1) ≤ R := by
      by_contra hgt
      push Not at hgt
      obtain ⟨a, b⟩ := lt_min_iff.1 hgt
      exact havoid j k e' he' p.1 ⟨a, by linarith⟩ ⟨x, hx, by rw [e1, hpx]⟩
    have hpos : R / 2 ≤ min p.1 (endLength - p.1) := hp.1
    have hτp : τ p.1 = min p.1 (endLength - p.1) := max_eq_left (by linarith)
    have hw : ‖p.2‖ ≤ min p.1 (endLength - p.1) := by
      refine hp.2.trans ?_
      rw [hτp, min_eq_left (show min p.1 (endLength - p.1) ≤ 1 by linarith)]
      nlinarith [hc.2, hc.1]
    obtain ⟨b, x', h1, h2, h3⟩ := endTube_near_end j (u := p.1) (by linarith) hw
    rw [hpx] at h1
    obtain ⟨hk, rfl⟩ := endNode_inj (hcol x (hx.trans hRη)) (hcol x' (by rw [h2]; linarith)) h1
    refine ⟨b, hk, h2.symm, ?_, by rw [h2]; exact h3⟩
    subst hk
    rcases le_total p.1 (endLength - p.1) with hh | hh
    · rw [min_eq_left hh] at h2 hend h3
      cases b
      · simp [h2]
      · exfalso
        have h5 := endTube_of_le j (u := p.1) (by linarith) p.2
        rw [Prod.mk.eta, hpx] at h5
        have h6 := (endNode_inj (hcol x (hx.trans hRη)) (hcol _ (by
          rw [nodeScale_leg _ (hw.trans (min_le_left _ _))]; linarith)) h5).1
        exact (show (arcEnd true j true).1 ≠ (arcEnd true j false).1 by
          clear * -; revert j; decide) h6
    · rw [min_eq_right hh] at h2 hend h3
      cases b
      · exfalso
        have h5 := endTube_of_ge j (u := p.1) (by linarith) p.2
        rw [Prod.mk.eta, hpx] at h5
        have h6 := (endNode_inj (hcol x (hx.trans hRη)) (hcol _ (by
          rw [nodeScale_leg _ (hw.trans (min_le_right _ _))]; linarith)) h5).1
        exact (show (arcEnd true j false).1 ≠ (arcEnd true j true).1 by
          clear * -; revert j; decide) h6
      · simp [h2]
  -- the node regions are kept, and so are the scales in them
  have hkeep : ∀ k x, nodeScale x ≤ R →
      (∃ x', B (endNode k x) = endNode k x' ∧ nodeScale x' = nodeScale x) ∧
      ∃ x', B.symm (endNode k x) = endNode k x' ∧ nodeScale x' = nodeScale x := by
    intro k x hx
    have hsame : ∀ j p q, p ∈ K → q ∈ K → p.1 = q.1 → endTube j p = endNode k x →
        ∃ x', endTube j q = endNode k x' ∧ nodeScale x' = nodeScale x := by
      intro j p q hp hq hpq hpx
      obtain ⟨b, rfl, hmin, -, -⟩ := hnear k x hx j p hp hpx
      have hτq : τ q.1 = nodeScale x := by
        rw [← hmin, ← hpq]; exact max_eq_left (by linarith [hp.1])
      have hw : ‖q.2‖ ≤ min q.1 (endLength - q.1) := by
        refine hq.2.trans ?_
        rw [hτq, ← hpq, hmin, min_eq_left (show nodeScale x ≤ 1 by linarith)]
        nlinarith [hc.2, hc.1, hp.1]
      obtain ⟨b', x', h1, h2, -⟩ := endTube_near_end j (u := q.1) (by rw [← hpq, hmin]; linarith) hw
      rw [← hpq, hmin] at h2
      obtain ⟨b'', hb'', -, hu1, -⟩ := hnear _ x' (by rw [h2]; exact hx) j q hq h1
      obtain ⟨b₀, hb₀, -, hu0, -⟩ := hnear _ x hx j p hp hpx
      have hbb : b'' = b₀ := by
        rw [h2, ← hpq, hu0] at hu1
        rcases b'' <;> rcases b₀ <;> simp at hu1 ⊢ <;> linarith [hp.1]
      exact ⟨x', by rw [h1, hb'', hbb, ← hb₀], h2⟩
    refine ⟨?_, ?_⟩
    · by_cases h : ∃ j, endNode k x ∈ endTube j '' K
      · obtain ⟨j, p, hp, hpx⟩ := h
        obtain ⟨x', h1, h2⟩ := hsame j p (W j p) hp ((hKinv j p).1 hp) (hW1 j p).symm hpx
        exact ⟨x', by rw [← hpx, happ j p (hKV hp), h1], h2⟩
      · exact ⟨x, hB' _ fun j hj => h ⟨j, hj⟩, rfl⟩
    · by_cases h : ∃ j, endNode k x ∈ endTube j '' K
      · obtain ⟨j, p, hp, hpx⟩ := h
        have hp' : (W j).symm p ∈ K := (hKinv j _).2 (by rwa [(W j).apply_symm_apply])
        have h1' : ((W j).symm p).1 = p.1 := by
          rw [← hW1 j ((W j).symm p), (W j).apply_symm_apply]
        obtain ⟨x', h1, h2⟩ := hsame j p _ hp hp' h1'.symm hpx
        refine ⟨x', ?_, h2⟩
        rw [Homeomorph.symm_apply_eq, ← h1, happ j _ (hKV hp'), (W j).apply_symm_apply, hpx]
      · exact ⟨x, (Homeomorph.symm_apply_eq B).2 (hB' _ fun j hj => h ⟨j, hj⟩).symm, rfl⟩
  -- on the spheres all tubes are moved alike
  set F : ℝ → ℝ := fun s => rayFactor (s / r₀) (s / (c * R)) (s / (3 / 2 * c * R)) with hF
  have hsphere : ∀ j u w, (u = R ∨ u = endLength - R) → ‖w‖ ≤ 3 / 2 * c * R →
      (u, w) ∈ K ∧ W j (u, w) = (u, F ‖w‖ • w) := by
    intro j u w hu hw
    have hmin : min u (endLength - u) = R := by
      rcases hu with rfl | rfl
      · exact min_eq_left (by linarith)
      · rw [sub_sub_cancel]; exact min_eq_right (by linarith)
    have hτu : min (τ u) 1 = R := by
      simp only [hτ, hmin]
      rw [max_eq_left (by linarith), min_eq_left (by linarith)]
    have hl : lam u = 1 := by
      simp only [hlam, hmin]
      rw [min_eq_left (le_of_eq (by field_simp; ring)), max_eq_right zero_le_one]
    refine ⟨⟨by simp only [hmin]; linarith, by simp only [hτu]; exact hw⟩, ?_⟩
    rw [hWeq j]
    have hlev : ∀ m : Fin 4, legGauge c m R w = ‖w‖ / (c * R) := fun m => by
      rw [legGauge, show legLevel R = 0 from smoothTransition.zero_of_nonpos (by linarith),
        min_eq_left (show R ≤ 1 by linarith)]
      simp
    have hr' : rr j u = r₀ := by
      rcases hu with rfl | rfl
      · rw [hrre j _ ⟨hR0.le, by linarith⟩, (hr₀ j).1]
      · rw [hrre j _ ⟨by linarith, by linarith⟩, (hr₀ j).2]
    have hgE : endGauge c (R / 4) j (u, w) = ‖w‖ / (c * R) := by
      simp only [endGauge]
      rcases hu with rfl | rfl
      · rw [if_pos (by linarith), max_eq_left (by linarith), hlev]
      · rw [if_neg (by linarith), sub_sub_cancel, max_eq_left (by linarith), hlev]
    simp only [hg', hg, hN, hF, hl, hgE, hr', hτu, sub_self, zero_mul, one_mul, zero_add]
  let P : E → Prop := fun x => ∃ (m : Fin 4) (w : ℂ), ‖w‖ ≤ 3 / 2 * c * R ∧
    x = R • legDir m + legSection m w
  classical
  let b : E → E := fun x => if h : P x then
    R • legDir h.choose + legSection h.choose (F ‖h.choose_spec.choose‖ • h.choose_spec.choose)
    else x
  have hb : ∀ k x, nodeScale x = R → B (endNode k x) = endNode k (b x) := by
    intro k x hx
    by_cases hP : P x
    · obtain ⟨hw, hxw⟩ := hP.choose_spec.choose_spec
      set m := hP.choose
      set w := hP.choose_spec.choose
      obtain ⟨⟨j, e⟩, hje⟩ := (bijective_arcEnd true).2
        (k, if fingerSign true k then m else m.rev)
      simp only at hje
      have hup : upSlot (arcEnd true j e).1 (arcEnd true j e).2 = m := by
        rw [hje]
        by_cases hk : fingerSign true k <;> simp [upSlot, hk]
      have hbx : b x = R • legDir m + legSection m (F ‖w‖ • w) := dif_pos hP
      cases e
      · obtain ⟨hmem, hWv⟩ := hsphere j R w (.inl rfl) hw
        have h1 := endTube_of_le j hR4 w
        rw [hup, hje, ← hxw] at h1
        rw [← h1, happ j _ (hKV hmem), hWv, endTube_of_le j hR4, hup, hje, hbx]
      · obtain ⟨hmem, hWv⟩ := hsphere j (endLength - R) w (.inr rfl) hw
        have h1 := endTube_of_ge j (u := endLength - R) (by linarith) w
        rw [hup, hje, sub_sub_cancel, ← hxw] at h1
        rw [← h1, happ j _ (hKV hmem), hWv, endTube_of_ge j (by linarith), hup, hje,
          sub_sub_cancel, hbx]
    · rw [show b x = x from dif_neg hP]
      refine hB' _ fun j hj => hP ?_
      obtain ⟨p, hp, hpx⟩ := hj
      obtain ⟨e, -, hmin, -, hxp⟩ := hnear k x hx.le j p hp hpx
      rw [hx] at hxp hmin
      refine ⟨_, p.2, ?_, hxp⟩
      have hτp : min (τ p.1) 1 = R := by
        simp only [hτ, hmin]
        rw [max_eq_left (by linarith), min_eq_left (by linarith)]
      have := hp.2
      rwa [hτp] at this
  have hbscale : ∀ x, nodeScale x = R → nodeScale (b x) = R := by
    intro x hx
    obtain ⟨⟨x', h1, h2⟩, -⟩ := hkeep 0 x hx.le
    rw [hb 0 x hx] at h1
    rw [endLinear_injective ((endPlace 0).injective h1), h2, hx]
  -- the tubes
  have hin : ∀ j u w, u ∈ Icc R (endLength - R) → ‖w‖ ≤ r j u →
      (u, w) ∈ V ∧ ∃ s : ℝ, 0 < s ∧ W j (u, w) = (u, s • w) ∧
        endGauge c (R / 4) j (u, s • w) = ‖w‖ / r j u := by
    intro j u w hu hw
    have hu' : u ∈ Icc 0 endLength := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hmin : R ≤ min u (endLength - u) := le_min hu.1 (by linarith [hu.2])
    have hl : lam u = 1 := by
      simp only [hlam]
      rw [min_eq_left ?_, max_eq_right zero_le_one]
      rw [← sub_nonneg]
      have : 1 ≤ (min u (endLength - u) - R / 2) * (2 / R) := by
        rw [mul_div_assoc', le_div_iff₀ hR0]; linarith
      linarith
    have hcR : c * R ≤ c * min (τ u) 1 := mul_le_mul_of_nonneg_left
      (le_min (hmin.trans (le_max_left _ _)) (by linarith)) hc.1.le
    have hcR0 : 0 < c * R := mul_pos hc.1 hR0
    refine ⟨⟨by simp only; linarith, ?_⟩, ?_⟩
    · simp only
      linarith [((hr j).2 u hu').2]
    · have hg1 : g j (u, w) ≤ 1 := by
        simp only [hg, hrre j u hu']
        exact (div_le_one ((hr j).2 u hu').1).2 hw
      obtain ⟨s, hs, hWs⟩ := hW j (u, w)
      refine ⟨s, hs, hWs, ?_⟩
      have := hWin j (u, w) hg1
      rw [hWs] at this
      simp only [hg', hg, hl, hrre j u hu', sub_self, zero_mul, one_mul, zero_add] at this
      exact this
  refine ⟨B, b, fun P hP k => ?_, hb, hbscale, fun j u hu e he => ?_, fun j => ?_⟩
  · refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨⟨x', h1, h2⟩, -⟩ := hkeep k x (hP _ hx)
      exact ⟨x', show P _ by rw [h2]; exact hx, h1.symm⟩
    · obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨-, x', h1, h2⟩ := hkeep k x (hP _ hx)
      exact ⟨_, ⟨x', show P _ by rw [h2]; exact hx, h1.symm⟩, B.apply_symm_apply _⟩
  · have hu' : u ∈ Icc 0 endLength := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hr0 := ((hr j).2 u hu').1
    have hn : ‖r j u • e‖ = r j u := by rw [norm_smul, Real.norm_of_nonneg hr0.le, he, mul_one]
    obtain ⟨hV', s, hs, hWs, hgs⟩ := hin j u (r j u • e) hu hn.le
    rw [happ j _ hV', hWs, endLine]
    congr 2
    rw [hn, div_self hr0.ne', smul_smul, endGauge_smul _ _ _ _ (mul_pos hs hr0).le] at hgs
    rw [smul_smul]
    congr 1
    have hu4 : u ∈ Icc (R / 4) (endLength - R / 4) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hρ := ((endGauge_endRadius hc1 (show 0 < R / 4 by linarith) j hu4 he.le).2).2 he
    have hρ0 : 0 ≤ endRadius c j u e := by
      simp only [endRadius]
      split_ifs
      · exact (norm_legRadius_smul hc1 he.le (by linarith [hu.1])).1
      · exact (norm_legRadius_smul hc1 he.le (by linarith [hu.2])).1
    rw [endGauge_smul _ _ _ _ hρ0] at hρ
    exact mul_right_cancel₀ (fun h0 => by simp [h0] at hgs) (hgs.trans hρ.symm)
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩, rfl⟩
      simp only at hu hw
      obtain ⟨hV', s, hs, hWs, hgs⟩ := hin j u w hu hw.le
      have hu4 : u ∈ Icc (R / 4) (endLength - R / 4) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hWV : (u, s • w) ∈ V := by
        by_cases hp : (u, w) ∈ K
        · exact hWs ▸ hKV ((hKinv j _).1 hp)
        · exact (hout j _ hp ▸ hWs) ▸ hV'
      have hτu : τ u = min u (endLength - u) := max_eq_left (by
        have := le_min hu.1 (show R ≤ endLength - u by linarith [hu.2]); linarith)
      have h2 := hWV.2
      simp only [hτu] at h2
      obtain ⟨e, he, hlt, -, -⟩ := exists_endRadius_preimage hc1 (show 0 < R / 4 by linarith) j hu4
        (w := s • w) (h2.le.trans (mul_le_mul_of_nonneg_right (by linarith [hc.2])
          (le_min (le_min (by linarith [hu.1]) (by linarith [hu.2])) zero_le_one)))
      have hlt' : ‖e‖ < 1 := hlt.2 (by
        rw [hgs]
        exact (div_lt_one ((hr j).2 u ⟨by linarith [hu.1], by linarith [hu.2]⟩).1).2 hw)
      refine mem_iUnion₂.2 ⟨e, mem_ball_zero_iff.2 hlt', u, hu, ?_⟩
      rw [happ j _ hV', hWs, endLine, he]
    · simp only [iUnion_subset_iff]
      rintro e he _ ⟨u, hu, rfl⟩
      rw [mem_ball_zero_iff] at he
      have hu' : u ∈ Icc 0 endLength := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hu4 : u ∈ Icc (R / 4) (endLength - R / 4) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hr0 := ((hr j).2 u hu').1
      set w' := endRadius c j u e • e with hw'
      have hG := ((endGauge_endRadius hc1 (show 0 < R / 4 by linarith) j hu4 he.le).1).2 he
      obtain ⟨p, hp⟩ := (W j).surjective (u, w')
      have hpu : p.1 = u := by rw [← hW1 j p, hp]
      obtain ⟨u₁, w⟩ := p
      obtain rfl : u₁ = u := hpu
      have hl : lam u₁ = 1 := by
        simp only [hlam]
        rw [min_eq_left ?_, max_eq_right zero_le_one]
        rw [mul_div_assoc', le_div_iff₀ hR0]
        linarith [le_min hu.1 (show R ≤ endLength - u₁ by linarith [hu.2])]
      have hg1 : g j (u₁, w) < 1 := by
        by_contra h
        push Not at h
        rcases h.eq_or_lt with h | h
        · have := hWin j (u₁, w) h.ge
          rw [hp, ← h] at this
          simp only [hg', hl, sub_self, zero_mul, one_mul, zero_add] at this
          exact hG.ne this
        · have := hWout j (u₁, w) h
          rw [hp] at this
          simp only [hg', hl, sub_self, zero_mul, one_mul, zero_add] at this
          exact hG.not_gt this
      simp only [hg, hrre j u₁ hu', div_lt_one hr0] at hg1
      exact ⟨_, ⟨(u₁, w), ⟨hu, hg1⟩, rfl⟩, by rw [happ j _ (hin j u₁ w hu hg1.le).1, hp, endLine]⟩

end Canon.CraneYetter

end
