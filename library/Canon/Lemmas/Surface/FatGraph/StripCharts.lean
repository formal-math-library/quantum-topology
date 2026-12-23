/-
Charts of the thickening of a fat graph: the punctured discs of the ends and the bands of edges.
-/
import Canon.Lemmas.Surface.FatGraph.StripEnds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Charts of the thickened graph

Every half-cylinder over a boundary cycle is a punctured disc, and the two strips along an edge,
without their sides, form a band of the plane.

* `Surface.FatGraph.discMap`: the exponential which winds a line of length `n` around the origin.
* `Surface.FatGraph.endChart`: the half-cylinder as the punctured unit disc.
* `Surface.FatGraph.edgeChart`: the two strips of an edge as the band `0 < re < 1`.
-/

noncomputable section

open unitInterval NNReal Topology Set

namespace Surface

namespace FatGraph

variable {G : FatGraph} {d e : G.Dart}

/-- The upper half plane wound with period `n` around the origin. -/
def discMap (n : ℕ) (w : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / n * w)

theorem norm_discMap (n : ℕ) (w : ℂ) :
    ‖discMap n w‖ = Real.exp (-(2 * Real.pi / n) * w.im) := by
  rw [discMap, Complex.norm_exp]
  congr 1
  rw [Complex.mul_re, show (2 * Real.pi * Complex.I / (n : ℂ)) =
    ((2 * Real.pi / n : ℝ) : ℂ) * Complex.I by push_cast; ring]
  simp

theorem discMap_eq_iff {n : ℕ} (hn : 0 < n) {w w' : ℂ} :
    discMap n w = discMap n w' ↔ ∃ m : ℤ, w' + m * n = w := by
  rw [discMap, discMap, Complex.exp_eq_exp_iff_exists_int]
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hp : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  refine exists_congr fun m => ?_
  rw [show 2 * Real.pi * Complex.I / n * w' + m * (2 * Real.pi * Complex.I) =
    2 * Real.pi * Complex.I / n * (w' + m * n) by field_simp,
    mul_right_inj' (div_ne_zero hp hn'), eq_comm]

theorem isOpenMap_discMap {n : ℕ} (hn : 0 < n) : IsOpenMap (discMap n) :=
  Complex.isOpenMap_exp.comp (Homeomorph.mulLeft₀ _
    (div_ne_zero Complex.two_pi_I_ne_zero (Nat.cast_ne_zero.2 hn.ne'))).isOpenMap

theorem continuous_discMap (n : ℕ) : Continuous (discMap n) :=
  Complex.continuous_exp.comp (continuous_const.mul continuous_id)

/-- The value at a point given by its two real coordinates. -/
theorem discMap_mk (n : ℕ) (x y : ℝ) :
    discMap n ⟨x, y⟩ = (Circle.exp (2 * Real.pi / n * x) : ℂ) *
      (Real.exp (-(2 * Real.pi / n) * y) : ℂ) := by
  rw [discMap, Circle.coe_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.mk_eq_add_mul_I]
  congr 1
  push_cast
  linear_combination (2 * (Real.pi : ℂ) / n * y) * Complex.I_mul_I

/-- The line of strips as a map of the upper half plane. -/
def planeStrip (G : FatGraph) (d : G.Dart) (w : ℂ) : G.Thickening :=
  G.stripPoint d w.re w.im.toNNReal

theorem continuous_planeStrip (d : G.Dart) : Continuous (G.planeStrip d) :=
  (continuous_stripPoint d).comp (f := fun w : ℂ => (w.re, w.im.toNNReal))
    (Complex.continuous_re.prodMk (continuous_real_toNNReal.comp Complex.continuous_im))

theorem planeStrip_mem_endSet {w : ℂ} (h : 0 < w.im) : G.planeStrip d w ∈ G.endSet d :=
  stripPoint_mem_endSet (Real.toNNReal_pos.2 h).ne'

theorem exists_planeStrip_eq {z : G.Thickening} (hz : z ∈ G.endSet d) :
    ∃ w : ℂ, 0 < w.im ∧ G.planeStrip d w = z := by
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (G.endCoord d z)
  have h0 : G.height z ≠ 0 := by
    induction z using Quot.ind with
    | mk p => exact hz.1
  refine ⟨⟨x, G.height z⟩, NNReal.coe_pos.2 (pos_iff_ne_zero.2 h0), ?_⟩
  rw [planeStrip, Real.toNNReal_coe]
  exact (eq_stripPoint hz hx).symm

/-- A point of a half-cylinder as a point of the punctured disc. -/
def endDisc (G : FatGraph) (d : G.Dart) (z : G.Thickening) : ℂ :=
  (AddCircle.toCircle (G.endCoord d z) : ℂ) *
    (Real.exp (-(2 * Real.pi / G.cyclePeriod d) * (G.height z : ℝ)) : ℂ)

theorem endDisc_planeStrip {w : ℂ} (h : 0 < w.im) :
    G.endDisc d (G.planeStrip d w) = discMap (G.cyclePeriod d) w := by
  rw [endDisc, planeStrip, height_stripPoint,
    endCoord_stripPoint d _ (Real.toNNReal_pos.2 h).ne', AddCircle.toCircle_apply_mk,
    Real.coe_toNNReal _ h.le, ← discMap_mk]

theorem norm_endDisc (z : G.Thickening) :
    ‖G.endDisc d z‖ = Real.exp (-(2 * Real.pi / G.cyclePeriod d) * (G.height z : ℝ)) := by
  rw [endDisc, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

/-- A chosen preimage of a point of the punctured disc in the half plane. -/
def discLog (n : ℕ) (q : ℂ) : ℂ :=
  Complex.log q / (2 * Real.pi * Complex.I / n)

theorem discMap_discLog {n : ℕ} (hn : 0 < n) {q : ℂ} (hq : q ≠ 0) :
    discMap n (discLog n q) = q := by
  rw [discMap, discLog, mul_div_cancel₀ _
    (div_ne_zero Complex.two_pi_I_ne_zero (Nat.cast_ne_zero.2 hn.ne')), Complex.exp_log hq]

theorem im_pos_of_norm_discMap_lt {n : ℕ} (hn : 0 < n) {w : ℂ} (h : ‖discMap n w‖ < 1) :
    0 < w.im := by
  rw [norm_discMap, Real.exp_lt_one_iff, neg_mul, neg_lt_zero] at h
  exact pos_of_mul_pos_right h (by positivity)

/-- The half-cylinder over a boundary cycle as the punctured unit disc. -/
def endChart (G : FatGraph) (d : G.Dart) : OpenPartialHomeomorph G.Thickening ℂ where
  toFun := G.endDisc d
  invFun q := G.planeStrip d (discLog (G.cyclePeriod d) q)
  source := G.endSet d
  target := Metric.ball 0 1 \ {0}
  map_source' z hz := by
    obtain ⟨w, hw, rfl⟩ := exists_planeStrip_eq hz
    rw [endDisc_planeStrip hw]
    refine ⟨mem_ball_zero_iff.2 ?_, Complex.exp_ne_zero _⟩
    rw [norm_discMap, Real.exp_lt_one_iff, neg_mul, neg_lt_zero]
    exact mul_pos (div_pos Real.two_pi_pos (Nat.cast_pos.2 (cyclePeriod_pos d))) hw
  map_target' q hq := planeStrip_mem_endSet <| im_pos_of_norm_discMap_lt (cyclePeriod_pos d) <| by
    rw [discMap_discLog (cyclePeriod_pos d) hq.2]
    exact mem_ball_zero_iff.1 hq.1
  left_inv' z hz := by
    obtain ⟨w, hw, rfl⟩ := exists_planeStrip_eq hz
    rw [endDisc_planeStrip hw]
    have he := discMap_discLog (cyclePeriod_pos d)
      (show discMap (G.cyclePeriod d) w ≠ 0 from Complex.exp_ne_zero _)
    obtain ⟨m, hm⟩ := (discMap_eq_iff (cyclePeriod_pos d)).1 he
    change G.planeStrip d (discLog _ (discMap _ w)) = _
    rw [← hm, planeStrip, planeStrip]
    simpa using stripPoint_add_period d w.re m w.im.toNNReal
  right_inv' q hq := by
    have he := discMap_discLog (cyclePeriod_pos d) hq.2
    rw [endDisc_planeStrip (im_pos_of_norm_discMap_lt (cyclePeriod_pos d) (by
      rw [he]; exact mem_ball_zero_iff.1 hq.1)), he]
  open_source := isOpen_endSet d
  open_target := Metric.isOpen_ball.sdiff isClosed_singleton
  continuousOn_toFun := ((continuous_subtype_val.comp
      AddCircle.continuous_toCircle).comp_continuousOn
    (continuousOn_endCoord d)).mul (Continuous.continuousOn (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul
        (NNReal.continuous_coe.comp G.height.continuous)))))
  continuousOn_invFun := by
    rw [continuousOn_open_iff (Metric.isOpen_ball.sdiff isClosed_singleton)]
    intro W hW
    have hn := cyclePeriod_pos d
    suffices he : (Metric.ball (0 : ℂ) 1 \ {0}) ∩
        (fun q => G.planeStrip d (discLog (G.cyclePeriod d) q)) ⁻¹' W =
        discMap (G.cyclePeriod d) '' ({w : ℂ | 0 < w.im} ∩ G.planeStrip d ⁻¹' W) by
      rw [he]
      exact isOpenMap_discMap hn _ ((isOpen_lt continuous_const Complex.continuous_im).inter
        (hW.preimage (continuous_planeStrip d)))
    ext q
    constructor
    · rintro ⟨⟨h1, h0⟩, hqW⟩
      refine ⟨discLog _ q, ⟨im_pos_of_norm_discMap_lt hn ?_, hqW⟩, discMap_discLog hn h0⟩
      rw [discMap_discLog hn h0]
      exact mem_ball_zero_iff.1 h1
    · rintro ⟨w, ⟨hw, hwW⟩, rfl⟩
      refine ⟨⟨mem_ball_zero_iff.2 ?_, Complex.exp_ne_zero _⟩, ?_⟩
      · rw [norm_discMap, Real.exp_lt_one_iff, neg_mul, neg_lt_zero]
        exact mul_pos (div_pos Real.two_pi_pos (Nat.cast_pos.2 hn)) hw
      · obtain ⟨m, hm⟩ := (discMap_eq_iff hn).1 (discMap_discLog hn
          (show discMap (G.cyclePeriod d) w ≠ 0 from Complex.exp_ne_zero _))
        rw [mem_preimage, ← hm, planeStrip]
        simpa [planeStrip, stripPoint_add_period] using hwW

theorem endChart_apply (z : G.Thickening) : G.endChart d z = G.endDisc d z := rfl

theorem endChart_symm_discMap {w : ℂ} (h : 0 < w.im) :
    (G.endChart d).symm (discMap (G.cyclePeriod d) w) = G.planeStrip d w := by
  rw [← endDisc_planeStrip h, ← endChart_apply]
  exact (G.endChart d).left_inv (planeStrip_mem_endSet h)

theorem isPreconnected_endSet (d : G.Dart) : IsPreconnected (G.endSet d) := by
  have he : G.endSet d = G.planeStrip d '' {w | 0 < w.im} := Set.ext fun z =>
    ⟨fun hz => exists_planeStrip_eq hz, fun ⟨_, hw, e⟩ => e ▸ planeStrip_mem_endSet hw⟩
  rw [he]
  exact (convex_halfSpace_gt Complex.imLm.isLinear 0).isPreconnected.image _
    (continuous_planeStrip d).continuousOn

/-! ### Edges -/

/-- The band of the two strips of an edge, without their sides. -/
def edgeSet (G : FatGraph) (d : G.Dart) : Set G.Thickening :=
  {z | Quot.lift (fun p => (p.1 = d ∨ p.1 = G.τ d) ∧ p.2.1 ≠ 0 ∧ p.2.1 ≠ 1)
    (by
      rintro _ _ (⟨d', t⟩ | ⟨d', y⟩)
      · have hτ : ∀ a b, G.τ a = b ↔ a = G.τ b := fun a b =>
          ⟨fun h => by rw [← h, G.τ_τ], fun h => by rw [h, G.τ_τ]⟩
        simp only [hτ, G.τ_τ, ne_eq, symm_eq_zero, symm_eq_one, eq_iff_iff]
        tauto
      · simp) z}

theorem isOpen_edgeSet (d : G.Dart) : IsOpen (G.edgeSet d) := by
  refine isQuotientMap_quot_mk.isOpen_preimage.1 ?_
  exact ((isOpen_discrete {e | e = d ∨ e = G.τ d}).preimage continuous_fst).inter
    (((isOpen_compl_singleton (x := (0 : I))).inter
        (isOpen_compl_singleton (x := (1 : I)))).preimage
      (by fun_prop : Continuous fun p : G.Dart × I × ℝ≥0 => p.2.1))

open Classical in
/-- The position in the band of an edge; elsewhere it is zero. -/
def edgeCoord (G : FatGraph) (d : G.Dart) : G.Thickening → ℂ :=
  Quot.lift (fun p => if p.2.1 = 0 ∨ p.2.1 = 1 then 0 else
    if p.1 = d then ⟨p.2.1, p.2.2⟩ else if p.1 = G.τ d then ⟨1 - p.2.1, -p.2.2⟩ else 0) <| by
      rintro _ _ (⟨d', t⟩ | ⟨d', y⟩)
      · by_cases h : t = 0 ∨ t = 1
        · rw [if_pos h, if_pos (by simpa [or_comm] using h)]
        · rw [if_neg h, if_neg (show ¬(σ t = 0 ∨ σ t = 1) by simpa [and_comm] using h)]
          by_cases h1 : d' = d
          · subst h1
            simp [G.τ_ne]
          · by_cases h2 : d' = G.τ d
            · subst h2
              simp [G.τ_τ, h1]
            · have h3 : G.τ d' ≠ d := fun e => h2 (by rw [← e, G.τ_τ])
              have h4 : G.τ d' ≠ G.τ d := fun e => h1 (by rw [← G.τ_τ d', e, G.τ_τ])
              simp [h1, h2, h3, h4]
      · simp

open Classical in
/-- The point of the band of an edge at a position. -/
def edgePoint (G : FatGraph) (d : G.Dart) (w : ℂ) : G.Thickening :=
  if 0 ≤ w.im then Thickening.mk d (Set.projIcc 0 1 zero_le_one w.re) w.im.toNNReal
  else Thickening.mk (G.τ d) (Set.projIcc 0 1 zero_le_one (1 - w.re)) (-w.im).toNNReal

theorem continuous_edgePoint (d : G.Dart) : Continuous (G.edgePoint d) := by
  refine Continuous.if_le (continuous_quot_mk.comp (continuous_const.prodMk
      ((continuous_projIcc.comp Complex.continuous_re).prodMk
        (continuous_real_toNNReal.comp Complex.continuous_im))))
    (continuous_quot_mk.comp (continuous_const.prodMk
      ((continuous_projIcc.comp (continuous_const.sub Complex.continuous_re)).prodMk
        (continuous_real_toNNReal.comp Complex.continuous_im.neg))))
    continuous_const Complex.continuous_im fun w hw => ?_
  simp only [← hw, neg_zero, Real.toNNReal_zero]
  exact (Quot.sound (StripGlue.bottom d _)).trans (by rw [symm_projIcc]; rfl)

/-- Above the graph the band is a part of the line of strips of each dart of its cycle. -/
theorem edgePoint_eq_planeStrip {j : ℤ} (hj : G.cycleDart e j = d) {w : ℂ} (hre : 0 ≤ w.re)
    (hre' : w.re ≤ 1) (him : 0 ≤ w.im) : G.edgePoint d w = G.planeStrip e (w + j) := by
  rw [edgePoint, if_pos him, planeStrip]
  have := stripPoint_int_add e j ⟨w.re, hre, hre'⟩ w.im.toNNReal
  rw [hj] at this
  simp only [Complex.add_re, Complex.intCast_re, Complex.add_im, Complex.intCast_im, add_zero]
  rw [add_comm w.re, this, Set.projIcc_of_mem zero_le_one ⟨hre, hre'⟩]

/-- Below the graph the band is a part of the line of strips of the reversed dart. -/
theorem edgePoint_eq_planeStrip_τ {w : ℂ} (hre : 0 ≤ w.re) (hre' : w.re ≤ 1) (him : w.im < 0) :
    G.edgePoint d w = G.planeStrip (G.τ d) (1 - w) := by
  have h := edgePoint_eq_planeStrip (d := G.τ d) (j := 0) (cycleDart_zero _) (w := 1 - w)
    (by simpa using hre') (by simpa using hre) (by simpa using him.le)
  rw [Int.cast_zero, add_zero, edgePoint, if_pos (by simpa using him.le)] at h
  rw [edgePoint, if_neg him.not_ge, ← h]
  simp

/-- The two strips of an edge, without their sides, as a band of the plane. -/
def edgeChart (G : FatGraph) (d : G.Dart) : OpenPartialHomeomorph G.Thickening ℂ where
  toFun := G.edgeCoord d
  invFun := G.edgePoint d
  source := G.edgeSet d
  target := Complex.re ⁻¹' Set.Ioo 0 1
  map_source' z hz := by
    induction z using Quot.ind with
    | mk p => ?_
    obtain ⟨f, t, y⟩ := p
    obtain ⟨hf, h0, h1⟩ := hz
    have h0' : (0 : ℝ) < t := t.2.1.lt_of_ne fun e => h0 (Subtype.ext e.symm)
    have h1' : (t : ℝ) < 1 := t.2.2.lt_of_ne fun e => h1 (Subtype.ext e)
    change Complex.re (if t = 0 ∨ t = 1 then (0 : ℂ) else _) ∈ Set.Ioo (0 : ℝ) 1
    rw [if_neg (by tauto)]
    rcases hf with rfl | rfl
    · simp [h0', h1']
    · simp [G.τ_ne, h0', h1']
  map_target' w hw := by
    have hmem : ∀ x : ℝ, x ∈ Set.Ioo (0 : ℝ) 1 → Set.projIcc 0 1 zero_le_one x ≠ (0 : I) ∧
        Set.projIcc 0 1 zero_le_one x ≠ (1 : I) := fun x hx => by
      rw [Set.projIcc_of_mem zero_le_one ⟨hx.1.le, hx.2.le⟩]
      exact ⟨fun e => hx.1.ne' (congrArg Subtype.val e), fun e => hx.2.ne (congrArg Subtype.val e)⟩
    rw [edgePoint]
    split_ifs
    · exact ⟨Or.inl rfl, hmem _ hw⟩
    · exact ⟨Or.inr rfl, hmem _ ⟨by linarith [hw.2], by linarith [hw.1]⟩⟩
  left_inv' z hz := by
    induction z using Quot.ind with
    | mk p => ?_
    obtain ⟨f, t, y⟩ := p
    obtain ⟨hf, h0, h1⟩ := hz
    change G.edgePoint d (if t = 0 ∨ t = 1 then (0 : ℂ) else _) = _
    rw [if_neg (by tauto)]
    rcases hf with rfl | rfl
    · simp only [edgePoint, if_pos y.coe_nonneg, if_true, Real.toNNReal_coe, Set.projIcc_val]
      rfl
    · dsimp only
      rw [if_neg (G.τ_ne d), if_pos rfl, edgePoint]
      simp only [neg_nonneg, neg_neg, Real.toNNReal_coe, sub_sub_cancel, Set.projIcc_val]
      split_ifs with hy
      · obtain rfl : y = 0 := le_antisymm (NNReal.coe_le_coe.1 hy) zero_le
        simp only [NNReal.coe_zero, neg_zero, Real.toNNReal_zero]
        rw [show Set.projIcc 0 1 zero_le_one (1 - (t : ℝ)) = σ t by
          rw [← symm_projIcc, Set.projIcc_val]]
        have := Quot.sound (StripGlue.bottom (G := G) (G.τ d) t)
        rw [G.τ_τ] at this
        exact this.symm
      · rfl
  right_inv' w hw := by
    have hne : ∀ x : ℝ, x ∈ Set.Ioo (0 : ℝ) 1 →
        ¬((Set.projIcc 0 1 zero_le_one x) = (0 : I) ∨ Set.projIcc 0 1 zero_le_one x = (1 : I)) := by
      intro x hx
      rw [Set.projIcc_of_mem zero_le_one ⟨hx.1.le, hx.2.le⟩]
      rintro (e | e)
      · exact hx.1.ne' (congrArg Subtype.val e)
      · exact hx.2.ne (congrArg Subtype.val e)
    have hw' : 1 - w.re ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hw.2], by linarith [hw.1]⟩
    rw [edgePoint]
    split_ifs with h
    · change (if _ then (0 : ℂ) else _) = w
      rw [if_neg (hne _ hw), if_pos rfl, Real.coe_toNNReal _ h,
        Set.projIcc_of_mem zero_le_one ⟨hw.1.le, hw.2.le⟩]
    · change (if _ then (0 : ℂ) else _) = w
      rw [if_neg (hne _ hw'), if_neg (G.τ_ne d), if_pos rfl,
        Real.coe_toNNReal _ (neg_nonneg.2 (le_of_not_ge h)),
        Set.projIcc_of_mem zero_le_one ⟨hw'.1.le, hw'.2.le⟩]
      simp
  open_source := isOpen_edgeSet d
  open_target := isOpen_Ioo.preimage Complex.continuous_re
  continuousOn_toFun := by
    rw [continuousOn_open_iff (isOpen_edgeSet d)]
    intro W hW
    refine isQuotientMap_quot_mk.isOpen_preimage.1 ?_
    classical
    have hc : Continuous fun p : G.Dart × I × ℝ≥0 =>
        if p.1 = d then (⟨p.2.1, p.2.2⟩ : ℂ) else ⟨1 - p.2.1, -p.2.2⟩ := by
      refine continuous_prod_of_discrete_left.2 fun f => ?_
      have he : ∀ a b : ℝ, (⟨a, b⟩ : ℂ) = Complex.equivRealProdCLM.symm (a, b) := fun a b =>
        Complex.ext (by simp) (by simp)
      simp only [he]
      split_ifs <;> fun_prop
    convert ((isOpen_edgeSet d).preimage continuous_quot_mk).inter (hW.preimage hc) using 1
    ext p
    refine and_congr_right fun hp => ?_
    change G.edgeCoord d (Quot.mk _ p) ∈ W ↔ _
    rw [show G.edgeCoord d (Quot.mk _ p) = _ from if_neg fun h => h.elim hp.2.1 hp.2.2]
    by_cases h : p.1 = d
    · simp [h]
    · simp [hp.1.resolve_left h]
  continuousOn_invFun := (continuous_edgePoint d).continuousOn

theorem edgeChart_symm_apply (w : ℂ) : (G.edgeChart d).symm w = G.edgePoint d w := rfl

theorem isPreconnected_edgeSet (d : G.Dart) : IsPreconnected (G.edgeSet d) := by
  have he : G.edgeSet d = G.edgePoint d '' (Complex.re ⁻¹' Set.Ioo 0 1) := Set.ext fun z =>
    ⟨fun hz => ⟨_, (G.edgeChart d).map_source hz, (G.edgeChart d).left_inv hz⟩,
      fun ⟨_, hw, e⟩ => e ▸ (G.edgeChart d).map_target hw⟩
  rw [he]
  exact ((convex_Ioo (0 : ℝ) 1).linear_preimage Complex.reLm).isPreconnected.image _
    (continuous_edgePoint d).continuousOn

end FatGraph

end Surface

end
