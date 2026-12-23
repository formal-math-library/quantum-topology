import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternCrossing
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.UprightRoute

/-!
# Pairs crossing a band

Families in which the first point is at the middle of a band near its cocore and a second point is
near it in the band, their chord pointing up in the developed coordinate, are families with a pair
in the sheets about the crossing family. Their logarithmic coordinates move continuously, and at
pairs standing upright they are the coordinates of the upright pair.

## Main definitions

* `Canon.GluingPattern.CrossingPairs`, `Canon.GluingPattern.crossingPair`.

## Main results

* `Canon.GluingPattern.crossingPairCoords_eq_uprightCoords`: at upright pairs.
* `Canon.GluingPattern.bandDevelop_chord_im_pos`: chords which point up.
-/

open Set Topology Filter Complex Metric
open scoped unitInterval

noncomputable section

namespace Canon.GluingPattern

variable {n : ℕ} (P : GluingPattern n) {r : ℕ} (p : Fin n) {w : Fin (r + 1) → ℂ}
  (hw : IsBystander 0 w)

theorem coe_bandMiddle (s : I) :
    ((bandMiddle s : handleBand) : ℂ) = 1 / 2 + ((s : ℝ) / 2 : ℝ) * Complex.I :=
  rfl

theorem dist_bandMiddle (s : I) :
    dist ((bandMiddle s : handleBand) : ℂ) (1 / 2) = (s : ℝ) / 2 := by
  rw [coe_bandMiddle, dist_self_add_left, norm_mul, norm_real, norm_I, mul_one,
    Real.norm_of_nonneg (by linarith [s.2.1])]

/-- A chord of the band from its middle to a point nearer the inner edge and further from the
cocore points up. -/
theorem bandDevelop_chord_im_pos {y : ℝ} {z : ℂ} (h₀ : 0 < z.re) (h₁ : z.re ≤ 1 / 2)
    (hy : |y| ≤ |z.im|) (hz : |z.im| < 1) (h : z.re < 1 / 2 ∨ |y| < |z.im|) :
    0 < (P.bandDevelop p z - P.bandDevelop p (1 / 2 + (y : ℂ) * Complex.I)).im := by
  have hR := P.bendRadius_pos p
  have hπ := Real.pi_pos
  have hsin : ∀ t : ℝ, |t| ≤ 1 → Real.sin (bendAngle t) = -Real.cos (Real.pi * |t| / 2) := by
    intro t ht
    obtain ⟨a, b⟩ := abs_le.1 ht
    rw [bendAngle, min_eq_right b, max_eq_right a,
      show Real.pi * (3 + t) / 2 = Real.pi * t / 2 + Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_add_pi_div_two, neg_inj]
    rcases abs_cases t with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    rw [← Real.cos_neg]
    congr 1
    ring
  have hm : (1 / 2 + (y : ℂ) * Complex.I).im = y ∧ (1 / 2 + (y : ℂ) * Complex.I).re = 1 / 2 := by
    simp
  have hy1 : |y| ≤ 1 := by linarith
  rw [sub_im, bandDevelop_im, bandDevelop_im, hm.1, hm.2, hsin _ hz.le, hsin _ hy1,
    max_eq_left (show |z.im| - 1 ≤ 0 by linarith), max_eq_left (show |y| - 1 ≤ 0 by linarith)]
  have hc : 0 < Real.cos (Real.pi * |y| / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [abs_nonneg y], by nlinarith⟩
  have hc' : 0 < Real.cos (Real.pi * |z.im| / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [abs_nonneg z.im], by nlinarith⟩
  have hle : Real.cos (Real.pi * |z.im| / 2) ≤ Real.cos (Real.pi * |y| / 2) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
  rcases h with h | h
  · nlinarith
  · have : Real.cos (Real.pi * |z.im| / 2) < Real.cos (Real.pi * |y| / 2) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
    nlinarith

theorem mem_handleBand_of_dist_lt {z : ℂ} (h : dist z (1 / 2) < 1 / 4) : z ∈ handleBand := by
  rw [dist_eq_norm] at h
  have h₁ := (abs_re_le_norm _).trans_lt h
  have h₂ := (abs_im_le_norm _).trans_lt h
  simp [abs_lt] at h₁ h₂
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- A distance from the middle of a band within which the band is in the sheet about the crossing
family and near its first point. -/
structure IsCrossingRadius (δ : ℝ) : Prop where
  /-- It is positive. -/
  pos : 0 < δ
  /-- It is at most a quarter. -/
  le_quarter : δ ≤ 1 / 4
  /-- The band is in the sheet. -/
  mem_source : ∀ z : handleBand, dist (z : ℂ) (1 / 2) < δ →
    P.bandMap (p, z) ∈ (P.developChart ((P.crossingFamily p hw 0).point 0)).source
  /-- It is near the first point. -/
  dist_lt : ∀ z : handleBand, dist (z : ℂ) (1 / 2) < δ →
    dist (P.bandDevelop p z) (P.develop ((P.crossingFamily p hw 0).point 0)) <
      P.room (P.crossingFamily p hw 0) / 16

theorem exists_isCrossingRadius : ∃ δ, P.IsCrossingRadius p hw δ := by
  set x := (P.crossingFamily p hw 0).point 0
  have hx : P.bandMap (p, bandMiddle 0) = x := (P.point_crossingFamily_self p hw 0).symm
  have hc : Continuous fun z : handleBand => P.bandMap (p, z) :=
    P.bandMap.continuous.comp (continuous_const.prodMk continuous_id)
  have h : ∀ᶠ z : handleBand in 𝓝 (bandMiddle 0), P.bandMap (p, z) ∈ (P.developChart x).source ∧
      dist (P.bandDevelop p z) (P.develop x) < P.room (P.crossingFamily p hw 0) / 16 := by
    refine ((hc.tendsto _).eventually ?_).and ?_
    · rw [hx]
      exact (P.developChart x).open_source.mem_nhds (P.mem_developChart_source x)
    · have := ((P.develop.continuous.comp hc).tendsto (bandMiddle 0)).eventually
        (ball_mem_nhds _ (show 0 < P.room (P.crossingFamily p hw 0) / 16 by
          linarith [(P.isRoom_room (P.crossingFamily p hw 0)).pos]))
      rw [Function.comp_apply, hx] at this
      exact this
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨min δ (1 / 4), lt_min hδ (by norm_num), min_le_right _ _,
    fun z hz => (hball ?_).1, fun z hz => (hball ?_).2⟩ <;>
  · rw [Subtype.dist_eq, coe_bandMiddle]
    simpa using hz.trans_le (min_le_left _ _)

/-- The chosen radius. -/
def crossingRadius : ℝ := (P.exists_isCrossingRadius p hw).choose

theorem isCrossingRadius : P.IsCrossingRadius p hw (P.crossingRadius p hw) :=
  (P.exists_isCrossingRadius p hw).choose_spec

/-- The height of the first point in the band and the band coordinate of the second, both near the
middle, the chord pointing up. -/
def crossingPairSet : Set (I × ℂ) :=
  {v | (v.1 : ℝ) / 2 < P.crossingRadius p hw ∧ dist v.2 (1 / 2) < P.crossingRadius p hw ∧
    0 < (P.bandDevelop p v.2 - P.bandDevelop p (bandMiddle v.1)).im}

/-- The pairs crossing the band. -/
abbrev CrossingPairs : Type := P.crossingPairSet p hw

variable {P p hw}

/-- The second point in the band. -/
def secondPoint (v : P.CrossingPairs p hw) : handleBand :=
  ⟨v.1.2, mem_handleBand_of_dist_lt (v.2.2.1.trans_le (P.isCrossingRadius p hw).le_quarter)⟩

theorem dist_middle_lt (v : P.CrossingPairs p hw) :
    dist ((bandMiddle v.1.1 : handleBand) : ℂ) (1 / 2) < P.crossingRadius p hw := by
  rw [dist_bandMiddle]
  exact v.2.1

theorem norm_chord_lt (v : P.CrossingPairs p hw) :
    ‖P.bandDevelop p v.1.2 - P.bandDevelop p (bandMiddle v.1.1)‖ <
      P.room (P.crossingFamily p hw 0) / 8 := by
  rw [← dist_eq_norm]
  have h₁ := (P.isCrossingRadius p hw).dist_lt (secondPoint v) v.2.2.1
  have h₂ := (P.isCrossingRadius p hw).dist_lt _ (dist_middle_lt v)
  have := dist_triangle_right (P.bandDevelop p v.1.2) (P.bandDevelop p (bandMiddle v.1.1))
    (P.develop ((P.crossingFamily p hw 0).point 0))
  change dist (P.bandDevelop p v.1.2) _ < _ at h₁
  linarith

variable (P p hw)

/-- The logarithmic coordinates of a pair crossing the band. -/
def crossingPairCoords : C(P.CrossingPairs p hw, P.PairCoords (P.crossingFamily p hw 0)) where
  toFun v := ⟨(Fin.cons (P.bandDevelop p (bandMiddle v.1.1))
      (fun i => P.develop ((P.crossingFamily p hw 0).point i.succ)),
      log (P.bandDevelop p v.1.2 - P.bandDevelop p (bandMiddle v.1.1)), fun _ => 0), by
    have hR := (P.isRoom_room (P.crossingFamily p hw 0)).pos
    refine ⟨Fin.cases ?fst (fun i => ?rest), ?logc⟩
    case fst =>
      exact mem_ball.2 (((P.isCrossingRadius p hw).dist_lt _ (dist_middle_lt v)).trans_le
        (by linarith))
    case rest => simp [hR]
    case logc =>
      rw [log_re]
      exact Real.log_lt_log (norm_pos_iff.2 fun e => by simpa [e] using v.2.2.2)
        ((norm_chord_lt v).trans_le (by linarith))⟩
  continuous_toFun := by
    have h₁ : Continuous fun v : P.CrossingPairs p hw => P.bandDevelop p (bandMiddle v.1.1) :=
      (P.continuous_bandDevelop p).comp (continuous_subtype_val.comp
        (continuous_bandMiddle.comp (continuous_fst.comp continuous_subtype_val)))
    refine Continuous.subtype_mk (Continuous.prodMk (continuous_pi (Fin.cases ?fst fun i => ?rest))
      (Continuous.prodMk ?logc continuous_const)) _
    case fst => simpa using h₁
    case rest =>
      simp only [Fin.cons_succ]
      exact continuous_const
    case logc => exact Continuous.clog (((P.continuous_bandDevelop p).comp
        (continuous_snd.comp continuous_subtype_val)).sub h₁) fun v => .inr v.2.2.2.ne'

/-- The family of a pair crossing the band. -/
def crossingPair : C(P.CrossingPairs p hw, P.PointFamily (r + 2)) :=
  (P.pairFamily (P.crossingFamily p hw 0)).comp (P.crossingPairCoords p hw)

variable {P p hw}

theorem framing_crossingPair (v : P.CrossingPairs p hw) (j : Fin (r + 2)) :
    (P.crossingPair p hw v).framing j = 1 :=
  exp_zero

theorem point_crossingPair_zero (v : P.CrossingPairs p hw) :
    (P.crossingPair p hw v).point 0 = P.bandMap (p, bandMiddle v.1.1) := by
  show (P.developChart ((P.crossingFamily p hw 0).point 0)).symm
    (P.develop (P.bandMap (p, bandMiddle v.1.1))) = _
  rw [P.coe_developChart ((P.crossingFamily p hw 0).point 0)]
  exact (P.developChart _).left_inv ((P.isCrossingRadius p hw).mem_source _ (dist_middle_lt v))

theorem point_crossingPair_one (v : P.CrossingPairs p hw) :
    (P.crossingPair p hw v).point 1 = P.bandMap (p, secondPoint v) := by
  show (P.developChart ((P.crossingFamily p hw 0).point 0)).symm
    (P.bandDevelop p (bandMiddle v.1.1) + exp (log _)) = _
  rw [exp_log fun e => by simpa [e] using v.2.2.2, add_sub_cancel,
    show P.bandDevelop p v.1.2 = P.develop (P.bandMap (p, secondPoint v)) from rfl,
    P.coe_developChart ((P.crossingFamily p hw 0).point 0)]
  exact (P.developChart _).left_inv ((P.isCrossingRadius p hw).mem_source _ v.2.2.1)

theorem point_crossingPair_succ_succ (v : P.CrossingPairs p hw) (i : Fin r) :
    (P.crossingPair p hw v).point i.succ.succ = (P.crossingFamily p hw 0).point i.succ :=
  P.developChart_symm_develop _ i.succ

theorem position_crossingPair_succ_succ (v : P.CrossingPairs p hw) (i : Fin r) :
    P.position ((P.crossingPair p hw v).point i.succ.succ) = w i.succ := by
  rw [point_crossingPair_succ_succ, P.position_crossingFamily_of_ne _ _ _ (Fin.succ_ne_zero i)]

theorem point_crossingFamily_succ (s : I) (i : Fin r) :
    (P.crossingFamily p hw s).point i.succ = (P.crossingFamily p hw 0).point i.succ :=
  P.injective_position <| by
    rw [P.position_crossingFamily_of_ne _ _ _ (Fin.succ_ne_zero i),
      P.position_crossingFamily_of_ne _ _ _ (Fin.succ_ne_zero i)]

theorem isFramingLog_zero (s : I) : P.IsFramingLog (P.crossingFamily p hw s) 0 :=
  fun _ => exp_zero

variable {s : I} {v : P.CrossingPairs p hw} {ε : ℝ} (hs : v.1.1 = s)
  (hlift : P.liftPoint ((P.crossingFamily p hw s).point 0) ε = P.bandMap (p, secondPoint v))

include hs hlift in
/-- The upright pair at a crossing family in the sheets of the crossing. -/
theorem isUprightIn_crossingFamily (h : P.IsUprightLength (P.crossingFamily p hw s) ε) :
    P.IsUprightIn (P.crossingFamily p hw 0) (P.crossingFamily p hw s) ε := by
  have hR := (P.isRoom_room (P.crossingFamily p hw 0)).pos
  have h₀ : (P.crossingFamily p hw s).point 0 = P.bandMap (p, bandMiddle v.1.1) := by
    rw [hs, P.point_crossingFamily_self]
  refine ⟨h, Fin.cases ?fst (fun i => ?rest), Fin.cases ?logc (fun i => ?restd), ?second, ?chord⟩
  case fst =>
    rw [h₀]
    exact (P.isCrossingRadius p hw).mem_source _ (dist_middle_lt v)
  case rest =>
    rw [point_crossingFamily_succ s i]
    exact P.mem_developChart_source _
  case logc =>
    rw [h₀]
    exact ((P.isCrossingRadius p hw).dist_lt _ (dist_middle_lt v)).trans_le (by linarith)
  case restd =>
    rw [point_crossingFamily_succ s i, dist_self]
    linarith
  case second =>
    rw [hlift]
    exact (P.isCrossingRadius p hw).mem_source _ v.2.2.1
  case chord =>
    rw [hlift, h₀, dist_eq_norm]
    exact (norm_chord_lt v).trans_le (by linarith)

include hs hlift in
/-- At an upright pair the coordinates are those of the upright pair. -/
theorem crossingPairCoords_eq_uprightCoords
    (h : P.IsUprightIn (P.crossingFamily p hw 0) (P.crossingFamily p hw s) ε)
    (hΛ : P.IsFramingLog (P.crossingFamily p hw s) 0) :
    P.crossingPairCoords p hw v = P.uprightCoords h hΛ := by
  have h₀ : (P.crossingFamily p hw s).point 0 = P.bandMap (p, bandMiddle v.1.1) := by
    rw [hs, P.point_crossingFamily_self]
  refine Subtype.ext (Prod.ext (funext (Fin.cases ?fst fun i => ?rest)) (Prod.ext ?logc ?restd))
  case fst =>
    show P.bandDevelop p (bandMiddle v.1.1) = P.develop ((P.crossingFamily p hw s).point 0)
    rw [h₀]
    rfl
  case rest =>
    show P.develop _ = P.develop ((P.crossingFamily p hw s).point i.succ)
    rw [point_crossingFamily_succ s i]
  case logc =>
    show log (P.bandDevelop p v.1.2 - _) = log (P.uprightChord _ ε) + (0 - log 1)
    rw [uprightChord, hlift, h₀, log_one, sub_zero, add_zero]
    rfl
  case restd =>
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> rfl

end Canon.GluingPattern

end
