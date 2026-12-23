import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.SplitModel.Profiles
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.SplitPieces

/-!
# The two maps that cut an edge

`place` puts the space of the standard chain in the middle of an edge. `cut η ε b` is the chart
of the short edge at the side `b` and, continued, of its new leaf. They are chosen so that the
new ovals are the placed knots of the chain and the old turns are placed turns.

## Main results

* `Canon.SplitModel.exists_isEdgeCut`: thin enough, the two maps cut the edge;
* `Canon.SplitModel.image_cutOval`: the new ovals are the placed knots.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.SplitModel

open UnknotTube (V contDiff_coord)
open Clasper
open ClaspModel (clamp)

/-- A triangular map built from increasing functions and positive factors is a positive
embedding of space. -/
theorem isPositiveEmbeddingOn_triangular {f g k u w : ℝ → ℝ}
    (hf : ∀ t, ∃ d, 0 < d ∧ HasDerivAt f d t) (hg : ∀ t, ∃ d, 0 < d ∧ HasDerivAt g d t)
    (hk : ∀ t, ∃ d, 0 < d ∧ HasDerivAt k d t) (cf : ContDiff ℝ ∞ f) (cg : ContDiff ℝ ∞ g)
    (ck : ContDiff ℝ ∞ k) (cu : ContDiff ℝ ∞ u) (cw : ContDiff ℝ ∞ w) (hu : ∀ t, 0 < u t)
    (hw : ∀ t, 0 < w t) :
    IsPositiveEmbeddingOn (standardOrientation 3) univ
      fun p : V => !₂[f (p 0), g (u (p 0) * p 1), k (w (p 0) * p 2)] := by
  set F : V → V := fun p => !₂[f (p 0), g (u (p 0) * p 1), k (w (p 0) * p 2)] with hF
  refine isPositiveEmbeddingOn_of_det_pos isOpen_univ ?_ (fun p _ q _ h => ?_) fun p _ => ?_
  · refine ContDiff.contDiffOn ?_
    rw [contDiff_euclidean]
    intro i
    have c := fun j : Fin 3 => contDiff_coord j
    fin_cases i <;> simp only [hF, PiLp.toLp_apply]
    · exact cf.comp (c 0)
    · exact cg.comp ((cu.comp (c 0)).mul (c 1))
    · exact ck.comp ((cw.comp (c 0)).mul (c 2))
  · have h0 : f (p 0) = f (q 0) := by simpa [hF] using congrArg (fun v : V => v 0) h
    have h1 : g (u (p 0) * p 1) = g (u (q 0) * q 1) := by
      simpa [hF] using congrArg (fun v : V => v 1) h
    have h2 : k (w (p 0) * p 2) = k (w (q 0) * q 2) := by
      simpa [hF] using congrArg (fun v : V => v 2) h
    have e0 := (strictMono_of_exists_hasDerivAt hf).injective h0
    have e1 := (strictMono_of_exists_hasDerivAt hg).injective h1
    have e2 := (strictMono_of_exists_hasDerivAt hk).injective h2
    rw [e0] at e1 e2
    ext i
    fin_cases i
    exacts [e0, mul_left_cancel₀ (hu _).ne' e1, mul_left_cancel₀ (hw _).ne' e2]
  · obtain ⟨a, ha, hA⟩ := hf (p 0)
    obtain ⟨b, hb, hB⟩ := hg (u (p 0) * p 1)
    obtain ⟨c, hc, hC⟩ := hk (w (p 0) * p 2)
    let L : V →L[ℝ] V := LinearMap.toContinuousLinearMap
      { toFun := fun v => !₂[a * v 0, b * (deriv u (p 0) * p 1 * v 0 + u (p 0) * v 1),
            c * (deriv w (p 0) * p 2 * v 0 + w (p 0) * v 2)]
        map_add' := fun v v' => by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun r v => by ext i; fin_cases i <;> simp <;> ring }
    refine ⟨L, ?_, ?_⟩
    · have h := fun j : Fin 3 => (UnknotTube.coord j).hasFDerivAt (x := p)
      have h0 : HasFDerivAt (fun v : V => v 0) (UnknotTube.coord 0) p := h 0
      have h1 : HasFDerivAt (fun v : V => v 1) (UnknotTube.coord 1) p := h 1
      have h2 : HasFDerivAt (fun v : V => v 2) (UnknotTube.coord 2) p := h 2
      have du := ((cu.differentiable (by simp) (p 0)).hasDerivAt).comp_hasFDerivAt p h0
      have dw := ((cw.differentiable (by simp) (p 0)).hasDerivAt).comp_hasFDerivAt p h0
      rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
      intro i
      rw [hasFDerivWithinAt_univ]
      fin_cases i
      · refine ((hA.comp_hasFDerivAt p h0).congr_fderiv ?_).congr_of_eventuallyEq
          (.of_forall fun v => by simp [hF])
        ext v; simp [L]
      · refine ((hB.comp_hasFDerivAt p (du.mul h1)).congr_fderiv ?_).congr_of_eventuallyEq
          (.of_forall fun v => by simp [hF])
        ext v; simp [L]; ring
      · refine ((hC.comp_hasFDerivAt p (dw.mul h2)).congr_fderiv ?_).congr_of_eventuallyEq
          (.of_forall fun v => by simp [hF])
        ext v; simp [L]; ring
    · rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
        Matrix.det_fin_three]
      have := mul_pos ha (mul_pos (mul_pos hb (hu (p 0))) (mul_pos hc (hw (p 0))))
      simp [L, LinearMap.toMatrix_apply]
      nlinarith

theorem exists_hasDerivAt_id (t : ℝ) : ∃ d, 0 < d ∧ HasDerivAt (fun x : ℝ => x) d t :=
  ⟨1, one_pos, hasDerivAt_id t⟩

/-! ### The placement -/

/-- Space, put in the middle of an edge. -/
def place (q : V) : V := !₂[axisMap (q 0), clamp 1 2 (q 1), clamp 1 2 (q 2 / 4)]

theorem isPositiveEmbeddingOn_place :
    IsPositiveEmbeddingOn (standardOrientation 3) univ place := by
  have hk := fun t => ClaspModel.exists_hasDerivAt_clamp (b := 1) (B := 2) (by norm_num)
    (by norm_num) t
  convert isPositiveEmbeddingOn_triangular exists_hasDerivAt_axisMap hk hk contDiff_axisMap
    ClaspModel.contDiff_clamp ClaspModel.contDiff_clamp (contDiff_const (c := (1 : ℝ)))
    (contDiff_const (c := (1 / 4 : ℝ))) (fun _ => one_pos) (fun _ => by norm_num) using 1
  funext q
  simp [place, div_eq_inv_mul]

theorem place_injective : Injective place := injOn_univ.1 isPositiveEmbeddingOn_place.injOn

/-- The placed space lies in the middle of the edge. -/
theorem place_mem (q : V) : place q 0 ∈ Ioo (-3 : ℝ) 3 ∧ |place q 1| < 2 ∧ |place q 2| < 2 := by
  refine ⟨by simpa [place] using axisMap_mem (q 0), ?_, ?_⟩ <;> simp [place] <;>
    exact (ClaspModel.clamp_props (by norm_num) (by norm_num) _).2

/-- Near its middle the placement only moves the axis and scales the third coordinate. -/
theorem place_eq {q : V} (h1 : |q 1| ≤ 1) (h2 : |q 2| ≤ 4) :
    place q = !₂[axisMap (q 0), q 1, q 2 / 4] := by
  rw [place, (ClaspModel.clamp_props (by norm_num) (by norm_num) _).1 h1,
    (ClaspModel.clamp_props (by norm_num) (by norm_num) _).1
      (show |q 2 / 4| ≤ 1 by rw [abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]; linarith)]

/-! ### The factors -/

/-- The quotient `(1 - h²) / (1 - u²)` for the shift `h` of the hole. -/
def holeQuot (u : ℝ) : ℝ := 1 + (u ^ 2 - holeShift u ^ 2) / (1 - u ^ 2)

theorem holeQuot_mul (u : ℝ) : holeQuot u * (1 - u ^ 2) = 1 - holeShift u ^ 2 := by
  rcases eq_or_ne (1 - u ^ 2) 0 with h | h
  · have : holeShift u = u := holeShift_eq_self (by
      rcases sq_eq_one_iff.1 (show u ^ 2 = 1 by linarith) with rfl | rfl <;> norm_num)
    rw [h, mul_zero, this, h]
  · rw [holeQuot, add_mul, div_mul_cancel₀ _ h]; ring

theorem holeQuot_mem (u : ℝ) : holeQuot u ∈ Ioc (0 : ℝ) 4 := by
  by_cases h : u ≤ -54 / 65 ∨ 1 / 2 ≤ u
  · rw [holeQuot, holeShift_eq_self h]; norm_num
  · push Not at h
    have h1 : -54 / 65 < holeShift u := by
      have := strictMono_holeShift h.1
      rwa [holeShift_eq_self (.inl le_rfl)] at this
    have h2 : holeShift u < 1 / 2 := by
      have := strictMono_holeShift h.2
      rwa [holeShift_eq_self (.inr le_rfl)] at this
    have e := holeQuot_mul u
    have hu : u ^ 2 ≤ 3 / 4 := by nlinarith
    have hh : holeShift u ^ 2 ≤ 3 / 4 := by nlinarith
    constructor
    · by_contra hq
      push Not at hq
      nlinarith [mul_nonneg (neg_nonneg.2 hq) (show (0 : ℝ) ≤ 1 - u ^ 2 by linarith)]
    · by_contra hq
      push Not at hq
      nlinarith [mul_lt_mul_of_pos_right hq (show (0 : ℝ) < 1 - u ^ 2 by linarith),
        sq_nonneg (holeShift u)]

theorem contDiff_holeQuot : ContDiff ℝ ∞ holeQuot := contDiff_iff_contDiffAt.2 fun u => by
  by_cases h : 1 - u ^ 2 = 0
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    have hu : u < -54 / 65 ∨ 1 / 2 < u := by
      rcases sq_eq_one_iff.1 (show u ^ 2 = 1 by linarith) with rfl | rfl <;> norm_num
    filter_upwards [(isOpen_Iio.union isOpen_Ioi).mem_nhds
      (show u ∈ Iio (-54 / 65 : ℝ) ∪ Ioi (1 / 2) from hu)] with x hx
    have e : holeShift x = x := holeShift_eq_self (hx.imp (fun h => le_of_lt h) fun h => le_of_lt h)
    simp [holeQuot, e]
  · exact contDiffAt_const.add (((contDiffAt_id.pow 2).sub
      (contDiff_holeShift.contDiffAt.pow 2)).div (contDiffAt_const.sub (contDiffAt_id.pow 2)) h)

/-- The factor which turns the height of the first new oval into that of the unit circle. -/
def circleFactor (a : ℝ) : ℝ := (1 / 26) / √(ovalFactor a)

/-- The factor which turns the height of the second new oval into that of the meridian oval. -/
def meridianFactor (η a : ℝ) : ℝ :=
  η * (2 / 13) * √(holeQuot (2 / 13 * a + 10 / 13) / ovalFactor (-a))

theorem contDiff_circleFactor : ContDiff ℝ ∞ circleFactor :=
  contDiff_const.div contDiff_sqrt_ovalFactor fun a => (Real.sqrt_pos.2 (ovalFactor_pos a)).ne'

theorem contDiff_meridianFactor (η : ℝ) : ContDiff ℝ ∞ (meridianFactor η) := by
  have ho : ContDiff ℝ ∞ ovalFactor :=
    contDiff_profileQuot.mul (contDiff_profileQuot.comp (contDiff_const.sub contDiff_id))
  have h : ContDiff ℝ ∞ fun a => holeQuot (2 / 13 * a + 10 / 13) / ovalFactor (-a) :=
    (contDiff_holeQuot.comp (by fun_prop)).div (ho.comp contDiff_id.neg)
      fun a => (ovalFactor_pos _).ne'
  exact contDiff_const.mul (h.sqrt fun a =>
    (div_pos (holeQuot_mem _).1 (ovalFactor_pos _)).ne')

theorem circleFactor_pos (a : ℝ) : 0 < circleFactor a :=
  div_pos (by norm_num) (Real.sqrt_pos.2 (ovalFactor_pos a))

theorem meridianFactor_pos {η : ℝ} (hη : 0 < η) (a : ℝ) : 0 < meridianFactor η a :=
  mul_pos (by positivity) (Real.sqrt_pos.2 (div_pos (holeQuot_mem _).1 (ovalFactor_pos _)))

theorem le_ovalFactor {a : ℝ} (h₁ : -6 ≤ a) (h₂ : a ≤ 13) : 1 / 676 ≤ ovalFactor a := by
  have key : ∀ b : ℝ, b ≤ 16 → -1 ≤ b → 1 / (2 * (b + 3 / 2)) ≤ profileQuot b := fun b _ hb => by
    have h := profileQuot_mul b
    rw [div_le_iff₀ (by linarith)]
    nlinarith [half_le_profile hb]
  have one : ∀ b : ℝ, b ≤ -1 → profileQuot b = 1 := fun b hb => by
    rw [profileQuot, Real.smoothTransition.zero_of_nonpos (by linarith)]; ring
  rw [ovalFactor]
  rcases le_or_gt a (-1) with ha | ha
  · rw [one a ha, one_mul]
    exact le_trans (one_div_le_one_div_of_le (by linarith) (by linarith))
      (key (10 - a) (by linarith) (by linarith))
  · rcases le_or_gt (10 - a) (-1) with hb | hb
    · rw [one _ hb, mul_one]
      exact le_trans (one_div_le_one_div_of_le (by linarith) (by linarith))
        (key a (by linarith) ha.le)
    · refine le_trans ?_ (mul_le_mul (key a (by linarith) ha.le) (key _ (by linarith) hb.le)
        (one_div_pos.2 (by linarith)).le (profileQuot_pos a).le)
      rw [one_div_mul_one_div]
      exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith [sq_nonneg (a - 5)])

/-- The factor of the second coordinate of a cut. -/
def cutY (η ε : ℝ) : Bool → ℝ → ℝ
  | false => blend 2 3 (fun _ => 1) fun _ => ε
  | true => blend 3 4 (meridianFactor η) fun _ => 1

/-- The factor of the third coordinate of a cut. -/
def cutZ (ε : ℝ) : Bool → ℝ → ℝ
  | false => blend (-4) (-3) (fun _ => 1) circleFactor
  | true => blend (-3) (-2) (fun _ => ε) fun _ => 1

/-- The map that cuts an edge at the side `b`. -/
def cut (η ε : ℝ) (b : Bool) (p : V) : V :=
  !₂[cutAxis b (p 0), cutY η ε b (p 0) * p 1, cutZ ε b (p 0) * p 2]

variable {η ε : ℝ}

theorem cutY_pos (hη : 0 < η) (hε : 0 < ε) (b : Bool) (a : ℝ) : 0 < cutY η ε b a := by
  cases b <;> rw [cutY]
  · exact lt_blend _ _ one_pos hε
  · exact lt_blend _ _ (meridianFactor_pos hη a) one_pos

theorem cutZ_pos (hε : 0 < ε) (b : Bool) (a : ℝ) : 0 < cutZ ε b a := by
  cases b <;> rw [cutZ]
  · exact lt_blend _ _ one_pos (circleFactor_pos a)
  · exact lt_blend _ _ hε one_pos

theorem isPositiveEmbeddingOn_cut (hη : 0 < η) (hε : 0 < ε) (b : Bool) :
    IsPositiveEmbeddingOn (standardOrientation 3) univ (cut η ε b) :=
  isPositiveEmbeddingOn_triangular (exists_hasDerivAt_cutAxis b) exists_hasDerivAt_id
    exists_hasDerivAt_id (contDiff_cutAxis b) contDiff_id contDiff_id
    (by cases b
        · exact contDiff_blend contDiff_const contDiff_const
        · exact contDiff_blend (contDiff_meridianFactor η) contDiff_const)
    (by cases b
        · exact contDiff_blend contDiff_const contDiff_circleFactor
        · exact contDiff_blend contDiff_const contDiff_const)
    (cutY_pos hη hε b) (cutZ_pos hε b)

/-- Beyond `4` on their own side the cuts are the identity. -/
theorem cut_eq_self {b : Bool} {p : V} (h : cond b (4 ≤ p 0) (p 0 ≤ -4)) : cut η ε b p = p := by
  ext i
  fin_cases i
  · simp [cut, cutAxis_eq_self h]
  · cases b
    · change p 0 ≤ -4 at h
      simp [cut, cutY, blend_eq_left (show (2 : ℝ) < 3 by norm_num) (show p 0 ≤ 2 by linarith)]
    · change 4 ≤ p 0 at h
      simp [cut, cutY, blend_eq_right (show (3 : ℝ) < 4 by norm_num) h]
  · cases b
    · change p 0 ≤ -4 at h
      simp [cut, cutZ, blend_eq_left (show (-4 : ℝ) < -3 by norm_num) h]
    · change 4 ≤ p 0 at h
      simp [cut, cutZ, blend_eq_right (show (-3 : ℝ) < -2 by norm_num)
        (show -2 ≤ p 0 by linarith)]

/-- A short edge with the box of its new end, or of its new leaf. -/
theorem cutDomain_bounds {b : Bool} {p : V} (hp : p ∈ cutDomain b slab) :
    (cond b (p 0 ∈ Icc (-13 : ℝ) 6) (p 0 ∈ Icc (-6 : ℝ) 13) ∧ |p 1| ≤ 2 ∧ |p 2| ≤ 2) ∧
      (p ∈ cutDomain b Constituent.leaf.region →
        cond b (1 / 4 ≤ (10 + p 0) ^ 2 + p 1 ^ 2) (1 / 4 ≤ (10 - p 0) ^ 2 + p 2 ^ 2)) := by
  refine ⟨?_, ?_⟩
  · rcases hp with h | ⟨q, ⟨⟨h0, h0'⟩, h1, h2⟩, rfl⟩
    · obtain ⟨⟨h0, h0'⟩, h1, h2⟩ := ClasperModels.mem_edgeRegion.1 h
      exact ⟨by cases b <;> exact ⟨by linarith, by linarith⟩, abs_le.2 h1, abs_le.2 h2⟩
    · cases b <;> simp [leafPlace, edgeTurn, joinMap] <;>
        exact ⟨⟨by linarith, by linarith⟩, by simpa using abs_le.2 (by assumption),
          by simpa using abs_le.2 (by assumption)⟩
  · rintro (h | ⟨q, ⟨-, hq⟩, rfl⟩)
    · obtain ⟨⟨h0, h0'⟩, -, -⟩ := ClasperModels.mem_edgeRegion.1 h
      cases b <;> simp only [cond_true, cond_false] <;> nlinarith
    · cases b <;> simp [leafPlace, edgeTurn, joinMap] <;> simpa using hq

/-- Thin enough, the two maps cut the edge. -/
theorem exists_isEdgeCut (hη : 0 < η) (hη' : η ≤ 1 / 20) : ∃ ε, 0 < ε ∧ IsEdgeCut (cut η ε) := by
  obtain ⟨a₁, -, h₁⟩ := isCompact_Icc.exists_isMinOn (s := Icc (-13 : ℝ) 13) ⟨0, by norm_num⟩
    (contDiff_circleFactor.continuous).continuousOn
  obtain ⟨a₂, -, h₂⟩ := isCompact_Icc.exists_isMinOn (s := Icc (-13 : ℝ) 13) ⟨0, by norm_num⟩
    (contDiff_meridianFactor η).continuous.continuousOn
  set ε := min 1 (min (circleFactor a₁) (meridianFactor η a₂) * (3 / 20)) with hεdef
  have hε : 0 < ε :=
    lt_min one_pos (mul_pos (lt_min (circleFactor_pos _) (meridianFactor_pos hη _)) (by norm_num))
  have hle : ∀ a ∈ Icc (-13 : ℝ) 13,
      ε ≤ circleFactor a * (3 / 20) ∧ ε ≤ meridianFactor η a * (3 / 20) := fun a ha =>
    ⟨(min_le_right _ _).trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (h₁ ha))
        (by norm_num)),
      (min_le_right _ _).trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (h₂ ha))
        (by norm_num))⟩
  have hε1 : ε ≤ 1 := min_le_left _ _
  refine ⟨ε, hε, ⟨isPositiveEmbeddingOn_cut hη hε, fun b p hp => ?_, fun b p hp => ?_,
    fun b => ?_, ?_⟩⟩
  · obtain ⟨q, ⟨⟨h4, -⟩, -, -⟩, rfl⟩ := hp
    exact cut_eq_self (by cases b <;> simp [edgeTurn] <;> linarith)
  · obtain ⟨⟨h0, h1, h2⟩, -⟩ := cutDomain_bounds hp
    have hx := cutAxis_mem h0
    have hY : cutY η ε b (p 0) ≤ 1 := by
      cases b <;> rw [cutY]
      · exact blend_le _ _ le_rfl hε1
      · refine blend_le _ _ ?_ le_rfl
        have ho := le_ovalFactor (a := -(p 0)) (by linarith [h0.2]) (by linarith [h0.1])
        have hq := holeQuot_mem (2 / 13 * p 0 + 10 / 13)
        have hs : √(holeQuot (2 / 13 * p 0 + 10 / 13) / ovalFactor (-(p 0))) ≤ 52 :=
          (Real.sqrt_le_left (by norm_num)).2 ((div_le_iff₀ (ovalFactor_pos _)).2
            (by nlinarith [hq.2]))
        rw [meridianFactor]
        nlinarith [Real.sqrt_nonneg (holeQuot (2 / 13 * p 0 + 10 / 13) / ovalFactor (-(p 0)))]
    have hZ : cutZ ε b (p 0) ≤ 1 := by
      cases b <;> rw [cutZ]
      · refine blend_le _ _ le_rfl ?_
        rw [circleFactor, div_le_one (Real.sqrt_pos.2 (ovalFactor_pos _)),
          Real.le_sqrt (by norm_num) (ovalFactor_pos _).le]
        linarith [le_ovalFactor h0.1 h0.2]
      · exact blend_le _ _ hε1 le_rfl
    refine ClasperModels.mem_edgeRegion.2 ⟨?_, abs_le.1 ?_, abs_le.1 ?_⟩
    · cases b <;> simp [cut] <;> exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · simp [cut, abs_mul, abs_of_pos (cutY_pos hη hε b (p 0))]
      nlinarith [abs_nonneg (p 1), cutY_pos hη hε b (p 0)]
    · simp [cut, abs_mul, abs_of_pos (cutZ_pos hε b (p 0))]
      nlinarith [abs_nonneg (p 2), cutZ_pos hε b (p 0)]
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, ⟨⟨h4, -⟩, -, -⟩, e⟩
    have hx := cutAxis_mem (cutDomain_bounds hp).1.1
    have e0 := congrArg (fun v : V => v 0) e
    cases b <;> simp [cut, edgeTurn] at e0 <;> linarith [hx.1, hx.2]
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', e⟩
    have hS := ClasperModels.region_subset_slab (k := .leaf) Constituent.noConfusion
    obtain ⟨⟨h0, -, h2⟩, hr⟩ := cutDomain_bounds (cutDomain_mono hS hp)
    obtain ⟨⟨h0', h1', h2'⟩, hr'⟩ := cutDomain_bounds (cutDomain_mono hS hp')
    specialize hr hp
    specialize hr' hp'
    simp only [cond_true, cond_false] at h0 h0' hr hr'
    have h1 := (cutDomain_bounds (cutDomain_mono hS hp)).1.2.1
    have e0 : cutAxis true (p' 0) = cutAxis false (p 0) := by
      simpa [cut] using congrArg (fun v : V => v 0) e
    have e1 : cutY η ε true (p' 0) * p' 1 = cutY η ε false (p 0) * p 1 := by
      simpa [cut] using congrArg (fun v : V => v 1) e
    have e2 : cutZ ε true (p' 0) * p' 2 = cutZ ε false (p 0) * p 2 := by
      simpa [cut] using congrArg (fun v : V => v 2) e
    -- the first cut is right of the far wall of the second hole
    have hX : 121 / 169 ≤ 2 / 13 * p 0 + -10 / 13 := by
      have hmin : axisMap (121 / 169) ≤ cutAxis true (p' 0) := by
        refine le_of_eq_of_le ?_ ((strictMono_cutAxis true).monotone h0'.1)
        rw [cutAxis_true_eq (by norm_num), ovalParam, holeShift_eq_self (.inl (by norm_num)),
          radius_eq_affine (by norm_num) (by norm_num)]
        norm_num
      by_contra hlt
      push Not at hlt
      rcases le_or_gt (-3) (p 0) with h | h
      · rw [e0, cutAxis_false_eq h] at hmin
        linarith [strictMono_axisMap hlt, hmin]
      · have h3 := strictMono_cutAxis false h
        rw [cutAxis_false_eq le_rfl] at h3
        linarith [strictMono_axisMap (show (2 / 13 * (-3) + -10 / 13 : ℝ) < 121 / 169 by norm_num)]
    rw [cutAxis_false_eq (by linarith)] at e0
    -- the second is in its new leaf
    have ha' : p' 0 < -48 / 5 := by
      by_contra hge
      push Not at hge
      have h3 : axisMap (12 / 5) ≤ cutAxis true (-48 / 5) := by
        have h := le_holeShift (u := 2 / 13 * (-48 / 5) + 10 / 13) (by norm_num)
        rw [cutAxis_true_eq (by norm_num), ovalParam]
        refine strictMono_axisMap.monotone ?_
        rw [radius_eq_eight (by linarith)]
        linarith
      have h4 := (strictMono_cutAxis true).monotone hge
      rw [e0] at h4
      linarith [strictMono_axisMap (show 2 / 13 * p 0 + -10 / 13 < 12 / 5 by linarith [h0.2])]
    rw [cutAxis_true_eq (by linarith)] at e0
    have eX := strictMono_axisMap.injective e0
    -- both are thin
    have hY : cutY η ε false (p 0) = ε := by
      rw [cutY, blend_eq_right (by norm_num) (by linarith)]
    have hY' : cutY η ε true (p' 0) = meridianFactor η (p' 0) := by
      rw [cutY, blend_eq_left (by norm_num) (by linarith)]
    have hZ : cutZ ε false (p 0) = circleFactor (p 0) := by
      rw [cutZ, blend_eq_right (by norm_num) (by linarith)]
    have hZ' : cutZ ε true (p' 0) = ε := by
      rw [cutZ, blend_eq_left (by norm_num) (by linarith)]
    rw [hY, hY'] at e1
    rw [hZ, hZ'] at e2
    have hy : |p' 1| ≤ 3 / 10 := by
      have h := congrArg abs e1
      rw [abs_mul, abs_mul, abs_of_pos hε, abs_of_pos (meridianFactor_pos hη _)] at h
      nlinarith [(hle (p' 0) ⟨h0'.1, by linarith⟩).2, abs_nonneg (p 1),
        meridianFactor_pos hη (p' 0)]
    have hz : |p 2| ≤ 3 / 10 := by
      have h := congrArg abs e2
      rw [abs_mul, abs_mul, abs_of_pos hε, abs_of_pos (circleFactor_pos _)] at h
      nlinarith [(hle (p 0) ⟨by linarith, h0.2⟩).1, abs_nonneg (p' 2), circleFactor_pos (p 0)]
    have hq' : p' 0 ≤ -52 / 5 := by
      nlinarith [sq_abs (p' 1), abs_nonneg (p' 1)]
    have hq : 52 / 5 ≤ p 0 := by
      by_contra hlt
      nlinarith [sq_abs (p 2), abs_nonneg (p 2)]
    rw [ovalParam, holeShift_eq_self (.inl (by linarith))] at eX
    rw [radius_eq_affine (by linarith [h0'.1]) (by linarith)] at eX
    linarith

end Canon.SplitModel
