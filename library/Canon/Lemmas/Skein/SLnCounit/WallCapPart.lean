/-
The straightened trivial arc at the wall with its collars, drawn in the column.
-/
import Canon.Lemmas.Skein.SLnCounit.WallArcStraightening
import Canon.Lemmas.Skein.SLnCounit.WallBox
import Canon.Lemmas.Skein.SLnCounit.WallExchange
import Canon.Lemmas.Skein.SLnCounit.WallParts
import Canon.Lemmas.Skein.SLnCounit.WallPictureFrames
import Canon.Lemmas.Skein.SLnCounit.WallTurns
import Canon.Lemmas.Tangle.Reparam

/-!
# The trivial arc at the wall in the column

The trivial arc at the wall, with straight ends, and the collars over its two ends form one curve
in the lower half of the cube.  In the coordinates of the column it is a turn with its ends on
the top, and pushed onto the middle plane it is the turn that the column shows in the upper half
over the middle of a row.  Both turns have the entries of the cup matrix.

## Main definitions

* `Skein.SLnCounit.capLift`: the profile of the straightened arc, constant outside of the arc.
* `Skein.SLnCounit.capCurve`: the arc with its collars.
* `Skein.SLnCounit.capDrawn`: a curve over it in the coordinates of the column.

## Main results

* `Skein.SLnCounit.exists_capAtWallPart`: the arc and the collars as diagrams.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein WebPicture

variable {r ρ ε : ℝ} {Z : ℝ → ℝ}

/-- The levels of a column are an increasing diffeomorphism of the line. -/
theorem IsColumnLevel.isIncrDiffeo (hZ : IsColumnLevel r Z) : TangleB.IsIncrDiffeo Z := by
  refine ⟨hZ.contDiff, hZ.deriv_pos, fun w => ?_⟩
  set c := (1 / 4 : ℝ) - 11 / 8 * r
  set lo := min (w - c) (1 / 20)
  set hi := max w (45 / 100)
  have h1 : Z lo ≤ w := by
    rw [hZ.eq_add lo (min_le_right _ _)]
    have : lo ≤ w - (1 / 4 - 11 / 8 * r) := min_le_left _ _
    linarith
  have h2 : w ≤ Z hi := by
    rw [hZ.eq_self hi (le_max_right _ _)]
    exact le_max_left _ _
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc
    ((min_le_right (w - c) (1 / 20)).trans
      (le_trans (by norm_num) (le_max_right w (45 / 100 : ℝ))))
    hZ.contDiff.continuous.continuousOn (show w ∈ Icc (Z lo) (Z hi) from ⟨h1, h2⟩)
  exact ⟨t, ht⟩

/-! ### The profile -/

/-- The profile of the straightened arc, constant beyond its ends. -/
def capLift (ε t : ℝ) : ℝ :=
  capProfile ε (max (-1 / 2) (min (1 / 2) t))

/-- On the arc it is the profile. -/
theorem capLift_of_mem {t : ℝ} (ht : t ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    capLift ε t = capProfile ε t := by
  rw [capLift, min_eq_right ht.2, max_eq_right ht.1]

/-- Near the upper end it is one half. -/
theorem capLift_upper (hε : 0 < ε) (hε' : ε ≤ 1 / 16) {t : ℝ} (ht : 0 ≤ t)
    (hx : 1 / 4 - t ^ 2 ≤ ε) : capLift ε t = 1 / 2 := by
  rw [capLift]
  rcases le_total t (1 / 2) with h | h
  · rw [min_eq_right h, max_eq_right (by linarith)]
    exact capProfile_upper hε hε' ⟨ht, h⟩ hx
  · rw [min_eq_left h, max_eq_right (by norm_num)]
    exact capProfile_upper hε hε' ⟨by norm_num, le_rfl⟩ (by linarith)

/-- Near the lower end it is minus one half. -/
theorem capLift_lower (hε : 0 < ε) (hε' : ε ≤ 1 / 16) {t : ℝ} (ht : t ≤ 0)
    (hx : 1 / 4 - t ^ 2 ≤ ε) : capLift ε t = -1 / 2 := by
  rw [capLift, min_eq_right (by linarith : t ≤ 1 / 2)]
  rcases le_total (-1 / 2) t with h | h
  · rw [max_eq_right h]
    exact capProfile_lower hε hε' ⟨h, ht⟩ hx
  · rw [max_eq_left h]
    exact capProfile_lower hε hε' ⟨le_rfl, by norm_num⟩ (by linarith)

/-- From the straight upper end on it is constant. -/
theorem capLift_eventuallyEq_upper (hε : 0 < ε) (hε' : ε ≤ 1 / 16) {t : ℝ} (ht : 0 < t)
    (hx : 1 / 4 - t ^ 2 < ε) : capLift ε =ᶠ[𝓝 t] fun _ => 1 / 2 := by
  filter_upwards [Ioi_mem_nhds ht,
    (show ContinuousAt (fun s : ℝ => 1 / 4 - s ^ 2) t by fun_prop).eventually_lt_const hx]
    with s hs hs'
  exact capLift_upper hε hε' (le_of_lt hs) hs'.le

/-- Up to the straight lower end it is constant. -/
theorem capLift_eventuallyEq_lower (hε : 0 < ε) (hε' : ε ≤ 1 / 16) {t : ℝ} (ht : t < 0)
    (hx : 1 / 4 - t ^ 2 < ε) : capLift ε =ᶠ[𝓝 t] fun _ => -1 / 2 := by
  filter_upwards [Iio_mem_nhds ht,
    (show ContinuousAt (fun s : ℝ => 1 / 4 - s ^ 2) t by fun_prop).eventually_lt_const hx]
    with s hs hs'
  exact capLift_lower hε hε' (le_of_lt hs) hs'.le

/-- Inside the arc it is the profile. -/
theorem capLift_eventuallyEq {t : ℝ} (ht : |t| < 1 / 2) :
    capLift ε =ᶠ[𝓝 t] capProfile ε := by
  filter_upwards [Ioo_mem_nhds (abs_lt.1 ht).1 (abs_lt.1 ht).2] with s hs
  exact capLift_of_mem ⟨by linarith [hs.1], hs.2.le⟩

/-- It is smooth. -/
theorem contDiff_capLift (hε : 0 < ε) (hε' : ε ≤ 1 / 16) : ContDiff ℝ ∞ (capLift ε) := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  rcases lt_or_ge |t| (1 / 2) with h | h
  · exact (contDiff_capProfile hε hε').contDiffAt.congr_of_eventuallyEq (capLift_eventuallyEq h)
  · have hx : 1 / 4 - t ^ 2 < ε := by nlinarith [sq_abs t, abs_nonneg t]
    rcases lt_trichotomy t 0 with h0 | h0 | h0
    · exact contDiffAt_const.congr_of_eventuallyEq (capLift_eventuallyEq_lower hε hε' h0 hx)
    · subst h0
      norm_num at h
    · exact contDiffAt_const.congr_of_eventuallyEq (capLift_eventuallyEq_upper hε hε' h0 hx)

/-- Between the straight ends it increases. -/
theorem deriv_capLift_pos (hε : 0 < ε) (hε' : ε ≤ 1 / 16) {t : ℝ} (hx : ε < 1 / 4 - t ^ 2) :
    0 < deriv (capLift ε) t := by
  have h : |t| < 1 / 2 := abs_lt.2 ⟨by nlinarith, by nlinarith⟩
  rw [(capLift_eventuallyEq h).deriv_eq]
  exact deriv_capProfile_pos hε hε' hx

/-- It never decreases. -/
theorem deriv_capLift_nonneg (hε : 0 < ε) (hε' : ε ≤ 1 / 16) (t : ℝ) :
    0 ≤ deriv (capLift ε) t := by
  rcases lt_or_ge ε (1 / 4 - t ^ 2) with hx | hx
  · exact (deriv_capLift_pos hε hε' hx).le
  have hd := ((contDiff_capLift hε hε').differentiable (by simp) t).hasDerivAt
  rcases le_total 0 t with h | h
  · have hc : EqOn (capLift ε) (fun _ => 1 / 2) (Ici t) := fun s hs =>
      capLift_upper hε hε' (h.trans hs) (by nlinarith [mem_Ici.1 hs])
    exact ((uniqueDiffOn_Ici t t self_mem_Ici).eq_deriv _ hd.hasDerivWithinAt
      ((hasDerivWithinAt_const t (Ici t) (1 / 2 : ℝ)).congr hc (hc self_mem_Ici))).ge
  · have hc : EqOn (capLift ε) (fun _ => -1 / 2) (Iic t) := fun s hs =>
      capLift_lower hε hε' (le_trans hs h) (by nlinarith [mem_Iic.1 hs])
    exact ((uniqueDiffOn_Iic t t self_mem_Iic).eq_deriv _ hd.hasDerivWithinAt
      ((hasDerivWithinAt_const t (Iic t) (-1 / 2 : ℝ)).congr hc (hc self_mem_Iic))).ge

/-- It lies between the two ends. -/
theorem abs_capLift_le (hε : 0 < ε) (hε' : ε ≤ 1 / 16) (t : ℝ) : |capLift ε t| ≤ 1 / 2 := by
  have hm : Monotone (capLift ε) :=
    monotone_of_deriv_nonneg ((contDiff_capLift hε hε').differentiable (by simp))
      (deriv_capLift_nonneg hε hε')
  rw [abs_le]
  constructor
  · have := hm (min_le_left t (-1 / 2))
    rw [capLift_lower hε hε' ((min_le_right t _).trans (by norm_num))
      (by nlinarith [min_le_right t (-1 / 2)])] at this
    linarith
  · have := hm (le_max_left t (1 / 2))
    rwa [capLift_upper hε hε' (le_trans (by norm_num) (le_max_right t (1 / 2 : ℝ)))
      (by nlinarith [le_max_right t (1 / 2 : ℝ)])] at this

/-! ### The curve -/

/-- The level of the arc and its collars in the lower half of the cube. -/
def capHeight (r t : ℝ) : ℝ :=
  1 / 2 + r * (t ^ 2 - 1 / 4)

/-- The parameter at which the collars end. -/
def capSpan (r : ℝ) : ℝ :=
  √(1 / 4 + 1 / (2 * r))

/-- The straightened arc and the collars over its two ends. -/
def capCurve (r ε t : ℝ) : ℝ × ℝ × ℝ :=
  collarCurve r (capLift ε t) (1 / 2 + (1 / 2 + 5 / 12 * capLift ε t) / 4) (capHeight r t)

/-- A curve over the arc and the collars in the coordinates of the column, with a given first
coordinate. -/
def capDrawn (r ε : ℝ) (Z X : ℝ → ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  (X t, 1 / 2 + 5 / 12 * capLift ε t, 2 * Function.invFun Z (capHeight r t / 2))

/-- The level is smooth. -/
theorem contDiff_capHeight (r : ℝ) : ContDiff ℝ ∞ (capHeight r) :=
  contDiff_const.add (contDiff_const.mul ((contDiff_id.pow 2).sub contDiff_const))

/-- The derivative of the level. -/
theorem hasDerivAt_capHeight (r t : ℝ) : HasDerivAt (capHeight r) (2 * r * t) t :=
  ((((hasDerivAt_pow 2 t).sub_const (1 / 4)).const_mul r).const_add (1 / 2)).congr_deriv
    (by simp; ring)

/-- The square of the parameter at which the collars end. -/
theorem mul_sq_capSpan (hr : 0 < r) : r * capSpan r ^ 2 = r / 4 + 1 / 2 := by
  rw [capSpan, Real.sq_sqrt (by positivity)]
  field_simp

/-- The collars are long. -/
theorem four_le_capSpan (hr : 0 < r) (hr' : r ≤ 1 / 32) : 4 ≤ capSpan r := by
  refine Real.le_sqrt_of_sq_le ?_
  have : (16 : ℝ) ≤ 1 / (2 * r) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  linarith

/-- Above the level one half the levels are those of the collars. -/
theorem image_capHeight (hr : 0 < r) (hr' : r ≤ 1 / 32) :
    capHeight r '' Icc (1 / 2) (capSpan r) = Icc (1 / 2) 1 ∧
      capHeight r '' Icc (-capSpan r) (-1 / 2) = Icc (1 / 2) 1 := by
  have hT := mul_sq_capSpan hr
  have h4 := four_le_capSpan hr hr'
  have hs : ∀ z ∈ Icc (1 / 2 : ℝ) 1, ∃ t ∈ Icc (1 / 2 : ℝ) (capSpan r),
      capHeight r t = z ∧ capHeight r (-t) = z := fun z hz => by
    have h0 : (1 / 4 : ℝ) ≤ 1 / 4 + (z - 1 / 2) / r :=
      le_add_of_nonneg_right (div_nonneg (by linarith [hz.1]) hr.le)
    refine ⟨√(1 / 4 + (z - 1 / 2) / r), ⟨Real.le_sqrt_of_sq_le (by linarith), ?_⟩, ?_, ?_⟩
    · refine Real.sqrt_le_sqrt (add_le_add_right ?_ _)
      rw [div_le_div_iff₀ hr (by linarith)]
      nlinarith [hz.2]
    all_goals
      simp only [capHeight, neg_sq]
      rw [Real.sq_sqrt (by linarith)]
      field_simp
      ring
  constructor <;> ext z <;> constructor
  · rintro ⟨t, ht, rfl⟩
    have h1 : (1 / 2 : ℝ) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by norm_num) ht.1 2
    have h2 : t ^ 2 ≤ capSpan r ^ 2 := pow_le_pow_left₀ (by linarith [ht.1]) ht.2 2
    simp only [capHeight]
    exact ⟨by nlinarith, by nlinarith⟩
  · intro hz
    obtain ⟨t, ht, e, -⟩ := hs z hz
    exact ⟨t, ht, e⟩
  · rintro ⟨t, ht, rfl⟩
    have h1 : (1 / 2 : ℝ) ^ 2 ≤ (-t) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [ht.2]) 2
    have h2 : (-t) ^ 2 ≤ capSpan r ^ 2 :=
      pow_le_pow_left₀ (by linarith [ht.2]) (by linarith [ht.1]) 2
    rw [neg_sq] at h1 h2
    simp only [capHeight]
    exact ⟨by nlinarith, by nlinarith⟩
  · intro hz
    obtain ⟨t, ht, -, e⟩ := hs z hz
    exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, e⟩

/-- The curve is smooth. -/
theorem contDiff_capCurve (hε : 0 < ε) (hε' : ε ≤ 1 / 16) :
    ContDiff ℝ ∞ (capCurve r ε) := by
  have hU := contDiff_capLift hε hε'
  have hH := contDiff_capHeight r
  have hS : ∀ a b : ℝ, ContDiff ℝ ∞ fun t => smoothStep a b (capHeight r t) := fun a b =>
    (contDiff_smoothStep a b).comp hH
  unfold capCurve collarCurve
  fun_prop

/-! ### Framed points -/

/-- The framed points of a curve run through with another parameter. -/
theorem framedSet_eq_of_comp {K K' : Set ℝ} {c C : ℝ → ℝ × ℝ × ℝ} {l : ℝ → ℝ} {b k : Bool}
    {ν : ℝ × ℝ × ℝ} (hK : l '' K = K') (hC : Differentiable ℝ C)
    (hc : ∀ t ∈ K, c =ᶠ[𝓝 t] C ∘ l)
    (hl : ∀ t ∈ K, DifferentiableAt ℝ l t ∧ 0 < outward b * outward k * deriv l t) :
    framedSet K c (fun t => outward b • deriv c t) (fun _ => ν) =
      framedSet K' C (fun t => outward k • deriv C t) fun _ => ν := by
  have hF : ∀ t ∈ K, SameFrame (outward k • deriv C (l t)) ν (outward b • deriv c t) ν := by
    intro t ht
    refine ⟨outward b * outward k * deriv l t, 1, 0, (hl t ht).2, one_pos, ?_, by simp⟩
    rw [(hc t ht).deriv_eq, deriv.scomp t (hC _) (hl t ht).1, smul_smul, smul_smul]
    congr 1
    cases k <;> simp [outward]
  subst hK
  ext z
  constructor
  · rintro ⟨t, ht, hp, hs⟩
    exact ⟨l t, mem_image_of_mem l ht, hp.trans (hc t ht).self_of_nhds, (hF t ht).trans hs⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, hp, hs⟩
    exact ⟨t, ht, hp.trans (hc t ht).self_of_nhds.symm, (hF t ht).symm.trans hs⟩

/-- **The straightened arc in the box.** -/
theorem wallFrame_capAtWall (hr : 0 < r) (hρ : 1 / 2 ≤ ρ) (hε : 0 < ε) (hε' : ε ≤ 1 / 16)
    (b : Bool) {g : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    (hg : Differentiable ℝ g)
    (hgt : ∀ t ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      g (!₂[1 / 4 - t ^ 2, t], t) = (!₂[1 / 4 - t ^ 2, capProfile ε t], capProfile ε t) ∧
        fderiv ℝ g (!₂[1 / 4 - t ^ 2, t], t) (0, 1) = (0, 1)) :
    wallFrame r g '' (capAtWall b ∩ pairsOver (standardWallBox ρ)) =
      framedSet (Icc (-1 / 2) (1 / 2)) (capCurve r ε)
        (fun t => outward b • deriv (capCurve r ε) t) fun _ => (1, 0, 0) := by
  set arc : ℝ → ModelVec := fun t => (!₂[1 / 4 - t ^ 2, t], t) with harc
  set K := Icc (-1 / 2 : ℝ) (1 / 2)
  have h0 : ∀ t ∈ K, 0 ≤ (arc t).1 0 := fun t ht => by
    simp only [harc]
    simp
    nlinarith [ht.1, ht.2]
  have huniq : UniqueDiffOn ℝ K := uniqueDiffOn_Icc (by norm_num)
  have hd : ∀ t, HasDerivAt arc ((!₂[-(2 * t), 1] : EuclideanSpace ℝ (Fin 2)), 1) t := fun t => by
    refine HasDerivAt.prodMk ?_ (hasDerivAt_id t)
    have h : HasDerivAt (fun u : ℝ => (![1 / 4 - u ^ 2, u] : Fin 2 → ℝ)) ![-(2 * t), 1] t :=
      hasDerivAt_pi.2 fun i => by
        fin_cases i
        · simpa using (hasDerivAt_pow 2 t).const_sub (1 / 4 : ℝ)
        · exact hasDerivAt_id t
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      t h
  have hpt : ∀ t ∈ K, wallMap r (g (arc t)) = capCurve r ε t := fun t ht => by
    have hz : capHeight r t ≤ 1 / 2 := by
      have : t ^ 2 ≤ 1 / 4 := by nlinarith [ht.1, ht.2]
      simp only [capHeight]
      nlinarith
    simp only [harc, (hgt t ht).1, wallMap, capCurve, collarCurve, capLift_of_mem ht,
      smoothStep_of_le (show (8 / 10 : ℝ) < 9 / 10 by norm_num)
        (by linarith : capHeight r t ≤ 8 / 10),
      smoothStep_of_le (show (6 / 10 : ℝ) < 7 / 10 by norm_num)
        (by linarith : capHeight r t ≤ 6 / 10)]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (simp [capHeight]; try ring)
  have hvel : ∀ t ∈ K, wallLin r (fderiv ℝ g (arc t) (!₂[-(2 * t), 1], 1)) =
      deriv (capCurve r ε) t := fun t ht =>
    (huniq t ht).eq_deriv _
      ((((hasFDerivAt_wallMap r _).comp_hasDerivAt t
        ((hg _).hasFDerivAt.comp_hasDerivAt t (hd t))).hasDerivWithinAt).congr
          (fun u hu => (hpt u hu).symm) (hpt t ht).symm)
      (((contDiff_capCurve hε hε').differentiable (by simp) t).hasDerivAt.hasDerivWithinAt)
  have hK : {t ∈ K | modelPoint (arc t) ∈ standardWallBox ρ} = K := by
    refine sep_eq_self_iff_mem_true.2 fun t ht => ?_
    have e := coe_modelPoint (h0 t ht)
    simp only [harc, Prod.mk.injEq] at e
    simp only [standardWallBox, harc, mem_ofPred_eq]
    rw [e.1, e.2]
    refine ⟨abs_le.2 ⟨by linarith [ht.1], ht.2.trans hρ⟩, ?_, ?_⟩
    · simpa using abs_le.2 (⟨by linarith [ht.1], by linarith [ht.2]⟩ : -(6 / 5 : ℝ) ≤ t ∧ t ≤ 6 / 5)
    · simp
      nlinarith
  have hset : capAtWall b = oriented b
      (⋃ _ : Unit, framedPoints (modelCurve arc fun _ => (0, 1)) K) := by
    rw [iUnion_const]
    rfl
  rw [hset, image_wallFrame_iUnion r g (fun _ t _ => (hd t).hasDerivWithinAt)
    (fun _ t ht => h0 t ht) huniq b, iUnion_const, hK]
  refine framedSet_congr hpt fun t ht => ⟨1, r⁻¹, 0, one_pos, inv_pos.2 hr, ?_, ?_⟩
  · rw [one_smul, hvel t ht]
  · rw [(hgt t ht).2]
    simp [wallLin, hr.ne']

/-- **The arc and the two collars are one curve.** -/
theorem framedSet_capCurve (hr : 0 < r) (hr' : r ≤ 1 / 32) (hρ : 1 / 2 ≤ ρ) (hε : 0 < ε)
    (hε' : ε ≤ 1 / 16) (b : Bool)
    {g : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ} (hg : Differentiable ℝ g)
    (hgt : ∀ t ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      g (!₂[1 / 4 - t ^ 2, t], t) = (!₂[1 / 4 - t ^ 2, capProfile ε t], capProfile ε t) ∧
        fderiv ℝ g (!₂[1 / 4 - t ^ 2, t], t) (0, 1) = (0, 1)) :
    wallFrame r g '' (capAtWall b ∩ pairsOver (standardWallBox ρ)) ∪
        (collarSet r (-1 / 2) (1 / 2 + (1 / 2 - 5 / 24) / 4) (!b) ∪
          collarSet r (1 / 2) (1 / 2 + (1 / 2 + 5 / 24) / 4) b) =
      framedSet (Icc (-capSpan r) (capSpan r)) (capCurve r ε)
        (fun t => outward b • deriv (capCurve r ε) t) fun _ => (1, 0, 0) := by
  have h4 := four_le_capSpan hr hr'
  obtain ⟨hR, hL⟩ := image_capHeight hr hr'
  have hd : ∀ t, DifferentiableAt ℝ (capHeight r) t ∧ deriv (capHeight r) t = 2 * r * t :=
    fun t => ⟨(hasDerivAt_capHeight r t).differentiableAt, (hasDerivAt_capHeight r t).deriv⟩
  have eR : collarSet r (1 / 2) (1 / 2 + (1 / 2 + 5 / 24) / 4) b =
      framedSet (Icc (1 / 2) (capSpan r)) (capCurve r ε)
        (fun t => outward b • deriv (capCurve r ε) t) fun _ => (1, 0, 0) := by
    refine (framedSet_eq_of_comp hR
      ((contDiff_collarCurve _ _ _).differentiable (by simp)) (fun t ht => ?_)
      fun t ht => ⟨(hd t).1, ?_⟩).symm
    · filter_upwards [capLift_eventuallyEq_upper hε hε' (by linarith [ht.1] : 0 < t)
        (by nlinarith [ht.1])] with s hs
      simp only [capCurve, Function.comp_apply, hs]
      norm_num
    · rw [(hd t).2]
      have : (0 : ℝ) < 2 * r * t := by nlinarith [ht.1]
      cases b <;> simp [outward] <;> linarith
  have eL : collarSet r (-1 / 2) (1 / 2 + (1 / 2 - 5 / 24) / 4) (!b) =
      framedSet (Icc (-capSpan r) (-1 / 2)) (capCurve r ε)
        (fun t => outward b • deriv (capCurve r ε) t) fun _ => (1, 0, 0) := by
    refine (framedSet_eq_of_comp hL
      ((contDiff_collarCurve _ _ _).differentiable (by simp)) (fun t ht => ?_)
      fun t ht => ⟨(hd t).1, ?_⟩).symm
    · filter_upwards [capLift_eventuallyEq_lower hε hε' (by linarith [ht.2] : t < 0)
        (by nlinarith [ht.2])] with s hs
      simp only [capCurve, Function.comp_apply, hs]
      norm_num
    · rw [(hd t).2]
      have : 2 * r * t < 0 := by nlinarith [ht.2]
      cases b <;> simp [outward] <;> linarith
  rw [wallFrame_capAtWall hr hρ hε hε' b hg hgt, eR, eL]
  ext z
  simp only [framedSet, mem_union, mem_ofPred_eq]
  constructor
  · rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩ | ⟨t, ht, h⟩)
    all_goals exact ⟨t, ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩, h⟩
  · rintro ⟨t, ht, h⟩
    rcases le_total t (-1 / 2) with h1 | h1
    · exact Or.inr (Or.inl ⟨t, ⟨ht.1, h1⟩, h⟩)
    · rcases le_total t (1 / 2) with h2 | h2
      · exact Or.inl ⟨t, ⟨h1, h2⟩, h⟩
      · exact Or.inr (Or.inr ⟨t, ⟨h2, ht.2⟩, h⟩)

/-! ### The turns -/

/-- The height of the drawn curve: between the faces, and at the top at the ends. -/
theorem capDrawn_height (hr : 0 < r) (hZ : IsColumnLevel r Z) (X : ℝ → ℝ) :
    (∀ t, 0 < (capDrawn r ε Z X t).2.2 ∧
      Z (Function.invFun Z (capHeight r t / 2)) = capHeight r t / 2) ∧
    (∀ t, |t| = capSpan r → (capDrawn r ε Z X t).2.2 = 1) ∧
    ∀ t, |t| < capSpan r → (capDrawn r ε Z X t).2.2 < 1 := by
  have hI := hZ.isIncrDiffeo
  have hm := hI.invFun.strictMono
  have h0 : Function.invFun Z (1 / 4 - 11 / 8 * r) = 0 := by
    conv_lhs => rw [← zero_add (1 / 4 - 11 / 8 * r), ← hZ.eq_add 0 (by norm_num)]
    exact hI.invFun_apply 0
  have h1 : Function.invFun Z (1 / 2) = 1 / 2 := by
    conv_lhs => rw [← hZ.eq_self (1 / 2) (by norm_num)]
    exact hI.invFun_apply _
  have hT := mul_sq_capSpan hr
  have hT0 : 0 ≤ capSpan r := Real.sqrt_nonneg _
  refine ⟨fun t => ⟨?_, hI.apply_invFun _⟩, fun t ht => ?_, fun t ht => ?_⟩
  · have := hm (show 1 / 4 - 11 / 8 * r < capHeight r t / 2 by
      simp only [capHeight]
      nlinarith [sq_nonneg t])
    rw [h0] at this
    simp only [capDrawn]
    linarith
  · have : capHeight r t / 2 = 1 / 2 := by
      simp only [capHeight]
      rw [← sq_abs, ht]
      linarith
    simp only [capDrawn, this, h1]
    norm_num
  · have := hm (show capHeight r t / 2 < 1 / 2 by
      simp only [capHeight]
      rw [← sq_abs]
      have : |t| ^ 2 < capSpan r ^ 2 := pow_lt_pow_left₀ ht (abs_nonneg t) two_ne_zero
      nlinarith)
    rw [h1] at this
    simp only [capDrawn]
    linarith

/-- **A turn over the arc and the collars**, run through once. -/
theorem isTurnCurve_capDrawn (hr : 0 < r) (hr' : r ≤ 1 / 32) (hε : 0 < ε) (hε' : ε ≤ 1 / 16)
    (hZ : IsColumnLevel r Z) {X : ℝ → ℝ} (hX : ContDiff ℝ ∞ X)
    (hX' : ∀ t, X t ∈ Ioo (0 : ℝ) 1) (hend : ∀ t, 9 / 10 ≤ capHeight r t → X t = 1 / 2) :
    IsTurnCurve true ![1 / 2 - 5 / 24, 1 / 2 + 5 / 24]
      fun s => capDrawn r ε Z X (-capSpan r + (capSpan r - -capSpan r) * s) := by
  set T := capSpan r
  have h4 : 4 ≤ T := four_le_capSpan hr hr'
  have hI := hZ.isIncrDiffeo
  obtain ⟨hh, hh1, hlt⟩ := capDrawn_height (ε := ε) hr hZ X
  have hU := contDiff_capLift hε hε'
  have hl : ContDiff ℝ ∞ fun s => -T + (T - -T) * s :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  have hld : ∀ s, HasDerivAt (fun s => -T + (T - -T) * s) (2 * T) s := fun s =>
    (((hasDerivAt_id s).const_mul (T - -T)).const_add (-T)).congr_deriv (by ring)
  have hend' : ∀ t, 49 / 50 * T ≤ |t| → 9 / 10 ≤ capHeight r t := fun t ht => by
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) ht 2) hr.le
    rw [mul_pow, ← mul_assoc, mul_comm r, mul_assoc, mul_sq_capSpan hr, sq_abs] at h2
    simp only [capHeight]
    nlinarith
  refine ⟨?_, ⟨?_, ?_⟩, ⟨1 / 100, by norm_num, fun s => ⟨fun hs => ?_, fun hs => ?_⟩⟩,
    fun s hs => ?_, fun s _ => ?_, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_, fun s _ hs => ?_⟩
  · exact (hX.comp hl).prodMk ((contDiff_const.add (contDiff_const.mul (hU.comp hl))).prodMk
      (contDiff_const.mul (hI.invFun.contDiff.comp
        (((contDiff_capHeight r).comp hl).div_const 2))))
  · exact hh1 _ (by simp [abs_of_nonneg (by linarith : (0 : ℝ) ≤ T), T])
  · exact hh1 _ (by
      rw [show -T + (T - -T) * 1 = T by ring]
      exact abs_of_nonneg (by linarith))
  · have ht : -T + (T - -T) * s ≤ -(49 / 50 * T) := by nlinarith
    refine ⟨hend _ (hend' _ ?_), ?_⟩
    · rw [abs_of_nonpos (by linarith)]
      linarith
    · simp only [capDrawn, Matrix.cons_val_zero,
        capLift_lower hε hε' (show -T + (T - -T) * s ≤ 0 by linarith) (by nlinarith)]
      norm_num
  · have ht : 49 / 50 * T ≤ -T + (T - -T) * s := by nlinarith
    refine ⟨hend _ (hend' _ ?_), ?_⟩
    · rw [abs_of_nonneg (by linarith)]
      linarith
    · simp only [capDrawn, Matrix.cons_val_one, Matrix.cons_val_zero,
        capLift_upper hε hε' (show 0 ≤ -T + (T - -T) * s by linarith) (by nlinarith)]
      norm_num
  · have hU' := abs_le.1 (abs_capLift_le hε hε' (-T + (T - -T) * s))
    refine ⟨⟨hX' _, ?_, ?_⟩, (hh _).1, hlt _ (abs_lt.2 ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩)⟩
    · show 0 < 1 / 2 + 5 / 12 * capLift ε _
      linarith [hU'.1]
    · show 1 / 2 + 5 / 12 * capLift ε _ < 1
      linarith [hU'.2]
  · have hd := ((((hU.differentiable (by simp) _).hasDerivAt.comp s (hld s)).const_mul
      (5 / 12 : ℝ)).const_add (1 / 2)).deriv
    simp only [Function.comp_apply] at hd
    simp only [capDrawn, hd]
    have := deriv_capLift_nonneg hε hε' (-T + (T - -T) * s)
    positivity
  · have hd := ((((hU.differentiable (by simp) _).hasDerivAt.comp (1 / 2) (hld _)).const_mul
      (5 / 12 : ℝ)).const_add (1 / 2)).deriv
    simp only [Function.comp_apply] at hd
    simp only [capDrawn, hd]
    have h := deriv_capLift_pos hε hε' (t := -T + (T - -T) * (1 / 2)) (by
      rw [show -T + (T - -T) * (1 / 2) = 0 by ring]
      linarith)
    positivity
  · have hd := (((hI.invFun.contDiff.differentiable (by simp) _).hasDerivAt.comp s
      (((hasDerivAt_capHeight r _).comp s (hld s)).div_const 2)).const_mul 2).deriv
    simp only [Function.comp_apply] at hd
    simp only [capDrawn, hd, outward, if_true, one_mul]
    have h1 := hI.invFun.deriv_pos (capHeight r (-T + (T - -T) * s) / 2)
    have h2 : 0 < (s - 1 / 2) ^ 2 := pow_two_pos_of_ne_zero (sub_ne_zero.2 hs)
    calc (0 : ℝ) < deriv (Function.invFun Z) (capHeight r (-T + (T - -T) * s) / 2) *
          (8 * r * T ^ 2 * (s - 1 / 2) ^ 2) := by positivity
      _ = _ := by ring

variable {R : Type u} [CommRing R] {n : ℕ} (v : Rˣ)

/-- **A drawing of the turn**, directed along the arc if `b`. -/
theorem exists_capDrawing (hr : 0 < r) (hr' : r ≤ 1 / 32) (hε : 0 < ε) (hε' : ε ≤ 1 / 16)
    (hZ : IsColumnLevel r Z) {X : ℝ → ℝ} (hX : ContDiff ℝ ∞ X)
    (hX' : ∀ t, X t ∈ Ioo (0 : ℝ) 1) (hend : ∀ t, 9 / 10 ≤ capHeight r t → X t = 1 / 2) (b : Bool)
    (hq : ∀ i, ![1 / 2 - 5 / 24, 1 / 2 + 5 / 24] i ∈ Ioo (0 : ℝ) 1)
    (hmono : StrictMono (![1 / 2 - 5 / 24, 1 / 2 + 5 / 24] : Fin 2 → ℝ)) :
    ∃ D : Diagram (Boundary.empty : Boundary (VectorCat R n v))
        (endRow v ![!b, b] ![1 / 2 - 5 / 24, 1 / 2 + 5 / 24] hq hmono),
      D.figure = curveFigure (fun s => capDrawn r ε Z X (-capSpan r + (capSpan r - -capSpan r) * s))
          (fun _ => (1, 0, 0)) (outward b) (colour v) ∧
        ∀ a c : Fin n, entry (D.presentedVal (VectorCat.isRibbon_twist v)
          Boundary.isCentred_empty isCentred_endRow) [] [a, c] =
            cupMat v PUnit.unit (a, c) := by
  have h := isTurnCurve_capDrawn hr hr' hε hε' hZ hX hX' hend
  cases b
  · exact exists_turn_top v hq hmono true h
  · exact exists_turn_top v hq hmono false h

/-- **The trivial arc at the wall in the column.**  The straightened arc and the collars over
its ends are drawn by one diagram in the column, a second diagram is what the column shows of
it over the middle of a row, and both have the entries of the cup matrix. -/
theorem exists_capAtWallPart (b : Bool) (hr : 0 < r) (hr' : r ≤ 1 / 32)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hρ' : 3 / 4 ≤ ρ) (hZ : IsColumnLevel r Z)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 16)
    {g : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ} (hg : Differentiable ℝ g)
    (hgt : ∀ t ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      g (!₂[1 / 4 - t ^ 2, t], t) = (!₂[1 / 4 - t ^ 2, capProfile ε t], capProfile ε t) ∧
        fderiv ℝ g (!₂[1 / 4 - t ^ 2, t], t) (0, 1) = (0, 1))
    (hq : ∀ i, ![1 / 2 - 5 / 24, 1 / 2 + 5 / 24] i ∈ Ioo (0 : ℝ) 1)
    (hmono : StrictMono (![1 / 2 - 5 / 24, 1 / 2 + 5 / 24] : Fin 2 → ℝ)) :
    ∃ D P : Diagram (Boundary.empty : Boundary (VectorCat R n v))
        (endRow v ![!b, b] ![1 / 2 - 5 / 24, 1 / 2 + 5 / 24] hq hmono),
      (D.figure.map (squeeze false)).map (column r ρ Z) =
          lowFigure v (wallFrame r g '' (capAtWall b ∩ pairsOver (standardWallBox ρ)) ∪
            (collarSet r (-1 / 2) (1 / 2 + (1 / 2 - 5 / 24) / 4) (!b) ∪
              collarSet r (1 / 2) (1 / 2 + (1 / 2 + 5 / 24) / 4) b)) ∧
        P.figure.map middleTop = (P.figure.map (squeeze true)).map (column r ρ Z) ∧
        (∀ a c : Fin n, entry (D.presentedVal (VectorCat.isRibbon_twist v)
          Boundary.isCentred_empty isCentred_endRow) [] [a, c] =
            cupMat v PUnit.unit (a, c)) ∧
        ∀ a c : Fin n, entry (P.presentedVal (VectorCat.isRibbon_twist v)
          Boundary.isCentred_empty isCentred_endRow) [] [a, c] =
            cupMat v PUnit.unit (a, c) := by
  have hU := contDiff_capLift hε hε'
  have hH := contDiff_capHeight r
  have hW : ∀ z, 2 * r * ρ ≤ columnWidth r ρ z := fun z => by
    have h1 := smoothStep_nonneg (36 / 100) (39 / 100) z
    simp only [columnWidth]
    nlinarith [mul_le_mul hr' hρ.2.le hρ.1.le (by norm_num : (0 : ℝ) ≤ 1 / 32)]
  set X : ℝ → ℝ := fun t => 1 / 2 + r * capLift ε t *
    (1 - smoothStep (8 / 10) (9 / 10) (capHeight r t)) / columnWidth r ρ (capHeight r t / 2)
    with hXdef
  have hX : ContDiff ℝ ∞ X := by
    refine contDiff_const.add (ContDiff.div ?_ ?_ fun t =>
      (columnWidth_mem hr hr' hρ _).1.ne')
    · exact (contDiff_const.mul hU).mul (contDiff_const.sub ((contDiff_smoothStep _ _).comp hH))
    · have hS : ContDiff ℝ ∞ fun t => smoothStep (36 / 100) (39 / 100) (capHeight r t / 2) :=
        (contDiff_smoothStep _ _).comp (hH.div_const 2)
      exact ((contDiff_const.sub hS).mul contDiff_const).add (hS.mul contDiff_const)
  have hX' : ∀ t, X t ∈ Ioo (0 : ℝ) 1 := fun t => by
    have hS0 := smoothStep_nonneg (8 / 10) (9 / 10) (capHeight r t)
    have hS1 := smoothStep_le_one (8 / 10) (9 / 10) (capHeight r t)
    have hw := hW (capHeight r t / 2)
    have hWp := (columnWidth_mem hr hr' hρ (capHeight r t / 2)).1
    have hb : |r * capLift ε t * (1 - smoothStep (8 / 10) (9 / 10) (capHeight r t)) /
        columnWidth r ρ (capHeight r t / 2)| < 1 / 2 := by
      rw [abs_div, abs_of_pos hWp, div_lt_iff₀ hWp, abs_mul, abs_mul, abs_of_pos hr,
        abs_of_nonneg (sub_nonneg.2 hS1)]
      calc r * |capLift ε t| * (1 - smoothStep (8 / 10) (9 / 10) (capHeight r t))
          ≤ r * |capLift ε t| := mul_le_of_le_one_right (by positivity) (by linarith)
        _ ≤ r * (1 / 2) := mul_le_mul_of_nonneg_left (abs_capLift_le hε hε' t) hr.le
        _ < 1 / 2 * columnWidth r ρ (capHeight r t / 2) := by nlinarith
    obtain ⟨b1, b2⟩ := abs_lt.1 hb
    exact ⟨by simp only [hXdef]; linarith, by simp only [hXdef]; linarith⟩
  have hend : ∀ t, 9 / 10 ≤ capHeight r t → X t = 1 / 2 := fun t ht => by
    simp [hXdef, smoothStep_of_ge (show (8 / 10 : ℝ) < 9 / 10 by norm_num) ht]
  obtain ⟨D, hD, hDv⟩ := exists_capDrawing v hr hr' hε hε' hZ hX hX' hend b hq hmono
  obtain ⟨P, hP, hPv⟩ := exists_capDrawing v hr hr' hε hε' hZ (X := fun _ => (1 / 2 : ℝ))
    contDiff_const (fun _ => by norm_num) (fun _ _ => rfl) b hq hmono
  have hγ : ∀ {X : ℝ → ℝ}, ContDiff ℝ ∞ X → Differentiable ℝ fun s =>
      capDrawn r ε Z X (-capSpan r + (capSpan r - -capSpan r) * s) := fun {X} hX => by
    have hl : ContDiff ℝ ∞ fun s => -capSpan r + (capSpan r - -capSpan r) * s :=
      contDiff_const.add (contDiff_const.mul contDiff_id)
    have hI := hZ.isIncrDiffeo
    exact ((hX.comp hl).prodMk ((contDiff_const.add (contDiff_const.mul (hU.comp hl))).prodMk
      (contDiff_const.mul (hI.invFun.contDiff.comp ((hH.comp hl).div_const 2))))).differentiable
        (by simp)
  refine ⟨D, P, ?_, ?_, hDv, hPv⟩
  · have hpt : ∀ t, column r ρ Z (squeeze false (capDrawn r ε Z X t)) =
        squeeze false (capCurve r ε t) := fun t => by
      have e0 : (level false + (capDrawn r ε Z X t).2.2) / 2 =
          Function.invFun Z (capHeight r t / 2) := by simp [level, capDrawn]
      have hs : columnShare (capHeight r t / 2) =
          smoothStep (6 / 10) (7 / 10) (capHeight r t) := by
        simp only [columnShare, smoothStep]
        congr 1
        ring
      have hWp := (columnWidth_mem hr hr' hρ (capHeight r t / 2)).1
      simp only [column, squeeze, e0, hZ.isIncrDiffeo.apply_invFun, capCurve, collarCurve]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only [capDrawn, hXdef]
        field_simp
        ring
      · simp only [capDrawn, columnMid, columnDepth, hs]
        ring
      · simp [level]
    rw [hD, curveFigure, map_column_curveFigureOn hr hr' hρ hZ false (hγ hX),
      framedSet_capCurve hr hr' (by linarith) hε hε' b hg hgt,
      lowFigure_framedSet v _ _ _ (outward_ne_zero b),
      curveFigureOn_map_squeeze _ ((contDiff_capCurve hε hε').differentiable (by simp)),
      ← curveFigure_comp_affine (by linarith [four_le_capSpan hr hr'] : -capSpan r < capSpan r)]
    simp only [zero_div, curveFigure, Function.comp_def, hpt]
  · refine map_middleTop_of_planar hr hr' hρ hZ (ι := Unit) (F := P.figure)
      (γ := fun _ s => capDrawn r ε Z (fun _ => 1 / 2) (-capSpan r + (capSpan r - -capSpan r) * s))
      (σ := fun _ => outward b) (X := fun _ => colour v) (by rw [hP, iUnion_const])
      (fun _ => hγ contDiff_const) (fun _ s _ => ⟨rfl, ?_⟩) fun w hw => ?_
    · exact (((capDrawn_height hr hZ _).1 _).1).le
    · rw [hP] at hw
      exact absurd hw (by simp [curveFigure])

end Skein.SLnCounit

end
