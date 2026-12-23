import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.CurledLoop

/-!
# A finger slid over the discs below the bottom level

On the bottom levels the curves are written in the angles of the tori, which the bottom shear
carries to straight coordinates. A graph that turns back just beyond the moving side grows a finger
round it into the discs below, where the turn is undone: what is left is the graph without the turn,
with a curl at the side.

## Main definitions

* `Canon.PretzelTwoThree.bottomShear`
* `Canon.PretzelTwoThree.shearCurve`

## Main results

* `Canon.PretzelTwoThree.mk_union_finger_isFramingMultiple`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff Topology

namespace Canon.PretzelTwoThree

/-- The shear from the angles of the tori at the bottom to the straight coordinates. -/
def bottomShear (n : ℤ) : ℝ × ℝ → ℝ × ℝ := levelShearInv n (37 / 100)

/-- A shear applied to a curve in straight coordinates. -/
def shearCurve (Φ : ℝ × ℝ → ℝ × ℝ) (c : ℝ → ℝ × ℝ × ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  ((Φ ((c t).1, (c t).2.1)).1, (Φ ((c t).1, (c t).2.1)).2, (c t).2.2)

variable {n : ℤ}

lemma bottomShear_eq : bottomShear n = alongShear ((-1 : ℤ) : ℝ) ∘ aroundShear ((-1 : ℤ) : ℝ) ∘
    alongShear ((-n : ℤ) : ℝ) ∘ aroundShear ((-1 : ℤ) : ℝ) := by
  funext x
  simp [bottomShear, levelShearInv, step_of_ge (a := (22 / 100 : ℝ)) (b := 25 / 100) (t := 37 / 100)
    (by norm_num) (by norm_num), step_of_ge (a := (26 / 100 : ℝ)) (b := 29 / 100) (t := 37 / 100)
    (by norm_num) (by norm_num), step_of_ge (a := (30 / 100 : ℝ)) (b := 33 / 100) (t := 37 / 100)
    (by norm_num) (by norm_num), step_of_ge (a := (34 / 100 : ℝ)) (b := 37 / 100) (t := 37 / 100)
    (by norm_num) le_rfl]

lemma isSideShear_bottomShear (n : ℤ) : IsSideShear (bottomShear n) :=
  bottomShear_eq ▸ (isSideShear_alongShear _).comp ((isSideShear_aroundShear _).comp
    ((isSideShear_alongShear _).comp (isSideShear_aroundShear _)))

/-- At the bottom times the straight coordinates are the angles of the tori, sheared. -/
lemma straightPoint_bottom {θ : ℝ} (h : 37 / 100 ≤ θ) (u w : ℝ) :
    straightPoint n ((bottomShear n (u, w)).1, (bottomShear n (u, w)).2, θ) =
      torusPoint (u, w, knotRadius θ) := by
  have e : levelShear n θ (bottomShear n (u, w)) = (u, w) := by
    rw [levelShear_bottom h, bottomShear_eq]
    simp [alongShear, aroundShear]
  simp only [straightPoint, Prod.mk.eta, e]

/-- A shear carries knots in straight coordinates off the sides to such knots. -/
theorem IsStraightKnot.map {Φ : ℝ × ℝ → ℝ × ℝ} {c : ℝ → ℝ × ℝ × ℝ} (hc : IsStraightKnot c)
    (ha : AvoidsSides c) (h : IsSideShear Φ) :
    IsStraightKnot (shearCurve Φ c) ∧ AvoidsSides (shearCurve Φ c) := by
  have hs : ContDiff ℝ ∞ fun t => ((c t).1, (c t).2.1) :=
    hc.smooth.fst.prodMk hc.smooth.snd.fst
  refine ⟨⟨(h.smooth.comp hs).fst.prodMk ((h.smooth.comp hs).snd.prodMk hc.smooth.snd.snd),
    hc.time_mem, fun t => ?_, fun s t => fun ⟨k, l, e⟩ => ?_, fun t => ?_⟩,
    fun t => h.isSideFree fun k l => ha t k l⟩
  · obtain ⟨k, l, e⟩ := hc.periodic t
    refine ⟨k, l, ?_⟩
    have := h.add_int ((c t).1, (c t).2.1) k l
    simp only [Prod.mk_add_mk] at this
    simp [shearCurve, e, this]
  · simp only [shearCurve, Prod.mk_add_mk, Prod.mk.injEq, add_zero] at e
    have he : Φ ((c s).1, (c s).2.1) = Φ (((c t).1, (c t).2.1) + ((k : ℝ), (l : ℝ))) := by
      rw [h.add_int]; exact Prod.ext e.1 e.2.1
    have := h.injective he
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at this
    exact hc.injective s t ⟨k, l, Prod.ext this.1 (Prod.ext this.2 (by simpa using e.2.2))⟩
  · obtain ⟨Ψ, hΨs, hΨ⟩ := h.inverse
    have hd := ((hc.smooth.differentiable (by simp)) t).hasDerivAt
    have h1 : HasDerivAt (fun t => ((c t).1, (c t).2.1)) ((deriv c t).1, (deriv c t).2.1) t :=
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).hasFDerivAt.comp_hasDerivAt t hd
    set f := fun t => Φ ((c t).1, (c t).2.1) with hf
    have hfd : HasDerivAt f (deriv f t) t :=
      ((h.smooth.comp hs).differentiable (by simp) t).hasDerivAt
    have hs' : HasDerivAt (shearCurve Φ c) ((deriv f t).1, (deriv f t).2, (deriv c t).2.2) t :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hfd).prodMk
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hfd).prodMk
          (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t hd))
    rw [hs'.deriv]
    by_contra hne
    rw [not_or, not_not, not_not] at hne
    have h0 : HasDerivAt f 0 t := hfd.congr_deriv (Prod.ext hne.1 hne.2)
    have := ((hΨs.differentiable (by simp)) (f t)).hasFDerivAt.comp_hasDerivAt t h0
    rw [map_zero] at this
    have hz := h1.unique (this.congr_of_eventuallyEq (.of_forall fun s => (hΨ _).symm))
    exact (hc.moving t).elim (fun e => e (congrArg Prod.fst hz)) fun e => e (congrArg Prod.snd hz)

lemma nine_tenths_le_knotRadius : 9 / 10 ≤ knotRadius (41 / 100) := by
  have hb := (abs_le.1 (cos_bound (x := 9 * π / 100)
    (by rw [abs_of_pos (by positivity)]; linarith [pi_lt_d2]))).1
  rw [abs_of_pos (by positivity : (0 : ℝ) < 9 * π / 100)] at hb
  have e : sin (π * (41 / 100)) = cos (9 * π / 100) := by
    rw [← cos_pi_div_two_sub]; congr 1; ring
  have h6 : (9 * π / 100) ^ 4 ≤ (2835 / 10000 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (by linarith [pi_lt_d2]) 4
  have h5 : (9 * π / 100) ^ 2 ≤ (2835 / 10000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith [pi_lt_d2]) 2
  rw [knotRadius, e]
  linarith

/-- Where the framing of the slide leans away from the radii. -/
def slideWeight (t : ℝ) : ℝ :=
  stair (311 / 1000) (314 / 1000) t - stair (336 / 1000) (339 / 1000) t

lemma contDiff_slideWeight : ContDiff ℝ ∞ slideWeight :=
  (contDiff_stair (by norm_num) (by norm_num) (by norm_num)).sub
    (contDiff_stair (by norm_num) (by norm_num) (by norm_num))

lemma slideWeight_add_int (t : ℝ) (m : ℤ) : slideWeight (t + m) = slideWeight t := by
  simp only [slideWeight, stair_add_int, add_sub_add_right_eq_sub]

lemma slideWeight_eq {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : slideWeight t =
    step (311 / 1000) (314 / 1000) t - step (336 / 1000) (339 / 1000) t := by
  rw [slideWeight, stair_of_mem (by norm_num) (by norm_num) (by norm_num)
      ⟨by linarith [h.1], by linarith [h.2]⟩,
    stair_of_mem (by norm_num) (by norm_num) (by norm_num)
      ⟨by linarith [h.1], by linarith [h.2]⟩]

lemma slideWeight_nonneg {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : 0 ≤ slideWeight t := by
  rw [slideWeight_eq h, sub_nonneg]
  rcases le_total t (336 / 1000) with h1 | h1
  · rw [step_of_le (by norm_num) h1]; exact step_nonneg _ _ _
  · rw [step_of_ge (a := 311 / 1000) (b := 314 / 1000) (by norm_num) (by linarith)]
    exact step_le_one _ _ _

variable {a b : ℤ} {ε : ℝ} {g : ℝ → ℝ}

/-- Beyond the moving side the graph may turn back once. -/
lemma IsGraph.sub_stair {p q : ℝ} (h : IsGraph n a b g) (hp : 1 / 4 ≤ p) (hpq : p < q)
    (hq : q ≤ 3 / 4) : IsGraph (n - 1) a (b - 1) fun t => g t - stair p q t where
  smooth := h.smooth.sub (contDiff_stair (by linarith) hpq (by linarith))
  add_one t := by
    have := stair_add_int p q t 1
    rw [Int.cast_one] at this
    simp only [h.add_one, this]
    push_cast
    ring
  quarter := by
    have := h.quarter
    rwa [stair_of_mem (by linarith) hpq (by linarith) ⟨by linarith, by linarith⟩,
      step_of_le hpq hp, sub_zero]
  threeQuarters := by
    have := h.threeQuarters
    rw [stair_of_mem (by linarith) hpq (by linarith) ⟨by linarith, by linarith⟩,
      step_of_ge hpq hq]
    push_cast
    exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- The times of the finger. -/
def fingerTime (t : ℝ) : ℝ := 41 / 100 + 3 / 100 * curlBump t

/-- The angle round the inner circle of the finger. -/
def fingerHeight (t : ℝ) : ℝ := t - curlDip t

/-- The angle along the inner circle of the finger with its turn. -/
def fingerAngle (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  g t - stair (315 / 1000) (335 / 1000) t - 1 / 6 * curlTurn t

/-- The length of the first coordinate at a time of the knot. -/
def discSpread (θ : ℝ) : ℝ := √(1 - knotRadius θ ^ 2)

/-- A coordinate in the discs while the turn is undone. -/
def turnCoord (F g : ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  discSpread (fingerTime x.2) * ((1 - smoothTransition x.1) * F (2 * π * fingerAngle g x.2) +
    smoothTransition x.1 * F (2 * π * (fingerAngle g x.2 + stair (315 / 1000) (335 / 1000) x.2)))

/-- The finger while the turn is undone, in the coordinates of the discs. -/
def turnPoint (g : ℝ → ℝ) (x : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (turnCoord cos g x, turnCoord sin g x, fingerHeight x.2)

/-- A field off the tangents of the finger while the turn is undone. -/
def turnField (g : ℝ → ℝ) (x : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (turnCoord cos g x, turnCoord sin g x - 3 * slideWeight x.2, 0)

variable {x : ℝ × ℝ} {s t : ℝ}

lemma fingerTime_mem (t : ℝ) : fingerTime t ∈ Icc (41 / 100 : ℝ) (44 / 100) := by
  have h := curlBump_mem_Icc t
  simp only [fingerTime]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

lemma nine_tenths_le_knotRadius_fingerTime (t : ℝ) : 9 / 10 ≤ knotRadius (fingerTime t) :=
  nine_tenths_le_knotRadius.trans (knotRadius_le_of_le (by norm_num) (fingerTime_mem t).1
    (by linarith [(fingerTime_mem t).2]))

lemma discSpread_facts (t : ℝ) : discSpread (fingerTime t) ∈ Ioo (0 : ℝ) 1 ∧
    discSpread (fingerTime t) ^ 2 = 1 - knotRadius (fingerTime t) ^ 2 := by
  have h1 := knotRadius_sq_lt_one (fingerTime t)
  have h2 := nine_tenths_le_knotRadius_fingerTime t
  have e : discSpread (fingerTime t) ^ 2 = 1 - knotRadius (fingerTime t) ^ 2 :=
    sq_sqrt (by linarith)
  refine ⟨⟨sqrt_pos.2 (by linarith), ?_⟩, e⟩
  nlinarith [sqrt_nonneg (1 - knotRadius (fingerTime t) ^ 2)]

lemma contDiff_discSpread_fingerTime : ContDiff ℝ ∞ fun t => discSpread (fingerTime t) :=
  (contDiff_const.sub ((contDiff_knotRadius.comp (contDiff_const.add
    (contDiff_const.mul contDiff_curlBump))).pow 2)).sqrt fun _ =>
      (sub_pos.2 (knotRadius_sq_lt_one _)).ne'

lemma contDiff_fingerAngle (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (fingerAngle g) :=
  (hg.sub (contDiff_stair (by norm_num) (by norm_num) (by norm_num))).sub
    (contDiff_const.mul contDiff_curlTurn)

lemma contDiff_turnCoord (hg : ContDiff ℝ ∞ g) {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (turnCoord F g) :=
  (contDiff_discSpread_fingerTime.comp contDiff_snd).mul (((contDiff_const.sub
    (smoothTransition.contDiff.comp contDiff_fst)).mul (hF.comp (contDiff_const.mul
      ((contDiff_fingerAngle hg).comp contDiff_snd)))).add
    ((smoothTransition.contDiff.comp contDiff_fst).mul (hF.comp (contDiff_const.mul
      (((contDiff_fingerAngle hg).comp contDiff_snd).add ((contDiff_stair (a := 315 / 1000)
        (b := 335 / 1000) (by norm_num) (by norm_num) (by norm_num)).comp contDiff_snd))))))

lemma contDiff_turnPoint (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (turnPoint g) :=
  (contDiff_turnCoord hg contDiff_cos).prodMk ((contDiff_turnCoord hg contDiff_sin).prodMk
    ((contDiff_id.sub contDiff_curlDip).comp contDiff_snd))

lemma contDiff_turnField (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (turnField g) :=
  (contDiff_turnCoord hg contDiff_cos).prodMk (((contDiff_turnCoord hg contDiff_sin).sub
    (contDiff_const.mul (contDiff_slideWeight.comp contDiff_snd))).prodMk contDiff_const)

lemma turnCoord_sq_le (x : ℝ × ℝ) :
    turnCoord cos g x ^ 2 + turnCoord sin g x ^ 2 ≤ discSpread (fingerTime x.2) ^ 2 := by
  have h0 := smoothTransition.nonneg x.1
  have h1 := smoothTransition.le_one x.1
  simp only [turnCoord, mul_pow, ← mul_add]
  refine mul_le_of_le_one_right (sq_nonneg _) ?_
  set p := 2 * π * fingerAngle g x.2
  set q := 2 * π * (fingerAngle g x.2 + stair (315 / 1000) (335 / 1000) x.2)
  have e0 := sin_sq_add_cos_sq p
  have e1 := sin_sq_add_cos_sq q
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h1) h0)
    (add_nonneg (sq_nonneg (cos p - cos q)) (sq_nonneg (sin p - sin q)))]

lemma knotRadius_fingerTime_le_sqrt (x : ℝ × ℝ) : knotRadius (fingerTime x.2) ≤
    √(1 - turnCoord cos g x ^ 2 - turnCoord sin g x ^ 2) :=
  le_sqrt_of_sq_le (by linarith [turnCoord_sq_le (g := g) x, (discSpread_facts x.2).2])

/-- Away from the turn nothing moves. -/
lemma turnCoord_of_notMem (g : ℝ → ℝ) (s : ℝ)
    (h : Int.fract t ∉ Ioo (315 / 1000 : ℝ) (335 / 1000)) :
    turnCoord cos g (s, t) = discSpread (fingerTime t) * cos (2 * π * fingerAngle g t) ∧
      turnCoord sin g (s, t) = discSpread (fingerTime t) * sin (2 * π * fingerAngle g t) := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, stair (315 / 1000) (335 / 1000) t = m := by
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at h
    rcases h with h | h
    · exact ⟨⌊t⌋, by simp [stair, step_of_le (a := (315 / 1000 : ℝ)) (b := 335 / 1000)
        (by norm_num) h]⟩
    · exact ⟨⌊t⌋ + 1, by simp [stair, step_of_ge (a := (315 / 1000 : ℝ)) (b := 335 / 1000)
        (by norm_num) h]⟩
  simp only [turnCoord, hm, mul_add, show 2 * π * (m : ℝ) = m * (2 * π) by ring,
    cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  constructor <;> ring

lemma sqrt_turnCoord_of_notMem (g : ℝ → ℝ) (s : ℝ)
    (h : Int.fract t ∉ Ioo (315 / 1000 : ℝ) (335 / 1000)) :
    √(1 - turnCoord cos g (s, t) ^ 2 - turnCoord sin g (s, t) ^ 2) =
      knotRadius (fingerTime t) := by
  obtain ⟨ea, eb⟩ := turnCoord_of_notMem g s h
  rw [ea, eb, show ∀ r c d : ℝ, 1 - (r * c) ^ 2 - (r * d) ^ 2 = 1 - r ^ 2 * (d ^ 2 + c ^ 2) from
      fun r c d => by ring, sin_sq_add_cos_sq, mul_one, (discSpread_facts t).2, sub_sub_cancel,
    sqrt_sq (by linarith [nine_tenths_le_knotRadius_fingerTime t])]

lemma finger_add_int (hg : IsGraph n a b g) (t : ℝ) (m : ℤ) :
    fingerAngle g (t + m) = fingerAngle g t + ((m * (n - 1) : ℤ) : ℝ) ∧
      fingerHeight (t + m) = fingerHeight t + m ∧ fingerTime (t + m) = fingerTime t := by
  simp only [fingerAngle, fingerHeight, fingerTime, stair_add_int, curlTurn_add_int,
    curlDip_add_int, curlBump_add_int, hg.add_int]
  exact ⟨by push_cast; ring, by ring, trivial⟩

lemma fingerHeight_eq_fract (t : ℝ) : fingerHeight t = fingerHeight (Int.fract t) + ⌊t⌋ ∧
    fingerTime t = fingerTime (Int.fract t) := by
  have h1 := curlDip_add_int (Int.fract t) ⌊t⌋
  have h2 := curlBump_add_int (Int.fract t) ⌊t⌋
  rw [Int.fract_add_floor] at h1 h2
  simp only [fingerHeight, fingerTime, h1, h2]
  exact ⟨by linarith [Int.fract_add_floor t], trivial⟩

/-- Near the turn the finger rises at unit rate. -/
lemma fingerHeight_of_mem (h : t ∈ Ioo (311 / 1000 : ℝ) (339 / 1000)) :
    fingerHeight t = t - 16 / 100 := by
  rw [fingerHeight, (curl_eq_step ⟨by linarith [h.1], by linarith [h.2]⟩).2.1,
    step_of_ge (by norm_num) (by linarith [h.1]), step_of_le (by norm_num) (by linarith [h.2])]
  ring

lemma cos_fingerHeight_pos (h : Int.fract t ∈ Ioo (315 / 1000 : ℝ) (335 / 1000)) :
    0 < cos (2 * π * fingerHeight t) := by
  rw [(fingerHeight_eq_fract t).1, fingerHeight_of_mem ⟨by linarith [h.1], by linarith [h.2]⟩,
    mul_add, mul_comm (2 * π) ((⌊t⌋ : ℤ) : ℝ), cos_add_int_mul_two_pi]
  exact cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos, h.1], by nlinarith [pi_pos, h.2]⟩

lemma turnPoint_mem_discDomain (g : ℝ → ℝ) (x : ℝ × ℝ) : turnPoint g x ∈ discDomain := by
  obtain ⟨⟨h0, h1⟩, -⟩ := discSpread_facts x.2
  have hsq := turnCoord_sq_le (g := g) x
  refine ⟨show turnCoord cos g x ^ 2 + turnCoord sin g x ^ 2 < 1 by nlinarith, ?_⟩
  show √(1 - turnCoord cos g x ^ 2 - turnCoord sin g x ^ 2) * sin (2 * π * fingerHeight x.2) ≠ 1
  intro h
  by_cases ht : Int.fract x.2 ∈ Ioo (315 / 1000 : ℝ) (335 / 1000)
  · have hc := cos_fingerHeight_pos ht
    have : sin (2 * π * fingerHeight x.2) < 1 := by
      nlinarith [sin_sq_add_cos_sq (2 * π * fingerHeight x.2)]
    have hq1 : √(1 - turnCoord cos g x ^ 2 - turnCoord sin g x ^ 2) ≤ 1 :=
      sqrt_le_one.2 (by linarith [sq_nonneg (turnCoord cos g x), sq_nonneg (turnCoord sin g x)])
    rcases le_or_gt (sin (2 * π * fingerHeight x.2)) 0 with h2 | h2
    · linarith [mul_nonpos_of_nonneg_of_nonpos
        (sqrt_nonneg (1 - turnCoord cos g x ^ 2 - turnCoord sin g x ^ 2)) h2]
    · linarith [mul_le_of_le_one_left h2.le hq1]
  · rw [sqrt_turnCoord_of_notMem g x.1 ht] at h
    nlinarith [nine_tenths_le_knotRadius_fingerTime x.2, knotRadius_sq_lt_one (fingerTime x.2),
      sin_le_one (2 * π * fingerHeight x.2)]

/-- The finger with its turn, in straight coordinates. -/
lemma straightPoint_finger (n : ℤ) (g : ℝ → ℝ) (t : ℝ) :
    straightPoint n (shearCurve (bottomShear n) (curlCurve (41 / 100) (1 / 6) 1 (3 / 100)
      (graphLoop fun t => g t - stair (315 / 1000) (335 / 1000) t)) t) =
      torusPoint (fingerAngle g t, fingerHeight t, knotRadius (fingerTime t)) := by
  simp only [shearCurve, curlCurve, graphLoop, one_mul]
  exact straightPoint_bottom (by linarith [(fingerTime_mem t).1, show fingerTime t =
    41 / 100 + 3 / 100 * curlBump t from rfl]) _ _

lemma discPoint_turnPoint_of_notMem (n : ℤ) (g : ℝ → ℝ) (s : ℝ)
    (h : Int.fract t ∉ Ioo (315 / 1000 : ℝ) (335 / 1000)) :
    discPoint (turnPoint g (s, t)) = straightPoint n (shearCurve (bottomShear n)
      (curlCurve (41 / 100) (1 / 6) 1 (3 / 100)
        (graphLoop fun t => g t - stair (315 / 1000) (335 / 1000) t)) t) := by
  obtain ⟨ea, eb⟩ := turnCoord_of_notMem g s h
  rw [straightPoint_finger, turnPoint, ea, eb, discSpread,
    discPoint_of_torus _ _ (by linarith [nine_tenths_le_knotRadius_fingerTime t])
      (knotRadius_sq_lt_one _).le]

/-- A point of the turn meets no other point of the finger. -/
lemma eq_add_int_of_turnPoint {x y : ℝ} (hx : Int.fract x ∈ Ioo (315 / 1000 : ℝ) (335 / 1000))
    (he : √(1 - turnCoord cos g (s, x) ^ 2 - turnCoord sin g (s, x) ^ 2) =
      √(1 - turnCoord cos g (s, y) ^ 2 - turnCoord sin g (s, y) ^ 2)) {l : ℤ}
    (hl : fingerHeight x = fingerHeight y + l) : ∃ m : ℤ, y = x + m := by
  have hin : ∀ t : ℝ, Int.fract t ∈ Icc (-6 / 10 : ℝ) (12 / 10) := fun t =>
    ⟨by linarith [Int.fract_nonneg t], by linarith [Int.fract_lt_one t]⟩
  rw [(fingerHeight_eq_fract x).1, (fingerHeight_eq_fract y).1,
    fingerHeight_of_mem ⟨by linarith [hx.1], by linarith [hx.2]⟩] at hl
  by_cases hy : Int.fract y ∈ Ioo (315 / 1000 : ℝ) (335 / 1000)
  · rw [fingerHeight_of_mem ⟨by linarith [hy.1], by linarith [hy.2]⟩] at hl
    have hb : (l + ⌊y⌋ - ⌊x⌋ : ℤ) = 0 := by
      have h1 : (((l + ⌊y⌋ - ⌊x⌋ : ℤ)) : ℝ) < 1 := by
        push_cast; linarith [hx.1, hx.2, hy.1, hy.2]
      have h2 : (-1 : ℝ) < ((l + ⌊y⌋ - ⌊x⌋ : ℤ) : ℝ) := by
        push_cast; linarith [hx.1, hx.2, hy.1, hy.2]
      have h3 : (l + ⌊y⌋ - ⌊x⌋ : ℤ) < 1 := by exact_mod_cast h1
      have h4 : (-1 : ℤ) < l + ⌊y⌋ - ⌊x⌋ := by exact_mod_cast h2
      omega
    refine ⟨⌊y⌋ - ⌊x⌋, ?_⟩
    have hb' := congrArg (fun z : ℤ => (z : ℝ)) hb
    push_cast at hb' ⊢
    linarith [Int.fract_add_floor x, Int.fract_add_floor y]
  exfalso
  have hlt : fingerTime x ≤ fingerTime y := by
    by_contra hlt
    push Not at hlt
    have := knotRadius_fingerTime_le_sqrt (g := g) (s, x)
    rw [he, sqrt_turnCoord_of_notMem g s hy] at this
    have hs : sin (π * fingerTime y) < sin (π * fingerTime x) :=
      sin_lt_sin_of_lt_of_le_pi_div_two (by nlinarith [pi_pos, (fingerTime_mem y).1])
        (by nlinarith [pi_pos, (fingerTime_mem x).2]) (mul_lt_mul_of_pos_left hlt pi_pos)
    simp only [knotRadius] at this
    linarith
  rw [(fingerHeight_eq_fract x).2, (fingerHeight_eq_fract y).2, fingerTime, fingerTime] at hlt
  have hB : curlBump (Int.fract x) ≤ curlBump (Int.fract y) := by linarith
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hy
  by_cases hyW : Int.fract y ∈ Ioo (1 / 4 : ℝ) (37 / 100)
  swap
  · rw [(curl_of_notMem (hin y) hyW).2.2] at hB
    linarith [curlBump_pos (t := Int.fract x) ⟨by linarith [hx.1], by linarith [hx.2]⟩]
  rcases hy with hy | hy
  · rw [(curl_eq_step (hin x)).2.2, (curl_eq_step (hin y)).2.2,
      step_of_le (a := 365 / 1000) (b := 37 / 100) (t := Int.fract x) (by norm_num)
        (by linarith [hx.2]),
      step_of_le (a := 365 / 1000) (b := 37 / 100) (t := Int.fract y) (by norm_num) (by linarith),
      sub_zero, sub_zero] at hB
    have := step_strictMonoOn (a := 25 / 100) (b := 365 / 1000) (by norm_num)
      (show Int.fract y ∈ Icc _ _ from ⟨by linarith [hyW.1], by linarith⟩)
      (show Int.fract x ∈ Icc _ _ from ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      (by linarith [hx.1])
    linarith
  · obtain ⟨hd0, hd1⟩ := curlDip_mem (hin y)
    simp only [fingerHeight] at hl
    have h1 : (((l + ⌊y⌋ - ⌊x⌋ : ℤ)) : ℝ) < 0 := by push_cast; linarith [hx.2]
    have h2 : (-1 : ℝ) < ((l + ⌊y⌋ - ⌊x⌋ : ℤ) : ℝ) := by
      push_cast; linarith [hx.1, hyW.2]
    have h3 : (l + ⌊y⌋ - ⌊x⌋ : ℤ) < 0 := by exact_mod_cast h1
    have h4 : (-1 : ℤ) < l + ⌊y⌋ - ⌊x⌋ := by exact_mod_cast h2
    omega

section Graph

variable (hg : IsGraph n a b g) (hε : |ε| ≤ 1 / 10)
  (hgJ : ∀ t ∈ Icc (1 / 4 : ℝ) (37 / 100), g t = 5 / 6 + ε * (t - 1 / 4) + a)

include hgJ in
lemma isCurlBase_sub_stair (hg : IsGraph n a b g) :
    IsCurlBase 1 ε (graphLoop fun t => g t - stair (315 / 1000) (335 / 1000) t) :=
  ⟨(hg.sub_stair (by norm_num) (by norm_num) (by norm_num)).isLevelLoop, a, 0, fun t ht => by
    simp only [graphLoop, hgJ t ht, Int.cast_one, one_mul, Int.cast_zero, add_zero,
      Prod.mk.injEq, and_true]
    ring⟩

include hg in
lemma turnPoint_add_one (s t : ℝ) : turnPoint g (s, t + 1) = turnPoint g (s, t) + (0, 0, 1) ∧
    turnField g (s, t + 1) = turnField g (s, t) := by
  obtain ⟨e1, e2, e3⟩ := finger_add_int hg t 1
  have e4 := stair_add_int (315 / 1000) (335 / 1000) t 1
  have e5 := slideWeight_add_int t 1
  rw [Int.cast_one] at e1 e2 e3 e4 e5
  have hA : ∀ F : ℝ → ℝ, (∀ y (m : ℤ), F (y + m * (2 * π)) = F y) →
      turnCoord F g (s, t + 1) = turnCoord F g (s, t) := fun F hF => by
    simp only [turnCoord, e1, e3, e4]
    rw [show 2 * π * (fingerAngle g t + ((1 * (n - 1) : ℤ) : ℝ)) =
        2 * π * fingerAngle g t + ((1 * (n - 1) : ℤ) : ℝ) * (2 * π) by ring, hF,
      show 2 * π * (fingerAngle g t + ((1 * (n - 1) : ℤ) : ℝ) +
          (stair (315 / 1000) (335 / 1000) t + 1)) =
        2 * π * (fingerAngle g t + stair (315 / 1000) (335 / 1000) t) + (n : ℝ) * (2 * π) by
          push_cast; ring, hF]
  simp [turnPoint, turnField, e2, e5, hA cos fun y m => cos_add_int_mul_two_pi y m,
    hA sin fun y m => sin_add_int_mul_two_pi y m]

include hε hgJ in
/-- Where the field starts to lean, the second coordinate is negative. -/
lemma sin_fingerAngle_neg {x : ℝ} (hx : x ∈ Ioo (311 / 1000 : ℝ) (339 / 1000))
    (hx' : x ∉ Ioo (315 / 1000 : ℝ) (335 / 1000)) : sin (2 * π * fingerAngle g x) < 0 := by
  have eT := (curl_eq_step (t := x) ⟨by linarith [hx.1], by linarith [hx.2]⟩).1
  rw [step_of_ge (a := 26 / 100) (by norm_num) (by linarith [hx.1])] at eT
  simp only [fingerAngle, hgJ x ⟨by linarith [hx.1], by linarith [hx.2]⟩, eT]
  rw [stair_of_mem (by norm_num) (by norm_num) (by norm_num)
    ⟨by linarith [hx.1], by linarith [hx.2]⟩]
  have he : |ε * (x - 1 / 4)| ≤ 12 / 1000 := by
    rw [abs_mul, abs_of_pos (show 0 < x - 1 / 4 by linarith [hx.1])]
    exact (mul_le_mul hε (by linarith [hx.2] : x - 1 / 4 ≤ 12 / 100) (by linarith [hx.1])
      (by norm_num)).trans (by norm_num)
  obtain ⟨he1, he2⟩ := abs_le.1 he
  have key : ∀ z : ℝ, |z| < 1 / 4 → ∀ m : ℤ, sin (2 * π * (3 / 4 + z + m)) < 0 := fun z hz m => by
    rw [show 2 * π * (3 / 4 + z + m) = 2 * π * z + π / 2 + π + m * (2 * π) by ring,
      sin_add_int_mul_two_pi, sin_add_pi, sin_add_pi_div_two, neg_neg_iff_pos]
    obtain ⟨z1, z2⟩ := abs_lt.1 hz
    exact cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx'
  rcases hx' with h | h
  · rw [step_of_le (by norm_num) h]
    have := key (1 / 12 + ε * (x - 1 / 4) - 1 / 6) (abs_lt.2 ⟨by linarith, by linarith⟩) a
    convert this using 3; ring
  · rw [step_of_ge (by norm_num) h]
    have := key (1 / 12 + ε * (x - 1 / 4)) (abs_lt.2 ⟨by linarith, by linarith⟩) (a - 1)
    convert this using 3; push_cast; ring

include hg hε hgJ in
lemma turnField_ne_zero (s t : ℝ) : turnCoord cos g (s, t) ≠ 0 ∨
    turnCoord sin g (s, t) - 3 * slideWeight t ≠ 0 := by
  set τ := Int.fract t with hτd
  have hτ : τ ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hweight : slideWeight t = slideWeight τ := by
    rw [← slideWeight_add_int τ ⌊t⌋, Int.fract_add_floor]
  obtain ⟨⟨r0, r1⟩, -⟩ := discSpread_facts t
  by_cases hseg : τ ∈ Ioo (315 / 1000 : ℝ) (335 / 1000)
  · refine .inr (ne_of_lt ?_)
    rw [hweight, slideWeight_eq hτ, step_of_ge (by norm_num) (by linarith [hseg.1]),
      step_of_le (by norm_num) (by linarith [hseg.2])]
    nlinarith [turnCoord_sq_le (g := g) (s, t)]
  obtain ⟨ea, eb⟩ := turnCoord_of_notMem g s hseg
  by_contra hh
  rw [not_or, not_not, not_not, ea, eb, hweight] at hh
  obtain ⟨h1, h2⟩ := hh
  by_cases hl : τ ∈ Ioo (311 / 1000 : ℝ) (339 / 1000)
  · have e := (finger_add_int hg τ ⌊t⌋).1
    rw [Int.fract_add_floor] at e
    rw [e, mul_add, mul_comm (2 * π) ((_ : ℤ) : ℝ), sin_add_int_mul_two_pi] at h2
    have := sin_fingerAngle_neg hε hgJ hl hseg
    nlinarith [slideWeight_nonneg hτ]
  · have : slideWeight τ = 0 := by
      rw [slideWeight_eq hτ]
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hl
      rcases hl with h | h
      · rw [step_of_le (by norm_num) h, step_of_le (by norm_num) (by linarith), sub_zero]
      · rw [step_of_ge (by norm_num) (by linarith), step_of_ge (by norm_num) h, sub_self]
    rw [this, mul_zero, sub_zero] at h2
    simpa [(mul_eq_zero.1 h1).resolve_left r0.ne', (mul_eq_zero.1 h2).resolve_left r0.ne'] using
      sin_sq_add_cos_sq (2 * π * fingerAngle g t)

include hg hgJ in
/-- Where the height stands still the finger turns along the inner circle. -/
lemma eq_zero_of_tangent (hε0 : ε ≠ 0) (hstill : deriv fingerHeight t = 0) {p r : ℝ}
    (h : p • deriv (fun t => turnPoint g (s, t)) t + r • turnField g (s, t) = 0) : p = 0 := by
  set τ := Int.fract t with hτd
  have hτ : τ ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hh : HasDerivAt fingerHeight (deriv fingerHeight t) t :=
    ((contDiff_id.sub contDiff_curlDip).differentiable (by simp) t).hasDerivAt
  have hc : Continuous fun x : ℝ => x - ⌊t⌋ := by fun_prop
  have hout : τ ∉ Ioo (311 / 1000 : ℝ) (339 / 1000) := fun hl => by
    have : HasDerivAt fingerHeight 1 t := by
      refine ((hasDerivAt_id t).sub_const (16 / 100)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Ioo.preimage hc).mem_nhds (show t ∈ _ from hl)] with x hx
      rw [show fingerHeight x = fingerHeight (x - ⌊t⌋) + ⌊t⌋ by
          rw [← (finger_add_int hg _ _).2.1, sub_add_cancel], fingerHeight_of_mem hx, id]
      ring
    linarith [this.unique hh]
  have hev : (fun x => turnPoint g (s, x)) =ᶠ[𝓝 t] fun x =>
      (discSpread (fingerTime x) * cos (2 * π * fingerAngle g x),
        discSpread (fingerTime x) * sin (2 * π * fingerAngle g x), fingerHeight x) := by
    have hmem : τ ∈ (Icc (315 / 1000 : ℝ) (335 / 1000))ᶜ ∩ Ioo (-1 / 2) (13 / 10) :=
      ⟨fun h => hout ⟨by linarith [h.1], by linarith [h.2]⟩, by linarith [hτ.1], by linarith [hτ.2]⟩
    filter_upwards [((isClosed_Icc.isOpen_compl.inter isOpen_Ioo).preimage hc).mem_nhds
      (show t ∈ _ from hmem)] with x ⟨hx1, hx2, hx3⟩
    have hf : Int.fract x ∉ Ioo (315 / 1000 : ℝ) (335 / 1000) := fun hf => by
      have e := Int.fract_add_floor x
      have h1 : ((⌊x⌋ - ⌊t⌋ : ℤ) : ℝ) < 1 := by push_cast; linarith [hf.1]
      have h2 : (-1 : ℝ) < ((⌊x⌋ - ⌊t⌋ : ℤ) : ℝ) := by push_cast; linarith [hf.2]
      have h3 : (⌊x⌋ - ⌊t⌋ : ℤ) < 1 := by exact_mod_cast h1
      have h4 : (-1 : ℤ) < ⌊x⌋ - ⌊t⌋ := by exact_mod_cast h2
      have h5 : ⌊x⌋ = ⌊t⌋ := by omega
      exact hx1 ⟨by rw [← h5]; linarith [hf.1], by rw [← h5]; linarith [hf.2]⟩
    simp only [turnPoint, (turnCoord_of_notMem g s hf).1, (turnCoord_of_notMem g s hf).2]
  have hu := ((contDiff_fingerAngle hg.smooth).differentiable (by simp) t).hasDerivAt
  have hr := (contDiff_discSpread_fingerTime.differentiable (by simp) t).hasDerivAt
  have hd1 : HasDerivAt (fun x => discSpread (fingerTime x) * cos (2 * π * fingerAngle g x)) _ t :=
    hr.mul (hu.const_mul (2 * π)).cos
  have hd2 : HasDerivAt (fun x => discSpread (fingerTime x) * sin (2 * π * fingerAngle g x)) _ t :=
    hr.mul (hu.const_mul (2 * π)).sin
  rw [hev.deriv_eq, (hd1.prodMk (hd2.prodMk hh)).deriv] at h
  have hu0 : deriv (fingerAngle g) t ≠ 0 := by
    have hk := (isStraightKnot_curlCurve (θ := 41 / 100) (α := 1 / 6) (κ := 3 / 100)
      (isCurlBase_sub_stair hgJ hg) hε0 (right_mem_Icc.2 zero_le_one) (by norm_num)
      ⟨by norm_num, by norm_num⟩).moving t
    have hθd : HasDerivAt fingerTime (deriv fingerTime t) t := (((contDiff_const.add
      (contDiff_const.mul contDiff_curlBump)).differentiable (by simp)) t).hasDerivAt
    have hcd : HasDerivAt (curlCurve (41 / 100) (1 / 6) 1 (3 / 100)
        (graphLoop fun t => g t - stair (315 / 1000) (335 / 1000) t))
        (deriv (fingerAngle g) t, deriv fingerHeight t, deriv fingerTime t) t := by
      refine (hu.prodMk (hh.prodMk hθd)).congr_of_eventuallyEq (.of_forall fun x => ?_)
      simp [curlCurve, graphLoop, fingerAngle, fingerHeight, fingerTime]
    rw [hcd.deriv] at hk
    exact hk.resolve_right fun h => h hstill
  have hweight : slideWeight t = 0 := by
    rw [← Int.fract_add_floor t, slideWeight_add_int, ← hτd, slideWeight_eq hτ]
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hout
    rcases hout with h | h
    · rw [step_of_le (by norm_num) h, step_of_le (by norm_num) (by linarith), sub_zero]
    · rw [step_of_ge (by norm_num) (by linarith), step_of_ge (by norm_num) h, sub_self]
  obtain ⟨ea, eb⟩ := turnCoord_of_notMem g s
    (t := t) fun h => hout ⟨by linarith [h.1], by linarith [h.2]⟩
  simp only [turnField, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_eq_zero, smul_eq_mul, ea, eb,
    hweight, mul_zero, sub_zero] at h
  obtain ⟨p1, p2, -⟩ := h
  have : p * (discSpread (fingerTime t) * (2 * π * deriv (fingerAngle g) t)) = 0 := by
    linear_combination (-sin (2 * π * fingerAngle g t)) * p1 +
      cos (2 * π * fingerAngle g t) * p2 - p * discSpread (fingerTime t) *
        (2 * π * deriv (fingerAngle g) t) * sin_sq_add_cos_sq (2 * π * fingerAngle g t)
  simpa [(discSpread_facts t).1.1.ne', pi_ne_zero, hu0] using this

include hg hε hgJ in
/-- The finger while the turn is undone is a framed knot. -/
lemma isSpaceKnot_turn (hε0 : ε ≠ 0) (s : ℝ) :
    Skein.IsSpaceKnot (fun t => discPoint (turnPoint g (s, t)))
      fun t => fderiv ℝ discPoint (turnPoint g (s, t)) (turnField g (s, t)) := by
  have hi : ContDiff ℝ ∞ fun t : ℝ => (s, t) := contDiff_const.prodMk contDiff_id
  have hsm := (contDiff_turnPoint hg.smooth).comp hi
  refine isSpaceKnot_discCurve hsm ((contDiff_turnField hg.smooth).comp hi)
    (fun t => turnPoint_mem_discDomain g _)
    (fun t => ⟨1, by simpa using (turnPoint_add_one hg s t).1⟩)
    (fun t => (turnPoint_add_one hg s t).2) (fun x y hxy => ?_) fun t => ?_
  · obtain ⟨l, e⟩ := hxy
    have e' := e
    simp only [turnPoint, Prod.mk_add_mk, add_zero, Prod.mk.injEq] at e'
    obtain ⟨e0, e1, e2⟩ := e'
    by_cases hx : Int.fract x ∈ Ioo (315 / 1000 : ℝ) (335 / 1000)
    · exact eq_add_int_of_turnPoint hx (by rw [e0, e1]) e2
    by_cases hy : Int.fract y ∈ Ioo (315 / 1000 : ℝ) (335 / 1000)
    · obtain ⟨m, hm⟩ := eq_add_int_of_turnPoint (g := g) (s := s) (y := x) (l := -l) hy
        (by rw [← e0, ← e1]) (by push_cast; linarith)
      exact ⟨-m, by push_cast; linarith⟩
    have hp : discPoint (turnPoint g (s, x)) = discPoint (turnPoint g (s, y)) :=
      (congrArg discPoint e).trans (discPoint_add_int _ _)
    rw [discPoint_turnPoint_of_notMem n g s hx, discPoint_turnPoint_of_notMem n g s hy] at hp
    have hk := (isStraightKnot_curlCurve (θ := 41 / 100) (α := 1 / 6) (κ := 3 / 100)
      (isCurlBase_sub_stair hgJ hg) hε0 (right_mem_Icc.2 zero_le_one) (by norm_num)
      ⟨by norm_num, by norm_num⟩)
    have ha := avoidsSides_curlCurve (θ := 41 / 100) (κ := 3 / 100) (isCurlBase_sub_stair hgJ hg)
      (.inr ⟨rfl, ⟨le_rfl, by norm_num⟩, right_mem_Icc.2 zero_le_one⟩) hε
    exact ((hk.map ha (isSideShear_bottomShear n)).1.isSpaceKnot (n := n)).injective x y hp
  · rw [LinearIndependent.pair_iff]
    intro p r hpr
    suffices hp : p = 0 by
      refine ⟨hp, ?_⟩
      simp only [hp, zero_smul, zero_add, turnField, Prod.smul_mk, smul_eq_mul,
        Prod.mk_eq_zero] at hpr
      exact (turnField_ne_zero hg hε hgJ s t).elim (fun h => (mul_eq_zero.1 hpr.1).resolve_right h)
        fun h => (mul_eq_zero.1 hpr.2.1).resolve_right h
    by_contra hp
    have hd : HasDerivAt (fun t => turnPoint g (s, t)) _ t :=
      (hsm.differentiable (by simp) t).hasDerivAt
    have hh : HasDerivAt fingerHeight _ t := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t hd
    have h3 := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) hpr
    simp [turnField, hp] at h3
    exact hp (eq_zero_of_tangent hg hgJ hε0 (hh.deriv.trans h3) hpr)

include hg hε hgJ in
/-- The finger while the turn is undone misses the knot. -/
lemma discPoint_turnPoint_notMem (hε0 : ε ≠ 0) (x : ℝ × ℝ) :
    discPoint (turnPoint g x) ∉ (modelKnot n).1.image := by
  by_cases ht : Int.fract x.2 ∈ Ioo (315 / 1000 : ℝ) (335 / 1000)
  · exact discPoint_notMem (turnPoint_mem_discDomain g x) (cos_fingerHeight_pos ht)
      ((nine_tenths_le_knotRadius_fingerTime x.2).trans (knotRadius_fingerTime_le_sqrt x))
  · rw [show x = (x.1, x.2) from rfl, discPoint_turnPoint_of_notMem n g x.1 ht]
    have hk := (isStraightKnot_curlCurve (θ := 41 / 100) (α := 1 / 6) (κ := 3 / 100)
      (isCurlBase_sub_stair hgJ hg) hε0 (right_mem_Icc.2 zero_le_one) (by norm_num)
      ⟨by norm_num, by norm_num⟩)
    have ha := avoidsSides_curlCurve (θ := 41 / 100) (κ := 3 / 100) (isCurlBase_sub_stair hgJ hg)
      (.inr ⟨rfl, ⟨le_rfl, by norm_num⟩, right_mem_Icc.2 zero_le_one⟩) hε
    obtain ⟨h1, h2⟩ := hk.map ha (isSideShear_bottomShear n)
    exact straightPoint_notMem h2 (h1.time_mem x.2)

include hg hε hgJ in
/-- The finger is pushed out of the graph with a turn back, beside every link above. -/
lemma isIsotopic_union_finger (hε0 : ε ≠ 0)
    {L ν μ : FramedLink (𝓡 3) (modelKnot n).sphereComplement}
    (hL : ∀ p ∈ L.image, (p.1.1 2) ^ 2 + (p.1.1 3) ^ 2 < knotRadius (41 / 100) ^ 2)
    (hν : IsStraightBand n ν (levelCurve (41 / 100) fun t =>
      bottomShear n (graphLoop (fun t => g t - stair (26 / 100) (29 / 100) t) t)))
    (hμ : IsStraightBand n μ (shearCurve (bottomShear n) (curlCurve (41 / 100) (1 / 6) 1 (3 / 100)
      (graphLoop fun t => g t - stair (315 / 1000) (335 / 1000) t))))
    (hd : Disjoint L.image ν.image) (hd' : Disjoint L.image μ.image) :
    (L.union ν hd).IsIsotopic (L.union μ hd') := by
  set b₂ := graphLoop fun t => g t - stair (315 / 1000) (335 / 1000) t with hb₂
  have hcb : IsCurlBase 1 ε b₂ := isCurlBase_sub_stair hgJ hg
  set c := fun x : ℝ × ℝ =>
    curlCurve (41 / 100) (1 - 5 / 6 * x.1) x.1 (3 / 100 * x.1) b₂ x.2 with hc
  have hc0 : ∀ t, c (0, t) =
      levelCurve (41 / 100) (graphLoop fun t => g t - stair (26 / 100) (29 / 100) t) t := fun t => by
    simp only [hc, curlCurve, levelCurve, hb₂, graphLoop, curlTurn]
    ext <;> simp
  have hc1 : (fun t => c (1, t)) = curlCurve (41 / 100) (1 / 6) 1 (3 / 100) b₂ := by
    funext t; norm_num [hc]
  have hsm : ContDiff ℝ ∞ c := by
    have hb := hcb.isLevelLoop.smooth.comp (contDiff_snd (E := ℝ) (F := ℝ))
    exact (hb.fst.sub ((contDiff_const.sub (contDiff_const.mul contDiff_fst)).mul
      (contDiff_curlTurn.comp contDiff_snd))).prodMk ((hb.snd.sub (contDiff_fst.mul
      (contDiff_curlDip.comp contDiff_snd))).prodMk (contDiff_const.add
      ((contDiff_const.mul contDiff_fst).mul (contDiff_curlBump.comp contDiff_snd))))
  have hgood : ∀ s ∈ Icc (0 : ℝ) 1,
      IsStraightKnot (fun t => c (s, t)) ∧ AvoidsSides fun t => c (s, t) := fun s hs => by
    rcases hs.1.lt_or_eq with h0 | rfl
    · exact ⟨isStraightKnot_curlCurve (θ := 41 / 100) (α := 1 - 5 / 6 * s) (κ := 3 / 100 * s) hcb
        hε0 hs (by linarith) ⟨by norm_num, by linarith [hs.2]⟩,
        avoidsSides_curlCurve (θ := 41 / 100) (α := 1 - 5 / 6 * s) (κ := 3 / 100 * s) hcb
          (.inr ⟨rfl, ⟨by linarith [hs.2], by linarith⟩, hs⟩) hε⟩
    · rw [funext hc0]
      exact isStraightKnot_levelCurve (hg.sub_stair (by norm_num) (by norm_num)
        (by norm_num)).isLevelLoop ⟨by norm_num, by norm_num⟩
  have hΦ := isSideShear_bottomShear n
  refine isIsotopic_union_straightFamily
    (fun x => shearCurve (bottomShear n) (fun t => c (x.1, t)) x.2) ?_
    (fun s hs => ((hgood s hs).1.map (hgood s hs).2 hΦ).1)
    (fun s hs => ((hgood s hs).1.map (hgood s hs).2 hΦ).2) (fun s hs t p hp => ?_) ?_ ?_ hd hd'
  · have := hΦ.smooth.comp (hsm.fst.prodMk hsm.snd.fst)
    exact this.fst.prodMk (this.snd.prodMk hsm.snd.snd)
  · have hB := curlBump_mem_Icc t
    refine sq_lt_knotRadius_sq (hL p hp) (by norm_num) ?_ ?_
    · show 41 / 100 ≤ 41 / 100 + 3 / 100 * s * curlBump t
      linarith [mul_nonneg (by linarith [hs.1] : (0 : ℝ) ≤ 3 / 100 * s) hB.1]
    · show 41 / 100 + 3 / 100 * s * curlBump t ≤ 1 / 2
      linarith [mul_le_of_le_one_right (by linarith [hs.1] : (0 : ℝ) ≤ 3 / 100 * s) hB.2, hs.2]
  · simp only [shearCurve, hc0]
    exact hν
  · simp only [shearCurve, congrFun hc1]
    exact hμ

include hg hε hgJ in
/-- The turn is undone through the discs, beside every link above, up to powers of `-A³`. -/
lemma mk_union_turn_isFramingMultiple (hε0 : ε ≠ 0)
    {L μ ν : FramedLink (𝓡 3) (modelKnot n).sphereComplement}
    (hL : ∀ p ∈ L.image, (p.1.1 2) ^ 2 + (p.1.1 3) ^ 2 < knotRadius (41 / 100) ^ 2)
    (hμ : IsStraightBand n μ (shearCurve (bottomShear n) (curlCurve (41 / 100) (1 / 6) 1 (3 / 100)
      (graphLoop fun t => g t - stair (315 / 1000) (335 / 1000) t))))
    (hν : IsStraightBand n ν (shearCurve (bottomShear n)
      (curlCurve (41 / 100) (1 / 6) 1 (3 / 100) (graphLoop g))))
    (hd : Disjoint L.image μ.image) (hd' : Disjoint L.image ν.image) {R : Type*} [CommRing R]
    (A : Rˣ) :
    Skein.IsFramingMultiple (modelKnot n).complementOrientation R A
      (SkeinModule.mk (modelKnot n).complementOrientation R A (L.union μ hd))
      (SkeinModule.mk (modelKnot n).complementOrientation R A (L.union ν hd')) := by
  have hdsm := contDiff_turnPoint hg.smooth
  obtain ⟨μ₁, hμ₁⟩ := (modelKnot n).exists_isSpaceBand (isSpaceKnot_turn hg hε hgJ hε0 0)
    fun t => discPoint_turnPoint_notMem hg hε hgJ hε0 (0, t)
  obtain ⟨μ₂, hμ₂⟩ := (modelKnot n).exists_isSpaceBand (isSpaceKnot_turn hg hε hgJ hε0 1)
    fun t => discPoint_turnPoint_notMem hg hε hgJ hε0 (1, t)
  have hLd : ∀ (s : ℝ) t, ∀ p ∈ L.image,
      toSphereThree (discPoint (turnPoint g (s, t))) ≠ p.1 := fun s t p hp e => by
    have h := sq_lt_knotRadius_sq (hL p hp) (by norm_num) (fingerTime_mem t).1
      (by linarith [(fingerTime_mem t).2])
    obtain ⟨⟨r0, r1⟩, r2⟩ := discSpread_facts t
    have hsq := turnCoord_sq_le (g := g) (s, t)
    rw [← e, coe_toSphereThree_discPoint (turnPoint_mem_discDomain g _)] at h
    simp only [discVector, turnPoint, PiLp.toLp_apply, Matrix.cons_val, mul_pow] at h
    rw [← mul_add, cos_sq_add_sin_sq, mul_one, sq_sqrt (by nlinarith)] at h
    linarith
  have hiso := (modelKnot n).isIsotopic_union_of_family (fun x => discPoint (turnPoint g x))
    (fun x => fderiv ℝ discPoint (turnPoint g x) (turnField g x))
    (contDiff_iff_contDiffAt.2 fun x =>
      (contDiffAt_discPoint (turnPoint_mem_discDomain g x)).comp x hdsm.contDiffAt)
    (((ContDiffOn.fderiv_of_isOpen (fun _ hx => (contDiffAt_discPoint hx).contDiffWithinAt)
      isOpen_discDomain le_rfl).comp_contDiff hdsm (turnPoint_mem_discDomain g)).clm_apply
        (contDiff_turnField hg.smooth))
    (fun s _ => isSpaceKnot_turn hg hε hgJ hε0 s)
    (fun s _ t => discPoint_turnPoint_notMem hg hε hgJ hε0 (s, t)) (fun s _ => hLd s) hμ₁ hμ₂
    (hμ₁.disjoint (hLd 0)) (hμ₂.disjoint (hLd 1))
  have hR := fun t => show 0 ≤ knotRadius (fingerTime t) by
    linarith [nine_tenths_le_knotRadius_fingerTime t]
  have e₀ : (fun t => straightPoint n (shearCurve (bottomShear n)
      (curlCurve (41 / 100) (1 / 6) 1 (3 / 100)
        (graphLoop fun t => g t - stair (315 / 1000) (335 / 1000) t)) t)) =
      fun t => discPoint (turnPoint g (0, t)) := funext fun t => by
    rw [straightPoint_finger, ← discPoint_of_torus _ _ (hR t) (knotRadius_sq_lt_one _).le]
    simp [turnPoint, turnCoord, discSpread]
  have e₁ : (fun t => straightPoint n (shearCurve (bottomShear n)
      (curlCurve (41 / 100) (1 / 6) 1 (3 / 100) (graphLoop g)) t)) =
      fun t => discPoint (turnPoint g (1, t)) := funext fun t => by
    simp only [shearCurve, curlCurve, graphLoop, one_mul]
    refine (straightPoint_bottom (θ := fingerTime t) (by linarith [(fingerTime_mem t).1]) _ _).trans
      ?_
    rw [← discPoint_of_torus _ _ (hR t) (knotRadius_sq_lt_one _).le]
    simp only [turnPoint, turnCoord, discSpread, smoothTransition.one, sub_self, zero_mul,
      zero_add, one_mul, fingerAngle]
    congr 1
    ext <;> simp [sub_add_eq_add_sub, fingerHeight]
  have hμ' : (modelKnot n).IsSpaceBand μ (fun t => discPoint (turnPoint g (0, t)))
      fun t => straightField n (shearCurve (bottomShear n)
        (curlCurve (41 / 100) (1 / 6) 1 (3 / 100)
          (graphLoop fun t => g t - stair (315 / 1000) (335 / 1000) t)) t) := e₀ ▸ hμ
  have hν' : (modelKnot n).IsSpaceBand ν (fun t => discPoint (turnPoint g (1, t)))
      fun t => straightField n (shearCurve (bottomShear n)
        (curlCurve (41 / 100) (1 / 6) 1 (3 / 100) (graphLoop g)) t) := e₁ ▸ hν
  exact (hμ'.mk_union_isFramingMultiple hμ₁ hd (hμ₁.disjoint (hLd 0)) A).trans
    ((Skein.IsFramingMultiple.of_eq (SkeinModule.mk_eq_mk_of_isIsotopic hiso)).trans
      (hμ₂.mk_union_isFramingMultiple hν' (hμ₂.disjoint (hLd 1)) hd' A))

include hg hε hgJ in
/-- The graph with a turn back just beyond the moving side and the graph with a curl at the side
differ beside every link above them by a power of `-A³`. -/
theorem mk_union_finger_isFramingMultiple (hε0 : ε ≠ 0)
    {L ν₂ ν₁ : FramedLink (𝓡 3) (modelKnot n).sphereComplement}
    (hL : ∀ p ∈ L.image, (p.1.1 2) ^ 2 + (p.1.1 3) ^ 2 < knotRadius (41 / 100) ^ 2)
    (h₂ : IsStraightBand n ν₂ (levelCurve (41 / 100) fun t =>
      bottomShear n (graphLoop (fun t => g t - stair (26 / 100) (29 / 100) t) t)))
    (h₁ : IsStraightBand n ν₁ (shearCurve (bottomShear n)
      (curlCurve (41 / 100) (1 / 6) 1 (3 / 100) (graphLoop g))))
    (hd₂ : Disjoint L.image ν₂.image) (hd₁ : Disjoint L.image ν₁.image) {R : Type*} [CommRing R]
    (A : Rˣ) :
    Skein.IsFramingMultiple (modelKnot n).complementOrientation R A
      (SkeinModule.mk (modelKnot n).complementOrientation R A (L.union ν₂ hd₂))
      (SkeinModule.mk (modelKnot n).complementOrientation R A (L.union ν₁ hd₁)) := by
  have hcb := isCurlBase_sub_stair hgJ hg
  obtain ⟨k, av⟩ := (isStraightKnot_curlCurve (θ := 41 / 100) (α := 1 / 6) (κ := 3 / 100) hcb hε0
    (right_mem_Icc.2 zero_le_one) (by norm_num) ⟨by norm_num, by norm_num⟩).map
    (avoidsSides_curlCurve hcb
      (.inr ⟨rfl, ⟨le_rfl, by norm_num⟩, right_mem_Icc.2 zero_le_one⟩) hε)
    (isSideShear_bottomShear n)
  obtain ⟨μ, hμ⟩ := exists_isStraightBand (n := n) k av
  have hdμ := hμ.disjoint (L := L) fun t p hp =>
    sq_lt_knotRadius_curl (κ := 3 / 100) (hL p hp) (by norm_num) ⟨by norm_num, by norm_num⟩ t
  exact (Skein.IsFramingMultiple.of_eq (SkeinModule.mk_eq_mk_of_isIsotopic
    (isIsotopic_union_finger hg hε hgJ hε0 hL h₂ hμ hd₂ hdμ))).trans
    (mk_union_turn_isFramingMultiple hg hε hgJ hε0 hL hμ h₁ hdμ hd₁ A)

end Graph

end Canon.PretzelTwoThree

end
