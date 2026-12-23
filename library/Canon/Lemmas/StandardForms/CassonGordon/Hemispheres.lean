/-
A plane of space compressed along two hemispheres on opposite sides.
-/
import Canon.Lemmas.StandardForms.CassonGordon.TwoSided
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Two hemispheres

The horizontal plane of space bounds the two half-spaces; a hemisphere of radius `c` about the
origin is a disc across one of them.  Compressing along an upper hemisphere of radius `1` and a
lower one of radius `5` cuts the plane into an inner part above, an outer part below and a middle
part that reaches to both sides.

* `StandardForms.CassonGordon.RoundedCylinder.hemiTube`: the tube about a hemisphere, by
  stereographic projection.
* `StandardForms.CassonGordon.RoundedCylinder.hemiEquation`: the equation of the compressed plane.
-/

namespace StandardForms.CassonGordon.RoundedCylinder

open Set Metric Topology Manifold3.WeakReducibilityTest
open scoped Manifold ContDiff

/-- The point of the unit sphere over `z` by stereographic projection from the pole `-ε`. -/
noncomputable def hemiPoint (ε : ℝ) (z : ℂ) : E3 :=
  (1 + ‖z‖ ^ 2)⁻¹ • !₂[2 * z.re, 2 * z.im, ε * (1 - ‖z‖ ^ 2)]

/-- The coordinates of the projected point. -/
theorem hemiPoint_apply (ε : ℝ) (z : ℂ) :
    hemiPoint ε z 0 = 2 * z.re / (1 + ‖z‖ ^ 2) ∧ hemiPoint ε z 1 = 2 * z.im / (1 + ‖z‖ ^ 2) ∧
      hemiPoint ε z 2 = ε * (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [hemiPoint, inv_mul_eq_div]

/-- The projected point is on the unit sphere. -/
theorem norm_hemiPoint {ε : ℝ} (hε : ε * ε = 1) (z : ℂ) : ‖hemiPoint ε z‖ = 1 := by
  obtain ⟨h0, h1, h2⟩ := hemiPoint_apply ε z
  have hn : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have hd : 0 < 1 + ‖z‖ ^ 2 := by positivity
  rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, h0, h1, h2]
  field_simp
  linear_combination (1 - ‖z‖ ^ 2) ^ 2 * hε - 4 * hn

/-- The denominator of the inverse projection is positive where it is used. -/
def hemiTarget (ε : ℝ) : Set E3 := {q | 0 < ‖q‖ + ε * q 2}

/-- A point of the target is not the origin. -/
theorem ne_zero_of_mem_hemiTarget {ε : ℝ} {q : E3} (h : q ∈ hemiTarget ε) : q ≠ 0 := by
  rintro rfl
  simp [hemiTarget] at h

/-- **The tube about a hemisphere** of radius `c` on the side `0 ≤ ε q₂`: the middle disc is the
hemisphere and the transverse coordinate is four times the excess of the radius over `c`. -/
noncomputable def hemiTube (c ε : ℝ) (hε : ε * ε = 1) :
    PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (ℂ × ℝ) E3 ∞ where
  toFun p := (c + p.2 / 4) • hemiPoint ε p.1
  invFun q := ((‖q‖ + ε * q 2)⁻¹ • shadow 0 q, 4 * (‖q‖ - c))
  source := univ ×ˢ Ioi (-(4 * c))
  target := hemiTarget ε
  map_source' p hp := by
    have hR : 0 < c + p.2 / 4 := by
      have : -(4 * c) < p.2 := hp.2
      linarith
    obtain ⟨-, -, h2⟩ := hemiPoint_apply ε p.1
    show 0 < ‖(c + p.2 / 4) • hemiPoint ε p.1‖ + ε * ((c + p.2 / 4) • hemiPoint ε p.1) 2
    rw [norm_smul, norm_hemiPoint hε, Real.norm_of_nonneg hR.le, PiLp.smul_apply, smul_eq_mul, h2]
    have hd : 0 < 1 + ‖p.1‖ ^ 2 := by positivity
    have : (c + p.2 / 4) * 1 + ε * ((c + p.2 / 4) * (ε * (1 - ‖p.1‖ ^ 2) / (1 + ‖p.1‖ ^ 2))) =
        2 * (c + p.2 / 4) / (1 + ‖p.1‖ ^ 2) := by
      field_simp
      linear_combination ((c * 4 + p.2) * (1 - ‖p.1‖ ^ 2)) * hε
    rw [this]
    positivity
  map_target' q hq := ⟨mem_univ _, by
    have := norm_pos_iff.2 (ne_zero_of_mem_hemiTarget hq)
    show -(4 * c) < 4 * (‖q‖ - c)
    linarith⟩
  left_inv' p hp := by
    have hR : 0 < c + p.2 / 4 := by
      have : -(4 * c) < p.2 := hp.2
      linarith
    obtain ⟨h0, h1, h2⟩ := hemiPoint_apply ε p.1
    have hnorm : ‖(c + p.2 / 4) • hemiPoint ε p.1‖ = c + p.2 / 4 := by
      rw [norm_smul, norm_hemiPoint hε, Real.norm_of_nonneg hR.le, mul_one]
    have hd : 0 < 1 + ‖p.1‖ ^ 2 := by positivity
    have hsum : ‖(c + p.2 / 4) • hemiPoint ε p.1‖ + ε * ((c + p.2 / 4) • hemiPoint ε p.1) 2 =
        2 * (c + p.2 / 4) / (1 + ‖p.1‖ ^ 2) := by
      rw [hnorm, PiLp.smul_apply, smul_eq_mul, h2]
      field_simp
      linear_combination ((c * 4 + p.2) * (1 - ‖p.1‖ ^ 2)) * hε
    refine Prod.ext ?_ ?_
    · show (_ : ℝ)⁻¹ • shadow 0 _ = p.1
      rw [hsum]
      refine Complex.ext ?_ ?_
      · rw [Complex.smul_re, show (shadow 0 ((c + p.2 / 4) • hemiPoint ε p.1)).re =
          (c + p.2 / 4) * hemiPoint ε p.1 0 by simp [shadow], h0, smul_eq_mul]
        field_simp
        exact mul_div_cancel_left₀ _ (ne_of_gt (by linarith))
      · rw [Complex.smul_im, show (shadow 0 ((c + p.2 / 4) • hemiPoint ε p.1)).im =
          (c + p.2 / 4) * hemiPoint ε p.1 1 by simp [shadow], h1, smul_eq_mul]
        field_simp
        exact mul_div_cancel_left₀ _ (ne_of_gt (by linarith))
    · show 4 * (‖_‖ - c) = p.2
      rw [hnorm]
      ring
  right_inv' q hq := by
    have hs : 0 < ‖q‖ + ε * q 2 := hq
    have hn : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [sq_abs]
    set s := ‖q‖ + ε * q 2 with hs'
    have hz : ‖(s⁻¹ : ℝ) • shadow 0 q‖ ^ 2 = (‖q‖ - ε * q 2) / s := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_shadow_sq, sub_zero]
      field_simp
      rw [hs']
      linear_combination (q 2 ^ 2) * hε - hn
    have hne : ‖q‖ ≠ 0 := norm_ne_zero_iff.2 (ne_zero_of_mem_hemiTarget hq)
    obtain ⟨h0, h1, h2⟩ := hemiPoint_apply ε ((s⁻¹ : ℝ) • shadow 0 q)
    show (c + 4 * (‖q‖ - c) / 4) • hemiPoint ε ((s⁻¹ : ℝ) • shadow 0 q) = q
    rw [show c + 4 * (‖q‖ - c) / 4 = ‖q‖ by ring]
    ext i
    rw [PiLp.smul_apply, smul_eq_mul]
    fin_cases i
    · simp only [Fin.zero_eta, h0, hz]
      simp [shadow]
      field_simp
      rw [hs']
      ring_nf
      field_simp
    · simp only [Fin.mk_one, h1, hz]
      simp [shadow]
      field_simp
      rw [hs']
      ring_nf
      field_simp
    · simp only [Fin.reduceFinMk, h2, hz]
      field_simp
      rw [hs']
      ring_nf
      field_simp
      linear_combination (q 2) * hε
  open_source := isOpen_univ.prod isOpen_Ioi
  open_target := isOpen_lt continuous_const (continuous_norm.add
    (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))
  contMDiffOn_toFun := by
    refine (contMDiff_iff_contDiff.2 ?_).contMDiffOn
    refine (contDiff_const.add (contDiff_snd.div_const 4)).smul ?_
    unfold hemiPoint
    have hn : ContDiff ℝ ∞ fun p : ℂ × ℝ => ‖p.1‖ ^ 2 := contDiff_fst.norm_sq ℝ
    refine ((contDiff_const.add hn).inv fun p => by positivity).smul ?_
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · simpa using contDiff_const.mul (Complex.reCLM.contDiff.comp (contDiff_fst (𝕜 := ℝ)))
    · simpa using contDiff_const.mul (Complex.imCLM.contDiff.comp (contDiff_fst (𝕜 := ℝ)))
    · simpa using contDiff_const.mul (contDiff_const.sub hn)
  contMDiffOn_invFun := by
    refine (contMDiffOn_iff_contDiffOn).2 fun q hq => ?_
    have hn : ContDiffAt ℝ ∞ (fun q : E3 => ‖q‖) q := contDiffAt_norm ℝ (ne_zero_of_mem_hemiTarget hq)
    have hp : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun q : E3 => q i) q := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
    refine (ContDiffAt.prodMk (((hn.add (contDiffAt_const.mul (hp 2))).inv (ne_of_gt hq)).smul ?_)
      (contDiffAt_const.mul (hn.sub contDiffAt_const))).contDiffWithinAt
    unfold shadow
    exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp q ((hp 0).sub contDiffAt_const))).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp q (hp 1)).mul contDiffAt_const)

/-- The rim depth of the neighbourhood of the hemisphere of radius `c`, at radius `r`. -/
noncomputable def hemiDepth (c r : ℝ) : ℝ :=
  Real.exp 1 * expNegInvGlue (1 - (4 * (r - c)) ^ 2)

/-- The depth is nonnegative, and not zero exactly within a quarter of the radius. -/
theorem hemiDepth_nonneg (c r : ℝ) : 0 ≤ hemiDepth c r :=
  mul_nonneg (Real.exp_pos 1).le (expNegInvGlue.nonneg _)

/-- The depth vanishes a quarter away from the radius, and only there. -/
theorem hemiDepth_pos_iff (c r : ℝ) : 0 < hemiDepth c r ↔ |4 * (r - c)| < 1 := by
  constructor
  · intro h
    by_contra hle
    rw [not_lt] at hle
    rw [hemiDepth, expNegInvGlue.zero_of_nonpos (by nlinarith [sq_abs (4 * (r - c))]), mul_zero] at h
    exact lt_irrefl _ h
  · exact fun h => mul_pos (Real.exp_pos 1)
      (expNegInvGlue.pos_of_pos (by nlinarith [sq_abs (4 * (r - c)), abs_nonneg (4 * (r - c))]))

/-- The equation of the plane compressed along the upper hemisphere of radius `1` and the lower
one of radius `5`. -/
noncomputable def hemiEquation (q : E3) : ℝ :=
  q 2 - (‖q‖ + q 2) * hemiDepth 1 ‖q‖ + (‖q‖ - q 2) * hemiDepth 5 ‖q‖

/-- The neighbourhoods of a hemisphere, read in space. -/
theorem mem_image_hemiTube {c ε : ℝ} (hε : ε * ε = 1) (hc : 1 ≤ c) (q : E3) :
    (q ∈ hemiTube c ε hε '' {p : ℂ × ℝ | ‖p.1‖ ≤ 1 ∧ |p.2| < rimProfile p.1} ↔
        0 ≤ ε * q 2 ∧ ε * q 2 < (‖q‖ + ε * q 2) * hemiDepth c ‖q‖) ∧
      (q ∈ hemiTube c ε hε '' {p : ℂ × ℝ | ‖p.1‖ ≤ 1 ∧ |p.2| ≤ rimProfile p.1} ↔
        0 ≤ ε * q 2 ∧ |4 * (‖q‖ - c)| ≤ 1 ∧
          ε * q 2 ≤ (‖q‖ + ε * q 2) * hemiDepth c ‖q‖) := by
  set T := hemiTube c ε hε
  have hsrc : ∀ p : ℂ × ℝ, ‖p.1‖ ≤ 1 → |p.2| ≤ rimProfile p.1 → p ∈ T.source := fun p hp ht => by
    refine ⟨mem_univ _, show -(4 * c) < p.2 from ?_⟩
    have := abs_le.1 (ht.trans (rimProfile_spec hp).2.1)
    linarith
  have key : ∀ A : Set (ℂ × ℝ), A ⊆ T.source → ∀ q : E3,
      (q ∈ T '' A ↔ q ∈ hemiTarget ε ∧
        (((‖q‖ + ε * q 2)⁻¹ • shadow 0 q, 4 * (‖q‖ - c)) : ℂ × ℝ) ∈ A) := by
    intro A hA q
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨T.map_source' (hA hp), ?_⟩
      rwa [show (((‖T p‖ + ε * T p 2)⁻¹ • shadow 0 (T p), 4 * (‖T p‖ - c)) : ℂ × ℝ) = p from
        T.left_inv' (hA hp)]
    · exact fun h => ⟨_, h.2, T.right_inv' h.1⟩
  -- the stereographic coordinate
  have hmem : ∀ {q : E3}, q ∈ hemiTarget ε →
      ‖(‖q‖ + ε * q 2)⁻¹ • shadow 0 q‖ ^ 2 = (‖q‖ - ε * q 2) / (‖q‖ + ε * q 2) := by
    intro q hq
    have hs : 0 < ‖q‖ + ε * q 2 := hq
    have hn : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [sq_abs]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_shadow_sq, sub_zero]
    field_simp
    linear_combination (q 2 ^ 2) * hε - hn
  have hle : ∀ {q : E3}, q ∈ hemiTarget ε →
      (‖(‖q‖ + ε * q 2)⁻¹ • shadow 0 q‖ ≤ 1 ↔ 0 ≤ ε * q 2) := by
    intro q hq
    have hs : 0 < ‖q‖ + ε * q 2 := hq
    rw [← pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, hmem hq, div_le_one hs]
    constructor <;> intro h <;> linarith
  have hd : ∀ {q : E3}, q ∈ hemiTarget ε →
      (2 * Real.exp 1 * expNegInvGlue (1 - (4 * (‖q‖ - c)) ^ 2) ≤
          1 - ‖(‖q‖ + ε * q 2)⁻¹ • shadow 0 q‖ ^ 2 ↔
        (‖q‖ + ε * q 2) * hemiDepth c ‖q‖ ≤ ε * q 2) ∧
      (1 - ‖(‖q‖ + ε * q 2)⁻¹ • shadow 0 q‖ ^ 2 =
          2 * Real.exp 1 * expNegInvGlue (1 - (4 * (‖q‖ - c)) ^ 2) ↔
        ε * q 2 = (‖q‖ + ε * q 2) * hemiDepth c ‖q‖) := by
    intro q hq
    have hs : 0 < ‖q‖ + ε * q 2 := hq
    rw [hmem hq, one_sub_div hs.ne', hemiDepth, le_div_iff₀ hs, div_eq_iff hs.ne']
    constructor <;> constructor <;> intro h <;> linarith
  have htarget : ∀ {q : E3}, 0 ≤ ε * q 2 → q ≠ 0 → q ∈ hemiTarget ε := fun h hq => by
    have := norm_pos_iff.2 hq
    show 0 < ‖_‖ + ε * _
    linarith
  constructor
  · rw [key {p : ℂ × ℝ | ‖p.1‖ ≤ 1 ∧ |p.2| < rimProfile p.1} (fun p hp => hsrc p hp.1 hp.2.le)]
    constructor
    · rintro ⟨hq, hz, ht⟩
      exact ⟨(hle hq).1 hz,
        not_le.1 fun h => ht.not_ge ((rimProfile_le_iff hz _).1 ((hd hq).1.2 h))⟩
    · rintro ⟨h0, h⟩
      have hq : q ∈ hemiTarget ε := htarget h0 (by rintro rfl; simp at h)
      have hz := (hle hq).2 h0
      exact ⟨hq, hz, not_le.1 fun h' => h.not_ge ((hd hq).1.1 ((rimProfile_le_iff hz _).2 h'))⟩
  · rw [key {p : ℂ × ℝ | ‖p.1‖ ≤ 1 ∧ |p.2| ≤ rimProfile p.1} (fun p hp => hsrc p hp.1 hp.2)]
    constructor
    · rintro ⟨hq, hz, ht⟩
      refine ⟨(hle hq).1 hz, ht.trans (rimProfile_spec hz).2.1, not_lt.1 fun h => ?_⟩
      have h' := (rimProfile_le_iff hz _).1 ((hd hq).1.2 h.le)
      rcases hz.lt_or_eq with hlt | heq
      · exact h.ne' ((hd hq).2.1 (((rimProfile_spec hz).2.2.2 hlt _).2 (le_antisymm ht h')))
      · have h1 := hmem hq
        rw [heq, one_pow, eq_comm, div_eq_one_iff_eq (ne_of_gt hq)] at h1
        have := mul_nonneg (le_of_lt hq) (hemiDepth_nonneg c ‖q‖)
        linarith
    · rintro ⟨h0, ht, h⟩
      have hq : q ∈ hemiTarget ε := htarget h0 (by
        rintro rfl
        have := abs_le.1 ht
        simp at this
        linarith)
      have hz := (hle hq).2 h0
      refine ⟨hq, hz, ?_⟩
      rcases hz.lt_or_eq with hlt | heq
      · refine not_lt.1 fun h' => h'.ne' ?_
        exact (((rimProfile_spec hz).2.2.2 hlt _).1
          ((hd hq).2.2 (le_antisymm h ((hd hq).1.1 ((rimProfile_le_iff hz _).2 h'.le)))))
      · rw [(rimProfile_spec hz).2.2.1 heq]
        exact ht

/-- The equation is smooth. -/
theorem contDiff_hemiEquation : ContDiff ℝ ∞ hemiEquation := by
  have hp : ∀ q, ContDiffAt ℝ ∞ (fun q : E3 => q 2) q := fun q =>
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  rcases eq_or_ne q 0 with rfl | hq
  · refine (hp 0).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_norm.tendsto' (0 : E3) 0 norm_zero).eventually_lt_const
      (show (0 : ℝ) < 1 / 2 by norm_num)] with x hx
    have hz : ∀ c : ℝ, 1 ≤ c → hemiDepth c ‖x‖ = 0 := fun c hc => by
      refine le_antisymm (not_lt.1 fun h => ?_) (hemiDepth_nonneg _ _)
      have := abs_lt.1 ((hemiDepth_pos_iff _ _).1 h)
      linarith
    simp [hemiEquation, hz 1 le_rfl, hz 5 (by norm_num)]
  · have hn : ContDiffAt ℝ ∞ (fun q : E3 => ‖q‖) q := contDiffAt_norm ℝ hq
    have ha : ∀ c : ℝ, ContDiffAt ℝ ∞ (fun q : E3 => hemiDepth c ‖q‖) q := fun c =>
      contDiffAt_const.mul (expNegInvGlue.contDiff.contDiffAt.comp q
        (contDiffAt_const.sub ((contDiffAt_const.mul (hn.sub contDiffAt_const)).pow 2)))
    exact ((hp q).sub ((hn.add (hp q)).mul (ha 1))).add ((hn.sub (hp q)).mul (ha 5))

/-- At most one of the depths is not zero. -/
theorem hemiDepth_eq_zero_or (r : ℝ) : hemiDepth 1 r = 0 ∨ hemiDepth 5 r = 0 := by
  by_contra h
  rw [not_or] at h
  have h1 := abs_lt.1 ((hemiDepth_pos_iff _ _).1 ((hemiDepth_nonneg 1 r).lt_of_ne' h.1))
  have h5 := abs_lt.1 ((hemiDepth_pos_iff _ _).1 ((hemiDepth_nonneg 5 r).lt_of_ne' h.2))
  linarith

/-- The two sides of the equation are the compressed half-spaces. -/
theorem hemi_sides :
    ({q : E3 | 0 ≤ q 2} \ hemiTube 1 1 (mul_one 1) '' {p : ℂ × ℝ | ‖p.1‖ ≤ 1 ∧ |p.2| < rimProfile p.1}) ∪
        hemiTube 5 (-1) (by norm_num) '' {p : ℂ × ℝ | ‖p.1‖ ≤ 1 ∧ |p.2| ≤ rimProfile p.1} =
          {q | 0 ≤ hemiEquation q} ∧
      ({q : E3 | q 2 ≤ 0} \ hemiTube 5 (-1) (by norm_num) '' {p : ℂ × ℝ | ‖p.1‖ ≤ 1 ∧ |p.2| < rimProfile p.1}) ∪
        hemiTube 1 1 (mul_one 1) '' {p : ℂ × ℝ | ‖p.1‖ ≤ 1 ∧ |p.2| ≤ rimProfile p.1} =
          {q | hemiEquation q ≤ 0} := by
  have hU := fun q => (mem_image_hemiTube (mul_one (1 : ℝ)) le_rfl q).1
  have hV := fun q => (mem_image_hemiTube (mul_one (1 : ℝ)) le_rfl q).2
  have hU' := fun q => (mem_image_hemiTube (ε := -1) (by norm_num) (show (1 : ℝ) ≤ 5 by norm_num) q).1
  have hV' := fun q => (mem_image_hemiTube (ε := -1) (by norm_num) (show (1 : ℝ) ≤ 5 by norm_num) q).2
  have hband : ∀ (c : ℝ) (q : E3), 0 < hemiDepth c ‖q‖ → |4 * (‖q‖ - c)| ≤ 1 := fun c q h =>
    ((hemiDepth_pos_iff _ _).1 h).le
  constructor <;> ext q <;>
    simp only [mem_union, mem_sdiff, mem_ofPred_eq, hU, hV, hU', hV', hemiEquation]
  all_goals
    have hr := abs_le.1 (PiLp.norm_apply_le q 2 : |q 2| ≤ ‖q‖)
    have hb1 := hband 1 q
    have hb5 := hband 5 q
    rcases hemiDepth_eq_zero_or ‖q‖ with h | h <;> rw [h]
  · rcases (hemiDepth_nonneg 5 ‖q‖).eq_or_lt with h5 | h5
    · rw [← h5]
      constructor
      · rintro (⟨h0, -⟩ | ⟨-, -, h0⟩) <;> linarith
      · intro h0
        exact Or.inl ⟨by linarith, fun hh => by linarith [hh.1, hh.2]⟩
    · constructor
      · rintro (⟨h0, -⟩ | ⟨-, -, h0⟩)
        · nlinarith
        · linarith
      · intro h0
        rcases le_total 0 (q 2) with hz | hz
        · exact Or.inl ⟨hz, fun hh => by linarith [hh.1, hh.2]⟩
        · exact Or.inr ⟨by linarith, hb5 h5, by linarith⟩
  · constructor
    · rintro (⟨h0, hn⟩ | ⟨h0, ht, h5⟩)
      · linarith [not_lt.1 fun hh => hn ⟨by linarith, hh⟩]
      · rw [show hemiDepth 1 ‖q‖ = 0 from le_antisymm (not_lt.1 fun hp => by
          linarith [(abs_le.1 (hb1 hp)).2, (abs_le.1 ht).1]) (hemiDepth_nonneg _ _)]
        linarith
    · intro h0
      have hq : 0 ≤ q 2 := by nlinarith [hemiDepth_nonneg 1 ‖q‖]
      exact Or.inl ⟨hq, fun hh => by linarith [hh.2]⟩
  · constructor
    · rintro (⟨h0, hn⟩ | ⟨h0, ht, h1⟩)
      · linarith [not_lt.1 fun hh => hn ⟨by linarith, hh⟩]
      · rw [show hemiDepth 5 ‖q‖ = 0 from le_antisymm (not_lt.1 fun hp => by
          linarith [(abs_le.1 (hb5 hp)).1, (abs_le.1 ht).2]) (hemiDepth_nonneg _ _)]
        linarith
    · intro h0
      have hq : q 2 ≤ 0 := by nlinarith [hemiDepth_nonneg 5 ‖q‖]
      exact Or.inl ⟨hq, fun hh => by linarith [hh.2]⟩
  · rcases (hemiDepth_nonneg 1 ‖q‖).eq_or_lt with h1 | h1
    · rw [← h1]
      constructor
      · rintro (⟨h0, -⟩ | ⟨-, -, h0⟩) <;> linarith
      · intro h0
        exact Or.inl ⟨by linarith, fun hh => by linarith [hh.1, hh.2]⟩
    · constructor
      · rintro (⟨h0, -⟩ | ⟨-, -, h0⟩)
        · nlinarith
        · linarith
      · intro h0
        rcases le_total (q 2) 0 with hz | hz
        · exact Or.inl ⟨hz, fun hh => by linarith [hh.1, hh.2]⟩
        · exact Or.inr ⟨by linarith, hb1 h1, by linarith⟩

/-- The derivative of a plane less two caps of opposite sides is not zero on its zeros. -/
theorem hemiEquation_regular (q : E3) (hq : hemiEquation q = 0) :
    fderiv ℝ hemiEquation q ≠ 0 := by
  intro hzero
  set a := hemiDepth 1 ‖q‖ with ha
  set b := hemiDepth 5 ‖q‖ with hb
  rcases eq_or_ne q 0 with rfl | hq0
  · -- at the origin the equation is the height
    have hev : hemiEquation =ᶠ[𝓝 (0 : E3)] fun x => x 2 := by
      filter_upwards [(continuous_norm.tendsto' (0 : E3) 0 norm_zero).eventually_lt_const
        (show (0 : ℝ) < 1 / 2 by norm_num)] with x hx
      have hz : ∀ c : ℝ, 1 ≤ c → hemiDepth c ‖x‖ = 0 := fun c hc => by
        refine le_antisymm (not_lt.1 fun h => ?_) (hemiDepth_nonneg _ _)
        have := abs_lt.1 ((hemiDepth_pos_iff _ _).1 h)
        linarith
      simp [hemiEquation, hz 1 le_rfl, hz 5 (by norm_num)]
    rw [hev.fderiv_eq, show (fun q : E3 => q 2) = EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) from rfl,
      ContinuousLinearMap.fderiv] at hzero
    have := congrArg (fun L => L (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) hzero
    simp at this
  have hF := (contDiff_hemiEquation.differentiable (by simp) q).hasFDerivAt
  have hsq : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [sq_abs]
  have hr : 0 < ‖q‖ := norm_pos_iff.2 hq0
  -- the directional derivatives
  have along : ∀ (v : E3), HasDerivAt (fun s : ℝ => hemiEquation (q + s • v)) 0 0 := fun v => by
    have hl : HasDerivAt (fun s : ℝ => q + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
    have := hF.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    rwa [hzero] at this
  have hnorm : ∀ v : E3, HasDerivAt (fun s : ℝ => ‖q + s • v‖) (inner ℝ q v / ‖q‖) 0 := fun v => by
    have hl : HasDerivAt (fun s : ℝ => q + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
    have h2 := hl.norm_sq.sqrt (by simp [hr.ne'])
    simp only [zero_smul, add_zero] at h2
    refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp [Real.sqrt_sq (norm_nonneg _)]
    · rw [Real.sqrt_sq hr.le]
      ring
  have hdepth : ∀ c : ℝ, DifferentiableAt ℝ (hemiDepth c) ‖q‖ := fun c =>
    ((contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub
      ((contDiff_const.mul (contDiff_id.sub contDiff_const)).pow 2)))).differentiable
        (n := ∞) (by simp)) _
  have hd : ∀ v : E3, (v 2) * (1 - a - b) +
      inner ℝ q v / ‖q‖ * (b - a - (‖q‖ + q 2) * deriv (hemiDepth 1) ‖q‖ +
        (‖q‖ - q 2) * deriv (hemiDepth 5) ‖q‖) = 0 := by
    intro v
    have h2 : HasDerivAt (fun s : ℝ => (q + s • v) 2) (v 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v 2)).const_add (q 2)
    have hn := hnorm v
    have hd1 := (hdepth 1).hasDerivAt.comp_of_eq (0 : ℝ) hn (by simp)
    have hd5 := (hdepth 5).hasDerivAt.comp_of_eq (0 : ℝ) hn (by simp)
    have h := ((h2.sub ((hn.add h2).mul hd1)).add ((hn.sub h2).mul hd5)).unique (along v)
    simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, zero_smul, add_zero] at h
    rw [← ha, ← hb] at h
    rw [← h]
    ring
  -- a horizontal circle direction and the direction to the pole
  set w : E3 := !₂[q 0 * q 2, q 1 * q 2, q 2 ^ 2 - ‖q‖ ^ 2] with hw
  have hqw : inner ℝ q w = (0 : ℝ) := by
    rw [hw, PiLp.inner_apply, Fin.sum_univ_three]
    simp [hsq]
    ring
  have h1 := hd w
  rw [hqw] at h1
  simp [hw] at h1
  have hab : 1 - a - b ≠ 0 := by
    intro hab
    rcases hemiDepth_eq_zero_or ‖q‖ with h | h
    · rw [← ha] at h
      rw [hemiEquation, ← ha, ← hb, h, show b = 1 by linarith] at hq
      linarith
    · rw [← hb] at h
      rw [hemiEquation, ← ha, ← hb, h, show a = 1 by linarith] at hq
      linarith
  have hz : q 2 = ‖q‖ ∨ q 2 = -‖q‖ := by
    rw [← sq_eq_sq_iff_eq_or_eq_neg]
    have := h1.resolve_right hab
    linarith
  -- on the axis the depth is one half and still changes
  have hstrict : ∀ c : ℝ, hemiDepth c ‖q‖ = 1 / 2 → deriv (hemiDepth c) ‖q‖ ≠ 0 := by
    intro c hc
    set u := 1 - (4 * (‖q‖ - c)) ^ 2 with hu'
    have hu : 0 < u := by
      have := abs_lt.1 ((hemiDepth_pos_iff c ‖q‖).1 (by rw [hc]; norm_num))
      nlinarith
    have hne : ‖q‖ - c ≠ 0 := by
      intro h0
      rw [hemiDepth, h0] at hc
      simp [expNegInvGlue, ← Real.exp_add] at hc
      norm_num at hc
    have hg : HasDerivAt expNegInvGlue (Real.exp (-u⁻¹) * (u ^ 2)⁻¹) u := by
      refine (HasDerivAt.congr_of_eventuallyEq (by
        simpa [neg_neg] using ((hasDerivAt_inv hu.ne').neg.exp))
        ((eventually_gt_nhds hu).mono fun x hx => by simp [expNegInvGlue, not_le.2 hx]))
    have hi : HasDerivAt (fun r : ℝ => 1 - (4 * (r - c)) ^ 2) (-(32 * (‖q‖ - c))) ‖q‖ :=
      ((((hasDerivAt_id ‖q‖).sub_const c).const_mul 4).fun_pow 2).const_sub 1 |>.congr_deriv
        (by simp; ring)
    have hh : HasDerivAt (hemiDepth c)
        (Real.exp 1 * (Real.exp (-u⁻¹) * (u ^ 2)⁻¹ * -(32 * (‖q‖ - c)))) ‖q‖ :=
      ((hg.comp_of_eq _ hi hu').const_mul (Real.exp 1)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r => rfl)
    rw [hh.deriv]
    simp [Real.exp_ne_zero, hu.ne', hne]
  rw [hemiEquation, ← ha, ← hb] at hq
  have h2 := hd q
  rw [real_inner_self_eq_norm_sq, pow_two, mul_div_assoc, div_self hr.ne', mul_one] at h2
  rcases hz with hz | hz
  · rw [hz] at hq h2
    have haa : a = 1 / 2 :=
      mul_left_cancel₀ (mul_ne_zero two_ne_zero hr.ne') (by linear_combination (-1 : ℝ) * hq)
    have hbb : b = 0 := (hemiDepth_eq_zero_or ‖q‖).resolve_left fun h => by
      rw [← ha, haa] at h
      norm_num at h
    refine hstrict 1 (ha ▸ haa) (mul_left_cancel₀
      (mul_ne_zero (mul_ne_zero two_ne_zero hr.ne') hr.ne') ?_)
    linear_combination (-1 : ℝ) * h2 + (-2 * ‖q‖) * haa
  · rw [hz] at hq h2
    have hbb : b = 1 / 2 :=
      mul_left_cancel₀ (mul_ne_zero two_ne_zero hr.ne') (by linear_combination hq)
    have haa : a = 0 := (hemiDepth_eq_zero_or ‖q‖).resolve_right fun h => by
      rw [← hb, hbb] at h
      norm_num at h
    refine hstrict 5 (hb ▸ hbb) (mul_left_cancel₀
      (mul_ne_zero (mul_ne_zero two_ne_zero hr.ne') hr.ne') ?_)
    linear_combination h2 + (-2 * ‖q‖) * hbb

/-- The middle part of the compressed plane reaches strictly below and above. -/
theorem exists_middle :
    ∃ C : Set E3, IsPreconnected C ∧ C ⊆ {q | hemiEquation q = 0} ∧ !₂[(5 / 2 : ℝ), 0, 0] ∈ C ∧
      (∃ q ∈ C, q 2 < 0) ∧ ∃ q ∈ C, 0 < q 2 := by
  set h : ℝ → ℝ := fun r =>
    r * (hemiDepth 1 r / (1 - hemiDepth 1 r) - hemiDepth 5 r / (1 - hemiDepth 5 r))
  set S : Set ℝ := Icc (31 / 25) (119 / 25)
  have hlt : ∀ r ∈ S, hemiDepth 1 r < 1 / 2 ∧ hemiDepth 5 r < 1 / 2 := by
    have key : ∀ c r : ℝ, 24 / 25 ≤ |4 * (r - c)| → hemiDepth c r < 1 / 2 := by
      intro c r hh
      rcases le_or_gt (1 - (4 * (r - c)) ^ 2) 0 with hu | hu
      · simp [hemiDepth, expNegInvGlue.zero_of_nonpos hu]
      set u := 1 - (4 * (r - c)) ^ 2 with hu'
      have hsmall : u ≤ 49 / 625 := by nlinarith [sq_abs (4 * (r - c))]
      have hinv : 3 ≤ u⁻¹ := (le_inv_comm₀ (by norm_num) hu).2 (by linarith)
      have h3 : 3 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      rw [hemiDepth, expNegInvGlue, if_neg (not_le.2 hu), ← Real.exp_add]
      calc Real.exp (1 + -u⁻¹) ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)
        _ = (Real.exp 2)⁻¹ := Real.exp_neg 2
        _ ≤ 3⁻¹ := inv_anti₀ (by norm_num) h3
        _ < 1 / 2 := by norm_num
    intro r hr
    obtain ⟨h1, h2⟩ : 31 / 25 ≤ r ∧ r ≤ 119 / 25 := hr
    exact ⟨key 1 r (le_abs.2 (Or.inl (by linarith))), key 5 r (le_abs.2 (Or.inr (by linarith)))⟩
  have hh : ∀ r ∈ S, |h r| ≤ r := by
    intro r hr
    obtain ⟨h1, h5⟩ := hlt r hr
    have hr0 : 0 ≤ r := le_trans (by norm_num) hr.1
    have hb : ∀ x : ℝ, 0 ≤ x → x < 1 / 2 → 0 ≤ x / (1 - x) ∧ x / (1 - x) ≤ 1 := fun x hx hx' =>
      ⟨div_nonneg hx (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    obtain ⟨ha0, ha1⟩ := hb _ (hemiDepth_nonneg 1 r) h1
    obtain ⟨hb0, hb1⟩ := hb _ (hemiDepth_nonneg 5 r) h5
    rw [abs_mul, abs_of_nonneg hr0]
    exact mul_le_of_le_one_right hr0 (abs_le.2 ⟨by linarith, by linarith⟩)
  set p : ℝ → E3 := fun r => !₂[Real.sqrt (r ^ 2 - h r ^ 2), 0, h r]
  have hpn : ∀ r ∈ S, ‖p r‖ = r := by
    intro r hr
    have hr0 : 0 ≤ r := le_trans (by norm_num) hr.1
    have h2 : h r ^ 2 ≤ r ^ 2 := sq_le_sq' (abs_le.1 (hh r hr)).1 (abs_le.1 (hh r hr)).2
    rw [← pow_left_inj₀ (norm_nonneg _) hr0 two_ne_zero, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three]
    simp [p, Real.sq_sqrt (sub_nonneg.2 h2)]
  have hcont : ContinuousOn p S := by
    have hd : ∀ c, Continuous (hemiDepth c) := fun c =>
      continuous_const.mul (expNegInvGlue.contDiff.continuous (n := 0).comp
        (continuous_const.sub ((continuous_const.mul (continuous_id.sub continuous_const)).pow 2)))
    have hc : ContinuousOn h S := continuousOn_id.mul (((hd 1).continuousOn.div
      (continuousOn_const.sub (hd 1).continuousOn) fun r hr =>
        sub_ne_zero.2 (by linarith [(hlt r hr).1] : hemiDepth 1 r < 1).ne').sub
      ((hd 5).continuousOn.div (continuousOn_const.sub (hd 5).continuousOn) fun r hr =>
        sub_ne_zero.2 (by linarith [(hlt r hr).2] : hemiDepth 5 r < 1).ne'))
    have hs : ContinuousOn (fun r => Real.sqrt (r ^ 2 - h r ^ 2)) S :=
      Real.continuous_sqrt.comp_continuousOn ((continuousOn_id.pow 2).sub (hc.pow 2))
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    fin_cases i
    · simpa using hs
    · simpa using continuousOn_const
    · simpa using hc
  refine ⟨p '' S, isPreconnected_Icc.image p hcont, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨r, hr, rfl⟩
    obtain ⟨h1, h5⟩ := hlt r hr
    have e2 : p r 2 = h r := by simp [p]
    show hemiEquation (p r) = 0
    rw [hemiEquation, hpn r hr, e2]
    simp only [h]
    rcases hemiDepth_eq_zero_or r with hz | hz
    · rw [hz]
      have : (1 : ℝ) - hemiDepth 5 r ≠ 0 := by linarith
      field_simp
      ring
    · rw [hz]
      have : (1 : ℝ) - hemiDepth 1 r ≠ 0 := by linarith
      field_simp
      ring
  · refine ⟨5 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hz : ∀ c : ℝ, c = 1 ∨ c = 5 → hemiDepth c (5 / 2) = 0 := fun c hc =>
      le_antisymm (not_lt.1 fun hp => by
        have := abs_lt.1 ((hemiDepth_pos_iff _ _).1 hp)
        rcases hc with rfl | rfl <;> linarith) (hemiDepth_nonneg _ _)
    have h0 : h (5 / 2) = 0 := by simp [h, hz 1 (Or.inl rfl), hz 5 (Or.inr rfl)]
    simp [p, h0, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
  · have hS : (119 / 25 : ℝ) ∈ S := ⟨by norm_num, le_rfl⟩
    refine ⟨p (119 / 25), mem_image_of_mem p hS, ?_⟩
    have hp5 : 0 < hemiDepth 5 (119 / 25) := (hemiDepth_pos_iff _ _).2 (by norm_num)
    have hp1 : hemiDepth 1 (119 / 25) = 0 := (hemiDepth_eq_zero_or _).resolve_right hp5.ne'
    have := (hlt _ hS).2
    have hq : 0 < hemiDepth 5 (119 / 25) / (1 - hemiDepth 5 (119 / 25)) :=
      div_pos hp5 (by linarith)
    show p (119 / 25) 2 < 0
    simp [p, h, hp1]
    linarith
  · have hS : (31 / 25 : ℝ) ∈ S := ⟨le_rfl, by norm_num⟩
    refine ⟨p (31 / 25), mem_image_of_mem p hS, ?_⟩
    have hp1 : 0 < hemiDepth 1 (31 / 25) := (hemiDepth_pos_iff _ _).2 (by norm_num)
    have hp5 : hemiDepth 5 (31 / 25) = 0 := (hemiDepth_eq_zero_or _).resolve_left hp1.ne'
    have := (hlt _ hS).1
    have hq : 0 < hemiDepth 1 (31 / 25) / (1 - hemiDepth 1 (31 / 25)) :=
      div_pos hp1 (by linarith)
    show 0 < p (31 / 25) 2
    simp [p, h, hp5]
    linarith

end StandardForms.CassonGordon.RoundedCylinder
