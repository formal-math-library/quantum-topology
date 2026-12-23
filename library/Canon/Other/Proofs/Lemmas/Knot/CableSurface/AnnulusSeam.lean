import Canon.Other.Proofs.Lemmas.Knot.CableSurface.GluedInjective
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.TubeFrame
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.Winding

/-!
# The exterior of a cable cut along the cabling annulus

The middle annulus cuts the exterior of a cable in two and its boundary torus along two circles.
An arc of the torus from one circle to the other and an arc across the annulus differ in the
meridian coordinate, continued over the exterior, by a half-turn on either side, and in their
fibre parameters by a root of unity of order `q`. So for `|p| ≥ 2` and `q ≥ 2` they are not
homotopic relative to their ends. Nothing is asked of the companion but its meridian coordinate.

## Main results

* `Canon.CableSurface.annulusHalf_inter`
* `Canon.CableSurface.lineAngle_eq_of_homotopic`
-/

noncomputable section

open Set Real Topology
open scoped unitInterval

namespace Canon.CableSurface

variable {p : ℤ} {q : ℕ}

/-- A point of the circle is known from its powers to two coprime exponents. -/
theorem eq_of_zpow_eq_zpow {m n : ℤ} (h : IsCoprime m n) {s s' : Circle} (hm : s ^ m = s' ^ m)
    (hn : s ^ n = s' ^ n) : s = s' := by
  obtain ⟨a, b, hab⟩ := h
  rw [← zpow_one s, ← zpow_one s', ← hab, zpow_add, zpow_add, mul_comm a, mul_comm b, zpow_mul,
    zpow_mul, zpow_mul, zpow_mul, hm, hn]

theorem coe_exp_neg_pi_div_two : (Circle.exp (-(π / 2)) : ℂ) = -Complex.I := by
  rw [Circle.exp_neg, Circle.coe_inv, coe_exp_pi_div_two, Complex.inv_I]

/-- The angle in the right half of the circle, or in the left. -/
def halfAngle (s : Bool) (θ : Circle) : ℝ :=
  bif s then (θ : ℂ).arg else (-(θ : ℂ)).arg + π

theorem exp_halfAngle (s : Bool) (θ : Circle) : Circle.exp (halfAngle s θ) = θ := by
  cases s
  · refine Circle.ext ?_
    simp only [halfAngle, cond_false, Circle.coe_exp, Complex.ofReal_add, add_mul,
      Complex.exp_add, Complex.exp_pi_mul_I]
    have h := Complex.norm_mul_exp_arg_mul_I (-(θ : ℂ))
    rw [norm_neg, Circle.norm_coe, Complex.ofReal_one, one_mul] at h
    rw [h]
    ring
  · exact Circle.exp_arg θ

theorem continuous_halfAngle_comp {Z : Type*} [TopologicalSpace Z] {g : Z → Circle}
    (hg : Continuous g) {s : Bool} (h : ∀ z, 0 ≤ SeamPaths.sideSign s * (g z : ℂ).re) :
    Continuous fun z => halfAngle s (g z) := by
  have hne : ∀ {w : ℂ}, ‖w‖ = 1 → 0 ≤ w.re → w ∈ Complex.slitPlane := fun {w} hw hre => by
    rw [Complex.mem_slitPlane_iff]
    refine hre.lt_or_eq.imp id fun h0 him => ?_
    rw [show w = 0 from Complex.ext h0.symm him, norm_zero] at hw
    exact zero_ne_one hw
  cases s
  · simp only [halfAngle, cond_false]
    refine (Complex.continuousOn_arg.comp_continuous (by fun_prop) fun z => ?_).add continuous_const
    exact hne (by rw [norm_neg, Circle.norm_coe]) (by simpa [SeamPaths.sideSign] using h z)
  · simp only [halfAngle, cond_true]
    exact Complex.continuousOn_arg.comp_continuous (by fun_prop) fun z =>
      hne (Circle.norm_coe _) (by simpa [SeamPaths.sideSign] using h z)

theorem halfAngle_upper (s : Bool) : halfAngle s (Circle.exp (π / 2)) = π / 2 := by
  cases s <;> simp only [halfAngle, cond_false, cond_true, coe_exp_pi_div_two, Complex.arg_I,
    Complex.arg_neg_I]
  ring

theorem halfAngle_lower (s : Bool) :
    halfAngle s (Circle.exp (-(π / 2))) = bif s then -(π / 2) else 3 * π / 2 := by
  cases s <;> simp only [halfAngle, cond_false, cond_true, coe_exp_neg_pi_div_two, neg_neg,
    Complex.arg_I, Complex.arg_neg_I]
  ring

/-- The torus in the coordinates of the first circle and the line angle. -/
def lineHomeo (a : ℤ) : Circle × Circle ≃ₜ Torus where
  toFun v := (v.1, v.2 * v.1 ^ a)
  invFun x := (x.1, lineAngle a x)
  left_inv v := Prod.ext rfl (by simp [lineAngle, mul_comm v.2, ← mul_assoc])
  right_inv x := Prod.ext rfl (by simp [lineAngle])
  continuous_toFun := continuous_fst.prodMk (by fun_prop)
  continuous_invFun := continuous_fst.prodMk (lineAngle a).continuous

/-- The second coordinate from a lift of the first and the line angle. -/
theorem exp_lineLift (a : ℤ) (s : Bool) (x : Torus) {A : ℝ} (hA : Circle.exp A = x.1) :
    Circle.exp ((a : ℝ) * A + halfAngle s (lineAngle a x)) = x.2 := by
  rw [Circle.exp_add, Circle.exp_intCast_mul, hA, exp_halfAngle]
  exact (mul_comm _ _).trans (congrArg Prod.snd ((lineHomeo a).apply_symm_apply x))

/-- The point at the end of the middle arc. -/
theorem bandPoint_end {u₀ : ℝ} (hu₀ : |u₀| = 1) :
    bandPoint u₀ 0 = 1 + (u₀ : ℂ) * Complex.I / 2 := by
  have hR : bandR u₀ 0 = 1 / 2 := by
    rw [bandR, arcRadius_of_ge (by rw [hu₀]; norm_num), hu₀,
      show (1 / 2 : ℝ) + 2 * (1 - 1) = 1 / 2 by norm_num, bandRadius_of_le _ (by norm_num)]
  rw [bandPoint, hR, bandTime_zero]
  rcases (abs_eq zero_le_one).1 hu₀ with rfl | rfl
  · rw [arcAngle_of_ge (by norm_num), one_mul, coe_exp_neg_pi_div_two]
    push_cast
    ring
  · rw [arcAngle_of_le_neg (by norm_num), neg_one_mul, neg_neg, coe_exp_pi_div_two]
    push_cast
    ring

/-- The angle of the gap along the middle annulus, from the end over `1 + i / 2` a half-turn on to
the end over `1 - i / 2`. -/
theorem exists_annulusAngle (hq : 2 ≤ q) :
    ∃ G : C(Icc (-1 : ℝ) 1, ℝ),
      (∀ z : Circle × Icc (-1 : ℝ) 1,
        Circle.exp (G z.2) = gapAngle p q (spaceAnnulus hq z)) ∧
      G ⟨1, by norm_num⟩ = π / 2 ∧ G ⟨-1, by norm_num⟩ = 3 * π / 2 := by
  let ζ : Icc (-1 : ℝ) 1 → ℂ := fun u₀ => bandPoint u₀ 0
  have hζc : Continuous ζ := continuous_bandPoint.comp
    (f := fun u₀ : Icc (-1 : ℝ) 1 => ((u₀ : ℝ), (0 : ℝ))) (by fun_prop)
  have hslit : ∀ u₀, -gap (ζ u₀) ∈ Complex.slitPlane := fun u₀ => by
    have hne : gap (ζ u₀) ≠ 0 := gap_ne_zero (bandPoint_ne_one u₀.2 (by simp))
    rw [Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im, neg_ne_zero]
    refine (em ((gap (ζ u₀)).im = 0)).imp (fun h => ?_) id
    have hre : (gap (ζ u₀)).re ≤ 0 := by
      have h2 := (rise_mem (7 / 4) 2 ‖ζ u₀‖).2
      have h1 := (rise_mem (1 / 8) (1 / 4) ‖ζ u₀‖).1
      simp only [gap, Complex.sub_im, Complex.im_ofReal_mul, Complex.ofReal_im, sub_zero,
        mul_eq_zero] at h
      simp only [gap, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re]
      rcases h with h | h
      · rw [h, zero_mul]
        linarith
      · have := (Complex.mem_slitPlane_iff.1
          (neg_bandPoint_mem_slitPlane u₀.2 (show (0 : ℝ) ∈ Ioo (-1) 1 by simp))).resolve_right
          (by simpa [ζ] using h)
        rw [Complex.neg_re] at this
        have := mul_nonpos_of_nonneg_of_nonpos h1 (show (ζ u₀).re ≤ 0 by simp only [ζ]; linarith)
        linarith
    exact neg_pos.2 (hre.lt_of_ne fun h0 => hne (Complex.ext h0 h))
  refine ⟨⟨fun u₀ => (-gap (ζ u₀)).arg + π, (Complex.continuousOn_arg.comp_continuous
    (continuous_gap.comp hζc).neg hslit).add continuous_const⟩, fun z => Circle.ext ?_, ?_, ?_⟩
  · show _ = gap (orbitCoord p q (spaceAnnulus hq z).1) /
      (‖gap (orbitCoord p q (spaceAnnulus hq z).1)‖ : ℂ)
    rw [show orbitCoord p q (spaceAnnulus hq z).1 = ζ z.2 from
      orbitCoord_fibrePoint p q (one_le_two.trans hq) _ _]
    simp only [ContinuousMap.coe_mk, Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add,
      Complex.exp_pi_mul_I]
    rw [eq_div_iff (by
      exact_mod_cast norm_ne_zero_iff.2 (gap_ne_zero (bandPoint_ne_one z.2.2 (by simp))))]
    have h := Complex.norm_mul_exp_arg_mul_I (-gap (ζ z.2))
    rw [norm_neg] at h
    linear_combination -h
  all_goals
    show (-gap (bandPoint _ 0)).arg + π = _
    rw [bandPoint_end (by norm_num), gap_of_middle, add_sub_cancel_left]
  · rw [show -(((1 : ℝ) : ℂ) * Complex.I / 2) = ((1 / 2 : ℝ) : ℂ) * -Complex.I by push_cast; ring,
      Complex.arg_real_mul _ (by norm_num), Complex.arg_neg_I]
    ring
  iterate 2
    · rw [Complex.norm_def, Complex.normSq_apply]
      norm_num
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
  · rw [show -(((-1 : ℝ) : ℂ) * Complex.I / 2) = ((1 / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.arg_real_mul _ (by norm_num), Complex.arg_I]
    ring
  iterate 2
    · rw [Complex.norm_def, Complex.normSq_apply]
      norm_num
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]

/-- The level function on the annulus from a lift of the fibre parameter and the gap angle. -/
theorem exp_annulusLift (hq : 2 ≤ q) {G : C(Icc (-1 : ℝ) 1, ℝ)}
    (hG : ∀ z : Circle × Icc (-1 : ℝ) 1, Circle.exp (G z.2) = gapAngle p q (spaceAnnulus hq z))
    (z : Circle × Icc (-1 : ℝ) 1) {B : ℝ} (hB : Circle.exp B = z.1) :
    Circle.exp (((p * q : ℤ) : ℝ) * B + G z.2) = levelMap p q p 1 (spaceAnnulus hq z) := by
  rw [Circle.exp_add, Circle.exp_intCast_mul, hB, hG]
  show _ = (z.1 ^ (q : ℤ)) ^ p * gapAngle p q (spaceAnnulus hq z) ^ (1 : ℤ)
  rw [← zpow_mul, mul_comm (q : ℤ), zpow_one]

/-- Where the middle annulus meets the torus about the pattern. -/
theorem eq_or_eq_of_innerTorus_eq (hq : 2 ≤ q) (hpq : IsCoprime p (q : ℤ)) {x : Torus}
    {z : Circle × Icc (-1 : ℝ) 1}
    (h : innerTorus (p := p) (one_le_two.trans hq) x = spaceAnnulus hq z) :
    (lineAngle (p * q) x = Circle.exp (π / 2) ∧ (z.2 : ℝ) = 1 ∧ z.1 = x.1) ∨
      (lineAngle (p * q) x = Circle.exp (-(π / 2)) ∧ (z.2 : ℝ) = -1 ∧
        x.1 ^ (q : ℤ) = z.1 ^ (q : ℤ) ∧ x.1 ^ p = Circle.exp (2 * π / q) * z.1 ^ p) := by
  have hq1 : 1 ≤ q := one_le_two.trans hq
  have e : collarPoint (p := p) (q := q) (x, ⟨0, by simp⟩) =
      fibrePoint p q z.1 (bandPoint z.2 0) := congrArg Subtype.val h
  have horb : orbitCoord p q (collarPoint (p := p) (q := q) (x, ⟨0, by simp⟩)) =
      bandPoint z.2 0 := by
    rw [e, orbitCoord_fibrePoint p q hq1]
  have hθ : bandPoint z.2 0 = 1 + (lineAngle (p * q) x : ℂ) / 2 := by
    rw [← horb, orbitCoord_collarPoint hq1, collarRadius]
    norm_num [show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]]
    ring
  have hu₀ : |(z.2 : ℝ)| = 1 := by
    have hR := norm_one_sub_bandPoint z.2.2 (show (0 : ℝ) ∈ Ioo (-1) 1 by simp)
    rw [hθ, sub_add_cancel_left, norm_neg, norm_div, Circle.norm_coe, Complex.norm_ofNat, bandR,
      bandTime_zero, ← bandRadius_of_le (π / 2) (show (1 / 2 : ℝ) ≤ 7 / 10 by norm_num)] at hR
    have hr := (strictMono_bandRadius (by linarith [pi_pos]) (by linarith [pi_pos])).injective hR
    have := abs_le.2 z.2.2
    rcases min_choice (3 / 2) (1 / 2 + 2 * (1 - |(z.2 : ℝ)|)) with c | c <;>
      rw [arcRadius, c] at hr <;> linarith
  have he := bandPoint_end hu₀
  rw [collarPoint_eq x _ hq1, horb, fibrePoint, Prod.mk.injEq] at e
  obtain ⟨e1, e2⟩ := e
  replace e2 := (div_left_inj' (two_ne_zero' ℂ)).1 e2
  have hroot : root q (bandPoint z.2 0) ≠ 0 := fun h0 => by
    have := root_pow q hq1 (bandPoint z.2 0)
    rw [h0, zero_pow (by omega), he] at this
    simpa using congrArg Complex.re this
  rcases (abs_eq zero_le_one).1 hu₀ with hz | hz
  · refine Or.inl ⟨Circle.ext ?_, hz, (eq_of_zpow_eq_zpow hpq ?_ e1).symm⟩
    · rw [coe_exp_pi_div_two]
      rw [hθ, hz, Complex.ofReal_one] at he
      linear_combination 2 * he
    · rw [branchRoot_of_im_pos (by rw [he, hz]; simp)] at e2
      exact Circle.coe_injective (mul_right_cancel₀ hroot e2)
  · refine Or.inr ⟨Circle.ext ?_, hz, e1, ?_⟩
    · rw [coe_exp_neg_pi_div_two]
      rw [hθ, hz, Complex.ofReal_neg, Complex.ofReal_one] at he
      linear_combination 2 * he
    · rw [branchRoot_of_im_neg (by rw [he, hz]; simp; norm_num), ← mul_assoc,
        ← Circle.coe_mul] at e2
      rw [mul_comm]
      exact Circle.coe_injective (mul_right_cancel₀ hroot e2)

variable {X : Type} [TopologicalSpace X] {τ : SolidTorus → X} {f : Circle × ℂ → X}
  (hf : IsOpenEmbedding f) (hfτ : ∀ x : SolidTorus, τ x = f (x.1, x.2))
  (hq : 2 ≤ q) (hpq : IsCoprime p (q : ℤ))

/-- The boundary torus of the cable is the torus about the pattern. -/
theorem boundaryTorus_eq_fromSpace (x : Torus) :
    (isTube_cableTube (one_le_two.trans hq) hf hfτ hpq).isTubeFamily.boundaryTorus () x =
      fromSpace hf hfτ (one_le_two.trans hq) hpq (innerTorus (one_le_two.trans hq) x) :=
  Subtype.ext ((cableTube_apply (one_le_two.trans hq) hfτ _).trans
    (by simp [fromSpace, innerTorus, collarPoint, SolidTorus.boundaryMap]))

/-- The boundary torus of the cable is embedded. -/
theorem isEmbedding_boundaryTorus_cableTube :
    IsEmbedding
      ((isTube_cableTube (one_le_two.trans hq) hf hfτ hpq).isTubeFamily.boundaryTorus ()) :=
  ((isTube_cableTube (one_le_two.trans hq) hf hfτ hpq).isEmbedding.comp
    (SolidTorus.continuous_boundaryMap.isClosedEmbedding
      SolidTorus.boundaryMap_injective).isEmbedding).codRestrict _ _

/-- The middle annulus is the annulus of the cable space. -/
theorem annulusMap_eq_fromSpace (z : Circle × Icc (-1 : ℝ) 1) :
    annulusMap hf hfτ hq hpq z =
      fromSpace hf hfτ (one_le_two.trans hq) hpq (spaceAnnulus hq z) :=
  rfl

/-- The two sides of the middle annulus: `false` is the side of the centre of the orbit space. -/
def annulusHalf (τ : SolidTorus → X) (p : ℤ) (f : Circle × ℂ → X) (hq : 2 ≤ q) (s : Bool) :
    Set (knotExterior (cableTube τ p q (one_le_two.trans hq))) :=
  Subtype.val ⁻¹' bif s then knotExterior τ ∪
      f '' {y | y ∈ space p q ∧ π / 2 ≤ bandLevel (orbitCoord p q y)}
    else f '' {y | y ∈ space p q ∧ bandLevel (orbitCoord p q y) ≤ π / 2}

include hf hfτ in
/-- In the open solid torus the sides are cut by the level `π / 2`. -/
theorem fromSpace_mem_annulusHalf_iff {y : space p q} (hy : ‖y.1.2‖ < 1) (s : Bool) :
    fromSpace hf hfτ (one_le_two.trans hq) hpq y ∈ annulusHalf τ p f hq s ↔
      0 ≤ SeamPaths.sideSign s * (bandLevel (orbitCoord p q y.1) - π / 2) := by
  have hmem : ∀ {P : Circle × ℂ → Prop},
      f y.1 ∈ f '' {z | z ∈ space p q ∧ P z} ↔ P y.1 := fun {P} =>
    (hf.injective.mem_set_image).trans ⟨And.right, fun h => ⟨y.2, h⟩⟩
  cases s <;> simp only [annulusHalf, mem_preimage, SeamPaths.sideSign, cond_false, cond_true]
  · show f y.1 ∈ _ ↔ _
    rw [hmem]
    constructor <;> intro <;> linarith
  · show f y.1 ∈ _ ↔ _
    rw [mem_union, hmem, mem_knotExterior_iff hf hfτ, one_mul, sub_nonneg]
    exact ⟨fun h => h.resolve_left (not_le.2 hy), Or.inr⟩

/-- The sides on the boundary torus of the cable are the two halves of the line angle. -/
theorem boundaryTorus_mem_annulusHalf_iff (s : Bool) (x : Torus) :
    (isTube_cableTube (one_le_two.trans hq) hf hfτ hpq).isTubeFamily.boundaryTorus () x ∈
        annulusHalf τ p f hq s ↔
      0 ≤ SeamPaths.sideSign s * (lineAngle (p * q) x : ℂ).re := by
  have hq1 : 1 ≤ q := one_le_two.trans hq
  rw [boundaryTorus_eq_fromSpace hf hfτ hq hpq, fromSpace_mem_annulusHalf_iff hf hfτ hq hpq
    (y := innerTorus hq1 x) (collarPoint_mem hq1 _).2.1]
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = lineAngle (p * q) x := ⟨_, rfl⟩
  have horb : orbitCoord p q (innerTorus (p := p) hq1 x).1 = 1 + (θ : ℂ) / 2 := by
    show orbitCoord p q (collarPoint (p := p) (q := q) (x, _)) = _
    rw [orbitCoord_collarPoint hq1, collarRadius, hθ]
    norm_num [show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]]
    ring
  have hlev : bandLevel (1 + (θ : ℂ) / 2) = arccos (-(θ : ℂ).re) := by
    rw [bandLevel, sub_add_cancel_left, norm_neg, norm_div, Circle.norm_coe, Complex.norm_ofNat,
      max_eq_left
        ((mul_nonpos_of_nonneg_of_nonpos pi_pos.le (by norm_num)).trans (arccos_nonneg _))]
    congr 1
    simp
  have h1 : arccos (-(θ : ℂ).re) ≤ π / 2 ↔ (θ : ℂ).re ≤ 0 := by
    rw [arccos_le_pi_div_two, neg_nonneg]
  have h2 : π / 2 ≤ arccos (-(θ : ℂ).re) ↔ 0 ≤ (θ : ℂ).re := by
    rw [← neg_nonpos, ← neg_neg (θ : ℂ).re, arccos_neg, neg_neg]
    constructor
    · intro h
      have := arccos_le_pi_div_two.1 (show arccos (θ : ℂ).re ≤ π / 2 by linarith)
      linarith
    · intro h
      have := arccos_le_pi_div_two.2 (show 0 ≤ (θ : ℂ).re by linarith)
      linarith
  rw [horb, hlev]
  rw [hθ] at h1 h2 ⊢
  cases s <;> simp only [SeamPaths.sideSign, cond_false, cond_true, one_mul, neg_mul, neg_nonneg,
    sub_nonneg, sub_nonpos]
  exacts [h1, h2]

variable [T2Space X] [CompactSpace X] (hτ : IsTube τ)

include hf in
omit hpq [CompactSpace X] in
/-- The sides are closed. -/
theorem isClosed_annulusHalf (hτ : IsTube τ) (s : Bool) :
    IsClosed (annulusHalf τ p f hq s) := by
  have hl : ContinuousOn (fun y => bandLevel (orbitCoord p q y)) (space p q) :=
    continuousOn_bandLevel.comp (continuous_orbitCoord p q).continuousOn
      fun y hy => orbitCoord_ne_one p q ⟨y, hy⟩
  have hsc : IsCompact (space p q) := isCompact_iff_compactSpace.2 inferInstance
  refine IsClosed.preimage continuous_subtype_val ?_
  cases s
  · exact ((hsc.of_isClosed_subset
      (hl.preimage_isClosed_of_isClosed (isClosed_space p q) isClosed_Iic) inter_subset_left).image
      hf.continuous).isClosed
  · exact hτ.isClosed_knotExterior.union ((hsc.of_isClosed_subset
      (hl.preimage_isClosed_of_isClosed (isClosed_space p q) isClosed_Ici) inter_subset_left).image
      hf.continuous).isClosed

omit [T2Space X] [CompactSpace X] in
include hf hfτ hpq in
/-- The sides cover the exterior. -/
theorem annulusHalf_union :
    annulusHalf τ p f hq true ∪ annulusHalf τ p f hq false = univ := by
  refine eq_univ_of_forall fun z => ?_
  rcases (mem_knotExterior_cableTube_iff _ hf hfτ hpq).1 z.2 with h | ⟨y, hy, e⟩
  · exact Or.inl (Or.inl h)
  · rcases le_total (π / 2) (bandLevel (orbitCoord p q y)) with h | h
    exacts [Or.inl (Or.inr ⟨y, ⟨hy, h⟩, e⟩), Or.inr ⟨y, ⟨hy, h⟩, e⟩]

omit [T2Space X] [CompactSpace X] in
/-- The product neighbourhood lies on the sides by the sign of the time. -/
theorem annulusWidth_mem_annulusHalf_iff (s : Bool)
    (w : (Circle × Icc (-1 : ℝ) 1) × Ioo (-1 : ℝ) 1) :
    annulusWidth hf hfτ hq hpq w ∈ annulusHalf τ p f hq s ↔
      0 ≤ SeamPaths.sideSign s * (w.2 : ℝ) := by
  obtain ⟨⟨hy, -⟩, hys⟩ := annulusPoint_mem (p := p) hq w
  rw [show annulusWidth hf hfτ hq hpq w = fromSpace hf hfτ (one_le_two.trans hq) hpq ⟨_, hys⟩
    from rfl, fromSpace_mem_annulusHalf_iff hf hfτ hq hpq (y := ⟨_, hys⟩) hy]
  rw [bandLevel_annulusPoint (one_le_two.trans hq), bandTime,
    show (1 + (w.2 : ℝ)) * π / 2 - π / 2 = π / 2 * w.2 by ring, ← mul_assoc,
    mul_comm (SeamPaths.sideSign s), mul_assoc]
  exact mul_nonneg_iff_of_pos_left (by positivity)

omit [T2Space X] [CompactSpace X] in
/-- The sides meet in the middle annulus. -/
theorem annulusHalf_inter :
    annulusHalf τ p f hq true ∩ annulusHalf τ p f hq false =
      range (annulusMap hf hfτ hq hpq) := by
  refine Subset.antisymm ?_ (range_subset_iff.2 fun z =>
    ⟨(annulusWidth_mem_annulusHalf_iff hf hfτ hq hpq true _).2 (by simp [SeamPaths.sideSign]),
      (annulusWidth_mem_annulusHalf_iff hf hfτ hq hpq false _).2 (by simp [SeamPaths.sideSign])⟩)
  rintro z ⟨hz1, y, ⟨hy, hle⟩, e⟩
  have hlt : bandLevel (orbitCoord p q y) < π := hle.trans_lt (by linarith [pi_pos])
  have hn := norm_lt_one_of_orbitCoord hq (norm_lt_of_bandLevel_lt hlt)
  have ez : fromSpace hf hfτ (one_le_two.trans hq) hpq ⟨y, hy⟩ = z := Subtype.ext e
  rw [← ez, fromSpace_mem_annulusHalf_iff hf hfτ hq hpq (y := ⟨y, hy⟩) hn] at hz1
  have heq : bandLevel (orbitCoord p q y) = π / 2 :=
    le_antisymm hle (by simpa [SeamPaths.sideSign] using hz1)
  obtain ⟨u₀, hu₀, t, ht, et⟩ := exists_bandPoint_eq
    (by rw [norm_sub_rev]; exact hy.2)
    (by rw [heq]; exact ⟨by linarith [pi_pos], by linarith [pi_pos]⟩)
  have ht0 : t = 0 := bandTime_injective (by
    rw [← bandLevel_bandPoint hu₀ ht, et, heq, bandTime_zero])
  subst ht0
  obtain ⟨u, hu⟩ := exists_fibrePoint_eq p q (one_le_two.trans hq) hpq (y := y) fun h0 =>
    Complex.zero_notMem_slitPlane (by
      simpa [et, h0] using neg_bandPoint_mem_slitPlane hu₀ ht)
  refine ⟨(u, ⟨u₀, hu₀⟩), ?_⟩
  rw [← ez]
  exact Subtype.ext (congrArg f (by rw [annulusPoint, et, hu]))

/-- The strip about the two circles in which the middle annulus meets the boundary torus. -/
def stripAngle (w : Bool × Ioo (-1 : ℝ) 1) : Circle :=
  Circle.exp ((bif w.1 then 1 else -1) * (π / 2 * (1 - (w.2 : ℝ))))

omit [T2Space X] [CompactSpace X] in
theorem re_stripAngle (w : Bool × Ioo (-1 : ℝ) 1) :
    (stripAngle w : ℂ).re = sin (π / 2 * (w.2 : ℝ)) := by
  obtain ⟨b, t⟩ := w
  rw [stripAngle, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  cases b
  · rw [cond_false, neg_one_mul, cos_neg, mul_sub, mul_one, cos_pi_div_two_sub]
  · rw [cond_true, one_mul, mul_sub, mul_one, cos_pi_div_two_sub]

omit [T2Space X] [CompactSpace X] in
theorem isOpenEmbedding_stripAngle : IsOpenEmbedding stripAngle := by
  let ε : Bool → ℝ := fun b => bif b then 1 else -1
  have hπ := pi_pos
  refine .of_continuous_injective_isOpenMap (by unfold stripAngle; fun_prop) ?_ ?_
  · rintro ⟨b, t⟩ ⟨b', t'⟩ h
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h
    simp only at hn
    have ht := t.2; have ht' := t'.2
    have hn0 : n = 0 := by
      have h1 : (n : ℝ) < 1 := by
        cases b <;> cases b' <;> simp at hn <;> nlinarith [ht.1, ht.2, ht'.1, ht'.2]
      have h2 : (-1 : ℝ) < n := by
        cases b <;> cases b' <;> simp at hn <;> nlinarith [ht.1, ht.2, ht'.1, ht'.2]
      have h1' : n < 1 := by exact_mod_cast h1
      have h2' : -1 < n := by exact_mod_cast h2
      omega
    subst hn0
    cases b <;> cases b' <;> simp at hn ⊢
    · exact Subtype.ext (by linarith)
    · nlinarith [ht.2, ht'.2]
    · nlinarith [ht.2, ht'.2]
    · exact Subtype.ext (by linarith)
  · intro U hU
    have hU' : U = ⋃ b : Bool, Prod.mk b '' (Prod.mk b ⁻¹' U) := by
      ext ⟨b, t⟩; simp
    rw [hU', image_iUnion]
    refine isOpen_iUnion fun b => ?_
    rw [← image_comp]
    have hopen : IsOpenMap fun t : Ioo (-1 : ℝ) 1 => ε b * (π / 2 * (1 - (t : ℝ))) := by
      have hne : ε b * (π / 2) ≠ 0 := by cases b <;> simp [ε, hπ.ne']
      have : IsOpenMap ((Homeomorph.mulLeft₀ _ hne) ∘ (Homeomorph.subLeft (1 : ℝ))) :=
        (Homeomorph.mulLeft₀ _ hne).isOpenMap.comp (Homeomorph.subLeft (1 : ℝ)).isOpenMap
      simpa [Function.comp_def, mul_assoc] using
        this.comp isOpen_Ioo.isOpenEmbedding_subtypeVal.isOpenMap
    exact (isLocalHomeomorph_circleExp.isOpenMap.comp hopen) _
      (hU.preimage (Continuous.prodMk_right b))

variable (ψ : C(knotExterior τ, Circle))
  (hψ : ∀ t : Torus, ψ (hτ.isTubeFamily.boundaryTorus () t) = t.2)

include hψ in
/-- An arc of the boundary torus of the cable between the two circles of the middle annulus is not
homotopic, relative to its ends, into the annulus. -/
theorem not_homotopic_annulusMap (hp : 2 ≤ p.natAbs) {x y : Torus} (α : Path x y) {s : Bool}
    (hα : ∀ t, 0 ≤ SeamPaths.sideSign s * (lineAngle (p * q) (α t) : ℂ).re)
    (hx : lineAngle (p * q) x = Circle.exp (π / 2))
    (hy : lineAngle (p * q) y = Circle.exp (-(π / 2)))
    {a b : Circle × Icc (-1 : ℝ) 1} (β : Path a b)
    (ha : (isTube_cableTube (one_le_two.trans hq) hf hfτ hpq).isTubeFamily.boundaryTorus () x =
      annulusMap hf hfτ hq hpq a)
    (hb : (isTube_cableTube (one_le_two.trans hq) hf hfτ hpq).isTubeFamily.boundaryTorus () y =
      annulusMap hf hfτ hq hpq b) :
    ¬ (α.map (isTube_cableTube (one_le_two.trans hq) hf hfτ hpq).continuous_boundaryTorus).Homotopic
      ((β.map (isEmbedding_annulusMap hf hfτ hq hpq).continuous).cast ha hb) := by
  intro hom
  have hq1 : 1 ≤ q := one_le_two.trans hq
  obtain ⟨Φ, hΦC, hΦT⟩ := exists_levelExtension hq1 hτ hf hfτ hpq ψ hψ
  obtain ⟨G, hG, hG1, hG2⟩ := exists_annulusAngle (p := p) hq
  have hinj := (isEmbedding_fromSpace hf hfτ hq1 hpq).injective
  rw [boundaryTorus_eq_fromSpace hf hfτ hq hpq, annulusMap_eq_fromSpace] at ha hb
  have hπI : Circle.exp (π / 2) ≠ Circle.exp (-(π / 2)) := fun h => by
    have := congrArg (fun z : Circle => (z : ℂ).im) h
    simp only [coe_exp_pi_div_two, coe_exp_neg_pi_div_two] at this
    norm_num at this
  obtain ⟨-, hau₀, hax⟩ := (eq_or_eq_of_innerTorus_eq hq hpq (hinj ha)).resolve_right
    fun h => hπI (hx.symm.trans h.1)
  obtain ⟨-, hbu₀, hbq, hbp⟩ := (eq_or_eq_of_innerTorus_eq hq hpq (hinj hb)).resolve_left
    fun h => hπI (h.1.symm.trans hy)
  obtain ⟨A, hA⟩ := exists_lift_path (α.map (continuous_fst : Continuous (Prod.fst : Torus → _)))
  obtain ⟨B, hB⟩ := exists_lift_path
    (β.map (continuous_fst : Continuous (Prod.fst : Circle × Icc (-1 : ℝ) 1 → _)))
  have hℓ : Continuous fun t => halfAngle s (lineAngle (p * q) (α t)) :=
    continuous_halfAngle_comp ((lineAngle _).continuous.comp α.continuous) hα
  have hw := winding_eq_of_homotopic Φ hom
    (L := ⟨fun t => ((p * q : ℤ) : ℝ) * A t + halfAngle s (lineAngle (p * q) (α t)),
      (continuous_const.mul A.continuous).add hℓ⟩)
    (L' := ⟨fun t => ((p * q : ℤ) : ℝ) * B t + G (β t).2, by fun_prop⟩)
    (fun t => by
      show Circle.exp (((p * q : ℤ) : ℝ) * A t + halfAngle s (lineAngle (p * q) (α t))) =
        Φ ((isTube_cableTube (one_le_two.trans hq) hf hfτ hpq).isTubeFamily.boundaryTorus () (α t))
      rw [hΦT]
      exact exp_lineLift _ s _ (hA t))
    (fun t => by
      show Circle.exp (((p * q : ℤ) : ℝ) * B t + G (β t).2) = Φ (annulusMap hf hfτ hq hpq (β t))
      rw [annulusMap_eq_fromSpace, hΦC]
      exact exp_annulusLift hq hG _ (hB t))
  have ha2 : a.2 = ⟨1, by norm_num⟩ := Subtype.ext hau₀
  have hb2 : b.2 = ⟨-1, by norm_num⟩ := Subtype.ext hbu₀
  simp only [ContinuousMap.coe_mk, Path.source, Path.target, hx, hy, halfAngle_upper,
    halfAngle_lower, ha2, hb2, hG1, hG2] at hw
  obtain ⟨D, hD⟩ : ∃ D, D = A 1 - A 0 - (B 1 - B 0) := ⟨_, rfl⟩
  have hexp : Circle.exp D = y.1 * b.1⁻¹ := by
    rw [hD, Circle.exp_sub, Circle.exp_sub, Circle.exp_sub, hA, hA, hB, hB]
    simp [hax, div_eq_mul_inv]
  have hexpq : Circle.exp ((q : ℤ) * D) = 1 := by
    rw [Circle.exp_intCast_mul, hexp, mul_zpow, inv_zpow, hbq, mul_inv_cancel]
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 hexpq
  push_cast at hw hm
  cases s
  · simp only [cond_false] at hw
    have hD0 : (p : ℝ) * q * D = 0 := by rw [hD]; linear_combination hw
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
    have hD' : D = 0 := (mul_eq_zero.1 hD0).resolve_left (mul_ne_zero hp0 (by positivity))
    rw [hD', Circle.exp_zero, eq_comm, mul_inv_eq_one] at hexp
    rw [hexp, eq_comm, mul_eq_right] at hbp
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 hbp
    have hnq : (n : ℝ) * q = 1 := by
      field_simp at hn
      nlinarith [hn, pi_pos]
    have : n * (q : ℤ) = 1 := by exact_mod_cast hnq
    have := Int.eq_one_of_mul_eq_one_left (by omega) this
    omega
  · simp only [cond_true] at hw
    have h2 : (p : ℝ) * m * (2 * π) = 1 * (2 * π) := by
      rw [mul_assoc, ← hm, hD]
      linear_combination hw
    have h3 : p * m = 1 := by exact_mod_cast mul_right_cancel₀ (by positivity) h2
    have := Int.natAbs_mul p m
    rw [h3, Int.natAbs_one] at this
    have := Nat.eq_one_of_mul_eq_one_right this.symm
    omega

omit hτ hψ in
/-- A path of the boundary torus in one half of the line angle with ends on one line is homotopic
to a path in that line. -/
theorem exists_path_line {x y : Torus} (α : Path x y) {s : Bool}
    (hα : ∀ t, 0 ≤ SeamPaths.sideSign s * (lineAngle (p * q) (α t) : ℂ).re)
    (hxy : lineAngle (p * q) x = lineAngle (p * q) y) :
    ∃ η : Path x y, (∀ t, lineAngle (p * q) (η t) = lineAngle (p * q) x) ∧ α.Homotopic η := by
  let P : Path (x.1, halfAngle s (lineAngle (p * q) x)) (y.1, halfAngle s (lineAngle (p * q) y)) :=
    { toFun := fun t => ((α t).1, halfAngle s (lineAngle (p * q) (α t)))
      continuous_toFun := α.continuous.fst.prodMk
        (continuous_halfAngle_comp ((lineAngle _).continuous.comp α.continuous) hα)
      source' := by simp
      target' := by simp }
  let c : C(Circle × ℝ, Torus) :=
    ⟨fun v => lineHomeo (p * q) (v.1, Circle.exp v.2),
      (lineHomeo (p * q)).continuous.comp (by fun_prop)⟩
  have hc : ∀ v : Torus, c (v.1, halfAngle s (lineAngle (p * q) v)) = v := fun v => by
    simp only [c, ContinuousMap.coe_mk, exp_halfAngle]
    exact (lineHomeo (p * q)).apply_symm_apply v
  let Q₁ : Path x.1 y.1 := α.map continuous_fst
  let Q₂ : Path (halfAngle s (lineAngle (p * q) x)) (halfAngle s (lineAngle (p * q) y)) :=
    (Path.refl _).cast rfl (by rw [hxy])
  obtain ⟨K⟩ : (P.map continuous_snd).Homotopic Q₂ := SimplyConnectedSpace.paths_homotopic _ _
  have hP : P.Homotopic (Q₁.prod Q₂) :=
    ⟨(Path.Homotopic.prodHomotopy (Path.Homotopy.refl Q₁) K).cast
      (Path.ext (funext fun _ => rfl)).symm rfl⟩
  refine ⟨((Q₁.prod Q₂).map c.continuous).cast (hc x).symm (hc y).symm, fun t => ?_, ?_⟩
  · show lineAngle (p * q) (lineHomeo (p * q)
      ((α t).1, Circle.exp (halfAngle s (lineAngle (p * q) x)))) = _
    rw [exp_halfAngle]
    exact congrArg Prod.snd ((lineHomeo (p * q)).symm_apply_apply
      ((α t).1, lineAngle (p * q) x))
  · convert (hP.map c).pathCast (hc x).symm (hc y).symm using 1
    ext t <;> simp [P, hc]


include hψ in
/-- A path of the boundary torus in one half that is homotopic into the middle annulus has both
ends on one circle, and so have the ends in the annulus. -/
theorem lineAngle_eq_of_homotopic (hp : 2 ≤ p.natAbs) {x y : Torus} (α : Path x y) {s : Bool}
    (hα : ∀ t, 0 ≤ SeamPaths.sideSign s * (lineAngle (p * q) (α t) : ℂ).re)
    {a b : Circle × Icc (-1 : ℝ) 1} (β : Path a b)
    (ha : (isTube_cableTube (one_le_two.trans hq) hf hfτ hpq).isTubeFamily.boundaryTorus () x =
      annulusMap hf hfτ hq hpq a)
    (hb : (isTube_cableTube (one_le_two.trans hq) hf hfτ hpq).isTubeFamily.boundaryTorus () y =
      annulusMap hf hfτ hq hpq b)
    (hom : (α.map
        (isTube_cableTube (one_le_two.trans hq) hf hfτ hpq).continuous_boundaryTorus).Homotopic
      ((β.map (isEmbedding_annulusMap hf hfτ hq hpq).continuous).cast ha hb)) :
    lineAngle (p * q) x = lineAngle (p * q) y ∧ a.2 = b.2 := by
  have hinj := (isEmbedding_fromSpace hf hfτ (one_le_two.trans hq) hpq).injective
  have ha' := hinj ((boundaryTorus_eq_fromSpace hf hfτ hq hpq x).symm.trans
    (ha.trans (annulusMap_eq_fromSpace hf hfτ hq hpq a)))
  have hb' := hinj ((boundaryTorus_eq_fromSpace hf hfτ hq hpq y).symm.trans
    (hb.trans (annulusMap_eq_fromSpace hf hfτ hq hpq b)))
  rcases eq_or_eq_of_innerTorus_eq hq hpq ha' with ⟨hx, hxs, -⟩ | ⟨hx, hxs, -⟩ <;>
    rcases eq_or_eq_of_innerTorus_eq hq hpq hb' with ⟨hy, hys, -⟩ | ⟨hy, hys, -⟩
  · exact ⟨hx.trans hy.symm, Subtype.ext (hxs.trans hys.symm)⟩
  · exact absurd hom (not_homotopic_annulusMap hf hfτ hq hpq hτ ψ hψ hp α hα hx hy β ha hb)
  · refine absurd ?_ (not_homotopic_annulusMap hf hfτ hq hpq hτ ψ hψ hp α.symm
      (fun t => hα (unitInterval.symm t)) hy hx β.symm hb ha)
    exact ⟨hom.some.symm₂.cast (Path.ext rfl) (Path.ext rfl)⟩
  · exact ⟨hx.trans hy.symm, Subtype.ext (hxs.trans hys.symm)⟩

omit [T2Space X] [CompactSpace X] in
/-- A point of the torus lies on the middle annulus when its line angle is imaginary. -/
theorem boundaryTorus_mem_range_annulusMap_iff (x : Torus) :
    (isTube_cableTube (one_le_two.trans hq) hf hfτ hpq).isTubeFamily.boundaryTorus () x ∈
        range (annulusMap hf hfτ hq hpq) ↔ (lineAngle (p * q) x : ℂ).re = 0 := by
  rw [← annulusHalf_inter hf hfτ hq hpq, mem_inter_iff,
    boundaryTorus_mem_annulusHalf_iff hf hfτ hq hpq,
    boundaryTorus_mem_annulusHalf_iff hf hfτ hq hpq]
  simp only [SeamPaths.sideSign, cond_true, cond_false, one_mul, neg_mul, neg_nonneg]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

end Canon.CableSurface

end
