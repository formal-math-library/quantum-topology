import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.PlatModel
import Canon.Other.Proofs.Lemmas.Skein.Torus.SpaceEmbedding
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.SpaceOrientation
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The upper handlebody of a plat in coordinates

The open upper half space less the straightened circles is the product of the twice-punctured
disc with an interval: the disc is the half plane of radius and height about the `y`-axis, and the
interval is the angle.

## Main results

* `Canon.PlatModel.injOn_handlebodyMap`, `Canon.PlatModel.image_handlebodyMap`
* `Canon.PlatModel.preservesOrientation_fderiv_handlebodyMap`
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set
open Canon.Skein (twicePuncturedDisc)
open Canon.Skein.TwicePuncturedDisc (discRegion isOpen_discRegion spaceOrientation)

namespace Canon.PlatModel

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The radial stretch of the disc of radius `4` onto the plane that moves radius `2` to `1`. -/
def discStretch (p : ℝ × ℝ) : ℝ × ℝ :=
  (√3 / √(16 - (p.1 ^ 2 + p.2 ^ 2)) * p.1, √3 / √(16 - (p.1 ^ 2 + p.2 ^ 2)) * p.2)

/-- The radial shrinking of the plane to the disc of radius `4`, inverse to `discStretch`. -/
def discShrink (u : ℝ × ℝ) : ℝ × ℝ :=
  (4 / √(3 + (u.1 ^ 2 + u.2 ^ 2)) * u.1, 4 / √(3 + (u.1 ^ 2 + u.2 ^ 2)) * u.2)

lemma discShrink_discStretch {p : ℝ × ℝ} (hp : p.1 ^ 2 + p.2 ^ 2 < 16) :
    discShrink (discStretch p) = p := by
  have hpos : 0 < 16 - (p.1 ^ 2 + p.2 ^ 2) := by linarith
  set w := 16 - (p.1 ^ 2 + p.2 ^ 2) with hw
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have hsum : 3 + ((√3 / √w * p.1) ^ 2 + (√3 / √w * p.2) ^ 2) = 48 / w := by
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt hpos.le]
    field_simp
    linarith
  have key : 4 / √(48 / w) * (√3 / √w) = 1 := by
    rw [Real.sqrt_div (by norm_num) w, show (48 : ℝ) = 4 ^ 2 * 3 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have := Real.sqrt_pos.2 hpos
    field_simp
  simp only [discShrink, discStretch, ← hw, hsum, ← mul_assoc, key, one_mul]

lemma discStretch_discShrink (u : ℝ × ℝ) :
    discStretch (discShrink u) = u ∧
      (discShrink u).1 ^ 2 + (discShrink u).2 ^ 2 < 16 := by
  have hpos : 0 < 3 + (u.1 ^ 2 + u.2 ^ 2) := by positivity
  set w := 3 + (u.1 ^ 2 + u.2 ^ 2) with hw
  have hsum : (4 / √w * u.1) ^ 2 + (4 / √w * u.2) ^ 2 = 16 - 48 / w := by
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hpos.le]
    field_simp
    rw [hw]; ring
  refine ⟨?_, ?_⟩
  · have key : √3 / √(48 / w) * (4 / √w) = 1 := by
      rw [Real.sqrt_div (by norm_num) w, show (48 : ℝ) = 4 ^ 2 * 3 by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      have := Real.sqrt_pos.2 hpos
      have := Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num)
      field_simp
    simp only [discStretch, discShrink, ← hw, hsum, sub_sub_cancel, ← mul_assoc, key, one_mul]
  · simp only [discShrink, ← hw, hsum]
    have : 0 < 48 / w := by positivity
    linarith

lemma contDiffOn_discStretch :
    ContDiffOn ℝ ∞ discStretch {p | p.1 ^ 2 + p.2 ^ 2 < 16} := by
  have h : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => √3 / √(16 - (p.1 ^ 2 + p.2 ^ 2)))
      {p | p.1 ^ 2 + p.2 ^ 2 < 16} := by
    refine contDiffOn_const.div ((ContDiff.contDiffOn (by fun_prop)).sqrt fun p hp => ?_)
      fun p hp => ?_
    · exact (sub_pos.2 hp).ne'
    · exact (Real.sqrt_pos.2 (sub_pos.2 hp)).ne'
  exact (h.mul (ContDiff.contDiffOn (by fun_prop))).prodMk
    (h.mul (ContDiff.contDiffOn (by fun_prop)))

/-- The point at height `a`, distance `exp b` from the `y`-axis and angle `π (1 - t)` about it. -/
def halfSpacePoint (x : (ℝ × ℝ) × ℝ) : E :=
  !₂[-(exp x.1.2 * cos (π * x.2)), x.1.1, exp x.1.2 * sin (π * x.2)]

/-- The coordinates of the upper handlebody in the thickened disc: straightened cylindrical
coordinates about the `y`-axis after the radial stretch. -/
def handlebodyMap (x : (ℝ × ℝ) × ℝ) : E :=
  straighten (halfSpacePoint (discStretch x.1, x.2))

lemma contDiff_halfSpacePoint : ContDiff ℝ ∞ halfSpacePoint :=
  contDiff_euclidean.2 fun i => by fin_cases i <;> simp [halfSpacePoint] <;> fun_prop

lemma halfSpacePoint_sq (x : (ℝ × ℝ) × ℝ) :
    halfSpacePoint x 0 ^ 2 + halfSpacePoint x 2 ^ 2 = exp x.1.2 ^ 2 := by
  simp [halfSpacePoint]
  linear_combination (exp x.1.2 ^ 2) * Real.sin_sq_add_cos_sq (π * x.2)

lemma halfSpacePoint_pos {x : (ℝ × ℝ) × ℝ} (hx : x.2 ∈ Ioo (0 : ℝ) 1) :
    0 < halfSpacePoint x 2 := by
  have : 0 < sin (π * x.2) := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hx.1)
    (by nlinarith [pi_pos, hx.2])
  simpa [halfSpacePoint] using mul_pos (exp_pos _) this

lemma injOn_halfSpacePoint :
    InjOn halfSpacePoint {x | x.2 ∈ Ioo (0 : ℝ) 1} := by
  intro x hx y hy h
  have h0 := congrArg (fun v : E => v 0) h
  have h1 := congrArg (fun v : E => v 1) h
  simp [halfSpacePoint] at h0 h1
  have hr : exp x.1.2 = exp y.1.2 :=
    (sq_eq_sq₀ (exp_pos _).le (exp_pos _).le).1 (by rw [← halfSpacePoint_sq, ← halfSpacePoint_sq, h])
  have hc : cos (π * x.2) = cos (π * y.2) := mul_left_cancel₀ (exp_pos y.1.2).ne' (by rw [← h0, hr])
  have hmem : ∀ z : (ℝ × ℝ) × ℝ, z.2 ∈ Ioo (0 : ℝ) 1 → π * z.2 ∈ Icc 0 π := fun z hz =>
    ⟨mul_nonneg pi_pos.le hz.1.le, mul_le_of_le_one_right pi_pos.le hz.2.le⟩
  have ht := injOn_cos (hmem x hx) (hmem y hy) hc
  exact Prod.ext (Prod.ext h1 (exp_injective hr)) (mul_left_cancel₀ pi_ne_zero ht)

lemma exists_halfSpacePoint_eq {q : E} (hq : 0 < q 2) :
    ∃ x : (ℝ × ℝ) × ℝ, x.2 ∈ Ioo (0 : ℝ) 1 ∧ halfSpacePoint x = q := by
  set r := √(q 0 ^ 2 + q 2 ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hsq : r ^ 2 = q 0 ^ 2 + q 2 ^ 2 := Real.sq_sqrt (by positivity)
  have hlt : |q 0| < r := by
    refine abs_lt_of_sq_lt_sq ?_ hr0.le
    rw [hsq]; nlinarith [pow_pos hq 2]
  obtain ⟨hl, hu⟩ := abs_lt.1 hlt
  set a := arccos (-(q 0) / r) with ha
  have hm1 : -1 < -(q 0) / r := (lt_div_iff₀ hr0).2 (by linarith)
  have hm2 : -(q 0) / r < 1 := (div_lt_iff₀ hr0).2 (by linarith)
  have hc : cos a = -(q 0) / r := cos_arccos hm1.le hm2.le
  have hs : sin a = q 2 / r := by
    rw [ha, sin_arccos, show 1 - (-(q 0) / r) ^ 2 = (q 2 / r) ^ 2 by
      field_simp; linear_combination hsq]
    exact Real.sqrt_sq (div_pos hq hr0).le
  refine ⟨((q 1, log r), a / π), ⟨div_pos (arccos_pos.2 hm2) pi_pos,
    (div_lt_one pi_pos).2 (lt_of_le_of_ne (arccos_le_pi _) fun e => ?_)⟩, ?_⟩
  · linarith [arccos_eq_pi.1 e]
  · have hmul : π * (a / π) = a := by field_simp
    ext i
    fin_cases i <;> simp [halfSpacePoint, hmul, exp_log hr0, hc, hs] <;> field_simp

lemma halfSpacePoint_mem_cups (x : (ℝ × ℝ) × ℝ) :
    halfSpacePoint x ∈ cups ↔ x.1.1 ^ 2 = 1 ∧ x.1.2 = 0 := by
  rw [cups, mem_ofPred_eq, halfSpacePoint_sq, and_comm]
  refine and_congr (by simp [halfSpacePoint]) ?_
  rw [sq_eq_one_iff, or_iff_left (by linarith [exp_pos x.1.2]), exp_eq_one_iff]

lemma discStretch_eq_iff {p : ℝ × ℝ} (hp : p.1 ^ 2 + p.2 ^ 2 < 16) :
    (discStretch p).1 ^ 2 = 1 ∧ (discStretch p).2 = 0 ↔ p = (2, 0) ∨ p = (-2, 0) := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [← discShrink_discStretch hp]
    have h4 : √(3 + ((1 : ℝ) + 0)) = 2 := by
      rw [show (3 : ℝ) + (1 + 0) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rcases sq_eq_one_iff.1 h1 with e | e
    · exact .inl (by simp [discShrink, e, h2, show (3 : ℝ) + 1 = 2 ^ 2 by norm_num]; norm_num)
    · exact .inr (by simp [discShrink, e, h2, show (3 : ℝ) + 1 = 2 ^ 2 by norm_num]; norm_num)
  · rintro (rfl | rfl) <;>
    · simp [discStretch, mul_pow, div_pow]
      norm_num

/-- The coordinates cover exactly the points above the plane off the straightened circles. -/
theorem image_handlebodyMap :
    handlebodyMap '' discRegion = {q : E | 0 < q 2 ∧ q ∉ straighten '' cups} := by
  ext q
  constructor
  · rintro ⟨x, ⟨hx, ht⟩, rfl⟩
    obtain ⟨hlt, h2, h2'⟩ := Skein.mem_twicePuncturedDisc.1 hx
    refine ⟨halfSpacePoint_pos (x := (discStretch x.1, x.2)) ht, ?_⟩
    rintro ⟨a, ha, he⟩
    obtain rfl : a = halfSpacePoint (discStretch x.1, x.2) := straighten.injective he
    exact ((discStretch_eq_iff hlt).1 ((halfSpacePoint_mem_cups _).1 ha)).elim h2 h2'
  · rintro ⟨hq, hq'⟩
    obtain ⟨a, rfl⟩ : ∃ a, straighten a = q := straighten.surjective q
    obtain ⟨x, ht, rfl⟩ := exists_halfSpacePoint_eq (q := a) hq
    obtain ⟨he, hlt⟩ := discStretch_discShrink x.1
    refine ⟨(discShrink x.1, x.2), ⟨Skein.mem_twicePuncturedDisc.2 ⟨hlt, ?_, ?_⟩, ht⟩, ?_⟩
    · exact fun e => hq' ⟨_, (halfSpacePoint_mem_cups x).2 (by
        rw [← he]; exact (discStretch_eq_iff hlt).2 (.inl e)), rfl⟩
    · exact fun e => hq' ⟨_, (halfSpacePoint_mem_cups x).2 (by
        rw [← he]; exact (discStretch_eq_iff hlt).2 (.inr e)), rfl⟩
    · simp [handlebodyMap, he]

lemma injOn_handlebodyMap : InjOn handlebodyMap discRegion := by
  rintro ⟨p, s⟩ ⟨hp, hs⟩ ⟨p', s'⟩ ⟨hp', hs'⟩ h
  have := injOn_halfSpacePoint (x₁ := (discStretch p, s)) hs (x₂ := (discStretch p', s')) hs'
    (straighten.injective h)
  obtain ⟨e, rfl⟩ := Prod.mk.injEq .. ▸ this
  exact Prod.ext (by rw [← discShrink_discStretch (Skein.mem_twicePuncturedDisc.1 hp).1, e,
    discShrink_discStretch (Skein.mem_twicePuncturedDisc.1 hp').1]) rfl

lemma contDiffOn_handlebodyMap : ContDiffOn ℝ ∞ handlebodyMap discRegion :=
  straighten.contDiff.comp_contDiffOn (contDiff_halfSpacePoint.comp_contDiffOn
    ((contDiffOn_discStretch.comp contDiffOn_fst fun _ hx =>
      (Skein.mem_twicePuncturedDisc.1 hx.1).1).prodMk contDiffOn_snd))

/-- The differential of the straightening only shears the stretched coordinate. -/
lemma fderiv_straighten_apply (q v : E) :
    fderiv ℝ straighten q v =
      !₂[verticalStretch (q 2) * v 0 + deriv verticalStretch (q 2) * q 0 * v 2, v 1, v 2] := by
  have hc : ∀ j : Fin 3, HasFDerivAt (fun u : E => u j) (EuclideanSpace.proj (𝕜 := ℝ) j) q :=
    fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  have hl := (contDiff_verticalStretch.differentiable (by simp) (q 2)).hasDerivAt.comp_hasFDerivAt
    q (hc 2)
  have h0 := hl.fun_mul (hc 0)
  have hd := straighten.contDiff.differentiable (by simp) q
  ext i
  have hi : (fderiv ℝ straighten q v) i = fderiv ℝ (fun u => straighten u i) q v :=
    (DFunLike.congr_fun (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp q
      hd.hasFDerivAt).fderiv) v).symm
  rw [hi]
  fin_cases i
  · show fderiv ℝ (fun u : E => verticalStretch (u 2) * u 0) q v = _
    rw [HasFDerivAt.fderiv (f := fun u : E => verticalStretch (u 2) * u 0) h0]
    simp
    ring
  · exact (DFunLike.congr_fun (hc 1).fderiv v).trans (by simp)
  · exact (DFunLike.congr_fun (hc 2).fderiv v).trans (by simp)

/-- The differential of the cylindrical coordinates. -/
lemma fderiv_halfSpacePoint_apply (x v : (ℝ × ℝ) × ℝ) :
    fderiv ℝ halfSpacePoint x v = !₂[-(exp x.1.2 * cos (π * x.2)) * v.1.2 +
        π * (exp x.1.2 * sin (π * x.2)) * v.2, v.1.1,
      exp x.1.2 * sin (π * x.2) * v.1.2 + π * (exp x.1.2 * cos (π * x.2)) * v.2] := by
  let π₁₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  have h11 : HasFDerivAt (fun y : (ℝ × ℝ) × ℝ => y.1.1) π₁₁ x := π₁₁.hasFDerivAt
  let π₁₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  have h12 : HasFDerivAt (fun y : (ℝ × ℝ) × ℝ => y.1.2) π₁₂ x := π₁₂.hasFDerivAt
  have h2 : HasFDerivAt (fun y : (ℝ × ℝ) × ℝ => y.2) (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) x :=
    hasFDerivAt_snd
  have hd := contDiff_halfSpacePoint.differentiable (by simp) x
  ext i
  have hi : (fderiv ℝ halfSpacePoint x v) i = fderiv ℝ (fun u => halfSpacePoint u i) x v :=
    (DFunLike.congr_fun (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
      hd.hasFDerivAt).fderiv) v).symm
  rw [hi]
  fin_cases i
  · show fderiv ℝ (fun y : (ℝ × ℝ) × ℝ => -(exp y.1.2 * cos (π * y.2))) x v = _
    rw [((h12.exp.fun_mul ((h2.const_mul π).cos)).fun_neg).fderiv]
    simp [π₁₂]
    ring
  · show fderiv ℝ (fun y : (ℝ × ℝ) × ℝ => y.1.1) x v = _
    rw [h11.fderiv]
    simp [π₁₁]
  · show fderiv ℝ (fun y : (ℝ × ℝ) × ℝ => exp y.1.2 * sin (π * y.2)) x v = _
    rw [(h12.exp.fun_mul ((h2.const_mul π).sin)).fderiv]
    simp [π₁₂]
    ring

/-- The differential of the radial stretch. -/
lemma fderiv_discStretch_apply {p : ℝ × ℝ} (hp : p.1 ^ 2 + p.2 ^ 2 < 16) (v : ℝ × ℝ) :
    fderiv ℝ discStretch p v = (√3 / √(16 - (p.1 ^ 2 + p.2 ^ 2))) •
      (v + ((p.1 * v.1 + p.2 * v.2) / (16 - (p.1 ^ 2 + p.2 ^ 2))) • p) := by
  have hw : 0 < 16 - (p.1 ^ 2 + p.2 ^ 2) := sub_pos.2 hp
  have h1 : HasFDerivAt (fun u : ℝ × ℝ => u.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun u : ℝ × ℝ => u.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have hs : HasFDerivAt (fun u : ℝ × ℝ => √(16 - (u.1 ^ 2 + u.2 ^ 2))) _ p :=
    ((((h1.pow 2).fun_add (h2.pow 2)).const_sub 16).sqrt hw.ne')
  have hg : HasFDerivAt (fun u : ℝ × ℝ => √3 / √(16 - (u.1 ^ 2 + u.2 ^ 2))) _ p :=
    ((hasDerivAt_inv (Real.sqrt_pos.2 hw).ne').comp_hasFDerivAt p hs).const_mul √3
  have hF : HasFDerivAt discStretch _ p := (hg.fun_mul h1).prodMk (hg.fun_mul h2)
  rw [hF.fderiv]
  have hsq := Real.sq_sqrt hw.le
  have := (Real.sqrt_pos.2 hw).ne'
  ext <;> simp <;> field_simp <;> rw [hsq] <;> ring

/-- In the coordinates of the handlebody the orientations of space agree. -/
theorem preservesOrientation_fderiv_handlebodyMap {x : (ℝ × ℝ) × ℝ} (hx : x ∈ discRegion) :
    PreservesOrientation (fderiv ℝ handlebodyMap x).toLinearMap spaceOrientation
      (euclideanOrientation 3) := by
  have hp := (Skein.mem_twicePuncturedDisc.1 hx.1).1
  have hF : DifferentiableAt ℝ discStretch x.1 :=
    (contDiffOn_discStretch.contDiffAt ((isOpen_lt (by fun_prop) continuous_const).mem_nhds
      hp)).differentiableAt (by simp)
  have hA : HasFDerivAt (fun y : (ℝ × ℝ) × ℝ => (discStretch y.1, y.2))
      (((fderiv ℝ discStretch x.1).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)) x :=
    (hF.hasFDerivAt.comp x hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have hall : HasFDerivAt handlebodyMap _ x :=
    (straighten.contDiff.differentiable (by simp) _).hasFDerivAt.comp x
      ((contDiff_halfSpacePoint.differentiable (by simp) _).hasFDerivAt.comp x hA)
  refine Skein.Torus.preservesOrientation_of_det _ ?_
  simp only [ContinuousLinearMap.coe_coe, hall.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    fderiv_straighten_apply, fderiv_halfSpacePoint_apply, fderiv_discStretch_apply hp]
  have hw : 0 < 16 - (x.1.1 ^ 2 + x.1.2 ^ 2) := sub_pos.2 hp
  set g := √3 / √(16 - (x.1.1 ^ 2 + x.1.2 ^ 2))
  set y := ((discStretch x.1, x.2) : (ℝ × ℝ) × ℝ)
  set l := verticalStretch (halfSpacePoint y 2)
  refine lt_of_lt_of_eq (show 0 < l * π * exp y.1.2 ^ 2 * (g ^ 2 *
    (16 / (16 - (x.1.1 ^ 2 + x.1.2 ^ 2)))) from mul_pos (mul_pos (mul_pos (verticalStretch_pos _)
      pi_pos) (pow_pos (exp_pos _) 2)) (mul_pos (pow_pos (div_pos (Real.sqrt_pos.2 (by norm_num))
      (Real.sqrt_pos.2 hw)) 2) (div_pos (by norm_num) hw))) ?_
  rw [Matrix.det_fin_three]
  simp [g]
  field_simp
  linear_combination (16 * l * exp y.1.2 ^ 2 * (x.1.1 ^ 2 + x.1.2 ^ 2 - 16)) *
    Real.sin_sq_add_cos_sq (π * x.2)

end Canon.PlatModel

end
