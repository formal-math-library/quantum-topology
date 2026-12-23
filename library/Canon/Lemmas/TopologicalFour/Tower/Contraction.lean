/-
The symmetric contraction of a torus with caps on two curves meeting once.
-/
import Canon.Lemmas.TopologicalFour.Tower.ContractionSlab
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The symmetric contraction

A torus tube `φT` (torus point `(x, y)`, fibre `(s, t)`) and two cap tubes `φA` at `s > 0` and
`φB` at `s < 0` are given in a manifold, the first cap agreeing with the torus on a collar
through the half-angle tangent of `y`, the second through that of `x`.  The contraction is the
tube over the unit sphere which in each cap is two parallel copies, at fibre coordinates
`± (1 - r)` and `± (1 + r)`, and otherwise lies in the torus tube at heights at most `σ`.  Away
from what is left out of the domain of `φT` it is an immersion along the sphere.

## Main results

* `TopologicalFour.Contraction.contMDiffAt_tube`, `injective_mfderiv_tube`: an immersion.
* `TopologicalFour.Contraction.tube_cases`: where the core lies.
* `TopologicalFour.Contraction.tube_firstCap`, `tube_secondCap`, `tube_collar`: the exact parts.
* `TopologicalFour.Contraction.band_firstCap`, `band_secondCap`: it stays between the copies.
-/

open Real Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace TopologicalFour.Contraction

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {φT : (ℂ × ℂ) × (ℝ × ℝ) → M} {φA φB : ℂ × (ℝ × ℝ) → M}
  {UT : Set ((ℂ × ℂ) × (ℝ × ℝ))} {UA UB : Set (ℂ × (ℝ × ℝ))} {σ ε η : ℝ}

/-- The first cap agrees with the torus on the collar above it. -/
def AgreeFirst (σ : ℝ) (φT : (ℂ × ℂ) × (ℝ × ℝ) → M) (φA : ℂ × (ℝ × ℝ) → M) : Prop :=
  ∀ (v : ℂ) (t w : ℝ), 0 < 1 - 2 * Complex.normSq v → 1 - 2 * Complex.normSq v < σ →
    |(|t| - 1)| < σ → |w| < σ →
    φA (v, (t, w)) = φT ((v / (‖v‖ : ℂ), Complex.exp ((2 * arctan t : ℝ) * Complex.I)),
      (1 - 2 * Complex.normSq v, w))

/-- The second cap agrees with the torus on the collar below it. -/
def AgreeSecond (σ : ℝ) (φT : (ℂ × ℂ) × (ℝ × ℝ) → M) (φB : ℂ × (ℝ × ℝ) → M) : Prop :=
  ∀ (u : ℂ) (t w : ℝ), -σ < 2 * Complex.normSq u - 1 → 2 * Complex.normSq u - 1 < 0 →
    |(|t| - 1)| < σ → |w| < σ →
    φB (u, (t, w)) = φT ((Complex.exp ((2 * arctan t : ℝ) * Complex.I), u / (‖u‖ : ℂ)),
      (2 * Complex.normSq u - 1, w))

/-- The point of the torus with its fibre under a point of the model. -/
def slabPoint (ε η : ℝ) (p : (ℝ × ℝ × ℝ) × (ℝ × ℝ)) : (ℂ × ℂ) × (ℝ × ℝ) :=
  ((slabTube ε η (p.1, p.2.1)).1, ((slabTube ε η (p.1, p.2.1)).2, p.2.2))

/-- The point of the first cap under a point of the model. -/
def capPointA (p : (ℝ × ℝ × ℝ) × (ℝ × ℝ)) : ℂ × (ℝ × ℝ) :=
  (⟨(direction p.1).1, (direction p.1).2.2⟩, (side (direction p.1).2.1 * (1 - p.2.1), p.2.2))

/-- The point of the second cap under a point of the model. -/
def capPointB (p : (ℝ × ℝ × ℝ) × (ℝ × ℝ)) : ℂ × (ℝ × ℝ) :=
  (⟨(direction p.1).1, (direction p.1).2.1⟩, (side (direction p.1).2.2 * (1 + p.2.1), p.2.2))

/-- The tube of the contraction over the sphere, in normal coordinates `(r, t)`. -/
def tube (φT : (ℂ × ℂ) × (ℝ × ℝ) → M) (φA φB : ℂ × (ℝ × ℝ) → M) (ε η : ℝ)
    (p : (ℝ × ℝ × ℝ) × (ℝ × ℝ)) : M :=
  if 3 * ε < height ε (direction p.1) then φA (capPointA p)
  else if height ε (direction p.1) < -(3 * ε) then φB (capPointB p)
  else φT (slabPoint ε η p)

/-- Directions lie on the unit sphere. -/
theorem direction_mem {x : ℝ × ℝ × ℝ} (hx : x ≠ 0) : direction x ∈ unitSphere := by
  have h : 0 < x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 := by
    by_contra! h
    have h1 : x.1 = 0 := by nlinarith [sq_nonneg x.2.1, sq_nonneg x.2.2, sq_nonneg x.1]
    have h2 : x.2.1 = 0 := by nlinarith [sq_nonneg x.2.1, sq_nonneg x.2.2, sq_nonneg x.1]
    have h3 : x.2.2 = 0 := by nlinarith [sq_nonneg x.2.1, sq_nonneg x.2.2, sq_nonneg x.1]
    exact hx (Prod.ext h1 (Prod.ext h2 h3))
  show _ = _
  simp only [direction, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, inv_pow,
    sq_sqrt h.le, ← mul_add]
  exact inv_mul_cancel₀ h.ne'

/-- The origin is off the sphere. -/
theorem ne_zero_of_mem {x : ℝ × ℝ × ℝ} (hx : x ∈ unitSphere) : x ≠ 0 := fun e => by
  simp [unitSphere, e] at hx

omit [TopologicalSpace M] in
/-- Where the height is above `3 ε` the torus and the first cap give the same point. -/
theorem eq_slabPoint_of_gt (hε : 0 < ε) (hσ : 4 * ε ≤ σ) (hσ' : σ ≤ 1 / 2)
    (hη : IsCollarRadius ε η) (hA : AgreeFirst σ φT φA) {p : (ℝ × ℝ × ℝ) × (ℝ × ℝ)} (hp : p.1 ≠ 0)
    (h : 3 * ε < height ε (direction p.1)) (h' : height ε (direction p.1) < 4 * ε)
    (hr : |p.2.1| < σ) (hw : |p.2.2| < σ) : φA (capPointA p) = φT (slabPoint ε η p) := by
  have hy := direction_mem hp
  obtain ⟨hu, hv, -⟩ := model_of_height_gt hε (by linarith) hy (by linarith)
  have hN : height ε (direction p.1) =
      1 - 2 * Complex.normSq ⟨(direction p.1).1, (direction p.1).2.2⟩ := by
    have hs := (normSq_modelU_add_modelV (ε := ε) (direction p.1)).trans hy
    rw [hv] at hs
    simp only [height, hv]
    linarith
  simp only [slabPoint, slabTube, slab_of_height_ge hε (by linarith) hη hy h.le]
  refine hA _ _ _ (by linarith) (by linarith) ?_ hw
  have h1 := abs_lt.1 hr
  rw [abs_mul, abs_of_pos (show 0 < 1 - p.2.1 by linarith),
    show |side (direction p.1).2.1| = 1 by unfold side; split_ifs <;> simp, one_mul,
    sub_sub_cancel_left, abs_neg]
  exact hr

omit [TopologicalSpace M] in
/-- Where the height is below `-3 ε` the torus and the second cap give the same point. -/
theorem eq_slabPoint_of_lt (hε : 0 < ε) (hσ : 4 * ε ≤ σ) (hσ' : σ ≤ 1 / 2)
    (hη : IsCollarRadius ε η) (hB : AgreeSecond σ φT φB) {p : (ℝ × ℝ × ℝ) × (ℝ × ℝ)} (hp : p.1 ≠ 0)
    (h : height ε (direction p.1) < -(3 * ε)) (h' : -(4 * ε) < height ε (direction p.1))
    (hr : |p.2.1| < σ) (hw : |p.2.2| < σ) : φB (capPointB p) = φT (slabPoint ε η p) := by
  have hy := direction_mem hp
  obtain ⟨hu, hv, -⟩ := model_of_height_lt hε (by linarith) hy (by linarith)
  have hN : height ε (direction p.1) =
      2 * Complex.normSq ⟨(direction p.1).1, (direction p.1).2.1⟩ - 1 := by
    have hs := (normSq_modelU_add_modelV (ε := ε) (direction p.1)).trans hy
    rw [hu] at hs
    simp only [height, hu]
    linarith
  simp only [slabPoint, slabTube, slab_of_height_le hε (by linarith) hη hy h.le]
  refine hB _ _ _ (by linarith) (by linarith) ?_ hw
  have h1 := abs_lt.1 hr
  rw [abs_mul, abs_of_pos (show 0 < 1 + p.2.1 by linarith),
    show |side (direction p.1).2.2| = 1 by unfold side; split_ifs <;> simp, one_mul,
    add_sub_cancel_left]
  exact hr

/-- The height of the direction is continuous off the origin. -/
theorem continuousAt_height (hε : 0 < ε) (hε' : ε ≤ 1 / 2) {p : (ℝ × ℝ × ℝ) × (ℝ × ℝ)}
    (hp : p.1 ≠ 0) :
    ContinuousAt (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => height ε (direction q.1)) p := by
  refine ContinuousAt.comp (g := height ε)
    (contDiffAt_model hε hε' (direction_mem hp)).2.2.continuousAt ?_
  exact ContinuousAt.comp (g := direction) (contDiffAt_direction fun e => by
    have := direction_mem hp
    simp [direction, unitSphere, e] at this).continuousAt continuousAt_fst

omit [TopologicalSpace M] in
/-- Near a point of height above `3 ε` the tube is the first cap's. -/
theorem tube_eventuallyEq_A (hε : 0 < ε) (hε' : ε ≤ 1 / 2) {p : (ℝ × ℝ × ℝ) × (ℝ × ℝ)}
    (hp : p.1 ≠ 0) (h : 3 * ε < height ε (direction p.1)) :
    tube φT φA φB ε η =ᶠ[𝓝 p] φA ∘ capPointA :=
  ((continuousAt_height hε hε' hp).eventually (lt_mem_nhds h)).mono fun _ hq => if_pos hq

omit [TopologicalSpace M] in
/-- Near a point of height below `-3 ε` the tube is the second cap's. -/
theorem tube_eventuallyEq_B (hε : 0 < ε) (hε' : ε ≤ 1 / 2) {p : (ℝ × ℝ × ℝ) × (ℝ × ℝ)}
    (hp : p.1 ≠ 0) (h : height ε (direction p.1) < -(3 * ε)) :
    tube φT φA φB ε η =ᶠ[𝓝 p] φB ∘ capPointB :=
  ((continuousAt_height hε hε' hp).eventually (gt_mem_nhds h)).mono fun q hq =>
    (if_neg (by linarith)).trans (if_pos hq)

omit [TopologicalSpace M] in
/-- Near a point of the slab the tube is the torus's. -/
theorem tube_eventuallyEq_T (hε : 0 < ε) (hσ : 4 * ε ≤ σ) (hσ' : σ ≤ 1 / 2)
    (hη : IsCollarRadius ε η) (hA : AgreeFirst σ φT φA) (hB : AgreeSecond σ φT φB)
    {p : (ℝ × ℝ × ℝ) × (ℝ × ℝ)} (hp : p.1 ≠ 0) (h : |height ε (direction p.1)| < 4 * ε)
    (hr : |p.2.1| < σ) (hw : |p.2.2| < σ) :
    tube φT φA φB ε η =ᶠ[𝓝 p] φT ∘ slabPoint ε η := by
  filter_upwards [(continuousAt_height hε (by linarith) hp).abs.eventually (gt_mem_nhds h),
    (by fun_prop : ContinuousAt (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => |q.2.1|) p).eventually
      (gt_mem_nhds hr),
    (by fun_prop : ContinuousAt (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => |q.2.2|) p).eventually
      (gt_mem_nhds hw),
    continuousAt_fst.eventually (isOpen_ne.mem_nhds hp)] with q hq hqr hqw hq0
  obtain ⟨h1, h2⟩ := abs_lt.1 hq
  show tube φT φA φB ε η q = φT (slabPoint ε η q)
  unfold tube
  split_ifs with g1 g2
  · exact eq_slabPoint_of_gt hε hσ hσ' hη hA hq0 g1 h2 hqr hqw
  · exact eq_slabPoint_of_lt hε hσ hσ' hη hB hq0 g2 h1 hqr hqw
  · rfl

/-- The coordinates of the slab are smooth. -/
theorem contDiffAt_slabPoint (hε : 0 < ε) (hε' : ε ≤ 1 / 2) {p : (ℝ × ℝ × ℝ) × (ℝ × ℝ)}
    (hp : p.1 ≠ 0) (h : |height ε (direction p.1)| < 1) :
    ContDiffAt ℝ ∞ (slabPoint ε η) p := by
  have hd : ContDiffAt ℝ ∞ direction p.1 := contDiffAt_direction fun e => by
    have := direction_mem hp
    simp [direction, unitSphere, e] at this
  have hs : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => slabTube ε η (q.1, q.2.1)) p :=
    ContDiffAt.comp (g := fun q : (ℝ × ℝ × ℝ) × ℝ => slab ε η q.1 q.2)
      (f := fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => (direction q.1, q.2.1)) p
      (contDiffAt_slab hε hε' (direction_mem hp) h _)
      ((hd.comp p contDiffAt_fst).prodMk contDiffAt_snd.fst)
  exact (contDiffAt_fst.comp p hs).prodMk ((contDiffAt_snd.comp p hs).prodMk contDiffAt_snd.snd)

/-- The coordinates of the caps are smooth where their sign is defined. -/
theorem contDiffAt_capPoint {p : (ℝ × ℝ × ℝ) × (ℝ × ℝ)} (hp : p.1 ≠ 0) :
    ((direction p.1).2.1 ≠ 0 → ContDiffAt ℝ ∞ capPointA p) ∧
      ((direction p.1).2.2 ≠ 0 → ContDiffAt ℝ ∞ capPointB p) := by
  have hd : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => direction q.1) p :=
    ContDiffAt.comp (g := direction) p (contDiffAt_direction fun e => by
      have := direction_mem hp
      simp [direction, unitSphere, e] at this) contDiffAt_fst
  refine ⟨fun hb => ?_, fun hc => ?_⟩
  · refine ((contDiffAt_complexMk hd.fst hd.snd.snd).prodMk
      (((contDiffAt_const (c := side (direction p.1).2.1)).mul
        ((contDiffAt_const (c := (1 : ℝ))).sub contDiffAt_snd.fst)).prodMk contDiffAt_snd.snd)
      ).congr_of_eventuallyEq ?_
    filter_upwards [hd.snd.fst.continuousAt.eventually (eventually_side_eq hb)] with q hq
    simp only [capPointA, hq]
  · refine ((contDiffAt_complexMk hd.fst hd.snd.fst).prodMk
      (((contDiffAt_const (c := side (direction p.1).2.2)).mul
        ((contDiffAt_const (c := (1 : ℝ))).add contDiffAt_snd.fst)).prodMk contDiffAt_snd.snd)
      ).congr_of_eventuallyEq ?_
    filter_upwards [hd.snd.snd.continuousAt.eventually (eventually_side_eq hc)] with q hq
    simp only [capPointB, hq]

/-- **The contraction is smooth** at every point which one of the three tubes covers. -/
theorem contMDiffAt_tube (hε : 0 < ε) (hσ : 4 * ε ≤ σ) (hσ' : σ ≤ 1 / 2)
    (hη : IsCollarRadius ε η) (hA : AgreeFirst σ φT φA) (hB : AgreeSecond σ φT φB)
    (hUT : IsOpen UT) (hUA : IsOpen UA) (hUB : IsOpen UB)
    (hT : ContMDiffOn 𝓘(ℝ, (ℂ × ℂ) × (ℝ × ℝ)) IM ∞ φT UT)
    (hA' : ContMDiffOn 𝓘(ℝ, ℂ × (ℝ × ℝ)) IM ∞ φA UA)
    (hB' : ContMDiffOn 𝓘(ℝ, ℂ × (ℝ × ℝ)) IM ∞ φB UB)
    {p : (ℝ × ℝ × ℝ) × (ℝ × ℝ)} (hp : p.1 ≠ 0) (hr : |p.2.1| < σ) (hw : |p.2.2| < σ)
    (h : (3 * ε < height ε (direction p.1) ∧ capPointA p ∈ UA) ∨
      (height ε (direction p.1) < -(3 * ε) ∧ capPointB p ∈ UB) ∨
      (|height ε (direction p.1)| < 4 * ε ∧ slabPoint ε η p ∈ UT)) :
    ContMDiffAt 𝓘(ℝ, (ℝ × ℝ × ℝ) × (ℝ × ℝ)) IM ∞ (tube φT φA φB ε η) p := by
  have hy := direction_mem hp
  rcases h with ⟨h, hm⟩ | ⟨h, hm⟩ | ⟨h, hm⟩
  · exact ((hA'.contMDiffAt (hUA.mem_nhds hm)).comp p ((contDiffAt_capPoint hp).1
      (ne_zero_of_height_gt hε (by linarith) hy (by linarith))).contMDiffAt
      ).congr_of_eventuallyEq (tube_eventuallyEq_A hε (by linarith) hp h)
  · exact ((hB'.contMDiffAt (hUB.mem_nhds hm)).comp p ((contDiffAt_capPoint hp).2
      (ne_zero_of_height_lt hε (by linarith) hy (by linarith))).contMDiffAt
      ).congr_of_eventuallyEq (tube_eventuallyEq_B hε (by linarith) hp h)
  · exact ((hT.contMDiffAt (hUT.mem_nhds hm)).comp p
      (contDiffAt_slabPoint hε (by linarith) hp (by linarith)).contMDiffAt
      ).congr_of_eventuallyEq (tube_eventuallyEq_T hε hσ hσ' hη hA hB hp h hr hw)

/-- The slab tube moves in the torus: its velocities are tangent to it. -/
theorem re_conj_mul_fderiv_slabPoint (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    {p : (ℝ × ℝ × ℝ) × (ℝ × ℝ)} (hp : p.1 ≠ 0) (h : |height ε (direction p.1)| < 1)
    (d : (ℝ × ℝ × ℝ) × (ℝ × ℝ)) :
    (conj (slabPoint ε η p).1.1 * (fderiv ℝ (slabPoint ε η) p d).1.1).re = 0 ∧
      (conj (slabPoint ε η p).1.2 * (fderiv ℝ (slabPoint ε η) p d).1.2).re = 0 := by
  have hS := ((contDiffAt_slabPoint (η := η) hε hε' hp h).differentiableAt (by simp)).hasFDerivAt
  have hev : ∀ᶠ q in 𝓝 p, ‖(slabPoint ε η q).1.1‖ = 1 ∧ ‖(slabPoint ε η q).1.2‖ = 1 := by
    filter_upwards [(continuousAt_height hε hε' hp).abs.eventually (gt_mem_nhds h),
      continuousAt_fst.eventually (isOpen_ne.mem_nhds hp)] with q hq hq0
    obtain ⟨hu, hv, -, -⟩ := model_ne_zero (direction_mem hq0) hq
    simp [slabPoint, slabTube, slab, hu, hv, Complex.norm_exp_ofReal_mul_I]
  refine ⟨?_, ?_⟩
  · have h1 := hS.fst.fst.norm_sq
    have h2 := h1.unique ((hasFDerivAt_const (1 : ℝ) p).congr_of_eventuallyEq
      (hev.mono fun q hq => by simp [hq.1]))
    have h3 := DFunLike.congr_fun h2 d
    simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, ContinuousLinearMap.coe_fst', zero_apply, mul_eq_zero,
      OfNat.ofNat_ne_zero, false_or, Complex.inner] at h3
    exact (congrArg Complex.re (mul_comm _ _)).trans h3
  · have h1 := hS.fst.snd.norm_sq
    have h2 := h1.unique ((hasFDerivAt_const (1 : ℝ) p).congr_of_eventuallyEq
      (hev.mono fun q hq => by simp [hq.2]))
    have h3 := DFunLike.congr_fun h2 d
    simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      zero_apply, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, Complex.inner] at h3
    exact (congrArg Complex.re (mul_comm _ _)).trans h3

/-- The cap coordinates are immersed along the sphere where their sign is defined. -/
theorem capPoint_deriv_injective {x : ℝ × ℝ × ℝ} (hx : x ∈ unitSphere) {h : ℝ × ℝ × ℝ}
    {d : ℝ × ℝ} (ht : x.1 * h.1 + x.2.1 * h.2.1 + x.2.2 * h.2.2 = 0) :
    (x.2.1 ≠ 0 → fderiv ℝ capPointA (x, 0) (h, d) = 0 → h = 0 ∧ d = 0) ∧
      (x.2.2 ≠ 0 → fderiv ℝ capPointB (x, 0) (h, d) = 0 → h = 0 ∧ d = 0) := by
  have hD := HasFDerivAt.comp ((x, (0 : ℝ × ℝ)) : (ℝ × ℝ × ℝ) × (ℝ × ℝ)) (g := direction)
    (f := Prod.fst) (((contDiffAt_direction (x := x) (by
      rw [show x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 = 1 from hx]; norm_num)).differentiableAt
        (by simp)).hasFDerivAt) hasFDerivAt_fst
  have hR := ((hasFDerivAt_snd (𝕜 := ℝ) (p := (x, (0 : ℝ × ℝ)))).fst).const_sub 1
  have hR' := ((hasFDerivAt_snd (𝕜 := ℝ) (p := (x, (0 : ℝ × ℝ)))).fst).const_add 1
  have hW := (hasFDerivAt_snd (𝕜 := ℝ) (p := (x, (0 : ℝ × ℝ)))).snd
  have hdir : fderiv ℝ direction x h = h := fderiv_direction hx ht
  constructor <;> intro hne h0
  · have hev : capPointA =ᶠ[𝓝 (x, (0 : ℝ × ℝ))] fun q => (Complex.equivRealProdCLM.symm
        ((direction q.1).1, (direction q.1).2.2), (side x.2.1 * (1 - q.2.1), q.2.2)) := by
      filter_upwards [hD.snd.fst.continuousAt.eventually (eventually_side_eq
        (t := (direction x).2.1) (by rwa [direction_of_mem hx]))] with q hq
      simp only [Function.comp_apply] at hq
      rw [direction_of_mem hx] at hq
      simp only [capPointA, hq]
      rfl
    have hG := ((Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp _
      (hD.fst.prodMk hD.snd.snd)).prodMk ((hR.const_mul (side x.2.1)).prodMk hW)
      ).congr_of_eventuallyEq hev
    rw [hG.fderiv] at h0
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, Prod.mk_eq_zero,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.map_eq_zero_iff,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_apply, neg_apply,
      smul_eq_mul, hdir] at h0
    obtain ⟨⟨ha, hc⟩, hr, hw⟩ := h0
    have hr' : d.1 = 0 := by
      rcases mul_eq_zero.1 hr with e | e
      · exact absurd (side_mul_self x.2.1) (by rw [e]; simp)
      · simpa using e
    rw [ha, hc] at ht
    simp [hne] at ht
    exact ⟨Prod.ext ha (Prod.ext ht hc), Prod.ext hr' hw⟩
  · have hev : capPointB =ᶠ[𝓝 (x, (0 : ℝ × ℝ))] fun q => (Complex.equivRealProdCLM.symm
        ((direction q.1).1, (direction q.1).2.1), (side x.2.2 * (1 + q.2.1), q.2.2)) := by
      filter_upwards [hD.snd.snd.continuousAt.eventually (eventually_side_eq
        (t := (direction x).2.2) (by rwa [direction_of_mem hx]))] with q hq
      simp only [Function.comp_apply] at hq
      rw [direction_of_mem hx] at hq
      simp only [capPointB, hq]
      rfl
    have hG := ((Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp _
      (hD.fst.prodMk hD.snd.fst)).prodMk ((hR'.const_mul (side x.2.2)).prodMk hW)
      ).congr_of_eventuallyEq hev
    rw [hG.fderiv] at h0
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, Prod.mk_eq_zero,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.map_eq_zero_iff,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_apply,
      smul_eq_mul, hdir] at h0
    obtain ⟨⟨ha, hb⟩, hr, hw⟩ := h0
    have hr' : d.1 = 0 := by
      rcases mul_eq_zero.1 hr with e | e
      · exact absurd (side_mul_self x.2.2) (by rw [e]; simp)
      · exact e
    rw [ha, hb] at ht
    simp [hne] at ht
    exact ⟨Prod.ext ha (Prod.ext hb ht), Prod.ext hr' hw⟩

/-- **The contraction is immersed along the sphere**, wherever the three tubes are. -/
theorem injective_mfderiv_tube (hε : 0 < ε) (hσ : 4 * ε ≤ σ) (hσ' : σ ≤ 1 / 2)
    (hη : IsCollarRadius ε η) (hA : AgreeFirst σ φT φA) (hB : AgreeSecond σ φT φB)
    (hT : ∀ q ∈ UT, ‖q.1.1‖ = 1 → ‖q.1.2‖ = 1 →
      MDifferentiableAt 𝓘(ℝ, (ℂ × ℂ) × (ℝ × ℝ)) IM φT q ∧
      ∀ δ : (ℂ × ℂ) × (ℝ × ℝ), (conj q.1.1 * δ.1.1).re = 0 → (conj q.1.2 * δ.1.2).re = 0 →
        mfderiv 𝓘(ℝ, (ℂ × ℂ) × (ℝ × ℝ)) IM φT q δ = 0 → δ = 0)
    (hA' : ∀ q ∈ UA, MDifferentiableAt 𝓘(ℝ, ℂ × (ℝ × ℝ)) IM φA q ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ × (ℝ × ℝ)) IM φA q))
    (hB' : ∀ q ∈ UB, MDifferentiableAt 𝓘(ℝ, ℂ × (ℝ × ℝ)) IM φB q ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ × (ℝ × ℝ)) IM φB q))
    {x : ℝ × ℝ × ℝ} (hx : x ∈ unitSphere)
    (h : (3 * ε < height ε x ∧ capPointA (x, 0) ∈ UA) ∨
      (height ε x < -(3 * ε) ∧ capPointB (x, 0) ∈ UB) ∨
      (|height ε x| < 4 * ε ∧ slabPoint ε η (x, 0) ∈ UT))
    {d : (ℝ × ℝ × ℝ) × (ℝ × ℝ)} (ht : x.1 * d.1.1 + x.2.1 * d.1.2.1 + x.2.2 * d.1.2.2 = 0)
    (h0 : mfderiv 𝓘(ℝ, (ℝ × ℝ × ℝ) × (ℝ × ℝ)) IM (tube φT φA φB ε η) (x, 0) d = 0) : d = 0 := by
  have hp : ((x, (0 : ℝ × ℝ)) : (ℝ × ℝ × ℝ) × (ℝ × ℝ)).1 ≠ 0 := ne_zero_of_mem hx
  have hdx : direction x = x := direction_of_mem hx
  have key : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : (ℝ × ℝ × ℝ) × (ℝ × ℝ) → E}
      {φ : E → M}, tube φT φA φB ε η =ᶠ[𝓝 (x, 0)] φ ∘ g → DifferentiableAt ℝ g (x, 0) →
      MDifferentiableAt 𝓘(ℝ, E) IM φ (g (x, 0)) →
      mfderiv 𝓘(ℝ, E) IM φ (g (x, 0)) (fderiv ℝ g (x, 0) d) = 0 := by
    intro E _ _ g φ he hg hφ
    have h1 := (he.mfderiv_eq (I := 𝓘(ℝ, (ℝ × ℝ × ℝ) × (ℝ × ℝ))) (I' := IM)).trans
      (mfderiv_comp (x, (0 : ℝ × ℝ)) hφ hg.mdifferentiableAt)
    rw [mfderiv_eq_fderiv] at h1
    have h2 := DFunLike.congr_fun h1 d
    exact (h2.symm.trans h0 :)
  rcases h with ⟨h, hm⟩ | ⟨h, hm⟩ | ⟨h, hm⟩
  · have hne := ne_zero_of_height_gt hε (by linarith) hx (by linarith)
    have h1 := key (tube_eventuallyEq_A hε (by linarith) hp (by simpa [hdx] using h))
      (((contDiffAt_capPoint hp).1 (by simpa [hdx] using hne)).differentiableAt (by simp))
      (hA' _ hm).1
    obtain ⟨e1, e2⟩ := (capPoint_deriv_injective hx (h := d.1) (d := d.2) ht).1 hne
      ((hA' _ hm).2 (h1.trans (map_zero _).symm))
    exact Prod.ext e1 e2
  · have hne := ne_zero_of_height_lt hε (by linarith) hx (by linarith)
    have h1 := key (tube_eventuallyEq_B hε (by linarith) hp (by simpa [hdx] using h))
      (((contDiffAt_capPoint hp).2 (by simpa [hdx] using hne)).differentiableAt (by simp))
      (hB' _ hm).1
    obtain ⟨e1, e2⟩ := (capPoint_deriv_injective hx (h := d.1) (d := d.2) ht).2 hne
      ((hB' _ hm).2 (h1.trans (map_zero _).symm))
    exact Prod.ext e1 e2
  · have hh : |height ε (direction ((x, (0 : ℝ × ℝ)) : (ℝ × ℝ × ℝ) × (ℝ × ℝ)).1)| < 1 := by
      rw [hdx]; linarith
    have hS := (contDiffAt_slabPoint (η := η) hε (by linarith) hp hh).differentiableAt (by simp)
    obtain ⟨hu, hv, -, -⟩ := model_ne_zero hx (by linarith)
    have hn : ‖(slabPoint ε η (x, 0)).1.1‖ = 1 ∧ ‖(slabPoint ε η (x, 0)).1.2‖ = 1 := by
      simp [slabPoint, slabTube, slab, hdx, hu, hv, Complex.norm_exp_ofReal_mul_I]
    have hσ0 : 0 < σ := by linarith
    have h1 := key (tube_eventuallyEq_T hε hσ hσ' hη hA hB hp (by simpa [hdx] using h)
      (by simpa using hσ0) (by simpa using hσ0)) hS (hT _ hm hn.1 hn.2).1
    obtain ⟨t1, t2⟩ := re_conj_mul_fderiv_slabPoint (η := η) hε (by linarith) hp hh d
    have h2 := (hT _ hm hn.1 hn.2).2 _ t1 t2 h1
    have hST : DifferentiableAt ℝ (slabTube ε η) (x, 0) :=
      (contDiffAt_slabTube (η := η) hε (by linarith) hx (by linarith)).differentiableAt (by simp)
    have hcomp := HasFDerivAt.comp ((x, (0 : ℝ × ℝ)) : (ℝ × ℝ × ℝ) × (ℝ × ℝ)) (g := slabTube ε η)
      (f := fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => (q.1, q.2.1)) hST.hasFDerivAt
      (hasFDerivAt_fst.prodMk hasFDerivAt_snd.fst)
    have hP := hcomp.fst.prodMk (hcomp.snd.prodMk
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (x, (0 : ℝ × ℝ)))).snd)
    rw [show fderiv ℝ (slabPoint ε η) (x, 0) = _ from hP.fderiv] at h2
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, Prod.mk_eq_zero,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at h2
    obtain ⟨e1, e2, e3⟩ := h2
    obtain ⟨f1, f2⟩ := slab_deriv_injective hε (by linarith) hη hx (by linarith) (h := d.1)
      (dr := d.2.1) ht (Prod.ext e1 e2)
    exact Prod.ext f1 (Prod.ext f2 e3)

omit [TopologicalSpace M] in
/-- **Where the core lies**: in the torus tube at heights at most `σ` with second fibre coordinate
zero, or on one of the copies of a cap at fibre coordinates `± 1`. -/
theorem tube_cases (hε : 0 < ε) (hσ : 4 * ε ≤ σ) {x : ℝ × ℝ × ℝ} (hx : x ∈ unitSphere) :
    (|height ε x| ≤ σ ∧ tube φT φA φB ε η (x, 0) = φT ((modelV ε x / (‖modelV ε x‖ : ℂ),
        modelU ε x / (‖modelU ε x‖ : ℂ)), (height ε x, 0))) ∨
      (3 * ε < height ε x ∧ Complex.normSq ⟨x.1, x.2.2⟩ < 1 / 2 ∧
        tube φT φA φB ε η (x, 0) = φA (⟨x.1, x.2.2⟩, (side x.2.1, 0))) ∨
      (height ε x < -(3 * ε) ∧ Complex.normSq ⟨x.1, x.2.1⟩ < 1 / 2 ∧
        tube φT φA φB ε η (x, 0) = φB (⟨x.1, x.2.1⟩, (side x.2.2, 0))) := by
  have hdx := direction_of_mem hx
  have hs := (normSq_modelU_add_modelV (ε := ε) x).trans hx
  rcases lt_or_ge (3 * ε) (height ε x) with h | h
  · refine Or.inr (Or.inl ⟨h, ?_, by simp [tube, capPointA, hdx, h]⟩)
    by_cases hε' : ε ≤ 1 / 2
    · rw [(model_of_height_gt hε hε' hx (by linarith)).2.1] at hs
      simp only [height, (model_of_height_gt hε hε' hx (by linarith)).2.1] at h
      linarith
    · simp only [height] at h
      linarith [Complex.normSq_nonneg (modelV ε x)]
  rcases lt_or_ge (height ε x) (-(3 * ε)) with h' | h'
  · refine Or.inr (Or.inr ⟨h', ?_, by simp [tube, capPointB, hdx, h', not_lt.2 h]⟩)
    by_cases hε' : ε ≤ 1 / 2
    · rw [(model_of_height_lt hε hε' hx (by linarith)).1] at hs
      simp only [height, (model_of_height_lt hε hε' hx (by linarith)).1] at h'
      linarith
    · simp only [height] at h'
      linarith [Complex.normSq_nonneg (modelU ε x)]
  · exact Or.inl ⟨abs_le.2 ⟨by linarith, by linarith⟩, by
      simp [tube, slabPoint, slabTube, slab, turnU, turnV, rise, hdx, not_lt.2 h, not_lt.2 h',
        show 2 * (π / 4) - π / 2 = 0 by ring]⟩

omit [TopologicalSpace M] in
/-- **The first cap is doubled exactly**: over a disc coordinate `v` well inside, the tube of the
contraction is the pair of copies at fibre coordinates `± (1 - r)`. -/
theorem tube_firstCap (hσ : 4 * ε ≤ σ) {v : ℂ} {b : ℝ}
    (hb : b ^ 2 = 1 - Complex.normSq v) (hv : 2 * Complex.normSq v ≤ 1 - σ) (hε : 0 < ε)
    (d : ℝ × ℝ) :
    tube φT φA φB ε η ((v.re, b, v.im), d) = φA (v, (side b * (1 - d.1), d.2)) := by
  have hx : (v.re, b, v.im) ∈ unitSphere := by
    show _ = _
    simp only [hb, Complex.normSq_apply]
    ring
  have h : 3 * ε < height ε (v.re, b, v.im) := by
    rw [height_eq]
    simp only [Complex.normSq_apply] at hv hb
    nlinarith [sq_nonneg v.re, neg_one_le_cos (2 * angle ε (ratio ε (b, v.im)))]
  simp [tube, capPointA, direction_of_mem hx, h]

omit [TopologicalSpace M] in
/-- **The second cap is doubled exactly**: over a disc coordinate `u` well inside, the tube of the
contraction is the pair of copies at fibre coordinates `± (1 + r)`. -/
theorem tube_secondCap (hσ : 4 * ε ≤ σ) {u : ℂ} {c : ℝ}
    (hc : c ^ 2 = 1 - Complex.normSq u) (hu : 2 * Complex.normSq u ≤ 1 - σ) (hε : 0 < ε)
    (d : ℝ × ℝ) :
    tube φT φA φB ε η ((u.re, u.im, c), d) = φB (u, (side c * (1 + d.1), d.2)) := by
  have hx : (u.re, u.im, c) ∈ unitSphere := by
    show _ = _
    simp only [hc, Complex.normSq_apply]
    ring
  have h : height ε (u.re, u.im, c) < -(3 * ε) := by
    rw [height_eq]
    simp only [Complex.normSq_apply] at hu hc
    nlinarith [sq_nonneg u.re, cos_le_one (2 * angle ε (ratio ε (u.im, c)))]
  simp [tube, capPointB, direction_of_mem hx, h, not_lt.2 (show height ε (u.re, u.im, c) ≤ 3 * ε by
    linarith)]

omit [TopologicalSpace M] in
/-- **The collar**: where the collar cutoff is one the contraction is the torus pushed down. -/
theorem tube_collar (hε : 0 < ε) (hη : IsCollarRadius ε η) {x : ℝ × ℝ × ℝ} (hx : x ∈ unitSphere)
    (h : cutC η x = 1) (d : ℝ × ℝ) :
    tube φT φA φB ε η (x, d) = φT ((modelV ε x / (‖modelV ε x‖ : ℂ),
      modelU ε x / (‖modelU ε x‖ : ℂ)), (-d.1, d.2)) := by
  have h0 : height ε x = 0 := (hη.2 x hx (by rw [h]; exact one_ne_zero)).1
  simp [tube, slabPoint, slabTube, direction_of_mem hx, h0, not_lt.2 (show 0 ≤ 3 * ε by linarith),
    slab_of_cutC hη hε hx h]

/-- **The band of the first curve**: where `x` has positive real part and the height is not
above `3 ε` the core lies on the torus tube, between the two copies of the first cap. -/
theorem band_firstCap (hε : 0 < ε) (hε' : ε ≤ 1 / 2) {x : ℝ × ℝ × ℝ} (hx : x ∈ unitSphere)
    (h : 0 < (modelV ε x).re) : 0 ≤ (modelU ε x).re ∧ -(3 * ε) ≤ height ε x := by
  obtain ⟨h1, h2⟩ := angle_mem_Icc (ε := ε) (ratio ε x.2)
  refine ⟨re_modelU_nonneg (sin_nonneg_of_nonneg_of_le_pi h1 (by linarith [pi_pos]))
    (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h2⟩) h, ?_⟩
  by_contra! hlt
  rw [(model_of_height_lt hε hε' hx (by linarith)).2.1] at h
  exact lt_irrefl _ h

/-- **The band of the second curve**: where `y` has positive real part and the height is not
below `-3 ε` the core lies between the two copies of the second cap. -/
theorem band_secondCap (hε : 0 < ε) (hε' : ε ≤ 1 / 2) {x : ℝ × ℝ × ℝ} (hx : x ∈ unitSphere)
    (h : 0 < (modelU ε x).re) : 0 ≤ (modelV ε x).re ∧ height ε x ≤ 3 * ε := by
  obtain ⟨h1, h2⟩ := angle_mem_Icc (ε := ε) (ratio ε x.2)
  have hs := sin_nonneg_of_nonneg_of_le_pi h1 (by linarith [pi_pos])
  have hc := cos_nonneg_of_mem_Icc (x := angle ε (ratio ε x.2)) ⟨by linarith [pi_pos], h2⟩
  refine ⟨mul_nonneg hs (le_of_not_gt fun ha => ?_), ?_⟩
  · exact absurd h (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hc ha.le))
  by_contra! hlt
  rw [(model_of_height_gt hε hε' hx (by linarith)).1] at h
  exact lt_irrefl _ h

end TopologicalFour.Contraction
