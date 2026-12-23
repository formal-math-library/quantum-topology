import Canon.Other.Proofs.FiniteType.HomologySphere.YGraph
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FibreSqueeze
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertTubeExists
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SlamDunk
import Canon.Other.Proofs.Manifold.LensSpace.Manifold

/-!
# A tube about a leaf round the disc of its ellipse

The first leaf of the standard Y-graph link meets the disc of the first ellipse once. In polar
coordinates about an axis inside the leaf and beyond the ellipse the disc lies in the half plane
of one angle, where a projective map moves the puncture to the centre. So in every neighbourhood
of the leaf and the disc there is a tube about the leaf of which the ellipse is a meridian circle.

## Main results

* `Canon.YGraphModel.exists_ellipseLeafTube`
-/

noncomputable section

open Set Topology Function Complex
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.YGraphModel

open UnknotTube (V)
open LensGluing (phase)

/-! ### Polar coordinates about an axis inside the leaf -/

/-- The distance of the leaf from the point `(9/4, 0, 0)` in the direction of angle `z`, angles
counted from the direction of the origin. -/
def leafRadius (z : ℂ) : ℝ := z.re / 4 + √(z.re ^ 2 / 16 + 3 / 16)

theorem contDiff_leafRadius : ContDiff ℝ ∞ leafRadius :=
  (reCLM.contDiff.div_const _).add (((reCLM.contDiff.pow 2).div_const _).add contDiff_const
    |>.sqrt fun z => by positivity)

theorem leafRadius_pos (z : ℂ) : 0 < leafRadius z := by
  have h : |z.re / 4| < √(z.re ^ 2 / 16 + 3 / 16) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by ring_nf; linarith)
  have := neg_abs_le (z.re / 4)
  rw [leafRadius]
  linarith

theorem leafRadius_sq (z : ℂ) : leafRadius z ^ 2 = z.re / 2 * leafRadius z + 3 / 16 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ z.re ^ 2 / 16 + 3 / 16 by positivity)
  rw [leafRadius]
  linear_combination h

/-- Polar coordinates about the axis through `(9/4, 0, 0)` along the second direction, the radius
counted from the leaf. -/
def aboutAxis (q : Circle × ℂ) : V :=
  !₂[9 / 4 - (leafRadius q.1 + q.2.re) * (q.1 : ℂ).re, q.2.im,
    (leafRadius q.1 + q.2.re) * (q.1 : ℂ).im]

/-- The point of the plane of the leaf, from the axis. -/
def axisVector (p : V) : ℂ := ⟨9 / 4 - p 0, p 2⟩

theorem axisVector_aboutAxis (q : Circle × ℂ) :
    axisVector (aboutAxis q) = ((leafRadius q.1 + q.2.re : ℝ) : ℂ) * q.1 := by
  apply Complex.ext <;> simp [axisVector, aboutAxis]

/-- The way back from the polar coordinates. -/
def fromAxis (p : V) : Circle × ℂ :=
  (phase (axisVector p), ⟨‖axisVector p‖ - leafRadius (phase (axisVector p)), p 1⟩)

theorem fromAxis_aboutAxis {q : Circle × ℂ} (hq : 0 < leafRadius q.1 + q.2.re) :
    fromAxis (aboutAxis q) = q := by
  have e := axisVector_aboutAxis q
  have hp : phase (axisVector (aboutAxis q)) = q.1 := by rw [e, LensGluing.phase_ofReal_mul hq]
  refine Prod.ext hp (Complex.ext ?_ ?_)
  · show ‖axisVector (aboutAxis q)‖ - leafRadius (phase (axisVector (aboutAxis q))) = q.2.re
    rw [hp, e, norm_mul, Circle.norm_coe, norm_real, Real.norm_of_nonneg hq.le]
    ring
  · simp [fromAxis, aboutAxis]

theorem aboutAxis_fromAxis {p : V} (hp : axisVector p ≠ 0) :
    0 < leafRadius (fromAxis p).1 + (fromAxis p).2.re ∧ aboutAxis (fromAxis p) = p := by
  have h : leafRadius (fromAxis p).1 + (fromAxis p).2.re = ‖axisVector p‖ := by
    simp [fromAxis]
  refine ⟨h ▸ norm_pos_iff.2 hp, ?_⟩
  have e := LensGluing.phase_mul_norm (axisVector p)
  have e₀ := congrArg Complex.re e
  have e₁ := congrArg Complex.im e
  simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, mul_im, zero_add, axisVector]
    at e₀ e₁
  ext i
  fin_cases i <;> simp only [aboutAxis, h] <;> simp [fromAxis, axisVector] <;> linarith

theorem contMDiff_aboutAxis : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ aboutAxis := by
  have hf : ContDiff ℝ ∞ fun x : ℂ × ℂ => (!₂[9 / 4 - (leafRadius x.1 + x.2.re) * x.1.re,
      x.2.im, (leafRadius x.1 + x.2.re) * x.1.im] : V) := by
    have hr : ContDiff ℝ ∞ fun x : ℂ × ℂ => leafRadius x.1 + x.2.re :=
      (contDiff_leafRadius.comp contDiff_fst).add (reCLM.contDiff.comp contDiff_snd)
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp
    exacts [contDiff_const.sub (hr.mul (reCLM.contDiff.comp contDiff_fst)),
      imCLM.contDiff.comp contDiff_snd, hr.mul (imCLM.contDiff.comp contDiff_fst)]
  exact hf.contMDiff.comp
    (((contMDiff_coe_sphere (n := 1)).comp contMDiff_fst).prodMk_space contMDiff_snd)

theorem isLocalDiffeomorphAt_aboutAxis {q : Circle × ℂ} (hq : 0 < leafRadius q.1 + q.2.re) :
    IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ aboutAxis q := by
  have hr : Continuous fun x : Circle × ℂ => leafRadius x.1 + x.2.re :=
    (contDiff_leafRadius.continuous.comp (continuous_subtype_val.comp continuous_fst)).add
      (Complex.continuous_re.comp continuous_snd)
  have hc : ∀ i, ContDiff ℝ ∞ fun p : V => p i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hw : ContDiff ℝ ∞ axisVector :=
    equivRealProdCLM.symm.contDiff.comp ((contDiff_const.sub (hc 0)).prodMk (hc 2))
  refine ⟨{
      toFun := aboutAxis
      invFun := fromAxis
      source := {x | 0 < leafRadius x.1 + x.2.re}
      target := {p | axisVector p ≠ 0}
      map_source' := fun x hx => by
        show axisVector (aboutAxis x) ≠ 0
        rw [axisVector_aboutAxis]
        exact mul_ne_zero (ofReal_ne_zero.2 (ne_of_gt hx)) (Circle.coe_ne_zero _)
      map_target' := fun p hp => (aboutAxis_fromAxis hp).1
      left_inv' := fun x hx => fromAxis_aboutAxis hx
      right_inv' := fun p hp => (aboutAxis_fromAxis hp).2
      open_source := isOpen_lt continuous_const hr
      open_target := isOpen_ne.preimage hw.continuous
      contMDiffOn_toFun := contMDiff_aboutAxis.contMDiffOn
      contMDiffOn_invFun := fun p hp => ContMDiffAt.contMDiffWithinAt ?_ }, hq, fun _ _ => rfl⟩
  have hph : ContMDiffAt (𝓡 3) (𝓡 1) ∞ (fun x => phase (axisVector x)) p :=
    (LensGluing.contMDiffAt_phase hp).comp p hw.contMDiff.contMDiffAt
  have hn : ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (fun x => ‖axisVector x‖) p :=
    (contDiffAt_norm ℝ hp).contMDiffAt.comp p hw.contMDiff.contMDiffAt
  exact hph.prodMk (equivRealProdCLM.symm.contDiff.contMDiff.contMDiffAt.comp p
    ((hn.sub (contDiff_leafRadius.contMDiff.contMDiffAt.comp p
      ((contMDiff_coe_sphere (n := 1)).contMDiffAt.comp p hph))).prodMk_space
        (hc 1).contMDiff.contMDiffAt))

/-! ### The disc of the ellipse from its puncture -/

/-- The projective map of the unit disc onto the disc of the ellipse that carries the origin to
the puncture. -/
def discMap (w : ℂ) : ℂ :=
  ⟨3 / 2 + 2 * ((w.re - 3 / 4) / (1 - 3 / 4 * w.re)), √7 / 4 * w.im / (1 - 3 / 4 * w.re)⟩

/-- The way back. -/
def discMapInv (v : ℂ) : ℂ :=
  ⟨((v.re - 3 / 2) / 2 + 3 / 4) / (1 + 3 / 4 * ((v.re - 3 / 2) / 2)),
    √7 / 4 * v.im / (1 + 3 / 4 * ((v.re - 3 / 2) / 2))⟩

theorem discMap_zero : discMap 0 = 0 := by
  apply Complex.ext <;> norm_num [discMap]

theorem discMapInv_discMap {w : ℂ} (hw : w.re < 4 / 3) :
    0 < 1 + 3 / 4 * (((discMap w).re - 3 / 2) / 2) ∧ discMapInv (discMap w) = w := by
  have hd : 0 < 1 - 3 / 4 * w.re := by linarith
  have e : 1 + 3 / 4 * (((discMap w).re - 3 / 2) / 2) = 7 / 16 / (1 - 3 / 4 * w.re) := by
    show 1 + 3 / 4 * ((3 / 2 + 2 * ((w.re - 3 / 4) / (1 - 3 / 4 * w.re)) - 3 / 2) / 2) = _
    generalize hD : 1 - 3 / 4 * w.re = d at hd ⊢
    field_simp
    rw [← hD]
    ring
  refine ⟨e ▸ by positivity, Complex.ext ?_ ?_⟩
  · show _ / (1 + 3 / 4 * (((discMap w).re - 3 / 2) / 2)) = _
    rw [e]
    simp only [discMap]
    generalize hD : 1 - 3 / 4 * w.re = d at hd ⊢
    field_simp
    rw [← hD]
    ring
  · show _ / (1 + 3 / 4 * (((discMap w).re - 3 / 2) / 2)) = _
    rw [e]
    simp only [discMap]
    generalize hD : 1 - 3 / 4 * w.re = d at hd ⊢
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
    ring

theorem discMap_discMapInv {v : ℂ} (hv : 0 < 1 + 3 / 4 * ((v.re - 3 / 2) / 2)) :
    (discMapInv v).re < 4 / 3 ∧ discMap (discMapInv v) = v := by
  have e : 1 - 3 / 4 * (discMapInv v).re = 7 / 16 / (1 + 3 / 4 * ((v.re - 3 / 2) / 2)) := by
    show 1 - 3 / 4 * (((v.re - 3 / 2) / 2 + 3 / 4) / (1 + 3 / 4 * ((v.re - 3 / 2) / 2))) = _
    generalize hD : 1 + 3 / 4 * ((v.re - 3 / 2) / 2) = d at hv ⊢
    field_simp
    rw [← hD]
    ring
  refine ⟨?_, Complex.ext ?_ ?_⟩
  · have : 0 < 1 - 3 / 4 * (discMapInv v).re := e ▸ by positivity
    linarith
  · show 3 / 2 + 2 * (_ / (1 - 3 / 4 * (discMapInv v).re)) = _
    rw [e]
    simp only [discMapInv]
    generalize hD : 1 + 3 / 4 * ((v.re - 3 / 2) / 2) = d at hv ⊢
    field_simp
    rw [← hD]
    ring
  · show _ / (1 - 3 / 4 * (discMapInv v).re) = _
    rw [e]
    simp only [discMapInv]
    generalize hD : 1 + 3 / 4 * ((v.re - 3 / 2) / 2) = d at hv ⊢
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
    ring

theorem isLocalDiffeomorphAt_discMap {w : ℂ} (hw : w.re < 4 / 3) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ discMap w :=
  have hden : Continuous fun v : ℂ => 1 + 3 / 4 * ((v.re - 3 / 2) / 2) :=
    continuous_const.add (continuous_const.mul ((continuous_re.sub continuous_const).div_const _))
  ⟨{  toFun := discMap
      invFun := discMapInv
      source := {x | x.re < 4 / 3}
      target := {v | 0 < 1 + 3 / 4 * ((v.re - 3 / 2) / 2)}
      map_source' := fun x hx => (discMapInv_discMap hx).1
      map_target' := fun v hv => (discMap_discMapInv hv).1
      left_inv' := fun x hx => (discMapInv_discMap hx).2
      right_inv' := fun v hv => (discMap_discMapInv hv).2
      open_source := isOpen_lt continuous_re continuous_const
      open_target := isOpen_lt continuous_const hden
      contMDiffOn_toFun := fun x (hx : x.re < 4 / 3) => by
        have hd : ContDiffAt ℝ ∞ (fun y : ℂ => 1 - 3 / 4 * y.re) x :=
          contDiffAt_const.sub (contDiffAt_const.mul reCLM.contDiff.contDiffAt)
        have h0 : (1 : ℝ) - 3 / 4 * x.re ≠ 0 := by linarith
        refine ContMDiffAt.contMDiffWithinAt (ContDiffAt.contMDiffAt ?_)
        exact equivRealProdCLM.symm.contDiff.contDiffAt.comp x
          ((contDiffAt_const.add (contDiffAt_const.mul
            ((reCLM.contDiff.contDiffAt.sub contDiffAt_const).div hd h0))).prodMk
          ((contDiffAt_const.mul imCLM.contDiff.contDiffAt).div hd h0))
      contMDiffOn_invFun := fun v (hv : 0 < 1 + 3 / 4 * ((v.re - 3 / 2) / 2)) => by
        have hu : ContDiffAt ℝ ∞ (fun y : ℂ => (y.re - 3 / 2) / 2) v :=
          (reCLM.contDiff.contDiffAt.sub contDiffAt_const).div_const _
        have hd := contDiffAt_const.add ((contDiffAt_const (c := (3 / 4 : ℝ))).mul hu)
          (f := fun _ : ℂ => (1 : ℝ))
        refine ContMDiffAt.contMDiffWithinAt (ContDiffAt.contMDiffAt ?_)
        exact equivRealProdCLM.symm.contDiff.contDiffAt.comp v
          (((hu.add contDiffAt_const).div hd hv.ne').prodMk
            ((contDiffAt_const.mul imCLM.contDiff.contDiffAt).div hd hv.ne')) },
    hw, fun _ _ => rfl⟩

theorem injOn_discMap : InjOn discMap {w | w.re < 4 / 3} :=
  fun x hx y hy e => by rw [← (discMapInv_discMap hx).2, e, (discMapInv_discMap hy).2]

/-- The disc coordinates keep the unit circle and disc. -/
theorem discMap_bound {w : ℂ} (hw : w.re < 4 / 3) :
    1 - (((discMap w).re - 3 / 2) / 2) ^ 2 - (discMap w).im ^ 2 =
      7 / 16 * (1 - w.re ^ 2 - w.im ^ 2) / (1 - 3 / 4 * w.re) ^ 2 := by
  have hd : (1 : ℝ) - 3 / 4 * w.re ≠ 0 := by linarith
  simp only [discMap]
  generalize hD : 1 - 3 / 4 * w.re = d at hd ⊢
  field_simp
  rw [Real.sq_sqrt (by norm_num), ← hD]
  ring

/-! ### The tube -/

/-- In every neighbourhood of the first leaf and of the disc of the first ellipse there is a tube
about the leaf, its real annulus in the plane of the leaf, whose disc at angle one lies in the
plane of the ellipse and carries the unit circle onto the ellipse. -/
theorem exists_ellipseLeafTube {O : Set V} (hO : IsOpen O) (hA : yGraphComponent (true, 0) ⊆ O)
    (hB : ∀ p : V, p 0 ^ 2 / 4 + p 1 ^ 2 ≤ 1 → p 2 = 0 → p ∈ O) :
    ∃ Φ : Circle × ℂ → V,
      IsOrientedTube (standardOrientation 3) (yGraphComponent (true, 0)) Φ ∧ range Φ ⊆ O ∧
      (∀ z (t : ℝ), Φ (z, (t : ℂ)) 1 = 0) ∧ (∀ w : ℂ, Φ (1, w) 2 = 0) ∧
      range (fun u : Circle => Φ (1, (u : ℂ))) = yGraphComponent (false, 0) := by
  let T : Circle × ℂ → V := fun q => aboutAxis (q.1, discMap q.2)
  let D : Set (Circle × ℂ) := {q | q.2.re < 4 / 3 ∧ 0 < leafRadius q.1 + (discMap q.2).re}
  have hDw : IsOpen {q : Circle × ℂ | q.2.re < 4 / 3} :=
    isOpen_lt (continuous_re.comp continuous_snd) continuous_const
  have hcdisc : ContinuousOn (fun q : Circle × ℂ => discMap q.2) {q | q.2.re < 4 / 3} :=
    fun q hq => ((isLocalDiffeomorphAt_discMap hq).contMDiffAt.continuousAt.comp
      continuousAt_snd).continuousWithinAt
  have hD : IsOpen D := by
    have h : ContinuousOn (fun q : Circle × ℂ => leafRadius q.1 + (discMap q.2).re)
        {q | q.2.re < 4 / 3} :=
      ((contDiff_leafRadius.continuous.comp
        (continuous_subtype_val.comp continuous_fst)).continuousOn).add
        (continuous_re.comp_continuousOn hcdisc)
    exact h.isOpen_inter_preimage hDw isOpen_Ioi
  have hTl : ∀ q ∈ D, IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ T q := fun q hq =>
    (SlamDunk.isLocalDiffeomorphAt_prod (SlamDunk.isLocalDiffeomorphAt_circle_id _)
      (isLocalDiffeomorphAt_discMap hq.1)).comp _ _ (isLocalDiffeomorphAt_aboutAxis hq.2)
  have hTi : InjOn T D := fun p hp q hq e => by
    have h := congrArg fromAxis e
    simp only [T, fromAxis_aboutAxis (q := (p.1, discMap p.2)) hp.2,
      fromAxis_aboutAxis (q := (q.1, discMap q.2)) hq.2, Prod.mk.injEq] at h
    exact Prod.ext h.1 (injOn_discMap hp.1 hq.1 h.2)
  set W := D ∩ T ⁻¹' O with hWdef
  have hW : IsOpen W := ContinuousOn.isOpen_inter_preimage
    (fun q hq => (hTl q hq).contMDiffAt.continuousAt.continuousWithinAt) hD hO
  -- the core
  have hleaf : ∀ z : Circle, T (z, 0) ∈ yGraphComponent (true, 0) := fun z => by
    have h := leafRadius_sq z
    have hz := Circle.normSq_coe z
    rw [normSq_apply] at hz
    refine ⟨?_, by simp [T, discMap_zero, aboutAxis]⟩
    simp only [T, discMap_zero, aboutAxis, zero_re, add_zero]
    simp
    linear_combination h + leafRadius z ^ 2 * hz
  have hW0 : ∀ z : Circle, ((z, 0) : Circle × ℂ) ∈ W := fun z =>
    ⟨⟨by norm_num, by simpa [discMap_zero] using leafRadius_pos z⟩, hA (hleaf z)⟩
  -- the disc
  have hone : leafRadius 1 = 3 / 4 := by
    rw [leafRadius, one_re,
      show ((1 : ℝ) ^ 2 / 16 + 3 / 16) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hslice : ∀ w : ℂ, T (1, w) = !₂[-(2 * (((discMap w).re - 3 / 2) / 2)), (discMap w).im, 0] :=
    fun w => by
      simp only [T, aboutAxis, Circle.coe_one, hone, one_re, one_im]
      ext i
      fin_cases i <;> simp
      ring
  have hball : ∀ w : ℂ, ‖w‖ ≤ 1 → w.re < 4 / 3 ∧
      (((discMap w).re - 3 / 2) / 2) ^ 2 + (discMap w).im ^ 2 ≤ 1 := fun w hw => by
    have h1 := (abs_le.1 ((abs_re_le_norm w).trans hw)).2
    have hre : w.re < 4 / 3 := by linarith
    refine ⟨hre, ?_⟩
    have hn : 0 ≤ 1 - w.re ^ 2 - w.im ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg w) hw 2
      rw [Complex.sq_norm, normSq_apply] at this
      linarith [sq w.re, sq w.im]
    have := discMap_bound hre
    have h7 : 0 ≤ 7 / 16 * (1 - w.re ^ 2 - w.im ^ 2) / (1 - 3 / 4 * w.re) ^ 2 := by positivity
    linarith
  have hW1 : ∀ w : ℂ, ‖w‖ ≤ 1 → ((1 : Circle), w) ∈ W := fun w hw => by
    obtain ⟨hre, hb⟩ := hball w hw
    refine ⟨⟨hre, ?_⟩, hB _ ?_ ?_⟩
    · show 0 < leafRadius ((1 : Circle) : ℂ) + (discMap w).re
      rw [Circle.coe_one, hone]
      nlinarith [sq_nonneg (discMap w).im]
    · rw [hslice]
      simp
      linarith
    · rw [hslice]; simp
  obtain ⟨S, hSl, hSi, hS, hS0, hS1, hSre, hScirc⟩ :=
    SlamDunk.exists_fibreSqueeze hW one_pos hW0 hW1
  let Φ : Circle × ℂ → V := T ∘ S
  have hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ Φ := fun q =>
    (hSl q).comp _ _ (hTl _ (hS q).1)
  have he : IsOpenEmbedding Φ := IsLocalHomeomorph.isOpenEmbedding_of_injective hl.isLocalHomeomorph
    fun p q e => hSi (hTi (hS p).1 (hS q).1 e)
  have hK : range (fun z : Circle => Φ (z, 0)) = yGraphComponent (true, 0) := by
    refine Subset.antisymm (range_subset_iff.2 fun z => by simpa [Φ, hS0] using hleaf z) ?_
    rintro p ⟨h1, h2⟩
    simp at h1 h2
    have hne : axisVector p ≠ 0 := fun h => by
      have a := congrArg Complex.re h
      have b := congrArg Complex.im h
      simp [axisVector] at a b
      rw [show p 0 = 9 / 4 by linarith, b] at h1
      norm_num at h1
    obtain ⟨hpos, e⟩ := aboutAxis_fromAxis hne
    set z := (fromAxis p).1
    have hp2 : (fromAxis p).2 = 0 := by
      have hρ := leafRadius_sq z
      have hz := Circle.normSq_coe z
      rw [normSq_apply] at hz
      set R := leafRadius z + (fromAxis p).2.re with hR
      have e0 : p 0 = 9 / 4 - R * (z : ℂ).re := by rw [← e]; simp [aboutAxis, R, z]
      have e2 : p 2 = R * (z : ℂ).im := by rw [← e]; simp [aboutAxis, R, z]
      rw [e0, e2] at h1
      have hR2 : R ^ 2 - (z : ℂ).re / 2 * R = 3 / 16 := by linear_combination h1 - R ^ 2 * hz
      have hpos' := leafRadius_pos z
      have hfac : (R - leafRadius z) * (R + leafRadius z - (z : ℂ).re / 2) = 0 := by
        linear_combination hR2 - hρ
      have hne' : R + leafRadius z - (z : ℂ).re / 2 ≠ 0 := by
        intro h0
        nlinarith [mul_pos hpos hpos']
      apply Complex.ext
      · have := (mul_eq_zero.1 hfac).resolve_right hne'
        simp only [R] at this
        simpa using this
      · have : p 1 = (fromAxis p).2.im := by simp [fromAxis]
        simpa [h2] using this.symm
    refine ⟨z, ?_⟩
    show T (S (z, 0)) = p
    rw [hS0, ← e]
    simp only [T, discMap_zero]
    rw [← hp2]
  have hre : ∀ z (t : ℝ), Φ (z, (t : ℂ)) 1 = 0 := fun z t => by
    have h := hSre (z, (t : ℂ)) (ofReal_im t)
    simp [Φ, T, aboutAxis, discMap, h]
  have hone' : ∀ w : ℂ, Φ (1, w) 2 = 0 := fun w => by
    have e : S (1, w) = (1, (S (1, w)).2) := Prod.ext (hS1 (1, w)) rfl
    show T (S (1, w)) 2 = 0
    rw [e, hslice]
    simp
  have hcirc : range (fun u : Circle => Φ (1, (u : ℂ))) = yGraphComponent (false, 0) := by
    have hΦ1 : ∀ u : Circle, Φ (1, (u : ℂ)) = T (1, (u : ℂ)) := fun u => by
      simp [Φ, hScirc]
    simp only [hΦ1]
    refine Subset.antisymm (range_subset_iff.2 fun u => ?_) fun p hp => ?_
    · have hre : (u : ℂ).re < 4 / 3 := (hball u (Circle.norm_coe u).le).1
      have h := discMap_bound hre
      have hu := Circle.normSq_coe u
      rw [normSq_apply] at hu
      rw [show 1 - (u : ℂ).re ^ 2 - (u : ℂ).im ^ 2 = 0 by linarith [sq (u : ℂ).re, sq (u : ℂ).im],
        mul_zero, zero_div] at h
      rw [hslice]
      refine ⟨?_, by simp⟩
      simp
      linarith
    · obtain ⟨h1, h2⟩ := hp
      simp at h1 h2
      have hlow : -2 ≤ p 0 ∧ p 0 ≤ 2 := by constructor <;> nlinarith [sq_nonneg (p 1)]
      set v : ℂ := ⟨3 / 2 - p 0, p 1⟩ with hv
      have hvpos : 0 < 1 + 3 / 4 * ((v.re - 3 / 2) / 2) := by simp [v]; linarith
      obtain ⟨hw, hw'⟩ := discMap_discMapInv hvpos
      set w := discMapInv v
      have h := discMap_bound hw
      rw [hw'] at h
      have hzero : 1 - w.re ^ 2 - w.im ^ 2 = 0 := by
        have h0 : 7 / 16 * (1 - w.re ^ 2 - w.im ^ 2) / (1 - 3 / 4 * w.re) ^ 2 = 0 := by
          rw [← h]; simp [v]; linarith
        rcases div_eq_zero_iff.1 h0 with h0 | h0
        · linarith
        · exact absurd h0 (pow_ne_zero 2 (by linarith))
      have hnorm : ‖w‖ = 1 := by
        rw [Complex.norm_def, normSq_apply, Real.sqrt_eq_one]
        linarith [sq w.re, sq w.im]
      refine ⟨⟨w, mem_sphere_zero_iff_norm.2 hnorm⟩, ?_⟩
      show T (1, w) = p
      rw [hslice, hw']
      ext i
      fin_cases i <;> simp [v, h2]
      ring
  have hrange : range Φ ⊆ O := range_subset_iff.2 fun q => (hS q).2
  rcases isOrientedTube_or_discConj (o := standardOrientation 3) he hl hK with h | h
  · exact ⟨Φ, h, hrange, hre, hone', hcirc⟩
  · have hconj : ∀ (z : Circle) (w : ℂ), discConj (z, w) = (z, starRingEnd ℂ w) := fun _ _ => rfl
    refine ⟨Φ ∘ discConj, h, (range_comp_subset_range _ _).trans hrange, fun z t => ?_,
      fun w => ?_, ?_⟩
    · rw [comp_apply, hconj, Complex.conj_ofReal]; exact hre z t
    · rw [comp_apply, hconj]; exact hone' _
    · rw [← hcirc, show (fun u : Circle => (Φ ∘ discConj) (1, (u : ℂ))) =
        (fun u : Circle => Φ (1, (u : ℂ))) ∘ Inv.inv from funext fun u => by
          simp only [comp_apply, hconj, Circle.coe_inv_eq_conj]]
      exact inv_surjective.range_comp _

end Canon.YGraphModel
