/-
The coordinate on the band of a plumbing of the sphere to a twisted torus.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PlumbedTorus.Discs
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Convex

/-!
# The band of a plumbed torus

If the sphere is plumbed to the torus with coordinate `ℓ t + 2 π i (s + k β t)`, with any radius and
any coordinate `w` on the band, then `w` is the exponential of this coordinate by the identity
theorem.  Hence the parameter is `exp (-P)`, and the argument of `w` makes `k` turns too many, so
only the untwisted torus is plumbed.

## Main results

* `FarTopology.PlumbedTorus.lt_one_of_notMem`: a radius of plumbing is less than one.
* `FarTopology.PlumbedTorus.parameter_eq`: the parameter of such a plumbing is `exp (-P)`.
* `FarTopology.PlumbedTorus.not_pinned_twist`: for `k ≠ 0` the argument of `w` is not pinned.
-/

open Set Module Metric BordismB BordismB.MarkedSurface BordismB.SphereTorus
  FarTopology.ConformalBlocks
open scoped Manifold ContDiff Topology ComplexConjugate Real

noncomputable section

namespace FarTopology.PlumbedTorus

open Manifold (FlatTorus)
open RoundSphere (pos neg)

attribute [local instance] PoleSphere.chartedSpace

variable (r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
    Module.RaySpace (EuclideanSpace ℝ (Fin 2)))
  (r' : FlatTorus 2 → Module.RaySpace (EuclideanSpace ℝ (Fin 2)))
  {k : ℤ}

/-- Discs which leave out the further point have radius less than one. -/
theorem lt_one_of_notMem {δ : ℝ}
    (h : equatorPoint ∉ preimageAt r (Sum.inl (northPoint 0 ∅ r)) (closedBall 0 δ)) : δ < 1 := by
  by_contra hδ
  refine h ?_
  show equatorPoint ∈ (sphereCoord r _).source ∩ sphereCoord r _ ⁻¹' closedBall 0 δ
  rw [sphereCoord_north]
  refine ⟨equatorPoint_mem_source pos, mem_closedBall_zero_iff.2 ?_⟩
  rw [chart_equatorPoint, norm_one]
  exact not_lt.1 hδ

/-- The open strip of the coordinate over `a < t < b`. -/
def strip (a b : ℝ) : Set ℂ :=
  {ζ | potential a < ζ.re ∧ ζ.re < potential b}

/-- The strip is open. -/
theorem isOpen_strip (a b : ℝ) : IsOpen (strip a b) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

/-- The strip is connected. -/
theorem isPreconnected_strip (a b : ℝ) : IsPreconnected (strip a b) :=
  ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).isPreconnected

/-- A point of the strip over `(a, b)` comes from a point with `t` in `(a, b)`. -/
theorem symm_mem_Ioo {a b : ℝ} {ζ : ℂ} (h : ζ ∈ strip a b) :
    ((cylinder k).symm ζ) 0 ∈ Ioo a b := by
  have hr : potential (((cylinder k).symm ζ) 0) = ζ.re := by
    conv_rhs => rw [← (cylinder k).apply_symm_apply ζ, cylinder_apply]
    simp
  exact ⟨strictMono_potential.lt_iff_lt.1 (hr.symm ▸ h.1),
    strictMono_potential.lt_iff_lt.1 (hr.symm ▸ h.2)⟩

/-- The coordinate of a point with `t` in `(a, b)` lies in the strip over `(a, b)`. -/
theorem cylinder_mem_strip {a b : ℝ} {z : EuclideanSpace ℝ (Fin 2)} (h : z 0 ∈ Ioo a b) :
    cylinder k z ∈ strip a b := by
  have hr : (cylinder k z).re = potential (z 0) := by simp [cylinder_apply]
  exact ⟨hr ▸ strictMono_potential h.1, hr ▸ strictMono_potential h.2⟩

/-- A function on the torus, holomorphic for the twisted structure, read in the coordinate. -/
theorem differentiableAt_comp_cylinder {f : FlatTorus 2 → ℂ} {ζ : ℂ}
    (h : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := (torusStructure k).Curve) f
      (FlatTorus.proj ((cylinder k).symm ζ))) :
    DifferentiableAt ℂ (fun η => f (FlatTorus.proj ((cylinder k).symm η))) ζ := by
  let := chartedSpace k
  have := isManifold (k := k)
  set z := (cylinder k).symm ζ
  have he : ⇑(torusChart k z).symm = fun η => FlatTorus.proj ((cylinder k).symm η) :=
    funext fun _ =>
      congrFun (Manifold.FlatTorus.isLocalHomeomorph_proj.localInverseAt_symm z) _
  have hmem : ζ ∈ (torusChart k z).target := by
    simpa only [torusChart_proj, z, Homeomorph.apply_symm_apply] using
      (torusChart k z).map_source (proj_mem_torusChart_source z)
  have hs := ((contMDiffOn_symm_of_mem_maximalAtlas (mem_maximalAtlas (k := k) z)).contMDiffAt
    ((torusChart k z).open_target.mem_nhds hmem)).mdifferentiableAt (by simp)
  rw [he] at hs
  exact mdifferentiableAt_iff_differentiableAt.1 (h.comp ζ hs)

variable {δ ρ : ℝ}

/-- The collapse is holomorphic off the discs, so there `u` is the exponential of the
coordinate. -/
theorem chart_collapse_eq_exp {a b : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b) (hb₁ : b < 1)
    (hhol : ∀ y, collapse y ∉
        preimageAt r (Sum.inl (northPoint 0 ∅ r)) (closedBall 0 a) ∪
          preimageAt r (Sum.inl (southPoint 0 ∅ r)) (closedBall 0 b) →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := (torusStructure k).Curve)
        (M' := (sphereCurve r).complexStructure.Curve) collapse y)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z 0 ∈ Ioo (level a) (1 - level b)) :
    PoleSphere.chart pos (collapse (FlatTorus.proj z)) = Complex.exp (cylinder k z) := by
  have hl := level_lt_half ha₁
  have hl' := level_lt_half hb₁
  have hl0 := level_pos ha₀
  have hl0' := level_pos hb₀
  have hdiff : DifferentiableOn ℂ
      (fun η => PoleSphere.chart pos (collapse (FlatTorus.proj ((cylinder k).symm η))))
      (strip (level a) (1 - level b)) := by
    intro η hη
    obtain ⟨ha, hb⟩ := symm_mem_Ioo (k := k) hη
    set v := (cylinder k).symm η
    have hf : FlatTorus.lift (FlatTorus.proj v) 0 = v 0 := by
      rw [lift_proj_apply, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]
    have hout : collapse (FlatTorus.proj v) ∉
        preimageAt r (Sum.inl (northPoint 0 ∅ r)) (closedBall 0 a) ∪
          preimageAt r (Sum.inl (southPoint 0 ∅ r)) (closedBall 0 b) := by
      rintro (h | h)
      · replace h := (mem_preimage_north r).1 h
        rw [mem_closedBall_zero_iff, norm_chart_collapse, hf] at h
        exact not_lt.2 h ((lt_radius_iff (by linarith) (by linarith)).2 ha)
      · obtain ⟨hne, h⟩ := (mem_preimage_south r).1 h
        rw [mem_closedBall_zero_iff, norm_chart_neg_collapse hne, hf, inv_le_comm₀
          (radius_pos (by linarith) (by linarith)) hb₀] at h
        rw [← level_inv hb₀,
          ← radius_lt_iff (t := v 0) (by linarith) (by linarith [level_inv hb₀])] at hb
        exact not_lt.2 h hb
    let := chartedSpace k
    have := PoleSphere.isManifold
    have hc : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (PoleSphere.chart pos) (collapse (FlatTorus.proj v)) :=
      ((contMDiffOn_of_mem_maximalAtlas (PoleSphere.mem_maximalAtlas pos)).contMDiffAt
        ((PoleSphere.chart pos).open_source.mem_nhds (collapse_mem_source _))).mdifferentiableAt
          (by simp)
    exact (differentiableAt_comp_cylinder (k := k)
      (hc.comp _ (hhol _ hout))).differentiableWithinAt
  have hmid : (cylinder k) !₂[1 / 2, 0] = 0 := cylinder_mid
  have h0 : (0 : ℂ) ∈ strip (level a) (1 - level b) :=
    hmid ▸ cylinder_mem_strip (by constructor <;> simp <;> linarith)
  have hnear : (fun η => PoleSphere.chart pos (collapse (FlatTorus.proj ((cylinder k).symm η))))
      =ᶠ[𝓝 0] Complex.exp := by
    have h1 : radius (1 / 2) = 1 := by
      rw [radius, show π * (1 / 2) = π / 2 by ring]
      simp
    have hev := eventually_collapse_eq (k := k) (z := !₂[1 / 2, 0]) (by norm_num) (by norm_num)
      (show 3 / 8 < radius (1 / 2) by rw [h1]; norm_num)
      (show radius (1 / 2) < 8 / 3 by rw [h1]; norm_num)
    have hs : (cylinder k).symm 0 = !₂[1 / 2, 0] := (cylinder k).symm_apply_eq.2 hmid.symm
    have hcont : ContinuousAt (fun η => FlatTorus.proj ((cylinder k).symm η)) 0 :=
      (FlatTorus.continuous_proj.comp (cylinder k).symm.continuous).continuousAt
    have ht : ∀ᶠ η in 𝓝 (0 : ℂ), η ∈ (torusChart k !₂[1 / 2, 0]).target := by
      refine (torusChart k _).open_target.mem_nhds ?_
      simpa only [torusChart_proj, hmid] using
        (torusChart k !₂[1 / 2, 0]).map_source (proj_mem_torusChart_source _)
    have hev' : ∀ᶠ η in 𝓝 (0 : ℂ),
        PoleSphere.chart pos (collapse (FlatTorus.proj ((cylinder k).symm η))) =
          Complex.exp (torusChart k !₂[1 / 2, 0] (FlatTorus.proj ((cylinder k).symm η))) :=
      hcont.eventually
        (p := fun q => PoleSphere.chart pos (collapse q) =
          Complex.exp (torusChart k !₂[1 / 2, 0] q)) (by
          show ∀ᶠ q in 𝓝 (FlatTorus.proj ((cylinder k).symm 0)), _
          rw [hs]; exact hev)
    filter_upwards [hev', ht] with η hη htη
    rw [hη]
    congr 1
    have h2 := (torusChart k !₂[1 / 2, 0]).right_inv htη
    rwa [show (torusChart k !₂[1 / 2, 0]).symm η = FlatTorus.proj ((cylinder k).symm η) from
      congrFun (Manifold.FlatTorus.isLocalHomeomorph_proj.localInverseAt_symm _) _] at h2
  have heq := (hdiff.analyticOnNhd (isOpen_strip _ _)).eqOn_of_preconnected_of_eventuallyEq
    (Complex.differentiable_exp.differentiableOn.analyticOnNhd (isOpen_strip _ _))
    (isPreconnected_strip _ _) h0 hnear (cylinder_mem_strip (k := k) hz)
  simpa only [Homeomorph.symm_apply_apply] using heq

/-- A function holomorphic on the band which is the exponential of the coordinate on the collar
`level ρ < t < level δ` is this exponential on all of the band. -/
theorem eq_exp_of_collar (hρ : 0 < ρ) (hρδ : ρ < δ) (hδ' : δ < 1) {w : FlatTorus 2 → ℂ}
    (hw : (torusStructure k).IsHolomorphicOn w (collapse ⁻¹'
      (preimageAt r (Sum.inl (northPoint 0 ∅ r)) (ball 0 δ) ∪
        preimageAt r (Sum.inl (southPoint 0 ∅ r)) (ball 0 δ))))
    (hp : ∀ v : EuclideanSpace ℝ (Fin 2), v 0 ∈ Ioo (level ρ) (level δ) →
      w (FlatTorus.proj v) = Complex.exp (cylinder k v))
    {z : EuclideanSpace ℝ (Fin 2)} (hz : |z 0| < level δ) :
    w (FlatTorus.proj z) = Complex.exp (cylinder k z) := by
  have hδ := hρ.trans hρδ
  have hdiff : DifferentiableOn ℂ (fun η => w (FlatTorus.proj ((cylinder k).symm η)))
      (strip (-level δ) (level δ)) := fun η hη =>
    (differentiableAt_comp_cylinder (hw _ ((band_iff r hδ hδ' _).2
      ⟨_, abs_lt.2 (symm_mem_Ioo (k := k) hη), rfl⟩))).differentiableWithinAt
  have hmono : level ρ < level δ := mul_lt_mul_of_pos_left
    (Real.arctan_lt_arctan_iff.2 hρδ) (div_pos two_pos Real.pi_pos)
  have hl1 := level_pos hρ
  set t₁ := (level ρ + level δ) / 2 with ht₁
  have h0 : cylinder k !₂[t₁, 0] ∈ strip (-level δ) (level δ) :=
    cylinder_mem_strip (by constructor <;> simp [ht₁] <;> linarith)
  have hnear : (fun η => w (FlatTorus.proj ((cylinder k).symm η)))
      =ᶠ[𝓝 (cylinder k !₂[t₁, 0])] Complex.exp := by
    filter_upwards [(isOpen_strip (level ρ) (level δ)).mem_nhds
      (cylinder_mem_strip (k := k) (z := !₂[t₁, 0]) (by constructor <;> simp [ht₁] <;> linarith))]
      with η hη
    rw [hp _ (symm_mem_Ioo (k := k) hη), Homeomorph.apply_symm_apply]
  have heq := (hdiff.analyticOnNhd (isOpen_strip _ _)).eqOn_of_preconnected_of_eventuallyEq
    (Complex.differentiable_exp.differentiableOn.analyticOnNhd (isOpen_strip _ _))
    (isPreconnected_strip _ _) h0 hnear (cylinder_mem_strip (k := k) (abs_lt.1 hz))
  simpa only [Homeomorph.symm_apply_apply] using heq

/-- A point of the collar collapses into the north disc. -/
theorem collapse_mem_collar (hρ : 0 < ρ) (hρδ : ρ < δ) (hδ' : δ < 1) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v 0 ∈ Ioo (level ρ) (level δ)) :
    collapse (FlatTorus.proj v) ∈
      preimageAt r (Sum.inl (northPoint 0 ∅ r)) (ball 0 δ \ closedBall 0 ρ) := by
  have hδ := hρ.trans hρδ
  have hl := level_lt_half hδ'
  have hl1 := level_pos hρ
  obtain ⟨ha, hb⟩ := hv
  have hf : FlatTorus.lift (FlatTorus.proj v) 0 = v 0 := by
    rw [lift_proj_apply, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]
  refine (mem_preimage_north r).2 ⟨?_, ?_⟩
  · rw [mem_ball_zero_iff, norm_chart_collapse, hf, radius_lt_iff (by linarith) (by linarith)]
    exact hb
  · rw [mem_closedBall_zero_iff, norm_chart_collapse, hf, not_le,
      lt_radius_iff (by linarith) (by linarith)]
    exact ha

/-- The coordinate on the band is the exponential of the coordinate. -/
theorem band_eq_exp (hρ : 0 < ρ) (hρδ : ρ < δ) (hδ' : δ < 1) {w : FlatTorus 2 → ℂ}
    (hhol : ∀ y, collapse y ∉
        preimageAt r (Sum.inl (northPoint 0 ∅ r)) (closedBall 0 ρ) ∪
          preimageAt r (Sum.inl (southPoint 0 ∅ r)) (closedBall 0 ρ) →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := (torusStructure k).Curve)
        (M' := (sphereCurve r).complexStructure.Curve) collapse y)
    (hw : (torusStructure k).IsHolomorphicOn w (collapse ⁻¹'
      (preimageAt r (Sum.inl (northPoint 0 ∅ r)) (ball 0 δ) ∪
        preimageAt r (Sum.inl (southPoint 0 ∅ r)) (ball 0 δ))))
    (hp : ∀ y, collapse y ∈
        preimageAt r (Sum.inl (northPoint 0 ∅ r)) (ball 0 δ \ closedBall 0 ρ) →
      w y = (sphereCurve r).coord (Sum.inl (northPoint 0 ∅ r)) (collapse y))
    {z : EuclideanSpace ℝ (Fin 2)} (hz : |z 0| < level δ) :
    w (FlatTorus.proj z) = Complex.exp (cylinder k z) := by
  have hδ := hρ.trans hρδ
  refine eq_exp_of_collar r hρ hρδ hδ' hw (fun v hv => ?_) hz
  have hl := level_lt_half hδ'
  have hl' := level_lt_half (show ρ < 1 by linarith)
  rw [hp _ (collapse_mem_collar r hρ hρδ hδ' hv)]
  show sphereCoord r _ (collapse (FlatTorus.proj v)) = _
  rw [sphereCoord_north, chart_collapse_eq_exp r hρ (by linarith) hρ (by linarith) hhol
    ⟨hv.1, by linarith [hv.2]⟩]

/-- The parameter of a plumbing to the torus is `exp (-P)`, whatever the twist. -/
theorem parameter_eq (hρ : 0 < ρ) (hρδ : ρ < δ) (hδ' : δ < 1) {t : ℝ} {w : FlatTorus 2 → ℂ}
    (hhol : ∀ y, collapse y ∉
        preimageAt r (Sum.inl (northPoint 0 ∅ r)) (closedBall 0 ρ) ∪
          preimageAt r (Sum.inl (southPoint 0 ∅ r)) (closedBall 0 ρ) →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := (torusStructure k).Curve)
        (M' := (sphereCurve r).complexStructure.Curve) collapse y)
    (hw : (torusStructure k).IsHolomorphicOn w (collapse ⁻¹'
      (preimageAt r (Sum.inl (northPoint 0 ∅ r)) (ball 0 δ) ∪
        preimageAt r (Sum.inl (southPoint 0 ∅ r)) (ball 0 δ))))
    (hp : ∀ y, collapse y ∈
        preimageAt r (Sum.inl (northPoint 0 ∅ r)) (ball 0 δ \ closedBall 0 ρ) →
      w y = (sphereCurve r).coord (Sum.inl (northPoint 0 ∅ r)) (collapse y))
    (hq : ∀ y, collapse y ∈
        preimageAt r (Sum.inl (southPoint 0 ∅ r)) (ball 0 δ \ closedBall 0 ρ) →
      w y = t / (sphereCurve r).coord (Sum.inl (southPoint 0 ∅ r)) (collapse y)) :
    t = parameter := by
  have hδ := hρ.trans hρδ
  have hl := level_lt_half hδ'
  have hl1 := level_pos hρ
  have hmono : level ρ < level δ := mul_lt_mul_of_pos_left
    (Real.arctan_lt_arctan_iff.2 hρδ) (div_pos two_pos Real.pi_pos)
  set t₁ := (level ρ + level δ) / 2 with ht₁
  set z : EuclideanSpace ℝ (Fin 2) := !₂[1 - t₁, 0]
  have hz0 : z 0 = 1 - t₁ := rfl
  have hf : FlatTorus.lift (FlatTorus.proj z) 0 = z 0 := by
    rw [lift_proj_apply, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]
  have hne : FlatTorus.lift (FlatTorus.proj z) 0 ≠ 0 := by linarith
  have hpos : 0 < radius (z 0) := radius_pos (by linarith) (by linarith)
  have hmem : collapse (FlatTorus.proj z) ∈
      preimageAt r (Sum.inl (southPoint 0 ∅ r)) (ball 0 δ \ closedBall 0 ρ) := by
    refine (mem_preimage_south r).2 ⟨hne, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_chart_neg_collapse hne, hf, inv_lt_comm₀ hpos hδ,
        lt_radius_iff (by linarith) (by linarith), level_inv hδ]
      linarith
    · rw [mem_closedBall_zero_iff, norm_chart_neg_collapse hne, hf, not_le,
        lt_inv_comm₀ hρ hpos, radius_lt_iff (by linarith) (by linarith), level_inv hρ]
      linarith
  have e1 : w (FlatTorus.proj z) = Complex.exp (cylinder k z) * (t : ℂ) := by
    rw [hq _ hmem]
    show (t : ℂ) / sphereCoord r _ (collapse (FlatTorus.proj z)) = _
    rw [sphereCoord_south, chart_neg_eq_inv (collapse_mem_source _)
        (collapse_mem_neg_source.2 hne),
      chart_collapse_eq_exp r hρ (by linarith) hρ (by linarith) hhol
        ⟨by linarith, by linarith⟩, div_inv_eq_mul, mul_comm]
  set z' : EuclideanSpace ℝ (Fin 2) := !₂[-t₁, 0]
  have hp' : FlatTorus.proj z' = FlatTorus.proj z := by
    rw [FlatTorus.proj_eq_proj_iff]
    intro i
    fin_cases i
    exacts [⟨1, by simp [z, z']⟩, ⟨0, by simp [z, z']⟩]
  have e2 : w (FlatTorus.proj z) = Complex.exp (cylinder k z) * (parameter : ℂ) := by
    rw [← hp', band_eq_exp r hρ hρδ hδ' hhol hw hp (abs_lt.2 ⟨by simp [z']; linarith,
      by simp [z']; linarith⟩)]
    have hz' : cylinder k z = cylinder k z' + (period : ℂ) + (k : ℂ) * (2 * π * Complex.I) := by
      simp only [cylinder_apply, z, z']
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show 1 - t₁ = -t₁ + 1 by ring, potential_add_one, twist_add_one]
      push_cast
      ring
    rw [hz', Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, parameter,
      Real.exp_neg, Complex.exp_add]
    push_cast
    field_simp [Complex.exp_ne_zero]
  exact_mod_cast mul_left_cancel₀ (Complex.exp_ne_zero _) (e1.symm.trans e2)

/-- An integer and one half lies strictly inside an interval of length one with integer ends. -/
theorem exists_twist_eq (hk : k ≠ 0) {a b : ℝ} (hab : a < b) (ha : ∃ n : ℤ, k * twist a = n)
    (hb : ∃ n : ℤ, k * twist b = n) (hlt : twist a < twist b) :
    ∃ c ∈ Ioo a b, ∃ n : ℤ, (k : ℝ) * twist c = n + 1 / 2 := by
  obtain ⟨m, hm⟩ := ha
  obtain ⟨n, hn⟩ := hb
  have hcont : Continuous fun t => (k : ℝ) * twist t :=
    continuous_const.mul contDiff_twist.continuous
  have hne : m ≠ n := by
    rintro rfl
    exact hlt.ne (mul_left_cancel₀ (Int.cast_ne_zero.2 hk) (hm.trans hn.symm))
  rcases hne.lt_or_gt with h | h
  · have h' : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
    obtain ⟨c, hc, he⟩ := intermediate_value_Ioo hab.le hcont.continuousOn
      (show (m : ℝ) + 1 / 2 ∈ Ioo (k * twist a) (k * twist b) from
        ⟨by rw [hm]; linarith, by rw [hn]; linarith⟩)
    exact ⟨c, hc, m, he⟩
  · have h' : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
    obtain ⟨c, hc, he⟩ := intermediate_value_Ioo' hab.le hcont.continuousOn
      (show (n : ℝ) + 1 / 2 ∈ Ioo (k * twist b) (k * twist a) from
        ⟨by rw [hn]; linarith, by rw [hm]; linarith⟩)
    exact ⟨c, hc, n, he⟩

/-- The twist increases strictly across `0`. -/
theorem twist_lt_of_bump {a b : ℝ} (ha : a < 0) (hb : 0 < b) : twist a < twist b := by
  have hint := fun x y => contDiff_bump.continuous.intervalIntegrable
    (μ := MeasureTheory.volume) x y
  have h : 0 < ∫ x in a..b, bump x :=
    intervalIntegral.integral_pos (ha.trans hb) contDiff_bump.continuous.continuousOn
      (fun x _ => sub_nonneg.2 (Real.smoothTransition.le_one _))
      ⟨0, ⟨ha.le, hb.le⟩, by simp [bump, Real.smoothTransition.zero]⟩
  rw [twist, twist, div_lt_div_iff_of_pos_right bumpMass_pos]
  linarith [intervalIntegral.integral_add_adjacent_intervals (hint (1 / 2) a) (hint a b)]

/-- Outside the discs the twist is a whole number of turns. -/
theorem exists_intCast_of_exp_eq {z : EuclideanSpace ℝ (Fin 2)} (h0 : 0 < z 0) (h1 : z 0 < 1)
    (h : PoleSphere.chart pos (collapse (FlatTorus.proj z)) = Complex.exp (cylinder k z)) :
    ∃ n : ℤ, k * twist (z 0) = n := by
  have hsph : collapse (FlatTorus.proj z) = sphPt z := by
    rw [collapse_proj, Int.fract_eq_self.2 ⟨h0.le, h1⟩]
    congr 1
    ext i
    fin_cases i <;> rfl
  rw [hsph, chart_sphPt, cylinder_apply, Complex.exp_add, ← Complex.ofReal_exp] at h
  have hn := congrArg norm h
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_real, Complex.norm_real, mul_one, mul_one,
    Real.norm_of_nonneg (radius_pos h0 h1).le, Real.norm_of_nonneg (Real.exp_pos _).le] at hn
  rw [hn] at h
  obtain ⟨n, hn'⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (mul_left_cancel₀ (by exact_mod_cast (Real.exp_pos _).ne') h)
  refine ⟨-n, ?_⟩
  have him := congrArg Complex.im hn'
  simp at him
  push_cast
  nlinarith [Real.pi_pos]

/-- On the twisted torus the argument of the coordinate on the band is not pinned. -/
theorem not_pinned_twist (hk : k ≠ 0) (hρ : 0 < ρ) (hρδ : ρ < δ) (hδ' : δ < 1)
    {w : FlatTorus 2 → ℂ}
    (hhol : ∀ y, collapse y ∉
        preimageAt r (Sum.inl (northPoint 0 ∅ r)) (closedBall 0 ρ) ∪
          preimageAt r (Sum.inl (southPoint 0 ∅ r)) (closedBall 0 ρ) →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := (torusStructure k).Curve)
        (M' := (sphereCurve r).complexStructure.Curve) collapse y)
    (hw : (torusStructure k).IsHolomorphicOn w (collapse ⁻¹'
      (preimageAt r (Sum.inl (northPoint 0 ∅ r)) (ball 0 δ) ∪
        preimageAt r (Sum.inl (southPoint 0 ∅ r)) (ball 0 δ))))
    (hp : ∀ y, collapse y ∈
        preimageAt r (Sum.inl (northPoint 0 ∅ r)) (ball 0 δ \ closedBall 0 ρ) →
      w y = (sphereCurve r).coord (Sum.inl (northPoint 0 ∅ r)) (collapse y)) :
    ¬((∀ y ∉ range seam,
      (collapse y ∈ preimageAt r (Sum.inl (northPoint 0 ∅ r)) (ball 0 δ) →
        w y * conj ((sphereCurve r).coord (Sum.inl (northPoint 0 ∅ r)) (collapse y)) ∈
          Complex.slitPlane) ∧
      (collapse y ∈ preimageAt r (Sum.inl (southPoint 0 ∅ r)) (ball 0 δ) →
        w y * (sphereCurve r).coord (Sum.inl (southPoint 0 ∅ r)) (collapse y) ∈
          Complex.slitPlane)) ∧
      ∀ (v : EuclideanSpace ℝ (Fin 2)) (hv : v ≠ 0), w (seam (rayOfNeZero ℝ v hv)) *
        conj (coordinateDifferential ((sphereCurve r).coord (Sum.inl (northPoint 0 ∅ r))) north v) ∈
          Complex.slitPlane) := by
  have hδ := hρ.trans hρδ
  rintro ⟨hpin, hseam⟩
  have hl := level_lt_half hδ'
  have hl1 := level_pos hρ
  have hmono : level ρ < level δ := mul_lt_mul_of_pos_left
    (Real.arctan_lt_arctan_iff.2 hρδ) (div_pos two_pos Real.pi_pos)
  set t₁ := (level ρ + level δ) / 2 with ht₁
  have hint : ∀ s ∈ Ioo (level ρ) (1 - level ρ), ∃ n : ℤ, k * twist s = n := fun s hs =>
    exists_intCast_of_exp_eq (z := !₂[s, 0]) (by simp; linarith [hs.1]) (by simp; linarith [hs.2])
      (chart_collapse_eq_exp r hρ (by linarith) hρ (by linarith) hhol
        (by simpa using hs))
  have hb := hint t₁ ⟨by linarith, by linarith⟩
  have ha : ∃ n : ℤ, k * twist (-t₁) = n := by
    obtain ⟨n, hn⟩ := hint (1 - t₁) ⟨by linarith, by linarith⟩
    refine ⟨n - k, ?_⟩
    rw [show 1 - t₁ = -t₁ + 1 by ring, twist_add_one, mul_add, mul_one] at hn
    push_cast
    linarith
  obtain ⟨c, ⟨hca, hcb⟩, n, hn⟩ := exists_twist_eq hk (by linarith) ha hb
    (twist_lt_of_bump (by linarith) (by linarith))
  set z : EuclideanSpace ℝ (Fin 2) := !₂[c, 0]
  have hzc : z 0 = c := rfl
  have hz : |z 0| < level δ := abs_lt.2 ⟨by linarith, by linarith⟩
  have hwz : w (FlatTorus.proj z) = -(Real.exp (potential c) : ℂ) := by
    rw [band_eq_exp r hρ hρδ hδ' hhol hw hp hz, cylinder_apply, Complex.exp_add,
      ← Complex.ofReal_exp, hzc, show z 1 = 0 from rfl, zero_add, hn,
      show (((2 * π * ((n : ℝ) + 1 / 2) : ℝ) : ℂ) * Complex.I) =
        (n : ℂ) * (2 * π * Complex.I) + π * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]
    ring
  have hneg : ∀ x : ℝ, 0 < x → (-(x : ℂ)) ∉ Complex.slitPlane := fun x hx h => by
    rw [Complex.mem_slitPlane_iff] at h
    simp at h
    linarith
  rcases lt_trichotomy c 0 with hc | hc | hc
  · have hf : FlatTorus.lift (FlatTorus.proj z) 0 = c + 1 := by
      rw [lift_proj_apply, hzc]
      exact Int.fract_eq_iff.2 ⟨by linarith, by linarith, -1, by push_cast; ring⟩
    have hne : FlatTorus.lift (FlatTorus.proj z) 0 ≠ 0 := by rw [hf]; linarith
    have hpos : 0 < radius (c + 1) := radius_pos (by linarith) (by linarith)
    have hmem := (mem_preimage_south r (U := ball 0 δ)).2 ⟨hne, by
      rw [mem_ball_zero_iff, norm_chart_neg_collapse hne, hf, inv_lt_comm₀ hpos hδ,
        lt_radius_iff (by linarith) (by linarith), level_inv hδ]
      linarith⟩
    have h : w (FlatTorus.proj z) * sphereCoord r (Sum.inl (southPoint 0 ∅ r))
        (collapse (FlatTorus.proj z)) ∈ Complex.slitPlane :=
      (hpin _ fun e => hne (range_seam.subset (e : FlatTorus.proj z ∈ range seam))).2 hmem
    rw [sphereCoord_south, chart_neg_eq_inv (collapse_mem_source _)
      (collapse_mem_neg_source.2 hne), collapse, chart_sphPt, hf, hwz, lift_proj_apply,
      show z 1 = 0 from rfl, Int.fract_zero] at h
    refine hneg (Real.exp (potential c) * (radius (c + 1))⁻¹)
      (mul_pos (Real.exp_pos _) (inv_pos.2 hpos)) ?_
    convert h using 1
    simp
  · subst hc
    have h : w (seam (rayOfNeZero ℝ (northFrame (polar 1 0))
          (northFrame.map_ne_zero_iff.2 (polar_one_ne_zero 0)))) *
        conj (coordinateDifferential (sphereCoord r (Sum.inl (northPoint 0 ∅ r))) north
          (northFrame (polar 1 0))) ∈ Complex.slitPlane :=
      hseam (northFrame (polar 1 0)) (northFrame.map_ne_zero_iff.2 (polar_one_ne_zero 0))
    have hs : seam (rayOfNeZero ℝ (northFrame (polar 1 0))
        (northFrame.map_ne_zero_iff.2 (polar_one_ne_zero 0))) = FlatTorus.proj z := by
      rw [show rayOfNeZero ℝ (northFrame (polar 1 0))
        (northFrame.map_ne_zero_iff.2 (polar_one_ne_zero 0)) =
          Module.Ray.map northFrame (planeRay 0) from rfl, seam_rayMap_planeRay, polarTorus]
      simp [z]
    rw [hs, sphereCoord_north, differential_north, hwz] at h
    refine hneg (Real.exp (potential 0) / 2) (by positivity) ?_
    convert h using 1
    simp [planeCoordinate_apply, polar, Complex.conj_ofNat]
    ring
  · have hf : FlatTorus.lift (FlatTorus.proj z) 0 = c := by
      rw [lift_proj_apply, hzc, Int.fract_eq_self.2 ⟨hc.le, by linarith⟩]
    have hmem := (mem_preimage_north r (U := ball 0 δ) (y := FlatTorus.proj z)).2 (by
      rw [mem_ball_zero_iff, norm_chart_collapse, hf, radius_lt_iff hc.le (by linarith)]
      linarith)
    have h : w (FlatTorus.proj z) * conj (sphereCoord r (Sum.inl (northPoint 0 ∅ r))
        (collapse (FlatTorus.proj z))) ∈ Complex.slitPlane :=
      (hpin _ fun e => hc.ne'
        (hf.symm.trans (range_seam.subset (e : FlatTorus.proj z ∈ range seam)))).1 hmem
    rw [sphereCoord_north, collapse, chart_sphPt, hf, hwz, lift_proj_apply,
      show z 1 = 0 from rfl, Int.fract_zero] at h
    refine hneg (Real.exp (potential c) * radius c)
      (mul_pos (Real.exp_pos _) (radius_pos hc (by linarith))) ?_
    convert h using 1
    simp

end FarTopology.PlumbedTorus

end
