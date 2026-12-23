/-
The end of a curve at a marked point, read by its distance from the point in a chart.
-/
import Canon.Lemmas.Analysis.RadialGerm
import Canon.Lemmas.Skein.EdgeClass.Coord

/-!
# Germs of curves at a marked point

In the coordinates of a half-disc chart at a boundary point `p`, an immersed curve which starts
at `p` and goes into the interior is `t • q t` for a smooth `q`.  On a short interval its
distance from the origin has positive derivative, and the tangent of half its angle is a
continuous function of the distance with values in `(-1, 1)`.

## Main results

* `Skein.EdgeClass.exists_contDiffOn_coord`: the start of an immersed curve in the chart;
* `Skein.EdgeClass.IsGerm`: the data of such an end;
* `Skein.EdgeClass.exists_isGerm`: every end has them.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.EdgeClass

open HalfPlaneBand

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- The distance from the origin of the germ `t • q t`. -/
def radius (q : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ := t * ‖q t‖

/-- The curve `γ` is near `0`, in the chart `ψ` with coordinates `z`, the germ `t • q t` on
`[0, w]`, and its slope is the function `G` of its distance from the origin. -/
structure IsGerm (ψ : EuclideanHalfSpace 2 → S) (z : S → EuclideanSpace ℝ (Fin 2)) (γ : ℝ → S)
    (q : ℝ → EuclideanSpace ℝ (Fin 2)) (G : ℝ → ℝ) (w : ℝ) : Prop where
  pos : 0 < w
  le : w ≤ 1 / 8
  smooth : ContDiffOn ℝ ∞ q (Icc 0 w)
  mem : ∀ t ∈ Icc 0 w, γ t ∈ ψ '' {x | ∀ k, |x.val k| < 2}
  eq : ∀ t ∈ Icc 0 w, z (γ t) = t • q t ∧ q t ∈ HalfPolar.domain
  deriv_pos : ∀ t ∈ Icc 0 w, 0 < derivWithin (radius q) (Icc 0 w) t
  mono : StrictMonoOn (radius q) (Icc 0 w)
  continuous : ContinuousOn G (Ioc 0 (radius q w))
  slope_eq : ∀ t ∈ Ioc 0 w, HalfPolar.slope (q t) = G (radius q t) ∧ |HalfPolar.slope (q t)| < 1
  surj : ∀ r ∈ Icc 0 (radius q w), ∃ t ∈ Icc 0 w, radius q t = r

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The coordinates of a germ lie at the distance `radius q t`. -/
theorem IsGerm.norm_eq {ψ : EuclideanHalfSpace 2 → S} {z : S → EuclideanSpace ℝ (Fin 2)}
    {γ : ℝ → S} {q : ℝ → EuclideanSpace ℝ (Fin 2)} {G : ℝ → ℝ} {w : ℝ}
    (h : IsGerm ψ z γ q G w) {t : ℝ} (ht : t ∈ Icc 0 w) : ‖z (γ t)‖ = radius q t := by
  rw [(h.eq t ht).1, norm_smul, Real.norm_of_nonneg ht.1, radius]

variable {o : Manifold.Orientation (𝓡∂ 2) S} {ψ : EuclideanHalfSpace 2 → S}
  {z : S → EuclideanSpace ℝ (Fin 2)} {p : S}

/-- **The start of a curve in the chart.**  An immersed curve which starts at the centre of the chart
stays in the chart for a short time.  There its coordinates are smooth, and they start with a
velocity which is not zero. -/
theorem exists_contDiffOn_coord (hψ : IsOrientedHalfDisc o ψ) (h0 : ψ 0 = p)
    (hW : IsOpen (ψ '' {x | ∀ k, |x.val k| < 2}))
    (hz : ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ z (ψ '' {x | ∀ k, |x.val k| < 2}))
    (hzψ : ∀ x : EuclideanHalfSpace 2, (∀ k, |x.val k| < 2) → z (ψ x) = x.val)
    (hzW : ∀ y ∈ ψ '' {x | ∀ k, |x.val k| < 2}, 0 ≤ z y 0 ∧ ψ (pt (z y 0) (z y 1)) = y ∧
      (y ∈ (𝓡∂ 2).boundary S ↔ z y 0 = 0))
    {γ : ℝ → S} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1)) (hγ0 : γ 0 = p)
    (hγ' : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) 0 ≠ 0) :
    ∃ w > 0, w ≤ 1 / 8 ∧ (∀ t ∈ Icc (0 : ℝ) w, γ t ∈ ψ '' {x | ∀ k, |x.val k| < 2}) ∧
      ContDiffOn ℝ ∞ (fun t => z (γ t)) (Icc 0 w) ∧ z (γ 0) = 0 ∧
      derivWithin (fun t => z (γ t)) (Icc 0 w) 0 ≠ 0 := by
  set W := ψ '' {x | ∀ k, |x.val k| < 2}
  have hpW : p ∈ W := ⟨0, fun k => by show |(0 : ℝ)| < 2; norm_num, h0⟩
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨w₀, hw₀, hw₀8, hmem⟩ : ∃ w₀ > 0, w₀ ≤ 1 / 8 ∧ ∀ t ∈ Icc (0 : ℝ) w₀, γ t ∈ W := by
    have hev : ∀ᶠ t in 𝓝[≥] (0 : ℝ), γ t ∈ W := by
      rw [← nhdsWithin_Icc_eq_nhdsGE zero_lt_one]
      exact (hγ.continuousOn 0 h00) (hW.mem_nhds (hγ0 ▸ hpW))
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 hev
    exact ⟨min u (1 / 8), lt_min hu (by norm_num), min_le_right _ _,
      fun t ht => hsub ⟨ht.1, ht.2.trans (min_le_left _ _)⟩⟩
  have hsub01 : Icc (0 : ℝ) w₀ ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (by linarith)
  set c : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => z (γ t) with hc
  have hcs : ContDiffOn ℝ ∞ c (Icc 0 w₀) :=
    contMDiffOn_iff_contDiffOn.1 (hz.comp (hγ.mono hsub01) fun t ht => hmem t ht)
  have hc0 : c 0 = 0 := by
    show z (γ 0) = 0
    rw [hγ0, ← h0, hzψ 0 fun k => by show |(0 : ℝ)| < 2; norm_num]
    rfl
  have hpos : ∀ t ∈ Icc 0 w₀, 0 ≤ c t 0 := fun t ht => (hzW _ (hmem t ht)).1
  refine ⟨w₀, hw₀, hw₀8, hmem, hcs, hc0, fun hv => ?_⟩
  apply hγ'
  set N := Icc (0 : ℝ) w₀
  set h : ℝ → EuclideanHalfSpace 2 := fun t => pt (c t 0) (c t 1)
  have hN : N ∈ 𝓝[Icc 0 1] (0 : ℝ) := by
    rw [nhdsWithin_Icc_eq_nhdsGE zero_lt_one]
    exact Icc_mem_nhdsGE hw₀
  have h0N : (0 : ℝ) ∈ N := left_mem_Icc.2 hw₀.le
  have hd : HasFDerivWithinAt c (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) N 0 := by
    have := (hcs.differentiableOn (by simp) 0 h0N).hasDerivWithinAt
    rw [hv] at this
    simpa using this.hasFDerivWithinAt
  have hpt := hasMFDerivWithinAt_pt (E' := ℝ) (T := N) h0N
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasFDerivWithinAt 0 hd)
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasFDerivWithinAt 0 hd) hpos
  have hh : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) h (Icc 0 1) 0 _ :=
    hpt.mono_of_mem_nhdsWithin hN
  have heq : γ =ᶠ[𝓝[Icc 0 1] 0] ψ ∘ h := Filter.eventuallyEq_of_mem hN fun t ht =>
    (hzW _ (hmem t ht)).2.1.symm
  have hat : γ 0 = (ψ ∘ h) 0 := (hzW _ (hmem 0 h0N)).2.1.symm
  have hud : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) 0 :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one 0 h00)
  have hcomp := (hψ.1 (h 0)).mdifferentiableAt (by simp) |>.hasMFDerivAt.comp_hasMFDerivWithinAt
    0 hh
  rw [heq.mfderivWithin_eq hat, hcomp.mfderivWithin hud]
  have hz0 : planeMap (E' := ℝ)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)))
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))) =
        0 := by
    refine ContinuousLinearMap.ext fun v => ?_
    ext i
    fin_cases i <;> simp [planeMap]
  exact (congrArg (ContinuousLinearMap.comp (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ (h 0))) hz0).trans
    (ContinuousLinearMap.comp_zero _)

/-- **Every end of an immersed curve at the centre of the chart is a germ.** -/
theorem exists_isGerm (hψ : IsOrientedHalfDisc o ψ) (h0 : ψ 0 = p)
    (hW : IsOpen (ψ '' {x | ∀ k, |x.val k| < 2}))
    (hz : ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ z (ψ '' {x | ∀ k, |x.val k| < 2}))
    (hzψ : ∀ x : EuclideanHalfSpace 2, (∀ k, |x.val k| < 2) → z (ψ x) = x.val)
    (hzW : ∀ y ∈ ψ '' {x | ∀ k, |x.val k| < 2}, 0 ≤ z y 0 ∧ ψ (pt (z y 0) (z y 1)) = y ∧
      (y ∈ (𝓡∂ 2).boundary S ↔ z y 0 = 0))
    {γ : ℝ → S} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1)) (hγ0 : γ 0 = p)
    (hγ' : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) 0 ≠ 0)
    (hint : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ (𝓡∂ 2).boundary S) :
    ∃ (q : ℝ → EuclideanSpace ℝ (Fin 2)) (G : ℝ → ℝ) (w : ℝ), IsGerm ψ z γ q G w := by
  obtain ⟨w₀, hw₀, hw₀8, hmem, hcs, hc0, hv⟩ :=
    exists_contDiffOn_coord hψ h0 hW hz hzψ hzW hγ hγ0 hγ'
  set c : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => z (γ t) with hc
  have hpos : ∀ t ∈ Icc 0 w₀, 0 ≤ c t 0 := fun t ht => (hzW _ (hmem t ht)).1
  obtain ⟨w', q, G, hw', hw'w, hq, -, hzq, -, hmono, hGc, hslope, hsurj⟩ :=
    HalfPolar.exists_window hw₀ hcs hc0 hpos hv
  have hqd : ∀ t ∈ Icc 0 w', q t ∈ HalfPolar.domain := fun t ht => (hzq t ht).2
  have hrs : ContDiffOn ℝ ∞ (radius q) (Icc 0 w') := fun t ht =>
    contDiffWithinAt_id.mul
      ((contDiffAt_norm ℝ (HalfPolar.ne_zero (hqd t ht))).comp_contDiffWithinAt t (hq t ht))
  have hu' := uniqueDiffOn_Icc hw'
  have h0' : (0 : ℝ) ∈ Icc 0 w' := left_mem_Icc.2 hw'.le
  obtain ⟨w, hw, hww', hder⟩ : ∃ w > 0, w ≤ w' ∧
      ∀ t ∈ Icc (0 : ℝ) w, 0 < derivWithin (radius q) (Icc 0 w') t := by
    have hcd := hrs.continuousOn_derivWithin hu' (by simp)
    have hd0 : derivWithin (radius q) (Icc 0 w') 0 = ‖q 0‖ := by
      have h1 := (hasDerivWithinAt_id (0 : ℝ) (Icc 0 w')).mul
        (((contDiffAt_norm ℝ (HalfPolar.ne_zero (hqd 0 h0'))).comp_contDiffWithinAt 0
          (hq 0 h0')).differentiableWithinAt (by simp : (∞ : ℕ∞ω) ≠ 0) |>.hasDerivWithinAt)
      exact (h1.congr_deriv (by simp)).derivWithin (hu' 0 h0')
    have hev : ∀ᶠ t in 𝓝[≥] (0 : ℝ), 0 < derivWithin (radius q) (Icc 0 w') t := by
      rw [← nhdsWithin_Icc_eq_nhdsGE hw']
      refine (hcd 0 h0').eventually (lt_mem_nhds ?_)
      rw [hd0, norm_pos_iff]
      exact HalfPolar.ne_zero (hqd 0 h0')
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 hev
    exact ⟨min u w', lt_min hu hw', min_le_right _ _,
      fun t ht => hsub ⟨ht.1, ht.2.trans (min_le_left _ _)⟩⟩
  have hI : Icc (0 : ℝ) w ⊆ Icc 0 w' := Icc_subset_Icc le_rfl hww'
  have hI₀ : Icc (0 : ℝ) w ⊆ Icc 0 w₀ := Icc_subset_Icc le_rfl (hww'.trans hw'w)
  have hnorm : ∀ t ∈ Icc (0 : ℝ) w', ‖c t‖ = radius q t := fun t ht => by
    rw [(hzq t ht).1, norm_smul, Real.norm_of_nonneg ht.1, radius]
  have hrmono : StrictMonoOn (radius q) (Icc 0 w) :=
    (hmono.congr hnorm).mono hI
  have hrw : radius q w ≤ ‖c w'‖ := by
    rw [← hnorm w ⟨hw.le, hww'⟩]
    exact hmono.monotoneOn ⟨hw.le, hww'⟩ ⟨hw'.le, le_rfl⟩ hww'
  refine ⟨q, G, w, ⟨hw, (hww'.trans hw'w).trans hw₀8, hq.mono hI, fun t ht => hmem t (hI₀ ht),
    fun t ht => ⟨(hzq t (hI ht)).1, hqd t (hI ht)⟩, fun t ht => ?_, hrmono,
    hGc.mono (Ioc_subset_Ioc le_rfl hrw), fun t ht => ?_, fun r hr => ?_⟩⟩
  · have hd := (hrs.differentiableOn (by simp) t (hI ht)).hasDerivWithinAt.mono hI
    rw [hd.derivWithin (uniqueDiffOn_Icc hw t ht)]
    exact hder t ht
  · have ht' : t ∈ Ioc 0 w' := ⟨ht.1, ht.2.trans hww'⟩
    have hs := hslope t ht'
    rw [hnorm t (Ioc_subset_Icc_self ht'), (hzq t (Ioc_subset_Icc_self ht')).1,
      HalfPolar.slope_smul ht.1] at hs
    refine ⟨hs, ?_⟩
    have hb : γ t ∉ (𝓡∂ 2).boundary S := hint t ⟨ht.1, by linarith [ht.2, hww', hw'w, hw₀8]⟩
    have htw : t ∈ Icc 0 w₀ := hI₀ (Ioc_subset_Icc_self ht)
    obtain ⟨h1, -, h3⟩ := hzW _ (hmem t htw)
    have hlt : 0 < c t 0 := lt_of_le_of_ne h1 fun e => hb (h3.2 e.symm)
    rw [(hzq t (Ioc_subset_Icc_self ht')).1] at hlt
    have := HalfPolar.abs_slope_lt hlt
    rwa [HalfPolar.slope_smul ht.1] at this
  · have hrc : ContinuousOn (radius q) (Icc 0 w) := (hrs.mono hI).continuousOn
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc hw.le hrc (show r ∈ Icc (radius q 0) (radius q w)
      by simpa [radius] using hr)
    exact ⟨t, ht, e⟩

end Skein.EdgeClass
