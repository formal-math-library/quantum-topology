/-
Coordinates around a piece of an upward surface with the front direction first.
-/
import Canon.Lemmas.RibbonGraph.TailExists.SheetTube
import Canon.Lemmas.RibbonGraph.DiagramMap

/-!
# The front tube of an upward surface

For a map `K` of the plane into space the front tube sends `(x, y, z)` to the point at the
distance `x` in front of `K (y, z)`, along the horizontal normal. Its coordinates are those in
which the coupons of drawings stand: the normal first, then the coordinate along the bases, then
the coordinate along which the height grows.

## Main definitions

* `RibbonGraphB.Pushdown.frontTube`: the front tube.

## Main results

* `RibbonGraphB.Pushdown.det3_fderiv_frontTube_pos`: it keeps the orientation of space on the
  surface where the height grows along the second coordinate.
* `RibbonGraphB.Pushdown.exists_frontTube_radius`: around a compact piece on which the surface is
  an upward embedding the front tube is an upward embedding with values in a given open set.
-/

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace RibbonGraphB.Pushdown

open TailExists

variable {K : ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The front tube of the surface `K`: the point `(x, y, z)` goes to the point at the distance `x`
in front of `K (y, z)`, measured along the horizontal normal. -/
def frontTube (K : ℝ × ℝ → ℝ × ℝ × ℝ) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  sheetTube K (v.2, -v.1)

/-- On the plane of first coordinate zero the front tube is the surface. -/
@[simp]
theorem frontTube_zero (K : ℝ × ℝ → ℝ × ℝ × ℝ) (q : ℝ × ℝ) : frontTube K (0, q) = K q := by
  simp [frontTube]

/-- The front tube of a smooth surface is smooth. -/
theorem contDiff_frontTube (hK : ContDiff ℝ ∞ K) : ContDiff ℝ ∞ (frontTube K) :=
  (contDiff_sheetTube hK).comp (contDiff_snd.prodMk contDiff_fst.neg)

/-- The differential of the front tube at a point of the surface. -/
theorem fderiv_frontTube_zero (hK : ContDiff ℝ ∞ K) (q : ℝ × ℝ) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ (frontTube K) (0, q) v = fderiv ℝ K q v.2 - v.1 • horNormal K q := by
  have hJ : HasFDerivAt (fun w : ℝ × ℝ × ℝ => ((w.2, -w.1) : (ℝ × ℝ) × ℝ))
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).prod (-(ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))))
      ((0 : ℝ), q) :=
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.prodMk
      (-(ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  rw [show frontTube K = sheetTube K ∘ fun w : ℝ × ℝ × ℝ => (w.2, -w.1) from rfl,
    (HasFDerivAt.comp (g := sheetTube K) _ (by
      show HasFDerivAt (sheetTube K) _ (q, -(0 : ℝ))
      rw [neg_zero]
      exact hasFDerivAt_sheetTube_zero hK q) hJ).fderiv]
  simp [sub_eq_add_neg]

/-- The height of the differential of the front tube at a point of the surface along the third
coordinate is that of the surface. -/
theorem fderiv_frontTube_up (hK : ContDiff ℝ ∞ K) (q : ℝ × ℝ) :
    fderiv ℝ (frontTube K) (0, q) (0, 0, 1) = fderiv ℝ K q (0, 1) := by
  simp [fderiv_frontTube_zero hK q]

/-- On the surface the front tube keeps the orientation of space, where the surface is immersed
and its height grows along the second coordinate. -/
theorem det3_fderiv_frontTube_pos (hK : ContDiff ℝ ∞ K) {q : ℝ × ℝ}
    (himm : Function.Injective (fderiv ℝ K q)) (hup : (fderiv ℝ K q (0, 1)).2.2 ≠ 0) :
    0 < det3 (fderiv ℝ (frontTube K) (0, q) (1, 0, 0))
      (fderiv ℝ (frontTube K) (0, q) (0, 1, 0)) (fderiv ℝ (frontTube K) (0, q) (0, 0, 1)) := by
  have hne := horRuling_ne_zero (κ := K) (x₀ := q.1) (t := q.2) himm hup
  have hw := horRuling_eq (κ := K) (x₀ := q.1) q.2
  have hz := horRuling_height (κ := K) (x₀ := q.1) q.2
  simp only [fderiv_frontTube_zero hK q, one_smul, zero_smul, sub_zero, horNormal,
    Prod.mk_zero_zero, map_zero, zero_sub]
  set A := fderiv ℝ K q (1, 0)
  set B := fderiv ℝ K q (0, 1)
  set w := horRuling K q.1 q.2 with hwdef
  have h1 : w.1 = B.2.2 * A.1 - A.2.2 * B.1 := by
    have := congrArg Prod.fst hw
    simpa [A, B] using this
  have h2 : w.2.1 = B.2.2 * A.2.1 - A.2.2 * B.2.1 := by
    have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hw
    simpa [A, B] using this
  have hpos : 0 < w.1 ^ 2 + w.2.1 ^ 2 := by
    rcases (sq_nonneg w.1).lt_or_eq with h | h
    · nlinarith [sq_nonneg w.2.1]
    · have h10 : w.1 = 0 := by nlinarith
      have h20 : w.2.1 ≠ 0 := fun h20 => hne (Prod.ext h10 (Prod.ext h20 hz))
      have := mul_self_pos.2 h20
      nlinarith
  have e : det3 (-((-w.2.1, w.1, (0 : ℝ)) : ℝ × ℝ × ℝ)) A B = w.1 ^ 2 + w.2.1 ^ 2 := by
    rw [h1, h2]
    simp only [det3, Prod.fst_neg, Prod.snd_neg]
    ring
  rw [e]
  exact hpos

/-- Where the surface is a translate of the coordinate plane, the front tube is a translation
near the plane and off it. -/
theorem frontTube_of_eventuallyEq {q : ℝ × ℝ} {a : ℝ × ℝ}
    (h : K =ᶠ[𝓝 q] fun p => (1 / 2, a.1 + p.1, a.2 + p.2)) (x : ℝ) :
    frontTube K (x, q) = (1 / 2 + x, a.1 + q.1, a.2 + q.2) := by
  have hd : HasFDerivAt (fun p : ℝ × ℝ => ((1 / 2 : ℝ), a.1 + p.1, a.2 + p.2))
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (ℝ × ℝ))) q :=
    (hasFDerivAt_const _ q).prodMk ((hasFDerivAt_id q).const_add a)
  have hf : fderiv ℝ K q = (0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (ℝ × ℝ)) := by
    rw [h.fderiv_eq, hd.fderiv]
  have hn : horNormal K q = (-1, 0, 0) := by
    simp [horNormal, horRuling, hf]
  simp [frontTube, sheetTube, hn, h.eq_of_nhds]

/-- **A tube around an upward piece of a surface.** Let the smooth surface `K` be injective on
the compact set `R` of the plane, immersed at its points with a height growing along the second
coordinate, and let `U` be open and contain the image of `R`. On some neighbourhood of `{0} × R`
the front tube is injective, keeps the orientation of space, has values in `U`, and its height
grows along the third coordinate. -/
theorem exists_frontTube_radius (hK : ContDiff ℝ ∞ K) {R : Set (ℝ × ℝ)} (hR : IsCompact R)
    (himm : ∀ q ∈ R, Function.Injective (fderiv ℝ K q))
    (hup : ∀ q ∈ R, 0 < (fderiv ℝ K q (0, 1)).2.2) (hinj : InjOn K R)
    {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U) (hKU : MapsTo K R U) :
    ∃ η > 0, InjOn (frontTube K) (Metric.thickening η ({0} ×ˢ R)) ∧
      ∀ v ∈ Metric.thickening η ({0} ×ˢ R), frontTube K v ∈ U ∧
        0 < (fderiv ℝ (frontTube K) v (0, 0, 1)).2.2 ∧
        0 < det3 (fderiv ℝ (frontTube K) v (1, 0, 0)) (fderiv ℝ (frontTube K) v (0, 1, 0))
          (fderiv ℝ (frontTube K) v (0, 0, 1)) := by
  have hC : IsCompact (({0} : Set ℝ) ×ˢ R) := isCompact_singleton.prod hR
  have hd0 : ∀ q ∈ R, 0 < det3 (fderiv ℝ (frontTube K) (0, q) (1, 0, 0))
      (fderiv ℝ (frontTube K) (0, q) (0, 1, 0)) (fderiv ℝ (frontTube K) (0, q) (0, 0, 1)) :=
    fun q hq => det3_fderiv_frontTube_pos hK (himm q hq) (hup q hq).ne'
  obtain ⟨r, hr, hrinj, -⟩ := NormalBand.exists_pos_injOn_thickening
    ((contDiff_frontTube hK).of_le (by simp)) hC
    (by
      rintro ⟨_, q⟩ ⟨rfl, hq⟩ ⟨_, q'⟩ ⟨rfl, hq'⟩ h
      rw [frontTube_zero, frontTube_zero] at h
      exact Prod.ext rfl (hinj hq hq' h))
    (by
      rintro ⟨_, q⟩ ⟨rfl, hq⟩
      exact injective_of_det3_pos _ (hd0 q hq))
  have hc : ∀ w : ℝ × ℝ × ℝ, Continuous fun v => fderiv ℝ (frontTube K) v w := fun w =>
    ((contDiff_frontTube hK).continuous_fderiv (by simp)).clm_apply continuous_const
  have hdet : Continuous fun v => det3 (fderiv ℝ (frontTube K) v (1, 0, 0))
      (fderiv ℝ (frontTube K) v (0, 1, 0)) (fderiv ℝ (frontTube K) v (0, 0, 1)) := by
    have := hc (1, 0, 0)
    have := hc (0, 1, 0)
    have := hc (0, 0, 1)
    simp only [det3]
    fun_prop
  have hopen : IsOpen {v : ℝ × ℝ × ℝ | frontTube K v ∈ U ∧
      0 < (fderiv ℝ (frontTube K) v (0, 0, 1)).2.2 ∧
      0 < det3 (fderiv ℝ (frontTube K) v (1, 0, 0)) (fderiv ℝ (frontTube K) v (0, 1, 0))
        (fderiv ℝ (frontTube K) v (0, 0, 1))} :=
    (hU.preimage (contDiff_frontTube hK).continuous).and
      ((isOpen_lt continuous_const (continuous_snd.comp (continuous_snd.comp (hc (0, 0, 1))))).and
        (isOpen_lt continuous_const hdet))
  obtain ⟨r', hr', hsub⟩ := hC.exists_thickening_subset_open hopen (by
    rintro ⟨_, q⟩ ⟨rfl, hq⟩
    exact ⟨by rw [frontTube_zero]; exact hKU hq, by rw [fderiv_frontTube_up hK]; exact hup q hq,
      hd0 q hq⟩)
  exact ⟨min r r', lt_min hr hr', hrinj.mono (Metric.thickening_mono (min_le_left _ _) _),
    fun v hv => hsub (Metric.thickening_mono (min_le_right _ _) _ hv)⟩

end RibbonGraphB.Pushdown

end
