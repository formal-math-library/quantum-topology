/-
The level arcs of the bigon under an embedding into a surface, and the shear of parallel arcs of
the bigon by the linear left gauge as vertical bands over their images.
-/
import Canon.Lemmas.Skein.BigonArcs
import Canon.Lemmas.Skein.BigonGaugeShear
import Canon.Lemmas.Skein.TangleParamOpens
import Canon.Lemmas.Skein.Wall.Basic
import Canon.Lemmas.Skein.Wall.GermOfTangle

/-!
# Parallel arcs of the bigon sheared into a surface

Let `j` be a smooth injective orientation-preserving map of the bigon `[0, 1] × ℝ` into an
oriented surface `S` which sends boundary points to boundary points.  The images of the level
segments `[0, 1] × {y}` are regular, pairwise disjoint arcs of `S` which meet the boundary
exactly at their ends.  The shear by the linear left gauge `z ↦ c (1 - z₁)`
(`Skein.Bigon.IsLeftGauge`) carries the parallel arcs of the bigon at the levels `y k`, with
heights going linearly from `hl k` to `hr k`, to the vertical bands over these arcs with the
heights `hl k + (hr k - hl k) t + c (1 - t)`.

## Main statements

* `Skein.Bigon.contMDiffOn_comp_path`, `Skein.Bigon.mfderivWithin_comp_path_ne_zero`,
  `Skein.Bigon.comp_path_eq`, `Skein.Bigon.comp_path_mem_boundary_iff`: the images of the level
  segments.
* `Skein.Bigon.isLeftGauge_linear`: the linear left gauge.
* `Skein.Bigon.isTangleParam_shear_levelBand`, `Skein.Bigon.shear_levelTangle`: the shear of
  parallel arcs is the stated tangle of vertical bands over the images of the level segments.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace Bigon

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
  {o' : Manifold.Orientation I' S'} {P : Set (Icc (0 : ℝ) 1 × ℝ)} {P' : Set S'}
  {j : Icc (0 : ℝ) 1 × ℝ → S'}

/-! ### The images of the level segments -/

omit [FiniteDimensional ℝ E'] in
/-- The image of a level segment of the bigon under an embedding into a surface is a smooth
curve on `[0, 1]`. -/
theorem contMDiffOn_comp_path (hj : IsMarkedEmbedding orientation o' P P' j) (y : ℝ) :
    ContMDiffOn 𝓘(ℝ, ℝ) I' ∞ (fun t => j (path y t)) (Icc 0 1) :=
  hj.contMDiff.comp_contMDiffOn (contMDiffOn_path y)

omit [FiniteDimensional ℝ E'] in
/-- The image of a level segment of the bigon under an embedding into a surface has nonzero
velocity on `[0, 1]`. -/
theorem mfderivWithin_comp_path_ne_zero (hj : IsMarkedEmbedding orientation o' P P' j) (y : ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) I' (fun t => j (path y t)) (Icc 0 1) t ≠ 0 := by
  have hd : MDifferentiableAt ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) I' j (path y t) :=
    hj.contMDiff.mdifferentiableAt (by simp)
  have hp : MDifferentiableWithinAt 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (path y) (Icc 0 1) t :=
    ((contMDiffOn_path y).mdifferentiableOn (by simp)) t ht
  have hcomp := mfderiv_comp_mfderivWithin t hd hp
    ((uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn t ht)
  intro hz
  refine mfderivWithin_path_ne_zero y ht (ContinuousLinearMap.ext fun v => ?_)
  have h2 : mfderiv ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) I' j (path y t)
      (mfderivWithin 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (path y) (Icc 0 1) t v) = 0 :=
    congrArg (fun L => L v) (hcomp.symm.trans hz)
  exact injective_mfderiv_of_preserves hj.preserves _ (h2.trans (map_zero _).symm)

omit [FiniteDimensional ℝ E'] in
/-- The images of two level segments of the bigon under an embedding into a surface meet only
if the levels and the parameters are equal. -/
theorem comp_path_eq (hj : IsMarkedEmbedding orientation o' P P' j) {y y' t t' : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) (h : j (path y t) = j (path y' t')) :
    y = y' ∧ t = t' :=
  path_eq ht ht' (hj.injective h)

omit [FiniteDimensional ℝ E'] in
/-- The image of a level segment of the bigon under an embedding into a surface meets the
boundary exactly at its two end points. -/
theorem comp_path_mem_boundary_iff (hj : IsMarkedEmbedding orientation o' P P' j) (y : ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : j (path y t) ∈ I'.boundary S' ↔ t = 0 ∨ t = 1 :=
  hj.mem_boundary_iff.trans (path_mem_boundary_iff y ht)

/-! ### The shear by the linear left gauge -/

/-- The function `z ↦ c (1 - z₁)` on the bigon is a left gauge of weight `c`. -/
theorem isLeftGauge_linear (c : ℝ) :
    IsLeftGauge (fun z : Icc (0 : ℝ) 1 × ℝ => c * (1 - (z.1 : ℝ))) c :=
  isLeftGauge_of_contDiff (φ := fun s => 1 - s) (by fun_prop) (by norm_num) (by norm_num) c

variable {n : ℕ}

omit [TopologicalSpace S'] in
/-- On the rectangle `[0, 1] × [-1, 1]`, the image under the shear by the linear left gauge of a
parallel band of the bigon is the vertical band over the image of its level segment, with the
heights raised by the gauge. -/
theorem shearMap_levelBand (j : Icc (0 : ℝ) 1 × ℝ → S') (y hl hr : Fin n → ℝ) (c : ℝ) (k : Fin n)
    {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    verticalBand (fun t => j (path (y k) t)) (fun t => hl k + (hr k - hl k) * t + c * (1 - t))
        (1 / 4) p =
      shearMap j (fun z : Icc (0 : ℝ) 1 × ℝ => c * (1 - (z.1 : ℝ))) (levelBand y hl hr k p) := by
  refine Prod.ext rfl ?_
  show hl k + (hr k - hl k) * p.1 + c * (1 - p.1) + 1 / 4 * p.2 =
    hl k + (hr k - hl k) * p.1 + 1 / 4 * p.2 + c * (1 - ((path (y k) p.1).1 : ℝ))
  rw [path_fst_coe _ hp.1]
  ring

/-- **The shear of parallel arcs of the bigon is a family of vertical bands.**  Let the left
boundary points of the parallel bands of the bigon at the levels `y`, with heights going from
`hl` to `hr`, be above the right ones after a lift by `c`.  Then the vertical bands of
half-width `1 / 4` over the images of the level segments under an embedding of the bigon into a
surface, with the heights `hl k + (hr k - hl k) t + c (1 - t)`, form a boundary tangle. -/
theorem isTangleParam_shear_levelBand (hj : IsMarkedEmbedding orientation o' P P' j)
    {y hl hr : Fin n → ℝ} (hy : Function.Injective y) (hL : ∀ i k, i ≠ k → 1 ≤ |hl i - hl k|)
    (hR : ∀ i k, i ≠ k → 1 ≤ |hr i - hr k|) {c : ℝ}
    (hs : IsLeftAbove (bandSystemSet (fun i : Fin 0 => i.elim0) (levelBand y hl hr)) c) :
    IsTangleParam I' (I'.boundary S') (fun i : Fin 0 => i.elim0) (fun k =>
      verticalBand (fun t => j (path (y k) t)) (fun t => hl k + (hr k - hl k) * t + c * (1 - t))
        (1 / 4)) := by
  have hp := isTangleParam_levelBand hy hL hR (fun i : Fin 0 => i.elim0)
  have hg := isLeftGauge_linear c
  have h1 := hj.isTangleParam_shear hg.contMDiff hp
    (fun p hp' q hq hpb hqb _ hh => hg.eq_of_shear_eq hp hs p hp' q hq hpb hqb hh)
  have ec : (fun i : Fin 0 => shearMap j (fun z : Icc (0 : ℝ) 1 × ℝ => c * (1 - (z.1 : ℝ))) ∘
      (i.elim0 : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)) = fun i : Fin 0 => i.elim0 :=
    funext fun i => i.elim0
  rw [ec] at h1
  exact h1.congr_arcs fun k p hp' => shearMap_levelBand j y hl hr c k hp'

variable {L : Type*}

/-- **The shear of parallel arcs of the bigon.**  The image under the shear by the linear left
gauge of weight `c` of the stated tangle of parallel arcs of the bigon at the levels `y`, with
heights going from `hl` to `hr`, is the stated tangle of the vertical bands over the images of
the level segments with the heights `hl k + (hr k - hl k) t + c (1 - t)`, with the same
states. -/
theorem shear_levelTangle (hj : IsMarkedEmbedding orientation o' P P' j) {y hl hr : Fin n → ℝ}
    (hy : Function.Injective y) (hL : ∀ i k, i ≠ k → 1 ≤ |hl i - hl k|)
    (hR : ∀ i k, i ≠ k → 1 ≤ |hr i - hr k|) (σ : Fin n → Bool → L) {c : ℝ}
    (hs : IsLeftAbove (levelTangle y hl hr hy hL hR σ).1.1 c)
    (hZ : IsTangleParam I' (I'.boundary S') (fun i : Fin 0 => i.elim0) (fun k =>
      verticalBand (fun t => j (path (y k) t)) (fun t => hl k + (hr k - hl k) * t + c * (1 - t))
        (1 / 4))) :
    (levelTangle y hl hr hy hL hR σ).shear hj (isLeftGauge_linear c).contMDiff
        ((isLeftGauge_linear c).isShearable j hs) = StatedTangle.ofParam hZ σ := by
  have hcongr : ∀ k, ∀ p ∈ bandRect,
      (shearMap j (fun z : Icc (0 : ℝ) 1 × ℝ => c * (1 - (z.1 : ℝ))) ∘ levelBand y hl hr k) p =
        verticalBand (fun t => j (path (y k) t))
          (fun t => hl k + (hr k - hl k) * t + c * (1 - t)) (1 / 4) p :=
    fun k p hp => (shearMap_levelBand j y hl hr c k hp).symm
  refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
  · rw [StatedTangle.shear_fst]
    show shearMap j _ '' bandSystemSet (fun i : Fin 0 => i.elim0) (levelBand y hl hr) =
      bandSystemSet (fun i : Fin 0 => i.elim0) _
    rw [bandSystemSet, bandSystemSet, bandSet_fin_zero, bandSet_fin_zero, empty_union,
      empty_union, ← TangleStack.arcBandSet_comp]
    exact KRel.arcBandSet_congr hcongr
  · rw [StatedTangle.shear_snd]
    show shearMap j _ '' bandEnds (levelBand y hl hr) σ l = bandEnds _ σ l
    rw [← TangleStack.bandEnds_comp]
    exact congrFun (KRel.bandEnds_congr hcongr σ) l

end Bigon

end Skein
