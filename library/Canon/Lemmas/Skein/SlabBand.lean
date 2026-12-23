/-
Explicit bands with two ends in a slab and in a column of `ℝ³`: the analytic facts behind examples
of relative framed links, of their isotopies, of arc slides and of skein triples.
-/
import Canon.Lemmas.Skein.Pictures
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Bands across a slab of `ℝ³`

The slab `|x| ≤ 4` of `ℝ³` is a region whose boundary consists of the two planes `x = -4` and
`x = 4`.  On each plane we fix a short interval, `leftPoint` and `rightPoint`, and for a smooth
function `f` vanishing at `-4` and at `4` we consider the band `slabBand f` of half-width `1/4`
around the graph of `f` in the plane `z = 0`, which joins the two intervals.  This file proves
the analytic facts needed to see that these bands are embedded rectangles meeting the boundary of
the slab exactly in their ends.

## Main definitions and results

* `Skein.injective_mfderivWithin_of_leftInverse`: a map with a differentiable left inverse has
  injective differential within a set.
* `Skein.SlabBand.slab`, `Skein.SlabBand.leftPoint`, `Skein.SlabBand.rightPoint`,
  `Skein.SlabBand.slabBand f`: the slab, the two intervals and the bands.
* `Skein.SlabBand.frontier_slab`: the frontier of the slab.
* `Skein.SlabBand.injective_mfderivWithin_slabBand`, `Skein.SlabBand.slabBand_injective`,
  `Skein.SlabBand.image_slabBand`: a band is an immersed, embedded rectangle, with an explicit
  image.
* `Skein.SlabBand.pierced`: the slab with an open cylinder about the third coordinate axis
  removed.
* `Skein.SlabBand.pillarMap`, `Skein.SlabBand.pillarInv`: a linear rescaling of `ℝ³` and its
  inverse, which parametrise a solid cylinder of radius `1/2` and height `6`.

## Bands across a column

The column `|x| ≤ 4`, `|y| ≤ 4` has four faces, on each of which we fix a short interval
(`Skein.ColumnBand.facePoints`).  The standard crossing and its two smoothings, cut off by the
column, are each swept out by two rectangles which join these intervals in pairs:

* `Skein.ColumnBand.overBand`, `Skein.ColumnBand.underBand`: the two bands of the crossing.
* `Skein.ColumnBand.turnBand α β`: the band of a smoothing which joins the face `x = 4 α` to the
  face `y = 4 β`; `Skein.ColumnBand.image_turnBand` computes its image,
  `Skein.ColumnBand.columnArc α β`.
* `Skein.ColumnBand.zeroSmoothing_inter_column`, `Skein.ColumnBand.inftySmoothing_inter_column`:
  each smoothing is the union of two such bands.
* `Skein.ColumnBand.crossingTangle_inter_column_diff` and its two companions: outside the
  standard ball the three pictures are the same four straight pieces, `Skein.ColumnBand.stubs`.

## A handle over a disc

* `Skein.injective_mfderiv_of_isImmersion`: the differentials of an immersion of a manifold
  without boundary are injective, whatever the model of the target.
* `Skein.DiscHandle.discHandleMap D`: the map of the solid cylinder `D² × [-1, 1]` into
  `F × [0, 1]` over a map `D` of the plane into a surface `F`, with its smoothness, the
  injectivity of its differentials, its injectivity and its images.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

section LeftInverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- If `g ∘ f` is the identity, with `f` differentiable at `x` within `s` and `g` differentiable
at `f x`, then the differential of `f` at `x` within `s` is injective, provided that `s` has
unique differentials at `x`. -/
theorem injective_mfderivWithin_of_leftInverse {f : M → N} {g : N → M} {s : Set M} {x : M}
    (hf : MDifferentiableWithinAt I J f s x) (hg : MDifferentiableAt J I g (f x))
    (hgf : ∀ y, g (f y) = y) (hs : UniqueMDiffWithinAt I s x) :
    Function.Injective (mfderivWithin I J f s x) := by
  have h3 : mfderivWithin I I (g ∘ f) s x = (mfderiv J I g (f x)).comp (mfderivWithin I J f s x) :=
    mfderiv_comp_mfderivWithin x hg hf hs
  have h4 : g ∘ f = id := funext hgf
  rw [h4, mfderivWithin_id hs] at h3
  have key : ∀ v, mfderiv J I g (f x) (mfderivWithin I J f s x v) = v := fun v =>
    (DFunLike.congr_fun h3 v).symm
  intro v w hvw
  rw [← key v, ← key w, hvw]

/-- If `g ∘ f` is the identity on `s`, with `f` differentiable at a point `x` of `s` within `s`
and `g` differentiable at `f x`, then the differential of `f` at `x` within `s` is injective,
provided that `s` has unique differentials at `x`. -/
theorem injective_mfderivWithin_of_leftInvOn {f : M → N} {g : N → M} {s : Set M} {x : M}
    (hx : x ∈ s) (hf : MDifferentiableWithinAt I J f s x) (hg : MDifferentiableAt J I g (f x))
    (hgf : ∀ y ∈ s, g (f y) = y) (hs : UniqueMDiffWithinAt I s x) :
    Function.Injective (mfderivWithin I J f s x) := by
  have h3 : mfderivWithin I I (g ∘ f) s x = (mfderiv J I g (f x)).comp (mfderivWithin I J f s x) :=
    mfderiv_comp_mfderivWithin x hg hf hs
  have h4 : mfderivWithin I I (g ∘ f) s x = mfderivWithin I I id s x :=
    mfderivWithin_congr (fun y hy => hgf y hy) (hgf x hx)
  rw [h4, mfderivWithin_id hs] at h3
  have key : ∀ v, mfderiv J I g (f x) (mfderivWithin I J f s x v) = v := fun v =>
    (DFunLike.congr_fun h3 v).symm
  intro v w hvw
  rw [← key v, ← key w, hvw]

end LeftInverse

namespace SlabBand

/-- The slab `|x| ≤ 4` of `ℝ³`. -/
def slab : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | |p 0| ≤ 4}

/-- An interval in the plane `x = -4`, centred at `(-4, 0, 0)` and run through in the direction
of decreasing `y`. -/
def leftPoint (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-4, -t / 4, 0]

/-- An interval in the plane `x = 4`, centred at `(4, 0, 0)` and run through in the direction of
increasing `y`. -/
def rightPoint (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[4, t / 4, 0]

/-- The band of half-width `1/4` around the graph of `f` in the plane `z = 0`: the point `(s, t)`
goes to `(8 s - 4, t / 4 + f (8 s - 4), 0)`, so that `s ∈ [0, 1]` runs along the graph over
`[-4, 4]` and `t ∈ [-1, 1]` across the band. -/
def slabBand (f : ℝ → ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[8 * p.1 - 4, p.2 / 4 + f (8 * p.1 - 4), 0]

/-- A left inverse of `slabBand f`. -/
def slabBandInv (f : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ :=
  ((q 0 + 4) / 8, 4 * (q 1 - f (q 0)))

@[simp]
theorem slabBand_apply_zero (f : ℝ → ℝ) (p : ℝ × ℝ) : slabBand f p 0 = 8 * p.1 - 4 := by
  simp [slabBand]

@[simp]
theorem slabBand_apply_one (f : ℝ → ℝ) (p : ℝ × ℝ) :
    slabBand f p 1 = p.2 / 4 + f (8 * p.1 - 4) := by
  simp [slabBand]

@[simp]
theorem slabBand_apply_two (f : ℝ → ℝ) (p : ℝ × ℝ) : slabBand f p 2 = 0 := by
  simp [slabBand]

/-- `slabBandInv f` is a left inverse of `slabBand f`. -/
theorem slabBandInv_slabBand (f : ℝ → ℝ) (p : ℝ × ℝ) : slabBandInv f (slabBand f p) = p := by
  obtain ⟨s, t⟩ := p
  simp only [slabBandInv, slabBand_apply_zero, slabBand_apply_one, Prod.mk.injEq]
  constructor <;> ring

/-- A band is an injective map. -/
theorem slabBand_injective (f : ℝ → ℝ) : Function.Injective (slabBand f) :=
  Function.LeftInverse.injective (slabBandInv_slabBand f)

/-- The bands around the graphs of a smooth family of functions form a smooth family. -/
theorem contDiff_slabBand_family {F : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 q.2) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => slabBand (F q.1) q.2 := by
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · show ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => 8 * q.2.1 - 4
    fun_prop
  · show ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.2 / 4 + F q.1 (8 * q.2.1 - 4)
    have h : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => F q.1 (8 * q.2.1 - 4) :=
      hF.comp (f := fun q : ℝ × ℝ × ℝ => (q.1, 8 * q.2.1 - 4)) (by fun_prop)
    fun_prop
  · show ContDiff ℝ ∞ fun _ : ℝ × ℝ × ℝ => (0 : ℝ)
    fun_prop

/-- The band around the graph of a smooth function is a smooth map. -/
theorem contDiff_slabBand {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (slabBand f) :=
  (contDiff_slabBand_family (F := fun _ => f) (hf.comp contDiff_snd)).comp
    ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)

/-- The left inverse of the band around the graph of a smooth function is smooth. -/
theorem contDiff_slabBandInv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (slabBandInv f) := by
  unfold slabBandInv
  have h0 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 0 :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 1 :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h2 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => f (q 0) := hf.comp h0
  fun_prop

/-- The rectangle `[0, 1] × [-1, 1]` has unique differentials. -/
theorem uniqueMDiffOn_rect :
    UniqueMDiffOn 𝓘(ℝ, ℝ × ℝ) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
  ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))).uniqueMDiffOn

/-- The differential of the band around the graph of a smooth function, within the rectangle
`[0, 1] × [-1, 1]`, is injective at every point of the rectangle. -/
theorem injective_mfderivWithin_slabBand {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (slabBand f)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p) :=
  injective_mfderivWithin_of_leftInverse
    (((contDiff_slabBand hf).contMDiff.mdifferentiableAt (by simp)).mdifferentiableWithinAt)
    ((contDiff_slabBandInv hf).contMDiff.mdifferentiableAt (by simp))
    (slabBandInv_slabBand f) (uniqueMDiffOn_rect p hp)

/-- The image of the rectangle `[0, 1] × [-1, 1]` under the band around the graph of `f`: the
points of the plane `z = 0` over `[-4, 4]` at vertical distance at most `1/4` from the graph. -/
theorem image_slabBand (f : ℝ → ℝ) :
    slabBand f '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) =
      {p | |p 0| ≤ 4 ∧ |p 1 - f (p 0)| ≤ 1 / 4 ∧ p 2 = 0} := by
  ext p
  constructor
  · rintro ⟨⟨s, t⟩, ⟨⟨hs0, hs1⟩, ht0, ht1⟩, rfl⟩
    simp only [mem_ofPred_eq, slabBand_apply_zero, slabBand_apply_one, slabBand_apply_two,
      and_true]
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
    rw [show t / 4 + f (8 * s - 4) - f (8 * s - 4) = t / 4 by ring]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2⟩
    rw [abs_le] at h0 h1
    refine ⟨slabBandInv f p, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · simp only [slabBandInv]; linarith [h0.1]
    · simp only [slabBandInv]; linarith [h0.2]
    · simp only [slabBandInv]; linarith [h1.1]
    · simp only [slabBandInv]; linarith [h1.2]
    · ext i
      fin_cases i
      · simp only [slabBandInv, Fin.zero_eta, slabBand_apply_zero]; ring
      · simp only [slabBandInv, Fin.mk_one, slabBand_apply_one]
        rw [show 8 * ((p 0 + 4) / 8) - 4 = p 0 by ring]
        ring
      · simpa using h2.symm

/-- A point of a band lies in the slab exactly when its first parameter lies in `[0, 1]`. -/
theorem slabBand_mem_slab_iff (f : ℝ → ℝ) (p : ℝ × ℝ) :
    slabBand f p ∈ slab ↔ p.1 ∈ Icc (0 : ℝ) 1 := by
  simp only [slab, mem_ofPred_eq, slabBand_apply_zero, abs_le, mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- Each coordinate is an open map of `ℝ³` onto the line. -/
theorem isOpenMap_apply (i : Fin 3) : IsOpenMap fun p : EuclideanSpace ℝ (Fin 3) => p i :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).isOpenMap_of_finiteDimensional
    (fun x => ⟨EuclideanSpace.single i x, by simp⟩)

/-- Each coordinate is a continuous function on `ℝ³`. -/
theorem continuous_apply (i : Fin 3) : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p i :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous

/-- The frontier of the slab consists of the two planes `x = -4` and `x = 4`. -/
theorem frontier_slab : frontier slab = {p | |p 0| = 4} := by
  have h : slab = (fun p : EuclideanSpace ℝ (Fin 3) => p 0) ⁻¹' Icc (-4 : ℝ) 4 := by
    ext p
    simp [slab, abs_le]
  rw [h, ← (isOpenMap_apply 0).preimage_frontier_eq_frontier_preimage (continuous_apply 0),
    frontier_Icc (by norm_num : (-4 : ℝ) ≤ 4)]
  ext p
  simp only [mem_preimage, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq]
  constructor
  · rintro (h | h) <;> rw [h] <;> norm_num
  · intro h
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 4) |>.1 h with h | h
    · exact Or.inr h
    · exact Or.inl h

/-- A point of a band lies on the frontier of the slab exactly when its first parameter is `0`
or `1`. -/
theorem slabBand_mem_frontier_slab_iff (f : ℝ → ℝ) (p : ℝ × ℝ) :
    slabBand f p ∈ frontier slab ↔ p.1 = 0 ∨ p.1 = 1 := by
  rw [frontier_slab]
  simp only [mem_ofPred_eq, slabBand_apply_zero]
  constructor
  · intro h
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 4) |>.1 h with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · rintro (h | h) <;> rw [h] <;> norm_num

/-- A point of a region inside the slab that lies on one of the two planes `x = ±4` is a frontier
point of the region. -/
theorem mem_frontier_of_subset_slab {N : Set (EuclideanSpace ℝ (Fin 3))} (hN : N ⊆ slab)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ N) (h4 : |p 0| = 4) : p ∈ frontier N := by
  refine ⟨subset_closure hp, fun hi => ?_⟩
  have h1 : p ∈ interior slab := interior_mono hN hi
  have h2 : p ∈ frontier slab := by
    rw [frontier_slab]
    exact h4
  exact h2.2 h1

/-- A point of an open subset of a region is not a frontier point of the region. -/
theorem notMem_frontier_of_isOpen {X : Type*} [TopologicalSpace X] {U N : Set X} (hU : IsOpen U)
    (hUN : U ⊆ N) {p : X} (hp : p ∈ U) : p ∉ frontier N :=
  fun h => h.2 (interior_maximal hUN hU hp)

/-- The band around the graph of a function vanishing at `-4` starts on the left interval, run
through backwards. -/
theorem slabBand_zero_left {f : ℝ → ℝ} (h : f (-4) = 0) (t : ℝ) :
    slabBand f (0, t) = leftPoint (-t) := by
  simp only [slabBand, leftPoint]
  norm_num [h]

/-- The band around the graph of a function vanishing at `4` ends on the right interval. -/
theorem slabBand_one_right {f : ℝ → ℝ} (h : f 4 = 0) (t : ℝ) :
    slabBand f (1, t) = rightPoint t := by
  simp only [slabBand, rightPoint]
  norm_num [h]

@[simp]
theorem leftPoint_apply_zero (t : ℝ) : leftPoint t 0 = -4 := by
  simp [leftPoint]

@[simp]
theorem leftPoint_apply_one (t : ℝ) : leftPoint t 1 = -t / 4 := by
  simp [leftPoint]

@[simp]
theorem rightPoint_apply_zero (t : ℝ) : rightPoint t 0 = 4 := by
  simp [rightPoint]

@[simp]
theorem rightPoint_apply_one (t : ℝ) : rightPoint t 1 = t / 4 := by
  simp [rightPoint]

/-- The left interval is a smooth arc. -/
theorem contDiff_leftPoint : ContDiff ℝ ∞ leftPoint := by
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · show ContDiff ℝ ∞ fun _ : ℝ => (-4 : ℝ)
    fun_prop
  · show ContDiff ℝ ∞ fun t : ℝ => -t / 4
    fun_prop
  · show ContDiff ℝ ∞ fun _ : ℝ => (0 : ℝ)
    fun_prop

/-- The right interval is a smooth arc. -/
theorem contDiff_rightPoint : ContDiff ℝ ∞ rightPoint := by
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · show ContDiff ℝ ∞ fun _ : ℝ => (4 : ℝ)
    fun_prop
  · show ContDiff ℝ ∞ fun t : ℝ => t / 4
    fun_prop
  · show ContDiff ℝ ∞ fun _ : ℝ => (0 : ℝ)
    fun_prop

/-- The left interval has nowhere vanishing velocity. -/
theorem mfderivWithin_leftPoint_ne_zero {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) leftPoint (Icc (-1 : ℝ) 1) t ≠ 0 := by
  have hg : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => -4 * q 1 :=
    contDiff_const.mul
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hinj := injective_mfderivWithin_of_leftInverse
    (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (f := leftPoint)
    (g := fun q : EuclideanSpace ℝ (Fin 3) => -4 * q 1) (s := Icc (-1 : ℝ) 1) (x := t)
    ((contDiff_leftPoint.contMDiff.mdifferentiableAt (by simp)).mdifferentiableWithinAt)
    (hg.contMDiff.mdifferentiableAt (by simp))
    (fun y => by simp only [leftPoint_apply_one]; ring)
    ((uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)).uniqueMDiffOn t ht)
  intro h0
  have h1 : ∀ v w : ℝ,
      mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) leftPoint (Icc (-1 : ℝ) 1) t v =
      mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) leftPoint (Icc (-1 : ℝ) 1) t w := by
    intro v w
    rw [h0]
    rfl
  have h2 : (1 : ℝ) = 0 := hinj (h1 1 0)
  exact one_ne_zero h2

/-- The right interval has nowhere vanishing velocity. -/
theorem mfderivWithin_rightPoint_ne_zero {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) rightPoint (Icc (-1 : ℝ) 1) t ≠ 0 := by
  have hg : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => 4 * q 1 :=
    contDiff_const.mul
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hinj := injective_mfderivWithin_of_leftInverse
    (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (f := rightPoint)
    (g := fun q : EuclideanSpace ℝ (Fin 3) => 4 * q 1) (s := Icc (-1 : ℝ) 1) (x := t)
    ((contDiff_rightPoint.contMDiff.mdifferentiableAt (by simp)).mdifferentiableWithinAt)
    (hg.contMDiff.mdifferentiableAt (by simp))
    (fun y => by simp only [rightPoint_apply_one]; ring)
    ((uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)).uniqueMDiffOn t ht)
  intro h0
  have h1 : ∀ v w : ℝ,
      mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) rightPoint (Icc (-1 : ℝ) 1) t v =
      mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) rightPoint (Icc (-1 : ℝ) 1) t w := by
    intro v w
    rw [h0]
    rfl
  have h2 : (1 : ℝ) = 0 := hinj (h1 1 0)
  exact one_ne_zero h2

/-- The left interval is an injective arc. -/
theorem leftPoint_injective : Function.Injective leftPoint := fun t t' h => by
  have := congrFun (congrArg (fun q : EuclideanSpace ℝ (Fin 3) => (q : Fin 3 → ℝ)) h) 1
  simp only [leftPoint_apply_one] at this
  linarith

/-- The right interval is an injective arc. -/
theorem rightPoint_injective : Function.Injective rightPoint := fun t t' h => by
  have := congrFun (congrArg (fun q : EuclideanSpace ℝ (Fin 3) => (q : Fin 3 → ℝ)) h) 1
  simp only [rightPoint_apply_one] at this
  linarith

/-- The two intervals are disjoint. -/
theorem leftPoint_ne_rightPoint (t t' : ℝ) : leftPoint t ≠ rightPoint t' := fun h => by
  have := congrFun (congrArg (fun q : EuclideanSpace ℝ (Fin 3) => (q : Fin 3 → ℝ)) h) 0
  simp only [leftPoint_apply_zero, rightPoint_apply_zero] at this
  norm_num at this

/-- The two intervals as a family of two framed points: the left one and the right one. -/
def points : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3) :=
  ![leftPoint, rightPoint]

/-- Each of the two intervals is a smooth arc. -/
theorem contDiff_points (i : Fin 2) : ContDiff ℝ ∞ (points i) := by
  fin_cases i
  · exact contDiff_leftPoint
  · exact contDiff_rightPoint

/-- Each of the two intervals has nowhere vanishing velocity. -/
theorem mfderivWithin_points_ne_zero (i : Fin 2) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (points i) (Icc (-1 : ℝ) 1) t ≠ 0 := by
  fin_cases i
  · exact mfderivWithin_leftPoint_ne_zero ht
  · exact mfderivWithin_rightPoint_ne_zero ht

/-- The two intervals are embedded and disjoint. -/
theorem points_eq_imp {i j : Fin 2} {t t' : ℝ} (h : points i t = points j t') :
    i = j ∧ t = t' := by
  fin_cases i <;> fin_cases j
  · exact ⟨rfl, leftPoint_injective h⟩
  · exact absurd h (leftPoint_ne_rightPoint t t')
  · exact absurd h.symm (leftPoint_ne_rightPoint t' t)
  · exact ⟨rfl, rightPoint_injective h⟩

/-- The first coordinate of a point of either interval is `±4`. -/
theorem abs_points_apply_zero (i : Fin 2) (t : ℝ) : |points i t 0| = 4 := by
  fin_cases i
  · show |leftPoint t 0| = 4
    rw [leftPoint_apply_zero]
    norm_num
  · show |rightPoint t 0| = 4
    rw [rightPoint_apply_zero]
    norm_num

/-- The two intervals lie in the slab. -/
theorem points_mem_slab (i : Fin 2) (t : ℝ) : points i t ∈ slab :=
  (abs_points_apply_zero i t).le

/-- The closed band of half-width `1/4` around the graph of `f` over `[-4, 4]`, in the plane
`z = 0`: the image of the rectangle `[0, 1] × [-1, 1]` under `slabBand f`. -/
def band (f : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | |p 0| ≤ 4 ∧ |p 1 - f (p 0)| ≤ 1 / 4 ∧ p 2 = 0}

/-- The graph of `f` over `[-4, 4]`, in the plane `z = 0`: the centre line of `band f`. -/
def graph (f : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | |p 0| ≤ 4 ∧ p 1 = f (p 0) ∧ p 2 = 0}

/-- The centre line of a band is the graph. -/
theorem setOf_slabBand_zero (f : ℝ → ℝ) :
    {x | ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ slabBand f (s, 0) = x} = graph f := by
  ext p
  constructor
  · rintro ⟨s, hs0, hs1, rfl⟩
    simp only [graph, mem_ofPred_eq, slabBand_apply_zero, slabBand_apply_one,
      slabBand_apply_two, and_true]
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by ring⟩
  · rintro ⟨h0, h1, h2⟩
    rw [abs_le] at h0
    refine ⟨(p 0 + 4) / 8, by linarith [h0.1], by linarith [h0.2], ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, slabBand_apply_zero]; ring
    · simp only [Fin.mk_one, slabBand_apply_one]
      rw [show 8 * ((p 0 + 4) / 8) - 4 = p 0 by ring, h1]
      ring
    · simpa using h2.symm

/-- The slab with the open solid cylinder of radius `1/2` about the third coordinate axis
removed. -/
def pierced : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | |p 0| ≤ 4 ∧ 1 / 4 ≤ p 0 * p 0 + p 1 * p 1}

/-- The pierced slab lies in the slab. -/
theorem pierced_subset_slab : pierced ⊆ slab := fun _ hp => hp.1

/-- The open slab `|x| < 4` is open. -/
theorem isOpen_openSlab : IsOpen {p : EuclideanSpace ℝ (Fin 3) | |p 0| < 4} := by
  have hc : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 0 :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
  exact isOpen_lt (continuous_abs.comp hc) continuous_const

/-- The part of the open slab outside the closed solid cylinder of radius `1/2` about the third
coordinate axis is open. -/
theorem isOpen_openPierced :
    IsOpen {p : EuclideanSpace ℝ (Fin 3) | |p 0| < 4 ∧ 1 / 4 < p 0 * p 0 + p 1 * p 1} := by
  have hc0 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 0 :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
  have hc1 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 1 :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
  exact (isOpen_lt (continuous_abs.comp hc0) continuous_const).inter
    (isOpen_lt continuous_const ((hc0.mul hc0).add (hc1.mul hc1)))

/-- The linear map `(x, y, z) ↦ (x / 2, y / 2, 3 z)` of `ℝ³`.  It carries the solid cylinder of
radius `1` and height `2` about the third coordinate axis onto the solid cylinder of radius `1/2`
and height `6`. -/
def pillarMap (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0 / 2, p 1 / 2, 3 * p 2]

/-- The inverse of `pillarMap`. -/
def pillarInv (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * q 0, 2 * q 1, q 2 / 3]

@[simp]
theorem pillarMap_apply_zero (p : EuclideanSpace ℝ (Fin 3)) : pillarMap p 0 = p 0 / 2 := by
  simp [pillarMap]

@[simp]
theorem pillarMap_apply_one (p : EuclideanSpace ℝ (Fin 3)) : pillarMap p 1 = p 1 / 2 := by
  simp [pillarMap]

@[simp]
theorem pillarMap_apply_two (p : EuclideanSpace ℝ (Fin 3)) : pillarMap p 2 = 3 * p 2 := by
  simp [pillarMap]

@[simp]
theorem pillarInv_apply_zero (q : EuclideanSpace ℝ (Fin 3)) : pillarInv q 0 = 2 * q 0 := by
  simp [pillarInv]

@[simp]
theorem pillarInv_apply_one (q : EuclideanSpace ℝ (Fin 3)) : pillarInv q 1 = 2 * q 1 := by
  simp [pillarInv]

@[simp]
theorem pillarInv_apply_two (q : EuclideanSpace ℝ (Fin 3)) : pillarInv q 2 = q 2 / 3 := by
  simp [pillarInv]

/-- `pillarInv` is a left inverse of `pillarMap`. -/
theorem pillarInv_pillarMap (p : EuclideanSpace ℝ (Fin 3)) : pillarInv (pillarMap p) = p := by
  ext i
  fin_cases i <;> simp [pillarInv] <;> ring

/-- `pillarInv` is a right inverse of `pillarMap`. -/
theorem pillarMap_pillarInv (q : EuclideanSpace ℝ (Fin 3)) : pillarMap (pillarInv q) = q := by
  ext i
  fin_cases i
  · simp [pillarInv, pillarMap]
  · simp [pillarInv, pillarMap]
  · simp only [pillarInv]
    simp
    ring

/-- `pillarMap` is smooth. -/
theorem contDiff_pillarMap : ContDiff ℝ ∞ pillarMap := by
  have h0 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 0 :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 1 :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h2 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · show ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 0 / 2
    fun_prop
  · show ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 1 / 2
    fun_prop
  · show ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => 3 * p 2
    fun_prop

/-- `pillarInv` is smooth. -/
theorem contDiff_pillarInv : ContDiff ℝ ∞ pillarInv := by
  have h0 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 0 :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 1 :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h2 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · show ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => 2 * p 0
    fun_prop
  · show ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => 2 * p 1
    fun_prop
  · show ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 2 / 3
    fun_prop

/-- The image of a set under `pillarMap` is the set of points whose image under `pillarInv` lies
in it. -/
theorem image_pillarMap (s : Set (EuclideanSpace ℝ (Fin 3))) :
    pillarMap '' s = {q | pillarInv q ∈ s} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_ofPred_eq, pillarInv_pillarMap]
    exact hp
  · intro hq
    exact ⟨pillarInv q, hq, pillarMap_pillarInv q⟩

/-- The solid cylinder of radius `1` and height `2` about the third coordinate axis of `ℝ³` is
convex. -/
theorem convex_solidCylinder :
    Convex ℝ {p : EuclideanSpace ℝ (Fin 3) | p 0 * p 0 + p 1 * p 1 ≤ 1 ∧ |p 2| ≤ 1} := by
  intro p hp q hq a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨hq1, hq2⟩ := hq
  rw [abs_le] at hp2 hq2 ⊢
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_nonneg ha (sub_nonneg.2 hp1), mul_nonneg hb (sub_nonneg.2 hq1),
      mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg (p 0 - q 0)) (sq_nonneg (p 1 - q 1)))]
  · nlinarith
  · nlinarith

/-- The solid cylinder of radius `1` and height `2` about the third coordinate axis of `ℝ³` is
compact. -/
theorem isCompact_solidCylinder :
    IsCompact {p : EuclideanSpace ℝ (Fin 3) | p 0 * p 0 + p 1 * p 1 ≤ 1 ∧ |p 2| ≤ 1} := by
  have hc : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 0 * p 0 + p 1 * p 1 :=
    ((continuous_apply 0).mul (continuous_apply 0)).add
      ((continuous_apply 1).mul (continuous_apply 1))
  refine Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le hc continuous_const).inter
      (isClosed_le (continuous_abs.comp (continuous_apply 2)) continuous_const))
    ((Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := 2)).subset ?_)
  rintro p ⟨h1, h2⟩
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num),
    Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [abs_le] at h2
  nlinarith

/-- The solid cylinder of radius `1` and height `2` about the third coordinate axis of `ℝ³` has
unique differentials: it is a convex set with interior points. -/
theorem uniqueMDiffOn_solidCylinder :
    UniqueMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      {p : EuclideanSpace ℝ (Fin 3) | p 0 * p 0 + p 1 * p 1 ≤ 1 ∧ |p 2| ≤ 1} := by
  have hc : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 0 * p 0 + p 1 * p 1 :=
    ((continuous_apply 0).mul (continuous_apply 0)).add
      ((continuous_apply 1).mul (continuous_apply 1))
  have ho : IsOpen {p : EuclideanSpace ℝ (Fin 3) | p 0 * p 0 + p 1 * p 1 < 1 ∧ |p 2| < 1} :=
    (isOpen_lt hc continuous_const).inter
      (isOpen_lt (continuous_abs.comp (continuous_apply 2)) continuous_const)
  refine (uniqueDiffOn_convex convex_solidCylinder ⟨0, mem_interior.2
    ⟨_, fun p hp => ⟨hp.1.le, hp.2.le⟩, ho, ?_⟩⟩).uniqueMDiffOn
  simp

/-- The differential of `pillarMap` within the solid cylinder of radius `1` and height `2` is
injective at every point of the cylinder. -/
theorem injective_mfderivWithin_pillarMap {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ {p : EuclideanSpace ℝ (Fin 3) | p 0 * p 0 + p 1 * p 1 ≤ 1 ∧ |p 2| ≤ 1}) :
    Function.Injective (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) pillarMap
      {p : EuclideanSpace ℝ (Fin 3) | p 0 * p 0 + p 1 * p 1 ≤ 1 ∧ |p 2| ≤ 1} p) :=
  injective_mfderivWithin_of_leftInverse
    ((contDiff_pillarMap.contMDiff.mdifferentiableAt (by simp)).mdifferentiableWithinAt)
    (contDiff_pillarInv.contMDiff.mdifferentiableAt (by simp)) pillarInv_pillarMap
    (uniqueMDiffOn_solidCylinder p hp)

/-! ### A band inside and outside the standard ball -/

/-- Inside the standard ball, the band around the graph of `f` is the part of the plane `z = 0`
within `1/4` of the graph. -/
theorem band_inter_standardBall_eq (f : ℝ → ℝ) :
    band f ∩ standardBall = {p | p 2 = 0 ∧ |p 1 - f (p 0)| ≤ 1 / 4} ∩ standardBall := by
  ext p
  simp only [band, mem_inter_iff, mem_ofPred_eq, mem_standardBall_iff]
  constructor
  · rintro ⟨⟨-, h1, h2⟩, hB⟩
    exact ⟨⟨h2, h1⟩, hB⟩
  · rintro ⟨⟨h2, h1⟩, hB⟩
    exact ⟨⟨hB.1.trans (by norm_num), h1, h2⟩, hB⟩

/-- Outside the standard ball, the band around the graph of a function `f` with `|f| ≤ 1` that
vanishes where `x² ≥ 2` is the straight band. -/
theorem band_diff_standardBall_eq {f : ℝ → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (h0 : ∀ x, 2 ≤ x * x → f x = 0) :
    band f \ standardBall = band (fun _ => 0) \ standardBall := by
  ext p
  simp only [band, mem_sdiff, mem_ofPred_eq, mem_standardBall_iff, sub_zero]
  have key : p 2 = 0 → |p 1| ≤ 5 / 4 → ¬ (|p 0| ≤ 3 ∧ |p 1| ≤ 3 ∧ |p 2| ≤ 3) →
      f (p 0) = 0 := by
    intro h2 h1 hB
    apply h0
    by_contra hlt
    apply hB
    refine ⟨abs_le.2 ⟨by nlinarith, by nlinarith⟩, h1.trans (by norm_num), ?_⟩
    rw [h2]
    norm_num
  constructor
  · rintro ⟨⟨h0', h1, h2⟩, hB⟩
    have hfp := hf (p 0)
    have h1' : |p 1| ≤ 5 / 4 := by
      rw [abs_le] at h1 hfp ⊢
      exact ⟨by linarith [h1.1, hfp.1], by linarith [h1.2, hfp.2]⟩
    have := key h2 h1' hB
    rw [this, sub_zero] at h1
    exact ⟨⟨h0', h1, h2⟩, hB⟩
  · rintro ⟨⟨h0', h1, h2⟩, hB⟩
    have := key h2 (h1.trans (by norm_num)) hB
    refine ⟨⟨h0', ?_, h2⟩, hB⟩
    rw [this, sub_zero]
    exact h1

/-! ### A second pillar in the same hole, and the pierced slab cut in two -/

/-- The pierced slab with the open layer `4 < z < 5` removed.  It falls into a lower piece
`z ≤ 4`, which contains the part of the standard ball outside the open cylinder, and an upper
piece `z ≥ 5`. -/
def cutPierced : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p ∈ pierced ∧ (p 2 ≤ 4 ∨ 5 ≤ p 2)}

/-- The part `7 ≤ z ≤ 13` of the closed solid cylinder of radius `1/2` about the third coordinate
axis: a pillar in the hole of the upper piece of `cutPierced`. -/
def upperPillar : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 * p 0 + p 1 * p 1 ≤ 1 / 4 ∧ |p 2 - 10| ≤ 3}

/-- The cut pierced slab lies in the slab. -/
theorem cutPierced_subset_slab : cutPierced ⊆ slab := fun _ hp => hp.1.1

/-- The map `(x, y, z) ↦ (x / 2, y / 2, 3 z + 10)` of `ℝ³`: `pillarMap` followed by the translation
by `10` along the third coordinate axis.  It carries the solid cylinder of radius `1` and height
`2` about that axis onto `upperPillar`. -/
def upperPillarMap (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  pillarMap p + EuclideanSpace.single 2 10

/-- The inverse of `upperPillarMap`. -/
def upperPillarInv (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  pillarInv (q - EuclideanSpace.single 2 10)

@[simp]
theorem upperPillarInv_apply_zero (q : EuclideanSpace ℝ (Fin 3)) :
    upperPillarInv q 0 = 2 * q 0 := by
  simp [upperPillarInv]

@[simp]
theorem upperPillarInv_apply_one (q : EuclideanSpace ℝ (Fin 3)) :
    upperPillarInv q 1 = 2 * q 1 := by
  simp [upperPillarInv]

@[simp]
theorem upperPillarInv_apply_two (q : EuclideanSpace ℝ (Fin 3)) :
    upperPillarInv q 2 = (q 2 - 10) / 3 := by
  simp [upperPillarInv]

/-- `upperPillarInv` is a left inverse of `upperPillarMap`. -/
theorem upperPillarInv_upperPillarMap (p : EuclideanSpace ℝ (Fin 3)) :
    upperPillarInv (upperPillarMap p) = p := by
  rw [upperPillarInv, upperPillarMap, add_sub_cancel_right, pillarInv_pillarMap]

/-- `upperPillarInv` is a right inverse of `upperPillarMap`. -/
theorem upperPillarMap_upperPillarInv (q : EuclideanSpace ℝ (Fin 3)) :
    upperPillarMap (upperPillarInv q) = q := by
  rw [upperPillarInv, upperPillarMap, pillarMap_pillarInv, sub_add_cancel]

/-- `upperPillarMap` is smooth. -/
theorem contDiff_upperPillarMap : ContDiff ℝ ∞ upperPillarMap :=
  contDiff_pillarMap.add contDiff_const

/-- `upperPillarInv` is smooth. -/
theorem contDiff_upperPillarInv : ContDiff ℝ ∞ upperPillarInv :=
  contDiff_pillarInv.comp (contDiff_id.sub contDiff_const)

/-- The image of a set under `upperPillarMap` is the set of points whose image under
`upperPillarInv` lies in it. -/
theorem image_upperPillarMap (s : Set (EuclideanSpace ℝ (Fin 3))) :
    upperPillarMap '' s = {q | upperPillarInv q ∈ s} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_ofPred_eq, upperPillarInv_upperPillarMap]
    exact hp
  · intro hq
    exact ⟨upperPillarInv q, hq, upperPillarMap_upperPillarInv q⟩

/-- The differential of `upperPillarMap` within the solid cylinder of radius `1` and height `2`
is injective at every point of the cylinder. -/
theorem injective_mfderivWithin_upperPillarMap {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ {p : EuclideanSpace ℝ (Fin 3) | p 0 * p 0 + p 1 * p 1 ≤ 1 ∧ |p 2| ≤ 1}) :
    Function.Injective (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) upperPillarMap
      {p : EuclideanSpace ℝ (Fin 3) | p 0 * p 0 + p 1 * p 1 ≤ 1 ∧ |p 2| ≤ 1} p) :=
  injective_mfderivWithin_of_leftInverse
    ((contDiff_upperPillarMap.contMDiff.mdifferentiableAt (by simp)).mdifferentiableWithinAt)
    (contDiff_upperPillarInv.contMDiff.mdifferentiableAt (by simp)) upperPillarInv_upperPillarMap
    (uniqueMDiffOn_solidCylinder p hp)

/-- `upperPillarMap` carries the solid cylinder of radius `1` and height `2` onto the upper
pillar. -/
theorem image_upperPillarMap_solidCylinder :
    upperPillarMap '' {p | p 0 * p 0 + p 1 * p 1 ≤ 1 ∧ |p 2| ≤ 1} = upperPillar := by
  rw [image_upperPillarMap]
  ext q
  simp only [upperPillar, mem_ofPred_eq, upperPillarInv_apply_zero, upperPillarInv_apply_one,
    upperPillarInv_apply_two]
  rw [abs_div, abs_of_pos (zero_lt_three' ℝ), div_le_one (zero_lt_three' ℝ)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, h2⟩

/-- The upper pillar meets the cut pierced slab exactly in the image of the lateral surface of
the solid cylinder. -/
theorem upperPillar_inter_cutPierced :
    upperPillar ∩ cutPierced =
      upperPillarMap '' {p | p 0 * p 0 + p 1 * p 1 = 1 ∧ |p 2| ≤ 1} := by
  rw [image_upperPillarMap]
  ext q
  simp only [upperPillar, cutPierced, pierced, mem_inter_iff, mem_ofPred_eq,
    upperPillarInv_apply_zero, upperPillarInv_apply_one, upperPillarInv_apply_two]
  rw [abs_div, abs_of_pos (zero_lt_three' ℝ), div_le_one (zero_lt_three' ℝ)]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨-, h3⟩, -⟩
    exact ⟨by linarith, h2⟩
  · rintro ⟨h1, h2⟩
    have h0 : |q 0| ≤ 4 :=
      abs_le.2 ⟨by nlinarith [mul_self_nonneg (q 1)], by nlinarith [mul_self_nonneg (q 1)]⟩
    rw [abs_le] at h2
    exact ⟨⟨by linarith, abs_le.2 h2⟩, ⟨h0, by linarith⟩, Or.inr (by linarith [h2.1])⟩

/-- `upperPillarMap` carries the unit circle of the plane `z = 0` onto the circle of radius `1/2`
in the plane `z = 10`. -/
theorem image_upperPillarMap_circle :
    upperPillarMap '' {p | p 0 * p 0 + p 1 * p 1 = 1 ∧ p 2 = 0} =
      {p | p 0 * p 0 + p 1 * p 1 = 1 / 4 ∧ p 2 = 10} := by
  rw [image_upperPillarMap]
  ext q
  simp only [mem_ofPred_eq, upperPillarInv_apply_zero, upperPillarInv_apply_one,
    upperPillarInv_apply_two]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith [(div_eq_zero_iff.1 h2).resolve_right (by norm_num)]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by rw [h2]; norm_num⟩

end SlabBand

namespace ColumnBand

open SlabBand

/-- The column `|x| ≤ 4`, `|y| ≤ 4` of `ℝ³`. -/
def column : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | |p 0| ≤ 4 ∧ |p 1| ≤ 4}

/-- An interval in the face `x = 4 α` of the column, centred at `(4 α, 0, 0)`; for `α = 1` it is
run through in the direction of increasing `y` and for `α = -1` in the direction of decreasing
`y`. -/
def xPoint (α t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[4 * α, α * t / 4, 0]

/-- An interval in the face `y = 4 β` of the column, centred at `(0, 4 β, 0)`; for `β = 1` it is
run through in the direction of decreasing `x` and for `β = -1` in the direction of increasing
`x`. -/
def yPoint (β t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(β * t) / 4, 4 * β, 0]

/-- The four intervals on the faces `x = 4`, `y = 4`, `x = -4`, `y = -4` of the column, in this
order; seen from above, they are run through counterclockwise. -/
def facePoints : Fin 4 → ℝ → EuclideanSpace ℝ (Fin 3) :=
  ![xPoint 1, yPoint 1, xPoint (-1), yPoint (-1)]

@[simp]
theorem xPoint_apply_zero (α t : ℝ) : xPoint α t 0 = 4 * α := by
  simp [xPoint]

@[simp]
theorem xPoint_apply_one (α t : ℝ) : xPoint α t 1 = α * t / 4 := by
  simp [xPoint]

@[simp]
theorem xPoint_apply_two (α t : ℝ) : xPoint α t 2 = 0 := by
  simp [xPoint]

@[simp]
theorem yPoint_apply_zero (β t : ℝ) : yPoint β t 0 = -(β * t) / 4 := by
  simp [yPoint]

@[simp]
theorem yPoint_apply_one (β t : ℝ) : yPoint β t 1 = 4 * β := by
  simp [yPoint]

@[simp]
theorem yPoint_apply_two (β t : ℝ) : yPoint β t 2 = 0 := by
  simp [yPoint]

/-- The intervals on the faces `x = ±4` are smooth arcs. -/
theorem contDiff_xPoint (α : ℝ) : ContDiff ℝ ∞ (xPoint α) := by
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · show ContDiff ℝ ∞ fun _ : ℝ => 4 * α
    fun_prop
  · show ContDiff ℝ ∞ fun t : ℝ => α * t / 4
    fun_prop
  · show ContDiff ℝ ∞ fun _ : ℝ => (0 : ℝ)
    fun_prop

/-- The intervals on the faces `y = ±4` are smooth arcs. -/
theorem contDiff_yPoint (β : ℝ) : ContDiff ℝ ∞ (yPoint β) := by
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · show ContDiff ℝ ∞ fun t : ℝ => -(β * t) / 4
    fun_prop
  · show ContDiff ℝ ∞ fun _ : ℝ => 4 * β
    fun_prop
  · show ContDiff ℝ ∞ fun _ : ℝ => (0 : ℝ)
    fun_prop

/-- The four intervals are smooth arcs. -/
theorem contDiff_facePoints (i : Fin 4) : ContDiff ℝ ∞ (facePoints i) := by
  fin_cases i
  · exact contDiff_xPoint 1
  · exact contDiff_yPoint 1
  · exact contDiff_xPoint (-1)
  · exact contDiff_yPoint (-1)

/-- A smooth arc in `ℝ³` one of whose coordinates, multiplied by a constant, is the parameter has
nowhere vanishing velocity. -/
theorem mfderivWithin_ne_zero_of_apply {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContDiff ℝ ∞ c)
    (i : Fin 3) (k : ℝ) (hk : ∀ t, k * c t i = t) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) c (Icc (-1 : ℝ) 1) t ≠ 0 := by
  have hg : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => k * q i :=
    contDiff_const.mul (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hinj := injective_mfderivWithin_of_leftInverse
    (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (f := c)
    (g := fun q : EuclideanSpace ℝ (Fin 3) => k * q i) (s := Icc (-1 : ℝ) 1) (x := t)
    ((hc.contMDiff.mdifferentiableAt (by simp)).mdifferentiableWithinAt)
    (hg.contMDiff.mdifferentiableAt (by simp)) hk
    ((uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)).uniqueMDiffOn t ht)
  intro h0
  have h1 : ∀ v w : ℝ,
      mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) c (Icc (-1 : ℝ) 1) t v =
      mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) c (Icc (-1 : ℝ) 1) t w := by
    intro v w
    rw [h0]
    rfl
  have h2 : (1 : ℝ) = 0 := hinj (h1 1 0)
  exact one_ne_zero h2

/-- The four intervals have nowhere vanishing velocity. -/
theorem mfderivWithin_facePoints_ne_zero (i : Fin 4) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (facePoints i) (Icc (-1 : ℝ) 1) t ≠ 0 := by
  fin_cases i
  · exact mfderivWithin_ne_zero_of_apply (contDiff_xPoint 1) 1 4
      (fun t => by rw [xPoint_apply_one]; ring) ht
  · exact mfderivWithin_ne_zero_of_apply (contDiff_yPoint 1) 0 (-4)
      (fun t => by rw [yPoint_apply_zero]; ring) ht
  · exact mfderivWithin_ne_zero_of_apply (contDiff_xPoint (-1)) 1 (-4)
      (fun t => by rw [xPoint_apply_one]; ring) ht
  · exact mfderivWithin_ne_zero_of_apply (contDiff_yPoint (-1)) 0 4
      (fun t => by rw [yPoint_apply_zero]; ring) ht

/-- The four intervals are embedded and pairwise disjoint. -/
theorem facePoints_eq_imp {i j : Fin 4} {t t' : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (ht' : t' ∈ Icc (-1 : ℝ) 1) (h : facePoints i t = facePoints j t') : i = j ∧ t = t' := by
  have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) h
  have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) h
  obtain ⟨ht1, ht2⟩ := ht
  obtain ⟨ht1', ht2'⟩ := ht'
  fin_cases i <;> fin_cases j <;>
    simp only [facePoints, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.head_cons, Matrix.tail_cons, xPoint_apply_zero, xPoint_apply_one, yPoint_apply_zero,
      yPoint_apply_one] at h0 h1 <;>
    first
      | exact ⟨rfl, by linarith⟩
      | (exfalso; linarith)

/-- A point of a region of `ℝ³` inside the set `|p i| ≤ c` at which `|p i| = c` is a frontier
point of the region. -/
theorem mem_frontier_of_abs_apply_eq {N : Set (EuclideanSpace ℝ (Fin 3))} {i : Fin 3} {c : ℝ}
    (hN : N ⊆ {p | |p i| ≤ c}) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ N) (h : |p i| = c) :
    p ∈ frontier N := by
  refine ⟨subset_closure hp, fun hi => ?_⟩
  have h1 : p ∈ interior {q : EuclideanSpace ℝ (Fin 3) | |q i| ≤ c} := interior_mono hN hi
  have h2 : {q : EuclideanSpace ℝ (Fin 3) | |q i| ≤ c} =
      (fun q : EuclideanSpace ℝ (Fin 3) => q i) ⁻¹' Icc (-c) c := by
    ext q
    simp [abs_le]
  rw [h2, ← (isOpenMap_apply i).preimage_interior_eq_interior_preimage (continuous_apply i),
    interior_Icc] at h1
  have h3 : |p i| < c := abs_lt.2 h1
  exact absurd h (ne_of_lt h3)

/-- The part `|x| < 4`, `|y| < 4` of the column is open. -/
theorem isOpen_openColumn :
    IsOpen {p : EuclideanSpace ℝ (Fin 3) | |p 0| < 4 ∧ |p 1| < 4} :=
  (isOpen_lt (continuous_abs.comp (continuous_apply 0)) continuous_const).inter
    (isOpen_lt (continuous_abs.comp (continuous_apply 1)) continuous_const)

/-- The standard ball lies in the interior of the column. -/
theorem standardBall_subset_interior_column : standardBall ⊆ interior column := by
  have hsub : {p : EuclideanSpace ℝ (Fin 3) | |p 0| < 4 ∧ |p 1| < 4} ⊆ column :=
    fun q hq => ⟨hq.1.le, hq.2.le⟩
  intro p hp
  rw [mem_standardBall_iff] at hp
  exact interior_maximal hsub isOpen_openColumn
    ⟨lt_of_le_of_lt hp.1 (by norm_num), lt_of_le_of_lt hp.2.1 (by norm_num)⟩

/-- A point of the column with `|x| = 4` or `|y| = 4` is a frontier point of the column. -/
theorem mem_frontier_column {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ column)
    (h : |p 0| = 4 ∨ |p 1| = 4) : p ∈ frontier column := by
  rcases h with h | h
  · exact mem_frontier_of_abs_apply_eq (i := 0) (c := 4) (fun q hq => hq.1) hp h
  · exact mem_frontier_of_abs_apply_eq (i := 1) (c := 4) (fun q hq => hq.2) hp h

/-- A point with `|x| < 4` and `|y| < 4` is not a frontier point of the column. -/
theorem notMem_frontier_column {p : EuclideanSpace ℝ (Fin 3)} (h0 : |p 0| < 4) (h1 : |p 1| < 4) :
    p ∉ frontier column :=
  notMem_frontier_of_isOpen isOpen_openColumn
    (fun q hq => (⟨hq.1.le, hq.2.le⟩ : |q 0| ≤ 4 ∧ |q 1| ≤ 4))
    (show p ∈ {p : EuclideanSpace ℝ (Fin 3) | |p 0| < 4 ∧ |p 1| < 4} from ⟨h0, h1⟩)

/-- The intervals in the faces `x = ±4` lie in the column, on its frontier. -/
theorem xPoint_mem_frontier {α : ℝ} (hα : |α| = 1) {t : ℝ} (ht : |t| ≤ 1) :
    xPoint α t ∈ frontier column := by
  have h0 : |xPoint α t 0| = 4 := by
    rw [xPoint_apply_zero, abs_mul, hα]
    norm_num
  have h1 : |xPoint α t 1| ≤ 4 := by
    rw [xPoint_apply_one, abs_div, abs_mul, hα, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  exact mem_frontier_column ⟨h0.le, h1⟩ (Or.inl h0)

/-- The intervals in the faces `y = ±4` lie in the column, on its frontier. -/
theorem yPoint_mem_frontier {β : ℝ} (hβ : |β| = 1) {t : ℝ} (ht : |t| ≤ 1) :
    yPoint β t ∈ frontier column := by
  have h1 : |yPoint β t 1| = 4 := by
    rw [yPoint_apply_one, abs_mul, hβ]
    norm_num
  have h0 : |yPoint β t 0| ≤ 4 := by
    rw [yPoint_apply_zero, abs_div, abs_neg, abs_mul, hβ, one_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  exact mem_frontier_column ⟨h0, h1.le⟩ (Or.inr h1)

/-- The four intervals lie on the frontier of the column. -/
theorem facePoints_mem_frontier (i : Fin 4) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    facePoints i t ∈ frontier column := by
  have ht' : |t| ≤ 1 := abs_le.2 ht
  have hm : |(-1 : ℝ)| = 1 := by norm_num
  fin_cases i
  · exact xPoint_mem_frontier abs_one ht'
  · exact yPoint_mem_frontier abs_one ht'
  · exact xPoint_mem_frontier hm ht'
  · exact yPoint_mem_frontier hm ht'

/-! ### The two bands of the crossing -/

/-- The upper band of the standard crossing, stretched across the column: the point `(s, t)` goes
to `(8 s - 4, t / 4, hill (8 s - 4))`. -/
def overBand (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  overStrip (8 * q.1 - 4, q.2)

/-- The lower band of the standard crossing, stretched across the column: the point `(s, t)` goes
to `(-t / 4, 8 s - 4, -hill (8 s - 4))`. -/
def underBand (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  underStrip (8 * q.1 - 4, -q.2)

@[simp]
theorem overBand_apply_zero (q : ℝ × ℝ) : overBand q 0 = 8 * q.1 - 4 := by
  simp [overBand]

@[simp]
theorem overBand_apply_one (q : ℝ × ℝ) : overBand q 1 = q.2 / 4 := by
  simp [overBand]

@[simp]
theorem overBand_apply_two (q : ℝ × ℝ) : overBand q 2 = hill (8 * q.1 - 4) := by
  simp [overBand]

@[simp]
theorem underBand_apply_zero (q : ℝ × ℝ) : underBand q 0 = -q.2 / 4 := by
  simp [underBand]

@[simp]
theorem underBand_apply_one (q : ℝ × ℝ) : underBand q 1 = 8 * q.1 - 4 := by
  simp [underBand]

@[simp]
theorem underBand_apply_two (q : ℝ × ℝ) : underBand q 2 = -hill (8 * q.1 - 4) := by
  simp [underBand]

/-- The upper band is a smooth map. -/
theorem contDiff_overBand : ContDiff ℝ ∞ overBand := by
  have hh : ContDiff ℝ ∞ fun q : ℝ × ℝ => hill (8 * q.1 - 4) :=
    contDiff_hill.comp (by fun_prop)
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · show ContDiff ℝ ∞ fun q : ℝ × ℝ => overBand q 0
    simp only [overBand_apply_zero]
    fun_prop
  · show ContDiff ℝ ∞ fun q : ℝ × ℝ => overBand q 1
    simp only [overBand_apply_one]
    fun_prop
  · show ContDiff ℝ ∞ fun q : ℝ × ℝ => overBand q 2
    simp only [overBand_apply_two]
    exact hh

/-- The lower band is a smooth map. -/
theorem contDiff_underBand : ContDiff ℝ ∞ underBand := by
  have hh : ContDiff ℝ ∞ fun q : ℝ × ℝ => hill (8 * q.1 - 4) :=
    contDiff_hill.comp (by fun_prop)
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · show ContDiff ℝ ∞ fun q : ℝ × ℝ => underBand q 0
    simp only [underBand_apply_zero]
    fun_prop
  · show ContDiff ℝ ∞ fun q : ℝ × ℝ => underBand q 1
    simp only [underBand_apply_one]
    fun_prop
  · show ContDiff ℝ ∞ fun q : ℝ × ℝ => underBand q 2
    simp only [underBand_apply_two]
    exact hh.neg

/-- A smooth map of the plane to `ℝ³` with a left inverse which is an affine function of the
coordinates has injective differential within the rectangle `[0, 1] × [-1, 1]`. -/
theorem injective_mfderivWithin_of_coordInverse {a : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (ha : ContDiff ℝ ∞ a) (i j : Fin 3) (c d k : ℝ)
    (hinv : ∀ q, ((a q i + c) / d, k * a q j) = q) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) a
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p) := by
  have hi : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v i :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hj : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v j :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hg : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => ((v i + c) / d, k * v j) := by
    fun_prop
  exact injective_mfderivWithin_of_leftInverse
    ((ha.contMDiff.mdifferentiableAt (by simp)).mdifferentiableWithinAt)
    (hg.contMDiff.mdifferentiableAt (by simp)) hinv (uniqueMDiffOn_rect p hp)

/-- The upper band has injective differential within the rectangle. -/
theorem injective_mfderivWithin_overBand {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) overBand
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p) :=
  injective_mfderivWithin_of_coordInverse contDiff_overBand 0 1 4 8 4
    (fun q => by
      simp only [overBand_apply_zero, overBand_apply_one]
      exact Prod.ext (by simp) (by simp; ring)) hp

/-- The lower band has injective differential within the rectangle. -/
theorem injective_mfderivWithin_underBand {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) underBand
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p) :=
  injective_mfderivWithin_of_coordInverse contDiff_underBand 1 0 4 8 (-4)
    (fun q => by
      simp only [underBand_apply_zero, underBand_apply_one]
      exact Prod.ext (by simp) (by simp; ring)) hp

/-- The upper band is injective. -/
theorem overBand_injective : Function.Injective overBand := fun p q h => by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  simp only [overBand_apply_zero, overBand_apply_one] at h0 h1
  exact Prod.ext (by linarith) (by linarith)

/-- The lower band is injective. -/
theorem underBand_injective : Function.Injective underBand := fun p q h => by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  simp only [underBand_apply_zero, underBand_apply_one] at h0 h1
  exact Prod.ext (by linarith) (by linarith)

/-- The upper and the lower band are disjoint. -/
theorem overBand_ne_underBand {p q : ℝ × ℝ} (hp : p.2 ∈ Icc (-1 : ℝ) 1) :
    overBand p ≠ underBand q := by
  intro h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp only [overBand_apply_one, underBand_apply_one, overBand_apply_two,
    underBand_apply_two] at h1 h2
  have hq : hill (8 * q.1 - 4) = 0 := by
    linarith [hill_nonneg (8 * p.1 - 4), hill_nonneg (8 * q.1 - 4)]
  have hq' : 1 ≤ |8 * q.1 - 4| := hill_eq_zero_iff.1 hq
  rw [← h1] at hq'
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hq'
  have := abs_le.2 hp
  linarith

/-- The upper band lies in the column, and away from its two ends it stays off the faces. -/
theorem overBand_mem_column {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    overBand q ∈ column ∧ (0 < q.1 → q.1 < 1 → |overBand q 0| < 4 ∧ |overBand q 1| < 4) := by
  have h1 : |q.2 / 4| < 4 := abs_lt.2 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
  refine ⟨⟨?_, ?_⟩, fun h0 h1' => ⟨?_, ?_⟩⟩
  · rw [overBand_apply_zero]
    exact abs_le.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
  · rw [overBand_apply_one]
    exact h1.le
  · rw [overBand_apply_zero]
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  · rw [overBand_apply_one]
    exact h1

/-- The lower band lies in the column, and away from its two ends it stays off the faces. -/
theorem underBand_mem_column {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    underBand q ∈ column ∧ (0 < q.1 → q.1 < 1 → |underBand q 0| < 4 ∧ |underBand q 1| < 4) := by
  have h1 : |-q.2 / 4| < 4 := abs_lt.2 ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩
  refine ⟨⟨?_, ?_⟩, fun h0 h1' => ⟨?_, ?_⟩⟩
  · rw [underBand_apply_zero]
    exact h1.le
  · rw [underBand_apply_one]
    exact abs_le.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
  · rw [underBand_apply_zero]
    exact h1
  · rw [underBand_apply_one]
    exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- The ends of the upper band are the intervals in the faces `x = -4` and `x = 4`. -/
theorem overBand_ends (t : ℝ) :
    overBand (0, t) = xPoint (-1) (-t) ∧ overBand (1, t) = xPoint 1 t := by
  have h4 : hill (-4) = 0 := hill_of_one_le (by norm_num)
  have h4' : hill (8 - 4) = 0 := hill_of_one_le (by norm_num)
  constructor
  · ext i
    fin_cases i
    · simp
    · simp
    · simp [h4]
  · ext i
    fin_cases i
    · simp
      norm_num
    · simp
    · simp [h4']

/-- The ends of the lower band are the intervals in the faces `y = -4` and `y = 4`. -/
theorem underBand_ends (t : ℝ) :
    underBand (0, t) = yPoint (-1) (-t) ∧ underBand (1, t) = yPoint 1 t := by
  have h4 : hill (-4) = 0 := hill_of_one_le (by norm_num)
  have h4' : hill (8 - 4) = 0 := hill_of_one_le (by norm_num)
  constructor
  · ext i
    fin_cases i
    · simp
    · simp
    · simp [h4]
  · ext i
    fin_cases i
    · simp
    · simp
      norm_num
    · simp [h4']

/-! ### The bands of the smoothings -/

/-- The coordinate across a band of a smoothing at the parameter `(s, t)`: it is `-α β t / 2`. -/
def turnW (α β : ℝ) (q : ℝ × ℝ) : ℝ :=
  -(α * β * q.2) / 2

/-- The coordinate along a band of a smoothing at the parameter `(s, t)`: it runs from
`-(4 - w / 2)` to `4 - w / 2`, where `w` is the coordinate across the band. -/
def turnU (α β : ℝ) (q : ℝ × ℝ) : ℝ :=
  (2 * q.1 - 1) * (4 - turnW α β q / 2)

/-- A band of a smoothing of the standard crossing, stretched across the column.  In terms of
`u = β y - α x` and `w = α x + β y - smoothAbs u` it is the rectangle-like region `|w| ≤ 1/2`,
`|u| ≤ 4 - w / 2` of the plane `z = 0`; it joins the interval in the face `x = 4 α` of the column
to the interval in the face `y = 4 β`. -/
def turnBand (α β : ℝ) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[α * ((smoothAbs (turnU α β q) + turnW α β q - turnU α β q) / 2),
    β * ((turnU α β q + smoothAbs (turnU α β q) + turnW α β q) / 2), 0]

/-- A left inverse of `turnBand α β` on the rectangle `[0, 1] × [-1, 1]`. -/
def turnInv (α β : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ :=
  (((β * p 1 - α * p 0) /
      (4 - (α * p 0 + β * p 1 - smoothAbs (β * p 1 - α * p 0)) / 2) + 1) / 2,
    -(2 * (α * β) * (α * p 0 + β * p 1 - smoothAbs (β * p 1 - α * p 0))))

@[simp]
theorem turnBand_apply_zero (α β : ℝ) (q : ℝ × ℝ) :
    turnBand α β q 0 = α * ((smoothAbs (turnU α β q) + turnW α β q - turnU α β q) / 2) := by
  simp [turnBand]

@[simp]
theorem turnBand_apply_one (α β : ℝ) (q : ℝ × ℝ) :
    turnBand α β q 1 = β * ((turnU α β q + smoothAbs (turnU α β q) + turnW α β q) / 2) := by
  simp [turnBand]

@[simp]
theorem turnBand_apply_two (α β : ℝ) (q : ℝ × ℝ) : turnBand α β q 2 = 0 := by
  simp [turnBand]

/-- The coordinate `u = β y - α x` of a point of a band of a smoothing. -/
theorem turnBand_u {α β : ℝ} (hα : α * α = 1) (hβ : β * β = 1) (q : ℝ × ℝ) :
    β * turnBand α β q 1 - α * turnBand α β q 0 = turnU α β q := by
  rw [turnBand_apply_zero, turnBand_apply_one]
  linear_combination ((turnU α β q + smoothAbs (turnU α β q) + turnW α β q) / 2) * hβ -
    ((smoothAbs (turnU α β q) + turnW α β q - turnU α β q) / 2) * hα

/-- The coordinate `w = α x + β y - smoothAbs u` of a point of a band of a smoothing. -/
theorem turnBand_w {α β : ℝ} (hα : α * α = 1) (hβ : β * β = 1) (q : ℝ × ℝ) :
    α * turnBand α β q 0 + β * turnBand α β q 1 -
      smoothAbs (β * turnBand α β q 1 - α * turnBand α β q 0) = turnW α β q := by
  rw [turnBand_u hα hβ, turnBand_apply_zero, turnBand_apply_one]
  linear_combination ((turnU α β q + smoothAbs (turnU α β q) + turnW α β q) / 2) * hβ +
    ((smoothAbs (turnU α β q) + turnW α β q - turnU α β q) / 2) * hα

/-- Across the band the coordinate `w` stays in `[-1/2, 1/2]`. -/
theorem abs_turnW_le {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1) {q : ℝ × ℝ} (hq : |q.2| ≤ 1) :
    |turnW α β q| ≤ 1 / 2 := by
  rw [turnW, abs_div, abs_neg, abs_mul, abs_mul, hα, hβ, one_mul, one_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- `turnInv α β` is a left inverse of `turnBand α β` where `w ≠ 8`. -/
theorem turnInv_turnBand {α β : ℝ} (hα : α * α = 1) (hβ : β * β = 1) {q : ℝ × ℝ}
    (hw : 4 - turnW α β q / 2 ≠ 0) : turnInv α β (turnBand α β q) = q := by
  unfold turnInv
  rw [turnBand_w hα hβ, turnBand_u hα hβ]
  refine Prod.ext ?_ ?_
  · show (turnU α β q / (4 - turnW α β q / 2) + 1) / 2 = q.1
    rw [turnU, mul_div_assoc, div_self hw]
    ring
  · show -(2 * (α * β) * turnW α β q) = q.2
    rw [turnW]
    linear_combination (q.2 * β * β) * hα + q.2 * hβ

/-- Bound for the rounded absolute value on a band of a smoothing. -/
theorem smoothAbs_add_le {u w : ℝ} (hw : |w| ≤ 1 / 2) (hu : |u| ≤ 4 - w / 2) :
    smoothAbs u + w + |u| ≤ 8 := by
  rw [abs_le] at hw
  rcases le_or_gt 2 (u * u) with h | h
  · rw [smoothAbs_eq_abs h]
    linarith
  · have h1 := smoothAbs_le u
    have h2 : |u| < 3 / 2 := by
      by_contra hc
      rw [not_lt] at hc
      have : (3 / 2 : ℝ) * (3 / 2) ≤ |u| * |u| := mul_le_mul hc hc (by norm_num) (abs_nonneg u)
      rw [abs_mul_abs_self] at this
      linarith
    linarith [hw.2]

/-- Strict bound for the rounded absolute value away from the ends of a band of a smoothing. -/
theorem smoothAbs_add_lt {u w : ℝ} (hw : |w| ≤ 1 / 2) (hu : |u| < 4 - w / 2) :
    smoothAbs u + w + |u| < 8 := by
  rw [abs_le] at hw
  rcases le_or_gt 2 (u * u) with h | h
  · rw [smoothAbs_eq_abs h]
    linarith
  · have h1 := smoothAbs_le u
    have h2 : |u| < 3 / 2 := by
      by_contra hc
      rw [not_lt] at hc
      have : (3 / 2 : ℝ) * (3 / 2) ≤ |u| * |u| := mul_le_mul hc hc (by norm_num) (abs_nonneg u)
      rw [abs_mul_abs_self] at this
      linarith
    linarith [hw.2]

/-- Along the band the coordinate `u` stays in `[-(4 - w / 2), 4 - w / 2]`. -/
theorem abs_turnU_le {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1) {q : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) : |turnU α β q| ≤ 4 - turnW α β q / 2 := by
  have hw := abs_le.1 (abs_turnW_le hα hβ (abs_le.2 hq.2))
  have hpos : 0 < 4 - turnW α β q / 2 := by linarith [hw.2]
  rw [turnU, abs_mul, abs_of_pos hpos]
  have h1 : |2 * q.1 - 1| ≤ 1 := abs_le.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
  nlinarith

/-- Away from its two ends the coordinate `u` stays in the open interval. -/
theorem abs_turnU_lt {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1) {q : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (h0 : 0 < q.1) (h1 : q.1 < 1) :
    |turnU α β q| < 4 - turnW α β q / 2 := by
  have hw := abs_le.1 (abs_turnW_le hα hβ (abs_le.2 hq.2))
  have hpos : 0 < 4 - turnW α β q / 2 := by linarith [hw.2]
  rw [turnU, abs_mul, abs_of_pos hpos]
  have h1 : |2 * q.1 - 1| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  nlinarith

/-- A band of a smoothing lies in the column. -/
theorem turnBand_mem_column {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1) {q : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) : turnBand α β q ∈ column := by
  have hw := abs_turnW_le hα hβ (abs_le.2 hq.2)
  have hu := abs_turnU_le hα hβ hq
  have h8 := smoothAbs_add_le hw hu
  have hS := abs_le_smoothAbs (turnU α β q)
  have hw' := abs_le.1 hw
  have hu1 := le_abs_self (turnU α β q)
  have hu2 := neg_abs_le (turnU α β q)
  constructor
  · rw [turnBand_apply_zero, abs_mul, hα, one_mul, abs_le]
    constructor <;> linarith
  · rw [turnBand_apply_one, abs_mul, hβ, one_mul, abs_le]
    constructor <;> linarith

/-- Away from its two ends a band of a smoothing stays off the faces of the column. -/
theorem turnBand_lt {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1) {q : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (h0 : 0 < q.1) (h1 : q.1 < 1) :
    |turnBand α β q 0| < 4 ∧ |turnBand α β q 1| < 4 := by
  have hw := abs_turnW_le hα hβ (abs_le.2 hq.2)
  have hu := abs_turnU_lt hα hβ hq h0 h1
  have h8 := smoothAbs_add_lt hw hu
  have hS := abs_le_smoothAbs (turnU α β q)
  have hw' := abs_le.1 hw
  have hu1 := le_abs_self (turnU α β q)
  have hu2 := neg_abs_le (turnU α β q)
  constructor
  · rw [turnBand_apply_zero, abs_mul, hα, one_mul, abs_lt]
    constructor <;> linarith
  · rw [turnBand_apply_one, abs_mul, hβ, one_mul, abs_lt]
    constructor <;> linarith

/-- The ends of a band of a smoothing are the intervals in the faces `x = 4 α` and `y = 4 β` of
the column. -/
theorem turnBand_ends {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1) {t : ℝ} (ht : |t| ≤ 1) :
    turnBand α β (0, t) = xPoint α (-t) ∧ turnBand α β (1, t) = yPoint β t := by
  have hα2 : α * α = 1 := by rw [← abs_mul_abs_self, hα, mul_one]
  have hβ2 : β * β = 1 := by rw [← abs_mul_abs_self, hβ, mul_one]
  have hw := abs_le.1 (abs_turnW_le hα hβ (q := ((0 : ℝ), t)) ht)
  have hw1 : turnW α β (1, t) = turnW α β (0, t) := rfl
  have hm : 3 / 2 ≤ |4 - turnW α β (0, t) / 2| := by
    rw [abs_of_pos (by linarith [hw.2])]
    linarith [hw.2]
  have hS : smoothAbs (4 - turnW α β (0, t) / 2) = 4 - turnW α β (0, t) / 2 := by
    rw [smoothAbs_eq_abs_of_le hm, abs_of_pos (by linarith [hw.2])]
  have hu0 : turnU α β (0, t) = -(4 - turnW α β (0, t) / 2) := by
    simp only [turnU]
    ring
  have hu1 : turnU α β (1, t) = 4 - turnW α β (0, t) / 2 := by
    simp only [turnU, hw1]
    ring
  have hwt : turnW α β (0, t) = -(α * β * t) / 2 := rfl
  constructor
  · ext i
    fin_cases i
    · show turnBand α β (0, t) 0 = xPoint α (-t) 0
      rw [turnBand_apply_zero, xPoint_apply_zero, hu0, smoothAbs_neg, hS]
      ring
    · show turnBand α β (0, t) 1 = xPoint α (-t) 1
      rw [turnBand_apply_one, xPoint_apply_one, hu0, smoothAbs_neg, hS, hwt]
      linear_combination (-(α * t) / 4) * hβ2
    · show turnBand α β (0, t) 2 = xPoint α (-t) 2
      rw [turnBand_apply_two, xPoint_apply_two]
  · ext i
    fin_cases i
    · show turnBand α β (1, t) 0 = yPoint β t 0
      rw [turnBand_apply_zero, yPoint_apply_zero, hu1, hS, hw1, hwt]
      linear_combination (-(β * t) / 4) * hα2
    · show turnBand α β (1, t) 1 = yPoint β t 1
      rw [turnBand_apply_one, yPoint_apply_one, hu1, hS, hw1]
      ring
    · show turnBand α β (1, t) 2 = yPoint β t 2
      rw [turnBand_apply_two, yPoint_apply_two]

/-- A band of a smoothing is a smooth map. -/
theorem contDiff_turnBand (α β : ℝ) : ContDiff ℝ ∞ (turnBand α β) := by
  have hw : ContDiff ℝ ∞ (turnW α β) := by
    unfold turnW
    fun_prop
  have hu : ContDiff ℝ ∞ (turnU α β) := by
    unfold turnU
    fun_prop
  have hS : ContDiff ℝ ∞ fun q : ℝ × ℝ => smoothAbs (turnU α β q) := contDiff_smoothAbs.comp hu
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · show ContDiff ℝ ∞ fun q : ℝ × ℝ => turnBand α β q 0
    simp only [turnBand_apply_zero]
    fun_prop
  · show ContDiff ℝ ∞ fun q : ℝ × ℝ => turnBand α β q 1
    simp only [turnBand_apply_one]
    fun_prop
  · show ContDiff ℝ ∞ fun q : ℝ × ℝ => turnBand α β q 2
    simp only [turnBand_apply_two]
    fun_prop

/-- The left inverse of a band of a smoothing is differentiable at the points where `w ≠ 8`. -/
theorem differentiableAt_turnInv (α β : ℝ) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : 4 - (α * p 0 + β * p 1 - smoothAbs (β * p 1 - α * p 0)) / 2 ≠ 0) :
    DifferentiableAt ℝ (turnInv α β) p := by
  have h0 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 0 :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 1 :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hu : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => β * q 1 - α * q 0 := by
    fun_prop
  have hS : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => smoothAbs (β * q 1 - α * q 0) :=
    contDiff_smoothAbs.comp hu
  have hw : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) =>
      α * q 0 + β * q 1 - smoothAbs (β * q 1 - α * q 0) := by
    fun_prop
  have hden : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) =>
      4 - (α * q 0 + β * q 1 - smoothAbs (β * q 1 - α * q 0)) / 2 := by
    fun_prop
  have hd : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) =>
      (β * q 1 - α * q 0) /
        (4 - (α * q 0 + β * q 1 - smoothAbs (β * q 1 - α * q 0)) / 2)) p :=
    hu.contDiffAt.div hden.contDiffAt hp
  have hfst : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) =>
      ((β * q 1 - α * q 0) /
        (4 - (α * q 0 + β * q 1 - smoothAbs (β * q 1 - α * q 0)) / 2) + 1) / 2) p :=
    (hd.add contDiffAt_const).div_const 2
  have hsnd : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) =>
      -(2 * (α * β) * (α * q 0 + β * q 1 - smoothAbs (β * q 1 - α * q 0)))) p :=
    (contDiffAt_const.mul hw.contDiffAt).neg
  exact (hfst.prodMk hsnd).differentiableAt (by simp)

/-- A band of a smoothing has injective differential within the rectangle. -/
theorem injective_mfderivWithin_turnBand {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (turnBand α β)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p) := by
  have hα2 : α * α = 1 := by rw [← abs_mul_abs_self, hα, mul_one]
  have hβ2 : β * β = 1 := by rw [← abs_mul_abs_self, hβ, mul_one]
  have hne : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, 4 - turnW α β q / 2 ≠ 0 := by
    intro q hq
    have hw := abs_le.1 (abs_turnW_le hα hβ (abs_le.2 hq.2))
    linarith [hw.2]
  refine injective_mfderivWithin_of_leftInvOn hp
    (((contDiff_turnBand α β).contMDiff.mdifferentiableAt (by simp)).mdifferentiableWithinAt)
    (mdifferentiableAt_iff_differentiableAt.2 (differentiableAt_turnInv α β ?_))
    (fun q hq => turnInv_turnBand hα2 hβ2 (hne q hq)) (uniqueMDiffOn_rect p hp)
  rw [turnBand_w hα2 hβ2]
  exact hne p hp

/-- A band of a smoothing is injective on the rectangle. -/
theorem turnBand_injOn {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1) :
    InjOn (turnBand α β) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  have hα2 : α * α = 1 := by rw [← abs_mul_abs_self, hα, mul_one]
  have hβ2 : β * β = 1 := by rw [← abs_mul_abs_self, hβ, mul_one]
  have hne : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, 4 - turnW α β q / 2 ≠ 0 := by
    intro q hq
    have hw := abs_le.1 (abs_turnW_le hα hβ (abs_le.2 hq.2))
    linarith [hw.2]
  intro p hp q hq h
  rw [← turnInv_turnBand hα2 hβ2 (hne p hp), ← turnInv_turnBand hα2 hβ2 (hne q hq), h]

/-- A band of a smoothing in the column, as a set: the points of the column in the plane `z = 0`
with `|w| ≤ 1/2`, where `w = α x + β y - smoothAbs (β y - α x)`. -/
def columnArc (α β : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p ∈ column ∧ p 2 = 0 ∧ |α * p 0 + β * p 1 - smoothAbs (β * p 1 - α * p 0)| ≤ 1 / 2}

/-- The image of the rectangle under a band of a smoothing. -/
theorem image_turnBand {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1) :
    turnBand α β '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) = columnArc α β := by
  have hα2 : α * α = 1 := by rw [← abs_mul_abs_self, hα, mul_one]
  have hβ2 : β * β = 1 := by rw [← abs_mul_abs_self, hβ, mul_one]
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨turnBand_mem_column hα hβ hq, turnBand_apply_two α β q, ?_⟩
    rw [turnBand_w hα2 hβ2]
    exact abs_turnW_le hα hβ (abs_le.2 hq.2)
  · rintro ⟨⟨hc0, hc1⟩, h2, hw⟩
    set u := β * p 1 - α * p 0 with hu
    set w := α * p 0 + β * p 1 - smoothAbs u with hwdef
    have hw' := abs_le.1 hw
    have hS := abs_le_smoothAbs u
    have h0 : |α * p 0| ≤ 4 := by rw [abs_mul, hα, one_mul]; exact hc0
    have h1 : |β * p 1| ≤ 4 := by rw [abs_mul, hβ, one_mul]; exact hc1
    have hpos : 0 < 4 - w / 2 := by linarith [hw'.2]
    have hub : |u| ≤ 4 - w / 2 := by
      have h0' := abs_le.1 h0
      have h1' := abs_le.1 h1
      rcases abs_cases u with ⟨h3, -⟩ | ⟨h3, -⟩ <;> rw [h3] at hS ⊢ <;> linarith
    have hub' := abs_le.1 hub
    have hr : u / (4 - w / 2) * (4 - w / 2) = u := div_mul_cancel₀ u hpos.ne'
    have hqw : turnW α β ((u / (4 - w / 2) + 1) / 2, -(2 * (α * β) * w)) = w := by
      simp only [turnW]
      linear_combination (w * β * β) * hα2 + w * hβ2
    have hqu : turnU α β ((u / (4 - w / 2) + 1) / 2, -(2 * (α * β) * w)) = u := by
      rw [turnU, hqw]
      simp only
      linear_combination hr
    refine ⟨((u / (4 - w / 2) + 1) / 2, -(2 * (α * β) * w)), ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · have : -1 ≤ u / (4 - w / 2) := by rw [le_div_iff₀ hpos]; linarith [hub'.1]
      simp only
      linarith
    · have : u / (4 - w / 2) ≤ 1 := by rw [div_le_iff₀ hpos]; linarith [hub'.2]
      simp only
      linarith
    · have hab : |α * β| = 1 := by rw [abs_mul, hα, hβ, one_mul]
      rcases abs_eq (zero_le_one' ℝ) |>.1 hab with h | h <;> simp only [h] <;>
        linarith [hw'.1, hw'.2]
    · have hab : |α * β| = 1 := by rw [abs_mul, hα, hβ, one_mul]
      rcases abs_eq (zero_le_one' ℝ) |>.1 hab with h | h <;> simp only [h] <;>
        linarith [hw'.1, hw'.2]
    · ext i
      fin_cases i
      · show turnBand α β _ 0 = p 0
        rw [turnBand_apply_zero, hqu, hqw, hwdef, hu]
        linear_combination (p 0) * hα2
      · show turnBand α β _ 1 = p 1
        rw [turnBand_apply_one, hqu, hqw, hwdef, hu]
        linear_combination (p 1) * hβ2
      · show turnBand α β _ 2 = p 2
        rw [turnBand_apply_two, h2]

/-- The two bands of a smoothing are disjoint. -/
theorem disjoint_columnArc (α β : ℝ) : Disjoint (columnArc α β) (columnArc (-α) (-β)) := by
  rw [Set.disjoint_left]
  rintro p ⟨-, -, h⟩ ⟨-, -, h'⟩
  have e : -β * p 1 - -α * p 0 = -(β * p 1 - α * p 0) := by ring
  rw [e, smoothAbs_neg] at h'
  have hg := one_le_smoothAbs (β * p 1 - α * p 0)
  have h1 := abs_le.mp h
  have h2 := abs_le.mp h'
  linarith [h1.1, h2.1]

/-- In the column the `0`-smoothing consists of two bands: one joins the face `x = -4` to the
face `y = 4`, the other joins the face `x = 4` to the face `y = -4`. -/
theorem zeroSmoothing_inter_column :
    zeroSmoothing ∩ column = columnArc (-1) 1 ∪ columnArc 1 (-1) := by
  ext p
  have hg := one_le_smoothAbs (p 0 + p 1)
  have e1 : (1 : ℝ) * p 1 - -1 * p 0 = p 0 + p 1 := by ring
  have e2 : -1 * p 1 - 1 * p 0 = -(p 0 + p 1) := by ring
  simp only [zeroSmoothing, columnArc, mem_inter_iff, mem_union, mem_ofPred_eq, e1, e2,
    smoothAbs_neg]
  constructor
  · rintro ⟨⟨h2, h⟩, hC⟩
    rcases abs_cases (p 1 - p 0) with ⟨h3, -⟩ | ⟨h3, -⟩
    · left
      refine ⟨hC, h2, ?_⟩
      rw [h3] at h
      rw [show -1 * p 0 + 1 * p 1 = p 1 - p 0 by ring]
      exact h
    · right
      refine ⟨hC, h2, ?_⟩
      rw [h3] at h
      rw [show 1 * p 0 + -1 * p 1 = -(p 1 - p 0) by ring]
      exact h
  · rintro (⟨hC, h2, h⟩ | ⟨hC, h2, h⟩)
    · refine ⟨⟨h2, ?_⟩, hC⟩
      rw [show -1 * p 0 + 1 * p 1 = p 1 - p 0 by ring] at h
      have := abs_le.mp h
      rw [abs_of_nonneg (show 0 ≤ p 1 - p 0 by linarith)]
      exact h
    · refine ⟨⟨h2, ?_⟩, hC⟩
      rw [show 1 * p 0 + -1 * p 1 = -(p 1 - p 0) by ring] at h
      have := abs_le.mp h
      rw [abs_of_nonpos (show p 1 - p 0 ≤ 0 by linarith)]
      exact h

/-- In the column the `∞`-smoothing consists of two bands: one joins the face `x = 4` to the face
`y = 4`, the other joins the face `x = -4` to the face `y = -4`. -/
theorem inftySmoothing_inter_column :
    inftySmoothing ∩ column = columnArc 1 1 ∪ columnArc (-1) (-1) := by
  ext p
  have hg := one_le_smoothAbs (p 1 - p 0)
  have e1 : (1 : ℝ) * p 1 - 1 * p 0 = p 1 - p 0 := by ring
  have e2 : -1 * p 1 - -1 * p 0 = -(p 1 - p 0) := by ring
  simp only [inftySmoothing, columnArc, mem_inter_iff, mem_union, mem_ofPred_eq, e1, e2,
    smoothAbs_neg]
  constructor
  · rintro ⟨⟨h2, h⟩, hC⟩
    rcases abs_cases (p 0 + p 1) with ⟨h3, -⟩ | ⟨h3, -⟩
    · left
      refine ⟨hC, h2, ?_⟩
      rw [h3] at h
      rw [show 1 * p 0 + 1 * p 1 = p 0 + p 1 by ring]
      exact h
    · right
      refine ⟨hC, h2, ?_⟩
      rw [h3] at h
      rw [show -1 * p 0 + -1 * p 1 = -(p 0 + p 1) by ring]
      exact h
  · rintro (⟨hC, h2, h⟩ | ⟨hC, h2, h⟩)
    · refine ⟨⟨h2, ?_⟩, hC⟩
      rw [show 1 * p 0 + 1 * p 1 = p 0 + p 1 by ring] at h
      have := abs_le.mp h
      rw [abs_of_nonneg (show 0 ≤ p 0 + p 1 by linarith)]
      exact h
    · refine ⟨⟨h2, ?_⟩, hC⟩
      rw [show -1 * p 0 + -1 * p 1 = -(p 0 + p 1) by ring] at h
      have := abs_le.mp h
      rw [abs_of_nonpos (show p 0 + p 1 ≤ 0 by linarith)]
      exact h

/-- The two rectangles of the crossing sweep out the part of the standard crossing in the
column. -/
theorem image_overBand_union_image_underBand :
    overBand '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪ underBand '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) =
      crossingTangle ∩ column := by
  ext p
  constructor
  · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · have h0 : |8 * q.1 - 4| ≤ 4 := abs_le.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
      have h1 : |q.2 / 4| ≤ 1 / 4 := abs_le.2 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
      refine ⟨Or.inl ⟨?_, ?_⟩, ?_, ?_⟩
      · rw [overBand_apply_one]
        exact h1
      · rw [overBand_apply_two, overBand_apply_zero]
      · rw [overBand_apply_zero]
        exact h0
      · rw [overBand_apply_one]
        exact h1.trans (by norm_num)
    · have h0 : |8 * q.1 - 4| ≤ 4 := abs_le.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
      have h1 : |-q.2 / 4| ≤ 1 / 4 := abs_le.2 ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩
      refine ⟨Or.inr ⟨?_, ?_⟩, ?_, ?_⟩
      · rw [underBand_apply_zero]
        exact h1
      · rw [underBand_apply_two, underBand_apply_one]
      · rw [underBand_apply_zero]
        exact h1.trans (by norm_num)
      · rw [underBand_apply_one]
        exact h0
  · rintro ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hc0, hc1⟩
    · left
      have h0' := abs_le.1 hc0
      have h1' := abs_le.1 h1
      refine ⟨((p 0 + 4) / 8, 4 * p 1), ⟨⟨by linarith [h0'.1], by linarith [h0'.2]⟩,
        by linarith [h1'.1], by linarith [h1'.2]⟩, ?_⟩
      ext i
      fin_cases i
      · show overBand _ 0 = p 0
        rw [overBand_apply_zero]
        ring
      · show overBand _ 1 = p 1
        rw [overBand_apply_one]
        ring
      · show overBand _ 2 = p 2
        rw [overBand_apply_two, h2]
        congr 1
        ring
    · right
      have h0' := abs_le.1 hc1
      have h1' := abs_le.1 h1
      refine ⟨((p 1 + 4) / 8, -(4 * p 0)), ⟨⟨by linarith [h0'.1], by linarith [h0'.2]⟩,
        by linarith [h1'.2], by linarith [h1'.1]⟩, ?_⟩
      ext i
      fin_cases i
      · show underBand _ 0 = p 0
        rw [underBand_apply_zero]
        ring
      · show underBand _ 1 = p 1
        rw [underBand_apply_one]
        ring
      · show underBand _ 2 = p 2
        rw [underBand_apply_two, h2]
        congr 2
        ring

/-! ### Outside the standard ball -/

/-- The four straight pieces common to the crossing and its smoothings between the standard ball
and the faces of the column: the bands of half-width `1/4` around the coordinate axes of the
plane `z = 0`, where `3 < |x| ≤ 4` or `3 < |y| ≤ 4`. -/
def stubs : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 2 = 0 ∧ ((3 < |p 0| ∧ |p 0| ≤ 4 ∧ |p 1| ≤ 1 / 4) ∨
    (3 < |p 1| ∧ |p 1| ≤ 4 ∧ |p 0| ≤ 1 / 4))}

/-- For nonnegative `X`, `Y` one of which exceeds `3`, the point lies on a band of a smoothing
written with `|Y - X|` and `X + Y` exactly when the other coordinate is at most `1/4`. -/
theorem abs_abs_sub_sub_smoothAbs_le_iff {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (h : 3 < X ∨ 3 < Y) :
    |(|Y - X|) - smoothAbs (X + Y)| ≤ 1 / 2 ↔ (3 < X ∧ Y ≤ 1 / 4) ∨ (3 < Y ∧ X ≤ 1 / 4) := by
  have hS : smoothAbs (X + Y) = X + Y := by
    rw [smoothAbs_eq_abs_of_le, abs_of_nonneg (by linarith)]
    rw [abs_of_nonneg (by linarith)]
    rcases h with h | h <;> linarith
  rw [hS, abs_le]
  rcases le_total X Y with hxy | hxy
  · rw [abs_of_nonneg (by linarith : 0 ≤ Y - X)]
    constructor
    · rintro ⟨h1, -⟩
      rcases h with h | h
      · exact Or.inl ⟨h, by linarith⟩
      · exact Or.inr ⟨h, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
  · rw [abs_of_nonpos (by linarith : Y - X ≤ 0)]
    constructor
    · rintro ⟨h1, -⟩
      rcases h with h | h
      · exact Or.inl ⟨h, by linarith⟩
      · exact Or.inr ⟨h, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith

/-- For nonnegative `X`, `Y` one of which exceeds `3`, the point lies on a band of a smoothing
written with `X + Y` and `X - Y` exactly when the other coordinate is at most `1/4`. -/
theorem abs_add_sub_smoothAbs_le_iff {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (h : 3 < X ∨ 3 < Y) :
    |X + Y - smoothAbs (X - Y)| ≤ 1 / 2 ↔ (3 < X ∧ Y ≤ 1 / 4) ∨ (3 < Y ∧ X ≤ 1 / 4) := by
  have hle := smoothAbs_le (X - Y)
  constructor
  · intro hc
    have hc' := abs_le.1 hc
    rcases h with h | h
    · refine Or.inl ⟨h, ?_⟩
      have hY' : Y ≤ 3 / 4 := by
        rcases abs_cases (X - Y) with ⟨h3, -⟩ | ⟨h3, -⟩ <;> rw [h3] at hle <;> linarith
      have hS : smoothAbs (X - Y) = X - Y := by
        rw [smoothAbs_eq_abs_of_le, abs_of_nonneg (by linarith)]
        rw [abs_of_nonneg (by linarith)]
        linarith
      rw [hS] at hc'
      linarith [hc'.2]
    · refine Or.inr ⟨h, ?_⟩
      have hX' : X ≤ 3 / 4 := by
        rcases abs_cases (X - Y) with ⟨h3, -⟩ | ⟨h3, -⟩ <;> rw [h3] at hle <;> linarith
      have hS : smoothAbs (X - Y) = Y - X := by
        rw [smoothAbs_eq_abs_of_le, abs_of_nonpos (by linarith)]
        · ring
        · rw [abs_of_nonpos (by linarith)]
          linarith
      rw [hS] at hc'
      linarith [hc'.2]
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hS : smoothAbs (X - Y) = X - Y := by
        rw [smoothAbs_eq_abs_of_le, abs_of_nonneg (by linarith)]
        rw [abs_of_nonneg (by linarith)]
        linarith
      rw [hS, abs_le]
      constructor <;> linarith
    · have hS : smoothAbs (X - Y) = Y - X := by
        rw [smoothAbs_eq_abs_of_le, abs_of_nonpos (by linarith)]
        · ring
        · rw [abs_of_nonpos (by linarith)]
          linarith
      rw [hS, abs_le]
      constructor <;> linarith

/-- A point one of whose first two coordinates exceeds `3` in absolute value satisfies the
inequality of the `0`-smoothing exactly when the other coordinate is at most `1/4` in absolute
value. -/
theorem zeroSmoothing_cond_iff {x y : ℝ} (h : 3 < |x| ∨ 3 < |y|) :
    |(|y - x|) - smoothAbs (x + y)| ≤ 1 / 2 ↔
      (3 < |x| ∧ |y| ≤ 1 / 4) ∨ (3 < |y| ∧ |x| ≤ 1 / 4) := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy] at h ⊢
    exact abs_abs_sub_sub_smoothAbs_le_iff hx hy h
  · rw [abs_of_nonneg hx, abs_of_nonpos hy] at h ⊢
    have e1 : |y - x| = x + -y := by rw [abs_of_nonpos (by linarith)]; ring
    have e2 : smoothAbs (x + y) = smoothAbs (x - -y) := by rw [sub_neg_eq_add]
    rw [e1, e2]
    exact abs_add_sub_smoothAbs_le_iff hx (by linarith) h
  · rw [abs_of_nonpos hx, abs_of_nonneg hy] at h ⊢
    have e1 : |y - x| = -x + y := by rw [abs_of_nonneg (by linarith)]; ring
    have e2 : smoothAbs (x + y) = smoothAbs (-x - y) := by
      rw [← smoothAbs_neg (x + y)]
      congr 1
      ring
    rw [e1, e2]
    exact abs_add_sub_smoothAbs_le_iff (by linarith) hy h
  · rw [abs_of_nonpos hx, abs_of_nonpos hy] at h ⊢
    have e1 : |y - x| = |-y - -x| := by rw [← abs_neg]; congr 1; ring
    have e2 : smoothAbs (x + y) = smoothAbs (-x + -y) := by
      rw [← smoothAbs_neg (x + y)]
      congr 1
      ring
    rw [e1, e2]
    exact abs_abs_sub_sub_smoothAbs_le_iff (by linarith) (by linarith) h

/-- The same for the inequality of the `∞`-smoothing. -/
theorem inftySmoothing_cond_iff {x y : ℝ} (h : 3 < |x| ∨ 3 < |y|) :
    |(|x + y|) - smoothAbs (y - x)| ≤ 1 / 2 ↔
      (3 < |x| ∧ |y| ≤ 1 / 4) ∨ (3 < |y| ∧ |x| ≤ 1 / 4) := by
  have e1 : |x + y| = |-y - x| := by rw [← abs_neg]; congr 1; ring
  have e2 : smoothAbs (y - x) = smoothAbs (x + -y) := by
    rw [← smoothAbs_neg (y - x)]
    congr 1
    ring
  have h' : 3 < |x| ∨ 3 < |-y| := by rwa [abs_neg]
  have key := zeroSmoothing_cond_iff h'
  rw [abs_neg] at key
  rw [e1, e2]
  exact key

/-- A point of the column outside the standard ball has `3 < |x|` or `3 < |y|`, provided that
`|z| ≤ 3`. -/
theorem lt_abs_of_notMem_standardBall {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ standardBall)
    (h2 : |p 2| ≤ 3) : 3 < |p 0| ∨ 3 < |p 1| := by
  rw [mem_standardBall_iff] at hp
  by_contra hc
  rw [not_or, not_lt, not_lt] at hc
  exact hp ⟨hc.1, hc.2, h2⟩

/-- Outside the standard ball, the part of the standard crossing in the column consists of the
four straight pieces. -/
theorem crossingTangle_inter_column_diff :
    (crossingTangle ∩ column) \ standardBall = stubs := by
  ext p
  constructor
  · rintro ⟨⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hc0, hc1⟩, hB⟩
    · have hz : |p 2| ≤ 3 := by
        rw [h2, abs_of_nonneg (hill_nonneg _)]
        linarith [hill_le_one (p 0)]
      rcases lt_abs_of_notMem_standardBall hB hz with h3 | h3
      · refine ⟨?_, Or.inl ⟨h3, hc0, h1⟩⟩
        rw [h2, hill_of_one_le (by linarith)]
      · linarith
    · have hz : |p 2| ≤ 3 := by
        rw [h2, abs_neg, abs_of_nonneg (hill_nonneg _)]
        linarith [hill_le_one (p 1)]
      rcases lt_abs_of_notMem_standardBall hB hz with h3 | h3
      · linarith
      · refine ⟨?_, Or.inr ⟨h3, hc1, h1⟩⟩
        rw [h2, hill_of_one_le (by linarith), neg_zero]
  · rintro ⟨h2, ⟨h3, h4, h1⟩ | ⟨h3, h4, h1⟩⟩
    · refine ⟨⟨Or.inl ⟨h1, ?_⟩, h4, h1.trans (by norm_num)⟩, fun hB => ?_⟩
      · rw [h2, hill_of_one_le (by linarith)]
      · rw [mem_standardBall_iff] at hB
        linarith [hB.1]
    · refine ⟨⟨Or.inr ⟨h1, ?_⟩, h1.trans (by norm_num), h4⟩, fun hB => ?_⟩
      · rw [h2, hill_of_one_le (by linarith), neg_zero]
      · rw [mem_standardBall_iff] at hB
        linarith [hB.2.1]

/-- Outside the standard ball, the part of the `0`-smoothing in the column consists of the four
straight pieces. -/
theorem zeroSmoothing_inter_column_diff :
    (zeroSmoothing ∩ column) \ standardBall = stubs := by
  ext p
  constructor
  · rintro ⟨⟨⟨h2, h⟩, hc0, hc1⟩, hB⟩
    have h3 := lt_abs_of_notMem_standardBall hB (by rw [h2]; simp)
    rcases (zeroSmoothing_cond_iff h3).1 h with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · exact ⟨h2, Or.inl ⟨h4, hc0, h5⟩⟩
    · exact ⟨h2, Or.inr ⟨h4, hc1, h5⟩⟩
  · rintro ⟨h2, ⟨h3, h4, h1⟩ | ⟨h3, h4, h1⟩⟩
    · refine ⟨⟨⟨h2, (zeroSmoothing_cond_iff (Or.inl h3)).2 (Or.inl ⟨h3, h1⟩)⟩, h4,
        h1.trans (by norm_num)⟩, fun hB => ?_⟩
      rw [mem_standardBall_iff] at hB
      linarith [hB.1]
    · refine ⟨⟨⟨h2, (zeroSmoothing_cond_iff (Or.inr h3)).2 (Or.inr ⟨h3, h1⟩)⟩,
        h1.trans (by norm_num), h4⟩, fun hB => ?_⟩
      rw [mem_standardBall_iff] at hB
      linarith [hB.2.1]

/-- Outside the standard ball, the part of the `∞`-smoothing in the column consists of the four
straight pieces. -/
theorem inftySmoothing_inter_column_diff :
    (inftySmoothing ∩ column) \ standardBall = stubs := by
  ext p
  constructor
  · rintro ⟨⟨⟨h2, h⟩, hc0, hc1⟩, hB⟩
    have h3 := lt_abs_of_notMem_standardBall hB (by rw [h2]; simp)
    rcases (inftySmoothing_cond_iff h3).1 h with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · exact ⟨h2, Or.inl ⟨h4, hc0, h5⟩⟩
    · exact ⟨h2, Or.inr ⟨h4, hc1, h5⟩⟩
  · rintro ⟨h2, ⟨h3, h4, h1⟩ | ⟨h3, h4, h1⟩⟩
    · refine ⟨⟨⟨h2, (inftySmoothing_cond_iff (Or.inl h3)).2 (Or.inl ⟨h3, h1⟩)⟩, h4,
        h1.trans (by norm_num)⟩, fun hB => ?_⟩
      rw [mem_standardBall_iff] at hB
      linarith [hB.1]
    · refine ⟨⟨⟨h2, (inftySmoothing_cond_iff (Or.inr h3)).2 (Or.inr ⟨h3, h1⟩)⟩,
        h1.trans (by norm_num), h4⟩, fun hB => ?_⟩
      rw [mem_standardBall_iff] at hB
      linarith [hB.2.1]

end ColumnBand

section ImmersionDifferential

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E E'' F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 E'' G}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace G N] {n : ℕ∞ω}

/-- The differential of an immersion (in Mathlib's chart-based sense) from a manifold without
boundary modelled on a normed space into a manifold with any model is injective. -/
theorem injective_mfderiv_of_isImmersionAtOfComplement [IsManifold 𝓘(𝕜, E) n M]
    [IsManifold J n N] (hn : n ≠ 0) {f : M → N} {x : M}
    (h : Manifold.IsImmersionAtOfComplement F 𝓘(𝕜, E) J n f x) :
    Function.Injective (mfderiv 𝓘(𝕜, E) J f x) := by
  have h1 : (1 : ℕ∞ω) ≤ n := ENat.one_le_iff_ne_zero_withTop.mpr hn
  set φ := h.domChart with hφ
  set ψ := h.codChart with hψ
  have hx : x ∈ φ.source := h.mem_domChart_source
  have hfx : f x ∈ ψ.source := h.mem_codChart_source
  have hφm : φ ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 M :=
    IsManifold.maximalAtlas_subset_of_le h1 h.domChart_mem_maximalAtlas
  have hψm : ψ ∈ IsManifold.maximalAtlas J 1 N :=
    IsManifold.maximalAtlas_subset_of_le h1 h.codChart_mem_maximalAtlas
  have hφd : φ.MDifferentiable 𝓘(𝕜, E) 𝓘(𝕜, E) :=
    ⟨fun y hy => (mdifferentiableAt_of_mem_maximalAtlas hφm hy).mdifferentiableWithinAt,
      fun y hy => (mdifferentiableAt_symm_of_mem_maximalAtlas hφm hy).mdifferentiableWithinAt⟩
  have hfd : MDifferentiableAt 𝓘(𝕜, E) J f x := h.contMDiffAt.mdifferentiableAt hn
  have hψd : MDifferentiableAt J 𝓘(𝕜, E'') (ψ.extend J) (f x) :=
    ((ψ.contMDiffOn_extend hψm).contMDiffAt (ψ.open_source.mem_nhds hfx)).mdifferentiableAt
      one_ne_zero
  -- the linear inclusion `u ↦ equiv (u, 0)`
  let ι : E →L[𝕜] E'' := (h.equiv : (E × F) →L[𝕜] E'').comp (ContinuousLinearMap.inl 𝕜 E F)
  have hι : Function.Injective ι := fun u v huv => by
    have := h.equiv.injective huv
    simpa using this
  -- the identity `ψ ∘ f = ι ∘ φ` near `x`
  have heq : ((ψ.extend J) ∘ f) =ᶠ[𝓝 x] (ι ∘ φ) := by
    filter_upwards [φ.open_source.mem_nhds hx] with y hy
    have hu : φ y ∈ (φ.extend 𝓘(𝕜, E)).target := by
      simpa using φ.map_source hy
    have := h.writtenInCharts hu
    have hy' : h.domChart.symm (φ y) = y := φ.left_inv hy
    simpa [ι, hy'] using this
  have hcomp1 : mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E'') ((ψ.extend J) ∘ f) x =
      (mfderiv J 𝓘(𝕜, E'') (ψ.extend J) (f x)).comp (mfderiv 𝓘(𝕜, E) J f x) :=
    mfderiv_comp x hψd hfd
  have hιd : MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜, E'') ι (φ x) :=
    ι.contMDiff.mdifferentiableAt (n := 1) one_ne_zero
  have hcomp2 : mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E'') (ι ∘ φ) x =
      (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E'') ι (φ x)).comp (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) φ x) :=
    mfderiv_comp x hιd (hφd.mdifferentiableAt hx)
  have hιf : mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E'') ι (φ x) = ι := by
    rw [mfderiv_eq_fderiv]; exact ι.fderiv
  intro v w hvw
  have key : mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E'') ((ψ.extend J) ∘ f) x v =
      mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E'') ((ψ.extend J) ∘ f) x w := by
    rw [hcomp1]
    show (mfderiv J 𝓘(𝕜, E'') (ψ.extend J) (f x)) ((mfderiv 𝓘(𝕜, E) J f x) v) =
      (mfderiv J 𝓘(𝕜, E'') (ψ.extend J) (f x)) ((mfderiv 𝓘(𝕜, E) J f x) w)
    rw [hvw]
  rw [heq.mfderiv_eq, hcomp2, hιf] at key
  exact hφd.mfderiv_injective hx (hι key)

/-- Every differential of an immersion from a manifold without boundary modelled on a normed
space is injective. -/
theorem injective_mfderiv_of_isImmersion [IsManifold 𝓘(𝕜, E) n M]
    [IsManifold J n N] (hn : n ≠ 0) {f : M → N}
    (h : Manifold.IsImmersion 𝓘(𝕜, E) J n f) (x : M) :
    Function.Injective (mfderiv 𝓘(𝕜, E) J f x) := by
  obtain ⟨F, _, _, hF⟩ := h.isImmersionAt x
  exact injective_mfderiv_of_isImmersionAtOfComplement hn hF

end ImmersionDifferential

/-! ### A handle over a disc in a thickened surface

For a map `D` of the plane into a surface `F`, the map `discHandleMap D` sends the solid cylinder
`D² × [-1, 1]` of `ℝ³` into `F × [0, 1]`: the disc factor by `D`, the interval affinely onto
`[3/4, 1]`.  When `D` is an injective immersion this is an embedding of the cylinder. -/

namespace DiscHandle

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F]
  {S : Set (EuclideanSpace ℝ (Fin 3))}

/-- The projection of `ℝ³` onto the plane of the first two coordinates. -/
def planeProj : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![EuclideanSpace.proj 0, EuclideanSpace.proj 1])

theorem planeProj_apply_zero (p : EuclideanSpace ℝ (Fin 3)) : planeProj p 0 = p 0 := rfl

theorem planeProj_apply_one (p : EuclideanSpace ℝ (Fin 3)) : planeProj p 1 = p 1 := rfl

theorem norm_planeProj_le_one_iff (p : EuclideanSpace ℝ (Fin 3)) :
    ‖planeProj p‖ ≤ 1 ↔ p 0 * p 0 + p 1 * p 1 ≤ 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num), Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, planeProj_apply_zero, planeProj_apply_one]
  constructor <;> intro h <;> nlinarith

/-- The map of the standard handle `D² × [-1, 1]` into the thickened surface `F × [0, 1]` given by
a map `D` of the plane into `F`: the disc factor is mapped by `D` and the interval `[-1, 1]` is
mapped affinely onto `[3/4, 1]`. -/
def discHandleMap (D : EuclideanSpace ℝ (Fin 2) → F) (p : EuclideanSpace ℝ (Fin 3)) :
    F × unitInterval :=
  (D (planeProj p), Set.projIcc 0 1 zero_le_one (7 / 8 + p 2 / 8))

theorem height_mem_Icc {z : ℝ} (hz : |z| ≤ 1) : (7 / 8 + z / 8 : ℝ) ∈ Icc (0 : ℝ) 1 := by
  have h := abs_le.1 hz
  constructor <;> linarith [h.1, h.2]

omit [TopologicalSpace F] in
theorem discHandleMap_snd {D : EuclideanSpace ℝ (Fin 2) → F} {p : EuclideanSpace ℝ (Fin 3)}
    (hp : |p 2| ≤ 1) : ((discHandleMap D p).2 : ℝ) = 7 / 8 + p 2 / 8 := by
  rw [discHandleMap, Set.projIcc_of_mem _ (height_mem_Icc hp)]

/-- The handle map is smooth on any set of points with third coordinate in `[-1, 1]`. -/
theorem contMDiffOn_discHandleMap (hS : ∀ p ∈ S, |p 2| ≤ 1)
    {D : EuclideanSpace ℝ (Fin 2) → F} (hD : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (J.prod (𝓡∂ 1)) ∞ (discHandleMap D)
      S := by
  have h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J ∞ (fun p => D (planeProj p))
      S := (hD.comp planeProj.contMDiff).contMDiffOn
  have haff : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) ∞
      (fun p : EuclideanSpace ℝ (Fin 3) => (7 / 8 + p 2 / 8 : ℝ)) S := by
    have : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) => (7 / 8 + p 2 / 8 : ℝ)) := by
      fun_prop
    exact this.contMDiff.contMDiffOn
  have h2 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 1) ∞
      (fun p : EuclideanSpace ℝ (Fin 3) => Set.projIcc (0 : ℝ) 1 zero_le_one (7 / 8 + p 2 / 8))
      S :=
    contMDiffOn_projIcc.comp haff fun p hp => height_mem_Icc (hS p hp)
  exact h1.prodMk h2

/-- The differential of the handle map within a set of points with third coordinate in `[-1, 1]`
is injective, at a point where the set has unique differentials, when the differentials of `D`
are injective. -/
theorem injective_mfderivWithin_discHandleMap (hS : ∀ p ∈ S, |p 2| ≤ 1)
    {D : EuclideanSpace ℝ (Fin 2) → F} (hD : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    (hinj : ∀ q, Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J D q))
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ S)
    (hU : UniqueMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) S p) :
    Function.Injective (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (J.prod (𝓡∂ 1))
      (discHandleMap D) S p) := by
  set κ : F × unitInterval → F × ℝ := Prod.map id Subtype.val with hκdef
  have hκ : ContMDiff (J.prod (𝓡∂ 1)) (J.prod 𝓘(ℝ, ℝ)) ∞ κ :=
    contMDiff_id.prodMap contMDiff_subtypeVal_Icc
  have hη : MDifferentiableWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (J.prod (𝓡∂ 1))
      (discHandleMap D) S p :=
    (contMDiffOn_discHandleMap hS hD p hp).mdifferentiableWithinAt (by simp)
  have hchain : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (J.prod 𝓘(ℝ, ℝ))
      (κ ∘ discHandleMap D) S p =
      (mfderiv (J.prod (𝓡∂ 1)) (J.prod 𝓘(ℝ, ℝ)) κ (discHandleMap D p)).comp
        (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (J.prod (𝓡∂ 1)) (discHandleMap D)
          S p) :=
    mfderiv_comp_mfderivWithin p (hκ.mdifferentiableAt (by simp)) hη hU
  have hA : HasMFDerivWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J (fun q => D (planeProj q))
      S p ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J D (planeProj p)).comp
        planeProj) :=
    ((hD.mdifferentiableAt (by simp)).hasMFDerivAt).comp_hasMFDerivWithinAt p
      planeProj.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
  have hB : HasMFDerivWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ)
      (fun q : EuclideanSpace ℝ (Fin 3) => (7 / 8 + q 2 / 8 : ℝ)) S p
      ((1 / 8 : ℝ) • (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) := by
    have h := (((EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
      (x := p)).const_smul (1 / 8 : ℝ)).const_add (7 / 8 : ℝ)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
      ).hasMFDerivAt.hasMFDerivWithinAt
    show (7 / 8 + q 2 / 8 : ℝ) = 7 / 8 + (1 / 8) * q 2
    ring
  have hcongr : ∀ q ∈ S, (κ ∘ discHandleMap D) q =
      (D (planeProj q), (7 / 8 + q 2 / 8 : ℝ)) := fun q hq =>
    Prod.ext rfl (discHandleMap_snd (D := D) (hS q hq))
  have hder := (hA.prodMk hB).congr_of_eventuallyEq (f₁ := κ ∘ discHandleMap D)
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin hcongr) (hcongr p hp)
  have hder' := hder.mfderivWithin hU
  intro (v : EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)) hvw
  have h1 : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (J.prod 𝓘(ℝ, ℝ))
      (κ ∘ discHandleMap D) S p v =
      mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (J.prod 𝓘(ℝ, ℝ))
        (κ ∘ discHandleMap D) S p w := by
    rw [hchain]
    show (mfderiv (J.prod (𝓡∂ 1)) (J.prod 𝓘(ℝ, ℝ)) κ (discHandleMap D p))
        (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (J.prod (𝓡∂ 1)) (discHandleMap D)
          S p v) = (mfderiv (J.prod (𝓡∂ 1)) (J.prod 𝓘(ℝ, ℝ)) κ (discHandleMap D p))
        (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (J.prod (𝓡∂ 1)) (discHandleMap D)
          S p w)
    rw [hvw]
  rw [hder'] at h1
  have h2 := Prod.ext_iff.1 h1
  have h3 : planeProj v = planeProj w := hinj _ h2.1
  have h4 : (1 / 8 : ℝ) * v 2 = (1 / 8 : ℝ) * w 2 := h2.2
  have h5 := congrFun (congrArg (fun u : EuclideanSpace ℝ (Fin 2) => (u : Fin 2 → ℝ)) h3)
  change v = w
  ext i
  fin_cases i
  · exact h5 0
  · exact h5 1
  · show v 2 = w 2
    linarith

omit [TopologicalSpace F] in
/-- The handle map is injective on any set of points with third coordinate in `[-1, 1]` when
`D` is injective. -/
theorem discHandleMap_injOn (hS : ∀ p ∈ S, |p 2| ≤ 1) {D : EuclideanSpace ℝ (Fin 2) → F}
    (hD : Function.Injective D) : InjOn (discHandleMap D) S := by
  intro p hp q hq h
  have h1 : planeProj p = planeProj q := hD (Prod.ext_iff.1 h).1
  have h2 : (7 / 8 + p 2 / 8 : ℝ) = 7 / 8 + q 2 / 8 := by
    rw [← discHandleMap_snd (D := D) (hS p hp), ← discHandleMap_snd (D := D) (hS q hq), h]
  have h5 := congrFun (congrArg (fun u : EuclideanSpace ℝ (Fin 2) => (u : Fin 2 → ℝ)) h1)
  ext i
  fin_cases i
  · exact h5 0
  · exact h5 1
  · show p 2 = q 2
    linarith

theorem planeProj_mk (q : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    planeProj !₂[q 0, q 1, z] = q := by
  ext i
  fin_cases i <;> rfl

omit [TopologicalSpace F] in
/-- The image under the handle map of a product set: the points over a set `A` of the plane with
height in a set `Z` of `[-1, 1]`. -/
theorem image_discHandleMap (D : EuclideanSpace ℝ (Fin 2) → F)
    (A : Set (EuclideanSpace ℝ (Fin 2))) {Z : Set ℝ} (hZ : Z ⊆ Icc (-1) 1) :
    discHandleMap D '' {p | planeProj p ∈ A ∧ p 2 ∈ Z} =
      (D '' A) ×ˢ {t : unitInterval | ∃ z ∈ Z, (t : ℝ) = 7 / 8 + z / 8} := by
  ext x
  constructor
  · rintro ⟨p, ⟨hpA, hpZ⟩, rfl⟩
    exact ⟨⟨_, hpA, rfl⟩, p 2, hpZ, discHandleMap_snd (abs_le.2 (hZ hpZ))⟩
  · rintro ⟨⟨q, hqA, hq⟩, z, hzZ, hz⟩
    refine ⟨!₂[q 0, q 1, z], ⟨by rwa [planeProj_mk], hzZ⟩, Prod.ext ?_ (Subtype.ext ?_)⟩
    · rw [← hq]
      show D (planeProj _) = D q
      rw [planeProj_mk]
    · rw [discHandleMap_snd (abs_le.2 (hZ hzZ)), hz]
      rfl

end DiscHandle

end Skein
