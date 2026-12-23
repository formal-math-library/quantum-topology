/-
Bands along closed curves on an oriented surface.
-/
import Canon.Lemmas.Skein.CoreFraming
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Surface.SmoothMulticurve

/-!
# Bands along closed curves on an oriented surface

A system of disjoint embedded closed curves in the interior of an oriented surface is the system
of centre lines of a family of pairwise disjoint embedded annuli in the surface: every such curve
has an annular neighbourhood.  The orientation is needed: the centre line of a Möbius band is the
centre line of no embedded annulus.

For one curve `c` the band is a smooth map `g` of the plane, of period `1` in the first
variable, with `g (s, 0) = c s` and injective differential along the first axis; thin bands
about the axes of such maps are families of bands
(`Skein.exists_pos_forall_isBandFamily_thinBand`).  As in `Canon.Lemmas.Skein.CoreFraming`, the
map `g` is built from `(s, t) ↦ c s` in finitely many steps, one for each of finitely many
periodic windows covering the parameter circle: in a chart `e` onto the plane containing the
curve over the window, `t` times a window function of `s` times a fixed vector `v` is added.
Here the chart preserves orientation and `v` lies to the left of the velocity of the curve over
the whole window.  So every step pushes the second derivative of `g` to the same side of the
curve, and the steps add up: at each point of the axis the differential of `g` across the axis
either still vanishes or `g` preserves orientation there, and after the last step the second
case holds everywhere.

## Main definitions and results

* `Skein.SurfaceFraming.IsPositiveAt`: a germ of a band is positively oriented at a point of
  its axis.
* `Skein.SurfaceFraming.isPositiveAt_iff_det_pos`: positivity read in an oriented chart.
* `Skein.SurfaceFraming.exists_oriented_chart`: oriented charts onto the plane.
* `Skein.SurfaceFraming.exists_step`: one step of the construction.
* `Skein.SurfaceFraming.exists_contMDiff_injective_mfderiv_axis`: the band germ along one
  curve.
* `Skein.Fibred.IsCoreSystem.exists_isBandFamily_of_orientation`: every core system of an
  oriented surface has bands.
* `Skein.exists_isBandFamily_range_eq`: the same for disjoint smooth simple closed curves, given
  as subsets.
-/

open Set Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Skein.SurfaceFraming

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The linear map of the Euclidean plane onto the plane `ℝ × ℝ` that lists the coordinates. -/
def coords : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (0 : Fin 2)).prod (EuclideanSpace.proj (1 : Fin 2))

/-- The coordinates of a point of the Euclidean plane. -/
theorem coords_apply (p : EuclideanSpace ℝ (Fin 2)) : coords p = (p 0, p 1) := rfl

/-- The germ `g` of a band along the first axis is positively oriented at the parameter `s`: read
on the Euclidean plane, `g` preserves orientation at the point `(s, 0)` of the axis. -/
def IsPositiveAt (o : Manifold.Orientation I M) (g : ℝ × ℝ → M) (s : ℝ) : Prop :=
  (Manifold.Orientation.euclidean 2).PreservesAt o (g ∘ coords) !₂[s, 0]

/-- The determinant of two vectors of the Euclidean plane in the standard basis. -/
theorem basisFun_det_eq (v : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det v = v 0 0 * v 1 1 - v 0 1 * v 1 0 := by
  rw [Basis.det_apply, Matrix.det_fin_two]
  simp only [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr]
  ring

variable {o : Manifold.Orientation I M} {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2))}
  {g : ℝ × ℝ → M} {s : ℝ}

omit [IsManifold I ∞ M] in
/-- The derivative of a germ read in a chart and on the Euclidean plane. -/
theorem fderiv_chart_comp_coords (he : ContMDiffOn I (𝓡 2) ∞ e e.source)
    (hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ g (s, 0)) (hs : g (s, 0) ∈ e.source) :
    fderiv ℝ (e ∘ (g ∘ coords)) !₂[s, 0] = (fderiv ℝ (e ∘ g) (s, 0)).comp coords := by
  have hp : coords !₂[s, 0] = (s, 0) := by simp [coords_apply]
  have hd : DifferentiableAt ℝ (e ∘ g) (coords !₂[s, 0]) := by
    rw [hp]
    exact (CoreFraming.contDiffAt_chart_comp he hg hs).differentiableAt (by simp)
  have h := fderiv_comp (!₂[s, 0] : EuclideanSpace ℝ (Fin 2)) hd coords.differentiableAt
  rw [ContinuousLinearMap.fderiv, hp] at h
  exact h

/-- **Positivity in an oriented chart.**  In a chart which preserves orientation, a germ is
positively oriented at a point of the axis exactly if the derivatives of the germ read in the
chart, along the axis and across it, have positive determinant. -/
theorem isPositiveAt_iff_det_pos (he : ContMDiffOn I (𝓡 2) ∞ e e.source)
    (hor : ∀ y ∈ e.source, o.PreservesAt (Manifold.Orientation.euclidean 2) e y)
    (hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ g (s, 0)) (hs : g (s, 0) ∈ e.source) :
    IsPositiveAt o g s ↔
      0 < fderiv ℝ (e ∘ g) (s, 0) (1, 0) 0 * fderiv ℝ (e ∘ g) (s, 0) (0, 1) 1 -
        fderiv ℝ (e ∘ g) (s, 0) (1, 0) 1 * fderiv ℝ (e ∘ g) (s, 0) (0, 1) 0 := by
  have hp : coords !₂[s, 0] = (s, 0) := by simp [coords_apply]
  have hs' : (g ∘ coords) !₂[s, 0] ∈ e.source := by
    rw [Function.comp_apply, hp]
    exact hs
  have hG : ContMDiffAt (𝓡 2) I ∞ (g ∘ coords) !₂[s, 0] := by
    refine ContMDiffAt.comp _ ?_ coords.contDiff.contMDiff.contMDiffAt
    rw [hp]
    exact hg
  have hGd : MDifferentiableAt (𝓡 2) I (g ∘ coords) !₂[s, 0] := hG.mdifferentiableAt (by simp)
  have hed : MDifferentiableAt I (𝓡 2) e ((g ∘ coords) !₂[s, 0]) :=
    (he.contMDiffAt (e.open_source.mem_nhds hs')).mdifferentiableAt (by simp)
  have h1 : IsPositiveAt o g s ↔ (Manifold.Orientation.euclidean 2).PreservesAt
      (Manifold.Orientation.euclidean 2) (e ∘ (g ∘ coords)) !₂[s, 0] :=
    ⟨fun h => Manifold.Orientation.PreservesAt.comp (hor _ hs') h hed hGd,
      fun h => Manifold.Orientation.PreservesAt.of_comp_left (hor _ hs') h hed hGd⟩
  rw [h1, Manifold.Orientation.euclidean_preservesAt_iff_det_pos, basisFun_det_eq,
    fderiv_chart_comp_coords he hg hs]
  have h0 : coords (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = (1, 0) := by
    simp [coords_apply]
  have h1' : coords (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = (0, 1) := by
    simp [coords_apply]
  simp only [ContinuousLinearMap.comp_apply, h0, h1']

omit [IsManifold I ∞ M] in
/-- The derivative along the axis of a germ read in a chart is the velocity of its core read in
the chart. -/
theorem fderiv_chart_comp_axis (he : ContMDiffOn I (𝓡 2) ∞ e e.source)
    (hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ g (s, 0)) (hs : g (s, 0) ∈ e.source) {c : ℝ → M}
    (hgc : ∀ s, g (s, 0) = c s) :
    fderiv ℝ (e ∘ g) (s, 0) (1, 0) = fderiv ℝ (e ∘ c) s 1 := by
  have hd : DifferentiableAt ℝ (e ∘ g) (s, 0) :=
    (CoreFraming.contDiffAt_chart_comp he hg hs).differentiableAt (by simp)
  have h1 : HasFDerivAt (fun s : ℝ => (e ∘ g) (s, 0))
      ((fderiv ℝ (e ∘ g) (s, 0)).comp
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ))) s :=
    HasFDerivAt.comp (g := e ∘ g) (f := fun s : ℝ => ((s, 0) : ℝ × ℝ)) s hd.hasFDerivAt
      ((hasFDerivAt_id s).prodMk (hasFDerivAt_const (0 : ℝ) s))
  have h2 : (fun s : ℝ => (e ∘ g) (s, 0)) = e ∘ c := funext fun s => by
    simp only [Function.comp_apply, hgc]
  rw [h2] at h1
  rw [h1.fderiv]
  simp

/-- A germ which is positively oriented at a point of the axis has injective differential
there. -/
theorem IsPositiveAt.injective_mfderiv (h : IsPositiveAt o g s)
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I g (s, 0)) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s, 0)) := by
  obtain ⟨A, hA, -⟩ := h
  have hp : coords !₂[s, 0] = (s, 0) := by simp [coords_apply]
  have hg' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I g (coords !₂[s, 0]) := by
    rw [hp]
    exact hg
  have hcd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) coords
      (!₂[s, 0] : EuclideanSpace ℝ (Fin 2)) :=
    mdifferentiableAt_iff_differentiableAt.2 coords.differentiableAt
  have hcomp := mfderiv_comp (!₂[s, 0] : EuclideanSpace ℝ (Fin 2)) hg' hcd
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv, hp] at hcomp
  rw [injective_iff_map_eq_zero]
  intro w hw
  obtain ⟨w₁, w₂⟩ : ℝ × ℝ := w
  have hc : coords (!₂[w₁, w₂] : EuclideanSpace ℝ (Fin 2)) = (w₁, w₂) := by simp [coords_apply]
  have h1 : A (!₂[w₁, w₂] : EuclideanSpace ℝ (Fin 2)) = 0 := by
    refine (hA _).trans ?_
    rw [hcomp]
    show mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s, 0) (coords (!₂[w₁, w₂] : EuclideanSpace ℝ (Fin 2))) = 0
    rw [hc]
    exact hw
  have h2 : (!₂[w₁, w₂] : EuclideanSpace ℝ (Fin 2)) = 0 := A.map_eq_zero_iff.1 h1
  have h3 : coords (!₂[w₁, w₂] : EuclideanSpace ℝ (Fin 2)) = coords 0 := congrArg coords h2
  rw [hc, map_zero] at h3
  exact h3

omit [IsManifold I ∞ M] in
/-- The germ which does not depend on the second variable has vanishing differential across the
axis. -/
theorem mfderiv_comp_fst_apply {c : ℝ → M} (hc : MDifferentiableAt 𝓘(ℝ, ℝ) I c s) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => c q.1) (s, t) (0, 1) = 0 := by
  have hfd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × ℝ → ℝ) (s, t) :=
    mdifferentiableAt_iff_differentiableAt.2 differentiableAt_fst
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := I) (s, t) (g := c)
    (f := (Prod.fst : ℝ × ℝ → ℝ)) hc hfd
  have heq : (fun q : ℝ × ℝ => c q.1) = c ∘ Prod.fst := rfl
  rw [heq, hcomp, mfderiv_eq_fderiv]
  have h1 : fderiv ℝ (Prod.fst : ℝ × ℝ → ℝ) (s, t) (0, 1) = 0 := by
    rw [fderiv_fst]
    rfl
  show mfderiv 𝓘(ℝ, ℝ) I c s (fderiv ℝ (Prod.fst : ℝ × ℝ → ℝ) (s, t) (0, 1)) = 0
  rw [h1]
  exact map_zero _

/-- Germs which agree near a point of the axis are positively oriented there together. -/
theorem isPositiveAt_congr {g' : ℝ × ℝ → M} (h : g' =ᶠ[𝓝 (s, 0)] g) :
    IsPositiveAt o g' s ↔ IsPositiveAt o g s := by
  have hp : coords !₂[s, 0] = (s, 0) := by simp [coords_apply]
  have ht : Tendsto coords (𝓝 (!₂[s, 0] : EuclideanSpace ℝ (Fin 2))) (𝓝 (s, 0)) := by
    rw [← hp]
    exact coords.continuous.continuousAt
  have h' : (g' ∘ coords) =ᶠ[𝓝 (!₂[s, 0] : EuclideanSpace ℝ (Fin 2))] (g ∘ coords) :=
    ht.eventually h
  exact ⟨fun hpos => hpos.congr_of_eventuallyEq h', fun hpos => hpos.congr_of_eventuallyEq h'.symm⟩

/-- **One step of the construction of a band along a curve on an oriented surface.**  Let `g` be
a smooth map of the plane into `M` with period `1` in the first variable which is the closed
curve `c` on the first axis, and which at every point of the axis either has vanishing
differential across the axis or is positively oriented.  Let `e` be a chart onto the plane which
preserves orientation and contains the curve over a periodic window, and `v` a vector which,
read in the chart, lies to the left of the velocity of the curve over the window.  Then there is
a map `g'` with the same properties which is positively oriented over the interior of the
window, and wherever `g` was. -/
theorem exists_step (he : ContMDiffOn I (𝓡 2) ∞ e e.source) (hes : ContMDiff (𝓡 2) I ∞ e.symm)
    (het : e.target = univ)
    (hor : ∀ y ∈ e.source, o.PreservesAt (Manifold.Orientation.euclidean 2) e y) {c : ℝ → M}
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g) (hper : ∀ s t, g (s + 1, t) = g (s, t))
    (hgc : ∀ s, g (s, 0) = c s) (s₀ δ : ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (hwin : ∀ s, Real.cos (2 * Real.pi * δ) ≤ Real.cos (2 * Real.pi * (s - s₀)) →
      c s ∈ e.source ∧ 0 < fderiv ℝ (e ∘ c) s 1 0 * v 1 - fderiv ℝ (e ∘ c) s 1 1 * v 0)
    (hinv : ∀ s, mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s, 0) (0, 1) = 0 ∨ IsPositiveAt o g s) :
    ∃ g' : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g' ∧ (∀ s t, g' (s + 1, t) = g' (s, t)) ∧
      (∀ s, g' (s, 0) = c s) ∧
      (∀ s, mfderiv 𝓘(ℝ, ℝ × ℝ) I g' (s, 0) (0, 1) = 0 ∨ IsPositiveAt o g' s) ∧
      (∀ s, IsPositiveAt o g s → IsPositiveAt o g' s) ∧
      ∀ s, Real.cos (2 * Real.pi * δ) < Real.cos (2 * Real.pi * (s - s₀)) →
        IsPositiveAt o g' s := by
  have hO : IsOpen (g ⁻¹' e.source) := e.open_source.preimage hg.continuous
  obtain ⟨ρ, hρ, hbox⟩ := CoreFraming.exists_pos_forall_mem_of_window hO
    (fun s t => by
      show g (s + 1, t) ∈ e.source ↔ g (s, t) ∈ e.source
      rw [hper])
    (s₀ := s₀) (δ := δ) (fun s hs => by
      show g (s, 0) ∈ e.source
      rw [hgc]
      exact (hwin s hs).1)
  set g' : ℝ × ℝ → M := CoreFraming.stepMap e g v s₀ δ ρ with hg'
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g' := CoreFraming.contMDiff_stepMap he hes hg v hρ hbox
  have hax : ∀ s, g' (s, 0) = c s := fun s => by rw [hg', CoreFraming.stepMap_axis, hgc]
  have hgs : ∀ s, c s ∈ e.source → g (s, 0) ∈ e.source := fun s hs => by rwa [hgc]
  have hgs' : ∀ s, c s ∈ e.source → g' (s, 0) ∈ e.source := fun s hs => by rwa [hax]
  have hD : ∀ s, c s ∈ e.source → fderiv ℝ (e ∘ g') (s, 0) = fderiv ℝ (e ∘ g) (s, 0) +
      (CoreTube.windowBump s₀ δ s • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v := fun s hs =>
    CoreFraming.fderiv_chart_comp_stepMap he het hg v s₀ δ ρ (hgs s hs)
  have hD10 : ∀ s, c s ∈ e.source →
      fderiv ℝ (e ∘ g') (s, 0) (1, 0) = fderiv ℝ (e ∘ g) (s, 0) (1, 0) := by
    intro s hs
    rw [hD s hs]
    simp
  have hD01 : ∀ s, c s ∈ e.source → fderiv ℝ (e ∘ g') (s, 0) (0, 1) =
      fderiv ℝ (e ∘ g) (s, 0) (0, 1) + CoreTube.windowBump s₀ δ s • v := by
    intro s hs
    rw [hD s hs]
    simp
  have hpos : ∀ s, c s ∈ e.source → (IsPositiveAt o g s ↔
      0 < fderiv ℝ (e ∘ g) (s, 0) (1, 0) 0 * fderiv ℝ (e ∘ g) (s, 0) (0, 1) 1 -
        fderiv ℝ (e ∘ g) (s, 0) (1, 0) 1 * fderiv ℝ (e ∘ g) (s, 0) (0, 1) 0) := fun s hs =>
    isPositiveAt_iff_det_pos he hor hg.contMDiffAt (hgs s hs)
  have hpos' : ∀ s, c s ∈ e.source → (IsPositiveAt o g' s ↔
      0 < fderiv ℝ (e ∘ g') (s, 0) (1, 0) 0 * fderiv ℝ (e ∘ g') (s, 0) (0, 1) 1 -
        fderiv ℝ (e ∘ g') (s, 0) (1, 0) 1 * fderiv ℝ (e ∘ g') (s, 0) (0, 1) 0) := fun s hs =>
    isPositiveAt_iff_det_pos he hor hsm.contMDiffAt (hgs' s hs)
  have hzero : ∀ s, c s ∈ e.source → (fderiv ℝ (e ∘ g) (s, 0) (0, 1) = 0 ↔
      mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s, 0) (0, 1) = 0) := fun s hs =>
    CoreFraming.fderiv_chart_comp_eq_zero_iff he hes hg.contMDiffAt (hgs s hs)
  have hzero' : ∀ s, c s ∈ e.source → (fderiv ℝ (e ∘ g') (s, 0) (0, 1) = 0 ↔
      mfderiv 𝓘(ℝ, ℝ × ℝ) I g' (s, 0) (0, 1) = 0) := fun s hs =>
    CoreFraming.fderiv_chart_comp_eq_zero_iff he hes hsm.contMDiffAt (hgs' s hs)
  have hnonneg : ∀ s, c s ∈ e.source →
      0 ≤ fderiv ℝ (e ∘ g) (s, 0) (1, 0) 0 * fderiv ℝ (e ∘ g) (s, 0) (0, 1) 1 -
        fderiv ℝ (e ∘ g) (s, 0) (1, 0) 1 * fderiv ℝ (e ∘ g) (s, 0) (0, 1) 0 := by
    intro s hs
    rcases hinv s with h | h
    · rw [(hzero s hs).2 h]
      simp
    · exact ((hpos s hs).1 h).le
  have hgain : ∀ s, Real.cos (2 * Real.pi * δ) < Real.cos (2 * Real.pi * (s - s₀)) →
      IsPositiveAt o g' s := by
    intro s hs
    obtain ⟨hcs, hv⟩ := hwin s hs.le
    have hlam := CoreTube.windowBump_pos hs
    have hT : fderiv ℝ (e ∘ g) (s, 0) (1, 0) = fderiv ℝ (e ∘ c) s 1 :=
      fderiv_chart_comp_axis he hg.contMDiffAt (hgs s hcs) hgc
    have h0 := hnonneg s hcs
    rw [hpos' s hcs, hD10 s hcs, hD01 s hcs]
    rw [hT] at h0 ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [mul_pos hlam hv]
  have hkeep : ∀ s, ¬ Real.cos (2 * Real.pi * δ) < Real.cos (2 * Real.pi * (s - s₀)) →
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s, 0) (0, 1) = 0 →
        mfderiv 𝓘(ℝ, ℝ × ℝ) I g' (s, 0) (0, 1) = 0) ∧
      (IsPositiveAt o g s → IsPositiveAt o g' s) := by
    intro s hs
    have hlam : CoreTube.windowBump s₀ δ s = 0 := CoreTube.windowBump_eq_zero (not_lt.1 hs)
    by_cases hcs : c s ∈ e.source
    · have hDeq : fderiv ℝ (e ∘ g') (s, 0) = fderiv ℝ (e ∘ g) (s, 0) := by
        rw [hD s hcs, hlam, zero_smul, ContinuousLinearMap.zero_smulRight, add_zero]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [← hzero' s hcs, hDeq, hzero s hcs]
        exact h
      · rw [hpos' s hcs, hDeq, ← hpos s hcs]
        exact h
    · have heq : g' =ᶠ[𝓝 (s, 0)] g :=
        CoreFraming.stepMap_eventuallyEq_of_notMem hρ hbox v (by rwa [hgc])
      refine ⟨fun h => ?_, fun h => (isPositiveAt_congr heq).2 h⟩
      rw [heq.mfderiv_eq]
      exact h
  refine ⟨g', hsm, fun s t => CoreFraming.stepMap_add_one hper v s₀ δ ρ s t, hax, fun s => ?_,
    fun s h => ?_, hgain⟩
  · by_cases hs : Real.cos (2 * Real.pi * δ) < Real.cos (2 * Real.pi * (s - s₀))
    · exact Or.inr (hgain s hs)
    · rcases hinv s with h | h
      · exact Or.inl ((hkeep s hs).1 h)
      · exact Or.inr ((hkeep s hs).2 h)
  · by_cases hs : Real.cos (2 * Real.pi * δ) < Real.cos (2 * Real.pi * (s - s₀))
    · exact hgain s hs
    · exact (hkeep s hs).2 h

/-- **Oriented charts onto the plane.**  Around an interior point of an oriented surface, and
inside any given neighbourhood of it, there is an orientation-preserving chart onto the whole
plane, smooth with smooth inverse, whose domain consists of interior points. -/
theorem exists_oriented_chart (hE : finrank ℝ E = 2) (o : Manifold.Orientation I M) {x : M}
    (hx : I.IsInteriorPoint x) {U : Set M} (hU : U ∈ nhds x) :
    ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2)), x ∈ e.source ∧ e.source ⊆ U ∧
      e.target = univ ∧ ContMDiffOn I (𝓡 2) ∞ e e.source ∧ ContMDiff (𝓡 2) I ∞ e.symm ∧
      (∀ y ∈ e.source, I.IsInteriorPoint y) ∧
      ∀ y ∈ e.source, o.PreservesAt (Manifold.Orientation.euclidean 2) e y := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hE]; norm_num)
  obtain ⟨L⟩ : Nonempty (EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
      (by rw [finrank_euclideanSpace_fin, hE])
  obtain ⟨e₀, hxs, -, hsU, ht, hsm, hsymm, hint⟩ :=
    Manifold.exists_openPartialHomeomorph_of_isInteriorPoint L hx hU
  -- the chart is a local diffeomorphism at every point of its source
  have hloc : ∀ y ∈ e₀.source, IsLocalDiffeomorphAt I (𝓡 2) ∞ e₀ y := fun y hy =>
    ⟨⟨e₀.toPartialEquiv, e₀.open_source, e₀.open_target, hsm, hsymm.contMDiffOn⟩, hy,
      fun _ _ => rfl⟩
  -- its source is preconnected
  have hconn : IsPreconnected e₀.source := by
    have h1 : e₀.symm '' univ = e₀.source := by
      rw [← ht]
      exact e₀.symm.image_source_eq_target
    rw [← h1]
    exact isPreconnected_univ.image _ (by rw [← ht]; exact e₀.continuousOn_symm)
  have hbij : Function.Bijective (mfderiv I (𝓡 2) e₀ x) :=
    ((hloc x hxs).mfderivToContinuousLinearEquiv (by simp)).bijective
  rcases Manifold.Orientation.preservesAt_or_neg o (Manifold.Orientation.euclidean 2) hbij
    with h | h
  · exact ⟨e₀, hxs, hsU, ht, hsm, hsymm, hint, fun y hy =>
      h.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) hconn hloc hxs hy⟩
  · -- the chart reverses orientation: follow it by a reflection of the plane
    have hv : (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
      intro h0
      have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h0
      simp at h1
    set R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (Submodule.span ℝ {(EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2))})ᗮ.reflection
      with hR
    have hRrev : (-Manifold.Orientation.euclidean 2).Preserves
        (Manifold.Orientation.euclidean 2) R :=
      Manifold.Orientation.neg_preserves_iff.2
        (Manifold.Orientation.euclidean_reverses_reflection _ hv)
    have hRsm : ContMDiff (𝓡 2) (𝓡 2) ∞ R := R.toContinuousLinearEquiv.contDiff.contMDiff
    have hRsymm : ContMDiff (𝓡 2) (𝓡 2) ∞ R.symm :=
      R.symm.toContinuousLinearEquiv.contDiff.contMDiff
    have hneg : ∀ y ∈ e₀.source,
        o.PreservesAt (-Manifold.Orientation.euclidean 2) e₀ y := fun y hy =>
      h.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) hconn hloc hxs hy
    have hsrc : (e₀.trans R.toHomeomorph.toOpenPartialHomeomorph).source = e₀.source := by
      rw [OpenPartialHomeomorph.trans_source]
      simp
    refine ⟨e₀.trans R.toHomeomorph.toOpenPartialHomeomorph, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsrc]
      exact hxs
    · rw [hsrc]
      exact hsU
    · rw [OpenPartialHomeomorph.trans_target]
      simp [ht]
    · rw [hsrc]
      exact hRsm.comp_contMDiffOn hsm
    · exact hsymm.comp hRsymm
    · rw [hsrc]
      exact hint
    · rw [hsrc]
      intro y hy
      exact (hRrev (e₀ y)).comp (hneg y hy) (hRsm.mdifferentiableAt (by simp))
        ((hsm.contMDiffAt (e₀.open_source.mem_nhds hy)).mdifferentiableAt (by simp))

/-- **Oriented windows exist.**  Around every parameter `s₀` of an immersed closed curve in the
interior of an oriented surface there are a chart onto the plane which preserves orientation, a
periodic window about `s₀` over which the curve lies in the domain of the chart, and a vector
which, read in the chart, lies to the left of the velocity of the curve over the window. -/
theorem exists_window (hE : finrank ℝ E = 2) (o : Manifold.Orientation I M) {c : ℝ → M}
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) (hper : ∀ s, c (s + 1) = c s)
    (himm : ∀ s, Function.Injective (mfderiv 𝓘(ℝ, ℝ) I c s))
    (hint : ∀ s, I.IsInteriorPoint (c s)) (s₀ : ℝ) :
    ∃ (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2))) (δ : ℝ)
      (v : EuclideanSpace ℝ (Fin 2)),
      ContMDiffOn I (𝓡 2) ∞ e e.source ∧ ContMDiff (𝓡 2) I ∞ e.symm ∧ e.target = univ ∧
      (∀ y ∈ e.source, o.PreservesAt (Manifold.Orientation.euclidean 2) e y) ∧ 0 < δ ∧
      δ ≤ 1 / 2 ∧
      ∀ s, Real.cos (2 * Real.pi * δ) ≤ Real.cos (2 * Real.pi * (s - s₀)) →
        c s ∈ e.source ∧ 0 < fderiv ℝ (e ∘ c) s 1 0 * v 1 - fderiv ℝ (e ∘ c) s 1 1 * v 0 := by
  obtain ⟨e, hxe, -, het, he, hes, -, hor⟩ := exists_oriented_chart hE o (hint s₀) univ_mem
  set W : Set ℝ := c ⁻¹' e.source with hW
  have hWo : IsOpen W := e.open_source.preimage hc.continuous
  have hcd : ContDiffOn ℝ ∞ (e ∘ c) W := fun s hs =>
    (CoreFraming.contDiffAt_chart_comp he hc.contMDiffAt hs).contDiffWithinAt
  have hT : ContinuousOn (fun s => fderiv ℝ (e ∘ c) s 1) W :=
    (hcd.continuousOn_fderiv_of_isOpen hWo (by simp)).clm_apply continuousOn_const
  have hT0 : fderiv ℝ (e ∘ c) s₀ 1 ≠ 0 := by
    intro h0
    have h4 := (CoreFraming.fderiv_chart_comp_eq_zero_iff he hes hc.contMDiffAt hxe).1 h0
    have h5 : (1 : ℝ) = 0 := himm s₀ (h4.trans (map_zero _).symm)
    exact one_ne_zero h5
  set T₀ : EuclideanSpace ℝ (Fin 2) := fderiv ℝ (e ∘ c) s₀ 1 with hT₀
  set v : EuclideanSpace ℝ (Fin 2) := !₂[-(T₀ 1), T₀ 0] with hv
  have hv0 : 0 < T₀ 0 * v 1 - T₀ 1 * v 0 := by
    have hne : T₀ 0 ≠ 0 ∨ T₀ 1 ≠ 0 := by
      by_contra hcon
      obtain ⟨hc0, hc1⟩ := not_or.1 hcon
      apply hT0
      ext i
      fin_cases i
      · exact not_not.1 hc0
      · exact not_not.1 hc1
    have h1 : T₀ 0 * v 1 - T₀ 1 * v 0 = T₀ 0 ^ 2 + T₀ 1 ^ 2 := by
      simp [hv]
      ring
    rw [h1]
    rcases hne with h | h
    · have := sq_pos_of_ne_zero h
      positivity
    · have := sq_pos_of_ne_zero h
      positivity
  have hcoord : ∀ i : Fin 2, ContinuousOn (fun s => fderiv ℝ (e ∘ c) s 1 i) W := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp_continuousOn hT
  have hcont : ContinuousOn
      (fun s => fderiv ℝ (e ∘ c) s 1 0 * v 1 - fderiv ℝ (e ∘ c) s 1 1 * v 0) W :=
    ((hcoord 0).mul continuousOn_const).sub ((hcoord 1).mul continuousOn_const)
  have hs₀W : s₀ ∈ W := hxe
  have hnhds : {s | s ∈ W ∧ 0 < fderiv ℝ (e ∘ c) s 1 0 * v 1 - fderiv ℝ (e ∘ c) s 1 1 * v 0} ∈
      𝓝 s₀ := by
    filter_upwards [hWo.mem_nhds hs₀W,
      (hcont.continuousAt (hWo.mem_nhds hs₀W)).eventually (lt_mem_nhds hv0)] with s h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  have hδ : 0 < min (r / 2) (1 / 2) := lt_min (by positivity) (by norm_num)
  have hδ' : min (r / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  refine ⟨e, min (r / 2) (1 / 2), v, he, hes, het, hor, hδ, hδ', fun s hs => ?_⟩
  obtain ⟨k, hk⟩ := CoreTube.exists_int_abs_sub_le_of_cos_le hδ hδ' hs
  have hmem : s - k ∈ Metric.ball s₀ r := by
    rw [Metric.mem_ball, Real.dist_eq, show s - k - s₀ = s - s₀ - k by ring]
    exact lt_of_le_of_lt hk (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  obtain ⟨h1, h2⟩ := hball hmem
  have hp : Function.Periodic c 1 := hper
  have hck : ∀ x : ℝ, c (x - k) = c x := fun x => by
    have := (hp.int_mul k) (x - k)
    simpa using this.symm
  have hfun : (e ∘ c) = fun x => (e ∘ c) (x - k) := funext fun x => by
    simp only [Function.comp_apply, hck]
  have hfd : fderiv ℝ (e ∘ c) s = fderiv ℝ (e ∘ c) (s - k) := by
    conv_lhs => rw [hfun]
    exact fderiv_comp_sub (f := e ∘ c) (x := s) (k : ℝ)
  refine ⟨?_, ?_⟩
  · have h3 : c (s - k) ∈ e.source := h1
    rwa [hck] at h3
  · rw [hfd]
    exact h2

/-- **A closed curve of an oriented surface has a band.**  An immersed smooth closed curve `c`
in the interior of an oriented surface is the restriction to the first axis of a smooth map of
the plane, of period `1` in the first variable, whose differential is injective at the points of
the first axis. -/
theorem exists_contMDiff_injective_mfderiv_axis (hE : finrank ℝ E = 2)
    (o : Manifold.Orientation I M) {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c)
    (hper : ∀ s, c (s + 1) = c s) (himm : ∀ s, Function.Injective (mfderiv 𝓘(ℝ, ℝ) I c s))
    (hint : ∀ s, I.IsInteriorPoint (c s)) :
    ∃ g : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g ∧ (∀ s t, g (s + 1, t) = g (s, t)) ∧
      (∀ s, g (s, 0) = c s) ∧ ∀ s, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s, 0)) := by
  choose e δ v he hes het hor hδ hδ' hwin using exists_window hE o hc hper himm hint
  set U : ℝ → Set ℝ := fun s₀ =>
    {s | Real.cos (2 * Real.pi * δ s₀) < Real.cos (2 * Real.pi * (s - s₀))} with hU
  have hUo : ∀ s₀, IsOpen (U s₀) := fun s₀ => isOpen_lt continuous_const (by fun_prop)
  obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover U hUo
    (fun s (_ : s ∈ Icc (0 : ℝ) 1) =>
      mem_iUnion.2 ⟨s, CoreTube.cos_lt_cos_self (hδ s) (hδ' s) s⟩)
  have key : ∀ t : Finset ℝ, ∃ g : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g ∧
      (∀ s t, g (s + 1, t) = g (s, t)) ∧ (∀ s, g (s, 0) = c s) ∧
      (∀ s, mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s, 0) (0, 1) = 0 ∨ IsPositiveAt o g s) ∧
      ∀ s₀ ∈ t, ∀ s ∈ U s₀, IsPositiveAt o g s := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      exact ⟨fun q => c q.1, hc.comp contDiff_fst.contMDiff, fun s t => hper s, fun s => rfl,
        fun s => Or.inl (mfderiv_comp_fst_apply (hc.mdifferentiableAt (by simp)) 0),
        fun s₀ hs₀ => absurd hs₀ (Finset.notMem_empty _)⟩
    | insert a t _ ih =>
      obtain ⟨g, hg, hgper, hgc, hinv, hpos⟩ := ih
      obtain ⟨g', hg', hg'per, hg'c, hinv', hkeep, hgain⟩ :=
        exists_step (he a) (hes a) (het a) (hor a) hg hgper hgc a (δ a) (v a) (hwin a) hinv
      refine ⟨g', hg', hg'per, hg'c, hinv', fun s₀ hs₀ s hs => ?_⟩
      rcases Finset.mem_insert.1 hs₀ with rfl | h
      · exact hgain s hs
      · exact hkeep s (hpos s₀ h s hs)
  obtain ⟨g, hg, hgper, hgc, -, hpos⟩ := key t
  refine ⟨g, hg, hgper, hgc, fun s => ?_⟩
  have hfr : Int.fract s ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  obtain ⟨s₀, hs₀, hmem⟩ := mem_iUnion₂.1 (ht hfr)
  refine (hpos s₀ hs₀ s ?_).injective_mfderiv (hg.mdifferentiableAt (by simp))
  have h1 : Real.cos (2 * Real.pi * (Int.fract s - s₀)) = Real.cos (2 * Real.pi * (s - s₀)) := by
    rw [Int.fract, show 2 * Real.pi * (s - ⌊s⌋ - s₀) = 2 * Real.pi * (s - s₀) -
      ⌊s⌋ * (2 * Real.pi) by ring, Real.cos_sub_int_mul_two_pi]
  have h2 : Real.cos (2 * Real.pi * δ s₀) < Real.cos (2 * Real.pi * (Int.fract s - s₀)) := hmem
  rw [h1] at h2
  exact h2

end Skein.SurfaceFraming

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **Every core system of an oriented surface has bands.**  A system of disjoint embedded
closed curves in the interior of an oriented surface is the system of centre lines of a family
of pairwise disjoint embedded annuli in the surface. -/
theorem IsCoreSystem.exists_isBandFamily_of_orientation [T2Space M] (hE : finrank ℝ E = 2)
    (o : Manifold.Orientation I M) {n : ℕ} {c : Fin n → ℝ → M} (hc : IsCoreSystem I c) :
    ∃ b : Fin n → ℝ × ℝ → M, IsBandFamily I b ∧ ∀ i s, b i (s, 0) = c i s := by
  obtain ⟨hsm, hper, himm, hinj, hint⟩ := hc
  choose g hg hgper hgc hginj using fun i =>
    SurfaceFraming.exists_contMDiff_injective_mfderiv_axis hE o (hsm i) (hper i) (himm i)
      (hint i)
  have hgerm : IsBandGerm I g := by
    refine ⟨hg, hgper, hginj, fun i j s s' h => ?_, fun i s => ?_⟩
    · rw [hgc, hgc] at h
      exact hinj i j s s' h
    · rw [hgc]
      exact hint i s
  obtain ⟨ε, hε, hfam⟩ := exists_pos_forall_isBandFamily_thinBand (Φ := fun _ => g)
    (fun i => (hg i).comp contDiff_snd.contMDiff) (fun _ _ => hgerm)
  refine ⟨thinBand ε g, hfam 0 (left_mem_Icc.2 zero_le_one) ε hε le_rfl, fun i s => ?_⟩
  rw [thinBand_apply, mul_zero, hgc]

end Skein.Fibred

namespace Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- **Annular neighbourhoods of disjoint curves.**  Pairwise disjoint smooth simple closed
curves of an oriented surface are the centre lines of a family of pairwise disjoint embedded
annuli in the surface. -/
theorem exists_isBandFamily_range_eq (o : Manifold.Orientation (𝓡∂ 2) F) {n : ℕ}
    {c : Fin n → Set F} (hc : ∀ i, Surface.IsSmoothSimpleClosedCurve (c i))
    (hd : Pairwise (Function.onFun Disjoint c)) :
    ∃ b : Fin n → ℝ × ℝ → F, IsBandFamily (𝓡∂ 2) b ∧
      ∀ i, (range fun s : ℝ => b i (s, 0)) = c i := by
  choose γ hγ hper himm hinj hint hrange using hc
  have hcore : Fibred.IsCoreSystem (𝓡∂ 2) γ := by
    refine ⟨hγ, hper, himm, fun i j s s' h => ?_, hint⟩
    have hij : i = j := by
      by_contra hne
      have h1 : γ i s ∈ c i := by
        rw [← hrange i]
        exact mem_range_self s
      have h2 : γ i s ∈ c j := by
        rw [← hrange j, h]
        exact mem_range_self s'
      exact Set.disjoint_left.1 (hd hne) h1 h2
    subst hij
    exact ⟨rfl, hinj i s s' h⟩
  obtain ⟨b, hb, hbc⟩ := hcore.exists_isBandFamily_of_orientation finrank_euclideanSpace_fin o
  refine ⟨b, hb, fun i => ?_⟩
  rw [← hrange i]
  exact congrArg range (funext fun s => hbc i s)

end Skein
