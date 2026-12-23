/-
The birth of a 1-handle and a 2-handle in a chart.
-/
import Canon.Lemmas.Bordism.MorseNormalise
import Canon.Lemmas.Manifold.FiberwiseCritical
import Canon.Lemmas.Manifold.SubmersionChart
import Canon.Lemmas.Published5.Cerf.BirthCritical
import Canon.Lemmas.Published5.Cerf.Oval
import Canon.Published5.Cerf.AttachingLink
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Births in a chart

In a chart in which the cutting function of an attaching link is the model of a birth, we change the
function in a small ball and add a solid torus about the oval.

## Main definitions

* `Published5.Cerf.IsBirthChart L r ρ c`: the chart `c` is suitable for a birth in the ball of the
  radius `ρ`.
* `Published5.Cerf.IsBirthChart.path`: the family of cutting functions.
* `Published5.Cerf.IsBirthChart.attachingLink`: the attaching link after the birth.
-/

open Manifold Metric Set Module Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published5.Cerf

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- In the chart `c`, whose values fill the ball of the radius `2 * ρ`, the cutting function of the
attaching link `L` is the model of a birth, and the chart does not meet the solid tori, not even if
the disc is enlarged to the radius `r`. -/
structure IsBirthChart (L : AttachingLink M) (r ρ : ℝ)
    (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))) : Prop where
  /-- The chart is smooth. -/
  mem_maximalAtlas : c ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M
  /-- The radius is positive. -/
  pos : 0 < ρ
  /-- The radius is at most one. -/
  le_one : ρ ≤ 1
  /-- The chart contains the larger ball. -/
  closedBall_subset : closedBall 0 (2 * ρ) ⊆ c.target
  /-- The cutting function is the model of a birth. -/
  cut_symm : ∀ x ∈ c.target, L.cut (c.symm x) = birthModel (birthSize ρ) x
  /-- The chart does not meet the solid tori. -/
  tube_notMem : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ r → L.tube i (t, w) ∉ c.source
  /-- The enlarged disc contains a neighbourhood of the unit disc. -/
  one_lt : 1 < r

/-- A linear form that does not vanish is surjective. -/
theorem surjective_of_ne_zero {φ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ} (h : φ ≠ 0) :
    Function.Surjective φ := fun a => by
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 h
  exact ⟨(a / φ v) • v, by rw [map_smul]; exact div_mul_cancel₀ a hv⟩

namespace IsBirthChart

variable {L : AttachingLink M} {r ρ : ℝ} {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))}

/-- The parameter of a birth in a small ball is small. -/
theorem birthSize_le (h : IsBirthChart L r ρ c) : birthSize ρ ≤ ρ ^ 2 / 4 := by
  have h1 := birthSize_mul ρ
  have h2 := birthSize_pos h.pos
  nlinarith [bumpSlope_nonneg]

/-- The parameter of a birth is at most a quarter. -/
theorem birthSize_le_quarter (h : IsBirthChart L r ρ c) : birthSize ρ ≤ 1 / 4 := by
  have h1 := h.birthSize_le
  have h2 := h.pos
  have h3 := h.le_one
  nlinarith

/-- The function on `M` by which the cutting function changes. -/
def bump (_ : IsBirthChart L r ρ c) (z : M) : ℝ :=
  c.source.indicator (fun z => scaledBump ρ (c z) * c z 0) z

/-- The family of cutting functions: its parameter falls from `birthSize ρ` to `-birthSize ρ`. -/
def path (h : IsBirthChart L r ρ c) (s : ℝ) (z : M) : ℝ :=
  L.cut z - (birthSize ρ - s) * h.bump z

/-- In the chart the family is the cut-off model. -/
theorem path_of_mem (h : IsBirthChart L r ρ c) (s : ℝ) {z : M} (hz : z ∈ c.source) :
    h.path s z = cutBirth ρ s (c z) := by
  have h1 := h.cut_symm (c z) (c.map_source hz)
  rw [c.left_inv hz] at h1
  unfold path bump
  rw [indicator_of_mem hz, h1]
  rfl

/-- The family in the coordinates of the chart. -/
theorem path_symm (h : IsBirthChart L r ρ c) (s : ℝ) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ c.target) : h.path s (c.symm x) = cutBirth ρ s x := by
  rw [h.path_of_mem s (c.map_target hx), c.right_inv hx]

/-- The change takes place in the larger ball. -/
theorem bump_of_notMem (h : IsBirthChart L r ρ c) {z : M}
    (hz : z ∉ c.symm '' closedBall 0 (2 * ρ)) : h.bump z = 0 := by
  unfold bump
  by_cases hs : z ∈ c.source
  · rw [indicator_of_mem hs]
    have h1 : 2 * ρ ≤ ‖c z‖ := by
      by_contra hlt
      exact hz ⟨c z, mem_closedBall_zero_iff.2 (not_le.1 hlt).le, c.left_inv hs⟩
    rw [scaledBump_of_le_norm h.pos h1, zero_mul]
  · exact indicator_of_notMem hs _

/-- Outside the larger ball the family is constant. -/
theorem path_of_notMem (h : IsBirthChart L r ρ c) (s : ℝ) {z : M}
    (hz : z ∉ c.symm '' closedBall 0 (2 * ρ)) : h.path s z = L.cut z := by
  unfold path
  rw [h.bump_of_notMem hz, mul_zero, sub_zero]

/-- The larger ball is compact. -/
theorem isCompact_image (h : IsBirthChart L r ρ c) :
    IsCompact (c.symm '' closedBall 0 (2 * ρ)) :=
  (isCompact_closedBall _ _).image_of_continuousOn (c.continuousOn_symm.mono h.closedBall_subset)

/-- Every point is in the chart, or a neighbourhood of it is outside the larger ball. -/
theorem mem_source_or (h : IsBirthChart L r ρ c) (z : M) :
    z ∈ c.source ∨ ∀ᶠ y in 𝓝 z, y ∉ c.symm '' closedBall 0 (2 * ρ) := by
  by_cases hz : z ∈ c.symm '' closedBall 0 (2 * ρ)
  · obtain ⟨x, hx, rfl⟩ := hz
    exact Or.inl (c.map_target (h.closedBall_subset hx))
  · exact Or.inr (h.isCompact_image.isClosed.isOpen_compl.mem_nhds hz)

/-- The chart is smooth. -/
theorem contMDiffOn (h : IsBirthChart L r ρ c) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ c c.source :=
  contMDiffOn_of_mem_maximalAtlas h.mem_maximalAtlas

/-- The inverse of the chart is smooth. -/
theorem contMDiffOn_symm (h : IsBirthChart L r ρ c) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4) ∞ c.symm c.target :=
  contMDiffOn_symm_of_mem_maximalAtlas h.mem_maximalAtlas

/-- The chart is differentiable both ways. -/
theorem mDifferentiable (h : IsBirthChart L r ρ c) :
    c.MDifferentiable (𝓡 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) :=
  mDifferentiable_of_mem_maximalAtlas h.mem_maximalAtlas

/-- The change of the cutting function is smooth. -/
theorem contMDiff_bump (h : IsBirthChart L r ρ c) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h.bump := fun z => by
  rcases h.mem_source_or z with hz | hz
  · have h1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => scaledBump ρ x * x 0 :=
      (contDiff_scaledBump ρ).mul
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff
    have h2 : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun z => scaledBump ρ (c z) * c z 0) z :=
      h1.contMDiff.contMDiffAt.comp z (h.contMDiffOn.contMDiffAt (c.open_source.mem_nhds hz))
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [c.open_source.mem_nhds hz] with y hy
    exact indicator_of_mem hy _
  · exact contMDiffAt_const.congr_of_eventuallyEq (hz.mono fun y hy => h.bump_of_notMem hy)

/-- The family of cutting functions is smooth. -/
theorem contMDiff_path (h : IsBirthChart L r ρ c) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M => h.path p.1 p.2 :=
  (L.contMDiff_cut.comp contMDiff_snd).sub
    ((contMDiff_const.sub contMDiff_fst).mul (h.contMDiff_bump.comp contMDiff_snd))

/-- The family begins with the cutting function of the attaching link. -/
theorem path_birthSize (h : IsBirthChart L r ρ c) : h.path (birthSize ρ) = L.cut := by
  funext z
  simp [path]

/-- The cutting functions of the family are smooth. -/
theorem contMDiff_path_right (h : IsBirthChart L r ρ c) (s : ℝ) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (h.path s) :=
  h.contMDiff_path.comp (contMDiff_const.prodMk contMDiff_id)

/-- In the chart, the critical points of the family are those of the cut-off model. -/
theorem isCriticalPoint_path_iff (h : IsBirthChart L r ρ c) (s : ℝ) {z : M} (hz : z ∈ c.source) :
    IsCriticalPoint (𝓡 4) (h.path s) z ↔ fderiv ℝ (cutBirth ρ s) (c z) = 0 := by
  rw [isCriticalPoint_congr_of_eventuallyEq (g := cutBirth ρ s ∘ c)
    (by filter_upwards [c.open_source.mem_nhds hz] with y hy using h.path_of_mem s hy)]
  exact isCriticalPoint_comp_iff (h.mDifferentiable.mdifferentiableAt hz)
    (h.mDifferentiable.mfderiv_surjective hz) (hasFDerivAt_cutBirth ρ s _).differentiableAt

/-- In the larger ball, the critical points of the family lie in the smaller ball. -/
theorem norm_le_of_isCriticalPoint (h : IsBirthChart L r ρ c) {s : ℝ}
    (hs : s ∈ Icc (-birthSize ρ) (birthSize ρ)) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ closedBall 0 (2 * ρ)) (hc : IsCriticalPoint (𝓡 4) (h.path s) (c.symm x)) :
    ‖x‖ ≤ ρ := by
  have h1 := h.closedBall_subset hx
  rw [h.isCriticalPoint_path_iff s (c.map_target h1), c.right_inv h1] at hc
  exact (fderiv_cutBirth_eq_zero h.pos h.le_one hs hc).1

/-- The family has a critical point with the value zero at the moment of the birth alone. -/
theorem eq_zero_of_isCriticalPoint (h : IsBirthChart L r ρ c) {s : ℝ}
    (hs : s ∈ Icc (-birthSize ρ) (birthSize ρ)) {z : M} (hz : h.path s z = 0)
    (hc : IsCriticalPoint (𝓡 4) (h.path s) z) : s = 0 := by
  rcases h.mem_source_or z with hs' | hs'
  · obtain ⟨h1, h2, h3, h4, h5⟩ :=
      fderiv_cutBirth_eq_zero h.pos h.le_one hs ((h.isCriticalPoint_path_iff s hs').1 hc)
    rw [h.path_of_mem s hs', cutBirth_of_norm_le h.pos s h1] at hz
    unfold birthModel at hz
    rw [h3, h4, h5] at hz
    have h6 : c z 0 ^ 3 = 0 := by linear_combination (-1 / 2) * hz + (c z 0 / 2) * h2
    have h7 : c z 0 = 0 := by simpa using h6
    rw [h7] at h2
    linarith
  · exfalso
    have h1 : h.path s =ᶠ[𝓝 z] L.cut := hs'.mono fun y hy => h.path_of_notMem s hy
    have h2 := (isCriticalPoint_congr_of_eventuallyEq h1).1 hc
    obtain ⟨v, hv⟩ := (L.isRegularValue_cut z (h1.self_of_nhds ▸ hz)).2 (show ℝ from 1)
    rw [h2.2] at hv
    exact zero_ne_one (α := ℝ) hv

/-- At a critical point below the level, after the birth, either the function has not changed or the
point is the new critical point of index one. -/
theorem critical_cases (h : IsBirthChart L r ρ c) {z : M} (hz : h.path (-birthSize ρ) z < 0)
    (hc : IsCriticalPoint (𝓡 4) (h.path (-birthSize ρ)) z) :
    (z ∈ c.source ∧ ‖c z‖ < ρ ∧ 0 < c z 0 ∧ fderiv ℝ (birthModel (-birthSize ρ)) (c z) = 0) ∨
      h.path (-birthSize ρ) =ᶠ[𝓝 z] L.cut := by
  rcases h.mem_source_or z with hs | hs
  · left
    obtain ⟨h1, h2, h3, h4, h5⟩ := fderiv_cutBirth_eq_zero h.pos h.le_one
      (left_mem_Icc.2 (by linarith [birthSize_pos h.pos]))
      ((h.isCriticalPoint_path_iff _ hs).1 hc)
    rw [h.path_of_mem _ hs, cutBirth_of_norm_le h.pos _ h1] at hz
    unfold birthModel at hz
    rw [h3, h4, h5] at hz
    have h6 := birthSize_pos h.pos
    have h7 := h.birthSize_le
    have h8 := h.pos
    have h9 : 0 < c z 0 := by
      by_contra hn
      push Not at hn
      have h10 : 3 * c z 0 ^ 2 = birthSize ρ := by linarith
      have h11 : c z 0 ^ 3 + -birthSize ρ * c z 0 = -(2 * c z 0 ^ 2 * c z 0) := by
        rw [← h10]; ring
      have h12 : 0 ≤ -(2 * c z 0 ^ 2 * c z 0) := by
        have := mul_nonneg (sq_nonneg (c z 0)) (neg_nonneg.2 hn)
        linarith
      linarith
    refine ⟨hs, ?_, h9, ?_⟩
    · have h10 : ‖c z‖ ^ 2 = c z 0 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, h3, h4, h5]
        simp
      refine lt_of_pow_lt_pow_left₀ 2 h.pos.le ?_
      rw [h10]
      nlinarith [pow_pos h8 2]
    · rw [fderiv_birthModel_eq_zero_iff]
      exact ⟨by linarith, h3, h4, h5⟩
  · exact Or.inr (hs.mono fun y hy => h.path_of_notMem _ hy)

/-- Near a point of the smaller ball the cutting function after the birth is the model. -/
theorem path_eventuallyEq (h : IsBirthChart L r ρ c) (s : ℝ) {z : M} (hz : z ∈ c.source)
    (hz' : ‖c z‖ < ρ) : h.path s =ᶠ[𝓝 z] birthModel s ∘ c := by
  have h1 : ∀ᶠ y in 𝓝 z, ‖c y‖ < ρ :=
    (c.continuousAt hz).norm.eventually (isOpen_Iio.mem_nhds hz')
  filter_upwards [c.open_source.mem_nhds hz, h1] with y hy hy'
  rw [h.path_of_mem s hy, cutBirth_of_norm_le h.pos s hy'.le]
  rfl

/-- The new critical point below the level is non-degenerate of index one. -/
theorem nondegenerate_and_index (h : IsBirthChart L r ρ c) {z : M}
    (hc : IsCriticalPoint (𝓡 4) (h.path (-birthSize ρ)) z) (hz : h.path (-birthSize ρ) z < 0) :
    IsNondegenerateCriticalPointB (𝓡 4) (h.path (-birthSize ρ)) z ∧
      morseIndexB (𝓡 4) (h.path (-birthSize ρ)) z ≤ 1 := by
  rcases h.critical_cases hz hc with ⟨hs, h1, h2, h3⟩ | h1
  · obtain ⟨h4, h5⟩ := nondegenerate_and_index_of_eventuallyEq h.mem_maximalAtlas hs
      (h.path_eventuallyEq (-birthSize ρ) hs h1) h3 h2.ne'
    exact ⟨h4, (h5.trans (ncard_of_pos h2)).le⟩
  · have h2 : L.cut z < 0 := h1.self_of_nhds ▸ hz
    have h3 := (isCriticalPoint_congr_of_eventuallyEq h1).1 hc
    exact ⟨(isNondegenerateCriticalPoint_congr_of_eventuallyEq h1).2
      (L.isNondegenerate_of_neg z h3 h2), (morseIndex_congr_of_eventuallyEq h1).trans_le
        (L.index_le_one_of_neg z h3 h2)⟩

/-- A smooth map into the chart gives a smooth map into the manifold. -/
theorem contMDiff_symm_comp (h : IsBirthChart L r ρ c) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → EuclideanSpace ℝ (Fin 4)} (hg : ContDiff ℝ ∞ g)
    (hmem : ∀ p, g p ∈ c.target) : ContMDiff 𝓘(ℝ, E) (𝓡 4) ∞ fun p => c.symm (g p) :=
  h.contMDiffOn_symm.comp_contMDiff hg.contMDiff hmem

/-- An immersion into the chart gives an immersion into the manifold. -/
theorem mfderiv_symm_comp_injective (h : IsBirthChart L r ρ c) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → EuclideanSpace ℝ (Fin 4)} {p : E} (hg : DifferentiableAt ℝ g p)
    (hmem : g p ∈ c.target) (hinj : Function.Injective (fderiv ℝ g p)) :
    Function.Injective (mfderiv 𝓘(ℝ, E) (𝓡 4) (fun p => c.symm (g p)) p) := by
  have h1 : mfderiv 𝓘(ℝ, E) (𝓡 4) (fun p => c.symm (g p)) p = _ :=
    mfderiv_comp p (h.mDifferentiable.symm.mdifferentiableAt hmem) hg.mdifferentiableAt
  rw [h1, mfderiv_eq_fderiv]
  exact (h.mDifferentiable.symm.mfderiv_injective hmem).comp hinj

/-- The solid torus that is added at the birth. -/
def newTube (_ : IsBirthChart L r ρ c) (p : ℝ × ℂ) : M := c.symm (Oval.oval (birthSize ρ) p)

/-- The new solid torus is in the smaller ball. -/
theorem norm_oval_lt (h : IsBirthChart L r ρ c) (p : ℝ × ℂ) : ‖Oval.oval (birthSize ρ) p‖ < ρ :=
  Oval.norm_oval_lt (birthSize_pos h.pos) h.birthSize_le_quarter h.pos h.birthSize_le p

/-- The points of the smaller ball are values of the chart. -/
theorem mem_target_of_norm_lt (h : IsBirthChart L r ρ c) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : ‖x‖ < ρ) : x ∈ c.target :=
  h.closedBall_subset (mem_closedBall_zero_iff.2 (by linarith [h.pos]))

/-- The new solid torus is a solid torus in the new level. -/
theorem isTubeFamily_newTube (h : IsBirthChart L r ρ c) :
    IsTubeFamily (h.path (-birthSize ρ)) fun _ : Fin 1 => h.newTube := by
  have h1 := birthSize_pos h.pos
  have h2 := h.birthSize_le_quarter
  have hmem := fun p => h.mem_target_of_norm_lt (h.norm_oval_lt p)
  have hsm := Oval.contDiff_oval h1 h2
  refine ⟨fun _ => ?_, fun _ t w => congrArg c.symm (Oval.oval_periodic _ t w), fun _ p => ?_,
    fun _ t w hw => ?_, fun i j s t w w' hw hw' h' => ⟨Subsingleton.elim _ _,
      Oval.oval_injective h1 h2 hw hw' (c.symm.injOn (hmem _) (hmem _) h')⟩⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h.contMDiff_symm_comp hsm hmem
  · unfold newTube
    rw [h.path_symm _ (hmem p), cutBirth_of_norm_le h.pos _ (h.norm_oval_lt p).le,
      Oval.birthModel_oval h1 h2 p]
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h.mfderiv_symm_comp_injective (hsm.differentiable (by simp) _) (hmem _)
      (Oval.fderiv_oval_injective h1 h2 t hw)

/-- The solid tori after the birth. -/
theorem isTubeFamily_path (h : IsBirthChart L r ρ c) : IsTubeFamily (h.path (-birthSize ρ))
    (Fin.cons h.newTube fun i p => L.tube i (p.1, tame h.one_lt p.2)) := by
  refine (L.isTubeFamily.tame h.one_lt fun i t w hw => ?_).cons h.isTubeFamily_newTube
    fun i s t w w' _ _ h' => ?_
  · rw [h.path_of_notMem _, L.isTubeFamily.apply_eq_zero]
    rintro ⟨x, hx, hx'⟩
    exact h.tube_notMem i t w hw (hx' ▸ c.map_target (h.closedBall_subset hx))
  · exact h.tube_notMem i t _ (norm_tame_le h.one_lt w')
      (h' ▸ c.map_target (h.mem_target_of_norm_lt (h.norm_oval_lt _)))

/-- The attaching link after the birth. -/
def attachingLink (h : IsBirthChart L r ρ c) : AttachingLink M where
  cut := h.path (-birthSize ρ)
  contMDiff_cut := h.contMDiff_path_right _
  isRegularValue_cut z hz := by
    have h1 := (h.contMDiff_path_right (-birthSize ρ)).mdifferentiableAt (x := z) (by simp)
    refine ⟨h1, ?_⟩
    have h2 : mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (h.path (-birthSize ρ)) z ≠ 0 := fun h0 => by
      have h2 := birthSize_pos h.pos
      linarith [h.eq_zero_of_isCriticalPoint (left_mem_Icc.2 (by linarith)) hz ⟨h1, h0⟩]
    exact surjective_of_ne_zero h2
  isCompact_nonpos := by
    refine (L.isCompact_nonpos.union h.isCompact_image).of_isClosed_subset
      (isClosed_le (h.contMDiff_path_right _).continuous continuous_const) fun z hz => ?_
    by_cases h1 : z ∈ c.symm '' closedBall 0 (2 * ρ)
    · exact Or.inr h1
    · exact Or.inl ((h.path_of_notMem _ h1).symm.trans_le hz)
  isNondegenerate_of_neg _ hc hz := (h.nondegenerate_and_index hc hz).1
  index_le_one_of_neg _ hc hz := (h.nondegenerate_and_index hc hz).2
  numTubes := L.numTubes + 1
  tube := Fin.cons h.newTube fun i p => L.tube i (p.1, tame h.one_lt p.2)
  isTubeFamily := h.isTubeFamily_path

end IsBirthChart

end Published5.Cerf
