/-
Smooth arcs between points of a regular level form a graph on it.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.BandMap
import Canon.Lemmas.Surface.FanStraighten
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Graphs on a regular level

A regular level of a function on a three-manifold is a surface. Its charts are the projections of
charts of the manifold to a coordinate plane that meets the kernel of the differential in a point.
Arcs in the level that are traced by differentiable curves with non-zero velocities, are disjoint
off their ends and leave each vertex in distinct directions form a graph of arcs on it.

## Main results

* `Manifold3.SeifertIsotopy.exists_levelChart`: the charts.
* `Manifold3.SeifertIsotopy.exists_chartedSpace_level`
* `Manifold3.SeifertIsotopy.isArcGraph_of_curves`: the graph.
-/

open Set Function Topology Filter
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin Surface

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {h : M → ℝ} {t : ℝ}

/-- **A chart of a regular level**: a linear projection of a chart of the manifold, injective on
the tangent plane of the level. -/
theorem exists_levelChart (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (x : {y : M // h y = t})
    (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (x : M) ≠ 0) :
    ∃ (Pl : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ) (e : OpenPartialHomeomorph {y : M // h y = t} ℂ),
      x ∈ e.source ∧ e x = 0 ∧
      (∀ y ∈ e.source, (y : M) ∈ (extChartAt (𝓡 3) (x : M)).source ∧
        e y = Pl (extChartAt (𝓡 3) (x : M) y - extChartAt (𝓡 3) (x : M) x)) ∧
      ∀ u, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (x : M) u = 0 → Pl u = 0 → u = 0 := by
  classical
  set φ := extChartAt (𝓡 3) (x : M) with hφ
  set z₀ := φ x
  set F : EuclideanSpace ℝ (Fin 3) → ℝ := h ∘ φ.symm
  set dF : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (x : M)
  -- the function in the chart
  have hF : HasStrictFDerivAt F dF z₀ := by
    have hsm : ContDiffAt ℝ ∞ F z₀ := by
      have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) ∞ F z₀ :=
        (hh _).comp z₀ ((contMDiffOn_extChartAt_symm (x : M)).contMDiffAt
          (extChartAt_target_mem_nhds (x : M)))
      exact contMDiffAt_iff_contDiffAt.1 h1
    have h2 := hsm.hasStrictFDerivAt (by simp)
    have h3 : fderiv ℝ F z₀ = dF := by
      have h4 := ((hh.mdifferentiable (by simp)) (x : M)).hasMFDerivAt.2
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        ModelWithCorners.range_eq_univ] at h4
      have h5 : HasFDerivWithinAt F dF univ z₀ := h4
      exact (hasFDerivWithinAt_univ.1 h5).fderiv
    rwa [h3] at h2
  -- a coordinate across the plane
  obtain ⟨i, hi⟩ : ∃ i, dF (EuclideanSpace.single i 1) ≠ 0 := by
    by_contra! hne
    refine hreg (ContinuousLinearMap.coe_injective ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
      fun i => ?_))
    simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    exact hne i
  let Pl : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
    Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      ((EuclideanSpace.proj (i.succAbove 0)).prod (EuclideanSpace.proj (i.succAbove 1)))
  have hPl : ∀ u, dF u = 0 → Pl u = 0 → u = 0 := fun u hu hu' => by
    have hu2 : u (i.succAbove 0) = 0 ∧ u (i.succAbove 1) = 0 := by
      simpa [Pl, Complex.ext_iff] using hu'
    have hz : ∀ k, k ≠ i → u k = 0 := fun k hk => by
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
      fin_cases j
      · exact hu2.1
      · exact hu2.2
    have he : u = u i • EuclideanSpace.single i (1 : ℝ) := by
      ext k
      rcases eq_or_ne k i with rfl | hk
      · simp
      · simp [hz k hk, hk]
    rw [he, map_smul, smul_eq_mul] at hu
    rw [he, (mul_eq_zero.1 hu).resolve_right hi, zero_smul]
  let L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ :=
    (LinearEquiv.ofBijective (Pl.prod dF).toLinearMap (by
      have hinj : Injective (Pl.prod dF).toLinearMap := (injective_iff_map_eq_zero _).2 fun u hu =>
        hPl u (congrArg Prod.snd hu) (congrArg Prod.fst hu)
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hinj⟩))
      |>.toContinuousLinearEquiv
  set f : EuclideanSpace ℝ (Fin 3) → ℂ × ℝ := fun z => (Pl (z - z₀), F z - t)
  have hf : HasStrictFDerivAt f (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℝ) z₀ := by
    rw [show (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℝ) = Pl.prod dF from
      ContinuousLinearMap.ext fun _ => rfl]
    refine HasStrictFDerivAt.prodMk ?_ (hF.sub_const t)
    simpa [Function.comp_def] using
      Pl.hasStrictFDerivAt.comp z₀ ((hasStrictFDerivAt_id z₀).sub_const z₀)
  -- the chart of the manifold in which the level is a plane
  let C : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)) :=
    { toPartialEquiv := φ
      open_source := isOpen_extChartAt_source _
      open_target := isOpen_extChartAt_target _
      continuousOn_toFun := continuousOn_extChartAt _
      continuousOn_invFun := continuousOn_extChartAt_symm _ }
  set Ψ := C.trans (hf.toOpenPartialHomeomorph f)
  have hxΨ : (x : M) ∈ Ψ.source :=
    ⟨mem_extChartAt_source _, hf.mem_toOpenPartialHomeomorph_source⟩
  have hΨ : ∀ y ∈ Ψ.source, Ψ y = (Pl (φ y - z₀), h y - t) := fun y hy => by
    have h1 : f (φ y) = (Pl (φ y - z₀), h y - t) := by
      simp only [f, F, comp_apply, φ.left_inv hy.1]
    rw [← h1]
    simp [Ψ, C, hf.toOpenPartialHomeomorph_coe]
    rfl
  have hlev : ∀ u : ℂ, (u, (0 : ℝ)) ∈ Ψ.target → h (Ψ.symm (u, 0)) = t := fun u hu => by
    have h1 := hΨ _ (Ψ.map_target hu)
    rw [Ψ.right_inv hu] at h1
    linarith [congrArg Prod.snd h1]
  let back : ℂ → {y : M // h y = t} := fun u =>
    if hu : h (Ψ.symm (u, 0)) = t then ⟨Ψ.symm (u, 0), hu⟩ else x
  have hback : ∀ u : ℂ, (u, (0 : ℝ)) ∈ Ψ.target → (back u : M) = Ψ.symm (u, 0) := fun u hu => by
    simp [back, hlev u hu]
  have hfwd : ∀ y : {y : M // h y = t}, (y : M) ∈ Ψ.source →
      Ψ y = (Pl (φ y - z₀), (0 : ℝ)) := fun y hy => by
    rw [hΨ _ hy, y.2, sub_self]
  let e : OpenPartialHomeomorph {y : M // h y = t} ℂ :=
    { toFun := fun y => Pl (φ y - z₀)
      invFun := back
      source := Subtype.val ⁻¹' Ψ.source
      target := {u | (u, (0 : ℝ)) ∈ Ψ.target}
      map_source' := fun y hy => by
        show (_, (0 : ℝ)) ∈ Ψ.target
        rw [← hfwd y hy]
        exact Ψ.map_source hy
      map_target' := fun u hu => by
        show (back u : M) ∈ Ψ.source
        rw [hback u hu]
        exact Ψ.map_target hu
      left_inv' := fun y hy => Subtype.ext (by
        rw [hback _ (by rw [← hfwd y hy]; exact Ψ.map_source hy), ← hfwd y hy, Ψ.left_inv hy])
      right_inv' := fun u hu => by
        have h1 := hfwd (back u) (by rw [hback u hu]; exact Ψ.map_target hu)
        rw [hback u hu, Ψ.right_inv hu] at h1
        rw [hback u hu]
        exact (congrArg Prod.fst h1).symm
      open_source := Ψ.open_source.preimage continuous_subtype_val
      open_target := Ψ.open_target.preimage (continuous_id.prodMk continuous_const)
      continuousOn_toFun := Pl.continuous.comp_continuousOn
        (((continuousOn_extChartAt _).comp continuous_subtype_val.continuousOn
          fun y hy => hy.1).sub continuousOn_const)
      continuousOn_invFun := by
        refine IsInducing.subtypeVal.continuousOn_iff.2 (ContinuousOn.congr ?_ hback)
        exact Ψ.continuousOn_symm.comp (continuous_id.prodMk continuous_const).continuousOn
          fun u hu => hu }
  exact ⟨Pl, e, hxΨ, show Pl (φ x - z₀) = 0 by rw [sub_self, map_zero],
    fun y hy => ⟨hy.1, rfl⟩, hPl⟩

/-- **A regular level is a surface.** -/
theorem exists_chartedSpace_level (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ y, h y = t → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y ≠ 0) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 2)) {y : M // h y = t}) := by
  choose Pl e he using fun x : {y : M // h y = t} => exists_levelChart hh x (hreg x x.2)
  let L := Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph
  exact ⟨{ atlas := range fun x => (e x).trans L
           chartAt := fun x => (e x).trans L
           mem_chart_source := fun x => ⟨(he x).1, mem_univ _⟩
           chart_mem_atlas := fun x => mem_range_self x }⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The velocity of a curve in a level is tangent to it, also at the ends of the interval. -/
theorem mfderiv_curveVelocity_eq_zero (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {W : ℝ → M}
    (hW : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ W) (hlev : ∀ r ∈ Icc (0 : ℝ) 1, h (W r) = t) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {x : M} (hx : W s = x) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x (curveVelocity W s) = 0 := by
  subst hx
  have hcomp := ((hh.mdifferentiable (by simp)) (W s)).hasMFDerivAt.comp s
    ((hW.mdifferentiable (by simp)) s).hasMFDerivAt
  set D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (W s)
  set D' : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) W s
  have hd : HasFDerivAt (h ∘ W) (D.comp D') s := hasMFDerivAt_iff_hasFDerivAt.1 hcomp
  show D (D' 1) = (0 : ℝ)
  exact (uniqueDiffOn_Icc zero_lt_one s hs).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt
    ((hasDerivWithinAt_const s (Icc (0 : ℝ) 1) t).congr hlev (hlev s hs))

/-- The germ of a curve at a time in a chart, as a curve on the whole line. -/
theorem exists_germCurve {W : ℝ → M} (hW : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ W) (x : M)
    (Pl : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ) {s₀ : ℝ} (hx : W s₀ = x) (a : ℝ) :
    ∃ (β : ℝ → ℂ) (η : ℝ), 0 < η ∧ ContDiff ℝ 1 β ∧
      HasDerivAt β (a • Pl (curveVelocity W s₀)) 0 ∧
      ∀ u, |u| ≤ η → β u = Pl (extChartAt (𝓡 3) x (W (s₀ + a * u)) - extChartAt (𝓡 3) x x) := by
  set φ := extChartAt (𝓡 3) x
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    ((show ContinuousAt (fun u => W (s₀ + a * u)) 0 from
      (hW.continuous.comp (by fun_prop)).continuousAt).preimage_mem_nhds
      (show φ.source ∈ 𝓝 (W (s₀ + a * 0)) by
        rw [mul_zero, add_zero, hx]; exact extChartAt_source_mem_nhds x))
  let χ : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  have hsrc : ∀ u, W (s₀ + a * (χ u * u)) ∈ φ.source := fun u => by
    refine hball (show dist (χ u * u) 0 < δ from ?_)
    rw [dist_zero_right, Real.norm_eq_abs]
    by_cases hu : χ u = 0
    · simpa [hu] using hδ
    · have hmem : u ∈ Metric.ball (0 : ℝ) δ := χ.support_eq ▸ hu
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hmem
      rw [abs_mul, abs_of_nonneg (χ.nonneg (x := u))]
      exact (mul_le_of_le_one_left (abs_nonneg u) χ.le_one).trans_lt hmem
  have hsame : ∀ u, |u| ≤ δ / 2 → χ u * u = u := fun u hu => by
    rw [χ.one_of_mem_closedBall (by rwa [mem_closedBall_zero_iff, Real.norm_eq_abs]), one_mul]
  refine ⟨fun u => Pl (φ (W (s₀ + a * (χ u * u))) - φ x), δ / 2, half_pos hδ, ?_, ?_,
    fun u hu => by simp only [hsame u hu]⟩
  · have h1 : ContDiff ℝ ∞ fun u => s₀ + a * (χ u * u) :=
      contDiff_const.add (contDiff_const.mul (χ.contDiff.mul contDiff_id))
    have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        fun u => φ (W (s₀ + a * (χ u * u))) := fun u =>
      (contMDiffAt_extChartAt' (by rw [← extChartAt_source (𝓡 3)]; exact hsrc u)).comp u
        ((hW.comp h1.contMDiff) u)
    exact Pl.contDiff.comp (((contMDiff_iff_contDiff.1 h2).of_le (by simp)).sub contDiff_const)
  · have h2 := ((hW.mdifferentiable (by simp)) s₀).hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, ModelWithCorners.range_eq_univ, id_eq, comp_id, hx] at h2
    set D' : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) W s₀ with hD'
    have h3 : HasFDerivWithinAt (fun r => φ (W r)) D' univ s₀ := h2
    have h3' := hasFDerivWithinAt_univ.1 h3
    have h1 : HasDerivAt (fun r => φ (W r)) (curveVelocity W s₀) s₀ := h3'.hasDerivAt
    have harg : HasDerivAt (fun u => s₀ + a * (χ u * u)) a 0 := by
      refine HasDerivAt.congr_of_eventuallyEq
        (f := fun u => s₀ + a * u) (by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul a).const_add s₀) ?_
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (half_pos hδ)] with u hu
      rw [hsame u (by simpa [Real.norm_eq_abs] using hu)]
    have h4 := h1.scomp_of_eq (x := (0 : ℝ)) harg (by simp)
    exact (map_smul Pl a _) ▸ Pl.hasFDerivAt.comp_hasDerivAt 0 (h4.sub_const (φ x))

variable {ι : Type*} {P : Finset {y : M // h y = t}} {c : ι → C(I, {y : M // h y = t})}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- Points of a graph near a given one lie on the arcs near their times there. -/
theorem eventually_mem_graph [T2Space M] [Finite ι] {x : {y : M // h y = t}}
    (hx : x ∈ P → ∃ l, c l 0 = x)
    (hxG : x ∈ graph P c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, y ∈ graph P c →
      ∃ l, ∃ s s₀ : I, c l s = y ∧ c l s₀ = x ∧ |(s : ℝ) - (s₀ : ℝ)| < ε := by
  classical
  let B : Set {y : M // h y = t} := (⋃ l, c l '' {s : I | ∀ s₀, c l s₀ = x →
    ε ≤ |(s : ℝ) - (s₀ : ℝ)|}) ∪ ((P.erase x : Finset _) : Set _)
  have hB : IsClosed B := by
    refine (isClosed_iUnion_of_finite fun l => ?_).union (Finset.finite_toSet _).isClosed
    refine ((IsClosed.isCompact ?_).image (c l).continuous).isClosed
    simp only [ofPred_forall]
    exact isClosed_iInter fun s₀ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).abs
  have hxB : x ∉ B := by
    rintro (hB' | hB')
    · obtain ⟨l, s, hs, hsx⟩ := mem_iUnion.1 hB'
      exact hε.not_ge (by simpa using hs s hsx)
    · exact Finset.notMem_erase x P (Finset.mem_coe.1 hB')
  filter_upwards [hB.isOpen_compl.mem_nhds hxB] with y hyB hyG
  obtain ⟨l, s, hs⟩ : ∃ l s, c l s = y := by
    rcases hyG with hyP | hyA
    · by_cases hyx : y = x
      · rcases hxG with hxP | hxA
        · obtain ⟨l, hl⟩ := hx hxP
          exact ⟨l, 0, hl.trans hyx.symm⟩
        · obtain ⟨l, s, hs⟩ := mem_iUnion.1 hxA
          exact ⟨l, s, hs.trans hyx.symm⟩
      · exact absurd (Or.inr (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hyx, hyP⟩))) hyB
    · obtain ⟨l, s, hs⟩ := mem_iUnion.1 hyA
      exact ⟨l, s, hs⟩
  obtain ⟨s₀, hs₀, hlt⟩ : ∃ s₀, c l s₀ = x ∧ |(s : ℝ) - (s₀ : ℝ)| < ε := by
    by_contra! hne
    exact hyB (Or.inl (mem_iUnion.2 ⟨l, s, hne, hs⟩))
  exact ⟨l, s, s₀, hs, hs₀, hlt⟩

/-- The sign of a direction along an interval. -/
def timeSign (b : Bool) : ℝ :=
  cond b 1 (-1)

theorem timeSign_ne_zero (b : Bool) : timeSign b ≠ 0 := by
  cases b <;> simp [timeSign]

/-- The direction into an interval from one of its ends. -/
theorem timeSign_eq_of_end {s : I} {b : Bool} (hs : s = 0 ∨ s = 1) (h1 : b = true → s < 1)
    (h0 : b = false → 0 < s) : b = decide (s = 0) ∧ timeSign b = 1 - 2 * (s : ℝ) := by
  rcases hs with rfl | rfl <;> cases b
  · exact absurd (h0 rfl) (lt_irrefl _)
  · exact ⟨by simp, by simp [timeSign]⟩
  · exact ⟨by simp, by norm_num [timeSign]⟩
  · exact absurd (h1 rfl) (lt_irrefl _)

/-- **Smooth arcs in a regular level form a graph** when they are disjoint off their ends and at
each vertex, which is the beginning and the end of arcs, leave it in distinct directions. -/
theorem isArcGraph_of_curves [T2Space M] [Finite ι] (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ y, h y = t → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y ≠ 0)
    (hends : ∀ l, c l 0 ∈ P ∧ c l 1 ∈ P)
    (hint : ∀ l, ∀ s : I, 0 < s → s < 1 → c l s ∉ P)
    (hinj : ∀ l l', ∀ s s' : I, 0 < s → s < 1 → c l s = c l' s' → l = l' ∧ s = s')
    (hvert : ∀ v ∈ P, ∃ l l', c l 0 = v ∧ c l' 1 = v)
    (W : ι → ℝ → M) (hW : ∀ l, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (W l))
    (hWc : ∀ l (s : I), W l s = c l s) (hv : ∀ l (s : I), curveVelocity (W l) s ≠ 0)
    (hdir : ∀ l l', ∀ s s' : I, (s = 0 ∨ s = 1) → (s' = 0 ∨ s' = 1) → c l s = c l' s' →
      ∀ r : ℝ, 0 < r → (1 - 2 * (s : ℝ)) • curveVelocity (W l) s =
        r • ((1 - 2 * (s' : ℝ)) • curveVelocity (W l') s') → l = l' ∧ s = s') :
    IsArcGraph P c := by
  classical
  refine ⟨hends, hint, hinj, fun x hx => ?_⟩
  obtain ⟨Pl, e, hxe, hex, hePl, hker⟩ := exists_levelChart hh x (hreg x x.2)
  set φ := extChartAt (𝓡 3) (x : M)
  set dF : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (x : M)
  -- the finitely many times at the point
  have hfibP : x ∈ P → ∀ p : ι × I, c p.1 p.2 = x → p.2 = 0 ∨ p.2 = 1 := by
    rintro hxP ⟨l, s⟩ hls
    by_contra hs
    push Not at hs
    exact hint l s (lt_of_le_of_ne s.2.1 (Ne.symm hs.1)) (lt_of_le_of_ne s.2.2 hs.2)
      (hls ▸ hxP)
  have hfibI : x ∉ P → ∀ p : ι × I, c p.1 p.2 = x → 0 < p.2 ∧ p.2 < 1 := by
    rintro hxP ⟨l, s⟩ hls
    refine ⟨lt_of_le_of_ne s.2.1 fun h0 => hxP ?_, lt_of_le_of_ne s.2.2 fun h1 => hxP ?_⟩
    · rw [← hls, ← h0]
      exact (hends l).1
    · rw [← hls]
      exact h1 ▸ (hends l).2
  have harcx : x ∉ P → ∃ l s, c l s = x := fun hxP => by
    obtain ⟨l, s, hs⟩ := mem_iUnion.1 (hx.resolve_left hxP)
    exact ⟨l, s, hs⟩
  have hFin : {p : ι × I | c p.1 p.2 = x}.Finite := by
    by_cases hxP : x ∈ P
    · exact ((finite_univ (α := ι)).prod (toFinite {(0 : I), 1})).subset fun p hp =>
        ⟨mem_univ _, hfibP hxP p hp⟩
    · refine Set.Subsingleton.finite fun p hp p' hp' => ?_
      obtain ⟨h0, h1⟩ := hfibI hxP p hp
      exact Prod.ext_iff.2 (hinj _ _ _ _ h0 h1 (Eq.trans hp (Eq.symm hp')))
  -- the germs
  let Γ := {p : ι × I × Bool // c p.1 p.2.1 = x ∧ (p.2.2 = true → p.2.1 < 1) ∧
    (p.2.2 = false → 0 < p.2.1)}
  have : Finite Γ := by
    have := hFin.to_subtype
    refine Finite.of_injective
      (fun p : Γ => ((⟨(p.1.1, p.1.2.1), p.2.1⟩ : {p : ι × I | c p.1 p.2 = x}), p.1.2.2))
      fun p p' hpp => ?_
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at hpp
    exact Subtype.ext (Prod.ext hpp.1.1 (Prod.ext hpp.1.2 hpp.2))
  have : Fintype Γ := Fintype.ofFinite Γ
  set k := Fintype.card Γ
  have hk : 2 ≤ k := by
    refine Nat.succ_le_of_lt (Fintype.one_lt_card_iff.2 ?_)
    by_cases hxP : x ∈ P
    · obtain ⟨l, l', hl, hl'⟩ := hvert x hxP
      refine ⟨⟨(l, 0, true), hl, fun _ => show (0 : I) < 1 from zero_lt_one, by simp⟩,
        ⟨(l', 1, false), hl', by simp, fun _ => show (0 : I) < 1 from zero_lt_one⟩, fun he => ?_⟩
      simpa using congrArg (fun p : Γ => p.1.2.2) he
    · obtain ⟨l, s, hls⟩ := harcx hxP
      obtain ⟨h0, h1⟩ := hfibI hxP (l, s) hls
      refine ⟨⟨(l, s, true), hls, fun _ => h1, by simp⟩, ⟨(l, s, false), hls, by simp, fun _ => h0⟩,
        fun he => ?_⟩
      simpa using congrArg (fun p : Γ => p.1.2.2) he
  let γ : Fin k ≃ Γ := (Fintype.equivFin Γ).symm
  choose β η hη hβ hd hβu using fun p : Γ =>
    exists_germCurve (hW p.1.1) (x : M) Pl (s₀ := (p.1.2.1 : ℝ)) (by rw [hWc, p.2.1])
      (timeSign p.1.2.2)
  have htan : ∀ p : Γ, dF (curveVelocity (W p.1.1) p.1.2.1) = 0 := fun p =>
    mfderiv_curveVelocity_eq_zero hh (hW _)
      (fun r hr => by rw [show r = ((⟨r, hr⟩ : I) : ℝ) from rfl, hWc]; exact (c _ _).2)
      p.1.2.1.2 (by rw [hWc, p.2.1])
  -- a common interval on which each germ is in the chart and passes the point only once
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p : Γ, ε ≤ η p ∧ ∀ u ∈ Icc 0 ε,
      ∃ hu : (p.1.2.1 : ℝ) + timeSign p.1.2.2 * u ∈ Icc (0 : ℝ) 1,
        c p.1.1 ⟨_, hu⟩ ∈ e.source ∧ (c p.1.1 ⟨_, hu⟩ = x → u = 0) := by
    rw [eventually_all]
    rintro ⟨⟨l, s₀, b⟩, hls, hb1, hb0⟩
    refine Filter.Eventually.and (nhdsWithin_le_nhds (ge_mem_nhds (hη _))) ?_
    have h2 : ∀ᶠ s in 𝓝 s₀, c l s ∈ e.source ∧ (c l s = x → s = s₀) := by
      refine Filter.Eventually.and ((c l).continuous.continuousAt.preimage_mem_nhds
        (e.open_source.mem_nhds (show c l s₀ ∈ e.source from hls.symm ▸ hxe))) ?_
      filter_upwards [((hFin.image Prod.snd).subset
        (show Prod.snd '' ({p : ι × I | c p.1 p.2 = x ∧ p.1 = l ∧ p.2 ≠ s₀}) ⊆ _ from
          image_mono fun p hp => hp.1)).isClosed.isOpen_compl.mem_nhds
        (show s₀ ∈ _ from fun ⟨p, hp, hp2⟩ => hp.2.2 hp2)] with s hs hsx
      by_contra hne
      exact hs ⟨(l, s), ⟨hsx, rfl, hne⟩, rfl⟩
    rw [nhds_subtype_eq_comap, eventually_comap] at h2
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h2
    have hlim : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < δ ∧
        ∀ u ∈ Icc 0 ε, (s₀ : ℝ) + timeSign b * u ∈ Icc (0 : ℝ) 1 := by
      refine Filter.Eventually.and (nhdsWithin_le_nhds (gt_mem_nhds hδ)) ?_
      cases b
      · filter_upwards [nhdsWithin_le_nhds (ge_mem_nhds (show (0 : ℝ) < s₀ from hb0 rfl))]
          with ε hε u hu
        simp only [timeSign, cond_false]
        exact ⟨by linarith [hu.2], by linarith [hu.1, s₀.2.2]⟩
      · filter_upwards [nhdsWithin_le_nhds (ge_mem_nhds
          (show (0 : ℝ) < 1 - s₀ by linarith [show (s₀ : ℝ) < 1 from hb1 rfl]))] with ε hε u hu
        simp only [timeSign, cond_true]
        exact ⟨by linarith [hu.1, s₀.2.1], by linarith [hu.2]⟩
    filter_upwards [hlim] with ε hε u hu
    refine ⟨hε.2 u hu, ?_⟩
    obtain ⟨h1, h2⟩ := hball (show dist ((s₀ : ℝ) + timeSign b * u) s₀ < δ by
      rw [Real.dist_eq, add_sub_cancel_left, abs_mul,
        show |timeSign b| = 1 by cases b <;> simp [timeSign], one_mul, abs_of_nonneg hu.1]
      linarith [hu.2, hε.1]) ⟨_, hε.2 u hu⟩ rfl
    refine ⟨h1, fun hxc => ?_⟩
    have h3 : timeSign b * u = 0 := by simpa using congrArg Subtype.val (h2 hxc)
    exact (mul_eq_zero.1 h3).resolve_left (timeSign_ne_zero b)
  obtain ⟨ε, hεp, hε : 0 < ε⟩ := (hev.and self_mem_nhdsWithin).exists
  choose hI hsrc hone using fun p => (hεp p).2
  have hβc : ∀ (p : Γ) u, ∀ hu : u ∈ Icc 0 ε, β p u = e (c p.1.1 ⟨_, hI p u hu⟩) := fun p u hu => by
    rw [(hePl _ (hsrc p u hu)).2, ← hWc,
      hβu p u (by rw [abs_of_nonneg hu.1]; exact hu.2.trans (hεp p).1)]
  -- the graph in the chart
  set G : Set ℂ := {u | u ∈ e.target ∧ e.symm u ∈ graph P c}
  have ht0 : (0 : ℂ) ∈ e.target := hex ▸ e.map_source hxe
  have hs0 : e.symm 0 = x := by rw [← hex, e.left_inv hxe]
  have hG : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ G ↔ ∃ i, ∃ u ∈ Icc 0 ε, β (γ i) u = z := by
    have hnear := eventually_mem_graph (fun hxP => (hvert x hxP).imp fun l h => h.choose_spec.1)
      hx hε
    have hsymm : Tendsto e.symm (𝓝 0) (𝓝 x) := by
      have h := (e.symm.continuousAt ht0).tendsto
      rwa [hs0] at h
    filter_upwards [e.open_target.mem_nhds ht0, hsymm.eventually hnear] with z hz hzB
    constructor
    · rintro ⟨-, hzG⟩
      obtain ⟨l, s, s₀, hs, hs₀, hclose⟩ := hzB hzG
      obtain ⟨b, hb1, hb0, hbu⟩ : ∃ b : Bool, (b = true → s₀ < 1) ∧ (b = false → 0 < s₀) ∧
          (s₀ : ℝ) + timeSign b * |(s : ℝ) - (s₀ : ℝ)| = s := by
        rcases lt_trichotomy (s : ℝ) (s₀ : ℝ) with hlt | heq | hgt
        · exact ⟨false, by simp, fun _ => show (0 : ℝ) < s₀ from s.2.1.trans_lt hlt, by
            rw [abs_of_neg (sub_neg.2 hlt)]; simp [timeSign]⟩
        · rcases eq_or_ne s₀ 1 with rfl | hne
          · exact ⟨false, by simp, fun _ => show (0 : I) < 1 from zero_lt_one, by simp [heq]⟩
          · exact ⟨true, fun _ => lt_of_le_of_ne s₀.2.2 hne, by simp, by simp [heq]⟩
        · exact ⟨true, fun _ => show (s₀ : ℝ) < 1 from hgt.trans_le s.2.2, by simp, by
            rw [abs_of_pos (sub_pos.2 hgt)]; simp [timeSign]⟩
      set p : Γ := ⟨(l, s₀, b), hs₀, hb1, hb0⟩
      refine ⟨γ.symm p, _, ⟨abs_nonneg ((s : ℝ) - (s₀ : ℝ)), hclose.le⟩, ?_⟩
      rw [Equiv.apply_symm_apply, hβc p _ ⟨abs_nonneg _, hclose.le⟩,
        show (⟨_, hI p _ ⟨abs_nonneg _, hclose.le⟩⟩ : I) = s from Subtype.ext hbu,
        show c p.1.1 s = e.symm z from hs, e.right_inv hz]
    · rintro ⟨i, u, hu, rfl⟩
      refine ⟨hz, ?_⟩
      rw [hβc (γ i) u hu, e.left_inv (hsrc (γ i) u hu)]
      exact Or.inr (mem_iUnion.2 ⟨_, mem_range_self _⟩)
  -- the fan
  set U : Set ℂ := e.target ∩ e.symm ⁻¹' ((P.erase x : Finset _) : Set _)ᶜ
  have hU : U ∈ 𝓝 (0 : ℂ) := by
    refine inter_mem (e.open_target.mem_nhds ht0) ((e.symm.continuousAt ht0).preimage_mem_nhds ?_)
    rw [hs0]
    exact (Finset.finite_toSet _).isClosed.isOpen_compl.mem_nhds
      fun hmem => Finset.notMem_erase x P (Finset.mem_coe.1 hmem)
  have hinjPl : ∀ v w : EuclideanSpace ℝ (Fin 3), dF v = 0 → dF w = 0 → Pl v = Pl w → v = w :=
    fun v w h1 h2 h3 => sub_eq_zero.1 (hker _
      (show dF (v - w) = 0 by rw [map_sub, h1, h2, sub_zero])
      (by rw [map_sub, h3, sub_self]))
  have hne : ∀ i, deriv (β (γ i)) 0 ≠ 0 := fun i => by
    rw [(hd (γ i)).deriv, smul_ne_zero_iff]
    exact ⟨timeSign_ne_zero _, fun h0 =>
      hv _ _ (hinjPl _ 0 (htan (γ i)) (map_zero _) (h0.trans (map_zero _).symm))⟩
  have hdist : ∀ p p' : Γ, ∀ r : ℝ, 0 < r → deriv (β p) 0 = r • deriv (β p') 0 → p = p' := by
    intro p p' r hr he
    rw [(hd p).deriv, (hd p').deriv, ← map_smul, ← map_smul, ← map_smul] at he
    have hvec := hinjPl _ _ (by rw [map_smul, htan p, smul_zero])
      (by rw [map_smul, map_smul, htan p', smul_zero, smul_zero]) he
    obtain ⟨⟨l, s, b⟩, hls, hb1, hb0⟩ := p
    obtain ⟨⟨l', s', b'⟩, hls', hb1', hb0'⟩ := p'
    simp only at hvec
    by_cases hxP : x ∈ P
    · obtain ⟨ea, ea'⟩ := timeSign_eq_of_end (hfibP hxP (l, s) hls) hb1 hb0
      obtain ⟨eb, eb'⟩ := timeSign_eq_of_end (hfibP hxP (l', s') hls') hb1' hb0'
      rw [ea', eb'] at hvec
      obtain ⟨rfl, rfl⟩ := hdir l l' s s' (hfibP hxP (l, s) hls) (hfibP hxP (l', s') hls')
        (hls.trans hls'.symm) r hr hvec
      exact Subtype.ext (Prod.ext rfl (Prod.ext rfl (ea.trans eb.symm)))
    · obtain ⟨h0, h1⟩ := hfibI hxP (l, s) hls
      obtain ⟨rfl, rfl⟩ := hinj l l' s s' h0 h1 (hls.trans hls'.symm)
      have h2 : (timeSign b - r * timeSign b') • curveVelocity (W l) s = 0 := by
        rw [sub_smul, mul_smul, hvec, sub_self]
      have h3 := (smul_eq_zero.1 h2).resolve_right (hv l s)
      refine Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))
      cases b <;> cases b' <;> first
        | rfl
        | (simp only [timeSign, cond_true, cond_false] at h3; linarith)
  have hβne : ∀ i, ∀ u ∈ Ioc 0 ε, β (γ i) u ≠ 0 := fun i u hu h0 => by
    refine hu.1.ne' (hone (γ i) u (Ioc_subset_Icc_self hu) ?_)
    have h1 := hβc (γ i) u (Ioc_subset_Icc_self hu)
    rw [h0, ← hex] at h1
    exact (e.injOn hxe (hsrc _ u (Ioc_subset_Icc_self hu)) h1).symm
  obtain ⟨eC, heC, heC0, heCU, heCG⟩ := exists_fan_of_curves hk (G := G) hε (fun i => β (γ i))
    (fun i => hβ _) (fun i => by
      rw [hβu (γ i) 0 (by simpa using (hη _).le), mul_zero, add_zero, hWc, (γ i).2.1, sub_self,
        map_zero])
    hne (fun i i' r hr he => γ.injective (hdist _ _ r hr he)) hβne hG hU
  have hr : ∀ z, eC z ∈ e.target ∧ (e.symm (eC z) ∈ P → e.symm (eC z) = x) := fun z =>
    ⟨(heCU (mem_range_self z)).1, fun hp => by_contra fun hne =>
      (heCU (mem_range_self z)).2 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, hp⟩))⟩
  refine ⟨fun z => e.symm (eC z), k, ⟨?_, hk, fun z => ?_⟩, ?_, fun hxP => ?_, fun z hz => ?_⟩
  · have hres : IsOpenEmbedding fun z => (⟨eC z, (hr z).1⟩ : e.target) :=
      IsOpenEmbedding.of_isEmbedding_isOpenMap (heC.isEmbedding.codRestrict _ _)
        (heC.isOpenMap.codRestrict _)
    exact e.symm.isOpenEmbedding_restrict.comp hres
  · rw [← heCG z]
    exact ⟨fun hz => ⟨(hr z).1, hz⟩, fun hz => hz.2⟩
  · show e.symm (eC 0) = x
    rw [heC0, hs0]
  · obtain ⟨l, s, hls⟩ := harcx hxP
    obtain ⟨h0, h1⟩ := hfibI hxP (l, s) hls
    let p₁ : Γ := ⟨(l, s, true), hls, fun _ => h1, by simp⟩
    let p₂ : Γ := ⟨(l, s, false), hls, by simp, fun _ => h0⟩
    rw [show k = Fintype.card Γ from rfl, Fintype.card_eq_nat_card, Nat.card_eq_two_iff]
    refine ⟨p₁, p₂, fun he => by simpa [p₁, p₂] using congrArg (fun p : Γ => p.1.2.2) he,
      eq_univ_of_forall ?_⟩
    rintro ⟨⟨l', s', b⟩, hls', hp⟩
    obtain ⟨rfl, rfl⟩ := hinj l l' s s' h0 h1 (hls.trans hls'.symm)
    cases b
    · exact Or.inr rfl
    · exact Or.inl rfl
  · have h := congrArg e ((hr z).2 hz)
    rw [e.right_inv (hr z).1, hex] at h
    exact heC.injective (h.trans heC0.symm)

end Manifold3.SeifertIsotopy

end
