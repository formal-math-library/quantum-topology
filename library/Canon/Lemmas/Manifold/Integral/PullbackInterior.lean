/-
The integral under a map which is a bijection of interiors.
-/
import Canon.Lemmas.Manifold.BoundaryTangentFlow
import Canon.Lemmas.Manifold.DifferentialForm.Leibniz
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.Integral.Basic
import Canon.Lemmas.Manifold.Integral.Continuity
import Canon.Lemmas.Manifold.Integral.SupportParametrization
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Manifold.Integral
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The integral under a gluing map

Let `π` be a smooth surjection of compact manifolds with boundary of the same dimension which is
injective on the interior, preserves the orientations there and sends no interior point to the
image of the boundary, such as the gluing map of a manifold cut along a hypersurface.  The image
of the boundary is a null set, so the integral of a form is that of its pull-back.

## Main results

* `Manifold.measure_image_boundary`: in a chart the image of the boundary is a null set.
* `Manifold.integral_pullback_of_injOn_interior`: the change of variables.
-/

open scoped Manifold ContDiff Topology
open Module MeasureTheory Set Function Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace n) M']
  [IsManifold (𝓡∂ n) ∞ M'] [CompactSpace M']

/-- The wall of the half-space is a null set. -/
theorem addHaar_wall (μ : Measure (EuclideanSpace ℝ (Fin n))) [μ.IsAddHaarMeasure] :
    μ {z : EuclideanSpace ℝ (Fin n) | z 0 = 0} = 0 := by
  refine Measure.addHaar_submodule μ (LinearMap.ker
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).toLinearMap) fun h => ?_
  have h1 : EuclideanSpace.single (0 : Fin n) (1 : ℝ) ∈ LinearMap.ker
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).toLinearMap := h ▸ Submodule.mem_top
  simp at h1

/-- In a chart, the image of the boundary of a compact manifold by a smooth map of manifolds of
the same dimension is a null set. -/
theorem measure_image_boundary {π : M' → M} (hπ : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ π)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [μ.IsAddHaarMeasure] (c : M) :
    μ {y | y ∈ (extChartAt (𝓡∂ n) c).target ∧
      (extChartAt (𝓡∂ n) c).symm y ∈ π '' (𝓡∂ n).boundary M'} = 0 := by
  obtain ⟨s, -, hs⟩ := (isCompact_univ (X := M')).elim_nhds_subcover
    (fun a => (extChartAt (𝓡∂ n) a).source) fun a _ => extChartAt_source_mem_nhds a
  set φ := extChartAt (𝓡∂ n) c
  let Z : M' → Set (EuclideanSpace ℝ (Fin n)) := fun a =>
    {w | w ∈ (extChartAt (𝓡∂ n) a).target ∧ w 0 = 0 ∧
      π ((extChartAt (𝓡∂ n) a).symm w) ∈ φ.source}
  refine measure_mono_null (t := ⋃ a ∈ s, (φ ∘ π ∘ (extChartAt (𝓡∂ n) a).symm) '' Z a)
    (fun y hy => ?_) ((measure_biUnion_null_iff s.countable_toSet).2 fun a _ => ?_)
  · obtain ⟨x, hx, hxy⟩ := hy.2
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hs (mem_univ x))
    refine mem_iUnion₂.2 ⟨a, ha, extChartAt (𝓡∂ n) a x,
      ⟨(extChartAt (𝓡∂ n) a).map_source hxa,
        (isBoundaryPoint_iff_extChartAt_apply_zero hxa).1 hx, ?_⟩, ?_⟩
    · rw [(extChartAt (𝓡∂ n) a).left_inv hxa, hxy]
      exact φ.map_target hy.1
    · show φ (π ((extChartAt (𝓡∂ n) a).symm (extChartAt (𝓡∂ n) a x))) = y
      rw [(extChartAt (𝓡∂ n) a).left_inv hxa, hxy, φ.right_inv hy.1]
  · refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ ?_
      (measure_mono_null (fun w hw => hw.2.1) (addHaar_wall μ))
    have h : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
        (φ ∘ π ∘ (extChartAt (𝓡∂ n) a).symm) (Z a) :=
      (contMDiffOn_extChartAt (x := c)).comp
        ((hπ.comp_contMDiffOn (contMDiffOn_extChartAt_symm a)).mono fun w hw => hw.1)
        fun w hw => by rw [← extChartAt_source (𝓡∂ n)]; exact hw.2.2
    exact (contMDiffOn_iff_contDiffOn.1 h).differentiableOn (by simp)

variable [T2Space M] [CompactSpace M] [T2Space M']

/-- The change of variables for a form which vanishes outside the domain of a chart. -/
theorem integral_pullback_of_injOn_interior_aux {π : M' → M}
    (hπ : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ π) (hsurj : Surjective π)
    (hinj : InjOn π ((𝓡∂ n).interior M'))
    (hdisj : ∀ x ∈ (𝓡∂ n).interior M', π x ∉ π '' (𝓡∂ n).boundary M')
    (hbd : (𝓡∂ n).boundary M ⊆ π '' (𝓡∂ n).boundary M')
    {o' : Orientation (𝓡∂ n) M'} {o : Orientation (𝓡∂ n) M}
    (hpres : ∀ x ∈ (𝓡∂ n).interior M', o'.PreservesAt o π x) {k : ℕ}
    {α : (y : M) → TangentSpace (𝓡∂ n) y [⋀^Fin k]→L[ℝ] ℝ} (hα : IsSmoothForm (𝓡∂ n) α)
    (hk : k = finrank ℝ (EuclideanSpace ℝ (Fin n))) {c : M}
    (hsupp : ∀ y, α y ≠ 0 → y ∈ (extChartAt (𝓡∂ n) c).source) :
    integral (𝓡∂ n) o' (pullback (𝓡∂ n) (𝓡∂ n) π α) = integral (𝓡∂ n) o α := by
  set b := finBasis ℝ (EuclideanSpace ℝ (Fin n))
  set φ := extChartAt (𝓡∂ n) c
  set K := π '' (𝓡∂ n).boundary M'
  have hK : IsClosed K :=
    ((ModelWithCorners.isClosed_boundary (I := 𝓡∂ n) (M := M') (n := ∞)
      (by simp)).isCompact.image hπ.continuous).isClosed
  set U := φ.target ∩ φ.symm ⁻¹' Kᶜ
  obtain ⟨A, hA, hAeq⟩ := (_root_.continuousOn_iff'.1
    (continuousOn_extChartAt_symm (I := 𝓡∂ n) c)) Kᶜ hK.isOpen_compl
  have hUm : MeasurableSet U := by
    rw [show U = A ∩ φ.target from (inter_comm _ _).trans hAeq]
    exact hA.measurableSet.inter (measurableSet_extChartAt_target (𝓡∂ n) c)
  -- the points of `U` are interior
  have hUd : ∀ z ∈ U,
      MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ n) φ.symm z := fun z hz => by
    have hb : ¬ (𝓡∂ n).IsBoundaryPoint (φ.symm z) := fun h => hz.2 (hbd h)
    rw [isBoundaryPoint_iff_extChartAt_apply_zero (φ.map_target hz.1), φ.right_inv hz.1] at hb
    have hzr : z ∈ range (𝓡∂ n) := extChartAt_target_subset_range c hz.1
    have hpos : 0 < z 0 := by
      rw [range_modelWithCornersEuclideanHalfSpace] at hzr
      exact lt_of_le_of_ne hzr (Ne.symm hb)
    have hnhds : range (𝓡∂ n) ∈ 𝓝 z := by
      rw [← mem_interior_iff_mem_nhds, interior_range_modelWithCornersEuclideanHalfSpace]
      exact hpos
    exact (mdifferentiableWithinAt_extChartAt_symm (I := 𝓡∂ n) hz.1).mdifferentiableAt hnhds
  choose sec hsec using hsurj
  set σ : EuclideanSpace ℝ (Fin n) → M' := fun z => sec (φ.symm z)
  have hint : ∀ y ∉ K, ∀ x, π x = y → x ∈ (𝓡∂ n).interior M' := fun y hy x hx =>
    ((𝓡∂ n).isInteriorPoint_iff_not_isBoundaryPoint x).2 fun h => hy ⟨x, h, hx⟩
  have hσint : ∀ z ∈ U, σ z ∈ (𝓡∂ n).interior M' := fun z hz => hint _ hz.2 _ (hsec _)
  have hσ : ∀ z ∈ U, MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ n) σ z ∧
      π ∘ σ =ᶠ[𝓝 z] φ.symm := fun z hz => by
    refine ⟨?_, Eventually.of_forall fun z' => hsec _⟩
    have hl := isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp) (hσint z hz)
      (Eventually.of_forall fun y => hπ y) (by
        obtain ⟨L, hL, -⟩ := hpres _ (hσint z hz)
        have hfun : (⇑(mfderiv (𝓡∂ n) (𝓡∂ n) π (σ z))) = ⇑L := funext fun v => (hL v).symm
        rw [hfun]
        exact L.bijective)
    have hzs : φ.symm z ∈ hl.localInverse.source :=
      (congrArg (· ∈ hl.localInverse.source) (hsec (φ.symm z))).mp hl.localInverse_mem_source
    have hev : σ =ᶠ[𝓝 z] hl.localInverse ∘ φ.symm := by
      filter_upwards [(hUd z hz).continuousAt.preimage_mem_nhds
        ((hl.localInverse.open_source.inter hK.isOpen_compl).mem_nhds ⟨hzs, hz.2⟩)] with z' hz'
      exact hinj (hint _ hz'.2 _ (hsec _))
        (hint _ hz'.2 _ (hl.localInverse_right_inv hz'.1))
        ((hsec _).trans (hl.localInverse_right_inv hz'.1).symm)
    refine (MDifferentiableAt.congr_of_eventuallyEq ?_ hev)
    exact ((hl.localInverse_contMDiffOn.contMDiffAt
      (hl.localInverse.open_source.mem_nhds hzs)).mdifferentiableAt (by simp)).comp z (hUd z hz)
  have hσinj : InjOn σ U := fun z hz z' hz' h => by
    have h1 : φ.symm z = φ.symm z' := by rw [← hsec (φ.symm z), ← hsec (φ.symm z')]; exact congrArg π h
    exact φ.symm.injOn hz.1 hz'.1 h1
  rw [integral_eq_setIntegral_of_null (𝓡∂ n) o' (α := pullback (𝓡∂ n) (𝓡∂ n) π α)
      ((hα.pullback hπ).continuousInCharts _) hk b hUm (fun z hz => (hσ z hz).1) hσinj ?_,
    integral_eq_setIntegral_of_null (𝓡∂ n) o (hα.continuousInCharts _) hk b hUm hUd
      (fun z hz z' hz' h => φ.symm.injOn hz.1 hz'.1 h) ?_]
  · refine setIntegral_congr_fun hUm fun z hz => ?_
    obtain ⟨hσd, heq⟩ := hσ z hz
    obtain ⟨L, hL, hLo⟩ := hpres _ (hσint z hz)
    set D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ n) φ.symm z
    set D' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ n) σ z
    have hcomp : ∀ v, L (D' v) = D v := fun v => by
      refine (hL _).trans ?_
      have h1 := mfderiv_comp z ((hπ _).mdifferentiableAt (by simp)) hσd
      rw [heq.mfderiv_eq] at h1
      exact (congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => T v)
        h1).symm
    let Φ : M → (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))) → EuclideanSpace ℝ (Fin n)) → ℝ :=
      fun y w => frameSign (o.toFun y) (show Fin _ → TangentSpace (𝓡∂ n) y from w) •
        α y (fun i => w (Fin.cast hk i))
    show frameSign (o'.toFun (σ z)) (fun i => D' (b i)) •
        pullback (𝓡∂ n) (𝓡∂ n) π α (σ z) (fun i => D' (b (Fin.cast hk i))) =
      Φ (φ.symm z) (fun i => D (b i))
    rw [← heq.self_of_nhds, ← funext fun i => hcomp (b i)]
    refine congrArg₂ (· • ·) ?_ ?_
    · refine (frameSign_map L (o'.toFun (σ z)) fun i => D' (b i)).symm.trans ?_
      refine congrArg₂ frameSign ?_ rfl
      have key : ∀ {m : ℕ} (hm : m = m)
          (e : _root_.Orientation ℝ (TangentSpace (𝓡∂ n) (π (σ z))) (Fin m)),
          _root_.Orientation.reindex ℝ _ (finCongr hm) e = e := fun hm e => by simp
      exact (key _ _).symm.trans hLo
    · exact (pullback_apply (I := 𝓡∂ n) (I' := 𝓡∂ n) π α (σ z) _).trans
        (congrArg (α (π (σ z))) (funext fun i => (hL _).symm))
  · refine fun x => measure_mono_null (fun y hy => ?_) (measure_image_boundary hπ b.addHaar x)
    refine ⟨hy.1, ?_⟩
    by_contra hyK
    refine hy.2.2 ⟨φ ((extChartAt (𝓡∂ n) x).symm y), ⟨φ.map_source (hsupp _ hy.2.1), ?_⟩, ?_⟩
    · rw [mem_preimage, φ.left_inv (hsupp _ hy.2.1)]
      exact hyK
    · exact φ.left_inv (hsupp _ hy.2.1)
  · refine fun x => measure_mono_null (fun y hy => ?_) (addHaar_wall b.addHaar)
    set x' := (extChartAt (𝓡∂ n) x).symm y
    by_contra hy0
    have hx' : x' ∈ (𝓡∂ n).interior M' :=
      ((𝓡∂ n).isInteriorPoint_iff_not_isBoundaryPoint x').2 fun hb => hy0 (by
        rw [isBoundaryPoint_iff_extChartAt_apply_zero ((extChartAt (𝓡∂ n) x).map_target hy.1),
          (extChartAt (𝓡∂ n) x).right_inv hy.1] at hb
        exact hb)
    have hne : α (π x') ≠ 0 := fun h0 => hy.2.1 <| by
      ext v
      rw [pullback_apply, h0]
      rfl
    have hs := hsupp _ hne
    refine hy.2.2 ⟨φ (π x'), ⟨φ.map_source hs, ?_⟩, ?_⟩
    · rw [mem_preimage, φ.left_inv hs]
      exact hdisj x' hx'
    · show sec (φ.symm (φ (π x'))) = x'
      rw [φ.left_inv hs]
      exact hinj (hint _ (hdisj x' hx') _ (hsec _)) hx' (hsec _)

/-- **Change of variables under a gluing map.**  For a smooth surjection which is injective and
orientation preserving on the interior and under which the interior avoids the image of the
boundary, the integral of a smooth form is the integral of its pull-back. -/
theorem integral_pullback_of_injOn_interior {π : M' → M}
    (hπ : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ π) (hsurj : Surjective π)
    (hinj : InjOn π ((𝓡∂ n).interior M'))
    (hdisj : ∀ x ∈ (𝓡∂ n).interior M', π x ∉ π '' (𝓡∂ n).boundary M')
    (hbd : (𝓡∂ n).boundary M ⊆ π '' (𝓡∂ n).boundary M')
    {o' : Orientation (𝓡∂ n) M'} {o : Orientation (𝓡∂ n) M}
    (hpres : ∀ x ∈ (𝓡∂ n).interior M', o'.PreservesAt o π x) {k : ℕ}
    {α : (y : M) → TangentSpace (𝓡∂ n) y [⋀^Fin k]→L[ℝ] ℝ} (hα : IsSmoothForm (𝓡∂ n) α) :
    integral (𝓡∂ n) o' (pullback (𝓡∂ n) (𝓡∂ n) π α) = integral (𝓡∂ n) o α := by
  classical
  by_cases hk : k = finrank ℝ (EuclideanSpace ℝ (Fin n))
  swap
  · rw [integral, integral, dif_neg hk, dif_neg hk]
  set ρ := (chartPartition (𝓡∂ n) M).1.toPartitionOfUnity
  have hsub : ρ.IsSubordinate fun c => (extChartAt (𝓡∂ n) c).source :=
    chartPartition_isSubordinate (𝓡∂ n)
  have hfin : {c | (support (ρ c)).Nonempty}.Finite := ρ.locallyFinite.finite_nonempty_of_compact
  set S := hfin.toFinset
  have hsum : ∀ y, ∑ c ∈ S, ρ c y = 1 := fun y => by
    rw [← ρ.sum_eq_one (mem_univ y)]
    exact (finsum_eq_sum_of_support_subset _ fun c hc => hfin.mem_toFinset.2 ⟨y, hc⟩).symm
  let part : M → (y : M) → TangentSpace (𝓡∂ n) y [⋀^Fin k]→L[ℝ] ℝ := fun c y => ρ c y • α y
  have hρs : ∀ c, ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ fun y => ρ c y := fun c =>
    ((chartPartition (𝓡∂ n) M).1 c).contMDiff
  have hpart : ∀ c, IsSmoothForm (𝓡∂ n) (part c) := fun c => by
    have h := IsSmoothForm.clm_comp (L := fun y => ρ c y • ContinuousLinearMap.id ℝ ℝ)
      ((contDiff_id.smul contDiff_const : ContDiff ℝ ∞ fun r : ℝ =>
        r • ContinuousLinearMap.id ℝ ℝ).contMDiff.comp (hρs c)) hα
    convert h using 1
    funext y
    ext v
    rfl
  -- sum of the parts
  have hgen : ∀ T : Finset M, IsSmoothForm (𝓡∂ n) (∑ c ∈ T, part c) ∧
      integral (𝓡∂ n) o' (pullback (𝓡∂ n) (𝓡∂ n) π (∑ c ∈ T, part c)) =
        integral (𝓡∂ n) o (∑ c ∈ T, part c) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, pullback_zero]
      refine ⟨isSmoothForm_zero, ?_⟩
      have h' := integral_add_of_continuousInCharts (𝓡∂ n) o'
        (isSmoothForm_zero (I := 𝓡∂ n) (M := M') (k := k) (V := ℝ)).continuousInCharts
        (isSmoothForm_zero (I := 𝓡∂ n) (M := M') (k := k) (V := ℝ)).continuousInCharts hk
      have h := integral_add_of_continuousInCharts (𝓡∂ n) o
        (isSmoothForm_zero (I := 𝓡∂ n) (M := M) (k := k) (V := ℝ)).continuousInCharts
        (isSmoothForm_zero (I := 𝓡∂ n) (M := M) (k := k) (V := ℝ)).continuousInCharts hk
      simp only [Pi.zero_apply, add_zero] at h h'
      exact (left_eq_add.1 h').trans (left_eq_add.1 h).symm
    | insert a T ha ih =>
      rw [Finset.sum_insert ha]
      refine ⟨(hpart a).add ih.1, ?_⟩
      rw [pullback_add]
      refine (integral_add_of_continuousInCharts (𝓡∂ n) o' ((hpart a).pullback hπ
        |>.continuousInCharts _) ((ih.1.pullback hπ).continuousInCharts _) hk).trans ?_
      refine Eq.trans ?_ (integral_add_of_continuousInCharts (𝓡∂ n) o
        ((hpart a).continuousInCharts _) (ih.1.continuousInCharts _) hk).symm
      rw [ih.2, integral_pullback_of_injOn_interior_aux hπ hsurj hinj hdisj hbd hpres (hpart a) hk
        (c := a) fun y hy => hsub a (subset_tsupport _ (show ρ a y ≠ 0 from fun h0 => hy (by
          show ρ a y • α y = 0
          rw [h0, zero_smul])))]
  have hall : ∑ c ∈ S, part c = α := by
    funext y
    rw [Finset.sum_apply]
    show ∑ c ∈ S, ρ c y • α y = α y
    rw [← Finset.sum_smul, hsum, one_smul]
  have h := (hgen S).2
  rwa [hall] at h

end Manifold
