import Canon.Other.Proofs.Lemmas.Manifold.RisesAlong
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Fields along which a function rises

Where a continuous function rises along some vector at each point of a compact set, it rises along
a smooth field of compact support, which may be taken tangent to the zero level of a given smooth
function wherever the vectors at that level are. Conversely a function rising along a field near a
compact set has smooth functions near it with positive derivative along the field.

## Main results

* `exists_field_risesAlong`: the field;
* `exists_contMDiffOn_near_risesAlong`: smooth functions increasing along it.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {g H : M → ℝ}

/-- The differential of a map into a normed space in the coordinates of any chart around the
point. -/
theorem mfderiv_eq_fderiv_chart {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M → V}
    {x y : M} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x).source)
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) f y) (w : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) f y w = fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) x).symm)
      (extChartAt 𝓘(ℝ, E) x y) (tangentCoordChange 𝓘(ℝ, E) y x y w) := by
  set φ := (extChartAt 𝓘(ℝ, E) x)
  set ψ := (extChartAt 𝓘(ℝ, E) y)
  have hyy : y ∈ ψ.source := mem_extChartAt_source y
  have hdψ : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) f y = fderiv ℝ (f ∘ ψ.symm) (ψ y) := by
    rw [hf.mfderiv, ModelWithCorners.range_eq_univ, fderivWithin_univ]
    rfl
  have h1 : HasFDerivAt (φ ∘ ψ.symm) ((tangentCoordChange 𝓘(ℝ, E) y x) y) (ψ y) :=
    (hasStrictFDerivAt_chart_change hyy hy).hasFDerivAt
  have hsymm : ψ.symm (ψ y) = y := ψ.left_inv hyy
  have hfd : DifferentiableAt ℝ (f ∘ φ.symm) ((φ ∘ ψ.symm) (ψ y)) := by
    rw [Function.comp_apply, hsymm, ← mdifferentiableAt_iff_differentiableAt]
    refine MDifferentiableAt.comp (φ y) ?_ (((contMDiffOn_extChartAt_symm x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds (φ.map_source hy))).mdifferentiableAt
        (by simp : (∞ : WithTop ℕ∞) ≠ 0))
    rwa [φ.left_inv hy]
  have h2 := hfd.hasFDerivAt.comp (ψ y) h1
  have heq : (f ∘ ψ.symm) =ᶠ[𝓝 (ψ y)] (f ∘ φ.symm) ∘ (φ ∘ ψ.symm) := by
    have : ∀ᶠ p in 𝓝 (ψ y), ψ.symm p ∈ φ.source :=
      (continuousAt_extChartAt_symm'' (ψ.map_source hyy)).preimage_mem_nhds
        ((isOpen_extChartAt_source x).mem_nhds (by rwa [hsymm]))
    filter_upwards [this] with p hp
    simp only [Function.comp_apply, φ.left_inv hp]
  rw [hdψ, (h2.congr_of_eventuallyEq heq).fderiv, Function.comp_apply, hsymm]
  rfl

/-- The coordinates of a smooth field in a chart are continuous on the chart. -/
theorem continuousOn_coord_field {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {x : M}
    (hX : CMDiff ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle 𝓘(ℝ, E) M))) :
    ContinuousOn (fun y => tangentCoordChange 𝓘(ℝ, E) y x y (X y))
      (extChartAt 𝓘(ℝ, E) x).source := by
  have h := (Bundle.Trivialization.contMDiffOn_section_baseSet_iff
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x)).1 hX.contMDiffOn
  refine h.continuousOn.mono ?_
  simp

/-- The derivative of a smooth function along a smooth field is continuous. -/
theorem continuousOn_mfderiv_field {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hX : CMDiff ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle 𝓘(ℝ, E) M))) {f : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f U) :
    ContinuousOn (fun y => (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f y (X y) : ℝ)) U := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  set φ := (extChartAt 𝓘(ℝ, E) x)
  have hxs : x ∈ φ.source := mem_extChartAt_source x
  have hcd : ContDiffAt ℝ ∞ (f ∘ φ.symm) (φ x) := by
    rw [← contMDiffAt_iff_contDiffAt]
    refine ContMDiffAt.comp (φ x) ?_ ((contMDiffOn_extChartAt_symm x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds (φ.map_source hxs)))
    rw [φ.left_inv hxs]
    exact hf.contMDiffAt (hU.mem_nhds hx)
  have hc : ContinuousAt (fun y =>
      fderiv ℝ (f ∘ φ.symm) (φ y) (tangentCoordChange 𝓘(ℝ, E) y x y (X y))) x :=
    ContinuousAt.clm_apply
      ((hcd.continuousAt_fderiv (by simp)).comp (continuousAt_extChartAt x))
      ((continuousOn_coord_field hX).continuousAt ((isOpen_extChartAt_source x).mem_nhds hxs))
  refine hc.congr ?_
  filter_upwards [hU.mem_nhds hx, (isOpen_extChartAt_source (I := 𝓘(ℝ, E)) x).mem_nhds hxs]
    with y hy hys
  exact (mfderiv_eq_fderiv_chart hys
    ((hf.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)) (X y)).symm

/-- Around a point where a function rises along some vector there is a smooth field along which it
rises, tangent to the levels of a smooth function if the vector is and the point is on level zero;
otherwise the neighbourhood avoids that level. -/
theorem exists_local_field_risesAlong {O : Set M} (hO : IsOpen O)
    (hH : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ H O) {x : M} (hx : x ∈ O)
    (hreg : H x = 0 → ∃ w : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H x w ≠ (0 : ℝ))
    {v : E} (hv : RisesAlong g x v)
    (hvH : H x = 0 → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H x v = (0 : ℝ)) :
    ∃ (U : Set M) (X : (y : M) → TangentSpace 𝓘(ℝ, E) y), IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧
      CMDiff[U] ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle 𝓘(ℝ, E) M)) ∧
      (∀ y ∈ U, RisesAlong (E := E) g y (X y)) ∧
      (H x = 0 → ∀ y ∈ U, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H y (X y) = (0 : ℝ)) ∧
      (H x ≠ 0 → ∀ y ∈ U, H y ≠ 0) := by
  set φ := (extChartAt 𝓘(ℝ, E) x)
  have hxs : x ∈ φ.source := mem_extChartAt_source x
  set T := φ.target ∩ φ.symm ⁻¹' O
  have hT : IsOpen T :=
    (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) hO
  have hpT : φ x ∈ T := ⟨φ.map_source hxs, by rwa [mem_preimage, φ.left_inv hxs]⟩
  set h := H ∘ φ.symm
  have hh : ContDiffOn ℝ ∞ h T :=
    ((hH.comp ((contMDiffOn_extChartAt_symm x).mono inter_subset_left) fun p hp => hp.2)).contDiffOn
  have hdh : ContDiffOn ℝ ∞ (fun p => fderiv ℝ h p) T := hh.fderiv_of_isOpen hT (by simp)
  have hmd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H x :=
    (hH.contMDiffAt (hO.mem_nhds hx)).mdifferentiableAt (by simp)
  have hat : ∀ w, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H x w : ℝ) = fderiv ℝ h (φ x) w := fun w => by
    exact (mfderiv_eq_fderiv_chart hxs hmd w).trans (congrArg _ (tangentCoordChange_self hxs))
  obtain ⟨T', a, hT', hpT', hT'T, ha, hax, haz, hane⟩ : ∃ (T' : Set E) (a : E → E),
      IsOpen T' ∧ φ x ∈ T' ∧ T' ⊆ T ∧ ContDiffOn ℝ ∞ a T' ∧ a (φ x) = v ∧
        (H x = 0 → ∀ p ∈ T', fderiv ℝ h p (a p) = 0) ∧
        (H x ≠ 0 → ∀ p ∈ T', h p ≠ 0) := by
    by_cases h0 : H x = 0
    · obtain ⟨w, hw⟩ := hreg h0
      have hwc : ContDiffOn ℝ ∞ (fun p => fderiv ℝ h p w) T := hdh.clm_apply contDiffOn_const
      set T' := T ∩ (fun p => fderiv ℝ h p w) ⁻¹' {0}ᶜ
      refine ⟨T', fun p => v - (fderiv ℝ h p v / fderiv ℝ h p w) • w,
        hwc.continuousOn.isOpen_inter_preimage hT isOpen_compl_singleton,
        ⟨hpT, fun h => hw ((hat w).trans h)⟩, inter_subset_left,
        contDiffOn_const.sub (ContDiffOn.smul
          (((hdh.clm_apply contDiffOn_const).mono inter_subset_left).div
            (hwc.mono inter_subset_left) fun p hp => hp.2) contDiffOn_const), ?_,
        fun _ p hp => ?_, fun hne => absurd h0 hne⟩
      · have : fderiv ℝ h (φ x) v = 0 := (hat v).symm.trans (hvH h0)
        simp [this]
      · rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hp.2, sub_self]
    · refine ⟨T ∩ h ⁻¹' {0}ᶜ, fun _ => v,
        hh.continuousOn.isOpen_inter_preimage hT isOpen_compl_singleton,
        ⟨hpT, by simpa [h, φ.left_inv hxs] using h0⟩, inter_subset_left, contDiffOn_const, rfl,
        fun hx0 => absurd hx0 h0, fun _ p hp => hp.2⟩
  set U₀ := φ.source ∩ φ ⁻¹' T'
  have hU₀ : IsOpen U₀ := isOpen_extChartAt_preimage' x hT'
  let X : (y : M) → TangentSpace 𝓘(ℝ, E) y := fun y => (tangentCoordChange 𝓘(ℝ, E) x y) y (a (φ y))
  have hcoord : ∀ y ∈ U₀, (tangentCoordChange 𝓘(ℝ, E) y x) y (X y) = a (φ y) := fun y hy => by
    rw [tangentCoordChange_comp ⟨⟨hy.1, mem_extChartAt_source y⟩, hy.1⟩,
      tangentCoordChange_self hy.1]
  have hxU₀ : x ∈ U₀ := ⟨hxs, hpT'⟩
  have hXs : CMDiff[U₀] ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle 𝓘(ℝ, E) M)) := by
    rw [Bundle.Trivialization.contMDiffOn_section_iff (e := trivializationAt E
      (TangentSpace 𝓘(ℝ, E)) x) hU₀ (by intro y hy; simpa [φ] using hy.1)]
    refine (ha.contMDiffOn.comp (contMDiffOn_extChartAt.mono ?_) fun y hy => hy.2).congr
      fun y hy => hcoord y hy
    intro y hy; simpa [φ] using hy.1
  have hXx : RisesAlong (E := E) g x (X x) := by
    have hXeq : (X x : E) = v := by
      simp only [X]
      rw [tangentCoordChange_self hxs, hax]
    exact hXeq ▸ hv
  have hev : ∀ᶠ y in 𝓝 x, RisesAlong (E := E) g y (X y) := by
    refine RisesAlong.eventually hXx ?_
    refine ((ha.continuousOn.continuousAt (hT'.mem_nhds hpT')).comp
      (continuousAt_extChartAt x)).congr ?_
    filter_upwards [hU₀.mem_nhds hxU₀] with y hy using (hcoord y hy).symm
  obtain ⟨U, hUsub, hU, hxU⟩ := _root_.mem_nhds_iff.1
    (inter_mem (hU₀.mem_nhds hxU₀) hev)
  have hU₀O : ∀ y ∈ U₀, y ∈ O := fun y hy => by
    simpa [φ.left_inv hy.1] using (hT'T hy.2).2
  refine ⟨U, X, hU, hxU, fun y hy => hU₀O y (hUsub hy).1, hXs.mono fun y hy => (hUsub hy).1,
    fun y hy => (hUsub hy).2, fun h0 y hy => ?_, fun h0 y hy => ?_⟩
  · obtain ⟨hy1, -⟩ := hUsub hy
    refine (mfderiv_eq_fderiv_chart hy1.1
      ((hH.contMDiffAt (hO.mem_nhds (hU₀O y hy1))).mdifferentiableAt (by simp)) (X y)).trans ?_
    rw [hcoord y hy1]
    exact haz h0 _ hy1.2
  · obtain ⟨hy1, -⟩ := hUsub hy
    simpa [h, φ.left_inv hy1.1] using hane h0 _ hy1.2

variable [FiniteDimensional ℝ E] [T2Space M]

/-- The field: smooth, zero outside a compact set, with the function rising along it on the given
compact set, and tangent to the levels of `H` on an open set containing that set's part of level
zero. -/
theorem exists_field_risesAlong {O : Set M} (hO : IsOpen O)
    (hH : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ H O) {D : Set M} (hD : IsCompact D) (hDO : D ⊆ O)
    (hreg : ∀ x ∈ D, H x = 0 → ∃ w : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H x w ≠ (0 : ℝ))
    (hrise : ∀ x ∈ D, ∃ v : E, RisesAlong g x v ∧
      (H x = 0 → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H x v = (0 : ℝ))) :
    ∃ X : (y : M) → TangentSpace 𝓘(ℝ, E) y,
      CMDiff ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle 𝓘(ℝ, E) M)) ∧
      (∃ K, IsCompact K ∧ ∀ y ∉ K, X y = 0) ∧ (∀ x ∈ D, RisesAlong (E := E) g x (X x)) ∧
      ∃ Q, IsOpen Q ∧ Q ⊆ O ∧ (∀ x ∈ D, H x = 0 → x ∈ Q) ∧
        ∀ y ∈ Q, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H y (X y) = (0 : ℝ) := by
  classical
  choose! v hv hvH using hrise
  choose! U Y hU hxU hUO hY hrisU htan hoff using fun x (hx : x ∈ D) =>
    exists_local_field_risesAlong hO hH (hDO hx) (hreg x hx) (hv x hx) (hvH x hx)
  have hb : ∀ x ∈ D, ∃ χ : SmoothBumpFunction 𝓘(ℝ, E) x, tsupport χ ⊆ U x := fun x hx => by
    obtain ⟨χ, hχ⟩ := (SmoothBumpFunction.nhds_basis_support (I := 𝓘(ℝ, E))
      ((hU x hx).mem_nhds (hxU x hx))).ex_mem
    exact ⟨χ, hχ⟩
  choose! χ hχ using hb
  obtain ⟨s, hs⟩ := hD.elim_nhds_subcover' (fun x _ => {y | 0 < χ x y}) fun x hx => by
    have : (0 : ℝ) < χ x x := by rw [SmoothBumpFunction.eq_one]; exact one_pos
    exact (χ x).continuous.continuousAt.eventually_const_lt this |> id
  let X : (y : M) → TangentSpace 𝓘(ℝ, E) y := fun y => ∑ x ∈ s, χ x.1 y • Y x.1 y
  have hXsmooth : CMDiff ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
    ContMDiff.sum_section fun x _ =>
      ContMDiffOn.smul_section_of_tsupport (χ x.1).contMDiff.contMDiffOn (hU x.1 x.2)
        (hχ x.1 x.2) (hY x.1 x.2)
  have hzero : ∀ y ∉ ⋃ x ∈ s, tsupport (χ x.1), X y = 0 := fun y hy =>
    Finset.sum_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hy (mem_biUnion hx h)]
      exact zero_smul ℝ _
  have hrisX : ∀ y ∈ D, RisesAlong (E := E) g y (X y) := fun y hy => by
    obtain ⟨z, hz, hzy⟩ := mem_iUnion₂.1 (hs hy)
    exact RisesAlong.finsetSum (E := E) (c := fun i : ↥D => χ i.1 y)
      (v := fun i : ↥D => (Y i.1 y : E)) (fun i _ => (χ i.1).nonneg)
      (Finset.sum_pos' (fun i _ => (χ i.1).nonneg) ⟨z, hz, hzy⟩) fun i _ hi =>
        hrisU i.1 i.2 y (hχ i.1 i.2 (subset_tsupport _ hi))
  set P := ⋃ x ∈ s.filter (fun x => H x.1 ≠ 0), tsupport (χ x.1)
  have hPc : IsCompact P :=
    Finset.isCompact_biUnion _ (f := fun x : ↥D => tsupport (χ x.1))
      fun x _ => (χ x.1).hasCompactSupport
  have hPD : ∀ y ∈ D, H y = 0 → y ∈ O \ P := fun y hy h0 => ⟨hDO hy, fun h => by
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 h
    exact hoff x.1 x.2 (Finset.mem_filter.1 hx).2 y (hχ x.1 x.2 hxy) h0⟩
  have htanP : ∀ y ∈ O \ P, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H y (X y) = (0 : ℝ) := fun y hy => by
    refine (map_sum (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H y) _ s).trans ?_
    refine Finset.sum_eq_zero fun x hx => ?_
    refine (map_smul (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H y) _ _).trans ?_
    by_cases hχy : y ∈ tsupport (χ x.1)
    · have h0 : H x.1 = 0 := by_contra fun h =>
        hy.2 (mem_iUnion₂.2 ⟨x, Finset.mem_filter.2 ⟨hx, h⟩, hχy⟩)
      rw [htan x.1 x.2 h0 y (hχ x.1 x.2 hχy)]
      exact smul_zero (A := ℝ) (χ x.1 y)
    · rw [image_eq_zero_of_notMem_tsupport hχy]
      exact zero_smul ℝ _
  exact ⟨X, hXsmooth, ⟨_, s.isCompact_biUnion fun x _ => (χ x.1).hasCompactSupport, hzero⟩,
    hrisX, O \ P, hO.sdiff hPc.isClosed, sdiff_subset, hPD, htanP⟩

/-- Where a continuous function rises along a smooth field on a compact set there are smooth
functions uniformly near it whose derivative along the field is positive there. -/
theorem exists_contMDiffOn_near_risesAlong {X : (y : M) → TangentSpace 𝓘(ℝ, E) y}
    (hX : CMDiff ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle 𝓘(ℝ, E) M))) {O : Set M} (hO : IsOpen O)
    (hg : ContinuousOn g O) {C : Set M} (hC : IsCompact C) (hCO : C ⊆ O)
    (hrise : ∀ x ∈ C, RisesAlong (E := E) g x (X x)) :
    ∃ N, IsOpen N ∧ C ⊆ N ∧ N ⊆ O ∧ ∀ η > 0, ∃ G : M → ℝ,
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ G N ∧ ∀ y ∈ C, |G y - g y| ≤ η ∧
        (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) G y (X y) := by
  classical
  -- in a chart around each point: mollified functions, good on a small neighbourhood
  have hloc : ∀ x ∈ C, ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧ ∃ κ > 0, ∀ η > 0, ∃ f : M → ℝ,
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f U ∧ ∀ y ∈ U, |f y - g y| ≤ η ∧
        κ ≤ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f y (X y) : ℝ) := by
    intro x hx
    set φ := (extChartAt 𝓘(ℝ, E) x)
    have hxs : x ∈ φ.source := mem_extChartAt_source x
    set T := φ.target ∩ φ.symm ⁻¹' O
    have hT : IsOpen T :=
      (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) hO
    have hpT : φ x ∈ T := ⟨φ.map_source hxs, by rw [mem_preimage, φ.left_inv hxs]; exact hCO hx⟩
    obtain ⟨R, hR, hRT⟩ := nhds_basis_closedBall.mem_iff.1 (hT.mem_nhds hpT)
    let b : ContDiffBump (φ x) := ⟨R / 2, R, half_pos hR, by linarith⟩
    set gc : E → ℝ := fun p => b p * g (φ.symm p)
    have hgc : Continuous gc := continuous_iff_continuousAt.2 fun p => by
      by_cases hp : p ∈ T
      · exact b.continuous.continuousAt.mul ((hg.comp ((continuousOn_extChartAt_symm x).mono
          inter_subset_left) fun q hq => hq.2).continuousAt (hT.mem_nhds hp))
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds fun h => hp (hRT h)] with q hq
        simp only [gc, b.zero_of_le_dist (le_of_lt (not_le.1 fun h => hq (mem_closedBall.2 h))),
          zero_mul]
    have heq : ∀ p ∈ ball (φ x) (R / 2), gc p = g (φ.symm p) := fun p hp => by
      simp only [gc, b.one_of_mem_closedBall (ball_subset_closedBall hp), one_mul]
    have hvr : RisesWithinAt gc ((tangentCoordChange 𝓘(ℝ, E) x x) x (X x)) univ (φ x) := by
      refine ((risesAlong_iff hxs).1 (hrise x hx)).congr ?_
      rw [nhdsWithin_univ]
      filter_upwards [ball_mem_nhds (φ x) (half_pos hR)] with p hp using heq p hp
    obtain ⟨r, hr, κ, hκ, happ⟩ := hvr.exists_contDiff_near hgc
    set W := φ.source ∩ φ ⁻¹' ball (φ x) (min r (R / 2))
    have hW : IsOpen W := isOpen_extChartAt_preimage' x isOpen_ball
    have hxW : x ∈ W := ⟨hxs, mem_ball_self (by positivity)⟩
    have hU : IsOpen (W ∩ (fun y => tangentCoordChange 𝓘(ℝ, E) y x y (X y)) ⁻¹'
        ball (tangentCoordChange 𝓘(ℝ, E) x x x (X x)) r) :=
      ((continuousOn_coord_field hX).mono inter_subset_left).isOpen_inter_preimage hW isOpen_ball
    refine ⟨_, hU, ⟨hxW, mem_ball_self hr⟩, fun y hy => ?_, κ, hκ, fun η hη => ?_⟩
    · have := (hRT (ball_subset_closedBall
        (ball_subset_ball ((min_le_right _ _).trans (by linarith)) hy.1.2))).2
      rwa [mem_preimage, φ.left_inv hy.1.1] at this
    obtain ⟨f, hf, hfy⟩ := happ η hη
    have hfU : ∀ y ∈ φ.source, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (f ∘ φ) y := fun y hy =>
      hf.contMDiff.contMDiffAt.comp y
        (contMDiffAt_extChartAt' (by rwa [← extChartAt_source 𝓘(ℝ, E)]))
    refine ⟨f ∘ φ, fun y hy => (hfU y hy.1.1).contMDiffWithinAt, fun y hy => ?_⟩
    obtain ⟨h1, h2⟩ := hfy (φ y) (ball_subset_ball (min_le_left _ _) hy.1.2)
    refine ⟨?_, ?_⟩
    · rw [heq _ (ball_subset_ball (min_le_right _ _) hy.1.2), φ.left_inv hy.1.1] at h1
      exact h1
    · refine le_of_le_of_eq ?_ (mfderiv_eq_fderiv_chart hy.1.1
        ((hfU y hy.1.1).mdifferentiableAt (by simp)) (X y)).symm
      have hev : (f ∘ φ) ∘ φ.symm =ᶠ[𝓝 (φ y)] f := by
        filter_upwards [(isOpen_extChartAt_target x).mem_nhds (φ.map_source hy.1.1)] with p hp
        simp only [Function.comp_apply, φ.right_inv hp]
      rw [hev.fderiv_eq]
      exact h2 _ hy.2
  choose! U hU hxU hUO κ hκ happ using hloc
  have hb : ∀ x ∈ C, ∃ χ : SmoothBumpFunction 𝓘(ℝ, E) x, tsupport χ ⊆ U x := fun x hx => by
    obtain ⟨χ, hχ⟩ := (SmoothBumpFunction.nhds_basis_support (I := 𝓘(ℝ, E))
      ((hU x hx).mem_nhds (hxU x hx))).ex_mem
    exact ⟨χ, hχ⟩
  choose! χ hχ using hb
  obtain ⟨s, hs⟩ := hC.elim_nhds_subcover' (fun x _ => {y | 0 < χ x y}) fun x hx => by
    have : (0 : ℝ) < χ x x := by rw [SmoothBumpFunction.eq_one]; exact one_pos
    exact (χ x).continuous.continuousAt.eventually_const_lt this |> id
  set σ : M → ℝ := fun y => ∑ i ∈ s, χ i.1 y
  have hσ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ σ := ContMDiff.sum fun i _ => (χ i.1).contMDiff
  have hσC : ∀ y ∈ C, 0 < σ y := fun y hy => by
    obtain ⟨i, hi, hiy⟩ := mem_iUnion₂.1 (hs hy)
    exact Finset.sum_pos' (fun j _ => (χ j.1).nonneg) ⟨i, hi, hiy⟩
  refine ⟨O ∩ {y | 0 < σ y}, hO.inter (isOpen_lt continuous_const hσ.continuous),
    fun y hy => ⟨hCO hy, hσC y hy⟩, inter_subset_left, fun η hη => ?_⟩
  rcases C.eq_empty_or_nonempty with hC0 | hC0
  · exact ⟨fun _ => 0, contMDiffOn_const, by simp [hC0]⟩
  set dχ : ↥C → M → ℝ := fun i y => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (χ i.1) y (X y)
  have hdχc : ∀ i, Continuous (dχ i) := fun i => continuousOn_univ.1
    (continuousOn_mfderiv_field hX isOpen_univ (χ i.1).contMDiff.contMDiffOn)
  have hBc : Continuous fun y => ∑ i ∈ s, |dχ i y| :=
    continuous_finsetSum _ fun i _ => (hdχc i).abs
  obtain ⟨B, hB⟩ := (hC.image hBc).bddAbove
  obtain ⟨y₀, hy₀, hmin⟩ := hC.exists_isMinOn hC0 (f := σ) hσ.continuous.continuousOn
  have hσ0 : 0 < σ y₀ := hσC y₀ hy₀
  obtain ⟨i₀, hi₀, -⟩ := mem_iUnion₂.1 (hs hy₀)
  obtain ⟨k, hk, hkle⟩ : ∃ k > 0, ∀ i ∈ s, k ≤ κ i.1 :=
    ⟨s.inf' ⟨i₀, hi₀⟩ fun i => κ i.1, (Finset.lt_inf'_iff _).2 fun i _ => hκ i.1 i.2,
      fun i hi => Finset.inf'_le _ hi⟩
  set e := min η (k * σ y₀ / (4 * (|B| + 1)))
  have he : 0 < e := by positivity
  have hf' : ∀ i : ↥C, ∃ f : M → ℝ, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f (U i.1) ∧
      ∀ y ∈ U i.1, |f y - g y| ≤ e ∧ κ i.1 ≤ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f y (X y) : ℝ) :=
    fun i => happ i.1 i.2 e he
  choose F hF hFy using hf'
  set num : M → ℝ := fun y => ∑ i ∈ s, χ i.1 y * F i y
  have hterm : ∀ i : ↥C, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ fun y => χ i.1 y * F i y := fun i =>
    contMDiff_of_tsupport fun y hy => (χ i.1).contMDiff.contMDiffAt.mul
      ((hF i).contMDiffAt ((hU i.1 i.2).mem_nhds (hχ i.1 i.2 (tsupport_mul_subset_left hy))))
  have hnum : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ num := ContMDiff.sum fun i _ => hterm i
  refine ⟨fun y => num y / σ y, hnum.contMDiffOn.div₀ hσ.contMDiffOn fun y hy => hy.2.ne',
    fun y hy => ?_⟩
  have hσy := hσC y hy
  have hGg : |num y / σ y - g y| ≤ e := by
    rw [div_sub' hσy.ne', abs_div, abs_of_pos hσy, div_le_iff₀ hσy]
    calc |num y - σ y * g y| = |∑ i ∈ s, χ i.1 y * (F i y - g y)| := by
          simp only [num, σ, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      _ ≤ ∑ i ∈ s, |χ i.1 y * (F i y - g y)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ s, χ i.1 y * e := Finset.sum_le_sum fun i _ => by
          rw [abs_mul, abs_of_nonneg (χ i.1).nonneg]
          by_cases hi : χ i.1 y = 0
          · simp [hi]
          · exact mul_le_mul_of_nonneg_left (hFy i y (hχ i.1 i.2 (subset_tsupport _ hi))).1
              (χ i.1).nonneg
      _ = e * σ y := by simp only [σ, ← Finset.sum_mul]; ring
  refine ⟨hGg.trans (min_le_left _ _), ?_⟩
  -- derivatives along the field, read in the chart at the point
  set ψ := (extChartAt 𝓘(ℝ, E) y)
  have hys : y ∈ ψ.source := mem_extChartAt_source y
  set p := ψ y
  let v₀ : E := X y
  have hcd : ∀ {f : M → ℝ}, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f y →
      DifferentiableAt ℝ (f ∘ ψ.symm) p ∧
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f y (X y) : ℝ) = fderiv ℝ (f ∘ ψ.symm) p v₀ := by
    intro f hf
    refine ⟨?_, ?_⟩
    · rw [← mdifferentiableAt_iff_differentiableAt]
      refine MDifferentiableAt.comp p ?_ (((contMDiffOn_extChartAt_symm y).contMDiffAt
        ((isOpen_extChartAt_target y).mem_nhds (ψ.map_source hys))).mdifferentiableAt
          (by simp : (∞ : WithTop ℕ∞) ≠ 0))
      rw [ψ.left_inv hys]
      exact hf.mdifferentiableAt (by simp)
    · exact (mfderiv_eq_fderiv_chart hys (hf.mdifferentiableAt (by simp)) (X y)).trans
        (congrArg _ (tangentCoordChange_self hys))
  set D : (M → ℝ) → ℝ := fun f => fderiv ℝ (f ∘ ψ.symm) p v₀
  have hGd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun z => num z / σ z) y :=
    hnum.contMDiffAt.div₀ hσ.contMDiffAt hσy.ne'
  rw [(hcd hGd).2]
  change 0 < D fun z => num z / σ z
  have hprod : D num = D σ * (num y / σ y) + σ y * D fun z => num z / σ z := by
    have h : num ∘ ψ.symm =ᶠ[𝓝 p]
        fun q => (σ ∘ ψ.symm) q * ((fun z => num z / σ z) ∘ ψ.symm) q := by
      have hne : ∀ᶠ q in 𝓝 p, σ (ψ.symm q) ≠ 0 :=
        (hσ.continuous.continuousAt.comp (continuousAt_extChartAt_symm'' (ψ.map_source hys))
          ).eventually_ne (show σ (ψ.symm (ψ y)) ≠ 0 by rw [ψ.left_inv hys]; exact hσy.ne')
      filter_upwards [hne] with q hq
      simp only [Function.comp_apply, mul_div_cancel₀ _ hq]
    have := h.fderiv_eq.trans (fderiv_fun_mul (hcd hσ.contMDiffAt).1 (hcd hGd).1)
    simp only [D, this, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Function.comp_apply, p, ψ.left_inv hys]
    ring
  have hDσ : D σ = ∑ i ∈ s, dχ i y := by
    have : σ ∘ ψ.symm = fun q => ∑ i ∈ s, (χ i.1 ∘ ψ.symm) q := rfl
    simp only [D, this]
    rw [fderiv_fun_sum fun i _ => (hcd (χ i.1).contMDiff.contMDiffAt).1,
      _root_.sum_apply]
    exact Finset.sum_congr rfl fun i _ => ((hcd (χ i.1).contMDiff.contMDiffAt).2).symm
  have hDnum : D num = ∑ i ∈ s, D fun z => χ i.1 z * F i z := by
    have : num ∘ ψ.symm = fun q => ∑ i ∈ s, ((fun z => χ i.1 z * F i z) ∘ ψ.symm) q := rfl
    simp only [D, this]
    rw [fderiv_fun_sum fun i _ => (hcd (hterm i).contMDiffAt).1, _root_.sum_apply]
  have hi : ∀ i ∈ s, χ i.1 y * k + dχ i y * (num y / σ y) - |dχ i y| * (2 * e) ≤
      D fun z => χ i.1 z * F i z := by
    intro i his
    by_cases hsup : y ∈ tsupport (χ i.1)
    · have hyU := hχ i.1 i.2 hsup
      have hFd := (hF i).contMDiffAt ((hU i.1 i.2).mem_nhds hyU)
      have hmul : ((fun z => χ i.1 z * F i z) ∘ ψ.symm) =
          fun q => (χ i.1 ∘ ψ.symm) q * (F i ∘ ψ.symm) q := rfl
      have hdir := (hFy i y hyU).2
      rw [(hcd hFd).2] at hdir
      simp only [D]
      rw [hmul, fderiv_fun_mul (hcd (χ i.1).contMDiff.contMDiffAt).1 (hcd hFd).1]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, Function.comp_apply, p,
        ψ.left_inv hys]
      rw [show fderiv ℝ (χ i.1 ∘ ψ.symm) (ψ y) v₀ = dχ i y from
        ((hcd (χ i.1).contMDiff.contMDiffAt).2).symm]
      have h1 : χ i.1 y * k ≤ χ i.1 y * fderiv ℝ (F i ∘ ψ.symm) (ψ y) v₀ :=
        mul_le_mul_of_nonneg_left ((hkle i his).trans hdir) (χ i.1).nonneg
      have h2 : |F i y - num y / σ y| ≤ 2 * e := by
        have := (hFy i y hyU).1
        rw [abs_le] at this hGg ⊢
        constructor <;> linarith [this.1, this.2, hGg.1, hGg.2]
      have h3 : -(|dχ i y| * (2 * e)) ≤ dχ i y * (F i y - num y / σ y) := by
        refine neg_le_of_neg_le ?_
        rw [← mul_neg]
        exact (le_abs_self _).trans (by rw [abs_mul, abs_neg]; gcongr)
      nlinarith
    · have hz : (χ i.1 : M → ℝ) =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 hsup
      have hc : ψ.symm p = y := ψ.left_inv hys
      have ht : Tendsto ψ.symm (𝓝 p) (𝓝 y) := by
        have := (continuousAt_extChartAt_symm'' (ψ.map_source hys)).tendsto
        rwa [hc] at this
      have hz' : ((fun z => χ i.1 z * F i z) ∘ ψ.symm) =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
        filter_upwards [ht.eventually hz] with q hq
        simp [hq]
      have hz'' : (χ i.1 ∘ ψ.symm) =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
        filter_upwards [ht.eventually hz] with q hq
        simpa using hq
      have hd0 : dχ i y = 0 := by
        rw [show dχ i y = fderiv ℝ (χ i.1 ∘ ψ.symm) p v₀ from
          (hcd (χ i.1).contMDiff.contMDiffAt).2, hz''.fderiv_eq]
        simp
      simp only [D, hz'.fderiv_eq, hd0, image_eq_zero_of_notMem_tsupport hsup]
      simp
  have hsum := Finset.sum_le_sum hi
  rw [← hDnum, hprod, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, ← Finset.sum_mul, ← hDσ] at hsum
  have hBy : (∑ i ∈ s, |dχ i y|) * (2 * e) ≤ |B| * (2 * e) :=
    mul_le_mul_of_nonneg_right ((hB (mem_image_of_mem _ hy)).trans (le_abs_self B)) (by positivity)
  have hmin' : σ y₀ ≤ σ y := hmin hy
  have he2 : e * (4 * (|B| + 1)) ≤ k * σ y₀ :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have : 0 < σ y * D fun z => num z / σ z := by
    have : σ y₀ * k ≤ (∑ i ∈ s, χ i.1 y) * k := mul_le_mul_of_nonneg_right hmin' hk.le
    nlinarith
  exact pos_of_mul_pos_right this hσy.le

end Canon
