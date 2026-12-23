import Canon.Lemmas.MicrolocalSheaf.Assembly.FamilyRestrict
import Canon.Lemmas.MicrolocalSheaf.Assembly.ProfileChange
import Canon.Lemmas.MicrolocalSheaf.Geometry.ChartFragment

/-!
# A chart fragment seen in its chart and off its support

In the coordinates of its chart, composed with a linear isometry of model spaces, a chart fragment
is a fragment on the model space. Off the compact set carrying its profile it is the identity.

## Main statements

* `MicrolocalSheaf.ChartFragment.intertwines_modelFragment`.
* `MicrolocalSheaf.ChartFragment.intertwines_fixed`.
-/

open Set Bundle TopologicalSpace Filter
open scoped Manifold ContDiff RealInnerProductSpace Topology

noncomputable section

namespace MicrolocalSheaf

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {E₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]

omit [FiniteDimensional ℝ E] in
/-- The identity chart of the model space is onto. -/
theorem isChartOntoModel_refl : IsChartOntoModel (OpenPartialHomeomorph.refl E) where
  smooth := contMDiff_id.contMDiffOn
  smooth_symm := contMDiff_id.contMDiffOn
  target_eq := rfl

namespace ChartFragment

variable (a : ChartFragment ℝ E M) (L : E₀ ≃ₗᵢ[ℝ] E)

/-- The parametrisation of the chart of a fragment by another model space. -/
def chartInclusion (x : E₀) : M := a.chart.symm (L x)

/-- A fragment on the model space read from a chart fragment. -/
def modelFragment : ChartFragment ℝ E₀ E₀ where
  chart := .refl E₀
  profile := changeProfile id L a.profile
  support := L ⁻¹' a.support
  isChartOntoModel := isChartOntoModel_refl
  isSmallProfile := a.isSmallProfile.change contDiff_id L
  isCompact_support := L.toHomeomorph.isCompact_preimage.2 a.isCompact_support
  profile_eq_zero p _ hx _ := a.profile_eq_zero p _ hx _

/-- The model fragment vanishes where the fragment does. -/
theorem modelFragment_profile_eq_zero {t : ℝ} (h : ∀ x w, a.profile (t, x, w) = 0) :
    ∀ y v, (a.modelFragment L).profile (t, y, v) = 0 :=
  fun _ _ ↦ h _ _

omit [FiniteDimensional ℝ E₀] in
/-- The parametrisation is a smooth open embedding. -/
theorem isSmoothOpenEmbedding_chartInclusion :
    IsSmoothOpenEmbedding 𝓘(ℝ, E₀) 𝓘(ℝ, E) (a.chartInclusion L) where
  isOpenEmbedding :=
    ((a.chart.symm.isOpenEmbedding_restrict).comp
      ((Homeomorph.Set.univ E).symm.trans (Homeomorph.setCongr
        a.isChartOntoModel.target_eq.symm)).isOpenEmbedding).comp L.toHomeomorph.isOpenEmbedding
  contMDiff := (a.isChartOntoModel.contMDiff_symm.comp L.contDiff.contMDiff).of_le (by simp)
  exists_leftInverse _ := by
    refine ⟨fun y ↦ L.symm (a.chart y), ?_, fun x ↦ ?_⟩
    · refine ((L.symm.contDiff.contMDiff.comp_contMDiffOn a.isChartOntoModel.smooth).of_le
        (by simp)).mono ?_
      rintro _ ⟨x, rfl⟩
      exact a.isChartOntoModel.symm_mem_source _
    · show L.symm (a.chart (a.chart.symm (L x))) = x
      rw [a.chart.right_inv (a.isChartOntoModel.mem_target _)]
      simp

omit [FiniteDimensional ℝ E₀] in
/-- The range of the parametrisation. -/
theorem range_chartInclusion : range (a.chartInclusion L) = a.chart.source := by
  refine Subset.antisymm ?_ fun y hy ↦ ⟨L.symm (a.chart y), ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact a.isChartOntoModel.symm_mem_source _
  · simp [chartInclusion, a.chart.left_inv hy]

omit [FiniteDimensional ℝ E₀] in
/-- The differential of the parametrisation. -/
theorem mfderiv_chartInclusion (x : E₀) :
    (mfderiv 𝓘(ℝ, E₀) 𝓘(ℝ, E) (a.chartInclusion L) x : E₀ →L[ℝ] E) =
      (chartSymmDeriv a.chart (L x)).comp (L : E₀ →L[ℝ] E) := by
  have h := mfderiv_comp (I := 𝓘(ℝ, E₀)) x
    ((a.isChartOntoModel.contMDiff_symm.mdifferentiable (by simp)) (L x))
    ((L : E₀ →L[ℝ] E).differentiableAt.mdifferentiableAt)
  have hL : (mfderiv 𝓘(ℝ, E₀) 𝓘(ℝ, E) L x : E₀ →L[ℝ] E) = (L : E₀ →L[ℝ] E) :=
    (mfderiv_eq_fderiv).trans (L : E₀ →L[ℝ] E).fderiv
  exact h.trans (congrArg _ hL)

variable [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

omit [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] in
/-- In its chart a fragment is the model fragment. -/
theorem intertwines_modelFragment :
    Intertwines (a.chartInclusion L) (a.modelFragment L).toMap a.toMap where
  differentiable t q hq q₀ hq₀ := by
    have h₀ : q₀ ∈ puncturedCotangent 𝓘(ℝ, E₀) := fun h ↦ by
      obtain ⟨q', rfl, h₁, h₂⟩ := hq₀
      refine hq ?_
      refine ContinuousLinearMap.ext fun v ↦ ?_
      obtain ⟨u, rfl⟩ :=
        (a.isSmoothOpenEmbedding_chartInclusion L).surjective_mfderiv q₀.proj v
      exact (DFunLike.congr_fun h₂ u).symm.trans (DFunLike.congr_fun h u)
    exact ((a.modelFragment L).isCotangentFamily_toMap.mdifferentiableAt_proj
      (mem_univ t) h₀).comp (f := fun s : ℝ ↦ (s, q₀)) t
        (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  mem_range t q _ h := by
    rw [range_chartInclusion] at h ⊢
    by_contra hq
    have e : a.toMap (t, q) = q :=
      chartMap_of_notMem (e := a.chart) (F := fragment a.profile) (z := (t, q)) hq
    rw [e] at h
    exact hq h
  map_mem t q hq q₀ hq₀ := by
    obtain ⟨q', rfl, h₁, h₂⟩ := hq₀
    set x := q₀.proj
    have hs : q'.proj ∈ a.chart.source := h₁ ▸ a.isChartOntoModel.symm_mem_source _
    have hx : a.chart q'.proj = L x := by
      rw [h₁]
      exact a.chart.right_inv (a.isChartOntoModel.mem_target _)
    set η := (cotangentCoord a.chart q').2 with hη
    have hη0 : η ≠ 0 := a.isChartOntoModel.cotangentCoord_snd_ne_zero hs hq
    have hc₀ : cotangentCoord (OpenPartialHomeomorph.refl E₀) q₀ = (x, L.symm η) := by
      refine Prod.ext rfl (ext_inner_right ℝ fun v ↦ ?_)
      rw [inner_cotangentCoord_snd, ← L.inner_map_map (L.symm η) v,
        LinearIsometryEquiv.apply_symm_apply, hη, inner_cotangentCoord_snd, hx]
      have hid : chartSymmDeriv (OpenPartialHomeomorph.refl E₀)
          ((OpenPartialHomeomorph.refl E₀) q₀.proj) v = v := by
        simp [chartSymmDeriv]
      rw [hid]
      refine (DFunLike.congr_fun h₂ v).trans ?_
      rw [mfderiv_chartInclusion]
      rfl
    have h₀ : L.symm η ≠ 0 := fun e ↦ hη0 (by simpa using congrArg L e)
    set r := fragment a.profile (t, L x, η) with hr
    have hA₀ : (a.modelFragment L).toMap (t, q₀) =
        cotangentCoordInv (OpenPartialHomeomorph.refl E₀) (Prod.map L.symm L.symm r) := by
      refine (chartMap_of_mem (e := (a.modelFragment L).chart)
        (F := fragment (a.modelFragment L).profile) (z := (t, q₀)) (mem_univ _)).trans ?_
      show cotangentCoordInv (OpenPartialHomeomorph.refl E₀)
        (fragment (changeProfile id L a.profile)
          (t, cotangentCoord (OpenPartialHomeomorph.refl E₀) q₀)) = _
      rw [hc₀, IsSmallProfile.fragment_change contDiff_id L a.isSmallProfile h₀]
      simp [r]
    have hA : a.toMap (t, q') = cotangentCoordInv a.chart r := by
      refine (chartMap_of_mem (e := a.chart) (F := fragment a.profile) (z := (t, q')) hs).trans ?_
      rw [hr, hη, ← hx]
      rfl
    rw [hA₀, hA]
    refine ⟨_, rfl, ?_, ?_⟩
    · change a.chart.symm r.1 = a.chart.symm (L (L.symm r.1))
      simp
    · refine ContinuousLinearMap.ext fun v ↦ ?_
      change covector (cotangentCoordInv (OpenPartialHomeomorph.refl E₀)
          (Prod.map L.symm L.symm r)) v =
        covector (cotangentCoordInv a.chart r)
          (mfderiv 𝓘(ℝ, E₀) 𝓘(ℝ, E) (a.chartInclusion L) (L.symm r.1) v)
      rw [mfderiv_chartInclusion]
      refine (covector_cotangentCoordInv _ _ _).trans (Eq.trans ?_
        (covector_cotangentCoordInv _ _ _).symm)
      have hid : chartDeriv (OpenPartialHomeomorph.refl E₀)
          ((OpenPartialHomeomorph.refl E₀).symm (L.symm r.1)) v = v := by
        simp [chartDeriv]
        rfl
      change ⟪L.symm r.2, _⟫ = ⟪r.2, chartDeriv a.chart (a.chart.symm r.1)
        (chartSymmDeriv a.chart (L (L.symm r.1)) (L v))⟫
      rw [Prod.map_fst, hid, LinearIsometryEquiv.apply_symm_apply,
        a.isChartOntoModel.chartDeriv_chartSymmDeriv]
      exact (L.inner_map_map (L.symm r.2) v).symm.trans
        (congrArg (inner ℝ · (L v)) (L.apply_symm_apply r.2))

/-- The open set off the compact set carrying the profile of a fragment. -/
def fixedSet : Opens M :=
  ⟨(a.chart.symm '' a.support)ᶜ,
    (a.isCompact_support.image a.isChartOntoModel.contMDiff_symm.continuous).isClosed.isOpen_compl⟩

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The source of the chart and the fixed set cover. -/
theorem source_union_fixedSet : a.chart.source ∪ a.fixedSet = univ := by
  refine eq_univ_of_forall fun y ↦ or_iff_not_imp_left.2 fun hy ↦ ?_
  rintro ⟨x, -, rfl⟩
  exact hy (a.isChartOntoModel.symm_mem_source _)

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- A fragment fixes the covectors over its fixed set. -/
theorem toMap_eq_self_of_mem_fixedSet {t : ℝ} {q : Manifold.CotangentBundle 𝓘(ℝ, E) M}
    (hq : q ∈ puncturedCotangent 𝓘(ℝ, E)) (h : q.proj ∈ a.fixedSet) :
    a.toMap (t, q) = q :=
  a.isChartOntoModel.chartMap_eq_self (z := (t, q)) fun hs ↦
    a.fragment_eq_self_of_notMem (fun hx ↦ h ⟨_, hx, a.chart.left_inv hs⟩)
      (a.isChartOntoModel.cotangentCoord_snd_ne_zero hs hq)

/-- Over an open subset of its fixed set a fragment is the identity. -/
theorem intertwines_fixed {U : Opens M} (hU : U ≤ a.fixedSet) :
    Intertwines (Subtype.val : U → M)
      (Prod.snd : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E) U → Manifold.CotangentBundle 𝓘(ℝ, E) U)
      a.toMap where
  differentiable _ _ _ q₀ _ := mdifferentiableAt_const (c := q₀.proj)
  mem_range t q hq h := by
    rw [Subtype.range_coe] at h ⊢
    have h₂ := a.toMap_eq_self_of_mem_fixedSet (t := t)
      (a.isCotangentFamily_toMap.mapsTo t (mem_univ t) q hq) (hU h)
    have h₃ := congrArg (fun r ↦ a.invMap (t, r)) h₂
    simp only [a.invMap_toMap hq] at h₃
    rw [a.invMap_toMap (a.isCotangentFamily_toMap.mapsTo t (mem_univ t) q hq)] at h₃
    exact h₃ ▸ h
  map_mem t q hq q₀ hq₀ := by
    obtain ⟨q', rfl, h₁, h₂⟩ := hq₀
    rw [a.toMap_eq_self_of_mem_fixedSet hq (h₁ ▸ hU q₀.proj.2)]
    exact ⟨q', rfl, h₁, h₂⟩

end ChartFragment

end MicrolocalSheaf
