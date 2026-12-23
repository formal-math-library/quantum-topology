/-
Smooth triangulations, in the two forms of the library.
-/
import Canon.Lemmas.SharedLemmasB.FiniteTriangulations
import Canon.Lemmas.Checks.SmoothTriangulation
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Smooth triangulations by abstract and by geometric complexes

`TriangulationB.IsOfClass I ∞` and `SpaceTriangulation.IsSmooth I` describe the smooth
triangulations of a manifold, perhaps with boundary, by an abstract complex and by a geometric
complex of a normed space.  A triangulation of the first kind that agrees with one of the second is
smooth exactly when the second is.

## Main results

* `SharedLemmasB.SmoothTriangulations.isOfClass_iff`: smoothness read in charts.
* `SharedLemmasB.SmoothTriangulations.isOfClass_iff_isSmooth`: the two notions agree.
* `SharedLemmasB.SmoothTriangulations.isSmoothImmersion_iff_isImmersion`: so do the conditions of
  Munkres.
-/

open Set Filter Topology Geometry Checks.GluedSimplices AbstractSimplicialComplex
open scoped Manifold ContDiff

namespace SharedLemmasB.SmoothTriangulations

section Placement

variable {ι : Type*} [Fintype ι] {K : AbstractSimplicialComplex ι} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {L : SimplicialComplex ℝ E} {Φ : ι → E} {s : Finset ι}

/-- The points of a placed simplex are the combinations of its vertices. -/
theorem mem_convexHull_iff (h : IsPlacement K L Φ) {z : E} :
    z ∈ convexHull ℝ (Φ '' s) ↔ ∃ y ∈ closedFace s, ∑ i, y i • Φ i = z := by
  rw [h.mem_convexHull_iff]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨coords x, ⟨⟨coords_nonneg x, ?_⟩, fun i hi => by_contra fun h0 =>
      hi (mem_of_coords_ne_zero h0)⟩,
      (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => ?_).symm⟩
    · rw [← sum_coords x]
      exact (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by_contra fun h0 =>
        hi (mem_of_coords_ne_zero h0)).symm
    · rw [coords, dif_neg hi, zero_smul]
  · rintro ⟨y, hy, rfl⟩
    have h1 : ∑ i ∈ s, y i = 1 := by
      rw [← hy.1.2]
      exact Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hy.2 i hi
    refine ⟨ofCoords s y (fun i _ => hy.1.1 i) h1, ?_⟩
    rw [coords_ofCoords (fun i _ => hy.1.1 i) h1 hy.2]
    exact Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by rw [hy.2 i hi, zero_smul]

/-- The directions of a placed simplex. -/
theorem mem_vectorSpan_iff {v : E} : v ∈ vectorSpan ℝ (Φ '' s) ↔
    ∃ w : ι → ℝ, (∀ i, i ∉ s → w i = 0) ∧ ∑ i, w i = 0 ∧ ∑ i, w i • Φ i = v := by
  classical
  constructor
  · intro hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩ := hv
      refine ⟨Pi.single i 1 - Pi.single j 1, fun k hk => ?_, by simp, ?_⟩
      · rw [Pi.sub_apply, Pi.single_eq_of_ne (by rintro rfl; exact hk hi),
          Pi.single_eq_of_ne (by rintro rfl; exact hk hj), sub_self]
      · simp [sub_smul, Finset.sum_sub_distrib, Pi.single_apply, ite_smul]
    | zero => exact ⟨0, by simp, by simp, by simp⟩
    | add v v' _ _ hv hv' =>
      obtain ⟨w, h0, h1, rfl⟩ := hv
      obtain ⟨w', h0', h1', rfl⟩ := hv'
      exact ⟨w + w', fun i hi => by simp [h0 i hi, h0' i hi], by
        simp [Finset.sum_add_distrib, h1, h1'], by simp [add_smul, Finset.sum_add_distrib]⟩
    | smul c v _ hv =>
      obtain ⟨w, h0, h1, rfl⟩ := hv
      exact ⟨c • w, fun i hi => by simp [h0 i hi], by simp [← Finset.mul_sum, h1], by
        simp [mul_smul, Finset.smul_sum]⟩
  · rintro ⟨w, h0, h1, rfl⟩
    rcases s.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · simp [h0]
    have : ∑ i, w i • Φ i = ∑ i, w i • (Φ i - Φ b) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h1, zero_smul, sub_zero]
    rw [this]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : i ∈ s
    · exact Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (mem_image_of_mem Φ hi)
        (mem_image_of_mem Φ hb))
    · rw [h0 i hi, zero_smul]
      exact zero_mem _

/-- The coordinates of the directions of a placed simplex come from a continuous linear map of the
whole space. -/
theorem exists_coordinates (h : IsPlacement K L Φ) (hs : s ∈ K.faces) :
    ∃ q : E →L[ℝ] ι → ℝ, ∀ v : ι → ℝ, (∀ i, i ∉ s → v i = 0) → ∑ i, v i = 0 →
      q (∑ i, v i • Φ i) = v := by
  classical
  let D : Submodule ℝ (ι → ℝ) :=
    { carrier := {v | (∀ i, i ∉ s → v i = 0) ∧ ∑ i, v i = 0}
      add_mem' := fun hv hw => ⟨fun i hi => by simp [hv.1 i hi, hw.1 i hi], by
        simp [Finset.sum_add_distrib, hv.2, hw.2]⟩
      zero_mem' := by simp
      smul_mem' := fun c v hv => ⟨fun i hi => by simp [hv.1 i hi], by
        simp [← Finset.mul_sum, hv.2]⟩ }
  let f : D →ₗ[ℝ] E := (Fintype.linearCombination ℝ Φ).domRestrict D
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun v hv => Subtype.ext (funext fun i => ?_)
    by_cases hi : i ∈ s
    · have hsum : ∀ w : ι → ℝ, (∀ i, i ∉ s → w i = 0) → ∑ i ∈ s, w i = ∑ i, w i ∧
          ∑ i ∈ s, w i • Φ i = ∑ i, w i • Φ i := fun w hw =>
        ⟨Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hw i hi,
          Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by rw [hw i hi, zero_smul]⟩
      have hv' : ∑ i, v.1 i • Φ i = 0 := hv
      have hb : ∀ j, j ∉ s → (Pi.single i 1 : ι → ℝ) j = 0 := fun j hj =>
        Pi.single_eq_of_ne (by rintro rfl; exact hj hi) 1
      have hvb : ∀ j, j ∉ s → (v.1 + Pi.single i 1 : ι → ℝ) j = 0 := fun j hj => by
        rw [Pi.add_apply, v.2.1 j hj, hb j hj, add_zero]
      have := h.eq_of_sum_eq hs (a := v.1 + Pi.single i 1) (b := Pi.single i 1)
        (by rw [(hsum _ hvb).1]; simp [Finset.sum_add_distrib, v.2.2])
        (by rw [(hsum _ hb).1]; simp)
        (by rw [(hsum _ hvb).2, (hsum _ hb).2]; simp [add_smul, Finset.sum_add_distrib, hv']) i hi
      simpa using this
    · exact v.2.1 i hi
  let e := LinearEquiv.ofInjective f hf
  obtain ⟨q, hq⟩ := ContinuousLinearMap.exist_extension_of_finiteDimensional_range
    (LinearMap.toContinuousLinearMap (D.subtype ∘ₗ e.symm.toLinearMap))
  refine ⟨q, fun v h0 h1 => ?_⟩
  have h2 := DFunLike.congr_fun hq (e ⟨v, h0, h1⟩)
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, Submodule.subtype_apply] at h2
  exact h2.symm

end Placement

variable {G H M : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [TopologicalSpace H] {I : ModelWithCorners ℝ G H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : TriangulationB M}

/-- **Smoothness read in charts.**  A triangulation by an abstract complex is smooth exactly when
near each point of a closed simplex its expression in a chart extends to a smooth map into the model
space whose derivative at the point is injective on the directions of the simplex. -/
theorem isOfClass_iff : T.IsOfClass I ∞ ↔ ∀ s ∈ T.complex.faces, ∀ x : T.complex.stdRealization,
    x.1 ∈ closedFace s → ∃ k : (Fin T.numVertices → ℝ) → G, ∃ U ∈ 𝓝 x.1, ContDiffOn ℝ ∞ k U ∧
      (∀ y : T.complex.stdRealization, y.1 ∈ U ∩ closedFace s →
        T.toHomeomorph y ∈ (extChartAt I (T.toHomeomorph x)).source ∧
          k y = extChartAt I (T.toHomeomorph x) (T.toHomeomorph y)) ∧
      ∀ v : Fin T.numVertices → ℝ, (∀ i, i ∉ s → v i = 0) → ∑ i, v i = 0 →
        fderiv ℝ k x v = 0 → v = 0 := by
  constructor
  · intro hT s hs x hx
    obtain ⟨g, hg, hgsm, hginj⟩ := hT.2 s hs
    set p := T.toHomeomorph x with hp
    have hgx : g x = p := hg x hx
    obtain ⟨U, hU, hUeq⟩ := continuousOn_iff'.1 hgsm.continuousOn _ (chartAt H p).open_source
    have hxU : x.1 ∈ U := (hUeq.subset ⟨by simp [mem_preimage, hgx], hx⟩).1
    have hG : ContDiffOn ℝ ∞ (extChartAt I p ∘ g) (closedFace s ∩ U) :=
      contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (n := ∞)).comp
        (hgsm.mono inter_subset_left) fun y hy => (hUeq.symm.subset ⟨hy.2, hy.1⟩).1)
    obtain ⟨k, hk, hkg⟩ := Checks.exists_contDiff_extension_closedFace hx (hU.mem_nhds hxU) hG
    obtain ⟨V, hV, hVk⟩ := hkg.exists_mem
    refine ⟨k, U ∩ V, inter_mem (hU.mem_nhds hxU) hV, hk.contDiffOn, fun y hy => ⟨?_, ?_⟩,
      fun v h0 h1 hv => hginj x hx _ ⟨hgsm.continuousOn x hx, ?_⟩ v h0 h1 hv⟩
    · rw [extChartAt_source, ← hg y hy.2]
      exact (hUeq.symm.subset ⟨hy.1.1, hy.2⟩).1
    · rw [hVk y hy.1.2 hy.2, ← hg y hy.2]
      rfl
    · have h2 : HasFDerivWithinAt (extChartAt I p ∘ g) (fderiv ℝ k x) (closedFace s) x :=
        (hk.contDiffAt.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
          |>.congr_of_eventuallyEq (eventually_nhdsWithin_iff.2 (hkg.mono fun y hy hys =>
            (hy hys).symm)) (hkg.self_of_nhds hx).symm
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
        PartialEquiv.refl_coe, Function.comp_id, id_eq, modelWithCornersSelf_coe, range_id,
        preimage_id, inter_univ, hgx]
      exact h2
  · intro h
    refine ⟨by simp, fun s hs => ?_⟩
    classical
    obtain ⟨m, hm, hmpos, -⟩ := TriangulationB.exists_barycentre hs
    let g : (Fin T.numVertices → ℝ) → M := fun y =>
      if hy : y ∈ T.complex.stdRealization then T.toHomeomorph ⟨y, hy⟩ else T.toHomeomorph m
    have hg : ∀ y : T.complex.stdRealization, g y = T.toHomeomorph y := fun y => dif_pos y.2
    have hcont : ContinuousOn g (closedFace s) := by
      have : ContinuousOn g T.complex.stdRealization := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact T.toHomeomorph.continuous.congr fun y => (hg y).symm
      exact this.mono (closedFace_subset_realization T.complex hs)
    have key : ∀ y ∈ closedFace s, ∃ k : (Fin T.numVertices → ℝ) → G, ContDiffAt ℝ ∞ k y ∧
        extChartAt I (g y) ∘ g =ᶠ[𝓝[closedFace s] y] k ∧
        ∀ v : Fin T.numVertices → ℝ, (∀ i, i ∉ s → v i = 0) → ∑ i, v i = 0 →
          fderiv ℝ k y v = 0 → v = 0 := by
      intro y hy
      have hmem := closedFace_subset_realization T.complex hs hy
      obtain ⟨k, U, hU, hk, hkT, hinj⟩ := h s hs ⟨y, hmem⟩ hy
      refine ⟨k, hk.contDiffAt hU, ?_, hinj⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds hU, self_mem_nhdsWithin] with z hzU hzs
      have hz := closedFace_subset_realization T.complex hs hzs
      rw [Function.comp_apply, hg ⟨y, hmem⟩, hg ⟨z, hz⟩]
      exact (hkT ⟨z, hz⟩ ⟨hzU, hzs⟩).2.symm
    refine ⟨g, fun y _ => hg y, fun y hy => ?_, fun y hy L hL v h0 h1 hLv => ?_⟩
    · obtain ⟨k, hk, hgk, -⟩ := key y hy
      refine (contMDiffWithinAt_iff_target (I' := I)).2 ⟨hcont y hy, ?_⟩
      exact hk.contMDiffAt.contMDiffWithinAt.congr_of_eventuallyEq hgk (hgk.self_of_nhdsWithin hy)
    · obtain ⟨k, hk, hgk, hinj⟩ := key y hy
      refine hinj v h0 h1 ?_
      let L₁ : (Fin T.numVertices → ℝ) →L[ℝ] G := L
      have hL₁ : HasFDerivWithinAt (extChartAt I (g y) ∘ g) L₁ (closedFace s) y := by
        have hL' := hL.2
        simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
          PartialEquiv.refl_coe, Function.comp_id, id_eq, modelWithCornersSelf_coe, range_id,
          preimage_id, inter_univ] at hL'
        exact hL'
      have hk₁ : HasFDerivWithinAt (extChartAt I (g y) ∘ g) (fderiv ℝ k y) (closedFace s) y :=
        (hk.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq hgk
          (hgk.self_of_nhdsWithin hy)
      have hLk : ∀ z ∈ closedFace s, L₁ (z - y) = fderiv ℝ k y (z - y) := fun z hz =>
        TriangulationB.fderiv_eq_on_common hL₁ hk₁ (fun _ _ => rfl) hy hy (by rwa [add_sub_cancel])
          (by rwa [add_sub_cancel])
      -- the barycentre can be moved in the direction `v`
      obtain ⟨c, hc, hc0⟩ : ∃ c : ℝ, m.1 + c • v ∈ closedFace s ∧ 0 < c := by
        have hev : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ i ∈ s, 0 ≤ m.1 i + (c • v) i :=
          (eventually_all_finset s).2 fun i hi => eventually_nhdsWithin_of_eventually_nhds
            (((continuous_const.add (continuous_id.mul continuous_const)).tendsto (0 : ℝ)
              |>.eventually_const_lt (by simpa using hmpos i hi)).mono fun c hc => le_of_lt hc)
        obtain ⟨c, hc, hc0⟩ := (hev.and self_mem_nhdsWithin).exists
        exact ⟨c, TriangulationB.add_mem_closedFace hm (fun i hi => by simp [h0 i hi])
          (by simp [← Finset.mul_sum, h1]) hc, hc0⟩
      have h2 := hLk _ hc
      rw [add_sub_right_comm, map_add, map_add, hLk _ hm, add_right_inj, map_smul, map_smul] at h2
      exact (smul_right_injective G hc0.ne' h2).symm.trans hLv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : SpaceTriangulation M E}
  {Φ : Fin T.numVertices → E}

/-- **The two notions of a smooth triangulation agree.**  If a triangulation by an abstract complex
and one by a geometric complex are the same up to placing the vertices, then the first is smooth
exactly when the second is. -/
theorem isOfClass_iff_isSmooth (h : FiniteTriangulations.Agree T S Φ) :
    T.IsOfClass I ∞ ↔ S.IsSmooth I := by
  classical
  rw [isOfClass_iff]
  let P : (Fin T.numVertices → ℝ) →L[ℝ] E :=
    LinearMap.toContinuousLinearMap (Fintype.linearCombination ℝ Φ)
  have hP : ∀ y, P y = ∑ i, y i • Φ i := fun _ => rfl
  let φ : S.complex.space → M := fun z => S.homeo z
  have hφ : ∀ (z : S.complex.space) (w : T.complex.stdRealization), P w = z →
      φ z = T.toHomeomorph w := fun z w hz => h.homeo_eq w z hz.symm
  constructor
  · intro hT t ht x hx
    obtain ⟨s, hs, hst⟩ := (h.isPlacement.2 t).1 ht
    rw [hst] at hx ⊢
    obtain ⟨y, hy, hyx⟩ := (mem_convexHull_iff h.isPlacement).1 hx
    obtain ⟨k, U, hU, hk, hkT, hinj⟩ := hT s hs ⟨y, closedFace_subset_realization _ hs hy⟩ hy
    obtain ⟨q, hq⟩ := exists_coordinates h.isPlacement hs
    let Q : E → Fin T.numVertices → ℝ := fun z => y + q (z - x)
    have hQ : ContDiff ℝ ∞ Q :=
      contDiff_const.add (q.contDiff.comp (contDiff_id.sub contDiff_const))
    have hQx : Q x = y := by simp [Q]
    have hQP : ∀ w ∈ closedFace s, Q (P w) = w := fun w hw => by
      have : P w - x = ∑ i, (w - y) i • Φ i := by
        rw [← hP, map_sub, hP y, hyx]
      simp only [Q]
      rw [this, hq (w - y) (fun i hi => by simp [hw.2 i hi, hy.2 i hi])
        (by simp [Finset.sum_sub_distrib, hw.1.2, hy.1.2]), add_sub_cancel]
    refine ⟨k ∘ Q, Q ⁻¹' U, hQ.continuous.continuousAt.preimage_mem_nhds (hQx ▸ hU),
      hk.comp hQ.contDiffOn fun z hz => hz, fun z hz => ?_, fun v hv hv0 => ?_⟩
    · obtain ⟨w, hw, hwz⟩ := (mem_convexHull_iff h.isPlacement).1 hz.2
      have hQz : Q z = w := by rw [← hwz, ← hP, hQP w hw]
      have := hkT ⟨w, closedFace_subset_realization _ hs hw⟩ ⟨hQz ▸ hz.1, hw⟩
      rw [← hφ x ⟨y, closedFace_subset_realization _ hs hy⟩ hyx,
        ← hφ z ⟨w, closedFace_subset_realization _ hs hw⟩ hwz] at this
      rw [Function.comp_apply, hQz]
      exact this
    · obtain ⟨w, h0, h1, rfl⟩ := mem_vectorSpan_iff.1 hv
      have hD : HasFDerivAt Q q x := by
        have : Q = fun z => y - q x + q z := funext fun z => by simp only [Q, map_sub]; abel
        rw [this]
        exact q.hasFDerivAt.const_add _
      have hkD : HasFDerivAt k (fderiv ℝ k y) (Q x) := by
        rw [hQx]
        exact ((hk.contDiffAt hU).differentiableAt (by simp)).hasFDerivAt
      rw [(hkD.comp (x : E) hD).fderiv, ContinuousLinearMap.comp_apply, hq w h0 h1] at hv0
      simp [hinj w h0 h1 hv0]
  · intro hS s hs y hy
    have ht : s.image Φ ∈ S.complex.faces := (h.isPlacement.2 _).2 ⟨s, hs, Finset.coe_image⟩
    have hmem : ∀ w ∈ closedFace s, P w ∈ convexHull ℝ (s.image Φ : Set E) := fun w hw => by
      rw [Finset.coe_image]
      exact (mem_convexHull_iff h.isPlacement).2 ⟨w, hw, rfl⟩
    have hspace : ∀ w ∈ closedFace s, P w ∈ S.complex.space := fun w hw =>
      SimplicialComplex.convexHull_subset_space ht (hmem w hw)
    obtain ⟨g, U, hU, hg, hgS, hinj⟩ := hS _ ht ⟨P y, hspace y hy⟩ (hmem y hy)
    obtain ⟨q, hq⟩ := exists_coordinates h.isPlacement hs
    refine ⟨g ∘ P, P ⁻¹' U, P.continuous.continuousAt.preimage_mem_nhds hU,
      hg.comp P.contDiff.contDiffOn fun z hz => hz, fun w hw => ?_, fun v h0 h1 hv => ?_⟩
    · rw [← hφ ⟨P y, hspace y hy⟩ y rfl, ← hφ ⟨P w, hspace w hw.2⟩ w rfl]
      exact hgS ⟨P w, hspace w hw.2⟩ ⟨hw.1, hmem w hw.2⟩
    · have hgD : HasFDerivAt g (fderiv ℝ g (P y)) (P y) :=
        ((hg.contDiffAt hU).differentiableAt (by simp)).hasFDerivAt
      rw [(hgD.comp (y : Fin T.numVertices → ℝ) P.hasFDerivAt).fderiv,
        ContinuousLinearMap.comp_apply] at hv
      have := hinj (P v) (by
        rw [Finset.coe_image]
        exact mem_vectorSpan_iff.2 ⟨v, h0, h1, rfl⟩) hv
      rw [← hq v h0 h1, ← hP, this, map_zero]

/-- The conditions of Munkres on the two triangulations agree. -/
theorem isSmoothImmersion_iff_isImmersion [BoundarylessManifold I M] [WeaklyLocallyCompactSpace M]
    (h : FiniteTriangulations.Agree T S Φ) :
    Checks.IsSmoothImmersion I T ↔ Checks.WhiteheadTriangulation.IsImmersion I S := by
  rw [← Checks.isOfClass_iff_isSmoothImmersion, isOfClass_iff_isSmooth h,
    Checks.WhiteheadTriangulation.isSmooth_iff_isImmersion]

end SharedLemmasB.SmoothTriangulations
