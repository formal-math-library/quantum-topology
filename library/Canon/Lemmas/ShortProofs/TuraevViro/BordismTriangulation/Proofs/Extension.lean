/-
A triangulation of the boundary of a three-manifold extends over the manifold.
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Existence.EmbeddedBoundary
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Proofs.BoundarySmoothing

/-!
# Extending a triangulation of the boundary

A triangulation of the boundary of a compact topological three-manifold extends to one of the
manifold, with the order of its vertices kept, the boundary a full subcomplex and every point
kept, and of class `C¹` in some smooth structure.

Route: in the smooth structure adapted to the triangulation it is of class `C¹` on the boundary,
so Whitehead's triangulation relative to the boundary applies.

## Main results

* `ShortProofs.TuraevViroExtended.exists_triangulation_of_smoothSimplices`: smooth manifolds of
  every dimension.
* `ShortProofs.TuraevViroExtended.exists_triangulation_extending`
-/

open Set Filter Topology Function AbstractSimplicialComplex
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- Two derivatives within a closed face agree on its directions. -/
theorem hasFDerivWithinAt_closedFace_eq {ι : Type*} [Fintype ι] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : (ι → ℝ) → F} {s : Finset ι} {y : ι → ℝ}
    (hy : y ∈ closedFace s) {L L' : (ι → ℝ) →L[ℝ] F}
    (h : HasFDerivWithinAt f L (closedFace s) y) (h' : HasFDerivWithinAt f L' (closedFace s) y)
    {v : ι → ℝ} (hv : ∀ i ∉ s, v i = 0) (hv1 : ∑ i, v i = 0) : L v = L' v := by
  classical
  have hline : ∀ a ∈ s, L (Pi.single a 1 - y) = L' (Pi.single a 1 - y) := by
    intro a ha
    have hc : HasDerivWithinAt (fun τ : ℝ => y + τ • (Pi.single a 1 - y)) (Pi.single a 1 - y)
        (Icc 0 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single a 1 - y)).const_add y
        |>.hasDerivWithinAt (s := Icc (0 : ℝ) 1)
    have hmaps : MapsTo (fun τ : ℝ => y + τ • (Pi.single a 1 - y)) (Icc 0 1) (closedFace s) :=
      fun τ hτ => (convex_closedFace s).add_smul_sub_mem hy (single_mem_closedFace ha) hτ
    exact (uniqueDiffOn_Icc one_pos 0 ⟨le_rfl, zero_le_one⟩).eq_deriv _
      (h.comp_hasDerivWithinAt_of_eq 0 hc hmaps (by simp))
      (h'.comp_hasDerivWithinAt_of_eq 0 hc hmaps (by simp))
  have hv' : v = ∑ a ∈ s, v a • (Pi.single a 1 - y) := by
    have hs : ∑ a ∈ s, v a = 0 := by
      rw [← hv1]
      exact Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hv i hi
    funext i
    by_cases hi : i ∈ s
    · simp [Finset.sum_apply, Pi.single_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hs, hi]
    · simp [Finset.sum_apply, Pi.single_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hs, hi, hv i hi]
  rw [hv', map_sum, map_sum]
  exact Finset.sum_congr rfl fun a ha => by rw [map_smul, map_smul, hline a ha]

variable {X : Type} [TopologicalSpace X]

variable {n : ℕ}

open Manifold.BoundaryStatement in
/-- A triangulation of the boundary with smooth immersed simplices in the manifold is of class
`C¹` in the boundary. -/
theorem isOfClass_boundary [ChartedSpace (EuclideanHalfSpace (n + 1)) X]
    [IsManifold (𝓡∂ (n + 1)) ∞ X] (TY : TriangulationB ((𝓡∂ (n + 1)).boundary X))
    (hH : ∀ s ∈ TY.faces, ∀ y : TY.complex.stdRealization,
      (y : Fin TY.numVertices → ℝ) ∈ closedFace s →
      ∃ H : (Fin TY.numVertices → ℝ) → EuclideanSpace ℝ (Fin (n + 1)),
        ContDiffAt ℝ ∞ H y ∧
        (∀ v, (∀ i ∉ s, v i = 0) → ∑ i, v i = 0 → fderiv ℝ H y v = 0 → v = 0) ∧
        ∀ᶠ y' : TY.complex.stdRealization in 𝓝 y,
          (y' : Fin TY.numVertices → ℝ) ∈ closedFace s →
            extChartAt (𝓡∂ (n + 1)) (TY.toHomeomorph y : X) (TY.toHomeomorph y' : X) = H y') :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) ((𝓡∂ (n + 1)).boundary X) :=
      Manifold.BoundaryChart.boundaryChartedSpace (n + 1) X
    haveI : IsManifold (𝓡 n) ∞ ((𝓡∂ (n + 1)).boundary X) :=
      Manifold.BoundaryChart.isManifold_boundary (n + 1) X
    TY.IsOfClass (𝓡 n) 1 := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin n)) ((𝓡∂ (n + 1)).boundary X) :=
    Manifold.BoundaryChart.boundaryChartedSpace (n + 1) X
  have hcs := Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace (n + 1) X
  have : IsManifold (𝓡 n) ∞ ((𝓡∂ (n + 1)).boundary X) :=
    Manifold.BoundaryChart.isManifold_boundary (n + 1) X
  refine ⟨le_rfl, fun s hs => ?_⟩
  obtain ⟨a, ha⟩ := TY.nonempty_of_mem s hs
  classical
  set R := TY.complex.stdRealization
  have hR : closedFace s ⊆ R := fun y hy => mem_iUnion₂.2 ⟨s, hs, hy⟩
  have : Nonempty ((𝓡∂ (n + 1)).boundary X) :=
    ⟨TY.toHomeomorph ⟨Pi.single a 1, hR (single_mem_closedFace ha)⟩⟩
  let g : (Fin TY.numVertices → ℝ) → (𝓡∂ (n + 1)).boundary X := fun z =>
    if h : z ∈ R then TY.toHomeomorph ⟨z, h⟩ else Classical.arbitrary _
  have hg : ∀ z (h : z ∈ R), g z = TY.toHomeomorph ⟨z, h⟩ := fun z h => dif_pos h
  have hgc : ContinuousOn g (closedFace s) := ContinuousOn.mono
    (continuousOn_iff_continuous_domRestrict.2 (by
      convert TY.toHomeomorph.continuous using 1
      funext z
      exact hg _ z.2)) hR
  -- the chart of the boundary reads the map as the last two coordinates of a smooth map
  have hchart : ∀ y ∈ closedFace s, ∃ H : (Fin TY.numVertices → ℝ) → EuclideanSpace ℝ (Fin (n + 1)),
      ContDiffAt ℝ ∞ H y ∧
      (∀ v, (∀ i ∉ s, v i = 0) → ∑ i, v i = 0 → fderiv ℝ H y v = 0 → v = 0) ∧
      (∀ᶠ z in 𝓝[closedFace s] y, extChartAt (𝓡 n) (g y) (g z) = dropZero (n + 1) (H z) ∧
        H z 0 = 0) := by
    intro y hy
    obtain ⟨H, hd, hinj, he⟩ := hH s hs ⟨y, hR hy⟩ hy
    refine ⟨H, hd, hinj, ?_⟩
    have hsrc := (hcs.1 (g y)).1
    have hmem : ∀ᶠ z in 𝓝[closedFace s] y,
        (g z : X) ∈ (chartAt (EuclideanHalfSpace (n + 1)) (g y : X)).source :=
      ((continuous_subtype_val.comp_continuousOn hgc).continuousWithinAt hy).eventually
        ((chartAt (EuclideanHalfSpace (n + 1)) (g y : X)).open_source.mem_nhds
          (mem_chart_source _ _))
    have he' : ∀ᶠ z in 𝓝[closedFace s] y,
        extChartAt (𝓡∂ (n + 1)) (g y : X) (g z : X) = H z := by
      have he₁ : ∀ᶠ z in 𝓝[R] y, ∀ h : z ∈ R, z ∈ closedFace s →
          extChartAt (𝓡∂ (n + 1)) (TY.toHomeomorph ⟨y, hR hy⟩ : X) (TY.toHomeomorph ⟨z, h⟩ : X) =
            H z := by
        rw [nhdsWithin_eq_map_subtype_coe (hR hy), eventually_map]
        exact he.mono fun q hq _ hqs => hq hqs
      filter_upwards [he₁.filter_mono (nhdsWithin_mono y hR), self_mem_nhdsWithin] with z hz hzs
      have := hz (hR hzs) hzs
      rwa [← hg y (hR hy), ← hg z (hR hzs)] at this
    filter_upwards [hmem, he'] with z hz hzH
    have hz' : g z ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (g y)).source := hsrc ▸ hz
    refine ⟨?_, ?_⟩
    · show chartAt (EuclideanSpace ℝ (Fin n)) (g y) (g z) = _
      rw [(hcs.1 (g y)).2 (g z) hz', ← hzH]
      rfl
    · rw [← hzH]
      exact (Manifold.BoundaryChartChange.boundaryInChart (n := n + 1) (M := X) (g y : X) (g z : X)
        hz).1 (g z).2
  refine ⟨g, fun y hy => hg _ y.2, fun y hy => ?_, fun y hy L hL v hv hv1 h0 => ?_⟩
  · obtain ⟨H, hd, -, he⟩ := hchart y hy
    rw [contMDiffWithinAt_iff_target]
    refine ⟨hgc.continuousWithinAt hy, contMDiffWithinAt_iff_contDiffWithinAt.2 ?_⟩
    exact (((Manifold.BoundaryChartChange.dropZeroL (n + 1)).contDiff.contDiffAt.comp y
      (hd.of_le (by simp))).contDiffWithinAt).congr_of_eventuallyEq_of_mem
        (he.mono fun z hz => hz.1) hy
  · obtain ⟨H, hd, hinj, he⟩ := hchart y hy
    have hH' := (hd.differentiableAt (by simp)).hasFDerivAt
    have h1 : HasFDerivWithinAt (fun z => extChartAt (𝓡 n) (g y) (g z)) L (closedFace s) y := by
      have := hL.2
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
        PartialEquiv.refl_coe, id_eq, preimage_id_eq, modelWithCornersSelf_coe, range_id,
        inter_univ, Function.comp_id] at this
      exact this
    have h2 : HasFDerivWithinAt (fun z => extChartAt (𝓡 n) (g y) (g z))
        ((Manifold.BoundaryChartChange.dropZeroL (n + 1)).comp (fderiv ℝ H y)) (closedFace s) y :=
      ((Manifold.BoundaryChartChange.dropZeroL (n + 1)).hasFDerivAt.comp y
        hH').hasFDerivWithinAt.congr_of_eventuallyEq (he.mono fun z hz => hz.1)
          (he.self_of_nhdsWithin hy).1
    have h3 : HasFDerivWithinAt (fun z => H z 0)
        ((EuclideanSpace.proj (0 : Fin (n + 1))).comp (fderiv ℝ H y)) (closedFace s) y :=
      ((EuclideanSpace.proj (0 : Fin (n + 1)) :
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).hasFDerivAt.comp y hH').hasFDerivWithinAt
    have h4 : HasFDerivWithinAt (fun z => H z 0) (0 : (Fin TY.numVertices → ℝ) →L[ℝ] ℝ)
        (closedFace s) y :=
      (hasFDerivWithinAt_const (0 : ℝ) y (closedFace s)).congr_of_eventuallyEq
        (he.mono fun z hz => hz.2) (he.self_of_nhdsWithin hy).2
    have hd2 := hasFDerivWithinAt_closedFace_eq hy h1 h2 hv hv1
    have hd0 : fderiv ℝ H y v 0 = 0 := hasFDerivWithinAt_closedFace_eq hy h3 h4 hv hv1
    have hz2 : dropZero (n + 1) (fderiv ℝ H y v) = 0 := hd2.symm.trans h0
    exact hinj v hv hv1 (PiLp.ext fun i => Fin.cases hd0
      (fun i => congrArg (fun w : EuclideanSpace ℝ (Fin n) => w i) hz2) i)

/-- A triangulation of the boundary of a compact manifold with smooth immersed simplices extends to
a triangulation of class `C¹` of the manifold, with the order of the vertices kept, full and
pointwise. -/
theorem exists_triangulation_of_smoothSimplices [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
    {TY : TriangulationB ((𝓡∂ (n + 1)).boundary X)}
    (hH : ∀ s ∈ TY.faces, ∀ y : TY.complex.stdRealization,
      (y : Fin TY.numVertices → ℝ) ∈ closedFace s →
      ∃ H : (Fin TY.numVertices → ℝ) → EuclideanSpace ℝ (Fin (n + 1)),
        ContDiffAt ℝ ∞ H y ∧
        (∀ v, (∀ i ∉ s, v i = 0) → ∑ i, v i = 0 → fderiv ℝ H y v = 0 → v = 0) ∧
        ∀ᶠ y' : TY.complex.stdRealization in 𝓝 y,
          (y' : Fin TY.numVertices → ℝ) ∈ closedFace s →
            extChartAt (𝓡∂ (n + 1)) (TY.toHomeomorph y : X) (TY.toHomeomorph y' : X) = H y') :
    ∃ (T : TriangulationB X) (e : Fin TY.numVertices ↪ Fin T.numVertices),
      T.IsOfClass (𝓡∂ (n + 1)) 1 ∧ (∀ a b, a < b → e a < e b) ∧
        (∀ t, t.map e ∈ T.faces ↔ t ∈ TY.faces) ∧
        ∀ (y : TY.complex.stdRealization) (y' : T.complex.stdRealization),
          (∀ v, (y' : Fin T.numVertices → ℝ) (e v) = (y : Fin TY.numVertices → ℝ) v) →
            T.toHomeomorph y' = TY.toHomeomorph y := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin n)) ((𝓡∂ (n + 1)).boundary X) :=
    Manifold.BoundaryChart.boundaryChartedSpace (n + 1) X
  have : IsManifold (𝓡 n) ∞ ((𝓡∂ (n + 1)).boundary X) :=
    Manifold.BoundaryChart.isManifold_boundary (n + 1) X
  have : CompactSpace ((𝓡∂ (n + 1)).boundary X) :=
    have : CompactSpace TY.complex.stdRealization := inferInstance
    TY.toHomeomorph.compactSpace
  have hj : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ (Subtype.val : (𝓡∂ (n + 1)).boundary X → X) :=
    Manifold.BoundaryChart.contMDiff_subtypeVal (n := n + 1) _
      (Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace (n + 1) X)
  have hjd : ∀ x, Injective (mfderiv (𝓡 n) (𝓡∂ (n + 1))
      (Subtype.val : (𝓡∂ (n + 1)).boundary X → X) x) := fun x => by
    intro v w hvw
    have h := congrArg (fun u => Manifold.BoundaryStatement.dropZero (n + 1)
      (u : EuclideanSpace ℝ (Fin (n + 1)))) hvw
    have key : ∀ u, Manifold.BoundaryStatement.dropZero (n + 1) (mfderiv (𝓡 n) (𝓡∂ (n + 1))
        (Subtype.val : (𝓡∂ (n + 1)).boundary X → X) x u : EuclideanSpace ℝ (Fin (n + 1))) = u :=
      fun u => (congrArg (Manifold.BoundaryStatement.dropZero (n + 1))
        (Manifold.BoundaryChart.mfderiv_subtypeVal (n := n + 1) _
          (Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace (n + 1) X) x u)).trans
        (Manifold.BoundaryChartChange.dropZero_insertZero _)
    exact ((key v).symm.trans h).trans (key w)
  exact Canon.exists_triangulation_of_embeddedBoundary (isOfClass_boundary TY hH) hj
    Subtype.val_injective hjd Subtype.range_coe

/-- **Extending a triangulation of the boundary.** A triangulation of the boundary of a compact
topological three-manifold extends to a triangulation of the manifold of class `C¹` in some
smooth structure, with the order of the vertices kept, full and pointwise. -/
theorem exists_triangulation_extending [CompactSpace X] {Y : Type} [TopologicalSpace Y]
    (hX : TopManifold.IsTopologicalManifold 3 X) (TY : TriangulationB Y) {j : Y → X}
    (hj : IsEmbedding j) (hjb : range j = TopManifold.boundary 3 X) :
    ∃ (cs : ChartedSpace (EuclideanHalfSpace 3) X),
      letI := cs
      ∃ (_ : IsManifold (𝓡∂ 3) ∞ X) (T : TriangulationB X)
        (e : Fin TY.numVertices ↪ Fin T.numVertices),
        T.IsOfClass (𝓡∂ 3) 1 ∧ (∀ a b, a < b → e a < e b) ∧
          (∀ t, t.map e ∈ T.faces ↔ t ∈ TY.faces) ∧
          ∀ (y : TY.complex.stdRealization) (y' : T.complex.stdRealization),
            (∀ v, (y' : Fin T.numVertices → ℝ) (e v) = (y : Fin TY.numVertices → ℝ) v) →
              T.toHomeomorph y' = j (TY.toHomeomorph y) := by
  have := hX.t2Space
  let e₁ : Y ≃ₜ Canon.manifoldBoundary 3 X :=
    hj.toHomeomorph.trans (Homeomorph.setCongr (hjb.trans hX.boundary_eq_other))
  obtain ⟨cs, hcs, hH⟩ := exists_smoothStructure_boundary hX
    (TriangulationB.ofHomeomorph TY.complex (TY.toHomeomorph.trans e₁))
  let := cs
  have hb : Canon.manifoldBoundary 3 X = (𝓡∂ 3).boundary X := Canon.manifoldBoundary_eq_boundary
  let e₂ : Y ≃ₜ (𝓡∂ 3).boundary X := e₁.trans (Homeomorph.setCongr hb)
  let TY₂ := TriangulationB.ofHomeomorph TY.complex (TY.toHomeomorph.trans e₂)
  exact ⟨cs, hcs, exists_triangulation_of_smoothSimplices (TY := TY₂) hH⟩

end ShortProofs.TuraevViroExtended
