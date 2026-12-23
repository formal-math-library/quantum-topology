/-
Every smooth multicurve of a surface is isotopic to the image of a normal curve of an ideal
triangulation of the complement of finitely many points.
-/
import Canon.Lemmas.QuantumTrace.Reindex.SkeinTrivial
import Canon.Lemmas.Skein.FillPunctures.Push
import Canon.Lemmas.Surface.ClosedTriangulation
import Canon.Lemmas.Surface.NormalCurve.Exists
import Canon.Lemmas.Surface.NormalCurve.SubSystem

/-!
# Normal lifts of the multicurves of a surface with filled punctures

Let `S` be an oriented surface without boundary, `U` an open subset whose complement is finite
and `lam` a smooth ideal triangulation of `U`.  Every smooth multicurve `C` of `S` is isotopic
in `S` to the image of a subset of `U` in normal position for `lam`, and this image is again a
smooth multicurve of `S`: the curves of `C` are pushed off the complement of `U` by an isotopy
of `S`, made transverse to the edges in `U`, and their returning pieces are removed in `U`; all
these moves keep the free homotopy classes of the curves in `S`, hence the isotopy class of the
multicurve.  A curve of the result meets an edge, since a curve of `U` which meets no edge is
null-homotopic.

## Main results

* `Surface.interior_iUnion_range_eq_empty`: the union of the curves of a curve system of a
  surface without boundary has empty interior.
* `Surface.IdealTriangulation.IsNormalCurve.exists_smoothIsotopic_image_val`: the normal lift of
  a smooth multicurve.
* `Surface.IsSmoothClosedTriangulation.exists_isNormalCurve_smoothIsotopic`: the same for the
  ideal triangulation of the complement of the vertices of a triangulation by closed triangles.
-/

open scoped Manifold ContDiff
open TopologicalSpace Set

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*}

/-- The union of the curves of a curve system of a surface without boundary has empty
interior. -/
theorem interior_iUnion_range_eq_empty [T2Space S] [BoundarylessManifold (𝓡∂ 2) S] {n : ℕ}
    {γ : Fin n → ℝ → S} (hγ : IsCurveSystem γ) : interior (⋃ i, range (γ i)) = ∅ := by
  classical
  have key : ∀ s : Finset (Fin n), interior (⋃ i ∈ s, range (γ i)) = ∅ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s _ ih =>
      rw [Finset.set_biUnion_insert, union_comm,
        interior_union_isClosed_of_interior_empty
          (isClosed_biUnion_finset fun i _ =>
            (Function.Periodic.compact_of_continuous (hγ.periodic i) one_ne_zero
              (hγ.contMDiff i).continuous).isClosed)
          (Manifold.interior_range_eq_empty_of_contMDiff
            (by rw [finrank_euclideanSpace_fin]; norm_num) (hγ.contMDiff a)), ih]
  have h := key Finset.univ
  simpa using h

namespace IdealTriangulation

/-- **The normal lift of a smooth multicurve.**  Let `S` be an oriented surface without
boundary, `U` an open subset with finite complement and `lam` a smooth ideal triangulation of
`U`.  Every smooth multicurve `C` of `S` is isotopic in `S` to the image of a subset `C₁` of `U`
in normal position for `lam`; this image is a smooth multicurve of `S`. -/
theorem IsNormalCurve.exists_smoothIsotopic_image_val [T2Space S]
    [BoundarylessManifold (𝓡∂ 2) S] (o : Manifold.Orientation (𝓡∂ 2) S) {U : Opens S}
    (hU : ((U : Set S)ᶜ).Finite) {lam : IdealTriangulation U F E}
    (h : lam.IsSmooth (𝓡∂ 2) (o.restrictOpens U)) {C : Set S} (hC : IsSmoothMulticurve C) :
    ∃ (C₁ : Set U) (k₁ : E → ℤ), lam.IsNormalCurve C₁ k₁ ∧
      IsSmoothMulticurve (Subtype.val '' C₁ : Set S) ∧
      SmoothIsotopic C (Subtype.val '' C₁ : Set S) := by
  obtain ⟨n, γ₀, hγ₀, rfl⟩ := hC.exists_isCurveSystem
  -- the curves are pushed off the complement of `U`
  obtain ⟨G, hG, -, hGs, hG0, hGV⟩ := exists_isotopy_forall_apply_notMem o
    hC.isCompact.isClosed (interior_iUnion_range_eq_empty hγ₀) hU
  let φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S :=
    ⟨(G 1).symm.toEquiv, contMDiff_symm_of_mem_diffeoGroup (hG 1),
      contMDiff_of_mem_diffeoGroup (hG 1)⟩
  have hφ : ∀ x, φ x = (G 1).symm x := fun _ => rfl
  have hmem : ∀ i t, φ (γ₀ i t) ∈ U := by
    intro i t
    by_contra hn
    refine hGV _ hn (mem_iUnion.2 ⟨i, t, ?_⟩)
    rw [hφ, Homeomorph.apply_symm_apply]
  have hγ₁ : IsCurveSystem fun i t => (⟨φ (γ₀ i t), hmem i t⟩ : U) :=
    IsCurveSystem.of_coe_opens (hγ₀.comp_diffeomorph φ)
  have hH₁ : ∀ i, LoopHomotopic (γ₀ i) fun t => φ (γ₀ i t) := fun i => by
    refine ⟨fun p => (G p.1).symm (γ₀ i p.2), ?_, fun t => ?_, fun t => rfl, fun u t => ?_⟩
    · exact hGs.continuous.comp
        (continuous_fst.prodMk ((hγ₀.contMDiff i).continuous.comp continuous_snd))
    · show (G 0).symm (γ₀ i t) = γ₀ i t
      rw [hG0]
      rfl
    · show (G u).symm (γ₀ i (t + 1)) = (G u).symm (γ₀ i t)
      rw [hγ₀.periodic i t]
  -- in `U`: transverse to the edges, then without returning pieces
  obtain ⟨γ₂, hγ₂, ht₂, hH₂⟩ := exists_isEdgeTransverse_loopHomotopic h hγ₁
  obtain ⟨γ₃, hγ₃, ht₃, hr₃, hH₃⟩ := exists_hasNoReturn_loopHomotopic h hγ₂ ht₂
  have hH : ∀ i, LoopHomotopic (γ₀ i) fun t => (γ₃ i t : S) := fun i =>
    (hH₁ i).trans (((hH₂ i).trans (hH₃ i)).comp continuous_subtype_val)
  obtain ⟨hmc, hiso⟩ := hγ₀.smoothIsotopic_of_homotopic o hγ₃.coe_opens hC hH
  refine ⟨⋃ i, range (γ₃ i), fun e => (((⋃ i, range (γ₃ i)) ∩ lam.edgeSet e).ncard : ℤ),
    ⟨n, γ₃, ⟨hγ₃, fun i => ?_, ht₃, hr₃⟩, rfl, fun e => rfl⟩, ?_, ?_⟩
  · -- a curve which meets no edge is null-homotopic in `U`, hence in `S`
    by_contra hne
    push Not at hne
    obtain ⟨x, hx⟩ := exists_nullHomotopy_of_forall_notMem_edgeSet (lam := lam)
      (hγ₃.contMDiff i).continuous (hγ₃.periodic i) hne
    exact hγ₃.coe_opens.not_nullHomotopic o hmc i x (hx.comp continuous_subtype_val)
  · rw [image_val_iUnion_range]
    exact hmc
  · rw [image_val_iUnion_range]
    exact hiso

end IdealTriangulation

/-- **The normal lift of a smooth multicurve of a triangulated closed surface.**  Let `T` be a
triangulation of the oriented surface `S` without boundary by closed triangles and `lam` the
smooth ideal triangulation of the complement `U` of its vertices.  Every smooth multicurve of
`S` is isotopic in `S` to the image of a subset of `U` in normal position for `lam`; this image
is a smooth multicurve of `S`. -/
theorem IsSmoothClosedTriangulation.exists_isNormalCurve_smoothIsotopic [T2Space S]
    [BoundarylessManifold (𝓡∂ 2) S] {o : Manifold.Orientation (𝓡∂ 2) S} {V : Set S}
    {T : PuncturedIdealTriangulation S V F E} {U : Opens S} {lam : IdealTriangulation U F E}
    (hT : IsSmoothClosedTriangulation o T lam) {C : Set S} (hC : IsSmoothMulticurve C) :
    ∃ (C₁ : Set U) (k₁ : E → ℤ), lam.IsNormalCurve C₁ k₁ ∧
      IsSmoothMulticurve (Subtype.val '' C₁ : Set S) ∧
      SmoothIsotopic C (Subtype.val '' C₁ : Set S) := by
  refine IdealTriangulation.IsNormalCurve.exists_smoothIsotopic_image_val o ?_ hT.isSmooth hC
  rw [hT.coe_eq, compl_compl]
  exact T.finite_punctures

end Surface
