/-
Planar spaces are surfaces.
-/
import Canon.Lemmas.PlanarSpace.CellExtension
import Canon.Lemmas.PlanarSpace.Mesh
import Canon.Lemmas.PlanarSpace.PlaneCells
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Charts of planar spaces

Every point of a planar space has an open neighbourhood homeomorphic to an open subset of the plane
(`Jordan.IsPlanar.exists_openPartialHomeomorph`): the inside of a small Jordan curve about the
point, which is homeomorphic to the inside of the unit circle.
-/

open Set Metric Topology

namespace Jordan

variable {Z : Type*} [MetricSpace Z] [ConnectedSpace Z] [LocallyPathConnectedSpace Z]
  [LocallyCompactSpace Z] [Nontrivial Z]

/-- **The cells of a planar space are discs.** The cell of a Jordan curve is homeomorphic to the
cell of the unit circle, and the inside of the curve to the inside of the circle. -/
theorem IsPlanar.exists_isEmbedding (hZ : IsPlanar Z) {o : Z} {C : Set Z} (hC : BoundsCell o C) :
    ∃ f : insideFrom o C → ℂ, IsOpenEmbedding f := by
  obtain ⟨γ, hγ, hγi, hγC⟩ := hC.1
  let e : Circle → ℂ := fun z => z
  have hec : Continuous e := continuous_subtype_val
  have hei : Function.Injective e := Subtype.val_injective
  have hS : IsJordanCurve (range e) := ⟨e, hec, hei, rfl⟩
  -- a homeomorphism of the curve onto the unit circle
  have hinv : ∀ z, Function.invFunOn γ univ (γ z) = z := fun z =>
    hγi.injOn.leftInvOn_invFunOn (mem_univ z)
  have h₀c : ContinuousOn (e ∘ Function.invFunOn γ univ) C := by
    have h := continuousOn_invFunOn isCompact_univ hγ.continuousOn hγi.injOn
    rw [image_univ, hγC] at h
    exact hec.comp_continuousOn h
  have h₀i : InjOn (e ∘ Function.invFunOn γ univ) C := by
    rw [← hγC]
    rintro _ ⟨z, rfl⟩ _ ⟨w, rfl⟩ h
    simp only [Function.comp_apply, hinv] at h
    rw [hei h]
  have h₀m : (e ∘ Function.invFunOn γ univ) '' C = range e := by
    rw [← hγC, ← range_comp]
    exact congrArg range (funext fun z => congrArg e (hinv z))
  obtain ⟨H, hHc, hHi, hHm, hHC⟩ := (hZ.isCellSystem o).exists_homeomorph isCellSystem_plane
    (fun K hK ε hε => hZ.divisibleOf hK hε) (fun K hK ε hε => divisibleOf_plane hK hε) hC hS h₀c
    h₀i h₀m
  -- its restriction to the inside
  have hemb : IsEmbedding ((insideFrom o C ∪ C).domRestrict H) := by
    have : CompactSpace (insideFrom o C ∪ C : Set Z) := isCompact_iff_compactSpace.1 hC.2.2
    exact (hHc.domRestrict.isClosedEmbedding (injOn_iff_injective.1 hHi)).isEmbedding
  refine ⟨fun z => H z, (hemb.comp (IsEmbedding.inclusion subset_union_left)), ?_⟩
  have hrange : range (fun z : insideFrom o C => H z) = inside (range e) := by
    have h1 : H '' C = range e := (image_congr hHC).trans h₀m
    have h2 : range (fun z : insideFrom o C => H z) = H '' insideFrom o C := by
      rw [← image_eq_range]
    rw [h2]
    have h3 : H '' insideFrom o C ∪ range e = inside (range e) ∪ range e := by
      rw [← hHm, image_union, h1]
    refine Subset.antisymm (fun z hz => ?_) fun z hz => ?_
    · refine (h3.subset (Or.inl hz)).resolve_right fun h => ?_
      rw [← h1] at h
      obtain ⟨x, hx, rfl⟩ := hz
      obtain ⟨y, hy, hxy⟩ := h
      have := hHi (Or.inr hy) (Or.inl hx) hxy
      exact hx (Or.inl (this ▸ hy))
    · exact (h3.superset (Or.inl hz)).resolve_right fun h => hz.1 h
  rw [hrange]
  exact hS.isOpen_inside

/-- **Planar spaces are surfaces.** Every point of a planar space has a chart to the plane. -/
theorem IsPlanar.exists_openPartialHomeomorph (hZ : IsPlanar Z) (x : Z) :
    ∃ c : OpenPartialHomeomorph Z (EuclideanSpace ℝ (Fin 2)), x ∈ c.source := by
  obtain ⟨o, ho⟩ := exists_ne x
  obtain ⟨ε, hε, hcpt⟩ := exists_isCompact_closedBall x
  obtain ⟨C, hC, hoC, hxC, hCε⟩ := hZ.exists_isJordanCurve_cellFrom_subset ho.symm hε
  have hCc : IsClosed C := (isCompact_of_isJordanCurve hC).isClosed
  have hB : BoundsCell o C := by
    exact ⟨hC, hoC, hcpt.of_isClosed_subset (isClosed_cellFrom hCc)
      (hCε.trans ball_subset_closedBall)⟩
  obtain ⟨f, hf⟩ := hZ.exists_isEmbedding hB
  have hU : IsOpen (insideFrom o C) := isOpen_insideFrom hCc
  have : Nonempty (insideFrom o C) := ⟨⟨x, hxC⟩⟩
  refine ⟨(hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).symm.trans
    ((hf.toOpenPartialHomeomorph f).transHomeomorph
      Complex.orthonormalBasisOneI.repr.toHomeomorph), ?_⟩
  simpa using hxC

end Jordan
