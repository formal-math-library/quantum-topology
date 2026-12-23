import Canon.Other.Proofs.Lemmas.Manifold.SurfaceCells.Closed
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceCells.Construction
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceCells.Push
import Canon.Other.Proofs.Lemmas.Topology.CircleFundamentalGroup

/-!
# Fundamental groups of compact surfaces

A compact connected surface, with or without boundary, carries a site net whose core receives a
map homotopic to the identity. So its fundamental group is free, if there is boundary, or a
surface group.

## Main results

* `Canon.SurfaceCells.isFreeGroup_of_not_mem_interior`: with boundary it is free.
* `Canon.SurfaceCells.surfaceGroup_of_forall_mem_interior`: without it is a surface group.
* `Canon.SurfaceCells.isFreeGroup_or_surfaceGroup`: the fundamental group of a compact connected
  surface is free or presented by one standard surface word.
* `Canon.SurfaceCells.isFreeGroup_or_orientableWord`: for an orientable surface it is free or
  presented by a product of commutators.
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Canon.SurfaceCells

variable {E H F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F]

/-- The fundamental group of a compact connected surface with a boundary point is free. -/
theorem isFreeGroup_of_not_mem_interior [T2Space F] [CompactSpace F] [ConnectedSpace F]
    (hE : Module.finrank ℝ E = 2) {y : F} (hy : y ∉ I.interior F) (x : F) :
    IsFreeGroup (FundamentalGroup F x) := by
  have : LocallyPathConnectedSpace F := locallyPathConnectedSpace_of_modelWithCorners I
  have : PathConnectedSpace F := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨h, hh, hint⟩ := exists_homotopic_id_mem_interior (I := I) (M := F)
  obtain ⟨n, Φ, N, -, hemb, hS, hK, hnear, -⟩ :=
    exists_siteNet (I := I) hE (isCompact_range h.continuous) (range_nonempty h)
      (range_subset_iff.2 hint)
  let e : F ≃ₜ N.S := hemb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hS.symm)
  have : PathConnectedSpace N.S := e.surjective.pathConnectedSpace e.continuous
  have he : ∀ z, (e z : EuclideanSpace ℝ (Fin n)) = Φ z := fun z => rfl
  have hKS : N.K ⊆ N.S := hK.trans_subset ((image_subset_range Φ _).trans hS.ge)
  have hfar : ∃ p ∈ N.S, ¬ N.Near 12 p := ⟨Φ y, hS.ge ⟨y, rfl⟩, fun hn => by
    obtain ⟨z, hz, hzy⟩ := hnear _ (hS.ge ⟨y, rfl⟩) hn
    exact hy (hemb.injective hzy ▸ hz)⟩
  let hN : C(N.S, N.K) := ⟨fun z => ⟨(e (h (e.symm z)) : EuclideanSpace ℝ (Fin n)),
    hK.ge ⟨h (e.symm z), ⟨_, rfl⟩, (he _).symm⟩⟩,
    Continuous.subtype_mk
      (continuous_subtype_val.comp (e.continuous.comp (h.continuous.comp e.symm.continuous))) _⟩
  have hhN : ((SiteNet.coreInclusion hKS).comp hN).Homotopic (ContinuousMap.id N.S) := by
    have := ((ContinuousMap.Homotopic.refl (e : C(F, N.S))).comp hh.symm).comp
      (ContinuousMap.Homotopic.refl (e.symm : C(N.S, F)))
    convert this using 1
    · ext z; rfl
    · ext z; simp
  have := SiteNet.isFreeGroup_fundamentalGroup_of_far (x₀ := e.toHomotopyEquiv.toFun x) hKS hfar
    hN hhN
  obtain ⟨c⟩ := e.toHomotopyEquiv.nonempty_fundamentalGroup_mulEquiv x
  exact IsFreeGroup.ofMulEquiv c.symm

/-- The fundamental group of a compact connected surface without boundary is a surface group,
that of a product of commutators if the surface is orientable. -/
theorem surfaceGroup_of_forall_mem_interior [T2Space F] [CompactSpace F] [ConnectedSpace F]
    (hE : Module.finrank ℝ E = 2) (hb : ∀ y, y ∈ I.interior F) (x : F) :
    ((∃ g, Nonempty (FundamentalGroup F x ≃* PresentedGroup {SurfaceWord.orientableWord g})) ∨
      ∃ k, 1 ≤ k ∧
        Nonempty (FundamentalGroup F x ≃* PresentedGroup {SurfaceWord.squaresWord k})) ∧
    (IsSmoothlyOrientable I F →
      ∃ g, Nonempty (FundamentalGroup F x ≃* PresentedGroup {SurfaceWord.orientableWord g})) := by
  have : LocallyPathConnectedSpace F := locallyPathConnectedSpace_of_modelWithCorners I
  have : PathConnectedSpace F := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨n, Φ, N, -, hemb, hS, hK, -, hco⟩ :=
    exists_siteNet (I := I) hE isCompact_univ ⟨x, trivial⟩ fun y _ => hb y
  rw [image_univ, ← hS] at hK
  let e : F ≃ₜ N.S := hemb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hS.symm)
  have : PathConnectedSpace N.S := e.surjective.pathConnectedSpace e.continuous
  obtain ⟨c⟩ := e.toHomotopyEquiv.nonempty_fundamentalGroup_mulEquiv x
  obtain ⟨h₁, h₂⟩ := SiteNet.exists_mulEquiv_surfaceGroup (x₀ := e x) hK
  refine ⟨h₁.imp (fun ⟨g, ⟨f⟩⟩ => ⟨g, ⟨c.trans f⟩⟩)
    fun ⟨k, hk, ⟨f⟩⟩ => ⟨k, hk, ⟨c.trans f⟩⟩, fun ho => ?_⟩
  obtain ⟨g, ⟨f⟩⟩ := h₂ (hco ho)
  exact ⟨g, ⟨c.trans f⟩⟩

/-- The fundamental group of a compact connected surface is free or a surface group, that of a
product of commutators if the surface is orientable. -/
theorem isFreeGroup_or_surfaceGroup_and [T2Space F] [CompactSpace F] [ConnectedSpace F]
    (hE : Module.finrank ℝ E = 2) (x : F) :
    (IsFreeGroup (FundamentalGroup F x) ∨
      (∃ g, Nonempty (FundamentalGroup F x ≃* PresentedGroup {SurfaceWord.orientableWord g})) ∨
      ∃ k, 1 ≤ k ∧
        Nonempty (FundamentalGroup F x ≃* PresentedGroup {SurfaceWord.squaresWord k})) ∧
    (IsSmoothlyOrientable I F → IsFreeGroup (FundamentalGroup F x) ∨
      ∃ g, Nonempty (FundamentalGroup F x ≃* PresentedGroup {SurfaceWord.orientableWord g})) := by
  by_cases hb : ∀ y, y ∈ I.interior F
  · exact (surfaceGroup_of_forall_mem_interior hE hb x).imp Or.inr fun h ho => Or.inr (h ho)
  · push Not at hb
    obtain ⟨y, hy⟩ := hb
    have := isFreeGroup_of_not_mem_interior (I := I) hE hy x
    exact ⟨Or.inl this, fun _ => Or.inl this⟩

variable (I) in
include I in
/-- The fundamental group of a compact connected surface, with or without boundary, is free or
is presented by a product of commutators or by a product of squares. -/
theorem isFreeGroup_or_surfaceGroup [T2Space F] [CompactSpace F] [ConnectedSpace F]
    (hE : Module.finrank ℝ E = 2) (x : F) :
    IsFreeGroup (FundamentalGroup F x) ∨
      (∃ g, Nonempty (FundamentalGroup F x ≃* PresentedGroup {SurfaceWord.orientableWord g})) ∨
      ∃ k, 1 ≤ k ∧
        Nonempty (FundamentalGroup F x ≃* PresentedGroup {SurfaceWord.squaresWord k}) :=
  (isFreeGroup_or_surfaceGroup_and (I := I) hE x).1

/-- The fundamental group of a compact connected orientable surface is free or is presented by a
product of commutators. -/
theorem isFreeGroup_or_orientableWord [T2Space F] [CompactSpace F] [ConnectedSpace F]
    (hE : Module.finrank ℝ E = 2) (ho : IsSmoothlyOrientable I F) (x : F) :
    IsFreeGroup (FundamentalGroup F x) ∨
      ∃ g, Nonempty (FundamentalGroup F x ≃* PresentedGroup {SurfaceWord.orientableWord g}) :=
  (isFreeGroup_or_surfaceGroup_and hE x).2 ho

end Canon.SurfaceCells
