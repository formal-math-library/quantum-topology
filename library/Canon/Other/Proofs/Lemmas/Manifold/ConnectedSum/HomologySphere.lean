import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Existence
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Punctured
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Connected
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability
import Canon.Other.Proofs.Manifold.Casson.Basic

/-!
# Connected sums of homology spheres

A connected sum of two oriented integral homology spheres exists and is one: it is closed,
connected and oriented, and its first homology vanishes because each punctured summand's does
and the two meet in a punctured ball.
-/

noncomputable section

open Set Metric Topology Module
open scoped Manifold ContDiff

namespace Canon

/-- The punctured homology sphere is path connected. -/
theorem pathConnectedSpace_puncturedAt {M : Type*} [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (x : M)
    (h : ({x}ᶜ : Set M).Nonempty) : PathConnectedSpace (puncturedAt (𝓡 3) x) := by
  have hE : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by norm_num : (1 : ℕ) < 3)
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have hc : IsConnected ({x}ᶜ : Set M) := ⟨h, by
    rw [compl_eq_univ_sdiff]
    exact isPreconnected_diff_singleton hE isOpen_univ isPreconnected_univ x⟩
  exact isPathConnected_iff_pathConnectedSpace.1
    (isOpen_compl_singleton.isConnected_iff_isPathConnected.1 hc)

/-- Removing a disc centre keeps the first homology of a homology sphere trivial. -/
theorem subsingleton_firstHomology_puncturedAt {M : Type*} [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {i : EuclideanSpace ℝ (Fin 3) → M} (hi : IsOpenEmbedding i)
    (hM : ∀ x, Subsingleton (AbelianizedFundamentalGroup M x)) (p : puncturedAt (𝓡 3) (i 0)) :
    Subsingleton (AbelianizedFundamentalGroup (puncturedAt (𝓡 3) (i 0)) p) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace ({i 0}ᶜ : Set M) :=
    pathConnectedSpace_puncturedAt (i 0) ⟨p.1, p.2⟩
  exact subsingleton_firstHomology_compl (U := {i 0}ᶜ) (by simp) hi isOpen_compl_singleton rfl
    (fun x hx => by
      obtain ⟨W, hWU, hW, hxW, hsc⟩ := exists_isOpen_isSimplyConnected_subset (𝓡 3) x _
        (isOpen_compl_singleton.mem_nhds hx)
      exact ⟨W, hWU, hW, hxW, hsc⟩) hM p

/-- A connected sum of two integral homology spheres is one. -/
theorem IsOrientedConnectedSumBy.isIntegralHomologySphere {M₁ M₂ M : Type}
    [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [IsManifold (𝓡 3) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] [IsManifold (𝓡 3) ∞ M₂]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o₁ : ManifoldOrientation (𝓡 3) M₁} {o₂ : ManifoldOrientation (𝓡 3) M₂}
    {o : ManifoldOrientation (𝓡 3) M} {i₁ : EuclideanSpace ℝ (Fin 3) → M₁}
    {i₂ : EuclideanSpace ℝ (Fin 3) → M₂} {ψ₁ : puncturedAt (𝓡 3) (i₁ 0) → M}
    {ψ₂ : puncturedAt (𝓡 3) (i₂ 0) → M}
    (h : IsOrientedConnectedSumBy o₁ o₂ o i₁ i₂ ψ₁ ψ₂) (hM₁ : IsIntegralHomologySphere M₁)
    (hM₂ : IsIntegralHomologySphere M₂) : IsIntegralHomologySphere M := by
  have := hM₁.connectedSpace
  have := hM₂.connectedSpace
  have := hM₁.isClosedManifold.t2Space
  have := hM₂.isClosedManifold.t2Space
  have := hM₁.isClosedManifold.compactSpace
  have := hM₂.isClosedManifold.compactSpace
  have := h.t2Space
  have := h.compactSpace
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨e, he⟩ : (ball (0 : EuclideanSpace ℝ (Fin 3)) 1 \ {0}).Nonempty :=
    (isSimplyConnected_ball_diff_zero (by simp) one_pos).nonempty
  have hne₁ : ({i₁ 0}ᶜ : Set M₁).Nonempty :=
    ⟨i₁ e, fun h' => he.2 (h.disc₁.isOpenEmbedding.injective h')⟩
  have hne₂ : ({i₂ 0}ᶜ : Set M₂).Nonempty :=
    ⟨i₂ e, fun h' => he.2 (h.disc₂.isOpenEmbedding.injective h')⟩
  have := pathConnectedSpace_puncturedAt (i₁ 0) hne₁
  have := pathConnectedSpace_puncturedAt (i₂ 0) hne₂
  have hA : IsPathConnected (range ψ₁) := isPathConnected_range h.isOpenEmbedding₁.continuous
  have hB : IsPathConnected (range ψ₂) := isPathConnected_range h.isOpenEmbedding₂.continuous
  have hAB : IsPathConnected (range ψ₁ ∩ range ψ₂) := by
    have heq : range ψ₁ ∩ range ψ₂ = ψ₁ '' (Subtype.val ⁻¹' (i₁ '' (ball 0 1 \ {0}))) := by
      ext x
      constructor
      · rintro ⟨⟨p, rfl⟩, hp⟩
        obtain ⟨v, hv, ev⟩ := (h.mem_range_iff p).1 hp
        exact ⟨p, ⟨v, ⟨hv, fun h0 => p.2 (show (p : M₁) = i₁ 0 by
          rw [← ev, mem_singleton_iff.1 h0])⟩, ev⟩, rfl⟩
      · rintro ⟨p, ⟨v, hv, ev⟩, rfl⟩
        exact ⟨mem_range_self p, (h.mem_range_iff p).2 ⟨v, hv.1, ev⟩⟩
    rw [heq]
    refine IsPathConnected.image (IsInducing.subtypeVal.isPathConnected_iff.2 ?_)
      h.isOpenEmbedding₁.continuous
    convert (isSimplyConnected_ball_diff_zero (E := EuclideanSpace ℝ (Fin 3)) (by simp)
      one_pos).isPathConnected.image h.disc₁.isOpenEmbedding.continuous using 1
    refine Set.image_preimage_eq_of_subset ?_
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨⟨i₁ v, fun h' => hv.2 (h.disc₁.isOpenEmbedding.injective h')⟩, rfl⟩
  have hpc : PathConnectedSpace M := pathConnectedSpace_iff_univ.2
    (h.cover ▸ hA.union hB hAB.nonempty)
  have : ConnectedSpace M := inferInstance
  refine ⟨⟨⟨inferInstance, inferInstance, inferInstance, manifoldInterior_eq_univ_of_chartedSpace⟩,
    inferInstance, isOrientableManifold_of_manifoldOrientation o⟩, fun x => ?_⟩
  exact subsingleton_firstHomology_of_cover h.isOpenEmbedding₁.isOpen_range
    h.isOpenEmbedding₂.isOpen_range (fun y => h.cover.ge (mem_univ y)) hA hB hAB
    (subsingleton_firstHomology_range h.isOpenEmbedding₁.isEmbedding
      (subsingleton_firstHomology_puncturedAt h.disc₁.isOpenEmbedding
        hM₁.subsingleton_firstHomology))
    (subsingleton_firstHomology_range h.isOpenEmbedding₂.isEmbedding
      (subsingleton_firstHomology_puncturedAt h.disc₂.isOpenEmbedding
        hM₂.subsingleton_firstHomology)) x

/-- Any two oriented homology spheres have a connected sum that is an oriented homology sphere. -/
theorem exists_orientedHomologySphere_connectedSum (M N : OrientedHomologySphere) :
    ∃ S : OrientedHomologySphere,
      IsOrientedConnectedSum M.orientation N.orientation S.orientation := by
  have := M.isIntegralHomologySphere.connectedSpace
  have := N.isIntegralHomologySphere.connectedSpace
  obtain ⟨X, t, c, hm, o, c₁, c₂, i₁, i₂, ψ₁, ψ₂, h⟩ := exists_isOrientedConnectedSum (m := 2)
    (I := 𝓡 3) M.orientation N.orientation
    (x₁ := Classical.arbitrary M.carrier) (x₂ := Classical.arbitrary N.carrier)
    BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint
  have := h.t2Space
  have := h.compactSpace
  exact ⟨⟨{ carrier := X, orientation := o },
    h.isIntegralHomologySphere M.isIntegralHomologySphere N.isIntegralHomologySphere⟩,
    c₁, c₂, i₁, i₂, ψ₁, ψ₂, h⟩

end Canon
