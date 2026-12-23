/-
Isotopies of the closed components of a surface.
-/
import Canon.Bridge.Proofs.Manifold.HomotopicOrientation
import Canon.Bridge.Proofs.Surface.PunctureNormal.ClosedIsotopy
import Canon.Lemmas.BordismPresentation.ModularFunctor.HomeomorphPreservesAt
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Homotopic
import Canon.Lemmas.Links.Proofs.Surface.PseudoAnosov
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Lemmas.StatementNotions.OpenModuli.BijectiveFamily
import Canon.Manifold.ModelChangeEuclidean

/-!
# Isotopies of closed components

On a component without boundary of a compact oriented surface, a diffeomorphism that is homotopic to
the identity is smoothly isotopic to it.

## Main results

* `Surface.exists_move_of_closed_component`.
-/

open Set Function Filter Topology TopologicalSpace Manifold
open StableMappingClass.EarleEells StatementNotions.OpenModuli
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Surface

/-- On a closed surface, a diffeomorphism that is homotopic to the identity is the end of a smooth
family of diffeomorphisms. -/
theorem exists_move_of_closed {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    (o : Manifold.Orientation (𝓡 2) X) {φ : X ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ X}
    (h : (φ.toHomeomorph : C(X, X)).Homotopic (ContinuousMap.id X)) :
    ∃ A : Move (𝓡 2) ℝ X, (∀ x, A.toFun (0, x) = x) ∧ ∀ x, A.toFun (1, x) = φ x := by
  obtain ⟨g, hg⟩ := Published.Links.PseudoAnosov.exists_isOfType o
  have hφ : φ.toHomeomorph ∈ homeoGroup o (∅ : Set X) := mem_homeoGroup_empty
    ((homeoGroup o (∅ : Set X)).one_mem.1.of_homotopic (m := 1) le_rfl h.symm)
  obtain ⟨K, hK, hKs, hK0, hK1⟩ := ((⟨o, hg⟩ : ClosedOriented X g).smoothIsotopicThrough_one
    (f := φ.toHomeomorph) ⟨⟨⟨φ.contMDiff, φ.symm.contMDiff, fun x =>
      BordismPresentation.ModularFunctor.preservesAt_of_homeomorphPreserves hφ.1
        BoundarylessManifold.isInteriorPoint (φ.mdifferentiable (by simp) x)
        (φ.mfderivToContinuousLinearEquiv (by simp) x).injective⟩, hφ.2.1⟩, hφ.2.2⟩
    fun _ => (BordismPresentation.isotopicThrough_one_of_homotopic
      (⟨o, hg⟩ : ClosedOriented X g) hφ h).mono_group fun _ _ => Subgroup.mem_top _).symm
  obtain ⟨A, hA⟩ := exists_move_of_bijective hKs isCompact_univ
    (fun _ x hx => (hx (mem_univ x)).elim) (fun t => (K t).bijective)
    fun t x => ((hK t).1.1.2.2 x).bijective_mfderiv.1
  exact ⟨A, fun x => (congrFun hA _).trans (DFunLike.congr_fun hK0 x),
    fun x => (congrFun hA _).trans (DFunLike.congr_fun hK1 x)⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S] [T2Space S]

/-- **Closed components.** On a component without boundary, a diffeomorphism that is homotopic to
the identity is smoothly isotopic to it. -/
theorem exists_move_of_closed_component (o : Manifold.Orientation (𝓡∂ 2) S)
    {φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S} {F : I × S → S} (hF : Continuous F) (h0 : ∀ x, F (0, x) = x)
    (h1 : ∀ x, F (1, x) = φ x) {x : S}
    (hx : Disjoint (connectedComponent x) ((𝓡∂ 2).boundary S)) :
    ∃ A : Move (𝓡∂ 2) ℝ S, (∀ y, A.toFun (0, y) = y) ∧
      (∀ y ∈ connectedComponent x, A.toFun (1, y) = φ y) ∧
      ∀ t, ∀ y ∉ connectedComponent x, A.toFun (t, y) = y := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  let C : Opens S := ⟨connectedComponent x, isOpen_connectedComponent⟩
  have : CompactSpace C := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace C := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have : BoundarylessManifold (𝓡∂ 2) C := ⟨fun y => by
    rw [(𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val,
      (𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint]
    exact fun hy => hx.le_bot ⟨y.2, hy⟩⟩
  -- the component, with charts in the plane
  let X := OverEuclidean 2 C
  let e : X ≃ₘ^∞⟮𝓡 2, 𝓡∂ 2⟯ C := (OverEuclidean.diffeomorph 2 C ∞).symm
  have : T2Space X := e.symm.toHomeomorph.t2Space
  have : CompactSpace X := e.toHomeomorph.symm.compactSpace
  have : ConnectedSpace X := e.toHomeomorph.symm.surjective.connectedSpace e.symm.continuous
  -- the homotopy keeps the component
  have hmem : ∀ t y, F (t, y) ∈ C ↔ y ∈ C := fun t y => by
    have h2 : F (t, y) ∈ connectedComponent y :=
      (isPreconnected_range (hF.comp (continuous_id.prodMk continuous_const))
        |>.subset_connectedComponent ⟨0, h0 y⟩) ⟨t, rfl⟩
    show F (t, y) ∈ connectedComponent x ↔ y ∈ connectedComponent x
    rw [← connectedComponent_eq_iff_mem, ← connectedComponent_eq_iff_mem, connectedComponent_eq h2]
  have himg : φ '' C = C := by
    refine Subset.antisymm (image_subset_iff.2 fun y hy => ?_) fun y hy =>
      ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
    · rw [mem_preimage, ← h1]
      exact (hmem 1 y).2 hy
    · exact (hmem 1 _).1 (by rwa [h1, φ.apply_symm_apply])
  obtain ⟨d, hd⟩ : ∃ d : C ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ C, ∀ y : C, (d y : S) = φ y :=
    exists_diffeomorph_opens (fun y _ => φ.isLocalDiffeomorph y) φ.injective.injOn himg
  have h : (((e.trans d).trans e.symm).toHomeomorph : C(X, X)).Homotopic (ContinuousMap.id X) := by
    refine ContinuousMap.Homotopic.symm ⟨⟨⟨fun w => e.symm ⟨F (w.1, e w.2), (hmem _ _).2 (e w.2).2⟩,
      e.symm.continuous.comp ((hF.comp (continuous_fst.prodMk (continuous_subtype_val.comp
        (e.continuous.comp continuous_snd)))).subtype_mk _)⟩, fun z => ?_, fun z => ?_⟩⟩
    · exact (congrArg e.symm (Subtype.ext (h0 _))).trans (e.symm_apply_apply z)
    · exact congrArg e.symm (Subtype.ext ((h1 _).trans (hd _).symm))
  obtain ⟨A, hA0, hA1⟩ := exists_move_of_closed ((o.restrictOpens C).comap e
    (e.contMDiff.of_le (by simp)) fun z =>
      (e.mfderivToContinuousLinearEquiv (by simp) z).bijective) h
  obtain ⟨B, hB, hBoff, -⟩ := Move.exists_implant (ι := fun z : X => (e z : S))
    (Subtype.val_injective.comp e.injective) (fun z => IsLocalDiffeomorphAt.comp (K := 𝓡∂ 2)
      (P := S) (e.isLocalDiffeomorph z) (isLocalDiffeomorph_subtype_val C _)) A
  have hin : ∀ y ∈ connectedComponent x, ∃ z, (e z : S) = y := fun y hy =>
    ⟨e.symm ⟨y, hy⟩, congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)⟩
  have hout : ∀ t, ∀ y ∉ connectedComponent x, B.toFun (t, y) = y := fun t y hy =>
    hBoff t y fun ⟨z, hz⟩ => hy (hz ▸ (e z).2)
  refine ⟨B, fun y => ?_, fun y hy => ?_, hout⟩
  · by_cases hy : y ∈ connectedComponent x
    · obtain ⟨z, rfl⟩ := hin y hy
      exact (hB 0 z).trans (by rw [hA0])
    · exact hout 0 y hy
  · obtain ⟨z, rfl⟩ := hin y hy
    refine (hB 1 z).trans ?_
    rw [hA1]
    exact (congrArg Subtype.val (e.apply_symm_apply _)).trans (hd _)

end Surface
