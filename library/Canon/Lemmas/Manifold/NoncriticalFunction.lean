/-
Functions without critical points on compact sets of a surface with boundary.
-/
import Canon.Lemmas.BorderedFloer.Strips.Transversality.Continuation
import Canon.Lemmas.BordismPresentation.Generation.MorseGeneric
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.InwardPush
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Topology.ConnectedNeighbourhood

/-!
# Functions without critical points

On a component with boundary of a surface every compact set of interior points carries a smooth
function without critical points: a function with non-degenerate critical points has finitely many
in a connected compact neighbourhood, and a diffeomorphism moves them off the set.

## Main results

* `Manifold.exists_contMDiff_forall_not_isCriticalPoint`: the function.
* `Manifold.exists_contMDiff_regular_component`: one regular on the whole component.
-/

open Set Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- **Functions without critical points.**  In a component with boundary of a surface every
compact set of interior points has a smooth function without critical points on it. -/
theorem exists_contMDiff_forall_not_isCriticalPoint {S : Type*} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {x₀ : S}
    (hb : (connectedComponent x₀ ∩ (𝓡∂ 2).boundary S).Nonempty) {K : Set S} (hK : IsCompact K)
    (hKS : K ⊆ connectedComponent x₀ ∩ (𝓡∂ 2).interior S) :
    ∃ F : S → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ F ∧ ∀ z ∈ K, ¬ IsCriticalPoint (𝓡∂ 2) F z := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
  · exact ⟨fun _ => 0, contMDiff_const, fun z hz => absurd hz (notMem_empty z)⟩
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  set U := connectedComponent x₀ ∩ (𝓡∂ 2).interior S
  have hU : IsOpen U := isOpen_connectedComponent.inter
    ((𝓡∂ 2).isOpen_interior (M := S) (n := ∞) (by simp))
  obtain ⟨W, hW, hWc, hKW, hWk, hWU⟩ := exists_isCompact_isPreconnected_superset_of_isOpen hU
    (BorderedRiemannSurface.isPreconnected_connectedComponent_inter_interior x₀) hK hKS (hKS hk)
  -- there is room in it off the set
  have hroom : (W \ K).Infinite := by
    have hne : (W \ K).Nonempty := by
      by_contra h
      have hWK : W = K := Subset.antisymm (fun z hz => by_contra fun hz' => h ⟨z, hz, hz'⟩) hKW
      have hclopen : IsClopen W := ⟨hWK ▸ hK.isClosed, hW⟩
      obtain ⟨b, hbc, hbb⟩ := hb
      have hcc : connectedComponent x₀ ⊆ W := by
        rw [connectedComponent_eq (hKS hk).1]
        exact hclopen.connectedComponent_subset (hKW hk)
      exact (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint b).1
        ((hKS (hWK ▸ hcc hbc)).2)) hbb
    obtain ⟨a, haW, haK⟩ := hne
    have : Nonempty S := ⟨a⟩
    have := Module.punctured_nhds_neBot ℝ (EuclideanSpace ℝ (Fin 2))
      (extChartAt (𝓡∂ 2) a a)
    obtain ⟨O, hO, ⟨y, hy⟩, hOt, hOW⟩ := (𝓡∂ 2).exists_isOpen_symm_mem_interior a
      ((hW.sdiff hK.isClosed).mem_nhds ⟨haW, haK⟩)
    have : (𝓝[≠] y).NeBot := Module.punctured_nhds_neBot ℝ (EuclideanSpace ℝ (Fin 2)) y
    refine (((infinite_of_mem_nhds y (hO.mem_nhds hy)).image
      ((extChartAt (𝓡∂ 2) a).symm.injOn.mono hOt))).mono ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (hOW z hz).1
  -- a function with finitely many critical points there
  have hWi : ∀ z ∈ closure W, (𝓡∂ 2).IsInteriorPoint z := fun z hz => (hWU hz).2
  obtain ⟨F, hF, -, -, hgood⟩ := BordismPresentation.exists_contMDiff_forall_nondegenerate
    (f₀ := fun _ : S => (0 : ℝ)) contMDiff_const (Z₀ := ∅) isCompact_empty
    (fun z hz => absurd hz (notMem_empty z)) (fun z hz => absurd hz (notMem_empty z)) hWk hWi
    isClosed_empty (disjoint_empty _) one_pos
  set A : Set S := W ∩ {z | IsCriticalPoint (𝓡∂ 2) F z}
  have hA : A.Finite := (BordismPresentation.finite_setOf_isCriticalPoint_inter hF hWk
    fun z hz => hgood z (Or.inr hz)).subset (inter_subset_inter_left _ subset_closure)
  have : Finite A := hA.to_subtype
  obtain ⟨t, ht, htA⟩ := hroom.exists_subset_card_eq hA.toFinset.card
  let y : A → S := fun a => (Finset.equivOfCardEq htA.symm ⟨a, hA.mem_toFinset.2 a.2⟩ : S)
  have hy : ∀ a, y a ∈ W \ K := fun a => ht (Finset.coe_mem _)
  have hyinj : Function.Injective y := fun a b h => Subtype.ext <| congrArg
    (Subtype.val : hA.toFinset → S) ((Finset.equivOfCardEq htA.symm).injective (Subtype.ext h))
  -- move them off the set
  obtain ⟨φ, hφ, hφW, -, -⟩ := exists_diffeomorph_forall_apply_eq_of_isPreconnected
    (I := 𝓡∂ 2) (by simp) hW hWc (fun z hz => hWi z (subset_closure hz)) hyinj
    Subtype.val_injective (fun a => (hy a).1) (fun a => a.2.1)
  refine ⟨F ∘ φ, hF.comp φ.contMDiff, fun z hz hcrit => ?_⟩
  have hzW : φ z ∈ W := by
    by_contra h
    exact h (by rw [φ.injective (hφW (φ z) h)]; exact hKW hz)
  have hc : IsCriticalPoint (𝓡∂ 2) F (φ z) := by
    refine ⟨(hF _).mdifferentiableAt (by simp), ContinuousLinearMap.ext fun v => ?_⟩
    obtain ⟨v', rfl⟩ := (φ.mfderivToContinuousLinearEquiv (by simp) z).surjective v
    have h := mfderiv_comp z ((hF (φ z)).mdifferentiableAt (by simp))
      ((φ.contMDiff z).mdifferentiableAt (by simp))
    rw [hcrit.2] at h
    exact (DFunLike.congr_fun h v').symm
  have hyz : y ⟨φ z, hzW, hc⟩ = z := φ.injective (hφ _)
  exact (hy ⟨φ z, hzW, hc⟩).2 (by rw [hyz]; exact hz)

/-- **A regular function on a component with boundary.**  A component with boundary of a compact
surface has a smooth function without critical points, up to the boundary: push the component
into its interior. -/
theorem exists_contMDiff_regular_component {S : Type*} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {x₀ : S}
    (hb : (connectedComponent x₀ ∩ (𝓡∂ 2).boundary S).Nonempty) :
    ∃ F : S → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ F ∧
      ∀ z ∈ connectedComponent x₀, mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) F z ≠ 0 := by
  obtain ⟨φ, hφ, hφ0, hφu, hφi⟩ := exists_inward_push (I := 𝓡∂ 2) (isCompact_univ (X := S))
  have hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (φ 1) := hφ.comp (contMDiff_const.prodMk contMDiff_id)
  have hmem : ∀ z ∈ connectedComponent x₀,
      φ 1 z ∈ connectedComponent x₀ ∩ (𝓡∂ 2).interior S := fun z hz => by
    refine ⟨?_, hφi 1 one_pos z (mem_univ z)⟩
    rw [connectedComponent_eq hz]
    refine (isPreconnected_range (f := fun u : ℝ => φ u z) ?_).subset_connectedComponent
      ⟨0, hφ0 z⟩ ⟨1, rfl⟩
    exact hφ.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨F, hF, hK⟩ := exists_contMDiff_forall_not_isCriticalPoint hb
    (isClosed_connectedComponent.isCompact.image hψ.continuous) (image_subset_iff.2 hmem)
  refine ⟨F ∘ φ 1, hF.comp hψ, fun z hz h0 => hK _ ⟨z, hz, rfl⟩
    ⟨(hF _).mdifferentiableAt (by simp), ?_⟩⟩
  rw [mfderiv_comp z ((hF _).mdifferentiableAt (by simp)) ((hψ z).mdifferentiableAt (by simp))]
    at h0
  refine ContinuousLinearMap.ext fun v => ?_
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡∂ 2) (𝓡∂ 2) (φ 1) z
  obtain ⟨v', rfl⟩ := (LinearMap.injective_iff_surjective (f := A.toLinearMap)).1
    ((hφu 1).2.1 z) v
  exact DFunLike.congr_fun h0 v'

end Manifold
