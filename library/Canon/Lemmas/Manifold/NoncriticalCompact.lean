/-
Functions without critical points on a compact part of a closed manifold.
-/
import Canon.Lemmas.BordismPresentation.Generation.MorseGeneric
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.MovePoints

/-!
# Functions without critical points on a part of a closed manifold

On a compact manifold without boundary, of dimension more than one, a closed set which contains no
component carries a smooth function without critical points: on every component a function with
non-degenerate critical points has finitely many, and a diffeomorphism of the component moves
them off the set.

## Main results

* `Manifold.exists_noncritical_of_compact`: the function.
-/

open Set Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [T2Space M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [LocallyConnectedSpace M]

/-- **Functions without critical points.**  On a closed manifold of dimension more than one a
closed set which contains no component has a smooth function without critical points on it. -/
theorem exists_noncritical_of_compact (hE : 1 < finrank ℝ E) {K : Set M} (hK : IsClosed K)
    (hKc : ∀ x, ¬ connectedComponent x ⊆ K) :
    ∃ F : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ F ∧ ∀ z ∈ K, ¬ IsCriticalPoint I F z := by
  classical
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  have hint : ∀ z : M, I.IsInteriorPoint z := fun z => BoundarylessManifold.isInteriorPoint' z
  -- one function for every component
  have key : ∀ C : ConnectedComponents M, ∃ F : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ F ∧
      ∀ z ∈ K, (z : ConnectedComponents M) = C → ¬ IsCriticalPoint I F z := by
    intro C
    obtain ⟨x₀, rfl⟩ := ConnectedComponents.surjective_coe C
    set W := connectedComponent x₀
    obtain ⟨x₁, hx₁, hx₁K⟩ := not_subset.1 (hKc x₀)
    have hWk : IsCompact W := isClosed_connectedComponent.isCompact
    obtain ⟨F, hF, -, -, hgood⟩ := BordismPresentation.exists_contMDiff_forall_nondegenerate
      (f₀ := fun _ : M => (0 : ℝ)) contMDiff_const (Z₀ := ∅) isCompact_empty
      (fun z hz => absurd hz (notMem_empty z)) (fun z hz => absurd hz (notMem_empty z)) hWk
      (fun z _ => hint z) isClosed_empty (disjoint_empty _) one_pos
    set A : Set M := W ∩ {z | IsCriticalPoint I F z}
    have hA : A.Finite := BordismPresentation.finite_setOf_isCriticalPoint_inter hF hWk
      fun z hz => hgood z (Or.inr hz)
    have : Finite A := hA.to_subtype
    have hroom : (W \ K).Infinite := by
      obtain ⟨O, hO, ⟨y, hy⟩, hOt, hOW⟩ := I.exists_isOpen_symm_mem_interior x₁
        ((isOpen_connectedComponent.sdiff hK).mem_nhds ⟨hx₁, hx₁K⟩)
      have : (𝓝[≠] y).NeBot := Module.punctured_nhds_neBot ℝ E y
      refine ((infinite_of_mem_nhds y (hO.mem_nhds hy)).image
        ((extChartAt I x₁).symm.injOn.mono hOt)).mono ?_
      rintro _ ⟨z, hz, rfl⟩
      exact (hOW z hz).1
    obtain ⟨t, ht, htA⟩ := hroom.exists_subset_card_eq hA.toFinset.card
    let y : A → M := fun a => (Finset.equivOfCardEq htA.symm ⟨a, hA.mem_toFinset.2 a.2⟩ : M)
    have hy : ∀ a, y a ∈ W \ K := fun a => ht (Finset.coe_mem _)
    have hyinj : Function.Injective y := fun a b h => Subtype.ext <| congrArg
      (Subtype.val : hA.toFinset → M) ((Finset.equivOfCardEq htA.symm).injective (Subtype.ext h))
    obtain ⟨φ, hφ, hφW, -, -⟩ := exists_diffeomorph_forall_apply_eq_of_isPreconnected (I := I) hE
      isOpen_connectedComponent isPreconnected_connectedComponent (fun z _ => hint z) hyinj
      Subtype.val_injective (fun a => (hy a).1) (fun a => a.2.1)
    refine ⟨F ∘ φ, hF.comp φ.contMDiff, fun z hzK hzC hcrit => ?_⟩
    have hzU : z ∈ W := connectedComponent_eq_iff_mem.1 (ConnectedComponents.coe_eq_coe.1 hzC)
    have hzW : φ z ∈ W := by
      by_contra h
      exact h (by rw [φ.injective (hφW (φ z) h)]; exact hzU)
    have hc : IsCriticalPoint I F (φ z) := by
      refine ⟨(hF _).mdifferentiableAt (by simp), ContinuousLinearMap.ext fun v => ?_⟩
      obtain ⟨v', rfl⟩ := (φ.mfderivToContinuousLinearEquiv (by simp) z).surjective v
      have h := mfderiv_comp z ((hF (φ z)).mdifferentiableAt (by simp))
        ((φ.contMDiff z).mdifferentiableAt (by simp))
      rw [hcrit.2] at h
      exact (DFunLike.congr_fun h v').symm
    have hyz : y ⟨φ z, hzW, hc⟩ = z := φ.injective (hφ _)
    exact (hy ⟨φ z, hzW, hc⟩).2 (by rw [hyz]; exact hzK)
  choose G hG hGK using key
  have hloc : ∀ z : M, (fun w : M => G (w : ConnectedComponents M) w) =ᶠ[𝓝 z]
      G (z : ConnectedComponents M) := fun z => by
    filter_upwards [isOpen_connectedComponent.mem_nhds mem_connectedComponent] with w hw
    rw [ConnectedComponents.coe_eq_coe.2 (connectedComponent_eq hw).symm]
  refine ⟨fun w => G (w : ConnectedComponents M) w, fun z => ?_, fun z hz hcrit => ?_⟩
  · exact (hG _ z).congr_of_eventuallyEq (hloc z)
  · refine hGK _ z hz rfl ⟨(hG _ z).mdifferentiableAt (by simp), ?_⟩
    rw [← (hloc z).mfderiv_eq]
    exact hcrit.2

end Manifold
