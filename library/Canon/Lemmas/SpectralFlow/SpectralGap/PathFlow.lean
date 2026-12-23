/-
The spectral flow of paths of operators in a gap: homotopies and changes of coordinates.
-/
import Canon.Lemmas.SpectralFlow.SpectralGap.Flow

/-!
# The flow along a path

For a path of operators with discrete spectrum in a gap over `[0, 1]` the flow is
`segmentFlow j F 0 1`.  It is the same for paths connected through paths invertible at the ends,
and for two paths intertwined by linear equivalences of the domains and of the targets.

## Main results

* `SpectralFlow.GapResolvent.isSpectralFlow_path`: it is the flow.
* `SpectralFlow.GapResolvent.segmentFlow_path_eq_of_homotopy`: homotopy invariance.
* `SpectralFlow.GapResolvent.segmentFlow_path_map`: invariance under intertwiners.
-/

open Filter Topology Set Module AffineMap

noncomputable section

namespace SpectralFlow.GapResolvent

open CompactResolvent (toPMap)

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {j : X →L[ℝ] 𝓗} {g : ℝ}
  {F : ℝ → X →L[ℝ] 𝓗}

/-- The flow along a path. -/
theorem isSpectralFlow_path (hg : 0 < g) (hF : ContinuousOn F (Icc 0 1))
    (hgr : ∀ s ∈ Icc (0 : ℝ) 1, GapResolvent j (F s) g) :
    IsSpectralFlow (fun t => toPMap j (F t)) 0 1 (segmentFlow j F 0 1) := by
  simpa [lineMap_apply_module] using isSpectralFlow_segmentFlow (convex_Icc (0 : ℝ) 1) hF hg hgr
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)

/-- **Homotopy invariance**: paths connected through paths invertible at both ends. -/
theorem segmentFlow_path_eq_of_homotopy {G : ℝ → ℝ → X →L[ℝ] 𝓗} (hg : 0 < g)
    (hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hgr : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, GapResolvent j (G u t) g)
    (hends : ∀ u ∈ Icc (0 : ℝ) 1, Function.Injective (G u 0) ∧ Function.Injective (G u 1)) :
    segmentFlow j (G 0) 0 1 = segmentFlow j (G 1) 0 1 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hct : ∀ u ∈ Icc (0 : ℝ) 1, ContinuousOn (G u) (Icc 0 1) := fun u hu =>
    hG.comp (by fun_prop : ContinuousOn (fun t : ℝ => (u, t)) (Icc 0 1)) fun t ht => ⟨hu, ht⟩
  have hker : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ ({0, 1} : Set ℝ),
      eigenCount (toPMap j (G u t)) {0} = 0 := fun u hu t ht => by
    rcases ht with rfl | rfl
    · exact CompactResolvent.eigenCount_singleton_zero (hgr u hu 0 h0).injective (hends u hu).1
    · exact CompactResolvent.eigenCount_singleton_zero (hgr u hu 1 h1).injective (hends u hu).2
  have h := isSpectralFlow_of_homotopy (D := fun u t => toPMap j (G u t)) zero_le_one LinearMap.id
    Function.injective_id (fun _ _ _ _ _ => (Submodule.map_id _).symm) hg hgr hG
    (fun u hu t ht => (hker u hu t ht).trans (hker 0 h0 t ht).symm) h0 h1
    (isSpectralFlow_path hg (hct 0 h0) (hgr 0 h0))
  exact (isSpectralFlow_path hg (hct 1 h1) (hgr 1 h1)).unique h |>.symm

/-- **Intertwined paths have one flow**: the coordinates of the domains and of the targets change
by linear equivalences, which need not preserve the norms. -/
theorem segmentFlow_path_map {X' 𝓗' : Type*} [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup 𝓗'] [InnerProductSpace ℝ 𝓗'] {j' : X' →L[ℝ] 𝓗'}
    {F' : ℝ → X' →L[ℝ] 𝓗'} (hg : 0 < g) (hF : ContinuousOn F (Icc 0 1))
    (hgr : ∀ s ∈ Icc (0 : ℝ) 1, GapResolvent j (F s) g) (hj' : Function.Injective j')
    (U : 𝓗 ≃ₗ[ℝ] 𝓗') (V : X ≃ₗ[ℝ] X') (hjV : ∀ a, j' (V a) = U (j a))
    (hFV : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a, F' s (V a) = U (F s a)) :
    segmentFlow j' F' 0 1 = segmentFlow j F 0 1 := by
  set c : ℝ → ℝ := fun t => projIcc 0 1 zero_le_one t
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, c t = t := fun t ht => by simp [c, projIcc_of_mem _ ht]
  have hj : Function.Injective j := (hgr 0 (left_mem_Icc.2 zero_le_one)).injective
  refine segmentFlow_eq (IsSpectralFlow.congr_family (D := fun t => toPMap j' (F' (c t)))
    (fun t ht => by simp [lineMap_apply_module, hc t ht]) ?_)
  refine IsSpectralFlow.of_eigenspace_eq_map U (fun t μ => ?_)
    ((isSpectralFlow_path hg hF hgr).congr_family (D' := fun t => toPMap j (F (c t)))
      fun t ht => by rw [hc t ht])
  have hk := hFV (c t) (projIcc 0 1 _ t).2
  rw [CompactResolvent.eigenspace_toPMap hj', CompactResolvent.eigenspace_toPMap hj]
  ext v
  simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨a, rfl⟩ := V.surjective b
    rw [hk, hjV, ← map_smul, ← map_sub] at hb
    exact ⟨j a, ⟨a, U.injective (hb.trans (map_zero U).symm), rfl⟩, (hjV a).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨V a, by rw [hk, hjV, ← map_smul, ← map_sub, ha, map_zero], hjV a⟩

end SpectralFlow.GapResolvent
