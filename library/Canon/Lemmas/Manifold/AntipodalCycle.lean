/-
The antipodal map and the local cycles of a vector space.
-/
import Canon.Lemmas.Manifold.FundamentalClassGenerator
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.Manifold.OrientationAlong

/-!
# The antipodal map and local cycles

In a vector space of odd dimension the antipodal map `v ↦ -v` reverses the orientation.  So it
changes the sign of the classes of chains whose boundary does not meet the origin.

## Main results

* `Manifold.homologousRel_add_push_neg`: a local cycle at the origin and its image under the
  antipodal map cancel.
-/

open Module AlgebraicTopology
open scoped Manifold

namespace Manifold

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The antipodal map of a vector space of odd dimension reverses the orientation. -/
theorem preservesAt_neg (hV : Odd (finrank ℝ V))
    (o : _root_.Orientation ℝ V (Fin (finrank ℝ V))) (x : V) :
    (Orientation.ofModel 𝓘(ℝ, V) o).PreservesAt (-Orientation.ofModel 𝓘(ℝ, V) o) (fun v => -v)
      x := by
  refine ⟨LinearEquiv.neg ℝ, fun v => ?_, ?_⟩
  · rw [mfderiv_eq_fderiv, fderiv_fun_neg, fderiv_fun_id]
    rfl
  · have h : _root_.Orientation.map (Fin (finrank ℝ V)) (LinearEquiv.neg ℝ) o = -o := by
      rw [_root_.Orientation.map_eq_neg_iff_det_neg _ _ (Fintype.card_fin _)]
      have h1 : ((LinearEquiv.neg ℝ : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V) = (-1 : ℝ) • LinearMap.id := by
        ext v
        simp
      rw [h1, LinearMap.det_smul, LinearMap.det_id, hV.neg_one_pow]
      norm_num
    exact (congrArg _ h).trans (DFunLike.congr_fun
      (_root_.Orientation.reindex_refl (R := ℝ) (M := V) (ι := Fin (finrank ℝ V))) (-o))

/-- **The antipodal map changes the sign of local cycles** in odd dimension: a chain whose boundary
misses the origin and its image cancel relative to the complement of the origin. -/
theorem homologousRel_add_push_neg {d : ℕ} (hV : finrank ℝ V = d + 1) (hd : Even d)
    {b : singularChain V (d + 1)}
    (hb : singularChainBoundary V (d + 1) b ∈ singularChainsIn V {0}ᶜ d) :
    HomologousRel {0}ᶜ (b + singularChainPush (d + 1) ⟨fun v => -v, continuous_neg⟩ b) 0 := by
  let o := Orientation.ofModel 𝓘(ℝ, V) (finBasis ℝ V).orientation
  let N : C(V, V) := ⟨fun v => -v, continuous_neg⟩
  have hi (x : V) : 𝓘(ℝ, V).IsInteriorPoint x := BoundarylessManifold.isInteriorPoint
  obtain ⟨z, -, hz⟩ := exists_forall_isLocalCycleAt o hV (isCompact_singleton (x := 0))
    fun x _ => hi x
  have hz0 := hz 0 rfl
  have h1 : IsLocalCycleAt (-o) (singularChainPush (d + 1) N z) (-(0 : V)) :=
    hz0.push hV N (hi 0) (hi _) differentiableAt_id.neg.mdifferentiableAt
      (preservesAt_neg (hV ▸ hd.add_one) _ 0) (by simp [N])
  rw [neg_zero] at h1
  obtain ⟨w', u', hu', hw'⟩ := hz0.homologousRel hV (hi 0)
    (h1.neg_of_toFun_eq_neg (o' := o) (neg_neg (o.toFun 0)).symm)
  obtain ⟨m, w, u, hu, hw⟩ := hz0.exists_homologousRel_zsmul hV (hi 0) hb
  have hN := (singularChainBoundary_singularChainPush (d + 1 + 1) N w).trans
    (congrArg (singularChainPush (d + 1) N) hw)
  refine ⟨m • w' - w - singularChainPush (d + 1 + 1) N w,
    m • u' - u - singularChainPush (d + 1) N u, ?_, ?_⟩
  · refine Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ hu') hu) ?_
    exact singularChainPush_mem_singularChainsIn _ N (fun x hx => neg_ne_zero.2 hx) hu
  · rw [map_sub, map_sub, map_zsmul, hw', hw, hN, map_sub, map_sub, map_zsmul]
    module

end Manifold
