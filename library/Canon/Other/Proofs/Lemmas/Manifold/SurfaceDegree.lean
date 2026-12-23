import Canon.Other.Proofs.Lemmas.Manifold.Hurewicz
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.BoundaryRelationLagrangian
import Canon.Other.Proofs.Manifold.Surface

/-!
# Maps to a surface from spaces with less first homology

When the first real cohomology of a space has smaller dimension than that of a closed connected
oriented surface, every map from the space to the surface is zero on second homology: a non-zero
class of the surface pulls back to zero, and the cup product form is non-degenerate.

## Main results

* `Canon.IsSurfaceOfType.finrank_realFirstCohomology`
* `Canon.ClosedOrientedManifold.singularHomologyMap_two_eq_zero`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

/-- The first real cohomology of a surface of type `(g, b)` has dimension `2g + b - 1`, with
`b - 1` truncated at zero. -/
theorem IsSurfaceOfType.finrank_realFirstCohomology {X : Type} [TopologicalSpace X] {g b : ℕ}
    (hX : IsSurfaceOfType g b X) :
    FiniteDimensional ℝ (RealFirstCohomology X) ∧
      Module.finrank ℝ (RealFirstCohomology X) = 2 * g + (b - 1) := by
  have := hX.connectedSpace
  have := hX.orientable.1.locallyPathConnectedSpace
  have : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨e₀⟩ := hX.firstHomology x
  let e : singularHomology 1 X ≃+ (Fin (2 * g + (b - 1)) → ℤ) :=
    (Hurewicz.hurewiczIso x).toLinearEquiv.symm.toAddEquiv.trans e₀
  let f : RealFirstCohomology X →ₗ[ℝ] (Fin (2 * g + (b - 1)) → ℝ) :=
    { toFun := fun u i => u (e.symm (Pi.single i 1))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Bijective f := by
    refine ⟨fun u v h => AddMonoidHom.ext fun a => ?_, fun w => ?_⟩
    · have hc : u.comp e.symm.toAddMonoidHom = v.comp e.symm.toAddMonoidHom :=
        AddMonoidHom.functions_ext _ _ _ fun i z => by
          have hz : Pi.single i z = z • (Pi.single i 1 : Fin (2 * g + (b - 1)) → ℤ) := by
            rw [← Pi.single_smul, smul_eq_mul, mul_one]
          simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, hz, map_zsmul]
          exact congrArg (z • ·) (congrFun h i)
      simpa using DFunLike.congr_fun hc (e a)
    · refine ⟨AddMonoidHom.mk' (fun a => ∑ i, (e a i : ℝ) * w i) fun a a' => by
        simp [add_mul, Finset.sum_add_distrib], funext fun i => ?_⟩
      simp [f, Pi.single_apply, Finset.sum_ite_eq']
  let E := LinearEquiv.ofBijective f hf
  exact ⟨Module.Finite.equiv E.symm, E.finrank_eq.trans (Module.finrank_fin_fun ℝ)⟩

namespace ClosedOrientedManifold

/-- A map to a closed connected oriented surface from a space whose first real cohomology has
smaller dimension is zero on second homology. -/
theorem singularHomologyMap_two_eq_zero (S : ClosedOrientedManifold 2) [ConnectedSpace S.carrier]
    {X : Type} [TopologicalSpace X] [FiniteDimensional ℝ (RealFirstCohomology X)]
    (p : C(X, S.carrier))
    (h : Module.finrank ℝ (RealFirstCohomology X) <
      Module.finrank ℝ (RealFirstCohomology S.carrier))
    (x : singularHomology 2 X) : singularHomologyMap 2 p x = 0 := by
  obtain ⟨u, hu, hu0⟩ : ∃ u, RealFirstCohomology.map p u = 0 ∧ u ≠ 0 := by
    by_contra! hk
    exact h.not_ge (LinearMap.finrank_le_finrank_of_injective
      ((injective_iff_map_eq_zero (RealFirstCohomology.map p)).2 hk))
  obtain ⟨v, hv⟩ : ∃ v, S.cupForm u v ≠ 0 := by
    by_contra! hv
    exact hu0 (S.cupForm_nondegenerate.1 u hv)
  have : IsManifold (𝓡 2) 1 S.carrier := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨c, hc⟩ := exists_isFundamentalCycle (m := 1) (o := S.orientation)
  have h0 : singularBoundary S.carrier 1 c = 0 := isSingularCycle_succ.1 hc.isSingularCycle
  have hg := (IsFundamentalCycle.isFundamentalClass (c := ⟨c, h0⟩) hc).bijective
  obtain ⟨z, rfl⟩ := cycleClass_surjective (X := X) (n := 1) x
  have hz : pushChain p 2 z.1 ∈ singularCycles S.carrier 1 := by
    show singularBoundary S.carrier 1 _ = 0
    rw [← pushChain_singularBoundary, show singularBoundary X 1 z.1 = 0 from z.2, map_zero]
  rw [singularHomologyMap_cycleClass p z hz]
  obtain ⟨d, hd⟩ := hg.2 (cycleClass S.carrier 1 ⟨_, hz⟩)
  beta_reduce at hd
  obtain ⟨w, hw⟩ := (cycleClass_eq_zero_iff _).1
    (show cycleClass S.carrier 1 (⟨_, hz⟩ - d • ⟨c, h0⟩) = 0 by
      rw [map_sub, map_zsmul, hd, sub_self])
  have ha := S.isRepresentedBy_representingCochain u
  have hb := S.isRepresentedBy_representingCochain v
  have hd0 := congrArg (evalChain (realCupCochain (S.representingCochain u)
    (S.representingCochain v))) hw
  rw [AddSubgroup.coe_sub, AddSubgroup.coe_zsmul, map_sub, map_zsmul,
    evalChain_realCupCochain_boundary (isRealOneCocycle_of_cycleClass ha)
      (isRealOneCocycle_of_cycleClass hb), ← S.cupForm_eq_evalChain hc ha hb] at hd0
  have hcomp : evalChain (realCupCochain (S.representingCochain u) (S.representingCochain v))
      (pushChain p 2 z.1) =
        evalChain (realCupCochain (fun σ => S.representingCochain u (p.comp σ))
          fun σ => S.representingCochain v (p.comp σ)) z.1 :=
    DFunLike.congr_fun (singularChains_addHom_ext
      (f := (evalChain (realCupCochain _ _)).comp (pushChain p 2)) fun σ => by
        simp [pushChain_toChain, realCupCochain]; rfl) z.1
  rw [hcomp, evalChain_realCupCochain_congr (a' := fun _ => 0)
    (fun y hy => by
      rw [(ha.map p) ⟨y, hy⟩, hu]
      exact (DFunLike.congr_fun (singularChains_addHom_ext (f := evalChain fun _ => (0 : ℝ))
        (g := 0) fun σ => by simp) y).symm)
    (fun _ _ => rfl) (fun σ => by simp) (isRealOneCocycle_of_cycleClass (hb.map p)) z.2] at hd0
  have : evalChain (realCupCochain (fun _ : SingularSimplex X 1 => (0 : ℝ))
      fun σ => S.representingCochain v (p.comp σ)) z.1 = 0 :=
    DFunLike.congr_fun (singularChains_addHom_ext (g := 0) fun σ => by simp [realCupCochain]) z.1
  rw [this, zero_sub, eq_comm, neg_eq_zero, zsmul_eq_mul, mul_eq_zero] at hd0
  rcases hd0 with hd0 | hd0
  · rw [← hd, Int.cast_eq_zero.1 hd0, zero_smul]
  · exact absurd hd0 hv

end ClosedOrientedManifold

end Canon

end
