import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSideTopology
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.BoundaryCohomology
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability
import Canon.Other.Proofs.Lemmas.Topology.CircleMaps

/-!
# A map to the circle without lift on the edge

The edge of a connected compact side in an orientable manifold, if not empty and without sphere
components, carries by half lives, half dies a loop on which a class of the side is not zero; the
map to the circle with the turns of that class has no lift on the edge.

## Main results

* `Canon.Chartwise.IsCompactSide.exists_circleMap_no_lift_edge`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff Real

namespace Canon

namespace Chartwise

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}

/-- A connected compact side in an oriented manifold with an edge, no component of which is a
sphere, has a map to the circle without lift on the edge. -/
theorem IsCompactSide.exists_circleMap_no_lift_edge (o : ManifoldOrientation (𝓡 3) N)
    (hh : IsCompactSide h) (hc : IsConnected {x | 0 ≤ h x}) (hne : ∃ x, h x = 0)
    (hns : ∀ x, h x = 0 → IsEmpty (connectedComponentIn {y | h y = 0} x ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∃ g : N → Circle, ContinuousOn g {x | 0 ≤ h x} ∧
      ¬ ∃ θ : N → ℝ, ContinuousOn θ {x | h x = 0} ∧ ∀ x, h x = 0 → Circle.exp (θ x) = g x := by
  classical
  have : LocallyPathConnectedSpace {x // 0 ≤ h x} := hh.locallyPathConnectedSpace
  have : ConnectedSpace {x // 0 ≤ h x} := isConnected_iff_connectedSpace.1 hc
  have : PathConnectedSpace {x // 0 ≤ h x} :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : CompactSpace {x // 0 ≤ h x} := isCompact_iff_compactSpace.1 hh.isCompact
  obtain ⟨cs, hM, -, hbd, -⟩ := hh.exists_sideManifold
  let := cs
  have := hM
  obtain ⟨z, hz⟩ := hne
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have hor := hh.isOrientableManifold (isOrientableManifold_of_manifoldOrientation o)
  obtain ⟨x₀, hx₀, φ, hφ⟩ : ∃ x₀ ∈ manifoldBoundary 3 {x // 0 ≤ h x},
      ∃ φ : FirstCohomology {x // 0 ≤ h x}, φ.comp (singularHomologyMap 1
        (⟨Subtype.val, continuous_subtype_val⟩ :
          C(connectedComponentIn (manifoldBoundary 3 {x // 0 ≤ h x}) x₀, {x // 0 ≤ h x}))) ≠ 0 := by
    refine exists_firstCohomology_ne_zero_on_boundary hor ?_ fun w hw => ⟨fun q => ?_⟩
    · exact ⟨⟨z, hz.ge⟩, hbd ▸ hz⟩
    · have hw' : h w = 0 := (hbd ▸ hw :)
      refine (hns w hw').false (Homeomorph.trans ?_ q)
      refine (Homeomorph.setCongr ?_).trans (IsEmbedding.subtypeVal.homeomorphImage _).symm
      rw [hbd, connectedComponentIn_eq_image (show (w : {x // 0 ≤ h x}) ∈
          {x : {x // 0 ≤ h x} | h x = 0} from hw'),
        connectedComponentIn_eq_image (show (w : N) ∈ {y | h y = 0} from hw')]
      let e : {x : {x // 0 ≤ h x} | h x = 0} ≃ₜ {y | h y = 0} :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun y => ⟨⟨y.1, (show h y = 0 from y.2).ge⟩, y.2⟩
          left_inv := fun x => rfl
          right_inv := fun y => rfl
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
      have hcomp : e '' connectedComponent ⟨w, hw'⟩ = connectedComponent ⟨(w : _), hw'⟩ :=
        (e.continuous.image_connectedComponent_subset _).antisymm fun y hy => ⟨e.symm y, by
          have h' := e.symm.continuous.mapsTo_connectedComponent _ hy
          rwa [e.symm_apply_apply] at h', e.apply_symm_apply y⟩
      rw [← hcomp, image_image, image_image]
      rfl
  let H := (Hurewicz.hurewiczIso x₀).toLinearEquiv
  obtain ⟨f, a, ha, hf⟩ := CircleMaps.exists_circleMap (fun x => by
      obtain ⟨U, -, hU, hxU, hs⟩ := exists_isOpen_isSimplyConnected_subset (𝓡∂ 3) x _ univ_mem
      exact ⟨U, hU, hxU, hs.simplyConnectedSpace⟩) x₀ (φ.comp H.toLinearMap.toAddMonoidHom)
  let g : N → Circle := fun x => if hx : 0 ≤ h x then f ⟨x, hx⟩ else 1
  have hgf : ∀ x : {x // 0 ≤ h x}, g x = f x := fun x => dif_pos x.2
  have hg : ContinuousOn g {x | 0 ≤ h x} :=
    continuousOn_iff_continuous_domRestrict.2 (f.continuous.congr fun x => (hgf x).symm)
  refine ⟨g, hg, fun ⟨θ, hθ, hθg⟩ => ?_⟩
  set B := manifoldBoundary 3 {x // 0 ≤ h x}
  set K := connectedComponentIn B x₀
  let j : C(K, {x // 0 ≤ h x}) := ⟨Subtype.val, continuous_subtype_val⟩
  have := hor.1.secondCountable
  have : LocallyPathConnectedSpace B :=
    (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ (n := 2)
      hor.1.manifoldInterior_boundary_eq_univ).locallyPathConnectedSpace
  have : PathConnectedSpace K := isPathConnected_iff_pathConnectedSpace.1 (by
    rw [show K = _ from connectedComponentIn_eq_image hx₀]
    exact (isOpen_connectedComponent.isConnected_iff_isPathConnected.1
      isConnected_connectedComponent).image continuous_subtype_val)
  let k₀ : K := ⟨x₀, mem_connectedComponentIn hx₀⟩
  refine hφ (AddMonoidHom.ext fun v => ?_)
  obtain ⟨c, rfl⟩ := (Hurewicz.hurewiczIso k₀).toLinearEquiv.surjective v
  obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective (Additive.toMul c)
  obtain rfl : abelianizedClass γ = c := congrArg Additive.ofMul hγ
  obtain ⟨q, rfl⟩ := Quotient.exists_rep γ
  have h0 : ∀ y : K, h y.1.1 = 0 := fun y =>
    (hbd.le (connectedComponentIn_subset B x₀ y.2) :)
  -- the lift on the component closes up
  let L : C(unitInterval, ℝ) := ⟨fun t => θ (q t).1.1 - θ x₀.1 + a,
    (((continuousOn_iff_continuous_domRestrict.1 hθ).comp (f := fun t => ⟨(q t).1.1, h0 (q t)⟩)
      (by fun_prop)).sub continuous_const).add continuous_const⟩
  have ht := circleTurns_abelianizedClass f x₀ a ha (q.map j.continuous) L
    (show θ (q 0).1.1 - θ x₀.1 + a = a by rw [q.source]; simp [k₀]) fun t => by
      have e0 : Circle.exp (θ x₀.1) = f x₀ :=
        (hθg _ (hbd.le hx₀ :)).trans (hgf x₀)
      show Circle.exp (θ (q t).1.1 - θ x₀.1 + a) = f (q t).1
      rw [Circle.exp_add, Circle.exp_sub, hθg _ (h0 (q t)), e0, ha, div_mul_cancel]
      exact hgf _
  rw [hf, show L 1 = a from show θ (q 1).1.1 - θ x₀.1 + a = a by rw [q.target]; simp [k₀]] at ht
  simp only [sub_self, mul_eq_zero, Int.cast_eq_zero] at ht
  refine (congrArg φ (Hurewicz.toHomology_naturality k₀ j _)).trans ?_
  exact ht.resolve_left (by simp [Real.pi_ne_zero])

end Chartwise

end Canon

end
