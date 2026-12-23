/-
The Euler characteristic of the components of an open part of a surface.
-/
import Canon.Lemmas.Manifold.ClosedTopBetti
import Canon.Lemmas.SingularHomology.EulerHandles
import Canon.Lemmas.SingularHomology.EulerParts
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.SingularHomology.NoncompactVanishing
import Canon.Lemmas.Topology.CircleLogOfLoops

/-!
# The faces of a cut surface

A connected non-compact surface has Euler characteristic `1 - b₁`, so at most one; if it is one
and the homology is of finite type, a map of the surface to the circle winds around no loop and has
a logarithm.

Route: the top homology of a non-compact manifold vanishes; no classification of surfaces.

## Main results

* `Surface.eulerCharacteristic_le_one`
* `Surface.exists_log_of_eulerCharacteristic_eq_one`
-/

open Set Function Topology CategoryTheory AlgebraicTopology

noncomputable section

namespace Surface

variable {S : Type} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- A connected non-compact surface has Euler characteristic `1 - b₁`. -/
theorem eulerCharacteristic_eq_one_sub [ConnectedSpace S] [NoncompactSpace S] :
    eulerCharacteristic S = 1 - (bettiNumber 1 S).toNat := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have hY := Manifold.exists_chart_halfSpace (d := 1) (M := S)
  have h0 : ∀ n, 2 ≤ n → bettiNumber n S = 0 := fun n hn => by
    have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)) := by
      rcases hn.eq_or_lt with rfl | hlt
      · exact subsingleton_singularHomology_of_noncompactSpace ℤ hY _ ULift.moduleEquiv
      · exact subsingleton_singularHomology_of_lt ℤ hY hlt _ ULift.moduleEquiv
    exact bettiNumber_eq_zero_of_subsingleton n S
  rw [eulerCharacteristic_eq_sum_range 2 h0, Finset.sum_range_succ, Finset.sum_range_one,
    bettiNumber_zero_of_pathConnectedSpace]
  simp
  ring

/-- A connected non-compact surface has Euler characteristic at most one. -/
theorem eulerCharacteristic_le_one [ConnectedSpace S] [NoncompactSpace S] :
    eulerCharacteristic S ≤ 1 := by
  rw [eulerCharacteristic_eq_one_sub]
  omega

/-- **A face that is a disc in homology.**  On a connected non-compact surface with homology of
finite type and Euler characteristic one every map to the circle has a logarithm. -/
theorem exists_log_of_eulerCharacteristic_eq_one [ConnectedSpace S] [NoncompactSpace S] {N : ℕ}
    (hS : IsHomologyFinite S N) (h : eulerCharacteristic S = 1) (g : C(S, Circle)) :
    ∃ L : C(S, ℝ), ∀ x, Circle.exp (L x) = g x := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  refine Circle.exists_log_of_forall_loop g fun x γ e e' ⟨Γ, h0, h1, hΓ⟩ => ?_
  have hb : (bettiNumber 1 S).toNat = 0 := by
    rw [eulerCharacteristic_eq_one_sub] at h
    omega
  rw [toNat_bettiNumber] at hb
  have := hS.1 1
  -- the class of the loop is torsion
  set p := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) with hp
  let ψ : ModuleCat.of ℤ (ULift.{0} ℤ) ≃ₗ[ℤ] ℤ := ULift.moduleEquiv
  obtain ⟨⟨n, hn⟩, hz⟩ := (Module.finrank_eq_zero_iff_isTorsion.1 hb)
    (x := Hurewicz.loopClass ψ x (Additive.ofMul p))
  have hmap : Hurewicz.circleHomologyOneEquiv ψ ((((singularHomologyFunctor (ModuleCat.{0} ℤ)
      1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom g)).hom
        (Hurewicz.loopClass ψ x (Additive.ofMul p))) = 0 := by
    let F := (Hurewicz.circleHomologyOneEquiv ψ).toLinearMap ∘ₗ
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom g)).hom)
    have h2 : n * F (Hurewicz.loopClass ψ x (Additive.ofMul p)) = 0 := by
      refine ((smul_eq_mul n _).symm.trans (F.map_smul n _).symm).trans ?_
      exact (congrArg F hz).trans (map_zero F)
    exact (mul_eq_zero.1 h2).resolve_left (nonZeroDivisors.ne_zero hn)
  rw [Hurewicz.loopClass_map, Hurewicz.circleHomologyOneEquiv_loopClass] at hmap
  have hd : Circle.fundamentalGroupEquiv (g x) (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (γ.map g.continuous))) = Multiplicative.ofAdd 0 :=
    congrArg Multiplicative.ofAdd (show Multiplicative.toAdd _ = (0 : ℤ) from hmap)
  have := (Circle.fundamentalGroupEquiv_apply_eq_iff (γ.map g.continuous) Γ
    (fun t => hΓ t) 0).1 hd
  rw [← h0, ← h1, this]
  simp

end Surface

end
