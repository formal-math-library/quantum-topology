import Canon.Other.Proofs.Lemmas.Knot.PeripheralSystem.FillTubes
import Canon.Other.Proofs.Lemmas.Knot.PeripheralSystem.PreferredFraming
import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.TorusClassBasis
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.OfGroupIso
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Homotopy

/-!
# From peripheral systems to isotopies

An isomorphism of the groups of two tube complements that carries meridian and longitude of the
one tube to those of the other carries every loop on the one boundary torus to the same loop on
the other. So when the exteriors are sides in space and one of them is peripherally rigid, the
exteriors are homeomorphic along the tori and the directed cores are ambient isotopic.

## Main results

* `Canon.exists_exteriorHomeomorph_of_mulEquiv`
* `Canon.areAmbientIsotopicOriented_of_mulEquiv`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Canon

open Chartwise

private theorem mapOfEq_rfl {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (x : X) (α : FundamentalGroup X x) :
    FundamentalGroup.map f x α = FundamentalGroup.mapOfEq f rfl α :=
  ((FundamentalGroup.mapOfEq_apply _ _ _).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)).symm

/-- A loop of the boundary torus in the exterior, seen in the complement of the core. -/
private theorem map_boundaryTorus_eq {τ : SolidTorus → SphereThree} (hτ : IsTube τ)
    (α : FundamentalGroup Torus 1) :
    FundamentalGroup.map (knotExteriorToCompl τ) (hτ.isTubeFamily.boundaryTorus () 1)
        (FundamentalGroup.mapOfEq ⟨_, hτ.continuous_boundaryTorus⟩ rfl α) =
      FundamentalGroup.mapOfEq hτ.torusToCompl rfl α := by
  rw [mapOfEq_rfl]
  refine (mapOfEq_comp (knotExteriorToCompl τ) ⟨_, hτ.continuous_boundaryTorus⟩
    (z := hτ.torusToCompl 1) rfl rfl rfl α).trans ?_
  exact mapOfEq_congr (ContinuousMap.ext fun x => Subtype.ext rfl) _ _ _

/-- An isomorphism of the groups of tube complements that carries meridian and longitude to
meridian and longitude gives one of the groups of the exteriors that carries each loop of the
boundary torus to the same loop. -/
theorem exists_mulEquiv_knotExterior {σ σ' : SolidTorus → SphereThree} (hσ : IsTube σ)
    (hσ' : IsTube σ')
    (φ : FundamentalGroup ↥(tubeCore σ)ᶜ (hσ.torusToCompl 1) ≃*
      FundamentalGroup ↥(tubeCore σ')ᶜ (hσ'.torusToCompl 1))
    (hμ : φ (FundamentalGroup.mapOfEq hσ.torusToCompl rfl (torusBaseClass 1 0)) =
      FundamentalGroup.mapOfEq hσ'.torusToCompl rfl (torusBaseClass 1 0))
    (hℓ : φ (FundamentalGroup.mapOfEq hσ.torusToCompl rfl (torusBaseClass 0 1)) =
      FundamentalGroup.mapOfEq hσ'.torusToCompl rfl (torusBaseClass 0 1)) :
    ∃ ψ : FundamentalGroup (knotExterior σ) (hσ.isTubeFamily.boundaryTorus () 1) ≃*
        FundamentalGroup (knotExterior σ') (hσ'.isTubeFamily.boundaryTorus () 1),
      ∀ α, ψ (FundamentalGroup.mapOfEq ⟨_, hσ.continuous_boundaryTorus⟩ rfl α) =
        FundamentalGroup.mapOfEq ⟨_, hσ'.continuous_boundaryTorus⟩ rfl α := by
  have hall : ∀ α, φ (FundamentalGroup.mapOfEq hσ.torusToCompl rfl α) =
      FundamentalGroup.mapOfEq hσ'.torusToCompl rfl α := fun α => by
    obtain ⟨a, b, rfl⟩ := exists_eq_torusBaseClass α
    have hab : torusBaseClass a b = torusBaseClass 1 0 ^ a * torusBaseClass 0 1 ^ b := by
      rw [torusBaseClass_zpow, torusBaseClass_zpow, torusBaseClass_mul]
      simp
    rw [hab, map_mul, map_mul, map_mul, map_zpow, map_zpow, map_zpow, map_zpow, map_zpow,
      map_zpow, hμ, hℓ]
  let e := MulEquiv.ofBijective _
    (hσ.bijective_map_knotExteriorToCompl (hσ.isTubeFamily.boundaryTorus () 1))
  let e' := MulEquiv.ofBijective _
    (hσ'.bijective_map_knotExteriorToCompl (hσ'.isTubeFamily.boundaryTorus () 1))
  refine ⟨(e.trans φ).trans e'.symm, fun α => e'.symm_apply_eq.2 ?_⟩
  exact ((congrArg φ (map_boundaryTorus_eq hσ α)).trans (hall α)).trans
    (map_boundaryTorus_eq hσ' α).symm

/-- Two tubes, with exteriors given as sides in space the second of which is peripherally rigid,
have exteriors homeomorphic along the parametrised tori as soon as an isomorphism of the groups of
the complements carries meridian and longitude to meridian and longitude, up to one
conjugation. -/
theorem exists_exteriorHomeomorph_of_mulEquiv {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {σ σ' : SolidTorus → SphereThree}
    (hσ : IsTube σ) (hσ' : IsTube σ')
    {h h' : N → ℝ} (hh : IsCompactSide h) (hS : SpheresBoundBalls {x | 0 < h x})
    [NoncompactSpace N] (hR : IsPeripherallyRigid N h')
    (Θ : {x // 0 ≤ h x} ≃ₜ knotExterior σ) (ε : {x // h x = 0} ≃ₜ Torus)
    (hΘ : ∀ x, Θ (edgeIncl h x) = hσ.isTubeFamily.boundaryTorus () (ε x))
    (Θ' : {x // 0 ≤ h' x} ≃ₜ knotExterior σ') (ε' : {x // h' x = 0} ≃ₜ Torus)
    (hΘ' : ∀ x, Θ' (edgeIncl h' x) = hσ'.isTubeFamily.boundaryTorus () (ε' x))
    (φ : FundamentalGroup ↥(tubeCore σ)ᶜ (hσ.torusToCompl 1) ≃*
      FundamentalGroup ↥(tubeCore σ')ᶜ (hσ'.torusToCompl 1))
    (g : FundamentalGroup ↥(tubeCore σ')ᶜ (hσ'.torusToCompl 1))
    (hμ : φ (FundamentalGroup.mapOfEq hσ.torusToCompl rfl (torusBaseClass 1 0)) =
      g * FundamentalGroup.mapOfEq hσ'.torusToCompl rfl (torusBaseClass 1 0) * g⁻¹)
    (hℓ : φ (FundamentalGroup.mapOfEq hσ.torusToCompl rfl (torusBaseClass 0 1)) =
      g * FundamentalGroup.mapOfEq hσ'.torusToCompl rfl (torusBaseClass 0 1) * g⁻¹) :
    ∃ e : knotExterior σ ≃ₜ knotExterior σ',
      ∀ t, e (hσ.isTubeFamily.boundaryTorus () t) = hσ'.isTubeFamily.boundaryTorus () t := by
  obtain ⟨ψ, hψ⟩ := exists_mulEquiv_knotExterior hσ hσ' (φ.trans (MulAut.conj g⁻¹))
    (by rw [MulEquiv.trans_apply, hμ, MulAut.conj_apply]; group)
    (by rw [MulEquiv.trans_apply, hℓ, MulAut.conj_apply]; group)
  set b := ε.trans ε'.symm with hb
  have : PathConnectedSpace {x // h x = 0} :=
    ε.symm.surjective.pathConnectedSpace ε.symm.continuous
  let x₀ := ε.symm 1
  have hb₀ : ε' (b x₀) = 1 := by simp [hb, x₀]
  have h₀ : Θ (edgeIncl h x₀) = hσ.isTubeFamily.boundaryTorus () 1 := by
    rw [hΘ, ε.apply_symm_apply]
  have h₀' : Θ' (edgeIncl h' (b x₀)) = hσ'.isTubeFamily.boundaryTorus () 1 := by
    rw [hΘ', hb₀]
  obtain ⟨e, he⟩ := exists_mulEquiv_mapOfEq Θ h₀
  obtain ⟨e', he'⟩ := exists_mulEquiv_mapOfEq Θ' h₀'
  obtain ⟨P⟩ : Nonempty (BoundaryPathIso (edgeIncl h) (edgeIncl h') (b : C(_, _))) := by
    refine nonempty_boundaryPathIso x₀ ((e.trans ψ).trans e'.symm) fun α =>
      e'.symm_apply_eq.2 ?_
    have hε : (ε : C({x // h x = 0}, Torus)) x₀ = 1 := ε.apply_symm_apply 1
    show ψ (e (FundamentalGroup.map (edgeIncl h) x₀ α)) = _
    rw [he, he', mapOfEq_rfl, mapOfEq_rfl (edgeIncl h'),
      mapOfEq_rfl (b : C({x // h x = 0}, {x // h' x = 0})) x₀ α]
    let i : C(Torus, knotExterior σ) := ⟨_, hσ.continuous_boundaryTorus⟩
    let i' : C(Torus, knotExterior σ') := ⟨_, hσ'.continuous_boundaryTorus⟩
    let εc : C({x // h x = 0}, Torus) := ε
    let bc : C({x // h x = 0}, {x // h' x = 0}) := b
    have hc : (i.comp εc) x₀ = hσ.isTubeFamily.boundaryTorus () 1 := congrArg i hε
    have hc' : (i'.comp εc) x₀ = hσ'.isTubeFamily.boundaryTorus () 1 := congrArg i' hε
    have hd : ((Θ' : C(_, knotExterior σ')).comp ((edgeIncl h').comp bc)) x₀ =
      hσ'.isTubeFamily.boundaryTorus () 1 := h₀'
    refine (congrArg ψ ((mapOfEq_comp _ _ rfl h₀ h₀ α).trans ((mapOfEq_congr
      (g := i.comp εc) (ContinuousMap.ext hΘ) _ hc α).trans
      (mapOfEq_comp i εc hε rfl hc α).symm))).trans ((hψ _).trans ?_)
    refine ((mapOfEq_comp i' εc hε rfl hc' α).trans ((mapOfEq_congr
      (ContinuousMap.ext fun x => ((hΘ' _).trans (by simp [i', εc, bc, hb])).symm) _ hd α).trans
      ?_))
    exact ((congrArg _ (mapOfEq_comp (edgeIncl h') bc rfl rfl rfl α)).trans
      (mapOfEq_comp (Θ' : C(_, knotExterior σ')) ((edgeIncl h').comp bc) rfl h₀' hd α)).symm
  obtain ⟨H, hH, -⟩ := hR h hh hS hh.isCompact.ne_univ b P
  refine ⟨(Θ.symm.trans H).trans Θ', fun t => ?_⟩
  obtain ⟨x, rfl⟩ := ε.surjective t
  show Θ' (H (Θ.symm (hσ.isTubeFamily.boundaryTorus () (ε x)))) = _
  rw [← hΘ, Θ.symm_apply_apply, hH, hΘ']
  simp [hb]

/-- Two smooth orientation-preserving tubes, with exteriors given as sides in space the second of
which is peripherally rigid, have ambient isotopic directed cores as soon as an isomorphism of the
groups of the complements carries meridian and longitude to meridian and longitude, up to one
conjugation. -/
theorem areAmbientIsotopicOriented_of_mulEquiv {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {σ σ' : SolidTorus → SphereThree}
    (hs : IsSmoothTube σ) (hs' : IsSmoothTube σ') (ho : IsOrientationPreservingTube σ)
    (ho' : IsOrientationPreservingTube σ') (hσ : IsTube σ) (hσ' : IsTube σ')
    {h h' : N → ℝ} (hh : IsCompactSide h) (hS : SpheresBoundBalls {x | 0 < h x})
    [NoncompactSpace N] (hR : IsPeripherallyRigid N h')
    (Θ : {x // 0 ≤ h x} ≃ₜ knotExterior σ) (ε : {x // h x = 0} ≃ₜ Torus)
    (hΘ : ∀ x, Θ (edgeIncl h x) = hσ.isTubeFamily.boundaryTorus () (ε x))
    (Θ' : {x // 0 ≤ h' x} ≃ₜ knotExterior σ') (ε' : {x // h' x = 0} ≃ₜ Torus)
    (hΘ' : ∀ x, Θ' (edgeIncl h' x) = hσ'.isTubeFamily.boundaryTorus () (ε' x))
    (φ : FundamentalGroup ↥(tubeCore σ)ᶜ (hσ.torusToCompl 1) ≃*
      FundamentalGroup ↥(tubeCore σ')ᶜ (hσ'.torusToCompl 1))
    (g : FundamentalGroup ↥(tubeCore σ')ᶜ (hσ'.torusToCompl 1))
    (hμ : φ (FundamentalGroup.mapOfEq hσ.torusToCompl rfl (torusBaseClass 1 0)) =
      g * FundamentalGroup.mapOfEq hσ'.torusToCompl rfl (torusBaseClass 1 0) * g⁻¹)
    (hℓ : φ (FundamentalGroup.mapOfEq hσ.torusToCompl rfl (torusBaseClass 0 1)) =
      g * FundamentalGroup.mapOfEq hσ'.torusToCompl rfl (torusBaseClass 0 1) * g⁻¹) :
    AreAmbientIsotopicOriented (σ ∘ SolidTorus.core) (σ' ∘ SolidTorus.core) := by
  obtain ⟨e, he⟩ :=
    exists_exteriorHomeomorph_of_mulEquiv hσ hσ' hh hS hR Θ ε hΘ Θ' ε' hΘ' φ g hμ hℓ
  exact areAmbientIsotopicOriented_of_exteriorHomeomorph hs hs' ho ho' hσ hσ' e he

end Canon

end
