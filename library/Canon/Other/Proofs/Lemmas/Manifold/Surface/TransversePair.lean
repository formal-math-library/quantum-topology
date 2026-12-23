import Canon.Other.Proofs.Lemmas.Manifold.Surface.CircleLevel
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Dual
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HomTwoCard
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.SurfaceType
import Canon.Other.Proofs.Lemmas.Topology.CircleMaps

/-!
# Two curves crossing once

A closed connected oriented surface of positive genus has a map to the circle without lift, hence
a curve that does not separate, and a curve crossing that one once.

## Main results

* `exists_circleMap_no_lift`, `exists_transverse_pair`.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {S : ClosedOrientedManifold 2} [ConnectedSpace S.carrier] {g : ℕ}

/-- A closed connected oriented surface of positive genus has a map to the circle without lift. -/
theorem exists_circleMap_no_lift (hg : 1 ≤ g) (hS : homTwoCard S.carrier = 2 ^ (2 * g)) :
    ∃ f : C(S.carrier, Circle), ¬ ∃ θ : C(S.carrier, ℝ), ∀ x, Circle.exp (θ x) = f x := by
  obtain ⟨e, -⟩ := ClosedOrientedManifold.exists_diffeomorph_of_homTwoCard hS
  obtain ⟨F, hF⟩ := StandardSurface.exists_commHom (g := g)
    (fun _ => Multiplicative.ofAdd (1 : ℤ)) fun _ => 1
  obtain ⟨hx, -⟩ := hF 0 hg
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := S.carrier)
  set x₀ := e.symm (StandardSurface.base g)
  let E : C(S.carrier, HandlebodyProfile.Surface g) := ⟨e, e.continuous⟩
  have hE : E x₀ = StandardSurface.base g := e.apply_symm_apply _
  let M := FundamentalGroup.mapOfEq E hE
  obtain ⟨f, a, ha, hf⟩ := CircleMaps.exists_circleMap (fun x => by
    obtain ⟨U, -, hU, hxU, hs⟩ := exists_isOpen_isSimplyConnected_subset
      (𝓡 2) x univ Filter.univ_mem
    exact ⟨U, hU, hxU, hs.simplyConnectedSpace⟩) x₀
    (Abelianization.lift (F.comp M)).toAdditiveLeft
  refine ⟨f, fun ⟨θ, hθ⟩ => ?_⟩
  have hsurj : ∀ (b : HandlebodyProfile.Surface g) (hb : E x₀ = b),
      Surjective (FundamentalGroup.mapOfEq E hb) := by
    rintro _ rfl w
    obtain ⟨z, hz⟩ := (fundamentalGroup_map_bijective_of_homeomorph e.toHomeomorph x₀).2 w
    refine ⟨z, ?_⟩
    rw [FundamentalGroup.mapOfEq_apply]
    induction z using Path.Homotopic.Quotient.ind with | mk γ => exact hz
  obtain ⟨z, hz⟩ := hsurj _ hE ((StandardSurface.loops g).x 0)
  have h := hf (abelianizedClass z)
  rw [CircleMaps.circleTurns_eq_zero θ f hθ, AddMonoidHom.zero_apply] at h
  have h1 : (Abelianization.lift (F.comp M)).toAdditiveLeft (abelianizedClass z) = 1 := by
    show (F (M z)).toAdd = 1
    rw [hz, hx]
    rfl
  rw [h1] at h
  simp [Real.pi_ne_zero] at h

/-- A closed connected oriented surface of positive genus has two curves crossing once. -/
theorem exists_transverse_pair (hg : 1 ≤ g) (hS : homTwoCard S.carrier = 2 ^ (2 * g)) :
    ∃ γ δ : SimpleClosedCurve (𝓡 2) S.carrier,
      γ.IsTransverse δ ∧ (γ.range ∩ δ.range).ncard = 1 := by
  obtain ⟨f, hf⟩ := exists_circleMap_no_lift hg hS
  obtain ⟨γ, -, hγ⟩ := exists_nonseparating_curve_of_no_lift S
    (Classical.arbitrary S.carrier) f hf
  obtain ⟨δ, -, hδ, hone⟩ := exists_dual S.orientation isOpen_univ (subset_univ γ.range)
    (by rwa [← compl_eq_univ_sdiff])
  exact ⟨γ, δ, hδ, hone⟩

end Canon

end
