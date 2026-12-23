import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.Induction
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SurfaceCut
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SurfaceStep
import Canon.Other.Proofs.Manifold.ThreeManifold.Incompressible

/-!
# The surface cut of a stage

A stage with a map to the circle that has no lift on its edge is cut along the bounded surface of
the map: discs retreat into the cut side and covers exhausted by balls pass back from it.

## Main results

* `Canon.Chartwise.IsStage.hasSurfaceCut_of_circleMap`
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff

namespace Canon.Chartwise

/-- Discs retreat from a set into a π₁-injective subset of it. -/
theorem discsRetreat_of_isPi1Injective {N : Type*} [TopologicalSpace N] {X Y : Set N}
    {G : Set X} (hY : Y = Subtype.val '' G) (hinj : IsPi1Injective G) : DiscsRetreat X Y := by
  subst hY
  let e : G ≃ₜ ↥(Subtype.val '' G) := IsEmbedding.subtypeVal.homeomorphImage G
  let k : C(↥(Subtype.val '' G), G) := e.symm
  let i : C(G, X) := ⟨Subtype.val, continuous_subtype_val⟩
  refine DiscsRetreat.of_injective (i.comp k) (fun y => congrArg Subtype.val (e.apply_symm_apply y))
    fun y => ?_
  have hk : Injective (FundamentalGroup.map k y) :=
    ((FundamentalGroupoidFunctor.equivOfHomotopyEquiv e.symm.toHomotopyEquiv
      ).fullyFaithfulFunctor.map_bijective _ _).1
  intro a b hab
  refine hk (hinj (k y) ?_)
  induction a using Path.Homotopic.Quotient.ind with | mk p => ?_
  induction b using Path.Homotopic.Quotient.ind with | mk q => ?_
  exact hab

/-- A set is π₁-injective when in each of its components a loop that dies in the space dies. -/
theorem isPi1Injective_of_homotopic_refl {M : Type*} [TopologicalSpace M] {G : Set M}
    (h : ∀ (y : M) (a : connectedComponentIn G y) (γ : Path a a),
      (γ.map continuous_subtype_val).Homotopic (Path.refl (a : M)) → γ.Homotopic (Path.refl a)) :
    IsPi1Injective G := fun x => by
  refine (injective_iff_map_eq_one _).2 fun γ hγ => ?_
  induction γ using Path.Homotopic.Quotient.ind with | mk p => ?_
  let a : connectedComponentIn G (x : M) := ⟨x, mem_connectedComponentIn x.2⟩
  have hmem : ∀ t, (p t : M) ∈ connectedComponentIn G (x : M) := fun t =>
    (isPreconnected_range (continuous_subtype_val.comp p.continuous)).subset_connectedComponentIn
      ⟨0, congrArg Subtype.val p.source⟩ (range_subset_iff.2 fun s => (p s).2) (mem_range_self t)
  let q : Path a a :=
    { toFun := fun t => ⟨p t, hmem t⟩
      continuous_toFun := (continuous_subtype_val.comp p.continuous).subtype_mk _
      source' := Subtype.ext (congrArg Subtype.val p.source :)
      target' := Subtype.ext (congrArg Subtype.val p.target :) }
  exact Path.Homotopic.Quotient.eq.2 (((h _ a q (Path.Homotopic.Quotient.exact hγ)).map
    ⟨inclusion (connectedComponentIn_subset G (x : M)), continuous_inclusion _⟩).pathCast rfl rfl)

variable {N : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {O : Set N} {h : N → ℝ}

/-- Covers exhausted by balls pass back from the cut side of a π₁-injective surface of a connected
side, each component of which meets the boundary. -/
theorem hasBallCovers_of_cutFunction [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ h x}]
    [IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ h x}] (hh : IsCompactSide h) (hc : IsConnected {x | 0 ≤ h x})
    {S : Set {x // 0 ≤ h x}} (hS : IsSmoothTwoSidedSurface S) (hinj : IsPi1Injective S)
    (hmeet : ∀ x ∈ S, (connectedComponentIn S x ∩ manifoldBoundary 3 {x // 0 ≤ h x}).Nonempty)
    (D : CutFrame S) {k : N → ℝ} (hk : IsCompactSide k)
    (hset : {x | 0 ≤ k x} = Subtype.val '' {x | 1 / 2 ≤ D.cutFunction x})
    (hball : HasBallCovers k) :
    HasBallCovers h := by
  have : CompactSpace {x // 0 ≤ h x} := isCompact_iff_compactSpace.1 hh.isCompact
  have : ConnectedSpace {x // 0 ≤ h x} := isConnected_iff_connectedSpace.1 hc
  let G : Set {x // 0 ≤ h x} := {x | 1 / 2 ≤ D.cutFunction x}
  let Φ : G ≃ₜ {x | 0 ≤ k x} :=
    (IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr hset.symm)
  have := hk.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace G :=
    locallyPathConnectedSpace_of_isLocalHomeomorph Φ.isLocalHomeomorph
  exact fun x hx V _ q hq =>
    D.isBallExhausted_universalCover hS hinj (fun x hx => .inl (hmeet x hx)) (fun y hy =>
      (isBallExhausted_components_of_homeomorph Φ (fun z hz => hball z hz) hy).2) V _
        (isUniversalCover_homeomorph_comp hq (Homeomorph.setCongr
          ((connectedComponentIn_subset _ _).antisymm
            (hc.isPreconnected.subset_connectedComponentIn hx subset_rfl))))

/-- A stage with a map to the circle without lift on the edge has a surface cut. -/
theorem IsStage.hasSurfaceCut_of_circleMap (hs : IsStage O h) {g : N → Circle}
    (hg : ContinuousOn g {x | 0 ≤ h x})
    (hno : ¬ ∃ θ : N → ℝ, ContinuousOn θ {x | h x = 0} ∧ ∀ x, h x = 0 → Circle.exp (θ x) = g x) :
    HasSurfaceCut h := by
  obtain ⟨g', hg', hgg, cs, hM, -, -, -, S, D, h', hS, hinj, hb, hh', hb', hsub, hlift, hset⟩ :=
    hs.isCompactSide.exists_surfaceCut hs.isConnected hs.spheresBoundBalls hg hno
  have : CompactSpace {x // 0 ≤ h x} := isCompact_iff_compactSpace.1 hs.isCompactSide.isCompact
  have : ConnectedSpace {x // 0 ≤ h x} := isConnected_iff_connectedSpace.1 hs.isConnected
  exact ⟨g', h', hg', fun ⟨θ, hθ, hθg⟩ => hno ⟨θ, hθ, fun x hx => (hθg x hx).trans (hgg hx)⟩,
    hh', hb', hsub, hlift, discsRetreat_of_isPi1Injective (G := {x | 1 / 2 ≤ D.cutFunction x}) hset
    (isPi1Injective_of_homotopic_refl fun y a γ =>
      D.homotopic_refl_of_component hS hinj (fun x hx => .inl (hb x hx)) a γ),
    hasBallCovers_of_cutFunction hs.isCompactSide hs.isConnected hS hinj hb D hh' hset⟩

end Canon.Chartwise
