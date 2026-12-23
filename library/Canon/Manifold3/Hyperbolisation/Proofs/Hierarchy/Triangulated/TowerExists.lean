/-
Towers over the sides of a hierarchy.
-/
import Canon.Manifold3.Hierarchy.Proofs.CutUnique
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerComponents
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerStep

/-!
# Towers over compact sides

If least surfaces have normal copies, every component of a side with data of a level has towers of
polyhedral cuts: the induction passes the
data down along the cuts of the witness hierarchy and the towers up.

## Main results

* `Manifold3.Hyperbolisation.hasTowers_of_normalSurfaces`
-/

noncomputable section

open Set Topology Manifold3
open NormalSurfaces NormalSurfaces.Haken.Hierarchy
open Canon.Chartwise (IsCompactSide SpheresBoundBalls DiscsRetreat IsStage)
open scoped Manifold ContDiff

namespace Manifold3.Hyperbolisation

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

omit [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] in
/-- The data of a cut pass to the components of the side after it. -/
private theorem hasTowers_of_core {Inv : LevelProperty} {k k' : N → ℝ}
    [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ k x}] [IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ k x}]
    {S : Set {x // 0 ≤ k x}} (D : Canon.CutFrame S)
    [LocallyConnectedSpace {x // 0 ≤ k x}] (φ : D.cutCore ≃ₜ {x // 0 ≤ k' x})
    (hR : ∀ d : LevelDatum Inv {x // 0 ≤ k' x}, HasTowers d.carrier d.cusp d.sides d.graph)
    (d : LevelDatum Inv {x // 0 ≤ k x}) (hdisj : Disjoint S (connectedComponent d.point)) :
    HasTowers d.carrier d.cusp d.sides d.graph := by
  set U := connectedComponent d.point
  have hU : IsClopen U := isClopen_connectedComponent
  have hUcore : U ⊆ D.cutCore := by
    rintro z hz ⟨⟨x, t⟩, -, rfl⟩
    have hline : IsPreconnected (range fun r : Ioo (-3 : ℝ) 3 => D.slab (x, r)) := by
      have : PreconnectedSpace (Ioo (-3 : ℝ) 3) :=
        isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
      exact isPreconnected_range (D.isOpenEmbedding.continuous.comp (by fun_prop))
    exact Set.disjoint_left.1 hdisj x.2 (hline.subset_isClopen hU ⟨_, ⟨t, rfl⟩, hz⟩
      ⟨⟨0, by norm_num⟩, D.slab_zero x⟩)
  have : PreconnectedSpace U :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponent
  let ι : U → D.cutCore := Set.inclusion hUcore
  have hr : IsClopen (range ι) := by
    rw [range_inclusion]
    exact hU.preimage continuous_subtype_val
  let u : U := ⟨d.point, mem_connectedComponent⟩
  obtain ⟨a⟩ := nonempty_homeomorph_connectedComponent (IsEmbedding.inclusion hUcore) hr u
  obtain ⟨b⟩ := nonempty_homeomorph_connectedComponent φ.isEmbedding
    (φ.surjective.range_eq ▸ isClopen_univ) (ι u)
  obtain ⟨c⟩ := nonempty_homeomorph_connectedComponent_self u
  obtain ⟨d', hd'⟩ := d.exists_transport (y := φ (ι u)) ⟨(c.symm.trans a).trans b⟩
  exact hd' (hR d')

/-- **Towers over a side.** -/
theorem hasTowers_of_normalSurfaces {Inv : LevelProperty}
    (hgood : HasNormalSurfaces Inv N) (hballInv : IsBallProperty Inv)
    (oN : Canon.ManifoldOrientation (𝓡 3) N) (hN : SpheresBoundBalls (univ : Set N))
    {h : N → ℝ} (hh : IsCompactSide h) (hb : SpheresBoundBalls {x | 0 < h x})
    (hr : DiscsRetreat univ {x | 0 ≤ h x}) (hne : {x | 0 ≤ h x} ≠ univ)
    (d : LevelDatum Inv {x // 0 ≤ h x}) : HasTowers d.carrier d.cusp d.sides d.graph := by
  classical
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have hor : Canon.IsOrientableManifold 3 N :=
    Canon.isOrientableManifold_of_manifoldOrientation oN
  obtain ⟨α, β, _, _, _, _, μ, ν, hnormal⟩ := hgood
  let Bad : (N → ℝ) → Prop := fun k => ∃ d : LevelDatum Inv {x // 0 ≤ k x},
    ¬ HasTowers d.carrier d.cusp d.sides d.graph
  let μ' : ∀ k : N → ℝ, Set {x // 0 ≤ k x} → WithBot α := fun k S =>
    if hk : Bad k then ↑(μ k hk.choose S) else ⊥
  let ν' : (N → ℝ) → Set N → WithBot β := fun k J =>
    if hk : Bad k then ↑(ν k hk.choose J) else ⊥
  refine property_of_minimal_witness_cuts ν' μ' oN hN
    (R := fun k => ∀ d : LevelDatum Inv {x // 0 ≤ k x},
      HasTowers d.carrier d.cusp d.sides d.graph) ?_ ?_ ?_ ?_ hh hb hr hne d
  · intro h₁ k₁ _ _ hk e d
    obtain ⟨d', hd'⟩ := d.exists_transport (nonempty_homeomorph_connectedComponent e.isEmbedding
      (e.surjective.range_eq ▸ isClopen_univ) d.point)
    exact hd' (hk d')
  · intro h₁ hh₁ hcomp d
    have : LocallyPathConnectedSpace {x // 0 ≤ h₁ x} := hh₁.locallyPathConnectedSpace
    obtain ⟨k, -, hk0, hk⟩ := hcomp d.point.1 d.point.2
    let e : connectedComponent d.point ≃ₜ {x // 0 ≤ k x} :=
      (nonempty_homeomorph_connectedComponentIn (A := {x | 0 ≤ h₁ x}) d.point).some.trans
        (Homeomorph.setCongr hk0.symm)
    have : ConnectedSpace (connectedComponent d.point) :=
      isConnected_iff_connectedSpace.1 isConnected_connectedComponent
    have : PreconnectedSpace {x // 0 ≤ k x} :=
      e.surjective.denseRange.preconnectedSpace e.continuous
    let y : {x // 0 ≤ k x} := e ⟨d.point, mem_connectedComponent⟩
    obtain ⟨d', hd'⟩ := d.exists_transport (y := y)
      ⟨e.trans (nonempty_homeomorph_connectedComponent_self y).some.symm⟩
    exact hd' (hk d')
  · rintro k - ⟨φ⟩ d
    have : PreconnectedSpace {x // 0 ≤ k x} := by
      have : ConnectedSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
        isConnected_iff_connectedSpace.1 ((convex_closedBall _ _).isConnected
          ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
      exact φ.symm.surjective.denseRange.preconnectedSpace φ.symm.continuous
    have hball : Nonempty (d.carrier ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      ⟨d.model.symm.trans ((nonempty_homeomorph_connectedComponent_self d.point).some.trans φ)⟩
    obtain ⟨h1, h2⟩ := hballInv d.E _ _ _ _ d.level d.property hball
    refine hasTowers_of_ball d.level hball.some.symm ?_ h2
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    rwa [← (IsClosed.isClosedEmbedding_subtypeVal
      (Canon.GluingSpines.isCompact_of_isCompactPolyhedron
        d.level.isCompactPolyhedron).isClosed).closure_image_eq,
      image_sdiff Subtype.val_injective, Subtype.image_preimage_coe,
      inter_eq_right.2 (d.level.cusp_subset.trans (setBoundary_subset _))]
  intro k k' _ _ S D hk hbk hS hSc hw hval hbd hinv hleast hk' hcore hR d₀
  by_contra hd₀
  have hbad : Bad k := ⟨d₀, hd₀⟩
  set d := hbad.choose
  refine hbad.choose_spec ?_
  have : LocallyPathConnectedSpace {x // 0 ≤ k x} := hk.locallyPathConnectedSpace
  have : CompactSpace {x // 0 ≤ k x} := isCompact_iff_compactSpace.1 hk.isCompact
  obtain ⟨φ⟩ := hcore
  set U := connectedComponent d.point
  have hU : IsClopen U := isClopen_connectedComponent
  by_cases hmeet : (S ∩ U).Nonempty
  swap
  · exact hasTowers_of_core D φ hR d
      (Set.disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hmeet))
  have hSU : S ⊆ U := hSc.isPreconnected.subset_isClopen hU hmeet
  have hB : TopManifold.boundary 3 {x // 0 ≤ k x} = Canon.manifoldBoundary 3 {x // 0 ≤ k x} :=
    TopManifold.boundary_eq_other_of_chartedSpace
  have hrim : (S ∩ TopManifold.boundary 3 {x // 0 ≤ k x}).Nonempty := by
    rw [hB]
    rcases hleast with ⟨-, ⟨e, -, he, -⟩, -⟩ | ⟨-, hS', -⟩
    · refine (image_nonempty (f := Subtype.val)).1 ?_
      rw [he]
      exact (NormedSpace.sphere_nonempty.2 zero_le_one).image _
    · exact hS'.2.2.2.1
  obtain ⟨S', H, hband, htrans, hnorm, ⟨g, hg⟩, hchild⟩ := hnormal k S D d hk hbk hS hSc hw hval
    hbd hinv hSU <| hleast.imp
      (fun h => ⟨h.1, h.2.1, fun e he hno => by
        simpa only [ν', dif_pos hbad, WithBot.coe_le_coe] using h.2.2 e he hno⟩)
      (fun h => ⟨h.1, h.2.1, fun T hT => by
        simpa only [μ', dif_pos hbad, WithBot.coe_le_coe] using h.2.2 T hT⟩)
  -- the component and its surface
  have : ConnectedSpace U := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hval_open : IsOpenEmbedding (Subtype.val : U → {x // 0 ≤ k x}) :=
    hU.2.isOpenEmbedding_subtypeVal
  have hval_closed : IsClosed (range (Subtype.val : U → {x // 0 ≤ k x})) := by
    rw [Subtype.range_coe]
    exact hU.1
  have horU : Canon.IsOrientableManifold 3 d.carrier :=
    ((hk.isOrientableManifold hor).of_isOpenEmbedding hval_open).of_homeomorph g
  have hirr : IsIrreducible d.carrier :=
    ((isIrreducible_side oN hk hbk).of_isOpenEmbedding_of_isClosed_range hval_open
      hval_closed).of_isOpenEmbedding_of_isClosed_range g.symm.isOpenEmbedding
      (g.symm.surjective.range_eq ▸ isClosed_univ)
  have hcarrier : ConnectedSpace d.carrier := g.surjective.connectedSpace g.continuous
  have hrimA : ((Subtype.val ⁻¹' S' : Set d.carrier) ∩
      TopManifold.boundary 3 d.carrier).Nonempty := by
    obtain ⟨z, hz, hzb⟩ := hrim
    refine ⟨g ⟨z, hSU hz⟩, hg ▸ mem_image_of_mem g hz, ?_⟩
    rw [← TopManifold.image_boundary g]
    exact mem_image_of_mem g
      ((TopManifold.mem_boundary_iff_of_isOpenEmbedding hval_open ⟨z, hSU hz⟩).1 hzb)
  -- the cut space is the part of the core over the component
  let V : Set U := Subtype.val ⁻¹' D.cutCore
  have hVcut : IsCutAlong (Subtype.val ⁻¹' S : Set U) V :=
    isCutAlong_restrict hU hSU (isCutAlong_cutCore hS.1.isCompact D)
  let ι : V → D.cutCore := fun v => ⟨v.1.1, v.2⟩
  have hι : IsEmbedding ι := (IsEmbedding.of_comp_iff (f := ι) IsEmbedding.subtypeVal).1
    ((IsEmbedding.subtypeVal (p := (· ∈ U))).comp (IsEmbedding.subtypeVal (p := (· ∈ V))))
  have hιr : IsClopen (range ι) := by
    rw [show range ι = (Subtype.val ⁻¹' U : Set D.cutCore) from
      Set.ext fun z => ⟨fun ⟨v, hv⟩ => hv ▸ v.1.2, fun hz => ⟨⟨⟨z, hz⟩, z.2⟩, rfl⟩⟩]
    exact hU.preimage continuous_subtype_val
  have hcoreM : TopManifold.IsTopologicalManifold 3 D.cutCore :=
    (TopManifold.IsTopologicalManifold.ofOther (hk'.isOrientableManifold hor).1).of_isOpenEmbedding
      φ.isOpenEmbedding
  have hVM : TopManifold.IsTopologicalManifold 3 V :=
    hcoreM.of_isOpenEmbedding ⟨hι, hιr.2⟩
  have hScpt : IsCompact (Subtype.val ⁻¹' S : Set U) := by
    rw [IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hSU]
    exact hS.1.isCompact
  have hpull : ∀ Z : Set d.carrier, IsCutAlong (Subtype.val ⁻¹' S') Z →
      Nonempty (Z ≃ₜ V) := fun Z hZ => by
    have hZ' : IsCutAlong (Subtype.val ⁻¹' S : Set U) (g.symm '' Z) := by
      have := TorusFamily.isCutAlong_image g.symm hZ
      rwa [← hg, ← image_comp, g.symm_comp_self, image_id] at this
    obtain ⟨w⟩ := nonempty_homeomorph_of_isCutAlong hScpt hZ' hVcut
    exact ⟨(g.symm.image Z).trans w⟩
  obtain ⟨A', hA'p, hA'M, hA'inj, hA'g, hA'pre, ⟨Z, hZ, ⟨ζ⟩⟩, hmaps, hsplit⟩ :=
    exists_bandCut d.level.isCompactPolyhedron hband fun Z hZ => by
      obtain ⟨w⟩ := hpull Z hZ
      exact hVM.of_isOpenEmbedding w.isOpenEmbedding
  have hA' : IsBandCut d.carrier S' A' :=
    ⟨hA'p, hA'M, hA'inj, hA'g, hA'pre, hmaps, hband.surface_subset.trans hband.subset, hsplit⟩
  obtain ⟨w⟩ := hpull Z hZ
  let η : A' → {x // 0 ≤ k' x} := fun a => φ (ι (w (ζ.symm a)))
  have hη : IsEmbedding η := φ.isEmbedding.comp (hι.comp ((ζ.symm.trans w).isEmbedding))
  have hηr : IsClopen (range η) := by
    rw [show η = φ ∘ ι ∘ (ζ.symm.trans w) from rfl, range_comp φ, range_comp ι,
      (ζ.symm.trans w).surjective.range_eq, image_univ]
    exact ⟨φ.isClosedMap _ hιr.1, φ.isOpenMap _ hιr.2⟩
  have : LocallyConnectedSpace A' := by
    have := hA'M.toOther.locallyPathConnectedSpace
    infer_instance
  refine hasTowers_of_cut d.level horU hirr (isConnected_iff_connectedSpace.2 hcarrier) hband
    (hrimA.imp' Subtype.val fun z hz => ⟨hz.1, z, hz.2, rfl⟩) htrans hnorm hA' fun a ha => ?_
  have hpre : (Subtype.val ⁻¹' connectedComponentIn A' a : Set A') =
      connectedComponent ⟨a, ha⟩ := by
    rw [connectedComponentIn_eq_image ha]
    exact preimage_image_eq _ Subtype.val_injective
  obtain ⟨c₁⟩ := nonempty_homeomorph_connectedComponent hη hηr ⟨a, ha⟩
  obtain ⟨c₂⟩ := nonempty_homeomorph_connectedComponentIn (⟨a, ha⟩ : A')
  exact hR
    { point := η ⟨a, ha⟩, E := d.E × ℝ, carrier := connectedComponentIn A' a, cusp := _,
      sides := _,
      graph := _, model := c₁.symm.trans c₂,
      level := (isTowerLevel_cut d.level hband hA').inter
        (hpre ▸ isClopen_connectedComponent) (connectedComponentIn_subset _ _),
      property := hchild A' hA' ⟨a, ha⟩ }

end Manifold3.Hyperbolisation

end
