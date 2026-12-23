import Canon.Other.Proofs.Lemmas.Manifold.HakenTransport
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.OfDiscsRetreat
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.BoundaryExistence
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.BoundaryFix
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ClosedExistence
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ClosedUniqueness
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.IsotopicHierarchy
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ModelTransport
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.PositionClosed
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle

/-!
# The two halves of Waldhausen's theorem

An isomorphism that preserves peripheral structure is induced by a homeomorphism, through the
models with and without boundary. Homeomorphisms that agree on fundamental groups up to inner
automorphisms are isotopic: in a closed model a homeomorphism inducing the identity is isotopic to
it, and in a side model such a homeomorphism is first moved to one that fixes the path classes of
the edge, as the edge is malnormal outside interval bundles, and then to the identity by isotopic
rigidity.

## Main results

* `Canon.Chartwise.isIsotopicallyRigid_of_discsRetreat`
* `Canon.exists_homeomorph_inducing_of_isHaken`
* `Canon.areIsotopic_of_isHaken`
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff Topology.Homotopy
open Path.Homotopic (Quotient)

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- An isomorphism of the groups of Haken manifolds with π₁-injective boundary that preserves
peripheral structure is induced by a homeomorphism when the target is no interval bundle. -/
theorem exists_homeomorph_inducing_of_isHaken
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] (hM : IsHaken M) (hN : IsHaken N)
    (hM₀ : IsPi1Injective (manifoldBoundary 3 M)) (hN₀ : IsPi1Injective (manifoldBoundary 3 N))
    (hI : ¬ IsIntervalBundleOverSurface M) {y : N} {x : M}
    (φ : FundamentalGroup N y ≃* FundamentalGroup M x) (hφ : PreservesPeripheralStructure φ) :
    ∃ h : N ≃ₜ M, InducesOnFundamentalGroup (h : C(N, M)) φ.toMonoidHom := by
  have := hM.pathConnectedSpace
  have := hN.pathConnectedSpace
  rcases eq_empty_or_nonempty (manifoldBoundary 3 N) with hNb | hNb
  · exact exists_homeomorph_inducing_of_isHaken_closed hN hM hNb
      (hφ.manifoldBoundary_eq_empty_iff.1 hNb) φ
  obtain ⟨N', _, ⟨eN⟩⟩ := hN.isIrreducible.1.exists_homeomorph_type
  obtain ⟨M', _, ⟨eM⟩⟩ := hM.isIrreducible.1.exists_homeomorph_type
  have hMb : (manifoldBoundary 3 M).Nonempty := nonempty_iff_ne_empty.2 fun h =>
    hNb.ne_empty (hφ.manifoldBoundary_eq_empty_iff.2 h)
  exact exists_homeomorph_inducing_of_model hφ eN eM fun φ' hφ' =>
    IsHaken.exists_homeomorph_inducing_of_boundary (hM.of_homeomorph eM) (hN.of_homeomorph eN)
      (image_manifoldBoundary eM ▸ hM₀.image eM) (image_manifoldBoundary eN ▸ hN₀.image eN)
      (fun h => hI (h.of_homeomorph eM)) (image_manifoldBoundary eM ▸ hMb.image eM)
      (image_manifoldBoundary eN ▸ hNb.image eN) φ' hφ'

/-- A boundary whose group is normalised, along a loop, by what is no class of the boundary is
connected and has groups of index two. -/
theorem IsTopologicalManifoldWithBoundary.index_eq_two_of_normalized_boundary {X A : Type}
    [TopologicalSpace X] [TopologicalSpace A] [CompactSpace X] [PathConnectedSpace X]
    (hX : IsTopologicalManifoldWithBoundary 3 X) (hπ : ∀ x : X, Subsingleton (π_ 2 X x))
    {ι : C(A, X)} (hι : IsEmbedding ι) (hrange : range ι = manifoldBoundary 3 X)
    (hinj : ∀ a, Injective (FundamentalGroup.map ι a)) {a : A} (g : Quotient (ι a) (ι a))
    (hg : ∀ η : Quotient a a, η.map ι ≠ g)
    (hnorm : ∀ β : Quotient a a, ∃ α : Quotient a a, (α.map ι).trans g = g.trans (β.map ι)) :
    ConnectedSpace A ∧ ∀ c, (FundamentalGroup.map ι c).range.index = 2 := by
  have hpaths := hX.path_boundary_or_of_nested_boundary_groups hπ hι hrange (hinj a) g hg hnorm
  have hconn : ∀ z, Joined a z := fun z => by
    rcases hpaths z (.mk (PathConnectedSpace.somePath _ _)) with ⟨η, -⟩ | ⟨-, η, -⟩ <;>
      exact ⟨η.out⟩
  have : PathConnectedSpace A := ⟨⟨a⟩, fun x y => (hconn x).symm.trans (hconn y)⟩
  refine ⟨inferInstance, fun c => ?_⟩
  let G : FundamentalGroup X (ι a) := g
  have h2 : (FundamentalGroup.map ι a).range.index = 2 :=
    hX.index_eq_two_of_normalizing_loop hπ hι hrange (hinj a) (g := G)
      (fun ⟨η, hη⟩ => hg η hη) fun _ ⟨β, hβ⟩ => by
        obtain ⟨α, hα⟩ := hnorm β
        refine ⟨α, ?_⟩
        rw [← hβ]
        have hm : G * FundamentalGroup.map ι a α = FundamentalGroup.map ι a β * G := hα
        rw [mul_assoc, ← hm, inv_mul_cancel_left]
  let p := PathConnectedSpace.somePath a c
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath (p.map ι.continuous)
  have hsq : (FundamentalGroup.map ι a).range.map e.toMonoidHom =
      (FundamentalGroup.map ι c).range := by
    ext z
    constructor
    · rintro ⟨_, ⟨η, rfl⟩, rfl⟩
      exact ⟨_, map_equivOfPath ι p η⟩
    · rintro ⟨η, rfl⟩
      obtain ⟨η, rfl⟩ := (FundamentalGroup.fundamentalGroupMulEquivOfPath p).surjective η
      exact ⟨_, ⟨η, rfl⟩, (map_equivOfPath ι p η).symm⟩
  rw [← hsq]
  exact (Subgroup.index_map_equiv _ e).trans h2

namespace Chartwise

variable {P : Type} [TopologicalSpace P]

/-- A proper compact side of a connected oriented manifold in which spheres bound balls, into
which discs retreat, is isotopically rigid when spheres inside bound balls. -/
theorem isIsotopicallyRigid_of_discsRetreat [T2Space P] [SigmaCompactSpace P] [ChartedSpace E3 P]
    [IsManifold (𝓡 3) ∞ P] [ConnectedSpace P] (o : ManifoldOrientation (𝓡 3) P) {h : P → ℝ}
    (hk : IsCompactSide h) (hb : SpheresBoundBalls {x | 0 < h x})
    (hP : SpheresBoundBalls (univ : Set P)) (hr : DiscsRetreat univ {x | 0 ≤ h x})
    (hne : {x | 0 ≤ h x} ≠ univ) : IsIsotopicallyRigid h :=
  isIsotopicallyRigid_of_chains o
    (fun _ _ _ _ hval hbd hinv hk hkc hkb hπ hS hinj hmeet _ hf =>
      hk.exists_isIsotopicToIdRel_image_eq o hkc hval hbd hinv hkb hπ hS hinj hmeet hf)
    (not_forall_isStageChain_univ hP) hk hb (subset_univ _) hr hne

/-- The edge of a Haken side with π₁-injective edge is malnormal and has no sphere component when
the side is no interval bundle and such a side with edge of index two is one. -/
theorem edge_malnormal_of_isHaken
    {h : P → ℝ}
    (hT : ConnectedSpace {z // h z = 0} →
      (∀ x, h x = 0 →
        IsEmpty (connectedComponentIn {y | h y = 0} x ≃ₜ sphere (0 : E3) 1)) →
      (∀ a, (FundamentalGroup.map (edgeIncl h) a).range.index = 2) →
        IsIntervalBundleOverSurface {x // 0 ≤ h x})
    (hX : IsHaken {x // 0 ≤ h x})
    (hbd : manifoldBoundary 3 {x // 0 ≤ h x} = {x | h x.1 = 0})
    (hinj : IsPi1Injective {x : {x // 0 ≤ h x} | h x = 0})
    (hI : ¬ IsIntervalBundleOverSurface {x // 0 ≤ h x}) :
    (∀ x, h x = 0 → IsEmpty (connectedComponentIn {y | h y = 0} x ≃ₜ sphere (0 : E3) 1)) ∧
      ∀ (a b : {z // h z = 0}) (γ : Quotient (edgeIncl h a) (edgeIncl h b)),
        (∀ β : Quotient a a, ∃ α : Quotient b b,
          (β.map (edgeIncl h)).trans γ = γ.trans (α.map (edgeIncl h))) →
        (∀ α : Quotient b b, ∃ β : Quotient a a,
          (β.map (edgeIncl h)).trans γ = γ.trans (α.map (edgeIncl h))) →
        ∃ δ : Quotient a b, δ.map (edgeIncl h) = γ := by
  have := hX.compactSpace
  have := hX.connectedSpace
  have := hX.pathConnectedSpace
  have hX₀ : IsPi1Injective (manifoldBoundary 3 {x // 0 ≤ h x}) := hbd ▸ hinj
  let X := {x // 0 ≤ h x}
  let r : {z // h z = 0} ≃ₜ manifoldBoundary 3 X :=
    { toFun := fun z => ⟨edgeIncl h z, hbd.symm ▸ (z.2 : h z.1 = 0)⟩
      invFun := fun p => ⟨p.1.1, hbd.subset p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (edgeIncl h).continuous.subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let v : C(manifoldBoundary 3 X, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hr : ∀ {a b} (β : Quotient a b),
      (quotientHomeomorphEquiv r (rfl : r a = r a) (rfl : r b = r b) β).map v =
        β.map (edgeIncl h) := fun β => by
    induction β using Path.Homotopic.Quotient.ind with | mk l => rfl
  have hns : ∀ x, h x = 0 →
      IsEmpty (connectedComponentIn {y | h y = 0} x ≃ₜ sphere (0 : E3) 1) :=
    fun x hx => ⟨fun χ => by
    let z : {z // h z = 0} := ⟨x, hx⟩
    have hc : r '' connectedComponent z = connectedComponent (r z) := by
      rw [← connectedComponentIn_univ, ← connectedComponentIn_univ,
        r.image_connectedComponentIn (mem_univ z), image_univ, r.range_coe]
    exact (hX.isEmpty_connectedComponent_homeomorph_sphere (r z)).false
      ((Homeomorph.setCongr hc).symm.trans ((r.image _).symm.trans
        (((IsEmbedding.subtypeVal.homeomorphImage _).trans
          (Homeomorph.setCongr (connectedComponentIn_eq_image
            (show x ∈ {y | h y = 0} from hx)).symm)).trans χ)))⟩
  refine ⟨hns, fun a b γ hγa hγb => ?_⟩
  have hcomp : r b ∈ connectedComponent (r a) := by
    refine hX.boundary_groups_separate hX₀ hI (r a) (r b) γ (fun β => ?_) fun α => ?_
    · obtain ⟨β, rfl⟩ := (quotientHomeomorphEquiv r rfl rfl).surjective β
      obtain ⟨α, hα⟩ := hγb β
      exact ⟨quotientHomeomorphEquiv r rfl rfl α, (congrArg (Quotient.trans · γ) (hr α)).trans
        (hα.trans (congrArg (Quotient.trans γ) (hr β).symm))⟩
    · obtain ⟨α, rfl⟩ := (quotientHomeomorphEquiv r rfl rfl).surjective α
      obtain ⟨β, hβ⟩ := hγa α
      exact ⟨quotientHomeomorphEquiv r rfl rfl β, (congrArg (Quotient.trans · γ) (hr α)).trans
        (hβ.trans (congrArg (Quotient.trans γ) (hr β).symm))⟩
  have hXm := hX.isIrreducible.1
  have := (hXm.isClosedTopologicalManifold_boundary
    (m := 1)).isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
  obtain ⟨l⟩ : Joined (r b) (r a) := by
    rw [← pathComponent_eq_connectedComponent] at hcomp
    exact hcomp.symm
  let δ₀ : Quotient b a := .mk
    ((l.map r.symm.continuous).cast (r.symm_apply_apply b).symm (r.symm_apply_apply a).symm)
  let g : Quotient ((edgeIncl h) a) ((edgeIncl h) a) := γ.trans (δ₀.map (edgeIncl h))
  by_contra! hne
  have hg : ∀ η : Quotient a a, η.map (edgeIncl h) ≠ g := fun η hη => hne (η.trans δ₀.symm) (by
    rw [quotient_map_trans, quotient_map_symm, hη]
    simp [g, Path.Homotopic.Quotient.trans_assoc])
  have hnorm : ∀ β : Quotient a a, ∃ α : Quotient a a,
      (α.map (edgeIncl h)).trans g = g.trans (β.map (edgeIncl h)) := fun β => by
    obtain ⟨α, hα⟩ := hγb ((δ₀.trans β).trans δ₀.symm)
    refine ⟨α, ?_⟩
    rw [quotient_map_trans, quotient_map_trans, quotient_map_symm] at hα
    have h' := congrArg (fun q => Quotient.trans q (δ₀.map (edgeIncl h))) hα
    simpa [g, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans] using h'
  have hι : IsEmbedding (edgeIncl h) :=
    .of_comp (edgeIncl h).continuous continuous_subtype_val IsEmbedding.subtypeVal
  have hrange : range (edgeIncl h) = manifoldBoundary 3 X := by
    rw [hbd]
    exact Set.ext fun z => ⟨fun ⟨w, hw⟩ => hw ▸ w.2, fun hz => ⟨⟨z.1, hz⟩, rfl⟩⟩
  have hπ := hX.isIrreducible.subsingleton_piTwo_of_manifoldBoundary_nonempty hX.isOrientable
    ⟨_, (r a).2⟩
  have hinj' : ∀ c, Injective (FundamentalGroup.map (edgeIncl h) c) := fun c => by
    have he : ⇑(FundamentalGroup.map (edgeIncl h) c) =
        FundamentalGroup.map v (r c) ∘ FundamentalGroup.map (r : C(_, manifoldBoundary 3 X)) c :=
      funext fun β => by induction β using Path.Homotopic.Quotient.ind with | mk l => rfl
    rw [he]
    exact (hX₀ (r c)).comp (bijective_fundamentalGroup_map_homeomorph r c).1
  obtain ⟨hconn, hindex⟩ :=
    hXm.index_eq_two_of_normalized_boundary hπ hι hrange hinj' g hg hnorm
  exact hI (hT hconn hns hindex)

end Chartwise

/-- Homeomorphisms onto a Haken manifold that is no interval bundle from one with π₁-injective
boundary are isotopic when they agree on fundamental groups up to inner automorphisms. -/
theorem areIsotopic_of_isHaken
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] (hN : IsHaken N)
    (hN₀ : IsPi1Injective (manifoldBoundary 3 N)) (hI : ¬ IsIntervalBundleOverSurface M) {y : N}
    (h h' : N ≃ₜ M)
    (hh : InducesOnFundamentalGroup (h : C(N, M)) (FundamentalGroup.map (h' : C(N, M)) y)) :
    AreIsotopic h h' := by
  have := hN.pathConnectedSpace
  rcases eq_empty_or_nonempty (manifoldBoundary 3 N) with hNb | hNb
  · obtain ⟨X, hXc, ⟨e⟩, hXb, S, hS, hSc, hSi, hSn⟩ := hN.exists_surfaceModel hNb
    have := ChartedSpace.secondCountable_of_sigmaCompact E3 X.carrier
    have hor := isOrientableManifold_of_manifoldOrientation X.orientation
    exact areIsotopic_of_model hh e fun f hf => (isIsotopicToIdRel_of_inner_closed
      hor hXb hS hSc hSi hSn
      (fun k hk hne hb hr => Chartwise.isIsotopicallyRigid_of_discsRetreat X.orientation hk hb hXb
        hr hne)
      (fun _ hg => exists_isIsotopicToIdRel_image_eq_closed hor hXb hS hSc hSi hSn hg)
      (fun k hk hne hb hr => Chartwise.isPeripherallyRigid_of_chains X.orientation X.orientation
        (Chartwise.not_forall_isStageChain_univ hXb) hk hb (subset_univ _) hr hne) hf).areIsotopic
  obtain ⟨P, _, _, _, _, _, _, o, k, hk, hb, hP, hr, -, hne, e, he⟩ :=
    hN.exists_sideModel hNb hN₀
  have hbd : manifoldBoundary 3 {x // 0 ≤ k x} = {x | k x.1 = 0} :=
    manifoldBoundary_eq_of_homeomorph e he
  have hinj : IsPi1Injective {x : {x // 0 ≤ k x} | k x = 0} := by
    have h₁ := hN₀.image e
    rw [image_manifoldBoundary e] at h₁
    exact hbd ▸ h₁
  have : PathConnectedSpace {x // 0 ≤ k x} := e.surjective.pathConnectedSpace e.continuous
  obtain ⟨hns, hmal⟩ := Chartwise.edge_malnormal_of_isHaken
    (fun _ hns hi => hk.isIntervalBundleOverSurface o hb hns hinj hi) (hN.of_homeomorph e)
    hbd hinj
    fun hX => hI (hX.of_homeomorph (h.symm.trans e))
  refine areIsotopic_of_model hh e fun f hf => ?_
  obtain ⟨f', hff', hf'⟩ := hk.exists_fixesPathClasses_of_inner o hinj hns hmal f hf
  have hrigid := Chartwise.isIsotopicallyRigid_of_discsRetreat o hk hb hP hr hne
  exact (hrigid f' hf').areIsotopic.trans hff'.symm

end Canon

end
