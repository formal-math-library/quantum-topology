/-
Aspherical closed 3-manifolds have no thin covers with trivial images.
-/
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.AcyclicCover
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.NerveFill
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.Existence
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.Smoothing
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SphereCanonicalOrientation
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold

/-!
# Collapse with null-homotopic pieces does not occur

A closed orientable irreducible 3-manifold with infinite fundamental group is not covered by
finitely many open sets, no four of which meet, in each of which all loops are null-homotopic in
the manifold: the cover would kill its fundamental class.

## Main results

* `Geometrisation.exists_lift_of_loops_null`: such an open set lifts to every covering.
* `Geometrisation.false_of_thin_cover_null`: there is no such cover.
-/

noncomputable section

open Set Function Topology Canon
open scoped Manifold ContDiff Topology Topology.Homotopy

namespace Geometrisation

/-- An open set whose loops are null-homotopic in the ambient space lifts to every covering. -/
theorem exists_lift_of_loops_null {M E : Type*} [TopologicalSpace M] [TopologicalSpace E]
    [LocallyPathConnectedSpace M] {p : E → M} (hp : IsCoveringMap p) (hs : Surjective p)
    {U : Set M} (hU : IsOpen U)
    (hnull : ∀ (u : M) (γ : Path u u), range γ ⊆ U → γ.Homotopic (Path.refl u)) :
    ∃ s : C(U, E), ∀ y : U, p (s y) = y := by
  classical
  have : LocallyPathConnectedSpace U := hU.locallyPathConnectedSpace
  have hF : ∀ c : ConnectedComponents U,
      ∃ F : C(connectedComponent (Quotient.out c), E), ∀ w, p (F w) = (w : U) := by
    intro c
    set C := connectedComponent (Quotient.out c)
    have hC : IsOpen C := isOpen_connectedComponent
    have : LocallyPathConnectedSpace C := hC.locallyPathConnectedSpace
    have : ConnectedSpace C := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
    have : PathConnectedSpace C := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    let w₀ : C := ⟨Quotient.out c, mem_connectedComponent⟩
    let f : C(C, M) := ⟨fun w => ((w : U) : M), by fun_prop⟩
    obtain ⟨e₀, he₀⟩ := hs (f w₀)
    obtain ⟨F, ⟨-, hF⟩, -⟩ := hp.existsUnique_continuousMap_lifts_of_range_le (f := f)
      (a₀ := w₀) he₀ <| by
        rintro _ ⟨q, rfl⟩
        induction q using Path.Homotopic.Quotient.ind with
        | mk γ =>
          have h0 : FundamentalGroup.map f w₀ (FundamentalGroup.fromPath ⟦γ⟧) = 1 :=
            Quotient.sound (hnull _ (γ.map f.continuous) (by
              rintro _ ⟨t, rfl⟩
              exact ((γ t : C) : U).2))
          exact h0 ▸ one_mem _
    exact ⟨F, congrFun hF⟩
  choose F hF using hF
  have hmem : ∀ y : U, y ∈ connectedComponent (Quotient.out (ConnectedComponents.mk y)) := fun y =>
    connectedComponent_eq_iff_mem.1 (ConnectedComponents.coe_eq_coe.1
      (Quotient.out_eq (ConnectedComponents.mk y))).symm
  refine ⟨⟨fun y => F (ConnectedComponents.mk y) ⟨y, hmem y⟩, ?_⟩, fun y => hF _ _⟩
  refine continuous_iff_continuousAt.2 fun y => ?_
  set c := ConnectedComponents.mk y with hc
  have hn : connectedComponent (Quotient.out c) ∈ 𝓝 y :=
    isOpen_connectedComponent.mem_nhds (hmem y)
  refine ContinuousOn.continuousAt ?_ hn
  rw [continuousOn_iff_continuous_domRestrict]
  have hfun : (connectedComponent (Quotient.out c)).domRestrict
      (fun z => F (ConnectedComponents.mk z) ⟨z, hmem z⟩) = F c := funext fun z => by
    have hz : ConnectedComponents.mk (z : U) = c := by
      conv_rhs => rw [← Quotient.out_eq c]
      exact ConnectedComponents.coe_eq_coe.2 (connectedComponent_eq z.2).symm
    show F (ConnectedComponents.mk (z : U)) ⟨z, hmem z⟩ = F c z
    have : ∀ (d : ConnectedComponents U) (h : (z : U) ∈ connectedComponent (Quotient.out d)),
        d = c → F d ⟨z, h⟩ = F c z := by
      rintro d h rfl
      rfl
    exact this _ _ hz
  rw [hfun]
  exact (F c).continuous

/-- **No collapse with null-homotopic pieces.**  A closed orientable irreducible smooth 3-manifold
with infinite fundamental group has no finite open cover without four common points in each member
of which every loop is null-homotopic in the manifold. -/
theorem false_of_thin_cover_null {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hor : Manifold.IsOrientableB (𝓡 3) M) (hirr : Manifold3.IsIrreducible M) (x : M)
    [Infinite (FundamentalGroup M x)] {n : ℕ} (U : Fin n → Set M) (hU : ∀ a, IsOpen (U a))
    (hcover : ∀ y, ∃ a, y ∈ U a)
    (four : ∀ a b c d, b < a → c < b → d < c → U a ∩ U b ∩ U c ∩ U d = ∅)
    (hnull : ∀ a (u : M) (γ : Path u u), range γ ⊆ U a → γ.Homotopic (Path.refl u)) : False := by
  have hM : TopManifold.IsTopologicalManifold 3 M :=
    TopManifold.IsTopologicalManifold.of_chartedSpace_euclideanSpace
  have : IsManifold (𝓡 3) 1 M := .of_le (n := ∞) (by decide)
  obtain ⟨N, hconn, ⟨η⟩, -⟩ := (hirr.toOther hM).exists_smoothModel
    (Bridge.isOrientableManifold_of_isOrientableB hor)
    (Canon.manifoldBoundary_eq_empty_iff.2 Canon.manifoldInterior_eq_univ_of_chartedSpace)
  have : ConnectedSpace N.carrier := hconn
  have : Nonempty N.carrier := ⟨η x⟩
  obtain ⟨a₀, -⟩ := hcover x
  have : Inhabited (Fin n) := ⟨a₀⟩
  obtain ⟨c, hc⟩ := exists_isFundamentalCycle (m := 2) N.orientation
  have hπ : ∀ y : N.carrier, Subsingleton (π_ 2 N.carrier y) := fun y =>
    Canon.subsingleton_piTwo_of_homeomorph η (subsingleton_piTwo hor hirr _)
  have : Infinite (FundamentalGroup N.carrier ((η : C(M, N.carrier)) x)) := Infinite.of_injective _
    (FundamentalGroup.map_injective_of_leftInverse (η : C(M, N.carrier))
      (η.symm : C(N.carrier, M)) η.symm_apply_apply x)
  obtain ⟨E, _, p, hp, hs, _, _, hac⟩ :=
    exists_acyclic_universalCover hπ ((η : C(M, N.carrier)) x)
  have : LocallyPathConnectedSpace N.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N.carrier
  have hnull' : ∀ a (u : N.carrier) (γ : Path u u), range γ ⊆ η '' U a →
      γ.Homotopic (Path.refl u) := by
    intro a u γ hγ
    have h1 : range (γ.map η.symm.continuous) ⊆ U a := by
      rintro _ ⟨t, rfl⟩
      obtain ⟨y, hy, hyt⟩ := hγ ⟨t, rfl⟩
      show η.symm (γ t) ∈ U a
      rw [← hyt, η.symm_apply_apply]
      exact hy
    refine Path.Homotopic.of_map_of_leftInverse (η.symm : C(N.carrier, M)) (η : C(M, N.carrier))
      η.apply_symm_apply ?_
    have h2 : (Path.refl u).map η.symm.continuous = Path.refl (η.symm u) := Path.ext rfl
    exact h2 ▸ hnull a _ _ h1
  choose sec hsec using fun a =>
    exists_lift_of_loops_null hp hs (η.isOpenMap _ (hU a)) (hnull' a)
  let D : ThinLift N.carrier E (deckTransformations p) (Fin n) :=
    { π := ⟨p, hp.continuous⟩
      isQuotientCoveringMap := isQuotientCoveringMap_deckTransformations hp hs
      acyclic := hac
      U := fun a => η '' U a
      isOpen_U := fun a => η.isOpenMap _ (hU a)
      exists_mem := fun y => (hcover (η.symm y)).imp fun a ha => ⟨_, ha, η.apply_symm_apply y⟩
      sec := sec
      π_sec := hsec
      four := fun a b c d h1 h2 h3 => by
        rw [← image_inter η.injective, ← image_inter η.injective, ← image_inter η.injective,
          four a b c d h1 h2 h3, image_empty] }
  obtain ⟨w, hw⟩ := exists_boundary_eq_of_thin_cover D (z := c) hc.isSingularCycle
  exact hc.zsmul_ne_boundary one_ne_zero w (by rw [one_zsmul, hw])

end Geometrisation
