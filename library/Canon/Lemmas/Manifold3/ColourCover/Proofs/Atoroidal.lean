/-
The colour cover of a geometrically atoroidal manifold is geometrically atoroidal.
-/
import Canon.Lemmas.Manifold3.ColourCover.Dichotomy
import Canon.Lemmas.Manifold3.ColourCover.Proofs.Torus

/-!
# The colour cover is geometrically atoroidal

The group of an inner torus of the colour cover is virtually that of a boundary component, or it
lifts the torus to the manifold, where it is parallel to a torus component that the discs miss;
the copy of that component is a boundary component of the cover.

## Main results

* `Manifold3.ColourPattern.isGeomAtoroidal_cover`.
-/

open Set Function Topology
open FundamentalGroup (map fundamentalGroupMulEquivOfPath)
open NormalSurfaces.TorusUniqueness (IsToralPiece IsGeomAtoroidal IsInnerTorus IsParallelBy)

namespace Manifold3.ColourPattern

/-- The interior of a connected manifold is path connected. -/
private theorem pathConnectedSpace_interior {X : Type} [TopologicalSpace X] [ConnectedSpace X]
    (h : Canon.IsTopologicalManifoldWithBoundary 3 X) :
    PathConnectedSpace (Canon.manifoldInterior 3 X) := by
  have := h.locallyPathConnectedSpace
  exact isPathConnected_iff_pathConnectedSpace.1
    ((IsOpen.isConnected_iff_isPathConnected Canon.isOpen_manifoldInterior).1
      ⟨h.dense_manifoldInterior.nonempty, h.isPreconnected_manifoldInterior⟩)

variable {N : Type} [TopologicalSpace N] {P : ColourPattern N}

/-- The copy of a torus component that the discs miss lies in the boundary of the cover. -/
private theorem copy_mem_boundary (hN : TopManifold.IsTopologicalManifold 3 N) {y : N}
    (hy : y ∈ TopManifold.boundary 3 N) (hno : ∀ f, y ∉ P.face f) (c : Bool → Bool) :
    P.copy c y ∈ TopManifold.boundary 3 P.Cover := by
  rw [P.boundary_cover hN, mem_preimage]
  refine subset_closure ⟨hy, fun h => ?_⟩
  rcases h with h | h <;>
    · obtain ⟨f, -, hf⟩ := P.mem_colourSet.1 h
      exact hno f hf

/-- **The colour cover of a geometrically atoroidal manifold is geometrically atoroidal.** -/
theorem isGeomAtoroidal_cover [CompactSpace N] [ConnectedSpace N] [T2Space N] {W : Type}
    [TopologicalSpace W] {p : W → N} [SimplyConnectedSpace W] (hp : IsCoveringMap p)
    (hps : Surjective p) [SimplyConnectedSpace (P.Chambers p)]
    (hq : IsQuotientCoveringMap (P.toCover p) (P.Even p))
    (htf : ∀ (δ : Port.deckTransformations p) (n : ℕ), n ≠ 0 → δ ^ n = 1 → δ = 1)
    (hsquare : ∀ a c v v', IsMedialSquare (P.faceGraph p) (LiftedFace.colour P) a c v v' →
      HasSquareLoops hq a c v v')
    (hN : Canon.IsTopologicalManifoldWithBoundary 3 N) (hX : IsToralPiece P.Cover)
    (hg : IsGeomAtoroidal N)
    (hmiss : ∀ x ∈ Canon.manifoldBoundary 3 N,
      Nonempty (connectedComponentIn (Canon.manifoldBoundary 3 N) x ≃ₜ Circle × Circle) →
        ∀ f, Disjoint (connectedComponentIn (Canon.manifoldBoundary 3 N) x) (P.face f))
    (c₀ : C(Canon.manifoldInterior 3 N, Canon.manifoldInterior 3 P.Cover)) (hc₀ : IsCoveringMap c₀)
    (hhom : ((⟨Subtype.val, continuous_subtype_val⟩ :
      C(Canon.manifoldInterior 3 P.Cover, P.Cover)).comp c₀).Homotopic
        ((P.copy fun _ => false).comp ⟨Subtype.val, continuous_subtype_val⟩)) :
    IsGeomAtoroidal P.Cover := by
  intro F hF
  obtain ⟨⟨b, hb, -, hbF⟩, hFi⟩ := id hF
  have hD := hX.isIrreducible.1
  have := hX.connectedSpace
  have := pathConnectedSpace_interior hD
  have := pathConnectedSpace_interior hN
  have hNt : TopManifold.IsTopologicalManifold 3 N := TopManifold.IsTopologicalManifold.ofOther hN
  let eF : Circle × Circle ≃ₜ F :=
    (hb.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))).toHomeomorph.trans
      (Homeomorph.setCongr hbF)
  let x : F := eF (1, 1)
  let vF : C(F, P.Cover) := ⟨Subtype.val, continuous_subtype_val⟩
  let vN : C(Canon.manifoldInterior 3 N, N) := ⟨Subtype.val, continuous_subtype_val⟩
  let vD : C(Canon.manifoldInterior 3 P.Cover, P.Cover) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  have hA : Nonempty ((map vF x).range ≃* Multiplicative (ℤ × ℤ)) :=
    ⟨(MonoidHom.ofInjective (hFi x)).symm.trans ((MulEquiv.ofBijective _
      (FundamentalGroup.map_homeomorph_bijective eF.symm x)).trans
        ((FundamentalGroup.torusEquiv _ _).trans (MulEquiv.prodMultiplicative ℤ ℤ).symm))⟩
  rcases exists_copy_or_boundary hp hps hq htf hsquare (map vF x).range hA with
    ⟨c, n, w, hw⟩ | ⟨a, w, hw⟩
  swap
  · have key : ∀ (S : Set P.Cover), S = Canon.manifoldBoundary 3 P.Cover →
        ∀ (a : S) (w : Path (x : P.Cover) a),
        (∀ g ∈ (map vF x).range, ∃ k : ℕ, k ≠ 0 ∧ fundamentalGroupMulEquivOfPath w g ^ k ∈
          (map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, P.Cover)) a).range) →
        ∃ y ∈ Canon.manifoldBoundary 3 P.Cover, ∃ V,
          IsParallelBy F (connectedComponentIn (Canon.manifoldBoundary 3 P.Cover) y) V := by
      rintro S rfl a w hw
      exact ⟨a, a.2,
        NormalSurfaces.TorusUniqueness.exists_isParallelBy_of_commensurable hX hF x a w hw⟩
    exact key _ (TopManifold.boundary_eq_other_of_other hD) a w hw
  -- move the point of the copy into the interior
  have := hN.locallyPathConnectedSpace
  have : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨n'⟩ := (inferInstance : Nonempty (Canon.manifoldInterior 3 N))
  let pn : Path n (n' : N) := PathConnectedSpace.somePath _ _
  -- the covering over the copy
  let fl : Canon.manifoldInterior 3 P.Cover ≃ₜ Canon.manifoldInterior 3 P.Cover :=
    ((P.flip c).image _).trans (Homeomorph.setCongr (Canon.image_manifoldInterior (P.flip c)))
  let cc : C(Canon.manifoldInterior 3 N, Canon.manifoldInterior 3 P.Cover) :=
    (fl : C(_, _)).comp c₀
  have hcc : IsCoveringMap cc := hc₀.homeomorph_comp fl
  obtain ⟨G⟩ : (vD.comp cc).Homotopic ((P.copy c).comp vN) := by
    have h := ContinuousMap.Homotopic.comp
      (ContinuousMap.Homotopic.refl (P.flip c : C(P.Cover, P.Cover))) hhom
    rw [← ContinuousMap.comp_assoc (P.flip c : C(P.Cover, P.Cover)) (P.copy fun _ => false),
      P.flip_comp_copy] at h
    exact h
  let w' : Path (x : P.Cover) (cc n' : P.Cover) :=
    (w.trans (pn.map (P.copy c).continuous)).trans (G.evalAt n').symm
  obtain ⟨e, he, heN, heD, heF⟩ := exists_innerTorus_lift hD hcc hN hF x n' w' fun g hg => by
    obtain ⟨k, hk⟩ := hw g hg
    obtain ⟨k', hk'⟩ := (TorusTheorem.bijective_map_interior hN n').2
      (fundamentalGroupMulEquivOfPath pn k)
    refine ⟨k', ?_⟩
    show map (vD.comp cc) n' k' =
      fundamentalGroupMulEquivOfPath ((w.trans (pn.map (P.copy c).continuous)).trans
        (G.evalAt n').symm) g
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_trans, ← hk,
      ← FundamentalGroup.map_fundamentalGroupMulEquivOfPath, ← hk']
    refine (FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply (G.evalAt n') _).symm.trans
      (congrArg _ ?_)
    exact (FundamentalGroup.map_eq_mulEquivOfPath_evalAt G n' k').symm.trans
      (FundamentalGroup.map_comp_apply (P.copy c) vN n' k')
  -- the torus of the manifold is parallel to a torus component
  obtain ⟨z, hz, V, Φ, hΦ, -, hΦ0, hΦ1⟩ := hg _ he
  have hT : Nonempty (connectedComponentIn (Canon.manifoldBoundary 3 N) z ≃ₜ Circle × Circle) :=
    ⟨((hΦ.comp (isEmbedding_prodMkLeft (1 : unitInterval))).toHomeomorph.trans
      (Homeomorph.setCongr hΦ1)).symm⟩
  let e₀ : Circle × Circle ≃ₜ range fun q => (e q : N) :=
    (hΦ.comp (isEmbedding_prodMkLeft (0 : unitInterval))).toHomeomorph.trans
      (Homeomorph.setCongr hΦ0)
  let θ : C(Circle × Circle, Circle × Circle) :=
    ⟨fun q => e₀.symm ⟨e q, mem_range_self q⟩,
      e₀.symm.continuous.comp ((heN.continuous).subtype_mk _)⟩
  have hθ : ∀ q, Φ (θ q, 0) = e q := fun q =>
    congrArg Subtype.val (e₀.apply_symm_apply ⟨_, mem_range_self q⟩)
  let g : C(Circle × Circle, P.Cover) :=
    ⟨fun q => P.copy c (Φ (θ q, 1)),
      (P.copy c).continuous.comp (hΦ.continuous.comp (θ.continuous.prodMk continuous_const))⟩
  have hg₀ : ((vD.comp cc).comp e).Homotopic g := by
    refine (ContinuousMap.Homotopic.comp ⟨G⟩ (ContinuousMap.Homotopic.refl e)).trans ⟨?_⟩
    exact
      { toFun := fun s => P.copy c (Φ (θ s.2, s.1))
        continuous_toFun := (P.copy c).continuous.comp (hΦ.continuous.comp
          ((θ.continuous.comp continuous_snd).prodMk continuous_fst))
        map_zero_left := fun q => congrArg (P.copy c) (hθ q)
        map_one_left := fun q => rfl }
  refine exists_isParallelBy_of_homotopic hX hF _ g heD heF hg₀ fun q => ?_
  have hmem : Φ (θ q, 1) ∈ connectedComponentIn (Canon.manifoldBoundary 3 N) z :=
    hΦ1 ▸ mem_range_self _
  rw [← TopManifold.boundary_eq_other_of_other hD]
  refine copy_mem_boundary hNt ?_ (fun f hf => disjoint_left.1 (hmiss z hz hT f) hmem hf) c
  rw [TopManifold.boundary_eq_other_of_other hN]
  exact connectedComponentIn_subset _ _ hmem

end Manifold3.ColourPattern
