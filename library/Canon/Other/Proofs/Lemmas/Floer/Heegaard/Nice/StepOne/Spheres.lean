import Canon.Other.Proofs.Lemmas.Knot.Alexander.PlaneDiscs
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutEuler
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FourPuncturedSphere.Assembly
import Canon.Other.Proofs.Lemmas.Topology.Plane.RiemannMap
import Canon.Other.Proofs.Lemmas.Topology.Plane.SimplyConnected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Spheres among closed surfaces and discs in them

A closed surface whose Euler characteristic is twice a bound on the number of its components
consists of spheres, and an open connected part of a sphere with connected, non-empty complement
is an open disc.

## Main results

* `Canon.ClosedOrientedManifold.nonempty_homeomorph_sphere_connectedComponent`;
* `Canon.Floer.Heegaard.nonempty_homeomorph_ball_of_isPreconnected_compl`.
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff

namespace Canon

namespace ClosedOrientedManifold

/-- A connected closed oriented surface of Euler characteristic two has genus zero. -/
theorem isSurfaceOfType_zero_of_hasEulerChar (S : ClosedOrientedManifold 2)
    [ConnectedSpace S.carrier] (h : HasEulerChar S.carrier 2) :
    IsSurfaceOfType 0 0 S.carrier := by
  obtain ⟨m, D, -⟩ := StandardSurface.exists_diffeomorph_standardSurface S
  obtain rfl : m = 0 := by
    have := h.unique
      ((StandardSurface.hasEulerChar_surface m).of_homeomorph D.toHomeomorph.symm)
    omega
  exact (StandardSurface.isSurfaceOfType 0).of_homeomorph D.toHomeomorph.symm

/-- If the Euler characteristic of a closed oriented surface is at least twice its number of
components, every component is a sphere. -/
theorem nonempty_homeomorph_sphere_connectedComponent (S : ClosedOrientedManifold 2) {χ : ℤ}
    (hχ : HasEulerChar S.carrier χ) (hle : 2 * (Nat.card (ConnectedComponents S.carrier) : ℤ) ≤ χ)
    (x : S.carrier) :
    Nonempty (connectedComponent x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  classical
  have := Fintype.ofFinite (ConnectedComponents S.carrier)
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have hclopen : ∀ s : Set (ConnectedComponents S.carrier),
      IsClopen (ConnectedComponents.mk ⁻¹' s : Set S.carrier) := fun s =>
    have : DiscreteTopology (ConnectedComponents S.carrier) :=
      ConnectedComponents.discreteTopology_iff.2 fun _ => isOpen_connectedComponent
    (isClopen_discrete s).preimage ConnectedComponents.continuous_coe
  let U : TopologicalSpace.Opens S.carrier :=
    ⟨connectedComponent x, isOpen_connectedComponent⟩
  have : CompactSpace U := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  let T : ClosedOrientedManifold 2 := { carrier := U, orientation := S.orientation.restrict U }
  have : ConnectedSpace T.carrier := Subtype.connectedSpace isConnected_connectedComponent
  obtain ⟨a, ha, hale⟩ := T.exists_hasEulerChar_le_two
  -- the rest of the surface
  let s : Set (ConnectedComponents S.carrier) := {ConnectedComponents.mk x}ᶜ
  let V : TopologicalSpace.Opens S.carrier := ⟨_, (hclopen s).isOpen⟩
  have : CompactSpace V := isCompact_iff_compactSpace.1 (hclopen s).isClosed.isCompact
  let T' : ClosedOrientedManifold 2 := { carrier := V, orientation := S.orientation.restrict V }
  obtain ⟨b, hb, hble⟩ := T'.exists_hasEulerChar
  have hsplit : (connectedComponent x : Set S.carrier) =
      ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x} :=
    connectedComponents_preimage_singleton.symm
  have hcard : Nat.card (ConnectedComponents V) + 1 ≤ Nat.card (ConnectedComponents S.carrier) := by
    let f : ConnectedComponents V → ConnectedComponents S.carrier :=
      continuous_subtype_val.connectedComponentsMap
    have hf : ∀ c, f c ∈ s := fun c => by
      obtain ⟨⟨y, hy⟩, rfl⟩ := ConnectedComponents.surjective_coe c
      exact hy
    have hinj : Injective f := fun c c' hcc => by
      obtain ⟨⟨y, hy⟩, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨⟨y', hy'⟩, rfl⟩ := ConnectedComponents.surjective_coe c'
      have hyy : y' ∈ connectedComponent y :=
        ConnectedComponents.coe_eq_coe'.1 (show ConnectedComponents.mk y' =
          ConnectedComponents.mk y from hcc.symm)
      have hsub : connectedComponent y ⊆ (V : Set S.carrier) := fun z hz => by
        show ConnectedComponents.mk z ∈ s
        rw [show ConnectedComponents.mk z = ConnectedComponents.mk y from
          ConnectedComponents.coe_eq_coe'.2 hz]
        exact hy
      refine (ConnectedComponents.coe_eq_coe'.2 ?_).symm
      refine (Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_).subset_connectedComponent
        (show (⟨y, hy⟩ : V) ∈ Subtype.val ⁻¹' connectedComponent y from mem_connectedComponent) hyy
      convert isPreconnected_connectedComponent (α := S.carrier) (x := y) using 1
      exact image_preimage_eq_of_subset fun z hz => ⟨⟨z, hsub hz⟩, rfl⟩
    have h1 : (range f).ncard ≤ sᶜᶜ.ncard :=
      Set.ncard_le_ncard (by rintro _ ⟨c, rfl⟩; simpa using hf c) (Set.toFinite _)
    have h2 := Set.ncard_range_of_injective hinj
    rw [compl_compl] at h1
    have h3 := Set.ncard_add_ncard_compl s
    rw [show sᶜ = {ConnectedComponents.mk x} from compl_compl _, Set.ncard_singleton] at h3
    omega
  have hunion := (show HasEulerChar ↥(ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x} :
      Set S.carrier) a from ha.of_homeomorph (Homeomorph.setCongr hsplit)).union
    (hclopen _).isOpen (hclopen s).isOpen (disjoint_compl_right.preimage _) hb
  rw [← preimage_union, union_compl_self, preimage_univ] at hunion
  have hsum := hχ.unique (hunion.of_homeomorph (Homeomorph.Set.univ S.carrier))
  have hble' : b ≤ 2 * (Nat.card (ConnectedComponents V) : ℤ) := hble
  obtain rfl : a = 2 := by omega
  have hT := T.isSurfaceOfType_zero_of_hasEulerChar ha
  obtain ⟨D⟩ := FourPuncturedSphere.exists_diffeomorph_sphere T.orientation hT
  exact ⟨D.toHomeomorph⟩

end ClosedOrientedManifold

namespace Floer.Heegaard

/-- An open connected part of a sphere whose complement is connected and not empty is an open
disc. -/
theorem nonempty_homeomorph_ball_of_isPreconnected_compl {Y : Type*} [TopologicalSpace Y]
    (e : Y ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {U : Set Y} (hU : IsOpen U)
    (hUc : IsConnected U) (hne : Uᶜ.Nonempty) (hc : IsPreconnected Uᶜ) :
    Nonempty (U ≃ₜ ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have := e.symm.compactSpace
  have := e.symm.t2Space
  obtain ⟨q, hq⟩ := hne
  let L := Complex.orthonormalBasisOneI.repr
  let Φ : OpenPartialHomeomorph Y ℂ :=
    ((e.toOpenPartialHomeomorph ≫ₕ stereographic' 2 (e q)) ≫ₕ
      L.symm.toHomeomorph.toOpenPartialHomeomorph) ≫ₕ OpenPartialHomeomorph.univUnitBall
  have hsrc : Φ.source = {q}ᶜ := by
    ext y; simp [Φ, OpenPartialHomeomorph.univUnitBall]
  have htgt : Φ.target = ball 0 1 := by
    ext y; simp [Φ, OpenPartialHomeomorph.univUnitBall]
  have hsub : U ⊆ Φ.source := by
    rw [hsrc]
    exact fun y hy h => hq (h ▸ hy)
  set V := Φ '' U with hV
  have hVb : V ⊆ ball (0 : ℂ) 1 := by
    rintro _ ⟨y, hy, rfl⟩
    exact htgt ▸ Φ.map_source (hsub hy)
  have hVo : IsOpen V := Φ.isOpen_image_of_subset_source hU hsub
  have hVc : IsConnected V := hUc.image _ (Φ.continuousOn.mono hsub)
  have hKeq : ∀ w ∈ ball (0 : ℂ) 1, w ∈ Vᶜ ↔ Φ.symm w ∉ U := fun w hw => by
    rw [← htgt] at hw
    refine ⟨fun h hs => h ⟨_, hs, Φ.right_inv hw⟩, ?_⟩
    rintro h ⟨y, hy, rfl⟩
    exact h (by rwa [Φ.left_inv (hsub hy)])
  have hball : IsPreconnected (ball (0 : ℂ) 1)ᶜ :=
    Alexander.isConnected_compl_disc.1.isPreconnected
  have hball' : (ball (0 : ℂ) 1)ᶜ ⊆ Vᶜ := compl_subset_compl.2 hVb
  -- the complement in the plane stays connected
  have hVcc : IsPreconnected Vᶜ := by
    refine isPreconnected_closed_iff.2 fun A B hA hB hAB hAne hBne => ?_
    by_contra hnon
    wlog hone : (ball (0 : ℂ) 1)ᶜ ⊆ A generalizing A B
    · refine this B A hB hA (union_comm A B ▸ hAB) hBne hAne (by rwa [inter_comm B A]) ?_
      intro w hw
      refine (hAB (hball' hw)).resolve_left fun hwA => ?_
      obtain ⟨w', hw', hw'A⟩ := not_subset.1 hone
      obtain ⟨v, hv, hvAB⟩ := isPreconnected_closed_iff.1 hball A B hA hB
        (fun v hv => hAB (hball' hv)) ⟨w, hw, hwA⟩
        ⟨w', hw', (hAB (hball' hw')).resolve_left hw'A⟩
      exact hnon ⟨v, hball' hv, hvAB⟩
    have hBball : Vᶜ ∩ B ⊆ ball (0 : ℂ) 1 := fun w hw =>
      by_contra fun h => hnon ⟨w, hw.1, hone h, hw.2⟩
    have hBcpt : IsCompact (Vᶜ ∩ B) :=
      (isBounded_ball.subset hBball).isCompact_closure.of_isClosed_subset
        (hVo.isClosed_compl.inter hB) subset_closure
    let B' := Φ.symm '' (Vᶜ ∩ B)
    have hB' : IsClosed B' :=
      (hBcpt.image_of_continuousOn (Φ.continuousOn_symm.mono (htgt ▸ hBball))).isClosed
    let A' := closure (Φ.symm '' (Vᶜ ∩ A ∩ ball (0 : ℂ) 1)) ∪ {q}
    have hcover : Uᶜ ⊆ A' ∪ B' := fun y hy => by
      by_cases hyq : y = q
      · exact Or.inl (Or.inr hyq)
      have hys : y ∈ Φ.source := hsrc ▸ hyq
      have hyb : Φ y ∈ ball (0 : ℂ) 1 := htgt ▸ Φ.map_source hys
      have hyV : Φ y ∈ Vᶜ := (hKeq _ hyb).2 (by rwa [Φ.left_inv hys])
      rcases hAB hyV with h | h
      · exact Or.inl (Or.inl (subset_closure ⟨Φ y, ⟨⟨hyV, h⟩, hyb⟩, Φ.left_inv hys⟩))
      · exact Or.inr ⟨Φ y, ⟨hyV, h⟩, Φ.left_inv hys⟩
    obtain ⟨y, hyU, hyA, w, hw, rfl⟩ := isPreconnected_closed_iff.1 hc A' B'
      (isClosed_closure.union isClosed_singleton) hB' hcover ⟨q, hq, Or.inr rfl⟩
      (by
        obtain ⟨w, hw⟩ := hBne
        exact ⟨Φ.symm w, (hKeq w (hBball hw)).1 hw.1, w, hw, rfl⟩)
    have hwt : w ∈ Φ.target := htgt ▸ hBball hw
    rcases hyA with hyA | hyA
    · refine hnon ⟨w, hw.1, hA.closure_subset ?_, hw.2⟩
      rw [← Φ.right_inv hwt]
      refine closure_mono ?_ ((Φ.continuousAt (Φ.map_target hwt)).continuousWithinAt
        (s := Φ.symm '' (Vᶜ ∩ A ∩ ball (0 : ℂ) 1)) |>.mem_closure_image hyA)
      rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      rw [Φ.right_inv (htgt ▸ hv.2)]
      exact hv.1.2
    · exact (hsrc ▸ Φ.map_target hwt : Φ.symm w ∈ ({q}ᶜ : Set Y)) hyA
  obtain ⟨f, g, hf, hfm, hg, hgm, hinv⟩ := exists_invOn_ball_of_hasLogOn hVo hVc
    (isBounded_ball.subset hVb) fun h hh h0 =>
      hasLogOn_of_isPreconnected_compl hVo (isBounded_ball.subset hVb) hVcc hh.continuousOn h0
  refine ⟨(Φ.homeomorphOfImageSubsetSource hsub rfl).trans
    (Homeomorph.trans ?_ ((L.toHomeomorph.image (ball (0 : ℂ) 1)).trans
      (Homeomorph.setCongr (by simp))))⟩
  exact
    { toFun := fun y => ⟨g y, hgm y.2⟩
      invFun := fun y => ⟨f y, hfm y.2⟩
      left_inv := fun y => Subtype.ext (hinv.2 y.2)
      right_inv := fun y => Subtype.ext (hinv.1 y.2)
      continuous_toFun := (hg.continuousOn.domRestrict).subtype_mk _
      continuous_invFun := (hf.continuousOn.domRestrict).subtype_mk _ }

end Floer.Heegaard

end Canon
