import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnNielsenBaer
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.BoundaryGroups
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.BoundarySurface
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ProductSide
import Canon.Other.Proofs.Manifold.ThreeManifold.IBundle

/-!
# Two boundary components with the same group bound an interval bundle

If two boundary components of a compact orientable aspherical 3-manifold with a peripherally rigid
side model have the same group along a path, each carries the group of the manifold and there is no
third, so the theorem of Dehn, Nielsen and Baer gives a homeomorphism between them that commutes
with their inclusions up to that path, and the manifold is the product of one of them with the
interval.

## Main results

* `Canon.exists_homeomorph_conjugating`: corresponding boundary surfaces are homeomorphic along
  their maps.
* `Canon.Chartwise.IsCompactSide.nonempty_homeomorph_prod_of_boundary_groups`
* `Canon.Chartwise.IsCompactSide.isIntervalBundleOverSurface_of_boundary_groups`
-/

noncomputable section

open Set Function Topology
open scoped unitInterval Manifold ContDiff Topology.Homotopy
open Path.Homotopic (Quotient)

namespace Canon

/-- A space homeomorphic to the product of a surface with the interval is an interval bundle over
it. -/
theorem isIntervalBundleOverSurface_of_homeomorph_prod {M B : Type} [TopologicalSpace M]
    [TopologicalSpace B] (hB : IsTopologicalManifoldWithBoundary 2 B) (Φ : M ≃ₜ B × I) :
    IsIntervalBundleOverSurface M :=
  ⟨B, _, hB, fun x => (Φ x).1, fun b => ⟨
    { toOpenPartialHomeomorph := Φ.toOpenPartialHomeomorph
      baseSet := univ
      open_baseSet := isOpen_univ
      source_eq := by simp
      target_eq := by simp
      proj_toFun := fun _ _ => rfl }, mem_univ b⟩⟩

/-- Along a class joining two closed surfaces that carry the group of a space, some homeomorphism
of the surfaces commutes with their maps into the space. -/
theorem exists_homeomorph_conjugating {A C M : Type} [TopologicalSpace A] [TopologicalSpace C]
    [TopologicalSpace M] [ConnectedSpace A] [ConnectedSpace C]
    (hA : IsClosedTopologicalManifold 2 A) (hC : IsClosedTopologicalManifold 2 C)
    (hAo : IsOrientableManifold 2 A) (hCo : IsOrientableManifold 2 C) {a : A} {c : C}
    [Nontrivial (FundamentalGroup A a)] {jA : C(A, M)} {jC : C(C, M)}
    (hjA : Bijective (FundamentalGroup.map jA a)) (hjC : Bijective (FundamentalGroup.map jC c))
    (γ : Quotient (jA a) (jC c)) :
    ∃ (g : A ≃ₜ C) (w : Quotient (jA a) (jC (g a))), ∀ β : Quotient a a,
      β.map jA = w.trans ((β.map (jC.comp (g : C(A, C)))).trans w.symm) := by
  obtain ⟨G, hG⟩ := Path.Homotopic.Quotient.mk_surjective γ
  let ψ : FundamentalGroup A a ≃* FundamentalGroup C c :=
    (MulEquiv.ofBijective _ hjA).trans ((FundamentalGroup.fundamentalGroupMulEquivOfPath G).trans
      (MulEquiv.ofBijective _ hjC).symm)
  obtain ⟨g, q, hq⟩ := exists_homeomorph_inducing hA hC hAo hCo ψ
  let jC' : C(A, M) := jC.comp (g : C(A, C))
  let w : Quotient (jA a) (jC' a) := γ.trans ((Path.Homotopic.Quotient.mk q).map jC).symm
  have hw : ∀ β : Quotient a a, β.map jA = w.trans ((β.map jC').trans w.symm) := fun β => by
    have h1 : (Path.Homotopic.Quotient.map (ψ β) jC : Quotient (jC c) (jC c)) =
        γ.symm.trans ((β.map jA).trans γ) := by
      subst hG
      exact (MulEquiv.ofBijective _ hjC).apply_symm_apply _
    have h2 : (Path.Homotopic.Quotient.map (ψ β) jC : Quotient (jC c) (jC c)) =
        ((Path.Homotopic.Quotient.mk q).map jC).symm.trans
          ((β.map jC').trans ((Path.Homotopic.Quotient.mk q).map jC)) := by
      rw [← hq β]
      induction β using Path.Homotopic.Quotient.ind with | mk l => ?_
      show Path.Homotopic.Quotient.map ((Path.Homotopic.Quotient.mk q).symm.trans
        ((Path.Homotopic.Quotient.mk (l.map g.continuous)).trans (.mk q))) jC = _
      simp only [quotient_map_trans, quotient_map_symm]
      rfl
    have h3 := congrArg (fun r => γ.trans (r.trans γ.symm)) (h1.symm.trans h2)
    simp only [w]
    generalize Path.Homotopic.Quotient.map β jA = u at h3 ⊢
    generalize (Path.Homotopic.Quotient.map β jC' : Quotient (jC' a) (jC' a)) = v at h3 ⊢
    generalize (Path.Homotopic.Quotient.mk q).map jC = r at h3 ⊢
    have hs : (γ.trans r.symm).symm = r.trans γ.symm := by
      induction γ using Path.Homotopic.Quotient.ind with | mk G' => ?_
      induction r using Path.Homotopic.Quotient.ind with | mk r => ?_
      simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
        Path.trans_symm, Path.symm_symm]
    rw [hs]
    simpa [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc γ γ.symm]
      using h3
  exact ⟨g, w, hw⟩

namespace Chartwise

variable {P : Type} [TopologicalSpace P] [T2Space P] [SigmaCompactSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]

/-- A compact connected aspherical manifold with a rigid side model in which two boundary
components, the first no sphere, have the same group along a path is the product of the first with
the interval. -/
theorem IsCompactSide.nonempty_homeomorph_prod_of_boundary_groups {h : P → ℝ}
    (hh : IsCompactSide h) (hb : SpheresBoundBalls {x | 0 < h x}) (hne : {x | 0 ≤ h x} ≠ univ)
    (hrig : IsPeripherallyRigid P h) {M : Type} [TopologicalSpace M] [CompactSpace M]
    [ConnectedSpace M] (e : M ≃ₜ {x // 0 ≤ h x})
    (he : ∀ x, h (e x) = 0 ↔ x ∈ manifoldBoundary 3 M) (hor : IsOrientableManifold 3 M)
    (hπ : ∀ x : M, Subsingleton (π_ 2 M x)) (hM₀ : IsPi1Injective (manifoldBoundary 3 M))
    {a c : manifoldBoundary 3 M}
    (hns : IsEmpty (connectedComponent a ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hac : c ∉ connectedComponent a) (γ : Quotient (a : M) c)
    (hle : ∀ β : Quotient c c, ∃ α : Quotient a a,
      (α.map (⟨Subtype.val, continuous_subtype_val⟩ : C(_, M))).trans γ =
        γ.trans (β.map ⟨Subtype.val, continuous_subtype_val⟩))
    (hge : ∀ α : Quotient a a, ∃ β : Quotient c c,
      (α.map (⟨Subtype.val, continuous_subtype_val⟩ : C(_, M))).trans γ =
        γ.trans (β.map ⟨Subtype.val, continuous_subtype_val⟩)) :
    Nonempty (M ≃ₜ connectedComponent a × I) := by
  have := hor.1.t2Space
  let ι : C(manifoldBoundary 3 M, M) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨hba, hbc, hall⟩ := hor.1.bijective_map_of_eq_boundary_groups (ι := ι) hπ
    IsEmbedding.subtypeVal Subtype.range_coe hac (hM₀ a) (hM₀ c) γ hle hge
  have hA := hor.isClosedTopologicalManifold_boundaryComponent a
  have hC := hor.isClosedTopologicalManifold_boundaryComponent c
  have := (hor.1.isClosedTopologicalManifold_boundary
    (m := 1)).isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
  have := hA.compactSpace
  have := hA.isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
  have : ConnectedSpace (connectedComponent a) :=
    Subtype.connectedSpace isConnected_connectedComponent
  have : ConnectedSpace (connectedComponent c) :=
    Subtype.connectedSpace isConnected_connectedComponent
  have : PathConnectedSpace (connectedComponent a) :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let za : connectedComponent a := ⟨a, mem_connectedComponent⟩
  let zc : connectedComponent c := ⟨c, mem_connectedComponent⟩
  have := nontrivial_fundamentalGroup_of_isEmpty_homeomorph_sphere hA hns za
  let jA : C(connectedComponent a, M) := ι.comp ⟨Subtype.val, continuous_subtype_val⟩
  let jC : C(connectedComponent c, M) := ι.comp ⟨Subtype.val, continuous_subtype_val⟩
  have hjA : Bijective (FundamentalGroup.map jA za) := by
    rw [show ⇑(FundamentalGroup.map jA za) = _ from funext (fundamentalGroup_map_comp_apply _ _ _)]
    exact hba.comp (bijective_map_val_of_connectedComponent_subset (L := connectedComponent a)
      mem_connectedComponent subset_rfl)
  have hjC : Bijective (FundamentalGroup.map jC zc) := by
    rw [show ⇑(FundamentalGroup.map jC zc) = _ from funext (fundamentalGroup_map_comp_apply _ _ _)]
    exact hbc.comp (bijective_map_val_of_connectedComponent_subset (L := connectedComponent c)
      mem_connectedComponent subset_rfl)
  -- the homeomorphism of the components
  obtain ⟨g, w, hw⟩ := exists_homeomorph_conjugating hA hC
    (hor.isOrientableManifold_boundaryComponent a) (hor.isOrientableManifold_boundaryComponent c)
    hjA hjC γ
  let jC' : C(connectedComponent a, M) :=
    jC.comp (g : C(connectedComponent a, connectedComponent c))
  -- their images in the edge
  let f : C(manifoldBoundary 3 M, {x // h x = 0}) :=
    ⟨fun z => ⟨(e (z : M) : P), (he _).2 z.2⟩, (continuous_subtype_val.comp
      (e.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  have hf : Injective f := fun z z' hz =>
    Subtype.ext (e.injective (Subtype.ext (congrArg (fun y : {x // h x = 0} => (y : P)) hz)))
  have hfs : Surjective f := fun y => by
    obtain ⟨x, hx⟩ := e.surjective (edgeIncl h y)
    exact ⟨⟨x, (he x).1 (hx ▸ y.2)⟩, Subtype.ext (congrArg (fun z : {x // 0 ≤ h x} => (z : P)) hx)⟩
  let i₀ : C(connectedComponent a, {x // h x = 0}) := f.comp ⟨Subtype.val, continuous_subtype_val⟩
  let i₁ : C(connectedComponent a, {x // h x = 0}) := f.comp ⟨fun s => (g s : manifoldBoundary 3 M),
    continuous_subtype_val.comp g.continuous⟩
  have hr₁ : range i₁ = f '' connectedComponent c :=
    (g.surjective.range_comp fun s => f s).trans (range_comp f Subtype.val) |>.trans
      (congrArg _ Subtype.range_coe)
  have hr₀ : range i₀ = f '' connectedComponent a :=
    (range_comp f Subtype.val).trans (congrArg _ Subtype.range_coe)
  have hcompl : IsCompl (range i₀) (range i₁) := by
    rw [hr₀, hr₁]
    refine ⟨(disjoint_image_iff hf).2 (disjoint_left.2 fun z hza hzc => hac ?_),
      codisjoint_iff_le_sup.2 fun y _ => ?_⟩
    · rw [connectedComponent_eq hza, ← connectedComponent_eq hzc]
      exact mem_connectedComponent
    · obtain ⟨z, rfl⟩ := hfs y
      exact (hall z).imp (mem_image_of_mem f) (mem_image_of_mem f)
  have hc : IsPreconnected {x | 0 ≤ h x} := by
    rw [show {x | 0 ≤ h x} = range fun x => (e x : P) from
      (Subtype.range_coe.symm.trans (e.surjective.range_comp Subtype.val).symm)]
    exact isPreconnected_range (continuous_subtype_val.comp e.continuous)
  obtain ⟨Φ, -⟩ := hh.exists_homeomorph_prod_of_bijective hb hc hne hrig (i₀ := i₀) (i₁ := i₁)
    (hf.comp Subtype.val_injective) (hf.comp (Subtype.val_injective.comp g.injective)) hcompl
    (a := za) (by
      rw [show (edgeIncl h).comp i₀ = (e : C(M, {x // 0 ≤ h x})).comp jA from rfl,
        funext (fundamentalGroup_map_comp_apply (e : C(M, {x // 0 ≤ h x})) jA za)]
      exact (fundamentalGroup_map_bijective_of_homeomorph e _).comp hjA)
    (w.map (e : C(M, {x // 0 ≤ h x}))) fun β => by
      have := congrArg (fun r => Path.Homotopic.Quotient.map r (e : C(M, {x // 0 ≤ h x}))) (hw β)
      simp only [quotient_map_trans, quotient_map_symm] at this
      induction β using Path.Homotopic.Quotient.ind with | mk l => exact this
  exact ⟨e.trans Φ.symm⟩

/-- A compact connected aspherical manifold with a rigid side model in which two boundary
components, the first no sphere, have the same group along a path is an interval bundle. -/
theorem IsCompactSide.isIntervalBundleOverSurface_of_boundary_groups {h : P → ℝ}
    (hh : IsCompactSide h) (hb : SpheresBoundBalls {x | 0 < h x}) (hne : {x | 0 ≤ h x} ≠ univ)
    (hrig : IsPeripherallyRigid P h) {M : Type} [TopologicalSpace M] [CompactSpace M]
    [ConnectedSpace M] (e : M ≃ₜ {x // 0 ≤ h x})
    (he : ∀ x, h (e x) = 0 ↔ x ∈ manifoldBoundary 3 M) (hor : IsOrientableManifold 3 M)
    (hπ : ∀ x : M, Subsingleton (π_ 2 M x)) (hM₀ : IsPi1Injective (manifoldBoundary 3 M))
    {a c : manifoldBoundary 3 M}
    (hns : IsEmpty (connectedComponent a ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hac : c ∉ connectedComponent a) (γ : Quotient (a : M) c)
    (hle : ∀ β : Quotient c c, ∃ α : Quotient a a,
      (α.map (⟨Subtype.val, continuous_subtype_val⟩ : C(_, M))).trans γ =
        γ.trans (β.map ⟨Subtype.val, continuous_subtype_val⟩))
    (hge : ∀ α : Quotient a a, ∃ β : Quotient c c,
      (α.map (⟨Subtype.val, continuous_subtype_val⟩ : C(_, M))).trans γ =
        γ.trans (β.map ⟨Subtype.val, continuous_subtype_val⟩)) :
    IsIntervalBundleOverSurface M := by
  have hA := hor.isClosedTopologicalManifold_boundaryComponent a
  obtain ⟨Φ⟩ := hh.nonempty_homeomorph_prod_of_boundary_groups hb hne hrig e he hor hπ hM₀ hns hac
    γ hle hge
  exact isIntervalBundleOverSurface_of_homeomorph_prod hA.isTopologicalManifoldWithBoundary Φ

end Chartwise

end Canon

end
