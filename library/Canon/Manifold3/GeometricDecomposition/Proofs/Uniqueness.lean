/-
Minimal geometric families of tori are ambient isotopic.
-/
import Canon.Lemmas.Knot.SmoothAmbientIsotopic
import Canon.Lemmas.Manifold3.Retract
import Canon.Lemmas.NormalSurfaces.CutAlongCollar
import Canon.Manifold3.GeometricDecomposition.Proofs.SeifertPiece
import Canon.Manifold3.GeometricDecomposition.Proofs.SmoothFamily
import Canon.Manifold3.GeometricDecomposition.Proofs.Transfer
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.HyperbolicPiece
import Canon.Manifold3.TorusDecomposition.Proofs.ParallelTorus

/-!
# Minimal geometric families are ambient isotopic

A geometric family moved to smooth bands is a torus decomposition: a piece with hyperbolic
interior is atoroidal, and a piece is Seifert fibred when it is Seifert fibred less its ends.  Conversely a torus decomposition is a geometric family when geometrically atoroidal
manifolds are Seifert fibred or have hyperbolic interior.  So a minimal geometric family gives a
torus decomposition without superfluous tori, and the uniqueness of these gives an ambient
isotopy.

## Main results

* `Manifold3.GeometricDecompositionUniqueness.isTorusDecomposition_tori`
* `Manifold3.GeometricDecompositionUniqueness.isGeometricFamily_of_isTorusDecomposition`
* `Manifold3.GeometricDecompositionUniqueness.ambientIsotopic_of_minimal`
-/

noncomputable section

open Set Topology NormalSurfaces
open scoped Manifold ContDiff

namespace Manifold3.GeometricDecompositionUniqueness

open GeometricDecompositionReduction (IsGeometricFamily)
open NormalSurfaces.TorusUniqueness (IsBorderedPiece IsGeomAtoroidal BandFamily)

/-- An atoroidal compact irreducible orientable manifold is geometrically atoroidal: by the
homotopy of an inner torus into the boundary it has a boundary torus that is injective on
fundamental groups. -/
theorem isGeomAtoroidal_of_isAtoroidal {X : Type} [TopologicalSpace X] [CompactSpace X]
    [ConnectedSpace X] (hor : Canon.IsOrientableManifold 3 X) (hirr : Canon.IsIrreducible X)
    (h : IsAtoroidal X) : IsGeomAtoroidal X := by
  intro F hF
  suffices hB : IsBorderedPiece X from hB.isGeomAtoroidal h F hF
  refine ⟨inferInstance, inferInstance, hor, hirr, ?_⟩
  obtain ⟨⟨c, hc, -, hcF⟩, hFi⟩ := hF
  let e : Circle × Circle ≃ₜ F :=
    (hc.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))).toHomeomorph.trans
      (Homeomorph.setCongr hcF)
  let ιF : C(F, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let ι₀ : C(Canon.manifoldBoundary 3 X, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : C(Circle × Circle, X) := ιF.comp (e : C(Circle × Circle, F))
  have hf : ∀ p, Function.Injective (FundamentalGroup.map f p) := fun p u v huv =>
    (Canon.fundamentalGroup_map_bijective_of_homeomorph e p).1 (hFi (e p) (by
      rwa [Canon.fundamentalGroup_map_comp_apply, Canon.fundamentalGroup_map_comp_apply] at huv))
  obtain ⟨g, ⟨H⟩, hg⟩ := h f hf
  have hbe : TopManifold.boundary 3 X = Canon.manifoldBoundary 3 X :=
    TopManifold.boundary_eq_other_of_other hirr.1
  let g₀ : C(Circle × Circle, Canon.manifoldBoundary 3 X) :=
    ⟨fun q => ⟨g q, hbe ▸ hg q⟩, g.continuous.subtype_mk _⟩
  let p : Circle × Circle := (1, 1)
  obtain ⟨⟨τ⟩, -, hinj⟩ := TorusUniqueness.exists_torus_of_injective_map hor g₀ p rfl
    (Canon.fundamentalGroup_map_injective_of_homotopic (f := f) (g := ι₀.comp g₀) ⟨H⟩ (hf p))
  have := (hor.1.isClosedTopologicalManifold_boundary
    (m := 1)).isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
  let W : Set (Canon.manifoldBoundary 3 X) := connectedComponent (g₀ p)
  let v : C(W, Canon.manifoldBoundary 3 X) := ⟨Subtype.val, continuous_subtype_val⟩
  let φ : Circle × Circle ≃ₜ W := τ.symm.trans
    ((Homeomorph.setCongr (connectedComponentIn_eq_image (g₀ p).2)).trans
      (IsEmbedding.subtypeVal.homeomorphImage W).symm)
  let j₀ : C(Circle × Circle, Canon.manifoldBoundary 3 X) := v.comp (φ : C(Circle × Circle, W))
  refine ⟨ι₀.comp j₀,
    IsEmbedding.subtypeVal.comp (IsEmbedding.subtypeVal.comp φ.isEmbedding), fun q => (j₀ q).2,
    fun q => ?_⟩
  -- injectivity at the point of the homotopy, then at all points of the torus
  let q₀ := φ.symm ⟨g₀ p, mem_connectedComponent⟩
  have hq₀ : φ q₀ = ⟨g₀ p, mem_connectedComponent⟩ := φ.apply_symm_apply _
  have hWinj : Function.Injective (FundamentalGroup.map (ι₀.comp v) (φ q₀)) := by
    rw [hq₀]
    intro u w huw
    refine (Canon.bijective_map_val_of_connectedComponent_subset (L := W) (x := g₀ p)
      mem_connectedComponent subset_rfl).1 (hinj ?_)
    rwa [Canon.fundamentalGroup_map_comp_apply, Canon.fundamentalGroup_map_comp_apply] at huw
  have : Function.Injective (FundamentalGroup.map (ι₀.comp j₀) q₀) := fun u w huw => by
    refine (Canon.fundamentalGroup_map_bijective_of_homeomorph φ q₀).1 (hWinj ?_)
    have key := fun z => Canon.fundamentalGroup_map_comp_apply (ι₀.comp v)
      (φ : C(Circle × Circle, W)) q₀ z
    exact (key u).symm.trans (huw.trans (key w))
  exact FundamentalGroup.map_injective_of_path _ (PathConnectedSpace.somePath q₀ q) this

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- A collar of a family of incompressible tori lies in the interior. -/
theorem range_subset_interior {𝒯 : Set (Set M)} (hfin : 𝒯.Finite) (hd : 𝒯.PairwiseDisjoint id)
    (hinc : ∀ T ∈ 𝒯, IsIncompressibleTorus (𝓡∂ 3) T) {c : ↥(⋃₀ 𝒯) × ℝ → M}
    (hc : IsOpenEmbedding c) : range c ⊆ (𝓡∂ 3).interior M := by
  rintro _ ⟨⟨⟨s, T, hT, hs⟩, t⟩, rfl⟩
  obtain ⟨φ⟩ := TorusFamily.nonempty_homeomorph (hinc T hT)
  let j : Circle × Circle → ↥(⋃₀ 𝒯) := fun k => Set.inclusion (subset_sUnion_of_mem hT) (φ k)
  have hj : IsOpenEmbedding j :=
    (TorusFamily.isOpenEmbedding_inclusion hfin hd hinc hT).comp φ.isOpenEmbedding
  rw [← ModelWithCorners.compl_boundary, ← TopManifold.boundary_eq_modelBoundary, mem_compl_iff]
  have he : (⟨⟨s, T, hT, hs⟩, t⟩ : ↥(⋃₀ 𝒯) × ℝ) = Prod.map j id (φ.symm ⟨s, hs⟩, t) := by
    simp [j, Set.inclusion]
  rw [he, show c (Prod.map j id (φ.symm ⟨s, hs⟩, t)) = (c ∘ Prod.map j id) (φ.symm ⟨s, hs⟩, t)
    from rfl, TopManifold.mem_boundary_iff_of_isOpenEmbedding (hc.comp (hj.prodMap .id))]
  obtain ⟨Ψ, hΨ⟩ := TopManifold.exists_chart_prod (k := 2) (m := 1)
    (TopManifold.exists_chart_circle_prod_circle (φ.symm ⟨s, hs⟩))
    (⟨(EuclideanSpace.equiv (Fin 1) ℝ |>.toHomeomorph.trans
      (Homeomorph.funUnique (Fin 1) ℝ)).symm.toOpenPartialHomeomorph, mem_univ t⟩)
  exact TopManifold.notMem_boundary_of_mem_source Ψ hΨ

variable [SecondCountableTopology M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [ConnectedSpace M]

omit [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M] [SecondCountableTopology M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] in
/-- The one piece of the empty family is the manifold. -/
theorem connectedComponentIn_cut_eq_univ {S : Set M} (hS : S = ∅) (c : ↥S × ℝ → M) (x : M) :
    connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ x = univ := by
  subst hS
  have hu : (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ = univ := eq_univ_of_forall fun y => by
    rintro ⟨p, -, -⟩
    exact p.1.2
  rw [hu, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]

/-- The pieces of a family of incompressible tori are compact, connected, irreducible orientable
manifolds. -/
theorem piece_manifold (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
    {𝒯 : Set (Set M)} (hfin : 𝒯.Finite) (hd : 𝒯.PairwiseDisjoint id)
    (hinc : ∀ T ∈ 𝒯, IsIncompressibleTorus (𝓡∂ 3) T) {c : ↥(⋃₀ 𝒯) × ℝ → M}
    (hc : IsOpenEmbedding c) (h0 : ∀ x, c (x, 0) = x) (hint : range c ⊆ (𝓡∂ 3).interior M) {x : M}
    (hx : x ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ) :
    CompactSpace ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ x) ∧
      ConnectedSpace ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ x) ∧
      Canon.IsOrientableManifold 3 ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ x) ∧
      Canon.IsIrreducible ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ x) := by
  rcases 𝒯.eq_empty_or_nonempty with he | hne
  · have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
    have hor := Bridge.isOrientableManifold_of_isOrientableB_halfSpace hM
    let e : ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ x) ≃ₜ M :=
      (Homeomorph.setCongr (connectedComponentIn_cut_eq_univ (by simp [he]) c x)).trans
        (Homeomorph.Set.univ M)
    exact ⟨e.symm.compactSpace, e.symm.surjective.connectedSpace e.symm.continuous,
      hor.of_homeomorph e.symm, (hirr.toOther (.ofOther hor.1)).of_homeomorph e.symm⟩
  · have h := TorusUniqueness.isBorderedPiece_piece hfin hd hinc hc h0 hint hM hirr hne hx
    exact ⟨h.compactSpace, h.connectedSpace, h.isOrientableManifold, h.isIrreducible⟩

/-- **A geometric family of bands is a torus decomposition.** -/
theorem isTorusDecomposition_tori (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M) (S : BandFamily M)
    (hgeo : IsGeometricFamily S.tori) : IsTorusDecomposition (𝓡∂ 3) S.tori := by
  obtain ⟨c, hc, h0, hint, -⟩ := S.exists_collar
  have hfin := S.finite_tori
  have hd := S.pairwiseDisjoint_tori
  have hinc := fun T (hT : T ∈ S.tori) => S.isIncompressibleTorus hT
  have hcpt : IsCompact (⋃₀ S.tori) := S.isCompact_union
  have hcl : IsClosed (c '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) := TorusUniqueness.isClosed_band hcpt hc
  refine ⟨hfin, hd, hinc, _, isCutAlong_of_collar hc h0 hcl, fun y hy => ?_⟩
  have hsurf := TorusUniqueness.manifoldInterior_sUnion_tori hfin hd hinc
  have hdis : Disjoint (range c) (TopManifold.boundary 3 M) := by
    rw [TopManifold.boundary_eq_modelBoundary, ← ModelWithCorners.compl_interior]
    exact disjoint_compl_right.mono_left hint
  obtain ⟨hKc, hKconn, hKor, -⟩ := piece_manifold hM hirr hfin hd hinc hc h0 hint hy
  obtain ⟨x, hx, h, hmove⟩ := exists_component_homeomorph hcpt hc h0 hy
  rcases hgeo.2.2.2 x hx with ⟨⟨F⟩⟩ | ⟨⟨H⟩⟩
  · set K := connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y
    set E := c '' {p : ↥(⋃₀ S.tori) × ℝ | p.2 = 1 ∨ p.2 = -1} with hE
    rcases S.tori.eq_empty_or_nonempty with he | hne
    · have hempty : E = ∅ := eq_empty_of_forall_notMem fun z => by
        rintro ⟨p, -, -⟩
        obtain ⟨T, hT, -⟩ := p.1.2
        simp [he] at hT
      exact .inl ⟨(F.map h).map (Homeomorph.setCongr (by rw [hempty, sdiff_empty]))⟩
    have hK := TorusUniqueness.isBorderedPiece_piece hfin hd hinc hc h0 hint hM hirr hne hy
    let E' : Set K := Subtype.val ⁻¹' E
    let e : ↥(K \ E) ≃ₜ ↥E'ᶜ :=
      { toFun := fun z => ⟨⟨z, z.2.1⟩, z.2.2⟩
        invFun := fun z => ⟨z.1.1, z.1.2, z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    refine .inl (SeifertInterior.nonempty_seifertFibration_of_compl hK
      ((TorusUniqueness.isClosed_ends hcpt hc).preimage continuous_subtype_val : IsClosed E')
      (fun z hz => ?_) ((F.map h).map e))
    rw [TorusUniqueness.manifoldBoundary_piece hcpt hc hy]
    exact .inl hz
  · obtain ⟨e⟩ := GeometricDecompositionTransfer.nonempty_homeomorph_interior hcpt hc hsurf hdis
      hy h hmove
    exact .inr (isAtoroidal_of_isOrientableManifold hKor
      { H with homeomorph := e.symm.trans H.homeomorph })

/-- **A torus decomposition is a geometric family**, if a geometrically atoroidal manifold is
Seifert fibred or has a complete structure on its interior. -/
theorem isGeometricFamily_of_isTorusDecomposition
    (hgeom : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X],
      Canon.IsOrientableManifold 3 X → Canon.IsIrreducible X → IsGeomAtoroidal X →
        Nonempty (SeifertFibration X) ∨
          Nonempty (Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 X)ᶜ))
    (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M) {𝒯 : Set (Set M)}
    (h : IsTorusDecomposition (𝓡∂ 3) 𝒯) : IsGeometricFamily 𝒯 := by
  obtain ⟨c, hc, h0, hpiece⟩ := TorusFamily.exists_collar h
  have hfin := TorusFamily.finite h
  have hd := TorusFamily.pairwiseDisjoint h
  have hinc := fun T (hT : T ∈ 𝒯) => TorusFamily.isIncompressibleTorus_of_mem h hT
  have hint := range_subset_interior hfin hd hinc hc
  obtain ⟨htori, hcomp⟩ := GeometricDecompositionTransfer.torusFamily_of_pieces hfin hd hinc hc
    h0 hint (fun _ => True) fun x hx => by
      obtain ⟨hKc, hKconn, hKor, hKirr⟩ := piece_manifold hM hirr hfin hd hinc hc h0 hint hx
      rcases hpiece x hx with hS | hA
      · exact .inl hS
      · exact (hgeom _ hKor hKirr (isGeomAtoroidal_of_isAtoroidal hKor hKirr hA)).imp id
          fun ⟨H⟩ => ⟨H, trivial⟩
  exact ⟨hfin, hd, htori, fun x hx => (hcomp x hx).imp id fun ⟨H, _⟩ => ⟨H⟩⟩

/-- **Minimal geometric families are ambient isotopic**, given the uniqueness of torus
decompositions without superfluous tori and the input of the lemma above. -/
theorem ambientIsotopic_of_minimal
    (hcarried : ∀ {𝒯 𝒯' : Set (Set M)}, IsTorusDecomposition (𝓡∂ 3) 𝒯 →
      IsTorusDecomposition (𝓡∂ 3) 𝒯' → (∀ 𝒮 ⊂ 𝒯, ¬ IsTorusDecomposition (𝓡∂ 3) 𝒮) →
      (∀ 𝒮 ⊂ 𝒯', ¬ IsTorusDecomposition (𝓡∂ 3) 𝒮) →
      ∃ g : ↥(⋃₀ 𝒯) → M, Knot.SmoothAmbientIsotopic (𝓡∂ 3) Subtype.val g ∧ range g = ⋃₀ 𝒯')
    (hgeom : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X],
      Canon.IsOrientableManifold 3 X → Canon.IsIrreducible X → IsGeomAtoroidal X →
        Nonempty (SeifertFibration X) ∨
          Nonempty (Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 X)ᶜ))
    (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M) {𝒯 𝒯' : Set (Set M)}
    (h₁ : Minimal IsGeometricFamily 𝒯) (h₂ : Minimal IsGeometricFamily 𝒯') :
    Knot.AmbientIsotopic (⋃₀ 𝒯) (⋃₀ 𝒯') := by
  have key : ∀ {𝒰 : Set (Set M)}, Minimal IsGeometricFamily 𝒰 →
      ∃ S : BandFamily M, Knot.AmbientIsotopic (⋃₀ 𝒰) (⋃₀ S.tori) ∧
        IsTorusDecomposition (𝓡∂ 3) S.tori ∧
        ∀ 𝒮 ⊂ S.tori, ¬ IsTorusDecomposition (𝓡∂ 3) 𝒮 := by
    intro 𝒰 h
    obtain ⟨φ, S, hφ, hS⟩ :=
      GeometricDecompositionSmoothing.exists_bandFamily h.1.1 h.1.2.1 h.1.2.2.1
    have hmin : Minimal IsGeometricFamily S.tori :=
      hS ▸ GeometricDecompositionReduction.minimal_image h φ
    refine ⟨S, ?_, isTorusDecomposition_tori hM hirr S hmin.1, fun 𝒮 h𝒮 h' =>
      hmin.not_ssubset (isGeometricFamily_of_isTorusDecomposition hgeom hM hirr h') h𝒮⟩
    rw [hS, ← image_sUnion]
    exact GeometricDecompositionSmoothing.ambientIsotopic_image hφ _
  obtain ⟨S₁, hi₁, hd₁, hl₁⟩ := key h₁
  obtain ⟨S₂, hi₂, hd₂, hl₂⟩ := key h₂
  obtain ⟨g, hg, hgr⟩ := hcarried hd₁ hd₂ hl₁ hl₂
  have hmid : Knot.AmbientIsotopic (⋃₀ S₁.tori) (⋃₀ S₂.tori) := by
    have h := hg.ambientIsotopic_range
    rwa [hgr, Subtype.range_coe] at h
  exact (hi₁.trans hmid).trans hi₂.symm

end Manifold3.GeometricDecompositionUniqueness

end
