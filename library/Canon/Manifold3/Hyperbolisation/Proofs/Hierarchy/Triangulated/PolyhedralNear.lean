/-
Piecewise affine bijections of polyhedral three-manifolds near a homeomorphism.
-/
import Canon.Bridge.Proofs.Manifold3.BoundarySmoothing
import Canon.Bridge.Proofs.Manifold3.PolyhedralDouble
import Canon.Bridge.Proofs.Manifold3.StraightDouble
import Canon.Bridge.Proofs.PiecewiseLinear.Whitehead.SmallStraight
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Connected

/-!
# Piecewise affine bijections near a homeomorphism

Homeomorphic connected polyhedral three-manifolds correspond piecewise affinely by a bijection
which keeps a compact part of the boundary in an open part into which the homeomorphism carries it.

Route: the homeomorphism becomes a diffeomorphism of smooth structures in which the polyhedra are
smoothly triangulated; the doubles with straight seams are then matched by Whitehead's method
with small displacements.

## Main results

* `Manifold3.Hyperbolisation.exists_piecewiseAffine_bijOn_near`
-/

open Set Function Filter Topology Geometry Geometry.SimplicialComplex Canon
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.Hyperbolisation

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **A piecewise affine bijection near a homeomorphism on the boundary.** Homeomorphic connected
polyhedral three-manifolds correspond piecewise affinely, a given compact part of the boundary
staying in a given open part into which the homeomorphism carries it. -/
theorem exists_piecewiseAffine_bijOn_near {A : Set E} {B : Set F} (hA : IsCompactPolyhedron A)
    (hB : IsCompactPolyhedron B) (hM : TopManifold.IsTopologicalManifold 3 A) (hc : IsConnected A)
    (e : A ≃ₜ B) {K : Set A} (hK : IsCompact K) (hKb : K ⊆ TopManifold.boundary 3 A) {V : Set B}
    (hV : IsOpen (Subtype.val ⁻¹' V : Set (TopManifold.boundary 3 B))) (hKV : MapsTo e K V) :
    ∃ (f : E → F) (g : F → E), IsPiecewiseAffineBijOn f A B ∧ IsPiecewiseAffineBijOn g B A ∧
      InvOn g f A B ∧ ∀ x ∈ K, f (x : E) ∈ Subtype.val '' V := by
  obtain ⟨K₀, hK₀, rfl⟩ := hA
  obtain ⟨L₀, hL₀, rfl⟩ := hB
  have : Nonempty K₀.space := hc.nonempty.to_subtype
  have : Nonempty L₀.space := ‹Nonempty K₀.space›.map e
  have hMB : TopManifold.IsTopologicalManifold 3 L₀.space := .ofOther (hM.toOther.of_homeomorph e)
  obtain ⟨csA, RA, fA, hmA, hRA, hspA, hfA, hregA⟩ :=
    exists_smoothStructure_complex hK₀ hc.nonempty hM
  obtain ⟨csB, RB, fB, hmB, hRB, hspB, hfB, hregB⟩ :=
    exists_smoothStructure_complex hL₀ (Set.nonempty_coe_sort.1 inferInstance) hMB
  let := csA
  let := csB
  have : CompactSpace K₀.space := isCompact_iff_compactSpace.1 (hK₀.isCompact_biUnion fun s _ =>
    s.finite_toSet.isCompact_convexHull (𝕜 := ℝ))
  have : CompactSpace L₀.space := e.compactSpace
  have : ConnectedSpace L₀.space :=
    have : ConnectedSpace K₀.space := isConnected_iff_connectedSpace.1 hc
    e.surjective.connectedSpace e.continuous
  have hbA : TopManifold.boundary 3 K₀.space = (𝓡∂ 3).boundary K₀.space := by
    rw [TopManifold.boundary_eq_other_of_chartedSpace, manifoldBoundary_eq_boundary]
  have hbB : TopManifold.boundary 3 L₀.space = (𝓡∂ 3).boundary L₀.space := by
    rw [TopManifold.boundary_eq_other_of_chartedSpace, manifoldBoundary_eq_boundary]
  obtain ⟨G, hGK⟩ := SmoothUniqueness.exists_diffeomorph_mapsTo_boundary e hK (hbA ▸ hKb)
    (V := V) (by rw [← hbB]; exact hV) hKV
  have hGb : ∀ x, G x ∈ (𝓡∂ 3).boundary L₀.space ↔ x ∈ (𝓡∂ 3).boundary K₀.space := fun x => by
    rw [← Brouwer.image_boundary_of_homeomorph (𝓡∂ 3) (𝓡∂ 3) G.toHomeomorph]
    exact G.toHomeomorph.injective.mem_set_image
  obtain ⟨D, _, _, 𝔄, i, j, hat, hi, hj, hun, hmeet, heq, hstraight, hsheets⟩ :=
    exists_straightDouble (M := L₀.space)
  -- the two complexes
  have hcA : ContinuousOn fA K₀.space := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_id.congr fun y => (hfA y).symm
  have hcB : ContinuousOn fB L₀.space := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_id.congr fun y => (hfB y).symm
  have hvalA : ∀ x ∈ K₀.space, (fA x : E) = x := fun x hx => congrArg Subtype.val (hfA ⟨x, hx⟩)
  have hvalB : ∀ y ∈ L₀.space, (fB y : F) = y := fun y hy => congrArg Subtype.val (hfB ⟨y, hy⟩)
  have hQA : ∀ x ∈ RA.space, x ∈ Subtype.val '' TopManifold.boundary 3 K₀.space ↔
      (G ∘ fA) x ∈ (𝓡∂ 3).boundary L₀.space := fun x hx => by
    rw [comp_apply, hGb, ← hbA, hfA ⟨x, hspA ▸ hx⟩]
    exact ⟨fun ⟨y, hy, hyx⟩ => (Subtype.ext hyx : y = ⟨x, _⟩) ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  have hQB : ∀ y ∈ RB.space, y ∈ Subtype.val '' TopManifold.boundary 3 L₀.space ↔
      fB y ∈ (𝓡∂ 3).boundary L₀.space := fun y hy => by
    rw [← hbB, hfB ⟨y, hspB ▸ hy⟩]
    exact ⟨fun ⟨z, hz, hzy⟩ => (Subtype.ext hzy : z = ⟨y, _⟩) ▸ hz, fun h => ⟨_, h, rfl⟩⟩
  obtain ⟨KA, φA, ρA, hC₁, hs₁, hcell₁, hseam₁, hlift₁, hl₁, hp₁⟩ :=
    exists_doubledComplex hRA (f := G ∘ fA)
      (fun a ha b hb hab => by
        rw [hspA] at ha hb
        rw [← hvalA a ha, ← hvalA b hb, G.injective hab])
      (G.continuous.comp_continuousOn (by rw [hspA]; exact hcA))
      (eq_univ_of_forall fun y => ⟨(G.symm y : E), by rw [hspA]; exact (G.symm y).2, by
        rw [comp_apply, hfA, G.apply_symm_apply]⟩)
      (fun s hs x hx => by
        obtain ⟨S, hS, hSinj⟩ := hregA s hs x hx
        obtain ⟨S', hS', hSS⟩ := exists_strictWithin_diffeomorph G hx
          ((hcA.mono (hspA ▸ RA.convexHull_subset_space hs)) x hx) hS
        exact ⟨S', hS', fun w hw h => hSinj w hw (hSS w h)⟩)
      (CommonTriangulation.isCompactPolyhedron_boundary ⟨K₀, hK₀, rfl⟩ hM)
      (hspA.symm ▸ Subtype.coe_image_subset _ _) hQA hi hj hun hmeet heq hsheets
  obtain ⟨KB, φB, ρB, hC₂, hs₂, hcell₂, hseam₂, hlift₂, hl₂, hp₂⟩ :=
    exists_doubledComplex hRB (f := fB)
      (fun a ha b hb hab => by
        rw [hspB] at ha hb
        rw [← hvalB a ha, ← hvalB b hb, hab])
      (by rw [hspB]; exact hcB)
      (eq_univ_of_forall fun y => ⟨(y : F), by rw [hspB]; exact y.2, hfB y⟩) hregB
      (CommonTriangulation.isCompactPolyhedron_boundary ⟨L₀, hL₀, rfl⟩ hMB)
      (hspB.symm ▸ Subtype.coe_image_subset _ _) hQB hi hj hun hmeet heq hsheets
  -- how small the displacement must be
  set Z := i '' (𝓡∂ 3).boundary L₀.space
  obtain ⟨W₀, hW₀, hW₀V⟩ := isOpen_induced_iff.1 hV
  obtain ⟨W, hW, hWW₀⟩ := hi.isInducing.isOpen_iff.1 hW₀
  have hWV : ∀ z, i z ∈ W ∩ Z → z ∈ V := fun z hz => by
    have hzb : z ∈ TopManifold.boundary 3 L₀.space := hbB ▸ hi.injective.mem_set_image.1 hz.2
    exact (Set.ext_iff.1 hW₀V ⟨z, hzb⟩).1 (show z ∈ W₀ from hWW₀ ▸ hz.1)
  obtain ⟨δ, hδ, hδW⟩ := (hK.image (hi.continuous.comp G.continuous)).exists_thickening_subset_open
    hW (by
      rintro _ ⟨x, hx, rfl⟩
      have hxb : G x ∈ TopManifold.boundary 3 L₀.space := hbB ▸ (hGb x).2 (hbA ▸ hKb hx)
      exact hWW₀.superset ((Set.ext_iff.1 hW₀V ⟨G x, hxb⟩).2 (hGK hx)))
  have hint : IsPreconnected (manifoldInterior 3 L₀.space) :=
    hMB.toOther.isPreconnected_manifoldInterior
  obtain ⟨x₀, hx₀⟩ : (manifoldInterior 3 L₀.space).Nonempty :=
    (isTopologicalManifoldWithBoundary_of_chartedSpace (n := 3)
      (M := L₀.space)).dense_manifoldInterior.nonempty
  have hintc : manifoldInterior 3 L₀.space = ((𝓡∂ 3).boundary L₀.space)ᶜ := by
    rw [← manifoldBoundary_eq_boundary, manifoldBoundary, compl_compl]
  have hjc : IsClosed (range j) := (isCompact_range hj.continuous).isClosed
  have hx₀j : i x₀ ∉ range j := fun h => by
    obtain ⟨z, hz, hzx⟩ := hmeet.subset ⟨mem_range_self _, h⟩
    exact hintc.subset hx₀ (hi.injective hzx ▸ hz)
  obtain ⟨η, hη, hηj⟩ := Metric.isOpen_iff.1 hjc.isOpen_compl _ hx₀j
  obtain ⟨τ, τi, h, hτ, hτi, hτm, hτim, hleft, hright, hval, hZ, hsmall⟩ :=
    hC₁.exists_piecewiseAffine_straight_near hat hC₂ hs₁ hs₂ hcell₁ hcell₂ hseam₁ hseam₂
      hstraight (lt_min hδ hη)
  -- the first copy is kept
  have hside : ∀ ψ : D ≃ₜ D, ψ '' Z = Z → dist (ψ (i x₀)) (i x₀) < η →
      MapsTo ψ (range i) (range i) := by
    rintro ψ hψ hd _ ⟨z, rfl⟩
    by_cases hz : z ∈ (𝓡∂ 3).boundary L₀.space
    · exact image_subset_range _ _ (hψ.subset ⟨_, mem_image_of_mem i hz, rfl⟩)
    have hsub : ψ '' (i '' manifoldInterior 3 L₀.space) ⊆ (range j)ᶜ ∪ (range i)ᶜ := by
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rw [← compl_inter, inter_comm, hmeet]
      intro hmem
      obtain ⟨q, hq, hqe⟩ := hψ.superset hmem
      rw [ψ.injective hqe, hi.injective.mem_set_image] at hq
      exact hintc.subset hy hq
    have h := IsPreconnected.subset_left_of_subset_union hjc.isOpen_compl
      (isCompact_range hi.continuous).isClosed.isOpen_compl
      (disjoint_compl_left_iff_subset.2 fun q hq => by
        rcases hun.superset (mem_univ q) with h' | h'
        exacts [absurd h' hq, h'])
      hsub ⟨_, mem_image_of_mem _ (mem_image_of_mem i hx₀), hηj (Metric.mem_ball.2 hd)⟩
      ((hint.image i hi.continuous.continuousOn).image ψ ψ.continuous.continuousOn)
      (mem_image_of_mem _ (mem_image_of_mem i (hintc.superset hz)))
    exact (hun.superset (mem_univ _)).resolve_right h
  have hh : MapsTo h (range i) (range i) :=
    hside h hZ ((hsmall _).trans_le (min_le_right _ _))
  have hh' : MapsTo h.symm (range i) (range i) := by
    refine hside h.symm ?_ ?_
    · conv_lhs => rw [← hZ]
      rw [← image_comp]
      simp
    · rw [dist_comm]
      have hs := hsmall (h.symm (i x₀))
      rw [h.apply_symm_apply] at hs
      exact hs.trans_le (min_le_right _ _)
  -- the bijection
  set f := fun x => (τ (x, ρA x)).1 with hfdef
  set g := fun y => (τi (y, ρB y)).1 with hgdef
  have hf : ∀ x ∈ K₀.space, f x ∈ L₀.space ∧ i (fB (f x)) = h (i (G (fA x))) := fun x hx => by
    obtain ⟨hmem, hv⟩ := hl₁ x (hspA ▸ hx)
    have he : φB (τ (x, ρA x)) = h (i (G (fA x))) := (hval _ hmem).trans (congrArg h hv)
    obtain ⟨hm, hfirst⟩ := hp₂ _ (hτm hmem)
    refine ⟨hspB ▸ hm, ?_⟩
    rw [← he, ← (hl₂ _ hm).2, ← hfirst (he ▸ hh (mem_range_self _))]
  have hg : ∀ y ∈ L₀.space, g y ∈ K₀.space ∧ i (G (fA (g y))) = h.symm (i (fB y)) := fun y hy => by
    obtain ⟨hmem, hv⟩ := hl₂ y (hspB ▸ hy)
    have he : φA (τi (y, ρB y)) = h.symm (i (fB y)) := by
      rw [← hv, Homeomorph.eq_symm_apply, ← hval _ (hτim hmem), hright hmem]
    obtain ⟨hm, hfirst⟩ := hp₁ _ (hτim hmem)
    refine ⟨hspA ▸ hm, ?_⟩
    rw [← he, ← show φA (g y, ρA (g y)) = i (G (fA (g y))) from (hl₁ _ hm).2,
      ← hfirst (he ▸ hh' (mem_range_self _))]
  have hinv : InvOn g f K₀.space L₀.space := by
    constructor
    · intro x hx
      obtain ⟨hm, he⟩ := hf x hx
      obtain ⟨hm', he'⟩ := hg _ hm
      rw [he, h.symm_apply_apply] at he'
      exact (hvalA _ hm').symm.trans ((congrArg Subtype.val (G.injective (hi.injective he'))).trans
        (hvalA x hx))
    · intro y hy
      obtain ⟨hm, he⟩ := hg y hy
      obtain ⟨hm', he'⟩ := hf _ hm
      rw [he, h.apply_symm_apply] at he'
      exact (hvalB _ hm').symm.trans ((congrArg Subtype.val (hi.injective he')).trans (hvalB y hy))
  refine ⟨f, g, ⟨?_, hinv.bijOn (fun x hx => (hf x hx).1) fun y hy => (hg y hy).1⟩,
    ⟨?_, hinv.symm.bijOn (fun y hy => (hg y hy).1) fun x hx => (hf x hx).1⟩, hinv,
    fun x hx => ?_⟩
  · rw [← hspA]
    exact ((isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ F ℝ).toContinuousAffineMap univ).comp
        (hτ.comp hlift₁ fun x hx => (hl₁ x hx).1) (mapsTo_univ _ _))
  · rw [← hspB]
    exact ((isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap univ).comp
        (hτi.comp hlift₂ fun y hy => (hl₂ y hy).1) (mapsTo_univ _ _))
  · obtain ⟨hm, he⟩ := hf x x.2
    rw [hfA] at he
    refine ⟨fB (f x), hWV _ ⟨?_, ?_⟩, hvalB _ hm⟩ <;> rw [he]
    · exact hδW (Metric.mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hx,
        (hsmall _).trans_le (min_le_left _ _)⟩)
    · exact hZ.subset (mem_image_of_mem h (mem_image_of_mem i ((hGb x).2 (hbA ▸ hKb hx))))

end Manifold3.Hyperbolisation

end
