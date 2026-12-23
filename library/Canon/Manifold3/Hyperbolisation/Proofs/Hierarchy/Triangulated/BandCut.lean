/-
A polyhedron cut along a polyhedral band.
-/
import Canon.Lemmas.Manifold3.Hierarchy.GraphCut
import Canon.Lemmas.NormalSurfaces.TorusFamily.Interface
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.PolyhedralBand

/-!
# Cutting a polyhedron linearly

A polyhedron with a polyhedral band is cut along the surface by a polyhedron in one dimension more
and the linear projection, which is injective on convex parts.

## Main results

* `Manifold3.Hyperbolisation.exists_bandCut`.
-/

open Set Function Topology Geometry Geometry.SimplicialComplex Canon
open NormalSurfaces NormalSurfaces.Haken.Hierarchy

namespace Manifold3.Hyperbolisation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [FiniteDimensional ℝ E]

/-- **The linear cut.** The graph of a height over the half band cuts the polyhedron along the
surface by the first projection. -/
theorem exists_bandCut {A S H : Set E} (hA : IsCompactPolyhedron A) (h : IsPolyhedralBand A S H)
    (hcut : ∀ Z : Set A, IsCutAlong (Subtype.val ⁻¹' S) Z →
      TopManifold.IsTopologicalManifold 3 Z) :
    ∃ A' : Set (E × ℝ), IsCompactPolyhedron A' ∧ TopManifold.IsTopologicalManifold 3 A' ∧
      (∀ C ⊆ A', Convex ℝ C → InjOn Prod.fst C) ∧
      (∀ P, IsPolyhedralGraph P → IsPolyhedralGraph (A' ∩ Prod.fst ⁻¹' P)) ∧
      (∀ C, IsCompactPolyhedron C → IsCompactPolyhedron (A' ∩ Prod.fst ⁻¹' C)) ∧
      (∃ Z : Set A, IsCutAlong (Subtype.val ⁻¹' S) Z ∧ Nonempty (Z ≃ₜ A')) ∧
      ∃ hmaps : MapsTo Prod.fst A' A, IsSplitting hmaps.restrict (Subtype.val ⁻¹' S)
        {p | p.1.1 ∈ S ∧ p.1.2 = 0} {p | p.1.1 ∈ S ∧ p.1.2 = 1} := by
  classical
  have hAc : IsCompact A := GluingSpines.isCompact_of_isCompactPolyhedron hA
  have : CompactSpace A := isCompact_iff_compactSpace.1 hAc
  set S₁ : Set A := Subtype.val ⁻¹' S
  obtain ⟨c, hc, hc0, hcH⟩ : ∃ c : S₁ × ℝ → A, IsOpenEmbedding c ∧ (∀ y, c (y, 0) = y) ∧
      Subtype.val '' (c '' {p | p.2 ∈ Icc (0 : ℝ) 1}) = H := h.exists_collar
  have hSc : IsCompact S₁ := h.witness.1.2.1.isCompact
  have : CompactSpace S₁ := isCompact_iff_compactSpace.1 hSc
  set H₁ : Set A := c '' {p | p.2 ∈ Icc (0 : ℝ) 1}
  have hband : ∀ J : Set ℝ, IsCompact J → IsClosed (c '' {p | p.2 ∈ J}) := fun J hJ => by
    rw [show {p : S₁ × ℝ | p.2 ∈ J} = univ ×ˢ J by ext; simp]
    exact ((isCompact_univ.prod hJ).image hc.continuous).isClosed
  set T : Set E := Subtype.val '' (c '' {p | p.2 ∈ ({1} : Set ℝ)})
  have hcl : closure (A \ H) = Subtype.val '' closure H₁ᶜ := by
    rw [← (IsClosed.isClosedEmbedding_subtypeVal hAc.isClosed).closure_image_eq,
      Set.image_compl_eq_range_sdiff_image Subtype.val_injective, Subtype.range_coe, hcH]
  have hSA : S ⊆ A := h.surface_subset.trans h.subset
  have hHT : H ∩ closure (A \ H) = S ∪ T := by
    rw [hcl, ← hcH, ← image_inter Subtype.val_injective]
    ext z
    constructor
    · rintro ⟨x, ⟨⟨⟨y, s⟩, hs, rfl⟩, hx⟩, rfl⟩
      rcases Manifold3.mem_half_of_mem_closure hc hx with h0 | h1
      · obtain rfl : s = 0 := le_antisymm h0 hs.1
        exact .inl (by rw [hc0]; exact y.2)
      · obtain rfl : s = 1 := le_antisymm hs.2 h1
        exact .inr ⟨_, ⟨(y, 1), rfl, rfl⟩, rfl⟩
    · rintro (hz | ⟨_, ⟨⟨y, s⟩, rfl, rfl⟩, rfl⟩)
      · refine ⟨c (⟨⟨z, hSA hz⟩, hz⟩, 0), ⟨⟨_, by norm_num, rfl⟩,
          Manifold3.mem_closure_of_end hc _ (.inl le_rfl)⟩, by rw [hc0]⟩
      · exact ⟨_, ⟨⟨(y, 1), by norm_num, rfl⟩, Manifold3.mem_closure_of_end hc _ (.inr le_rfl)⟩, rfl⟩
  have hT : IsClosed T :=
    (IsClosed.isClosedEmbedding_subtypeVal hAc.isClosed).isClosedMap _
      (hband _ isCompact_singleton)
  have hST : Disjoint S T := by
    rw [Set.disjoint_left]
    rintro _ hz ⟨_, ⟨⟨y, s⟩, rfl, rfl⟩, rfl⟩
    have h1 := hc.injective ((hc0 ⟨c (y, 1), hz⟩).trans rfl)
    exact zero_ne_one (congrArg Prod.snd h1)
  obtain ⟨w, hw, hwS, hwT, hG⟩ := exists_cutHeight hA h.isCompactPolyhedron h.subset
    h.surface_isCompactPolyhedron h.surface_subset hHT hT hST
  set Z : Set A := (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ
  have hZcut : IsCutAlong S₁ Z := isCutAlong_of_collar hc hc0 (hband _ isCompact_Icc)
  have hZ := hcut Z hZcut
  obtain ⟨⟨φ⟩, hsplit⟩ := exists_homeomorph_graphCut (w := fun x : A => w x) hSc hc hc0
    h.witness.2.2.2.1 hZ ((hw.1.domRestrict).continuousOn) (fun y => hwS _ (by rw [hc0]; exact y.2))
    fun y => hwT _ ⟨_, ⟨(y, 1), rfl, rfl⟩, rfl⟩
  -- the graph in the ambient space
  set G : Set (A × ℝ) := graphCut H₁ fun x : A => w x
  let v : A × ℝ → E × ℝ := Prod.map Subtype.val id
  have hv : IsEmbedding v := IsEmbedding.subtypeVal.prodMap IsEmbedding.id
  set A' : Set (E × ℝ) := (fun x => (x, (0 : ℝ))) '' closure (A \ H) ∪ (fun x => (x, w x)) '' H
  have hA' : A' = v '' G := by
    simp only [A']
    rw [hcl, ← hcH]
    simp only [G, graphCut, image_union, image_image, v, Prod.map, id_eq]
  let ψ : G ≃ₜ A' := (hv.homeomorphImage G).trans (Homeomorph.setCongr hA'.symm)
  have hψ : ∀ p : G, ((ψ p : E × ℝ)) = v p := fun p => rfl
  have hmaps : MapsTo Prod.fst A' A := by
    rintro _ hp
    obtain ⟨p, -, rfl⟩ := hA' ▸ hp
    exact p.1.2
  refine ⟨A', hG, hZ.of_isOpenEmbedding (φ.trans ψ).symm.isOpenEmbedding, fun C hC hconv => ?_,
    fun P hP => ?_, fun C hC => ?_, ⟨Z, hZcut, ⟨φ.trans ψ⟩⟩, hmaps, ?_⟩
  · intro p hp q hq he
    by_contra hne
    have hsub : segment ℝ p q ⊆ A' ∩ Prod.fst ⁻¹' {p.1} := fun r hr => by
      refine ⟨hC (hconv.segment_subset hp hq hr), ?_⟩
      obtain ⟨a, b, -, -, hab, rfl⟩ := hr
      show (a • p + b • q).1 = p.1
      rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, ← he, ← add_smul, hab, one_smul]
    have hfin : (A' ∩ Prod.fst ⁻¹' {p.1}).Finite := by
      refine ((finite_singleton (p.1, w p.1)).insert (p.1, (0 : ℝ))).subset ?_
      rintro ⟨a, b⟩ ⟨⟨x, -, hx⟩ | ⟨x, -, hx⟩, ha⟩ <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx <;>
        obtain rfl : x = p.1 := ha
      exacts [.inl rfl, .inr rfl]
    refine (hfin.subset hsub).not_infinite ?_
    rw [segment_eq_image']
    exact (Icc_infinite zero_lt_one).image fun a _ b _ hab =>
      smul_left_injective ℝ (sub_ne_zero.2 (Ne.symm hne)) (add_left_cancel hab)
  · have hclP := CommonTriangulation.isCompactPolyhedron_closure_diff hA h.isCompactPolyhedron h.subset
    have hPA' : A' ∩ Prod.fst ⁻¹' P =
        (fun x => (x, (0 : ℝ))) '' (P ∩ closure (A \ H)) ∪ (fun x => (x, w x)) '' (P ∩ H) := by
      simp only [A', union_inter_distrib_right, ← image_inter_preimage]
      congr 1 <;> (rw [inter_comm]; rfl)
    rw [hPA']
    refine IsPolyhedralGraph.union ?_ ?_
    · exact (hP.mono (CommonTriangulation.isCompactPolyhedron_inter hP.1 hclP)
        inter_subset_left).image hclP inter_subset_right
        ((isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) _).prodMk
          (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.const ℝ E (0 : ℝ)) _))
    · exact (hP.mono (CommonTriangulation.isCompactPolyhedron_inter hP.1 h.isCompactPolyhedron)
        inter_subset_left).image h.isCompactPolyhedron inter_subset_right
        ((isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) _).prodMk
          (hw.mono h.subset))
  · have hclP := CommonTriangulation.isCompactPolyhedron_closure_diff hA h.isCompactPolyhedron h.subset
    have hCA' : A' ∩ Prod.fst ⁻¹' C =
        (fun x => (x, (0 : ℝ))) '' (C ∩ closure (A \ H)) ∪ (fun x => (x, w x)) '' (C ∩ H) := by
      simp only [A', union_inter_distrib_right, ← image_inter_preimage]
      congr 1 <;> (rw [inter_comm]; rfl)
    rw [hCA']
    refine GluingSpines.isCompactPolyhedron_union ?_ ?_
    · exact GluingSpines.isCompactPolyhedron_image
        (CommonTriangulation.isCompactPolyhedron_inter hC hclP)
        (((isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) _).prodMk
          (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.const ℝ E (0 : ℝ)) _)).mono
          inter_subset_right)
    · exact GluingSpines.isCompactPolyhedron_image
        (CommonTriangulation.isCompactPolyhedron_inter hC h.isCompactPolyhedron)
        (((isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) _).prodMk
          (hw.mono h.subset)).mono inter_subset_right)
  · have hq : hmaps.restrict = (fun p : G => p.1.1) ∘ ψ.symm := funext fun p => by
      obtain ⟨p, rfl⟩ := ψ.surjective p
      rw [comp_apply, ψ.symm_apply_apply]
      exact Subtype.ext rfl
    have hpart : ∀ r : ℝ, ψ '' {p : G | p.1.1 ∈ S₁ ∧ p.1.2 = r} =
        {p : A' | p.1.1 ∈ S ∧ p.1.2 = r} := fun r => by
      ext p
      obtain ⟨p, rfl⟩ := ψ.surjective p
      exact ψ.injective.mem_set_image
    rw [hq, ← hpart, ← hpart]
    have hb : TopManifold.boundary 3 A' = ψ '' TopManifold.boundary 3 G :=
      (TopManifold.image_boundary (n := 3) ψ).symm
    exact
      { continuous := hsplit.continuous.comp ψ.symm.continuous
        surjective := hsplit.surjective.comp ψ.symm.surjective
        isClosed_left := ψ.isClosedMap _ hsplit.isClosed_left
        isClosed_right := ψ.isClosedMap _ hsplit.isClosed_right
        disjoint := (disjoint_image_iff ψ.injective).2 hsplit.disjoint
        image_left := by rw [← image_comp, comp_assoc, ψ.symm_comp_self, comp_id, hsplit.image_left]
        image_right := by
          rw [← image_comp, comp_assoc, ψ.symm_comp_self, comp_id, hsplit.image_right]
        injOn_left := hsplit.injOn_left.comp ψ.symm.injective.injOn
          fun p ⟨q, hq, e⟩ => e ▸ (ψ.symm_apply_apply q).symm ▸ hq
        injOn_right := hsplit.injOn_right.comp ψ.symm.injective.injOn
          fun p ⟨q, hq, e⟩ => e ▸ (ψ.symm_apply_apply q).symm ▸ hq
        preimage_eq := by
          rw [preimage_comp, hsplit.preimage_eq, preimage_union, ψ.image_eq_preimage_symm,
            ψ.image_eq_preimage_symm]
        injOn_compl := hsplit.injOn_compl.comp ψ.symm.injective.injOn fun p hp => hp
        boundary_eq := by
          rw [hb, hsplit.boundary_eq, image_union, image_union, preimage_comp,
            ψ.image_eq_preimage_symm (TopManifold.boundary 3 A |> preimage fun p : G => p.1.1)] }

end Manifold3.Hyperbolisation
