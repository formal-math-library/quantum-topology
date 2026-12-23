/-
Pieces of the cuts along a family of tori and along a part of it.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.CommonCollar
import Canon.Manifold3.TorusDecomposition.Proofs.PieceManifold
import Canon.Manifold3.TorusDecomposition.Proofs.ProductLeftOut

/-!
# Pieces of a family and of a part of it

A collar of a family of tori restricts to a part of it.  A piece of the cut along the whole
family beside none of the tori left out is a piece of the cut along the part, and a torus left
out that meets a piece of the part is an inner torus of it, with its band.

## Main results

* `NormalSurfaces.TorusUniqueness.piece_eq_of_forall`: a piece that stays.
* `NormalSurfaces.TorusUniqueness.isInnerTorus_preimage_piece`: a torus left out as an inner
  torus.
-/

open Set Function Topology Manifold3
open scoped Manifold ContDiff

namespace NormalSurfaces.TorusUniqueness

open TorusFamily

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {𝒰 𝒮 : Set (Set M)} (hfin : 𝒰.Finite)
  (hd : 𝒰.PairwiseDisjoint id) (hinc : ∀ F ∈ 𝒰, IsIncompressibleTorus (𝓡∂ 3) F)
  {c : ↥(⋃₀ 𝒰) × ℝ → M} (hc : IsOpenEmbedding c) (hsub : 𝒮 ⊆ 𝒰)

include hfin hd hinc hc in
/-- **A piece that stays**: a piece of the cut along a family with no end on a torus left out is
the piece of the cut along the part at the same point. -/
theorem piece_eq_of_forall {y : M} (hy : y ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ)
    (hno : ∀ (x : ↥(⋃₀ 𝒰)) (t : ℝ), (t = 1 ∨ t = -1) → (x : M) ∉ ⋃₀ 𝒮 →
      c (x, t) ∉ connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y) :
    connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y =
      connectedComponentIn ((fun p : ↥(⋃₀ 𝒮) × ℝ => c (inclusion (sUnion_mono hsub) p.1, p.2)) ''
        {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y := by
  set Z := (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ
  set Z' := ((fun p : ↥(⋃₀ 𝒮) × ℝ => c (inclusion (sUnion_mono hsub) p.1, p.2)) ''
    {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ
  have hS : IsCompact (⋃₀ 𝒰) :=
    hfin.isCompact_sUnion fun F hF => TorusFamily.isCompact (hinc F hF)
  have hZ : Z ⊆ Z' := fun z hz ⟨p, hp, e⟩ => hz ⟨_, hp, e⟩
  set B := c '' ((Prod.fst ⁻¹' ((↑) ⁻¹' ⋃₀ 𝒮)ᶜ) ∩ {p | p.2 ∈ Icc (-1 : ℝ) 1})
  have hB : IsClosed B := isClosed_image_of_subset_band hc (isClosed_band hS hc)
    (((isOpen_preimage_sUnion_subfamily hfin hd (fun F hF => TorusFamily.isCompact (hinc F hF))
      hsub).isClosed_compl.preimage continuous_fst).inter
      (isClosed_Icc.preimage continuous_snd)) inter_subset_right
  obtain ⟨O, hO, hOeq⟩ := exists_isOpen_inter_cut hS hc hy
  have hPB : ∀ z ∈ connectedComponentIn Z y, z ∉ B := by
    rintro z hz ⟨p, ⟨hp, hp2⟩, rfl⟩
    refine hno p.1 p.2 ?_ hp hz
    have hn : p.2 ∉ Ioo (-1 : ℝ) 1 := fun h => connectedComponentIn_subset _ _ hz ⟨p, h, rfl⟩
    by_contra hne
    rw [not_or] at hne
    exact hn ⟨hp2.1.lt_of_ne fun e => hne.2 e.symm, hp2.2.lt_of_ne hne.1⟩
  have hkey : ∀ z ∈ Z', z ∈ O → z ∉ B → z ∈ connectedComponentIn Z y := fun z hz hzO hzB => by
    refine hOeq.le ⟨hzO, ?_⟩
    rintro ⟨p, hp, rfl⟩
    by_cases hpS : (p.1 : M) ∈ ⋃₀ 𝒮
    · exact hz ⟨(⟨p.1, hpS⟩, p.2), hp, rfl⟩
    · exact hzB ⟨p, ⟨hpS, Ioo_subset_Icc_self hp⟩, rfl⟩
  have hPc : IsClosed (connectedComponentIn Z y) := isClosed_of_closure_subset <|
    isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hy))
      ((isClosed_compl_band hc).closure_subset_iff.2 (connectedComponentIn_subset _ _))
  refine Subset.antisymm (connectedComponentIn_mono y hZ) fun z hz => by_contra fun hzP => ?_
  obtain ⟨w, hw, ⟨hwO, hwB⟩, hwP⟩ := isPreconnected_connectedComponentIn (O ∩ Bᶜ)
    (connectedComponentIn Z y)ᶜ (hO.inter hB.isOpen_compl) hPc.isOpen_compl
    (fun w _ => (em (w ∈ connectedComponentIn Z y)).imp
      (fun hw' => ⟨(hOeq.ge hw').1, hPB w hw'⟩) id)
    ⟨y, mem_connectedComponentIn (hZ hy), (hOeq.ge (mem_connectedComponentIn hy)).1,
      hPB y (mem_connectedComponentIn hy)⟩ ⟨z, hz, hzP⟩
  exact hwP (hkey w (connectedComponentIn_subset _ _ hw) hwO hwB)

variable (h0 : ∀ x, c (x, 0) = x) (hint : range c ⊆ (𝓡∂ 3).interior M)

include hfin hd hinc hc h0 hint in
/-- **A torus left out**: one that meets a piece of the cut along the part is an inner torus of
that piece, which contains its whole band. -/
theorem isInnerTorus_preimage_piece {F : Set M} (hF : F ∈ 𝒰) (hF' : F ∉ 𝒮) {y : M}
    (hFy : (F ∩ connectedComponentIn
      ((fun p : ↥(⋃₀ 𝒮) × ℝ => c (inclusion (sUnion_mono hsub) p.1, p.2)) ''
        {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y).Nonempty) :
    c '' {p | (p.1 : M) ∈ F} ⊆ connectedComponentIn
        ((fun p : ↥(⋃₀ 𝒮) × ℝ => c (inclusion (sUnion_mono hsub) p.1, p.2)) ''
          {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y ∧
      IsInnerTorus (Subtype.val ⁻¹' F : Set ↥(connectedComponentIn
        ((fun p : ↥(⋃₀ 𝒮) × ℝ => c (inclusion (sUnion_mono hsub) p.1, p.2)) ''
          {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y)) := by
  obtain ⟨φ⟩ := nonempty_homeomorph (hinc F hF)
  obtain ⟨j, hj, hjq, hjr⟩ := exists_isOpenEmbedding_torus hfin hd hinc hF
    (continuous_subtype_val.comp φ.continuous) (Subtype.val_injective.comp φ.injective)
    (by rw [range_comp, φ.surjective.range_eq, image_univ, Subtype.range_coe])
  set c' := fun p : ↥(⋃₀ 𝒮) × ℝ => c (inclusion (sUnion_mono hsub) p.1, p.2)
  set P := connectedComponentIn (c' '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y
  have hFS : ∀ x ∈ F, x ∉ ⋃₀ 𝒮 := fun x hx ⟨R, hR, hxR⟩ =>
    disjoint_left.1 (hd hF (hsub hR) fun e => hF' (e ▸ hR)) hx hxR
  have hoff : ∀ (p : ↥(⋃₀ 𝒰) × ℝ), (p.1 : M) ∈ F → c p ∉ range c' := by
    rintro p hp ⟨q, hq⟩
    exact hFS _ hp ((congrArg (fun r : ↥(⋃₀ 𝒰) × ℝ => (r.1 : M)) (hc.injective hq)) ▸ q.1.2)
  have : PreconnectedSpace Circle :=
    (Circle.exp_surjective.connectedSpace Circle.exp.continuous).toPreconnectedSpace
  let d : (Circle × Circle) × ℝ → M := fun p => c (j p.1, p.2)
  have hdo : IsOpenEmbedding d := hc.comp (hj.prodMap .id)
  have hband : c '' {p | (p.1 : M) ∈ F} = range d := by
    refine Subset.antisymm ?_ (range_subset_iff.2 fun p =>
      ⟨_, (hjr.le (mem_range_self p.1) : (j p.1 : M) ∈ F), rfl⟩)
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨k, hk⟩ := hjr.ge (show p.1 ∈ Subtype.val ⁻¹' F from hp)
    exact ⟨(k, p.2), congrArg c (Prod.ext hk rfl)⟩
  have hdF : range (fun k => d (k, 0)) = F := by
    simp only [d, h0, hjq]
    exact (φ.surjective.range_comp Subtype.val).trans Subtype.range_coe
  have hin : range d ⊆ P := by
    obtain ⟨x, hxF, hxP⟩ := hFy
    obtain ⟨k, hk⟩ := hdF.ge hxF
    have hxd : x ∈ range d := ⟨_, hk⟩
    refine ((isPreconnected_range hdo.continuous).subset_connectedComponentIn hxd ?_).trans
      (connectedComponentIn_eq hxP).ge
    exact fun z hz ⟨q, _, hq⟩ => by
      obtain ⟨p, rfl⟩ := hz
      exact hoff _ (hjr.le (mem_range_self p.1)) ⟨q, hq⟩
  refine ⟨hband ▸ hin, ⟨fun p => ⟨d p, hin (mem_range_self p)⟩, ?_, ?_, ?_⟩, ?_⟩
  · refine ⟨.of_comp (hdo.continuous.subtype_mk _) continuous_subtype_val hdo.isEmbedding, ?_⟩
    rw [show range (fun p => (⟨d p, hin (mem_range_self p)⟩ : P)) = Subtype.val ⁻¹' range d from
      Subset.antisymm (range_subset_iff.2 fun p => ⟨p, rfl⟩) fun q ⟨p, hp⟩ => ⟨p, Subtype.ext hp⟩]
    exact hdo.isOpen_range.preimage continuous_subtype_val
  · refine range_subset_iff.2 fun p => not_not.1 fun hp => ?_
    have hS' : IsCompact (⋃₀ 𝒮) :=
      (hfin.subset hsub).isCompact_sUnion fun R hR => TorusFamily.isCompact (hinc R (hsub hR))
    have hc' : IsOpenEmbedding c' := isOpenEmbedding_collar_restrict hc (sUnion_mono hsub)
      (isOpen_preimage_sUnion_subfamily hfin hd (fun R hR => TorusFamily.isCompact (hinc R hR))
        hsub)
    obtain ⟨x, -, hxP⟩ := hFy
    rcases (manifoldBoundary_piece hS' hc'
        (connectedComponentIn_nonempty_iff.1 ⟨x, hxP⟩)).le hp with h | h
    · exact hoff _ (hjr.le (mem_range_self p.1)) (image_subset_range _ _ h)
    · exact ModelWithCorners.disjoint_interior_boundary.le_bot
        ⟨hint (mem_range_self _), h⟩
  · refine Subset.antisymm (range_subset_iff.2 fun k => hdF.le ⟨k, rfl⟩) fun q hq => ?_
    obtain ⟨k, hk⟩ := hdF.ge hq
    exact ⟨k, Subtype.ext hk⟩
  · refine Canon.IsPi1Injective.of_image IsEmbedding.subtypeVal ?_
    rw [Subtype.image_preimage_coe, inter_eq_right.2 ?_]
    · exact TorusFamily.isPi1Injective (hinc F hF)
    · rw [← hdF]
      exact range_subset_iff.2 fun k => hin (mem_range_self _)

end NormalSurfaces.TorusUniqueness
