/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Skein.IteratedSplitting
import Canon.Lemmas.QuantumTrace.StatedTraceExists

/-!
# The chain of splitting maps is the triangular decomposition

A homomorphism obtained by performing splitting maps successively, one for each glued pair of
edges of a smooth triangulation (`Skein.IsIteratedSplitting`), is the triangular decomposition
given by the state sum over the lifts to the faces (`Skein.IsTriangularDecomposition`), and
conversely.  So it exists for every smooth triangulation and does not depend on the order in
which the pairs of edges are glued.

## Main statements

* `Skein.IsIteratedSplitting.isTriangularDecomposition`: a chain of splitting maps is the
  triangular decomposition.
* `Surface.IdealTriangulation.SelfGluing.exists_algHom_finsum_lifts`,
  `Surface.IdealTriangulation.SelfGluing.algHom_eq_of_finsum_lifts`: the splitting map of a
  gluing of two boundary edges exists and is unique.
* `Skein.exists_isIteratedSplitting_of_injective`, `Skein.IsIteratedSplitting.exists_glue`: the
  two rules produce homomorphisms.
* `Skein.exists_isIteratedSplitting`: every smooth triangulation has a chain of splitting maps.
* `Skein.isIteratedSplitting_iff_isTriangularDecomposition`: the two notions agree.
* `Skein.IsIteratedSplitting.eq`: the chain of splitting maps does not depend on the order.
* `Skein.IsIteratedSplitting.reindex_apply`: the chain of a glued surface is the chain of the
  surface before the gluing after the splitting map, for every gluing of two boundary edges.
-/

open scoped Manifold ContDiff TensorProduct
open Set Function

universe u v t w

noncomputable section

namespace Skein

open Surface Surface.IdealTriangulation

variable {D : Type u} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {o' : Manifold.Orientation (𝓡∂ 2) D}
  {τ : IdealTriangulation D Unit (Fin 3)} {R : Type w} [CommRing R] {r : Rˣ}
  {S₁ S : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₁ : Manifold.Orientation (𝓡∂ 2) S₁}
  {o : Manifold.Orientation (𝓡∂ 2) S} {F₁ F : Type v} {E₁ E : Type t}
  {lam₁ : IdealTriangulation S₁ F₁ E₁} {lam : IdealTriangulation S F E}
  {ρ₁ : StatedSkein o₁ R r →ₐ[R] ⨂[R] _ : F₁, StatedSkein o' R r}
  {ρ ρ' : StatedSkein o R r →ₐ[R] ⨂[R] _ : F, StatedSkein o' R r}
  {θ θ' : StatedSkein o R r →ₐ[R] StatedSkein o₁ R r} {χ : F → D → S}

/-- **A chain of splitting maps is the triangular decomposition.**  A homomorphism obtained by
performing splitting maps successively sends the class of every stated tangle that is vertically
transverse to all the glued edges at once to the sum, over its lifts to the faces, of the tensor
product of the classes of the pieces. -/
theorem IsIteratedSplitting.isTriangularDecomposition (h : IsIteratedSplitting τ lam ρ) :
    IsTriangularDecomposition lam τ ρ := by
  induction h with
  | disjoint lam ρ χ hlam hτ hside hχ hρ =>
    refine ⟨hlam, hτ, χ, hχ, ⟨hχ.isQuotientMap, fun _ _ _ _ hxy => hχ.eq_or_mem_boundary hxy⟩,
      fun K _ => ?_⟩
    obtain ⟨c, hc⟩ := exists_forall_faceMap_eq_of_injective lam τ hside
    have h := fun f => hχ.isSummand_of_injective hlam hτ hside hc f
    have hdisj : ∀ f g, f ≠ g → Disjoint (range (χ f)) (range (χ g)) := fun f g hfg =>
      hχ.disjoint_range_of_injective hside hfg
    have e := IsTriangularDecomposition.lifts_eq_singleton_boundaryPart h hdisj K
    rw [e, finsum_mem_singleton]
    exact hρ K _ (e ▸ mem_singleton _)
  | glue lam₁ lam G θ ρ₁ ρ hlam hG hG' hθ hρ₁ hρ ih =>
    obtain ⟨-, hτ, χ₁, hχ₁, -, hsum₁⟩ := ih
    obtain ⟨χ, hχ⟩ := exists_isFaceMapFamily lam τ
    refine ⟨hlam, hτ, χ, hχ, ⟨hχ.isQuotientMap, fun _ _ _ _ hxy => hχ.eq_or_mem_boundary hxy⟩,
      fun K hK => ?_⟩
    have hK' := (StatedTangle.isJointlyVerticallyTransverse_congr hχ.range_cut).1 hK
    have key := G.map_cut_mk hχ₁ hχ hG hG'.injective_mfderiv (ρ₁ := ρ₁.toLinearMap)
      (θ := θ.toLinearMap)
      (fun L hL => hsum₁ L ((StatedTangle.isJointlyVerticallyTransverse_congr hχ₁.range_cut).2 hL))
      ((hθ K (hK'.isVerticallyTransverse ⟨G.edgeMap G.edge₁, G.not_isBoundaryEdge_glued⟩)).trans
        (G.finsum_lifts_eq K _)) hK'
    exact (G.faceTensorEquiv R _).injective ((hρ _).trans key)

/-- The triangulation of a chain of splitting maps is smooth. -/
theorem IsIteratedSplitting.isSmooth (h : IsIteratedSplitting τ lam ρ) : lam.IsSmooth (𝓡∂ 2) o :=
  h.isTriangularDecomposition.1

/-- The triangle on which the faces of a chain of splitting maps are read is smooth. -/
theorem IsIteratedSplitting.isSmooth_triangle (h : IsIteratedSplitting τ lam ρ) :
    τ.IsSmooth (𝓡∂ 2) o' :=
  h.isTriangularDecomposition.2.1

/-- **The chain of splitting maps does not depend on the order of the gluings.**  Two
homomorphisms obtained by performing splitting maps successively for the same triangulation,
read on the same triangle, are equal. -/
theorem IsIteratedSplitting.eq (h : IsIteratedSplitting τ lam ρ)
    (h' : IsIteratedSplitting τ lam ρ') : ρ = ρ' :=
  h.isTriangularDecomposition.eq h'.isTriangularDecomposition

/-- Every class of stated tangles of a smoothly triangulated surface has a representative that
is vertically transverse to all the interior edges at once. -/
theorem exists_isJointlyVerticallyTransverse_mk_eq (h : lam.IsSmooth (𝓡∂ 2) o)
    (K : StatedSurfaceTangle (𝓡∂ 2) S) :
    ∃ K' : StatedSurfaceTangle (𝓡∂ 2) S,
      (K'.IsJointlyVerticallyTransverse
        fun e : {e : E // ¬ lam.IsBoundaryEdge e} => lam.edgeSet e.1) ∧
      StatedSkein.mk o R r K' = StatedSkein.mk o R r K := by
  obtain ⟨K', hKK', hK'⟩ :=
    StatedTangle.exists_isotopicB_isJointlyVerticallyTransverse_interiorEdges h K
  exact ⟨K', hK', (StatedSkein.mk_eq_of_isotopic hKK').symm⟩

/-- **The splitting map of a gluing of two boundary edges exists.**  For a self-gluing of
triangulated surfaces onto a smoothly triangulated surface, by a smooth map that preserves the
orientations, there is a homomorphism of the stated skein algebras which sends the class of
every stated tangle that is vertically transverse to the glued edge to the sum of the classes of
its lifts. -/
theorem _root_.Surface.IdealTriangulation.SelfGluing.exists_algHom_finsum_lifts
    (G : SelfGluing lam₁ lam) (h : lam.IsSmooth (𝓡∂ 2) o)
    (hG : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map) (hG' : o₁.Preserves o G.map) :
    ∃ θ : StatedSkein o R r →ₐ[R] StatedSkein o₁ R r,
      ∀ K : StatedSurfaceTangle (𝓡∂ 2) S,
        K.IsVerticallyTransverse (lam.edgeSet (G.edgeMap G.edge₁)) →
        θ (StatedSkein.mk o R r K) =
          ∑ᶠ T₁ ∈ IsSplittingHom.lifts G.map K, StatedSkein.mk o₁ R r T₁ := by
  have := lam.t2Space
  have := lam.secondCountableTopology
  have := lam₁.t2Space
  obtain ⟨θ₀, hθ₀, -⟩ :=
    (G.isWallCut h hG hG').existsUnique_linearMap_finsum_lifts (R := R) (r := r)
  have hw : ∀ K : StatedSurfaceTangle (𝓡∂ 2) S,
      K.IsVerticallyTransverse (lam.edgeSet (G.edgeMap G.edge₁)) →
      θ₀ (StatedSkein.mk o R r K) =
        ∑ᶠ T₁ ∈ IsSplittingHom.lifts G.map K, StatedSkein.mk o₁ R r T₁ := fun K hK =>
    hθ₀ K ((StatedTangle.isWallTransverse_iff
      (lam.isConnected_edgeSet _).isPreconnected K).2 hK)
  obtain ⟨θ, hθ⟩ := StatedSkein.exists_algHom_of_stack θ₀
    (fun K => K.IsVerticallyTransverse (lam.edgeSet (G.edgeMap G.edge₁)))
    (fun K => ∑ᶠ T₁ ∈ IsSplittingHom.lifts G.map K, StatedSkein.mk o₁ R r T₁)
    (fun K => by
      obtain ⟨K', hK', e⟩ := exists_isJointlyVerticallyTransverse_mk_eq (R := R) (r := r) h K
      exact ⟨K', hK'.isVerticallyTransverse ⟨G.edgeMap G.edge₁, G.not_isBoundaryEdge_glued⟩,
        e⟩) hw
    (StatedTangle.isVerticallyTransverse_empty _) (fun _ _ hK hK' => hK.stack hK')
    (IsSplittingHom.finsum_lifts_empty G.map)
    (fun K K' _ _ => IsSplittingHom.finsum_lifts_stack G.map K K')
  exact ⟨θ, fun K hK => (hθ _).trans (hw K hK)⟩

/-- **The splitting map of a gluing of two boundary edges is unique.**  Two homomorphisms of the
stated skein algebras which send the class of every stated tangle that is vertically transverse
to the glued edge of a self-gluing to the sum of the classes of its lifts are equal. -/
theorem _root_.Surface.IdealTriangulation.SelfGluing.algHom_eq_of_finsum_lifts
    (G : SelfGluing lam₁ lam) (h : lam.IsSmooth (𝓡∂ 2) o)
    (hθ : ∀ K : StatedSurfaceTangle (𝓡∂ 2) S,
      K.IsVerticallyTransverse (lam.edgeSet (G.edgeMap G.edge₁)) →
      θ (StatedSkein.mk o R r K) =
        ∑ᶠ T₁ ∈ IsSplittingHom.lifts G.map K, StatedSkein.mk o₁ R r T₁)
    (hθ' : ∀ K : StatedSurfaceTangle (𝓡∂ 2) S,
      K.IsVerticallyTransverse (lam.edgeSet (G.edgeMap G.edge₁)) →
      θ' (StatedSkein.mk o R r K) =
        ∑ᶠ T₁ ∈ IsSplittingHom.lifts G.map K, StatedSkein.mk o₁ R r T₁) : θ = θ' := by
  refine StatedSkein.algHom_ext o R r fun K => ?_
  obtain ⟨K', hK', e⟩ := exists_isJointlyVerticallyTransverse_mk_eq (R := R) (r := r) h K
  have hK'' := hK'.isVerticallyTransverse ⟨G.edgeMap G.edge₁, G.not_isBoundaryEdge_glued⟩
  rw [← e, hθ K' hK'', hθ' K' hK'']

/-- **The first rule produces a homomorphism.**  For a smooth ideal triangulation in which no
two sides of faces carry the same edge, read on a smooth triangle through the characteristic
maps `χ f` of its faces, some homomorphism sends the class of every stated tangle to the tensor
product of the classes of its parts in the faces; it is a chain of splitting maps, with no
splitting map at all. -/
theorem exists_isIteratedSplitting_of_injective (hτ : τ.IsSmooth (𝓡∂ 2) o')
    (h : lam.IsSmooth (𝓡∂ 2) o) (hinj : Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (hχ : lam.IsFaceMapFamily τ χ) :
    ∃ ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : F, StatedSkein o' R r,
      IsIteratedSplitting τ lam ρ ∧
      ∀ (K : StatedSurfaceTangle (𝓡∂ 2) S) (T₀ : F → StatedSurfaceTangle (𝓡∂ 2) D),
        T₀ ∈ IsTriangularDecomposition.lifts χ K →
        ρ (StatedSkein.mk o R r K) =
          PiTensorProduct.tprod R fun f => StatedSkein.mk o' R r (T₀ f) := by
  have := lam.finite_faces
  obtain ⟨ρ₀, hρ₀⟩ := exists_linearMap_faceCut_of_injective h hτ hinj hχ R r
  obtain ⟨ρ, hρ⟩ := StatedSkein.exists_algHom_of_stack ρ₀ (fun _ => True)
    (fun K => ∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts χ K,
      PiTensorProduct.tprod R fun f => StatedSkein.mk o' R r (T₀ f))
    (fun K => ⟨K, trivial, rfl⟩) (fun K _ => hρ₀ K) trivial (fun _ _ _ _ => trivial)
    (IsTriangularDecomposition.finsum_lifts_empty χ)
    (fun K K' _ _ => IsTriangularDecomposition.finsum_lifts_stack χ K K')
  have key : ∀ (K : StatedSurfaceTangle (𝓡∂ 2) S) (T₀ : F → StatedSurfaceTangle (𝓡∂ 2) D),
      T₀ ∈ IsTriangularDecomposition.lifts χ K →
      ρ (StatedSkein.mk o R r K) =
        PiTensorProduct.tprod R fun f => StatedSkein.mk o' R r (T₀ f) := fun K T₀ hT₀ => by
    obtain ⟨c, hc⟩ := exists_forall_faceMap_eq_of_injective lam τ hinj
    have hs := fun f => hχ.isSummand_of_injective h hτ hinj hc f
    have hdisj : ∀ f g, f ≠ g → Disjoint (range (χ f)) (range (χ g)) := fun f g hfg =>
      hχ.disjoint_range_of_injective hinj hfg
    have e := IsTriangularDecomposition.lifts_eq_singleton_boundaryPart hs hdisj K
    rw [e] at hT₀
    rw [hρ, hρ₀, e, finsum_mem_singleton, hT₀]
  exact ⟨ρ, .disjoint lam ρ χ h hτ hinj hχ key, key⟩

/-- **The second rule produces a homomorphism.**  Let `(S, lam)` be obtained from `(S₁, lam₁)`
by a self-gluing onto a smooth triangulation, by a smooth map that preserves the orientations,
let `θ` be the splitting map of the gluing and `ρ₁` a chain of splitting maps for `lam₁`.  Then
`ρ₁ ∘ θ`, read through the identification of the faces, is a homomorphism, a chain of splitting
maps for `lam`. -/
theorem IsIteratedSplitting.exists_glue (hρ₁ : IsIteratedSplitting τ lam₁ ρ₁)
    (G : SelfGluing lam₁ lam) (h : lam.IsSmooth (𝓡∂ 2) o)
    (hG : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map) (hG' : o₁.Preserves o G.map)
    (hθ : ∀ K : StatedSurfaceTangle (𝓡∂ 2) S,
      K.IsVerticallyTransverse (lam.edgeSet (G.edgeMap G.edge₁)) →
      θ (StatedSkein.mk o R r K) =
        ∑ᶠ T₁ ∈ IsSplittingHom.lifts G.map K, StatedSkein.mk o₁ R r T₁) :
    ∃ ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : F, StatedSkein o' R r,
      IsIteratedSplitting τ lam ρ ∧
      ∀ x, PiTensorProduct.reindex R (fun _ : F => StatedSkein o' R r)
        (Equiv.ofBijective G.faceMap G.faceMap_bijective).symm (ρ x) = ρ₁ (θ x) := by
  have := lam.finite_faces
  obtain ⟨-, -, χ₁, hχ₁, -, hsum₁⟩ := hρ₁.isTriangularDecomposition
  obtain ⟨χ, hχ⟩ := exists_isFaceMapFamily lam τ
  obtain ⟨ρ, hρ⟩ := IsTriangularDecomposition.exists_algHom_of_linearMap χ _
    ((G.faceTensorEquiv R (StatedSkein o' R r)).symm.toLinearMap ∘ₗ ρ₁.toLinearMap ∘ₗ
      θ.toLinearMap) (exists_isJointlyVerticallyTransverse_mk_eq h) fun K hK => by
    have key := G.map_cut_mk hχ₁ hχ hG hG'.injective_mfderiv (ρ₁ := ρ₁.toLinearMap)
      (θ := θ.toLinearMap)
      (fun L hL =>
        hsum₁ L ((StatedTangle.isJointlyVerticallyTransverse_congr hχ₁.range_cut).2 hL))
      ((hθ K (hK.isVerticallyTransverse
        ⟨G.edgeMap G.edge₁, G.not_isBoundaryEdge_glued⟩)).trans (G.finsum_lifts_eq K _)) hK
    change (G.faceTensorEquiv R (StatedSkein o' R r)).symm
      (ρ₁ (θ (StatedSkein.mk o R r K))) = _
    exact (LinearEquiv.symm_apply_eq _).2 key
  have hre : ∀ x, PiTensorProduct.reindex R (fun _ : F => StatedSkein o' R r)
      (Equiv.ofBijective G.faceMap G.faceMap_bijective).symm (ρ x) = ρ₁ (θ x) := fun x =>
    (congrArg _ (hρ x)).trans (LinearEquiv.apply_symm_apply _ _)
  exact ⟨ρ, .glue lam₁ lam G θ ρ₁ ρ h hG hG' hθ hρ₁ hre, hre⟩

variable (R r) in
/-- **Every smooth triangulation has a chain of splitting maps.**  For a smooth ideal
triangulation of an oriented surface, its faces being read on a smooth ideal triangle, some
homomorphism is obtained by performing splitting maps successively, one for each glued pair of
edges: cut the surface open along one glued edge after the other. -/
theorem exists_isIteratedSplitting (hτ : τ.IsSmooth (𝓡∂ 2) o') (h : lam.IsSmooth (𝓡∂ 2) o) :
    ∃ ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : F, StatedSkein o' R r,
      IsIteratedSplitting τ lam ρ := by
  have := lam.finite_faces
  have := Fintype.ofFinite F
  refine induction_selfGluing
    (P := fun S _ _ _ o F E _ lam _ =>
      ∃ ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : F, StatedSkein o' R r,
        IsIteratedSplitting τ lam ρ) ?_ ?_ S o F E lam h
  · intro S _ _ _ o F E _ lam h hinj
    obtain ⟨χ, hχ⟩ := exists_isFaceMapFamily lam τ
    obtain ⟨ρ, hρ, -⟩ := exists_isIteratedSplitting_of_injective (R := R) (r := r) hτ h hinj hχ
    exact ⟨ρ, hρ⟩
  · intro S₁ S _ _ _ _ _ _ o₁ o F₁ F E₁ E _ _ lam₁ lam h₁ h G hG hG' ⟨ρ₁, hρ₁⟩
    obtain ⟨θ, hθ⟩ := G.exists_algHom_finsum_lifts (R := R) (r := r) h hG hG'
    obtain ⟨ρ, hρ, -⟩ := hρ₁.exists_glue G h hG hG' hθ
    exact ⟨ρ, hρ⟩

/-- **The chain of splitting maps is the triangular decomposition, and conversely.**  A
homomorphism is obtained by performing splitting maps successively, one for each glued pair of
edges, if and only if it is the triangular decomposition given by the state sum over the lifts
to the faces. -/
theorem isIteratedSplitting_iff_isTriangularDecomposition :
    IsIteratedSplitting τ lam ρ ↔ IsTriangularDecomposition lam τ ρ := by
  refine ⟨fun h => h.isTriangularDecomposition, fun h => ?_⟩
  obtain ⟨ρ', hρ'⟩ := exists_isIteratedSplitting R r h.2.1 h.1
  rwa [h.eq hρ'.isTriangularDecomposition]

/-- **Existence and uniqueness of the chain of splitting maps.**  For a smooth ideal
triangulation of an oriented surface, read on a smooth ideal triangle, exactly one homomorphism
is obtained by performing splitting maps successively. -/
theorem existsUnique_isIteratedSplitting (hτ : τ.IsSmooth (𝓡∂ 2) o')
    (h : lam.IsSmooth (𝓡∂ 2) o) :
    ∃! ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : F, StatedSkein o' R r,
      IsIteratedSplitting τ lam ρ := by
  obtain ⟨ρ, hρ⟩ := exists_isIteratedSplitting R r hτ h
  exact ⟨ρ, hρ, fun _ hρ' => hρ'.eq hρ⟩

/-- **The first rule, for every chain.**  If no two sides of faces carry the same edge, a chain
of splitting maps sends the class of every stated tangle to the tensor product of the classes of
its parts in the faces. -/
theorem IsIteratedSplitting.apply_mk_of_injective (h : IsIteratedSplitting τ lam ρ)
    (hinj : Injective fun p : F × Fin 3 => lam.side p.1 p.2) (hχ : lam.IsFaceMapFamily τ χ)
    {K : StatedSurfaceTangle (𝓡∂ 2) S} {T₀ : F → StatedSurfaceTangle (𝓡∂ 2) D}
    (hT₀ : T₀ ∈ IsTriangularDecomposition.lifts χ K) :
    ρ (StatedSkein.mk o R r K) =
      PiTensorProduct.tprod R fun f => StatedSkein.mk o' R r (T₀ f) := by
  obtain ⟨ρ', hρ', key⟩ := exists_isIteratedSplitting_of_injective (R := R) (r := r)
    h.isSmooth_triangle h.isSmooth hinj hχ
  rw [h.eq hρ']
  exact key K T₀ hT₀

/-- **The second rule, for every gluing.**  Let `(S, lam)` be obtained from `(S₁, lam₁)` by a
self-gluing, by a smooth map that preserves the orientations, and let `θ` be the splitting map
of the gluing.  The chain of splitting maps of `lam` is the chain of splitting maps of `lam₁`
after `θ`, read through the identification of the faces: the chain may begin with the splitting
map of any glued pair of edges. -/
theorem IsIteratedSplitting.reindex_apply (h : IsIteratedSplitting τ lam ρ)
    (hρ₁ : IsIteratedSplitting τ lam₁ ρ₁) (G : SelfGluing lam₁ lam)
    (hG : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map) (hG' : o₁.Preserves o G.map)
    (hθ : ∀ K : StatedSurfaceTangle (𝓡∂ 2) S,
      K.IsVerticallyTransverse (lam.edgeSet (G.edgeMap G.edge₁)) →
      θ (StatedSkein.mk o R r K) =
        ∑ᶠ T₁ ∈ IsSplittingHom.lifts G.map K, StatedSkein.mk o₁ R r T₁)
    (x : StatedSkein o R r) :
    PiTensorProduct.reindex R (fun _ : F => StatedSkein o' R r)
      (Equiv.ofBijective G.faceMap G.faceMap_bijective).symm (ρ x) = ρ₁ (θ x) := by
  obtain ⟨ρ', hρ', key⟩ := hρ₁.exists_glue G h.isSmooth hG hG' hθ
  rw [h.eq hρ']
  exact key x

end Skein
