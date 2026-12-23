/-
A small open piece of a factor of a 3-manifold with the line is planar.
-/
import Canon.Lemmas.PlanarSpace.Proofs.ComplementJoined
import Canon.Lemmas.PlanarSpace.Proofs.LineFactorArcs
import Canon.Lemmas.PlanarSpace.Proofs.LineFactorShift

/-!
# Factors of 3-space are planar

Let `O × ℝ` be open in `ℝ³`, and let `Z` be a path connected open subset of `O` that can be
contracted in `O`.  Then `Z` is planar.  For a closed set `K` of `Z` the cylinder `K × ℝ` separates
`Z × ℝ` in the same way as `K` separates `Z`, and the local homology at the cylinder is that at
`K × 0`, one degree higher; the latter is known in `ℝ³` for points, arcs and Jordan curves.

## Main results

* `Jordan.isPlanar_of_isOpenEmbedding`
-/

open Set Topology LocalHomologyPairs LocalHomologyTransport
open Published2.Links.InvarianceOfDomain (fromSpace)

namespace Jordan

section Components

variable {X : Type*} [TopologicalSpace X]

/-- In a locally path connected space the components of an open set are its path components. -/
theorem connectedComponentIn_eq_pathComponentIn [LocallyPathConnectedSpace X] {F : Set X}
    (hF : IsOpen F) (x : X) : connectedComponentIn F x = pathComponentIn F x := by
  by_cases hx : x ∈ F
  · refine Subset.antisymm (fun y hy => ?_)
      ((isPathConnected_pathComponentIn hx).isConnected.isPreconnected.subset_connectedComponentIn
        (mem_pathComponentIn_self hx) pathComponentIn_subset)
    exact ((hF.connectedComponentIn.isConnected_iff_isPathConnected.1
      (isConnected_connectedComponentIn_iff.2 hx)).joinedIn x (mem_connectedComponentIn hx) y
        hy).mono (connectedComponentIn_subset F x)
  · rw [connectedComponentIn_eq_empty hx]
    exact (eq_empty_of_forall_notMem fun y hy => hx hy.source_mem).symm

/-- Paths in `F` give paths in the cylinder over `F`. -/
theorem joinedIn_preimage_fst {F : Set X} {a b : X} (h : JoinedIn F a b) (s t : ℝ) :
    JoinedIn (Prod.fst ⁻¹' F) (a, s) (b, t) := by
  rw [← prod_univ]
  exact h.prod (joinedIn_univ.2 (PathConnectedSpace.joined s t))

end Components

/-- Points and arcs do not separate connected open subsets of a factor. -/
theorem isPreconnected_sdiff_of_isPointOrArc {Z : Type} [TopologicalSpace Z] [T2Space Z]
    [LocallyPathConnectedSpace Z] {φ : Z × ℝ → EuclideanSpace ℝ (Fin 3)} (hφ : IsOpenEmbedding φ)
    {U A : Set Z} (hU : IsOpen U) (hc : IsPreconnected U) (hA : IsPointOrArc A) (hAU : A ⊆ U) :
    IsPreconnected (U \ A) := by
  set V : Set (Z × ℝ) := Prod.fst ⁻¹' U
  have hV : IsOpen V := hU.preimage continuous_fst
  have := hV.locallyPathConnectedSpace
  have : PathConnectedSpace V := by
    rw [← isPathConnected_iff_pathConnectedSpace, show V = U ×ˢ univ from prod_univ.symm]
    exact (hU.isConnected_iff_isPathConnected.1 ⟨hA.nonempty.mono hAU, hc⟩).prod
      isPathConnected_univ
  have hA' : IsClosed (Prod.fst ⁻¹' A : Set (Z × ℝ)) :=
    hA.isCompact.isClosed.preimage continuous_fst
  have := subsingleton_LH_of_isPointOrArc hφ hA (k := 2) (by norm_num)
  have := (shiftEquiv ℤ hA.isCompact.isClosed 1).symm.injective.subsingleton
  have h := (openEquivOfClosed ℤ hV hA' (preimage_mono hAU) 1).injective.subsingleton
  refine isPreconnected_of_forall_pair fun x hx y hy => ⟨pathComponentIn (U \ A) x,
    pathComponentIn_subset, mem_pathComponentIn_self hx, ?_,
    (isPathConnected_pathComponentIn hx).isConnected.isPreconnected⟩
  exact ((joinedIn_compl (hA'.preimage continuous_subtype_val) h (a := ⟨(x, 0), hx.1⟩)
    (b := ⟨(y, 0), hy.1⟩) hx.2 hy.2).map (continuous_fst.comp continuous_subtype_val)).mono
      (image_subset_iff.2 fun z hz => ⟨z.2, hz⟩)

/-- **Factors of 3-space are planar**: if `O × ℝ` is open in `ℝ³`, then every path connected open
subset of `O` that can be contracted in `O` is planar. -/
theorem isPlanar_of_isOpenEmbedding {O : Type} [TopologicalSpace O]
    {ψ : O × ℝ → EuclideanSpace ℝ (Fin 3)} (hψ : IsOpenEmbedding ψ) {Z : Set O} (hZ : IsOpen Z)
    (hc : IsPathConnected Z)
    (hnull : (⟨Subtype.val, continuous_subtype_val⟩ : C(Z, O)).Nullhomotopic) :
    IsPlanar Z := by
  have : T2Space O := (hψ.isEmbedding.comp (isEmbedding_prodMkLeft 0)).t2Space
  let j : C(Z × ℝ, O × ℝ) := (valMap Z).prodMap (ContinuousMap.id ℝ)
  have hj : IsOpenEmbedding j := hZ.isOpenEmbedding_subtypeVal.prodMap .id
  have hφ : IsOpenEmbedding (ψ ∘ j) := hψ.comp hj
  have : LocallyPathConnectedSpace Z := by
    have := hφ.locallyPathConnectedSpace
    exact (isOpenMap_fst.isQuotientMap continuous_fst
      Prod.fst_surjective).locallyPathConnectedSpace (X := Z × ℝ)
  have : PathConnectedSpace Z := isPathConnected_iff_pathConnectedSpace.1 hc
  have hjn : j.Nullhomotopic := by
    obtain ⟨p, hp⟩ := hnull
    obtain ⟨s, hs⟩ := id_nullhomotopic ℝ
    exact ⟨(p, s), hp.prodMap hs⟩
  have hf : ∀ {K : Set Z}, IsCompact K → ∀ t,
      (fromSpace ℤ (Prod.fst ⁻¹' K : Set (Z × ℝ)) 1).hom t = 0 := by
    intro K hK t
    refine fromSpace_eq_zero ℤ hj hjn (L := Prod.fst ⁻¹' (Subtype.val '' K)) ?_
      (congrArg (preimage Prod.fst) (preimage_image_eq K Subtype.val_injective)) one_ne_zero t
    rw [((hK.image continuous_subtype_val).isClosed.preimage continuous_fst).closure_eq]
    rintro ⟨_, t⟩ ⟨z, -, rfl⟩
    exact ⟨(z, t), rfl⟩
  refine ⟨isPreconnected_sdiff_of_isPointOrArc hφ, ?_, ?_⟩
  · intro K₁ K₂ h₁ h₂ h a b hab₁ hab₂
    rw [connectedComponentIn_eq_pathComponentIn h₁.isClosed.isOpen_compl] at hab₁
    rw [connectedComponentIn_eq_pathComponentIn h₂.isClosed.isOpen_compl] at hab₂
    rw [connectedComponentIn_eq_pathComponentIn (h₁.union h₂).isClosed.isOpen_compl]
    exact ((joinedIn_compl_union (h₁.isClosed.preimage continuous_fst)
      (h₂.isClosed.preimage continuous_fst) rfl (preimage_mono inter_subset_left) (hf h₁) (hf h₂)
      (surjective_restrict_shift ℤ h.isCompact.isClosed h₁.isClosed inter_subset_left 2
        (surjective_restrict_of_isPointOrArc hφ h h₁ inter_subset_left 3))
      (joinedIn_preimage_fst hab₁ 0 0) (joinedIn_preimage_fst hab₂ 0 0)).map continuous_fst).mono
        (image_subset_iff.2 subset_rfl)
  · intro J hJ hJc
    have hJ' : IsCompact J := by
      obtain ⟨γ, hγ, -, rfl⟩ := hJ
      exact isCompact_range hγ
    obtain ⟨c, hc⟩ := exists_LH_ne_zero_of_isJordanCurve hφ hJ
    obtain ⟨t, ht⟩ := surjective_fromSpace (N := Prod.fst ⁻¹' J) (fun x hx y hy =>
      joinedIn_preimage_fst (F := Jᶜ) (by
        have := hJc.subset_connectedComponentIn hx subset_rfl hy
        rwa [connectedComponentIn_eq_pathComponentIn hJ'.isClosed.isOpen_compl] at this) x.2 y.2)
      (shiftEquiv ℤ hJ'.isClosed 1 c)
    exact hc ((shiftEquiv ℤ hJ'.isClosed 1).map_eq_zero_iff.1 (ht.symm.trans (hf hJ' t)))

end Jordan
