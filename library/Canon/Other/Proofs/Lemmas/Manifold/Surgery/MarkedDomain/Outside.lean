import Canon.Other.Proofs.Lemmas.Manifold.ClosedBordism
import Canon.Other.Proofs.Lemmas.Manifold.DomainComplement
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MarkedDomain
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Shrink
import Canon.Other.Proofs.Lemmas.TQFT.Surface.Piece

/-!
# What a mark leaves

Outside the interior of a positively placed collared domain of space, a closed manifold is a bordism
from the empty surface to the boundary of the domain, its collar being the outer half of the collar
of the domain, shrunk into the neighbourhood on which the placement is an embedding.

## Main results

* `Canon.Manifold.CollaredDomain.exists_isOutside`: a mark leaves a bordism.
-/

noncomputable section

open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Canon.Manifold.CollaredDomain

variable {S : ClosedOrientedManifold 2} (D : CollaredDomain 2 S.carrier)

/-- A thin collar of the boundary of the domain lies in a given neighbourhood of the domain. -/
theorem exists_collarMap_mem {V : Set (EuclideanSpace ℝ (Fin 3))} (hV : IsOpen V)
    (hD : D.carrier ⊆ V) : ∃ δ > 0, ∀ y, ∀ r ∈ Ioo (-δ) δ, D.collarMap (y, r) ∈ V := by
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma
    (isCompact_univ (X := S.carrier)) (isCompact_singleton (x := (0 : ℝ)))
    (hV.preimage D.isLocalDiffeomorph_collarMap.contMDiff.continuous)
    fun p hp => hD ((D.mem_carrier_iff p).2 (le_of_eq (mem_singleton_iff.1 hp.2).symm))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hv 0 (hv0 rfl)
  exact ⟨δ, hδ, fun y r hr => huv ⟨hu trivial, hball (mem_ball_zero_iff.2 (abs_lt.2 hr))⟩⟩

namespace IsPlacement

variable {D} {C : ClosedOrientedManifold 3} {f : EuclideanSpace ℝ (Fin 3) → C.carrier}

/-- A mark is closed. -/
theorem isClosed_image (hf : D.IsPlacement C f) : IsClosed (f '' D.carrier) := by
  obtain ⟨V, -, hDV, -, hV⟩ := hf
  exact (D.isCompact_carrier.image_of_continuousOn fun v hv =>
    (hV v (hDV hv)).1.contMDiffAt.continuousAt.continuousWithinAt).isClosed

/-- A placement maps open sets near the domain to open sets. -/
theorem isOpen_image_of_subset {V U : Set (EuclideanSpace ℝ (Fin 3))} (hV : IsOpen V)
    (hloc : ∀ v ∈ V, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f v) (hU : IsOpen U)
    (hUV : U ⊆ V) : IsOpen (f '' U) := by
  let V' : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨V, hV⟩
  have h : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ fun v : V' => f v := fun v =>
    (V'.isLocalDiffeomorph_val v).comp _ _ (hloc v v.2)
  convert h.isOpenMap _ (hU.preimage continuous_subtype_val) using 1
  ext q
  exact ⟨fun ⟨v, hv, e⟩ => ⟨⟨v, hUV hv⟩, hv, e⟩, fun ⟨v, hv, e⟩ => ⟨v, hv, e⟩⟩

/-- The interior of a mark is open. -/
theorem isOpen_image_inside (hf : D.IsPlacement C f) : IsOpen (f '' D.inside) := by
  obtain ⟨V, hV, hDV, -, hloc⟩ := hf
  exact isOpen_image_of_subset hV (fun v hv => (hloc v hv).1) D.isOpen_diff
    (sdiff_subset.trans hDV)

end IsPlacement

/-- Outside the interior of a positively placed domain a closed manifold is a bordism from the
empty surface to the boundary of the domain. -/
theorem exists_isOutside
    (hD : IsOrientationPreserving (S.orientation.prod ManifoldOrientation.real)
      (standardOrientation 3) D.collarMap)
    {C : ClosedOrientedManifold 3} {f : EuclideanSpace ℝ (Fin 3) → C.carrier}
    (hf : D.IsPlacement C f) :
    ∃ (x : Bordism (ClosedOrientedManifold.empty 2) S) (j : x.carrier → C.carrier),
      D.IsOutside x C f j := by
  obtain ⟨V, hV, hDV, hinj, hloc⟩ := id hf
  obtain ⟨δ, hδ, hδV⟩ := D.exists_collarMap_mem hV hDV
  set φ := closedBordismDiffeomorph 2 C
  have ho := isOrientationPreserving_closedBordismDiffeomorph 2 C
  have hφ : Injective (φ : C.carrier → (closedBordism 2 C).carrier) := φ.injective
  have hK : IsClosed (f '' D.inside)ᶜ := hf.isOpen_image_inside.isClosed_compl
  -- the collar, read on the line
  let ν : EuclideanHalfSpace 1 → ℝ := fun s => -halfLineCoord (shrinkCoord δ s)
  have hν : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ ν := (contDiff_neg (n := ∞)).contMDiff.comp
    (contMDiff_halfLineCoord.comp (isLocalDiffeomorph_shrinkCoord hδ).contMDiff)
  have hνI : ∀ s, ν s ∈ Ioo (-δ) δ := fun s =>
    ⟨neg_lt_neg (halfLineCoord_shrinkCoord_lt hδ s),
      (neg_nonpos.2 (halfLineCoord_nonneg _)).trans_lt hδ⟩
  let g : S.carrier × ℝ → (closedBordism 2 C).carrier := fun p => φ (f (D.collarMap p))
  let U : Opens (S.carrier × ℝ) := ⟨univ ×ˢ Ioo (-δ) δ, isOpen_univ.prod isOpen_Ioo⟩
  have hcollar : ∀ q ∈ U, D.collarMap q ∈ V := fun q hq => hδV q.1 q.2 hq.2
  have hg : ∀ q ∈ U, IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (collarModel 2) ∞ g q := fun q hq =>
    ((D.isLocalDiffeomorph_collarMap q).comp _ _ (hloc _ (hcollar q hq)).1).comp _ _
      (φ.isLocalDiffeomorph _)
  have hginj : InjOn g U := fun p hp q hq h =>
    D.injective_collarMap (hinj (hcollar p hp) (hcollar q hq) (φ.injective h))
  have hgK : ∀ q ∈ U, (g q ∈ φ '' (f '' D.inside)ᶜ ↔ q.2 ≤ 0) := fun q hq => by
    rw [hφ.mem_set_image, mem_compl_iff, ← not_lt, ← D.collarMap_mem_inside_iff q]
    exact not_congr ⟨fun ⟨v, hv, e⟩ => hinj (hDV hv.1) (hcollar q hq) e ▸ hv,
      fun h => ⟨_, h, rfl⟩⟩
  have hmem : ∀ p : S.carrier × EuclideanHalfSpace 1, Prod.map id ν p ∈ U := fun p =>
    ⟨trivial, hνI p.2⟩
  have hzero : (fun p : S.carrier × EuclideanHalfSpace 1 => g (Prod.map id ν p)) '' {p | p.2 = 0} =
      φ '' (f '' (D.collarMap '' {p | p.2 = 0})) := by
    ext w
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨y, s⟩, (rfl : s = 0), rfl⟩
      exact ⟨_, ⟨_, ⟨(y, 0), rfl, rfl⟩, rfl⟩, by simp [g, ν, shrinkCoord_zero hδ]⟩
    · rintro ⟨_, ⟨_, ⟨⟨y, r⟩, (rfl : r = 0), rfl⟩, rfl⟩, rfl⟩
      exact ⟨(y, 0), rfl, by simp [g, ν, shrinkCoord_zero hδ]⟩
  have hout : φ '' (f '' D.inside)ᶜ \ (∅ ∪ φ '' (f '' (D.collarMap '' {p | p.2 = 0}))) =
      φ '' (f '' D.carrier)ᶜ := by
    rw [empty_union, ← image_sdiff hφ, Set.sdiff_eq, ← compl_union, ← image_union, inside,
      sdiff_union_of_subset]
    exact image_subset_iff.2 fun p hp => (D.mem_carrier_iff p).2 (le_of_eq hp.symm)
  have hνemb : IsEmbedding ν := (Homeomorph.neg ℝ).isEmbedding.comp
    ((IsEmbedding.of_comp continuous_halfLineCoord continuous_halfLineMk
      (by convert IsEmbedding.id; exact funext halfLineMk_coord)).comp
      (isOpenEmbedding_shrinkCoord hδ).isEmbedding)
  let P : CollaredPiece (closedBordism 2 C).orientation (ClosedOrientedManifold.empty 2) S :=
    { carrier := φ '' (f '' D.inside)ᶜ
      inMap := isEmptyElim
      outMap := fun p => g (Prod.map id ν p)
      isCompact_carrier := hK.isCompact.image φ.continuous
      inMap_mem := isEmptyElim
      outMap_mem := fun p =>
        (hgK _ (hmem p)).2 (neg_nonpos.2 (halfLineCoord_nonneg _))
      isOpenEmbedding_inMap := .of_isEmpty _
      isOpenEmbedding_outMap := by
        have hgU : IsOpenEmbedding fun u : U => g u :=
          IsLocalDiffeomorph.isOpenEmbedding
            (fun u => (U.isLocalDiffeomorph_val u).comp _ _ (hg u u.2))
            fun p q h => Subtype.ext (hginj p.2 q.2 h)
        let i : S.carrier × EuclideanHalfSpace 1 → U := fun p => ⟨_, hmem p⟩
        have hi : IsEmbedding i :=
          (IsEmbedding.of_comp_iff (g := Subtype.val) IsEmbedding.subtypeVal).1
            (IsEmbedding.id.prodMap hνemb)
        refine ⟨(IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1 (hgU.isEmbedding.comp hi), ?_⟩
        convert hgU.isOpen_range.preimage
          (continuous_subtype_val (p := (· ∈ φ '' (f '' D.inside)ᶜ))) using 1
        ext w
        refine ⟨fun ⟨p, e⟩ => ⟨i p, congrArg Subtype.val e⟩, fun ⟨⟨⟨y, r⟩, hq⟩, e⟩ => ?_⟩
        have e' : g (y, r) = w.1 := e
        have hr : r ≤ 0 := (hgK _ hq).1 (e' ▸ w.2)
        have ht : halfLineCoord (halfLineMk (-r)) < δ := by
          rw [halfLineCoord_mk, max_eq_left (neg_nonneg.2 hr)]
          linarith [hq.2.1]
        refine ⟨(y, (shrinkPartialDiffeomorph hδ).invFun (halfLineMk (-r))), Subtype.ext ?_⟩
        refine Eq.trans (congrArg g (show (y, ν ((shrinkPartialDiffeomorph hδ).invFun
          (halfLineMk (-r)))) = (y, r) from Prod.ext rfl ?_)) e'
        show -halfLineCoord (shrinkCoord δ _) = r
        rw [show shrinkCoord δ ((shrinkPartialDiffeomorph hδ).invFun (halfLineMk (-r))) =
            halfLineMk (-r) from (shrinkPartialDiffeomorph hδ).right_inv' ht,
          halfLineCoord_mk, max_eq_left (neg_nonneg.2 hr), neg_neg]
      contMDiff_inMap := isEmptyElim
      contMDiff_outMap := fun p => ((hg _ (hmem p)).contMDiffAt).comp p
        ((contMDiff_id.prodMap hν) p)
      isLocalDiffeomorphAt_inMap := isEmptyElim
      isLocalDiffeomorphAt_outMap := fun p hp => by
        have hpos : 0 < halfLineCoord (shrinkCoord δ p.2) :=
          (halfLineCoord_nonneg _).lt_of_ne fun e => hp.ne' <| by
            rw [eq_comm, halfLineCoord_eq_zero, ← shrinkCoord_zero hδ,
              (shrinkCoord_injective hδ).eq_iff] at e
            rw [e, halfLineCoord_zero]
        exact (((Diffeomorph.refl (𝓡 2) S.carrier ∞).isLocalDiffeomorph p.1).prodMap
          (((isLocalDiffeomorph_shrinkCoord hδ p.2).comp _ _
            (isLocalDiffeomorphAt_halfLineCoord hpos)).comp _ _
            ((ContinuousLinearEquiv.neg ℝ).toDiffeomorph.isLocalDiffeomorph _))).comp _ _
          (hg _ (hmem p))
      disjoint_maps := by simp [range_eq_empty]
      isOpen_inner := by
        rw [show isEmptyElim '' {p : (ClosedOrientedManifold.empty 2).Collar | p.2 = 0} =
          (∅ : Set (closedBordism 2 C).carrier) by simp [Set.eq_empty_of_isEmpty], hzero, hout]
        exact φ.toHomeomorph.isOpenMap _ hf.isClosed_image.isOpen_compl
      isInteriorPoint := fun w _ => by
        refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint w).2 fun h => ?_
        have : w ∈ φ '' (𝓡 3).boundary C.carrier := by
          rw [φ.image_boundary (by simp)]; exact h
        simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at this
      isOrientationPreserving_inMap := isEmptyElim
      isOrientationReversing_outMap := fun p => by
        have h₁ : PreservesOrientationAt S.collarOrientation
            (-(S.orientation.prod ManifoldOrientation.real)) (Prod.map id ν) p := by
          rw [ManifoldOrientation.neg_prod_right]
          exact (isOrientationPreserving_id S.orientation).prodMap
            (IsOrientationPreserving.comp (g := fun t : ℝ => -t)
              (show IsOrientationPreserving ManifoldOrientation.real (-ManifoldOrientation.real)
                (fun t : ℝ => -t) from fun t => preservesOrientationAt_line_of_deriv_neg (by simp))
              (isOrientationPreserving_halfLineCoord.comp
                (isOrientationPreserving_shrinkCoord hδ)
                (contMDiff_halfLineCoord.mdifferentiable (n := ∞) (by simp))
                ((isLocalDiffeomorph_shrinkCoord hδ).mdifferentiable (by simp)))
              ((contDiff_neg (n := ∞)).contMDiff.mdifferentiable (by simp))
              ((contMDiff_halfLineCoord.comp
                (isLocalDiffeomorph_shrinkCoord hδ).contMDiff).mdifferentiable (by simp)))
            mdifferentiable_id (hν.mdifferentiable (by simp)) p
        have hq := hcollar _ (hmem p)
        have hc := D.isLocalDiffeomorph_collarMap (Prod.map id ν p)
        have h₂ := (preservesOrientationAt_neg_neg_iff.2 (hloc _ hq).2).comp
          (preservesOrientationAt_neg_neg_iff.2 (hD (Prod.map id ν p)))
          ((hloc _ hq).1.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))
        have h₃ := (preservesOrientationAt_neg_neg_iff.2 (ho _)).comp h₂
          (φ.mdifferentiable (by simp) _)
          (((hloc _ hq).1.mdifferentiableAt (by simp)).comp _ (hc.mdifferentiableAt (by simp)))
        exact h₃.comp h₁ ((hg _ (hmem p)).mdifferentiableAt (by simp))
          (mdifferentiableAt_id.prodMap (hν.mdifferentiableAt (by simp))) }
  refine ⟨P.toBordism, fun q => φ.symm (P.val q), φ.symm.injective.comp P.val_injective,
    φ.symm.contMDiff.comp P.contMDiff_val, ?_, ?_, fun y => ?_⟩
  · exact ho.symm_diffeomorph.comp P.isOrientationPreserving_val
      (φ.symm.mdifferentiable (by simp)) (P.contMDiff_val.mdifferentiable (by simp))
  · show range (φ.symm ∘ P.val) = _
    rw [range_comp, P.range_val]
    show φ.symm '' (φ '' (f '' D.inside)ᶜ) = _
    rw [← image_comp, show ⇑φ.symm ∘ ⇑φ = id from funext φ.symm_apply_apply, image_id]
    rfl
  · refine (Bordism.eventually_halfLineCoord_lt y (show 0 < δ / 8 by linarith)).mono fun p hp => ?_
    show φ.symm (φ (f (D.collarMap (p.1, -halfLineCoord (shrinkCoord δ p.2))))) = _
    rw [φ.symm_apply_apply, shrinkCoord_of_le hδ hp.le]

end Canon.Manifold.CollaredDomain
