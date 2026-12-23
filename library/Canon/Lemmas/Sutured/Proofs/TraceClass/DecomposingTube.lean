/-
The three conditions of a decomposing surface.
-/
import Canon.Lemmas.Sutured.Proofs.TraceClass.Arcs
import Canon.Lemmas.Sutured.Proofs.TraceClass.Tori

/-!
# Decomposing surfaces by the classes of their boundary curves

A decomposing surface is defined by how its boundary curves cut the annuli and the tori of the
sutured manifold and by the sides to which the surface is cooriented there.  This says that the arcs
do not separate the annuli and that the closed curves, oriented as the boundary of the surface, have
the right homotopy and homology classes.

## Main definitions

* `Sutured.IsNonseparatingArc γ i C`: the set `C` is a properly embedded non-separating arc in the
  annulus `i` that meets the suture in one point.

## Main results

* `Sutured.isDecomposingTube_iff`: the three conditions of a decomposing surface.
-/

open Set Function Filter Topology
open StandardForms.Blanchfield
open scoped Manifold ContDiff

noncomputable section

namespace Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- The annulus `i`. -/
abbrev SuturedManifold.annulus (γ : SuturedManifold o) (i : Fin γ.numAnnuli) : Set M :=
  γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}

/-- The suture as a closed curve in its annulus. -/
def SuturedManifold.sutureCurve (γ : SuturedManifold o) (i : Fin γ.numAnnuli) :
    C(Circle, γ.annulus i) where
  toFun z := ⟨γ.suture i z, (z, 0), by simp, rfl⟩
  continuous_toFun := ((γ.collar i).contMDiff.continuous.comp
    (continuous_id.prodMk continuous_const)).subtype_mk _

/-- The set `C` is a properly embedded non-separating arc in the annulus `i` that meets the suture
in exactly one point.  Properly embedded means that the arc meets the edges of the annulus, which
lie in `R(γ)`, exactly in its end points. -/
def IsNonseparatingArc (γ : SuturedManifold o) (i : Fin γ.numAnnuli) (C : Set M) : Prop :=
  (∃ h : unitInterval ≃ₜ C, ∀ t, (h t : M) ∈ γ.surfaceR ↔ t = 0 ∨ t = 1) ∧
    IsPreconnected (γ.annulus i \ C) ∧ ∃! z, γ.suture i z ∈ C

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S] {c : S × ℝ → M}

open TraceClass

/-- **The closed curves in the annuli.**  A component of the trace of the surface on an annulus
satisfies the condition for circles exactly when it is a simple closed curve that, with its
orientation as a boundary curve of the surface, has the homology class of the suture. -/
theorem TraceClass.IsTube.isSutureLikeCircle_connectedComponentIn_iff (hc : IsTube γ c)
    (i : Fin γ.numAnnuli) {y : M}
    (hy : y ∈ c '' {p | p.2 = 0} ∩ γ.annulus i) :
    IsSutureLikeCircle γ c i (connectedComponentIn
        (c '' {p | p.2 = 0} ∩ γ.annulus i) y) ↔
      ∃ l : C(Circle, γ.annulus i), IsBoundaryCurve o c l ∧
        (range fun z => (l z : M)) = connectedComponentIn
          (c '' {p | p.2 = 0} ∩ γ.annulus i) y ∧
        curveClass l = curveClass (γ.sutureCurve i) := by
  have := hc.isEmbedding_zero.t2Space
  have hce := hc.isEmbedding_zero.continuous
  set C := connectedComponentIn (c '' {p | p.2 = 0} ∩ γ.annulus i) y
  constructor
  · intro h
    obtain ⟨e⟩ := h.1
    have hCc : C ⊆ range fun x => c (x, 0) := fun q hq => by
      obtain ⟨⟨x, t⟩, ht, rfl⟩ := (connectedComponentIn_subset _ _ hq).1
      obtain rfl : t = 0 := ht
      exact ⟨x, rfl⟩
    have hCb : C ⊆ (𝓡∂ 3).boundary M := fun q hq =>
      γ.collar_subset i (image_subset_range _ _ (connectedComponentIn_subset _ _ hq).2)
    obtain ⟨x, hx⟩ := hCc (mem_connectedComponentIn hy)
    replace hx : c (x, 0) ∈ C := (congrArg (· ∈ C) hx).mpr (mem_connectedComponentIn hy)
    have hxb : x ∈ (𝓡∂ 2).boundary S := (hc.mem_boundary_iff (x, 0)).1 (hCb hx)
    obtain ⟨b, hb, hr⟩ := exists_isBoundaryLoop hc.contMDiff hc.bijective
      (fun x hx t => hc.mem_boundary hx t) o hxb
    have hsub : C ⊆ range fun z => c (b z, 0) := by
      have e : (range fun z => c (b z, 0)) = (fun x => c (x, 0)) '' range b :=
        range_comp (fun x => c (x, 0)) b
      rw [e, hr, ← image_preimage_eq_of_subset hCc]
      refine image_mono (IsPreconnected.subset_connectedComponentIn ?_ hx fun x hx =>
        (hc.mem_boundary_iff (x, 0)).1 (hCb hx))
      rw [← hc.isEmbedding_zero.isInducing.isPreconnected_image, image_preimage_eq_of_subset hCc]
      exact isPreconnected_connectedComponentIn
    have hCr : (range fun z => c (b z, 0)) = C := by
      have hr' : (range fun z => (e.symm z : M)) = C :=
        (range_comp Subtype.val e.symm).trans (by rw [e.symm.surjective.range_eq]; simp)
      rw [← hr'] at hsub ⊢
      exact (range_eq_of_subset (continuous_subtype_val.comp e.symm.continuous)
        (Subtype.val_injective.comp e.symm.injective) (hce.comp hb.contMDiff.continuous)
        (hc.isEmbedding_zero.injective.comp hb.injective) hsub).symm
    let l : C(Circle, γ.annulus i) :=
      ⟨fun z => ⟨c (b z, 0), (connectedComponentIn_subset _ _ (hCr.subset (mem_range_self z))).2⟩,
        (hce.comp hb.contMDiff.continuous).subtype_mk _⟩
    refine ⟨l, ⟨b, hb, fun z => rfl⟩, hCr, (hc.isSutureLikeCircle_iff hb (fun z => rfl)
      fun z => rfl).1 ?_⟩
    rwa [hCr]
  · rintro ⟨l, ⟨b, hb, hl⟩, hr, h⟩
    rw [← hr, show (fun z => (l z : M)) = fun z => c (b z, 0) from funext hl]
    exact (hc.isSutureLikeCircle_iff hb hl fun z => rfl).2 h

/-- **Decomposing surfaces.**  A product neighbourhood of a compact surface is that of a decomposing
surface exactly when it respects the parts of the boundary and every component of the intersection
of the surface with the annuli and the tori is one of the following.  A closed curve of this
intersection is a component of the boundary of the surface and has its orientation.

1. a properly embedded non-separating arc in an annulus that meets the suture in one point;
2. a simple closed curve in an annulus in the homology class of the suture;
3. a homotopically nontrivial curve in a torus, in the homology class of any other one there. -/
theorem isDecomposingTube_iff : IsDecomposingTube γ c ↔ IsTube γ c ∧
    (∀ i, ∀ y ∈ c '' {p | p.2 = 0} ∩ γ.annulus i,
      IsNonseparatingArc γ i (connectedComponentIn (c '' {p | p.2 = 0} ∩ γ.annulus i) y) ∨
        ∃ l : C(Circle, γ.annulus i), IsBoundaryCurve o c l ∧
          (range fun z => (l z : M)) =
            connectedComponentIn (c '' {p | p.2 = 0} ∩ γ.annulus i) y ∧
          curveClass l = curveClass (γ.sutureCurve i)) ∧
    ∀ y ∈ γ.tori, ∀ l : C(Circle, connectedComponentIn γ.tori y), IsBoundaryCurve o c l →
      ¬ l.Nullhomotopic ∧ ∀ l' : C(Circle, connectedComponentIn γ.tori y), IsBoundaryCurve o c l' →
        Disjoint (range l) (range l') → curveClass l = curveClass l' := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have hc : IsTube γ c := ⟨h1, h2, h3, h4, h6⟩
    exact ⟨hc, fun i y hy => (h7 i y hy).imp
      (hc.isCrossingArc_iff (connectedComponentIn_subset _ _)).1
      (hc.isSutureLikeCircle_connectedComponentIn_iff i hy).1, hc.hasParallelToralTrace_iff.1 h5⟩
  · rintro ⟨hc, h7, h5⟩
    exact ⟨hc.contMDiff, hc.isOpenEmbedding, hc.bijective, hc.mem_boundary_iff,
      hc.hasParallelToralTrace_iff.2 h5, hc.mem_iff, fun i y hy => (h7 i y hy).imp
        (hc.isCrossingArc_iff (connectedComponentIn_subset _ _)).2
        (hc.isSutureLikeCircle_connectedComponentIn_iff i hy).2⟩

end Sutured
