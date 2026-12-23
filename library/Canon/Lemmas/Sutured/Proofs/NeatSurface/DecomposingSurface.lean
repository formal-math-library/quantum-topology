/-
Decomposing surfaces as oriented surfaces, without a product neighbourhood.
-/
import Canon.Lemmas.Manifold.RegularLevelTube.Orientation
import Canon.Lemmas.Sutured.Proofs.NeatSurface.OrientedBoundary
import Canon.Lemmas.Sutured.Proofs.NeatSurface.Tube
import Canon.Lemmas.Sutured.Proofs.TraceClass.DecomposingTube

/-!
# Decomposing surfaces as oriented surfaces

A decomposing surface is defined with a product neighbourhood.  Here it is described by the oriented
surface alone: it is properly embedded, transversally to the boundary and to the edges of the
annuli, and its boundary curves in the annuli and in the tori have the required classes.  Every such
surface has a product neighbourhood.

## Main definitions

* `Sutured.IsDecomposing γ oS f`: the oriented surface `S`, embedded by `f`, satisfies the
  conditions.

## Main results

* `Sutured.DecomposingSurface.exists_isDecomposing`: a decomposing surface does so, with its
  orientation by the positive normal.
* `Sutured.IsDecomposing.exists_decomposingSurface`: every such surface is a decomposing surface.
-/

open Set Function Filter Topology Module
open StandardForms.Blanchfield
open scoped Manifold ContDiff

noncomputable section

namespace Sutured

open TraceClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- The oriented surface `S`, embedded in `M` by `f`, is a decomposing surface of `(M, γ)`: it is
properly embedded, transversally to the boundary and to the edges of the annuli, and every component
of its intersection with the annuli and the tori is one of the following.  A closed curve of this
intersection is a component of the boundary of `S` and has its orientation.

1. a properly embedded non-separating arc in an annulus that meets the suture in one point;
2. a simple closed curve in an annulus in the homology class of the suture;
3. a homotopically nontrivial curve in a torus, in the homology class of any other one there. -/
structure IsDecomposing (γ : SuturedManifold o) (oS : Manifold.Orientation (𝓡∂ 2) S)
    (f : S → M) : Prop where
  /-- The surface is properly embedded and transverse to the boundary and the edges. -/
  isNeatSurface : IsNeatSurface γ f
  /-- The components in the annuli. -/
  annuli : ∀ i, ∀ y ∈ range f ∩ γ.annulus i,
    IsNonseparatingArc γ i (connectedComponentIn (range f ∩ γ.annulus i) y) ∨
      ∃ l : C(Circle, γ.annulus i), IsOrientedBoundaryCurve oS f l ∧
        (range fun z => (l z : M)) = connectedComponentIn (range f ∩ γ.annulus i) y ∧
        curveClass l = curveClass (γ.sutureCurve i)
  /-- The components in the tori. -/
  tori : ∀ y ∈ γ.tori, ∀ l : C(Circle, connectedComponentIn γ.tori y),
    IsOrientedBoundaryCurve oS f l → ¬ l.Nullhomotopic ∧
      ∀ l' : C(Circle, connectedComponentIn γ.tori y), IsOrientedBoundaryCurve oS f l' →
        Disjoint (range l) (range l') → curveClass l = curveClass l'

variable [CompactSpace S] {oS : Manifold.Orientation (𝓡∂ 2) S}

/-- **The product neighbourhoods of decomposing surfaces.**  A product neighbourhood that preserves
orientation and respects the parts of the boundary is that of a decomposing surface exactly when its
middle satisfies the conditions. -/
theorem isDecomposingTube_iff_isDecomposing {c : S × ℝ → M} (hc : IsTube γ c)
    (ho : (oS.prod Manifold.lineOrientation).Preserves o c)
    (hf : IsNeatSurface γ fun x => c (x, 0)) :
    IsDecomposingTube γ c ↔ IsDecomposing γ oS fun x => c (x, 0) := by
  have hr : c '' {p | p.2 = 0} = range fun x => c (x, 0) := by
    ext y
    constructor
    · rintro ⟨⟨x, t⟩, rfl, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(x, 0), rfl, rfl⟩
  have hl {A : Set M} (l : C(Circle, A)) :
      IsBoundaryCurve o c l ↔ IsOrientedBoundaryCurve oS (fun x => c (x, 0)) l :=
    isBoundaryCurve_iff hc.contMDiff (fun x hx t => hc.mem_boundary hx t) ho
  rw [isDecomposingTube_iff]
  simp only [hr, hl]
  exact ⟨fun h => ⟨hf, h.2.1, h.2.2⟩, fun h => ⟨hc, h.annuli, h.tori⟩⟩

/-- **Every decomposing surface in the usual sense is one with a product neighbourhood.** -/
theorem IsDecomposing.exists_decomposingSurface {f : S → M} (h : IsDecomposing γ oS f) :
    ∃ (D : DecomposingSurface γ) (e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ D.Surface),
      (∀ x, D.tube (e x, 0) = f x) ∧
        (oS.prod Manifold.lineOrientation).Preserves o fun p => D.tube (e p.1, p.2) := by
  obtain ⟨c, hc, hcf, ho⟩ := h.isNeatSurface.exists_isTube oS
  obtain rfl : (fun x => c (x, 0)) = f := funext hcf
  exact ⟨{ Surface := S
           tube := c
           isDecomposingTube := (isDecomposingTube_iff_isDecomposing hc ho h.isNeatSurface).2 h },
    Diffeomorph.refl (𝓡∂ 2) S ∞, fun _ => rfl, ho⟩

omit [CompactSpace M] [T2Space M] [CompactSpace S] in
/-- A product neighbourhood orients its surface. -/
theorem exists_orientation_of_tube (o : Manifold.Orientation (𝓡∂ 3) M) {c : S × ℝ → M}
    (hc : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ c)
    (hcb : ∀ p, Bijective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) c p)) :
    ∃ oS : Manifold.Orientation (𝓡∂ 2) S, (oS.prod Manifold.lineOrientation).Preserves o c := by
  let e := Diffeomorph.prodComm 𝓘(ℝ, ℝ) (𝓡∂ 2) ℝ S ∞
  have he (p) : Bijective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e p) :=
    ((e.isLocalDiffeomorph p).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hd := fun p => (hc p).mdifferentiableAt (by simp)
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 3) 1 (c ∘ e) :=
    (hc.comp e.contMDiff).of_le (by simp)
  have hFb (p) : Bijective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 3) (c ∘ e) p) := by
    rw [mfderiv_comp p (hd _) (e.contMDiff.mdifferentiable (by simp) p)]
    exact (hcb _).comp (he p)
  obtain ⟨oS, hS⟩ := Manifold.Orientation.exists_eq_prod_right Manifold.lineOrientation 0
    (o.comap (c ∘ e) hF hFb)
  refine ⟨oS, fun p => ?_⟩
  have h0 : (Manifold.lineOrientation.prod oS).PreservesAt o (c ∘ e) (0, p.1) := by
    obtain ⟨A, hA, hAo⟩ := Manifold.Orientation.preserves_comap o (c ∘ e) hF hFb (0, p.1)
    exact ⟨A, hA, by rw [← hS p.1]; exact hAo⟩
  have h1 : (Manifold.lineOrientation.prod oS).PreservesAt o (c ∘ e) p.swap :=
    h0.of_isPreconnected (isPreconnected_univ.prod isPreconnected_singleton) (fun q _ => hF q)
      (fun q _ => hFb q) ⟨mem_univ _, rfl⟩ ⟨mem_univ _, rfl⟩
  exact Manifold.Orientation.PreservesAt.comp (g := c ∘ e) (f := Prod.swap) h1
    (Manifold.Orientation.preserves_prod_swap_of_even oS _ (by simp) p)
    (hF.mdifferentiable (by simp) _) (e.symm.contMDiff.mdifferentiable (by simp) p)

/-- **A decomposing surface satisfies the conditions**, with the orientation by its positive
normal. -/
theorem DecomposingSurface.exists_isDecomposing (D : DecomposingSurface γ) :
    ∃ oD : Manifold.Orientation (𝓡∂ 2) D.Surface,
      (oD.prod Manifold.lineOrientation).Preserves o D.tube ∧
        IsDecomposing γ oD fun x => D.tube (x, 0) := by
  obtain ⟨hc, -⟩ := isDecomposingTube_iff.1 D.isDecomposingTube
  obtain ⟨oD, ho⟩ := exists_orientation_of_tube o hc.contMDiff hc.bijective
  exact ⟨oD, ho, (isDecomposingTube_iff_isDecomposing hc ho D.isNeatSurface).1 D.isDecomposingTube⟩

end Sutured
