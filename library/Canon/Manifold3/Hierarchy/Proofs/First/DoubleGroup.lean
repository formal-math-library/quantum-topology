/-
The fundamental group of the double of an irreducible manifold.
-/
import Canon.Lemmas.TopManifold.GlueCobordism
import Canon.Manifold3.Hierarchy.Proofs.First.DoubleInvolution
import Canon.Manifold3.TopologicalHaken.Proofs.InputInvolutions

/-!
# The group of a double has no involution

The two copies of a compact manifold in its double meet in the seam, the copy of the boundary.
Collars of the boundary in both copies make a collar of the seam.  As the fundamental group of a
compact orientable irreducible 3-manifold with boundary and no boundary sphere has no involution,
neither has that of its double.

## Main results

* `NormalSurfaces.Haken.Hierarchy.exists_twoSidedCut_seam`: the collared seam.
* `NormalSurfaces.Haken.Hierarchy.eq_one_of_mul_self_double`: no involution.
-/

open Set Function Topology
open scoped NNReal

namespace NormalSurfaces.Haken.Hierarchy

variable {X M : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace M] [T2Space M]

/-- **The seam of a double has a collar.** -/
theorem exists_twoSidedCut_seam (hX : TopManifold.IsTopologicalManifold 3 X) (i₀ i₁ : C(X, M))
    (hi₀ : Injective i₀) (hi₁ : Injective i₁) (hcov : range i₀ ∪ range i₁ = univ)
    (hglue : ∀ x y, i₀ x = i₁ y ↔ x = y ∧ x ∈ TopManifold.boundary 3 X) :
    ∃ C : Canon.TwoSidedCut M, C.surface = i₀ '' TopManifold.boundary 3 X := by
  set B := TopManifold.boundary 3 X
  have hBc : IsCompact B :=
    (TopManifold.isClosed_boundary_of_forall_exists_chart hX.exists_halfSpace_chart).isCompact
  obtain ⟨c, hc, hc0, -⟩ := TopManifold.exists_collar_of_isEmbedding (n := 2) hX
    (fun y => TopManifold.exists_chart_of_range_eq_boundary (i := ((↑) : B → X))
      IsEmbedding.subtypeVal Subtype.range_coe y)
    (IsEmbedding.subtypeVal : IsEmbedding ((↑) : B → X)) Subtype.range_coe.subset
  let h : GluedSpace ((↑) : B → X) ((↑) : B → X) ≃ₜ M :=
    GluedSpace.homeomorphOfCover (f := i₀) (g := i₁) (fun y => (hglue _ _).2 ⟨rfl, y.2⟩)
      i₀.continuous i₁.continuous hi₀ hi₁
      (fun x z e => ⟨⟨x, ((hglue x z).1 e).2⟩, rfl, ((hglue x z).1 e).1.symm⟩) hcov
  have hemb : IsEmbedding fun y : B => i₀ y.1 :=
    (i₀.continuous.isClosedEmbedding hi₀).isEmbedding.comp IsEmbedding.subtypeVal
  let e : ↥(i₀ '' B) ≃ₜ B :=
    (hemb.toHomeomorph.trans (Homeomorph.setCongr (image_eq_range i₀ B).symm)).symm
  refine ⟨{ surface := i₀ '' B
            collar := h ∘ GluedSpace.bicollar ((↑) : B → X) ((↑) : B → X) c c ∘
              (Homeomorph.prodComm B ℝ) ∘ Prod.map e id
            isCompact := hBc.image i₀.continuous
            isOpenEmbedding := h.isOpenEmbedding.comp
              ((GluedSpace.isOpenEmbedding_bicollar Subtype.val_injective Subtype.val_injective
                hc hc hc0 hc0).comp ((Homeomorph.prodComm B ℝ).isOpenEmbedding.comp
                  (e.isOpenEmbedding.prodMap IsOpenEmbedding.id)))
            collar_zero := fun s => ?_ }, rfl⟩
  show h (GluedSpace.bicollar ((↑) : B → X) ((↑) : B → X) c c (0, e s)) = s
  rw [GluedSpace.bicollar_zero hc0]
  exact congrArg Subtype.val (e.symm_apply_apply s)

/-- **The double of a compact orientable irreducible 3-manifold with boundary and no boundary
sphere has no involution in its fundamental group.** -/
theorem eq_one_of_mul_self_double [ConnectedSpace X] [PathConnectedSpace M]
    [LocallyPathConnectedSpace M] (hsl : SemilocallySimplyConnected M)
    (hor : Canon.IsOrientableManifold 3 X) (hirr : Canon.IsIrreducible X)
    (hb : (Canon.manifoldBoundary 3 X).Nonempty)
    (hsphere : ∀ x ∈ Canon.manifoldBoundary 3 X,
      IsEmpty (connectedComponentIn (Canon.manifoldBoundary 3 X) x ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (fold : C(M, X)) (i₀ i₁ : C(X, M)) (hfold : ∀ x, fold (i₀ x) = x ∧ fold (i₁ x) = x)
    (hcov : range i₀ ∪ range i₁ = univ)
    (hglue : ∀ x y, i₀ x = i₁ y ↔ x = y ∧ x ∈ TopManifold.boundary 3 X)
    {x₀ : M} {a : FundamentalGroup M x₀} (ha : a * a = 1) : a = 1 := by
  have hi₀ : Injective i₀ := fun x y e =>
    (hfold x).1.symm.trans ((congrArg fold e).trans (hfold y).1)
  have hi₁ : Injective i₁ := fun x y e =>
    (hfold x).2.symm.trans ((congrArg fold e).trans (hfold y).2)
  obtain ⟨C, hC⟩ := exists_twoSidedCut_seam (TopManifold.IsTopologicalManifold.ofOther hor.1)
    i₀ i₁ hi₀ hi₁ hcov hglue
  let i : Bool → C(X, M) := fun b => bif b then i₁ else i₀
  refine eq_one_of_mul_self_of_fold (fun y => ?_) fold i
    (fun b x => by cases b; exacts [(hfold x).1, (hfold x).2])
    (fun y => hcov.symm.subset (mem_univ y))
    (fun b => (isCompact_range (i b).continuous).isClosed) C ?_
    (fun x g hg => eq_one_of_mul_self_of_boundary hor hirr hb hsphere hg) ha
  · obtain ⟨U, hU, hUs⟩ := hsl y
    exact ⟨U, hU, fun b l hl => hUs l (Path.refl b) (fun t => hl ⟨t, rfl⟩)
      fun t => hl ⟨0, l.source⟩⟩
  · rintro _ ⟨⟨x, rfl⟩, y, hy⟩
    rw [hC]
    exact mem_image_of_mem i₀ ((hglue x y).1 hy.symm).2

end NormalSurfaces.Haken.Hierarchy
