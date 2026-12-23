import Canon.Bordism.Glue
import Canon.Bridge.Proofs.BHMV.CylinderCopy
import Canon.Bridge.Proofs.BHMV.Maslov
import Canon.Bridge.Proofs.Bordism.OfOther
import Canon.Bridge.Proofs.Bordism.Unoriented.Congr
import Canon.Lemmas.Bordism.GluingCongr
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.Basic

/-!
# Weighted bordisms as extended bordisms

Surfaces with Lagrangians and weighted bordisms, in which the reconstruction of topological field
theories is carried out, are the official extended surfaces and extended bordisms. The disjoint
union of surfaces and the subspace carried back through a bordism are the official ones, the
composite of two weighted bordisms is an official gluing of them, with the same corrected weight,
and the cylinder of a diffeomorphism is the official mapping cylinder.
-/

open AlgebraicTopology
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links.WeightedBordism

/-- Two bordisms of surfaces that are equivalent over the model `ℝ² × [0, ∞)` are equivalent. -/
theorem equiv_of_isEquivalent_toOther {S T : BordismB.ClosedOrientedManifold 2}
    {W W' : BordismB S T} (h : W.toOther.IsEquivalent W'.toOther) : W.Equiv W' := by
  obtain ⟨φ, hφ, hin, hout⟩ := h
  refine ⟨(W.toOtherDiffeomorph.trans φ).trans W'.toOtherDiffeomorph.symm, ?_, ?_, ?_⟩
  · have h₁ := Manifold.ModelChange.preserves_equiv (BordismB.contMDiffOn_collarHomeomorph_symm 1)
      (BordismB.contMDiffOn_collarHomeomorph_symm_symm 1) W.orientation
      (h := BordismB.chartAt_mem_collarHomeomorph_source W.carrier)
    have h₂ : (BordismB.OverCollarModel.orientation W.carrier W.orientation).Preserves
        (BordismB.OverCollarModel.orientation W'.carrier W'.orientation) φ :=
      (Manifold.Orientation.preserves_toOther_iff _ _ _).1 hφ
    have h₃ := Manifold.ModelChange.preserves_equiv_symm
      (BordismB.contMDiffOn_collarHomeomorph_symm 1)
      (BordismB.contMDiffOn_collarHomeomorph_symm_symm 1) W'.orientation
      (h := BordismB.chartAt_mem_collarHomeomorph_source W'.carrier)
    exact fun x => (h₃ _).comp ((h₂ _).comp (h₁ x) (φ.mdifferentiable (by simp) _)
        (W.toOtherDiffeomorph.mdifferentiable (by simp) _))
      (W'.toOtherDiffeomorph.symm.mdifferentiable (by simp) _)
      ((φ.mdifferentiable (by simp) _).comp x (W.toOtherDiffeomorph.mdifferentiable (by simp) _))
  · obtain ⟨ε, hε, he⟩ := Unoriented.BordismB.exists_strip_of_eventually (m := 2) hin
    exact ⟨ε, hε, fun p hp => W'.toOtherPoint.injective (he p hp)⟩
  · obtain ⟨ε, hε, he⟩ := Unoriented.BordismB.exists_strip_of_eventually (m := 2) hout
    exact ⟨ε, hε, fun p hp => W'.toOtherPoint.injective (he p hp)⟩

variable {S T U : Canon.ExtendedSurface}

/-- The disjoint union of surfaces with Lagrangians is the official one. -/
theorem ofOther_disjointUnion (S T : Canon.ExtendedSurface) :
    BordismB.ExtendedSurface.ofOther (S.disjointUnion T) =
      (BordismB.ExtendedSurface.ofOther S).sum (BordismB.ExtendedSurface.ofOther T) := by
  rw [← BordismB.ExtendedSurface.ofOther_toOther ((BordismB.ExtendedSurface.ofOther S).sum _),
    BordismB.ExtendedSurface.toOther_sum, BordismB.ExtendedSurface.toOther_ofOther,
    BordismB.ExtendedSurface.toOther_ofOther]

/-- The Lagrangian of the official surface corresponds to the given one. -/
theorem map_lagrangian_ofOther (S : Canon.ExtendedSurface) :
    (BordismB.ExtendedSurface.ofOther S).lagrangian.map
      (otherRealCohomologyEquiv S.surface.carrier).toLinearMap = S.lagrangian :=
  Submodule.map_comap_eq_of_surjective (otherRealCohomologyEquiv S.surface.carrier).surjective _

/-- A weighted bordism as an official extended bordism: the same manifold with the same weight. -/
def toOfficial (x : Canon.WeightedBordism S T) :
    BordismB.ExtendedBordismB (BordismB.ExtendedSurface.ofOther S)
      (BordismB.ExtendedSurface.ofOther T) where
  toBordismB := BordismB.ofOther x.bordism
  weight := x.weight

/-- The bordism of a weighted bordism is equivalent to the copy of the official one. -/
theorem isEquivalent_toOther_toOfficial (x : Canon.WeightedBordism S T) :
    x.bordism.IsEquivalent (toOfficial x).toBordismB.toOther :=
  BordismB.isEquivalent_toOther_ofOther (S := .ofOther S.surface) (T := .ofOther T.surface)
    x.bordism

/-- The subspace carried back through a bordism of surfaces is the official one. -/
theorem pullLagrangian_ofOther {X Y : Canon.ClosedOrientedManifold 2} (W : Canon.Bordism X Y)
    (L : Submodule ℝ (Canon.RealFirstCohomology Y.carrier)) :
    (W.pullLagrangian L).comap (otherRealCohomologyEquiv X.carrier).toLinearMap =
      (BordismB.ofOther (S := .ofOther X) (T := .ofOther Y) W).pullLagrangian
        (L.comap (otherRealCohomologyEquiv Y.carrier).toLinearMap) := by
  have h := BordismB.map_pullLagrangian_other
    (BordismB.ofOther (S := .ofOther X) (T := .ofOther Y) W)
    (L.comap (otherRealCohomologyEquiv Y.carrier).toLinearMap)
  rw [Submodule.map_comap_eq_of_surjective (otherRealCohomologyEquiv Y.carrier).surjective] at h
  have h' : (BordismB.ofOther (S := .ofOther X) (T := .ofOther Y) W).toOther.pullLagrangian L =
    W.pullLagrangian L := rfl
  rw [← h', ← h]
  exact Submodule.comap_map_eq_of_injective (otherRealCohomologyEquiv X.carrier).injective _

/-- **The composite of two weighted bordisms is an official gluing of them**: for the inclusions of
the two pieces it satisfies the recognition principle, and its weight is the corrected sum. -/
theorem exists_isGluing_comp (x : Canon.WeightedBordism S T) (y : Canon.WeightedBordism T U) :
    ∃ j₁ j₂, (toOfficial x).IsGluing (toOfficial y) (toOfficial (x.comp y)) j₁ j₂ := by
  obtain ⟨X, j₁, j₂, h⟩ := BordismB.exists_isGluing (toOfficial x).toBordismB
    (toOfficial y).toBordismB
  obtain ⟨φ, hφ, hin, hout, -, -⟩ := h.exists_toOtherDiffeomorph
  have e₁ : ((toOfficial x).toBordismB.toOther.comp (toOfficial y).toBordismB.toOther).IsEquivalent
      X.toOther := ⟨φ, hφ, hin, hout⟩
  have e₂ : (x.bordism.comp y.bordism).IsEquivalent
      ((toOfficial x).toBordismB.toOther.comp (toOfficial y).toBordismB.toOther) :=
    Canon.Bordism.comp_congr (isEquivalent_toOther_toOfficial x) (isEquivalent_toOther_toOfficial y)
  have e₃ : (x.bordism.comp y.bordism).IsEquivalent (toOfficial (x.comp y)).toBordismB.toOther :=
    isEquivalent_toOther_toOfficial (x.comp y)
  obtain ⟨ψ, hψ, hψin, hψout⟩ := equiv_of_isEquivalent_toOther ((e₁.symm.trans e₂.symm).trans e₃)
  refine ⟨ψ ∘ j₁, ψ ∘ j₂, h.of_equiv_target ψ hψ hψin hψout, _,
    (BordismB.ExtendedSurface.ofOther T).surface.isIntersectionForm_otherCupForm, ?_⟩
  rw [BordismB.ClosedOrientedManifold.maslovIndex_other _
    (BordismB.ClosedOrientedManifold.isIntersectionForm_otherCupForm _),
    BordismB.map_pushLagrangian_other, BordismB.map_pullLagrangian_other,
    map_lagrangian_ofOther, map_lagrangian_ofOther, map_lagrangian_ofOther]
  rfl

/-- The cylinder of a diffeomorphism of closed surfaces is equivalent to the copy of the official
cylinder, entered through the diffeomorphism. -/
theorem cylinder_isEquivalent_relabelIn {M N : BordismB.ClosedOrientedManifold 2}
    (f : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.carrier) (hf : M.orientation.Preserves N.orientation f) :
    (Canon.Bordism.cylinder (X := M.toOther) (Y := N.toOther) f
      ((Manifold.Orientation.preserves_toOther_iff _ _ _).2 hf)).IsEquivalent
        ((BordismB.cylinder N).relabelIn f hf).toOther :=
  ⟨(BordismB.mappingCylinderCopyDiffeomorph f hf).symm,
    (BordismB.isOrientationPreserving_mappingCylinderCopyDiffeomorph f hf).symm_diffeomorph,
    fun x => (BordismB.eventually_halfLineCoord_le x).mono fun p hp =>
      (BordismB.mappingCylinderCopyDiffeomorph f hf).symm_apply_eq.2
        (BordismB.mappingCylinderCopyDiffeomorph_inCollar f hf p hp).symm,
    fun x => (BordismB.eventually_halfLineCoord_le x).mono fun p hp =>
      (BordismB.mappingCylinderCopyDiffeomorph f hf).symm_apply_eq.2
        (BordismB.mappingCylinderCopyDiffeomorph_outCollar f hf p hp).symm⟩

/-- **The cylinder of a diffeomorphism of surfaces is the official mapping cylinder**: the bordisms
are equivalent and the weights agree. -/
theorem cylinder_equiv_mappingCylinder
    (φ : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hφ : Canon.IsOrientationPreserving S.surface.orientation T.surface.orientation φ) :
    (toOfficial (Canon.WeightedBordism.cylinder φ hφ)).toBordismB.Equiv
        (BordismB.ExtendedBordismB.mappingCylinder (S := .ofOther S) (S' := .ofOther T) φ
          ((Manifold.Orientation.preserves_toOther_iff _ _ _).1 hφ)).toBordismB ∧
      (toOfficial (Canon.WeightedBordism.cylinder φ hφ)).weight =
        (BordismB.ExtendedBordismB.mappingCylinder (S := .ofOther S) (S' := .ofOther T) φ
          ((Manifold.Orientation.preserves_toOther_iff _ _ _).1 hφ)).weight :=
  ⟨equiv_of_isEquivalent_toOther
    ((isEquivalent_toOther_toOfficial (Canon.WeightedBordism.cylinder φ hφ)).symm.trans
      (cylinder_isEquivalent_relabelIn (M := .ofOther S.surface) (N := .ofOther T.surface) φ
        ((Manifold.Orientation.preserves_toOther_iff _ _ _).1 hφ))), rfl⟩

end Published3.Links.WeightedBordism
