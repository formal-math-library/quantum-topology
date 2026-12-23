import Canon.Other.Proofs.Lemmas.Manifold.Descent
import Canon.Other.Proofs.Lemmas.Manifold.OpensVal
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Manifold.Oriented
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Separation.Hausdorff

/-!
# Closed surfaces glued from a plane region

An open subset of the plane is folded up by a smooth orientation-preserving involution of an open
part of it, which moves every point by at least a fixed distance. If the graph of the involution
is closed in the square of the region and a compact part meets every class, the quotient is a
closed oriented surface, and the folding map is an orientation-preserving local diffeomorphism.

## Main definitions

* `Canon.InvolutionGluing`: the region, the involution and their properties;
* `Canon.InvolutionGluing.surface`: the closed oriented surface;
* `Canon.InvolutionGluing.fold`: the map of the region onto it.
-/

noncomputable section

open Set Filter Function TopologicalSpace Module
open scoped Manifold Topology ContDiff

namespace Canon

/-- Data for folding a plane region into a closed oriented surface by an involution of an open
part of it. -/
structure InvolutionGluing where
  /-- The region of the plane. -/
  domain : Opens (EuclideanSpace ℝ (Fin 2))
  /-- The part that is identified with itself. -/
  overlap : Set (EuclideanSpace ℝ (Fin 2))
  /-- The identifying involution. -/
  flip : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  /-- A compact part of the region that meets every class. -/
  core : Set (EuclideanSpace ℝ (Fin 2))
  isOpen_overlap : IsOpen overlap
  overlap_subset : overlap ⊆ domain
  mapsTo_flip : MapsTo flip overlap overlap
  flip_flip : ∀ z ∈ overlap, flip (flip z) = z
  contDiffOn_flip : ContDiffOn ℝ ∞ flip overlap
  det_pos : ∀ z ∈ overlap, 0 < LinearMap.det (fderiv ℝ flip z).toLinearMap
  exists_gap : ∃ δ > 0, ∀ z ∈ overlap, δ ≤ dist z (flip z)
  isClosed_graph : IsClosed {p : domain × domain |
    (p.1 : EuclideanSpace ℝ (Fin 2)) ∈ overlap ∧ flip p.1 = p.2}
  isCompact_core : IsCompact core
  core_subset : core ⊆ domain
  covers : ∀ z ∈ domain, z ∈ core ∨ z ∈ overlap ∧ flip z ∈ core

namespace InvolutionGluing

variable (P : InvolutionGluing)

/-- Two points of the region are identified when they are equal or exchanged by the involution. -/
def setoid : Setoid P.domain where
  r a b := a = b ∨ (a : EuclideanSpace ℝ (Fin 2)) ∈ P.overlap ∧ P.flip a = b
  iseqv := by
    refine ⟨fun a => .inl rfl, ?_, ?_⟩
    · rintro a b (rfl | ⟨ha, hab⟩)
      · exact .inl rfl
      · exact .inr ⟨hab ▸ P.mapsTo_flip ha, by rw [← hab, P.flip_flip _ ha]⟩
    · rintro a b c (rfl | ⟨ha, hab⟩) hbc
      · exact hbc
      rcases hbc with rfl | ⟨-, hbc⟩
      · exact .inr ⟨ha, hab⟩
      · exact .inl (Subtype.ext (by rw [← hbc, ← hab, P.flip_flip _ ha]))

/-- The glued space. -/
abbrev Space : Type := Quotient P.setoid

/-- The map of the region onto the glued space. -/
def fold (a : P.domain) : P.Space := Quotient.mk P.setoid a

/-- The folding map is onto. -/
theorem surjective_fold : Surjective P.fold := Quotient.mk_surjective

/-- Two points have the same image exactly when they are equal or exchanged by the involution. -/
theorem fold_eq_fold_iff {a b : P.domain} : P.fold a = P.fold b ↔
    a = b ∨ (a : EuclideanSpace ℝ (Fin 2)) ∈ P.overlap ∧ P.flip a = b :=
  Quotient.eq

/-- The folding map is continuous. -/
theorem continuous_fold : Continuous P.fold := continuous_quotient_mk'

/-- The folding map is open. -/
theorem isOpenMap_fold : IsOpenMap P.fold := fun W hW => by
  rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hW
  have h : P.fold ⁻¹' (P.fold '' (Subtype.val ⁻¹' V)) = (Subtype.val : P.domain → _) ⁻¹'
      (V ∪ (P.overlap ∩ P.flip ⁻¹' V)) := by
    ext a
    constructor
    · rintro ⟨b, hb, hba⟩
      rcases P.fold_eq_fold_iff.1 hba.symm with rfl | ⟨ha, hab⟩
      · exact .inl hb
      · exact .inr ⟨ha, show P.flip a ∈ V from hab ▸ hb⟩
    · rintro (ha | ⟨ha, haV⟩)
      · exact ⟨a, ha, rfl⟩
      · exact ⟨⟨P.flip a, P.overlap_subset (P.mapsTo_flip ha)⟩, haV,
          (P.fold_eq_fold_iff.2 (.inr ⟨ha, rfl⟩)).symm⟩
  exact h ▸ (hV.union (P.contDiffOn_flip.continuousOn.isOpen_inter_preimage P.isOpen_overlap
    hV)).preimage continuous_subtype_val

/-- The folding map is injective on small balls, so it is a local homeomorphism. -/
theorem isLocalHomeomorph_fold : IsLocalHomeomorph P.fold := by
  obtain ⟨δ, hδ, hgap⟩ := P.exists_gap
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun a => ?_
  refine ⟨Metric.ball a (δ / 2), Metric.ball_mem_nhds _ (half_pos hδ),
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (P.continuous_fold.comp continuous_subtype_val) ?_
      (P.isOpenMap_fold.comp Metric.isOpen_ball.isOpenMap_subtype_val)⟩
  rintro ⟨b, hb⟩ ⟨c, hc⟩ h
  rcases P.fold_eq_fold_iff.1 h with h | ⟨hbA, hbc⟩
  · exact Subtype.ext h
  · rw [Metric.mem_ball, Subtype.dist_eq] at hb hc
    have := hgap _ hbA
    rw [hbc] at this
    linarith [dist_triangle_right (b : EuclideanSpace ℝ (Fin 2)) c a]

instance : T2Space P.Space := by
  refine (t2Space_iff_of_isOpenQuotientMap
    ⟨P.surjective_fold, P.continuous_fold, P.isOpenMap_fold⟩).2 ?_
  simp only [P.fold_eq_fold_iff]
  exact isClosed_diagonal.union P.isClosed_graph

instance : CompactSpace P.Space := by
  refine ⟨?_⟩
  have h : (univ : Set P.Space) = P.fold '' (Subtype.val ⁻¹' P.core) := by
    refine (eq_univ_of_forall fun q => ?_).symm
    obtain ⟨a, rfl⟩ := P.surjective_fold q
    rcases P.covers _ a.2 with h | ⟨h, h'⟩
    · exact ⟨a, h, rfl⟩
    · exact ⟨⟨_, P.overlap_subset (P.mapsTo_flip h)⟩, h',
        (P.fold_eq_fold_iff.2 (.inr ⟨h, rfl⟩)).symm⟩
  rw [h]
  refine (Topology.IsInducing.subtypeVal.isCompact_preimage' P.isCompact_core ?_).image
    P.continuous_fold
  simpa using P.core_subset

/-- The involution is a local diffeomorphism on the overlap. -/
theorem isLocalDiffeomorphAt_flip {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ P.overlap) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ P.flip z :=
  ⟨{ toFun := P.flip
     invFun := P.flip
     source := P.overlap
     target := P.overlap
     map_source' := P.mapsTo_flip
     map_target' := P.mapsTo_flip
     left_inv' := P.flip_flip
     right_inv' := P.flip_flip
     open_source := P.isOpen_overlap
     open_target := P.isOpen_overlap
     contMDiffOn_toFun := P.contDiffOn_flip.contMDiffOn
     contMDiffOn_invFun := P.contDiffOn_flip.contMDiffOn }, hz, fun _ _ => rfl⟩

/-- The orientation of the region as a part of the plane. -/
def domainOrientation : ManifoldOrientation (𝓡 2) P.domain :=
  (standardOrientation 2).restrict P.domain

/-- Near a point of the overlap the involution gives a lift of the folding map that preserves
orientations. -/
theorem exists_flipLift {a b : P.domain} (ha : (a : EuclideanSpace ℝ (Fin 2)) ∈ P.overlap)
    (hab : P.flip a = b) : ∃ g : P.domain → P.domain,
      ContMDiffAt (𝓡 2) (𝓡 2) ∞ g a ∧ g a = b ∧ P.fold ∘ g =ᶠ[𝓝 a] P.fold ∧
      PreservesOrientationAt P.domainOrientation P.domainOrientation g a := by
  have hv : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (Subtype.val : P.domain → _) a :=
    P.domain.isLocalDiffeomorph_val a
  obtain ⟨g₀, hg₀, hg₀a, hg₀e⟩ :=
    P.domain.exists_isLocalDiffeomorphAt_lift (u := b) (P.isLocalDiffeomorphAt_flip ha) hab
  set g : P.domain → P.domain := g₀ ∘ Subtype.val
  have hgs : ContMDiffAt (𝓡 2) (𝓡 2) ∞ g a := hg₀.contMDiffAt.comp a hv.contMDiffAt
  have he : Subtype.val ∘ g =ᶠ[𝓝 a] P.flip ∘ Subtype.val :=
    continuous_subtype_val.continuousAt.eventually hg₀e
  refine ⟨g, hgs, hg₀a, ?_, ?_⟩
  · filter_upwards [he, continuous_subtype_val.continuousAt.preimage_mem_nhds
      (P.isOpen_overlap.mem_nhds ha)] with c hc hcA
    exact (P.fold_eq_fold_iff.2 (.inr ⟨hcA, hc.symm⟩)).symm
  · have h₁ : differential (𝓡 2) (𝓡 2) g a = fderiv ℝ P.flip a := by
      have hd₁ : differential (𝓡 2) (𝓡 2) (Subtype.val ∘ g) a = differential (𝓡 2) (𝓡 2) g a := by
        rw [differential_comp (contMDiff_subtype_val (n := ∞) |>.mdifferentiableAt (by simp))
          (hgs.mdifferentiableAt (by simp))]
        exact (congrArg (fun A : _ →L[ℝ] _ => A.comp _) (mfderiv_opens_val P.domain (g a))).trans
          (ContinuousLinearMap.id_comp _)
      have hd₂ : differential (𝓡 2) (𝓡 2) (P.flip ∘ Subtype.val) a = fderiv ℝ P.flip a := by
        rw [differential_comp ((P.isLocalDiffeomorphAt_flip ha).mdifferentiableAt (by simp))
          (hv.mdifferentiableAt (by simp))]
        refine (congrArg₂ ContinuousLinearMap.comp (mfderiv_eq_fderiv (f := P.flip))
          (mfderiv_opens_val P.domain a)).trans (ContinuousLinearMap.comp_id _)
      rw [← hd₁, ← hd₂]
      exact he.mfderiv_eq
    have ho : ∀ c : P.domain, P.domainOrientation.orient c = euclideanOrientation 2 :=
      ManifoldOrientation.restrict_ofVectorSpace_orient _ _
    unfold PreservesOrientationAt
    rw [h₁, ho, ho]
    exact (preservesOrientation_self_iff_det_pos _ _).2 (P.det_pos _ ha)

/-- Points with one image are joined by smooth lifts of the folding map. -/
theorem hasSmoothLifts_fold : HasSmoothLifts (𝓡 2) ∞ P.fold := fun u v h => by
  rcases P.fold_eq_fold_iff.1 h with rfl | ⟨hu, huv⟩
  · exact ⟨id, contMDiffAt_id, rfl, .rfl⟩
  · obtain ⟨g, hg, hgu, hgf, -⟩ := P.exists_flipLift hu huv
    exact ⟨g, hg, hgu, hgf⟩

instance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) P.Space :=
  P.isLocalHomeomorph_fold.chartedSpace P.surjective_fold

instance : IsManifold (𝓡 2) ∞ P.Space :=
  P.hasSmoothLifts_fold.isManifold P.isLocalHomeomorph_fold P.surjective_fold

/-- The folding map is a local diffeomorphism. -/
theorem isLocalDiffeomorph_fold : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ P.fold :=
  P.hasSmoothLifts_fold.isLocalDiffeomorph P.isLocalHomeomorph_fold P.surjective_fold

/-- The folding map is smooth. -/
theorem contMDiff_fold : ContMDiff (𝓡 2) (𝓡 2) ∞ P.fold := fun a =>
  (P.isLocalDiffeomorph_fold a).contMDiffAt

/-- The orientation carried from the plane to the glued space. -/
def pushedOrientation (q : P.Space) :
    Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
  pushOrientation (LinearEquiv.ofBijective
    (differential (𝓡 2) (𝓡 2) P.fold (surjInv P.surjective_fold q)).toLinearMap
    (bijective_differential (P.isLocalDiffeomorph_fold _) (by simp)))
    (P.domainOrientation.orient (surjInv P.surjective_fold q))

/-- At each point the folding map carries the orientation of the plane to the chosen one. -/
theorem preservesOrientation_fold (a : P.domain) :
    PreservesOrientation (differential (𝓡 2) (𝓡 2) P.fold a).toLinearMap
      (P.domainOrientation.orient a) (P.pushedOrientation (P.fold a)) := by
  set b := surjInv P.surjective_fold (P.fold a)
  have hb : P.fold b = P.fold a := surjInv_eq P.surjective_fold _
  have h₀ : PreservesOrientation (differential (𝓡 2) (𝓡 2) P.fold b).toLinearMap
      (P.domainOrientation.orient b) (P.pushedOrientation (P.fold a)) :=
        preservesOrientation_push _ _
  rcases P.fold_eq_fold_iff.1 hb.symm with h | ⟨ha, hab⟩
  · rwa [← h] at h₀
  · obtain ⟨g, hg, hga, hgf, hgo⟩ := P.exists_flipLift ha hab
    have hd : differential (𝓡 2) (𝓡 2) P.fold a =
        (differential (𝓡 2) (𝓡 2) P.fold b).comp (differential (𝓡 2) (𝓡 2) g a) := by
      have h₁ : differential (𝓡 2) (𝓡 2) (P.fold ∘ g) a = differential (𝓡 2) (𝓡 2) P.fold a :=
        hgf.mfderiv_eq
      rw [← h₁, differential_comp (P.contMDiff_fold.mdifferentiableAt (by simp))
        (hg.mdifferentiableAt (by simp)), hga]
    rw [hd]
    unfold PreservesOrientationAt at hgo
    rw [hga] at hgo
    exact hgo.comp h₀

/-- The closed oriented surface. -/
@[reducible]
def surface : ClosedOrientedManifold 2 where
  carrier := P.Space
  orientation := ManifoldOrientation.ofMap (M := P.domain) P.pushedOrientation fun q => by
    obtain ⟨a, rfl⟩ := P.surjective_fold q
    exact ⟨P.domainOrientation, P.fold, a, rfl,
      (P.contMDiff_fold.of_le (by simp)).contMDiffAt,
      P.isOpenMap_fold.nhds_le a, .of_forall P.preservesOrientation_fold⟩

/-- The folding map preserves orientations. -/
theorem isOrientationPreserving_fold :
    IsOrientationPreserving P.domainOrientation P.surface.orientation P.fold :=
  P.preservesOrientation_fold

end InvolutionGluing

end Canon

end
