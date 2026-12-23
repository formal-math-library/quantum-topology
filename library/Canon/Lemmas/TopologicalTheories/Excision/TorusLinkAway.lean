/-
An excision with a link, in a component away from the tori.
-/
import Canon.Lemmas.TopologicalTheories.Excision.TorusAway
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# A link away from the tori

The excision from three three-tori to two in which the third three-torus carries a knot instead of
a circle of `ω`: the circle where its first two angles vanish.  The non-integral condition then
holds there by a torus that meets the link once.
-/

noncomputable section

namespace FarTopology.Excision.TorusModel

open scoped Manifold ContDiff Topology
open Set Filter Topology
open InstantonWeb

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ finrank_real_complex_fact'
attribute [local instance] isManifold_pair_one isManifold_pair
attribute [local instance] isManifold_triple_one isManifold_triple

/-- The circle where the first two angles vanish, in the last summand, is a smooth link. -/
theorem isSmoothLink_inr_axis {A : Type} [TopologicalSpace A] [T2Space A]
    [ChartedSpace (Coord 3) A] [IsManifold (𝓡 3) ∞ A] :
    InstantonFloer.IsSmoothLink (Sum.inr '' axis : Set (A ⊕ Torus)) := by
  let f : Circle → A ⊕ Torus := fun u => Sum.inr (mk 1 1 u)
  let g : A ⊕ Torus → Circle := Sum.elim (fun _ => 1) fun p => (angles p).2.2
  have hg : ContMDiff (𝓡 3) (𝓡 1) ∞ g := contMDiff_const.sumElim contMDiff_angle_three
  have hgf : g ∘ f = id := funext fun u => by simp [g, f, angles_mk]
  have hf : ContMDiff (𝓡 1) (𝓡 3) ∞ f := fun u =>
    ContMDiffAt.comp u (ContMDiff.inr (mk 1 1 u))
      (contMDiff_mk contMDiffAt_const contMDiffAt_const contMDiffAt_id)
  have hinj : Function.Injective f :=
    Function.LeftInverse.injective (g := g) (congrFun hgf)
  refine ⟨1, fun _ => f, fun _ => Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) hf hinj
    fun u v w h => ?_, fun i j hij => absurd (Subsingleton.elim i j) hij, ?_⟩
  · have hd : (mfderiv (𝓡 3) (𝓡 1) g (f u)).comp (mfderiv (𝓡 1) (𝓡 3) f u) =
        ContinuousLinearMap.id ℝ _ := by
      rw [← mfderiv_comp u ((hg _).mdifferentiableAt (by simp))
        ((hf u).mdifferentiableAt (by simp)), hgf]
      exact mfderiv_id
    exact (DFunLike.congr_fun hd v).symm.trans
      ((congrArg (mfderiv (𝓡 3) (𝓡 1) g (f u)) h).trans (DFunLike.congr_fun hd w))
  · rw [iUnion_const]
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨mk 1 1 u, by simp [axis, angles_mk], rfl⟩
    · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
      exact ⟨(angles p).2.2, congrArg Sum.inr (by conv_rhs => rw [← mk_angles p, h1, h2])⟩

/-- A curve in the first summand and a link in the second do not meet. -/
theorem isLinkLocus_inl_inr {A : Type} [TopologicalSpace A] [ChartedSpace (Coord 3) A]
    [IsManifold (𝓡 3) ∞ A] {C : Set A} (hC : InstantonFloer.IsLinkLocus ∅ C) (K : Set Torus) :
    InstantonFloer.IsLinkLocus (Sum.inr '' K : Set (A ⊕ Torus)) (Sum.inl '' C) := by
  have h := isLinkLocus_sum hC (B := Torus) (C' := ∅)
    ⟨isClosed_empty, fun _ hx => absurd hx.1 (notMem_empty _),
      fun _ hx => absurd hx.1 (notMem_empty _)⟩
  simp only [image_empty, union_empty] at h
  refine ⟨h.1, fun x hx => h.2.1 x ⟨hx.1, notMem_empty _⟩, ?_⟩
  rintro _ ⟨⟨a, -, rfl⟩, ⟨b, -, hb⟩⟩
  exact absurd hb Sum.inr_ne_inl

/-- Two three-tori with their circles of `ω`, and a third with a knot. -/
abbrev tripleKnot : TwistedLink where
  Y := Triple
  orientation := pairOrientation.sum orientation
  link := Sum.inr '' axis
  curve := Sum.inl '' pairAxis
  isSmoothLink := isSmoothLink_inr_axis
  isLinkLocus := isLinkLocus_inl_inr isLinkLocus_pairAxis axis

/-- The three-torus that results from the two, with its circle of `ω`, and the one with the
knot. -/
abbrev doubleKnot : TwistedLink where
  Y := Pair
  orientation := orientation.sum orientation
  link := Sum.inr '' axis
  curve := Sum.inl '' axis
  isSmoothLink := isSmoothLink_inr_axis
  isLinkLocus := isLinkLocus_inl_inr isLinkLocus_axis axis

/-- The excision from three three-tori to two that carries the knot along. -/
def knotExample : TorusExcision tripleKnot doubleKnot where
  feet := {(1, 1)}
  collar := awayExample.collar
  collar' := awayExample.collar'
  cut := awayExample.cut
  uncut := awayExample.uncut
  odd_feet := by simp
  isCollarPair := isCollarPair_inl (X' := tripleKnot) isCollarPair_collar Sum.inl
    IsOpenEmbedding.inl ContMDiff.inl (fun y => preservesAt_inl _ _ y)
    (fun y => iff_of_false (by simp) (notMem_empty _)) fun y => by simp
  isCollarPair' := isCollarPair_inl (X' := doubleKnot) isCollarPair_collar' Sum.inl
    IsOpenEmbedding.inl ContMDiff.inl (fun y => preservesAt_inl _ _ y)
    (fun y => iff_of_false (by simp) (notMem_empty _)) fun y => by simp
  contMDiffOn_cut := awayExample.contMDiffOn_cut
  contMDiffOn_uncut := awayExample.contMDiffOn_uncut
  mapsTo_cut := awayExample.mapsTo_cut
  mapsTo_uncut := awayExample.mapsTo_uncut
  uncut_cut := awayExample.uncut_cut
  cut_uncut := awayExample.cut_uncut
  preserves_cut := awayExample.preserves_cut
  preserves_uncut := awayExample.preserves_uncut
  cut_neg := awayExample.cut_neg
  cut_pos := awayExample.cut_pos
  image_link := by
    show Sum.map cut id '' (Sum.inr '' axis) = Sum.inr '' axis
    rw [image_image]
    rfl
  cut_mem_curve_iff := by
    rintro (y | y) hy
    · have h : cut y ∈ axis ↔ y ∈ pairAxis :=
        torusExample.cut_mem_curve_iff y ((notMem_coreTori_inl_iff (Sum.inl y)).1 hy)
      show Sum.inl (cut y) ∈ Sum.inl '' axis ↔ Sum.inl y ∈ Sum.inl '' pairAxis
      simpa using h
    · show Sum.inr y ∈ Sum.inl '' axis ↔ Sum.inr y ∈ Sum.inl '' pairAxis
      simp

/-- The component with the knot misses the tori. -/
theorem disjoint_connectedComponent_knot (p : Torus) :
    Disjoint (connectedComponent (Sum.inr p : Triple)) knotExample.tori :=
  disjoint_connectedComponent_inr p

/-- The non-integral condition holds, there by a torus that meets the knot once. -/
theorem isNonIntegralAway_knotExample : knotExample.IsNonIntegralAway := by
  rintro (y | p) hy
  · exact absurd hy (not_disjoint_connectedComponent_inl y)
  · obtain ⟨S, hS, h⟩ := exists_torus_inr p
    exact ⟨S, hS, Or.inl (h _ fun q => by simp)⟩

end FarTopology.Excision.TorusModel

end
