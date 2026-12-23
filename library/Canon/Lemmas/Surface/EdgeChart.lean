/-
Half-planes along the boundary edges of a surface.
-/
import Canon.Lemmas.Checks.Skein.BoundaryEdges
import Canon.Lemmas.Manifold.OneManifold.OpenLine
import Canon.Lemmas.Manifold.OpenBoundaryCollar
import Canon.Lemmas.Manifold.Orientation.BoundaryCurve
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Skein.MirrorArc
import Canon.Lemmas.Surface.HalfPlanesGluing

/-!
# Half-planes along boundary edges

A component of the boundary of an oriented surface that is not compact is a line.  With a collar of
the boundary it becomes the boundary line of an embedded half-plane.

## Main results

* `Surface.exists_boundaryLine`: the component is a line.
* `Surface.exists_edgeChart`: the half-planes.
-/

open Set Function Topology Module TopologicalSpace
open scoped Manifold ContDiff

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [SigmaCompactSpace S]

/-- A component of the boundary of an oriented surface that is not compact is a line. -/
theorem exists_boundaryLine (o : Manifold.Orientation (𝓡∂ 2) S) {x : S}
    (hx : x ∈ (𝓡∂ 2).boundary S)
    (hnc : ¬ IsCompact (connectedComponentIn ((𝓡∂ 2).boundary S) x)) :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary S) :=
      Manifold.BoundaryChart.boundaryChartedSpace 2 S
    ∃ σ : ℝ → (𝓡∂ 2).boundary S, IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ σ ∧ Injective σ ∧
      range (fun t => (σ t : S)) = connectedComponentIn ((𝓡∂ 2).boundary S) x := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary S) :=
    Manifold.BoundaryChart.boundaryChartedSpace 2 S
  have : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary S) := Manifold.BoundaryChart.isManifold_boundary 2 S
  have : LocallyConnectedSpace ((𝓡∂ 2).boundary S) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) _
  obtain ⟨oM, -⟩ := Manifold.exists_orientation_boundary_reverses o
  let U : Opens ((𝓡∂ 2).boundary S) := ⟨connectedComponent ⟨x, hx⟩, isOpen_connectedComponent⟩
  have hU : Subtype.val '' (U : Set ((𝓡∂ 2).boundary S)) =
      connectedComponentIn ((𝓡∂ 2).boundary S) x := (connectedComponentIn_eq_image hx).symm
  have : ConnectedSpace U := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have : NoncompactSpace U := not_compactSpace_iff.1 fun h => hnc (hU ▸
    (isCompact_iff_compactSpace.2 h).image continuous_subtype_val)
  have : SigmaCompactSpace ((𝓡∂ 2).boundary S) :=
    ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)).sigmaCompactSpace
  have : SigmaCompactSpace U :=
    (isClosed_connectedComponent (x := (⟨x, hx⟩ : (𝓡∂ 2).boundary S))).sigmaCompactSpace
  obtain ⟨σ, hσ, hσb, hσd⟩ := Manifold.exists_line_of_noncompact (by simp) (oM.restrictOpens U)
  refine ⟨fun t => σ t, fun t => ?_, Subtype.val_injective.comp hσb.1, ?_⟩
  · exact (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (.of_forall hσ) (hσd t)).comp
      (hg := Manifold.isLocalDiffeomorph_subtype_val U (σ t))
  · rw [← hU, show (fun t => ((σ t : (𝓡∂ 2).boundary S) : S)) =
      Subtype.val ∘ Subtype.val ∘ σ from rfl, range_comp, range_comp, hσb.2.range_eq, image_univ,
      Subtype.range_coe]

omit [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [SigmaCompactSpace S] in
/-- A half-plane in an oriented surface carries the standard orientation after a reflection, if
need be. -/
theorem exists_reflection_preserves [IsManifold (𝓡∂ 2) 1 S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (w : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))))
    {φ : EuclideanHalfSpace 2 → S} (hφ : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ φ) :
    ∃ m : EuclideanHalfSpace 2 ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ EuclideanHalfSpace 2,
      (∀ p, (m p).1 0 = p.1 0) ∧ (Manifold.Orientation.ofModel (𝓡∂ 2) w).Preserves o (φ ∘ m) := by
  have : PreconnectedSpace (EuclideanHalfSpace 2) := inferInstance
  have key : ∀ o' : Manifold.Orientation (𝓡∂ 2) S,
      (Manifold.Orientation.ofModel (𝓡∂ 2) w).PreservesAt o' φ HalfPlanes.origin →
      (Manifold.Orientation.ofModel (𝓡∂ 2) w).Preserves o' φ := fun o' h p =>
    h.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
      (fun q _ => hφ q) (mem_univ _) (mem_univ _)
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.ofModel (𝓡∂ 2) w) o
    ((hφ HalfPlanes.origin).mfderivToContinuousLinearEquiv (by simp)).bijective with h | h
  · exact ⟨Diffeomorph.refl _ _ _, fun p => rfl, key o h⟩
  · refine ⟨⟨⟨Skein.mirror, Skein.mirror, Skein.mirror_mirror, Skein.mirror_mirror⟩,
      Skein.contMDiff_mirror, Skein.contMDiff_mirror⟩, Skein.mirror_val_zero, fun p => ?_⟩
    refine Manifold.Orientation.PreservesAt.comp (g := φ) (f := Skein.mirror) ?_
      (Skein.preserves_neg_mirror w p) (hφ.contMDiff.mdifferentiable (by simp) _)
      (Skein.contMDiff_mirror.mdifferentiable (by simp) _)
    exact (key (-o) h (Skein.mirror p)).of_neg_right

/-- **The half-planes along boundary edges.**  Along different components of the boundary of an
oriented surface that are not compact there are disjoint half-planes.  They preserve orientation,
their boundary lines are the components, and in each of them the strips along the boundary are
closed in the surface. -/
theorem exists_edgeChart (o : Manifold.Orientation (𝓡∂ 2) S)
    (w : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))))
    {ι : Type*} {x : ι → S} (hx : ∀ i, x i ∈ (𝓡∂ 2).boundary S)
    (hnc : ∀ i, ¬ IsCompact (connectedComponentIn ((𝓡∂ 2).boundary S) (x i)))
    (hne : Pairwise fun i j => connectedComponentIn ((𝓡∂ 2).boundary S) (x i) ≠
      connectedComponentIn ((𝓡∂ 2).boundary S) (x j)) :
    ∃ ψ : ι → EuclideanHalfSpace 2 → S, (∀ i, IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (ψ i)) ∧
      (∀ i, (Manifold.Orientation.ofModel (𝓡∂ 2) w).Preserves o (ψ i)) ∧
      (∀ i j p q, ψ i p = ψ j q → i = j ∧ p = q) ∧
      (∀ i, ψ i '' {p | p.1 0 = 0} = connectedComponentIn ((𝓡∂ 2).boundary S) (x i)) ∧
      ∀ i (r : ℝ), IsClosed (ψ i '' {p | p.1 0 ≤ r}) := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary S) :=
    Manifold.BoundaryChart.boundaryChartedSpace 2 S
  have : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary S) := Manifold.BoundaryChart.isManifold_boundary 2 S
  have : LocallyConnectedSpace ((𝓡∂ 2).boundary S) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) _
  obtain ⟨c, hc, hce, hc0, hcr⟩ := Manifold.exists_closedCollar_boundary (m := 1) (W := S)
  choose σ hσ hσi hσr using fun i => exists_boundaryLine o (hx i) (hnc i)
  let φ : ι → EuclideanHalfSpace 2 → S := fun i p =>
    c (Prod.map id (σ i) (Checks.BoundaryEdges.halfPlaneProd p))
  have hcomp : ∀ i, range (σ i) = connectedComponent (⟨x i, hx i⟩ : (𝓡∂ 2).boundary S) := fun i =>
    Subtype.val_injective.image_injective (by
      rw [← range_comp, ← connectedComponentIn_eq_image (hx i)]
      exact hσr i)
  have hφ : ∀ i, IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (φ i) := fun i p =>
    ((Checks.BoundaryEdges.halfPlaneProd.isLocalDiffeomorph p).comp
      (hg := (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph.prodMap (hσ i)
        _)).comp (hg := hc _)
  have hinj : ∀ i j p q, φ i p = φ j q → i = j ∧ p = q := fun i j p q h => by
    have h1 := hce.injective h
    have h2 : σ i (Checks.BoundaryEdges.halfPlaneProd p).2 =
      σ j (Checks.BoundaryEdges.halfPlaneProd q).2 := congrArg Prod.snd h1
    have h3 : (Prod.map id (σ i) (Checks.BoundaryEdges.halfPlaneProd p)).1 =
      (Prod.map id (σ j) (Checks.BoundaryEdges.halfPlaneProd q)).1 := congrArg Prod.fst h1
    obtain rfl : i = j := by
      by_contra hij
      refine hne hij ?_
      rw [connectedComponentIn_eq_image (hx i), connectedComponentIn_eq_image (hx j)]
      have hi := hcomp i ▸ mem_range_self (f := σ i) (Checks.BoundaryEdges.halfPlaneProd p).2
      have hj := hcomp j ▸ mem_range_self (f := σ j) (Checks.BoundaryEdges.halfPlaneProd q).2
      rw [connectedComponent_eq hi, connectedComponent_eq hj, h2]
    exact ⟨rfl, Checks.BoundaryEdges.halfPlaneProd.injective (Prod.ext h3 (hσi i h2))⟩
  have hφ0 : ∀ i (p : EuclideanHalfSpace 2), p.1 0 = 0 → φ i p = σ i (p.1 1) := fun i p hp => by
    have h1 : Prod.map id (σ i) (Checks.BoundaryEdges.halfPlaneProd p) =
        (Manifold.halfLineMk 0, σ i (p.1 1)) :=
      Prod.ext (Manifold.halfLine_ext (hp.trans (by simp))) rfl
    exact (congrArg c h1).trans (hc0 _)
  have hline : ∀ i, φ i '' {p | p.1 0 = 0} = connectedComponentIn ((𝓡∂ 2).boundary S) (x i) :=
    fun i => by
      rw [← hσr i]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨p, hp, rfl⟩
        exact ⟨p.1 1, (hφ0 i p hp).symm⟩
      · rintro _ ⟨t, rfl⟩
        exact ⟨⟨!₂[0, t], by simp⟩, by simp, (hφ0 i _ (by simp)).trans (by simp)⟩
  have hclosed : ∀ i (r : ℝ), IsClosed (φ i '' {p | p.1 0 ≤ r}) := fun i r => by
    have h1 : φ i '' {p | p.1 0 ≤ r} =
        c '' {p | Manifold.halfLineCoord p.1 ≤ r} \ c '' (univ ×ˢ (range (σ i))ᶜ) := by
      rw [← image_sdiff hce.injective]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨p, hp, rfl⟩
        exact ⟨_, ⟨hp, fun h => h.2 (mem_range_self _)⟩, rfl⟩
      · rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
        obtain ⟨t, rfl⟩ : b ∈ range (σ i) := by
          by_contra h
          exact hb ⟨mem_univ _, h⟩
        obtain ⟨q, hq⟩ := Checks.BoundaryEdges.halfPlaneProd.surjective (a, t)
        obtain rfl : (Checks.BoundaryEdges.halfPlaneProd q).1 = a := congrArg Prod.fst hq
        exact ⟨q, ha, congrArg (fun z => c (Prod.map id (σ i) z)) hq⟩
    rw [h1]
    refine (hcr r).sdiff (hce.isOpenMap _ (isOpen_univ.prod ?_))
    rw [isOpen_compl_iff, hcomp i]
    exact isClosed_connectedComponent
  choose m hm hmo using fun i => exists_reflection_preserves o w (hφ i)
  have hm' : ∀ i (P : ℝ → Prop), m i '' {p | P (p.1 0)} = {p | P (p.1 0)} := fun i P => by
    refine Subset.antisymm ?_ fun q hq => ⟨(m i).symm q, ?_, (m i).apply_symm_apply q⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact (congrArg P (hm i p)).mpr hp
    · refine (congrArg P ?_).mpr hq
      rw [← hm i, (m i).apply_symm_apply]
  refine ⟨fun i => φ i ∘ m i, fun i p => ((m i).isLocalDiffeomorph p).comp (hg := hφ i _), hmo,
    fun i j p q h => ?_, fun i => ?_, fun i r => ?_⟩
  · obtain ⟨rfl, h1⟩ := hinj i j _ _ h
    exact ⟨rfl, (m i).injective h1⟩
  · rw [image_comp, hm' i fun s => s = 0, hline i]
  · rw [image_comp, hm' i fun s => s ≤ r]
    exact hclosed i r

end Surface
