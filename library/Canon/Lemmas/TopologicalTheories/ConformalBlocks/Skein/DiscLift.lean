/-
Discs of a glued surface over the discs of the surface before glueing.
-/
import Canon.Lemmas.Bordism.GlueingComparison
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.DiscFamily
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Discs through a glueing

Off the seam the collapse of a glueing is a diffeomorphism, so maps into the surface which avoid
the two glued points lift to the glued surface.  In particular discs at all marked points lift to
discs at all marked points of the glued surface.

## Main results

* `BordismB.MarkedSurface.Glueing.isLocalDiffeomorphAt_lift`: lifts of local diffeomorphisms.
* `FarTopology.ConformalBlocks.Skein.exists_liftFamily`: the lifted discs.
-/

open BordismB BordismB.MarkedSurface Set Filter Metric Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace BordismB.MarkedSurface.Glueing

variable {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- The marked point below a marked point of the glued surface. -/
def keep (G : S.Glueing p q c S') (y : S'.points) : S.points :=
  ⟨G.collapse y, ((G.mem_points_iff _).1 y.2).2⟩

/-- Different marked points lie over different marked points. -/
theorem injective_keep (G : S.Glueing p q c S') : Function.Injective G.keep := fun y y' h =>
  Subtype.ext (G.bijOn_collapse.injOn ((G.mem_points_iff _).1 y.2).1
    ((G.mem_points_iff _).1 y'.2).1 (congrArg Subtype.val h))

/-- The marked points of the glued surface lie over all but the glued points. -/
theorem range_keep (G : S.Glueing p q c S') : range G.keep = {p, q}ᶜ := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩ (h | h)
    · exact G.bijOn_collapse.mapsTo ((G.mem_points_iff _).1 y.2).1
        (Or.inl (congrArg Subtype.val h))
    · exact G.collapse_ne_right y (congrArg Subtype.val h)
  · intro hx
    obtain ⟨y, hy, hyx⟩ := G.bijOn_collapse.surjOn
      (show (x : S.surface.carrier) ∈ ({(p : S.surface.carrier), (q : S.surface.carrier)}ᶜ : Set _)
        from fun h => hx (h.imp Subtype.ext fun h => Subtype.ext h))
    exact ⟨⟨y, (G.mem_points_iff y).2 ⟨hy, hyx.symm ▸ x.2⟩⟩, Subtype.ext hyx⟩

/-- Off the seam the collapse is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_collapse (G : S.Glueing p q c S') {y : S'.surface.carrier}
    (hy : y ∉ range G.seam) : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ G.collapse y := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ?_
  · filter_upwards [G.isClosed_range_seam.isOpen_compl.mem_nhds hy] with z hz
    exact G.contMDiffAt_collapse hz
  · obtain ⟨A, hA, -⟩ := G.preservesAt_collapse y hy
    rw [show ⇑(mfderiv (𝓡 2) (𝓡 2) G.collapse y) = ⇑A from funext fun v => (hA v).symm]
    exact A.bijective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **A lift through the collapse of a local diffeomorphism is one**, off the seam. -/
theorem isLocalDiffeomorphAt_lift (G : S.Glueing p q c S') {f : M → S.surface.carrier}
    {g : M → S'.surface.carrier} {x : M} (hf : IsLocalDiffeomorphAt I (𝓡 2) ∞ f x)
    (hg : ∀ᶠ w in 𝓝 x, g w ∉ range G.seam) (hc : ∀ᶠ w in 𝓝 x, G.collapse (g w) = f w) :
    IsLocalDiffeomorphAt I (𝓡 2) ∞ g x := by
  obtain ⟨Φ, hxΦ, hΦ⟩ := G.isLocalDiffeomorphAt_collapse hg.self_of_nhds
  have hsymm : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ Φ.symm (f x) :=
    ⟨Φ.symm, by
      show f x ∈ Φ.target
      rw [← hc.self_of_nhds, hΦ hxΦ]
      exact Φ.map_source' hxΦ, fun _ _ => rfl⟩
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
    (hf.comp (K := 𝓡 2) (P := S'.surface.carrier) hsymm) ?_
  have hV : IsOpen (Φ.source ∩ (range G.seam)ᶜ) :=
    Φ.open_source.inter G.isClosed_range_seam.isOpen_compl
  have hW : Φ '' (Φ.source ∩ (range G.seam)ᶜ) ∈ 𝓝 (f x) := by
    refine (Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hV inter_subset_left).mem_nhds
      ⟨g x, ⟨hxΦ, hg.self_of_nhds⟩, ?_⟩
    exact ((hΦ hxΦ).symm.trans hc.self_of_nhds)
  filter_upwards [hf.contMDiffAt.continuousAt.preimage_mem_nhds hW, hg, hc] with w hw hgw hcw
  obtain ⟨z, hz, hzw⟩ := hw
  refine G.bijOn_collapse.injOn ?_ hgw ?_
  · show Φ.symm (f w) ∉ range G.seam
    rw [← hzw]
    exact fun h => hz.2 ((Φ.left_inv' hz.1) ▸ h)
  · show G.collapse (Φ.symm (f w)) = G.collapse (g w)
    rw [hcw, ← hzw, show Φ.symm (Φ z) = z from Φ.left_inv' hz.1]
    exact hΦ hz.1

end BordismB.MarkedSurface.Glueing

namespace FarTopology.ConformalBlocks.Skein

variable {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- **Discs at all marked points lift through a glueing.** -/
theorem exists_liftFamily (G : S.Glueing p q c S') (D : DiscFamily S) :
    ∃ D' : DiscFamily S', ∀ y z, G.collapse (D'.disc y z) = D.disc (G.keep y) z ∧
      D'.disc y z ∉ range G.seam := by
  have hne : ∀ (y : S'.points) z, D.disc (G.keep y) z ∈
      ({(p : S.surface.carrier), (q : S.surface.carrier)}ᶜ : Set _) := by
    intro y z h
    have hy : G.keep y ∈ ({p, q}ᶜ : Set S.points) := G.range_keep ▸ mem_range_self y
    rcases h with h | h
    · exact hy (Or.inl ((D.isMarkedDisc _).2.2.2.2.2 p ⟨z, h⟩).symm)
    · exact hy (Or.inr ((D.isMarkedDisc _).2.2.2.2.2 q ⟨z, h⟩).symm)
  choose e he hec using fun y z => G.bijOn_collapse.surjOn (hne y z)
  have hloc : ∀ y z, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (e y) z := fun y z =>
    G.isLocalDiffeomorphAt_lift ((D.isMarkedDisc _).2.1 z)
      (Eventually.of_forall fun w => he y w) (Eventually.of_forall fun w => hec y w)
  have he0 : ∀ y : S'.points, e y 0 = y := fun y =>
    G.bijOn_collapse.injOn (he y 0) ((G.mem_points_iff _).1 y.2).1
      ((hec y 0).trans (D.isMarkedDisc _).1)
  have hcomp : ∀ y, G.collapse ∘ e y = D.disc (G.keep y) := fun y => funext (hec y)
  refine ⟨⟨e, fun y => ⟨he0 y, hloc y, fun z w h => (D.isMarkedDisc (G.keep y)).2.2.1 ?_, ?_, ?_,
    fun y' ⟨z, hz⟩ => ?_⟩, fun y y' hy => ?_⟩, fun y z => ⟨hec y z, he y z⟩⟩
  · rw [← hec, ← hec, h]
  · refine Orientation.PreservesAt.of_comp_left (G.preservesAt_collapse _ (he y 0))
      ?_ ((G.contMDiffAt_collapse (he y 0)).mdifferentiableAt (by simp))
      ((hloc y 0).mdifferentiableAt (by simp))
    rw [hcomp]
    exact (D.isMarkedDisc _).2.2.2.1
  · obtain ⟨A, hA, hray⟩ := G.ray_eq y (G.keep y) rfl
    obtain ⟨hv, hv'⟩ := (D.isMarkedDisc (G.keep y)).2.2.2.2.1
    have hd : (A (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (e y) 0 (1 : ℂ) : EuclideanSpace ℝ (Fin 2)) :
        EuclideanSpace ℝ (Fin 2)) =
        mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (D.disc (G.keep y)) 0 (1 : ℂ) := by
      rw [← hcomp, mfderiv_comp _ ((G.contMDiffAt_collapse (he y 0)).mdifferentiableAt (by simp))
        ((hloc y 0).mdifferentiableAt (by simp)), he0]
      exact hA _
    refine ⟨fun h0 => hv ?_, (Module.Ray.map A).injective ?_⟩
    · rw [← hd, h0]
      exact map_zero A
    · rw [hray, ← hv']
      refine (Module.Ray.map_apply (R := ℝ) A _ _).trans ((ray_eq_iff _ _).2 ?_)
      exact hd ▸ SameRay.rfl
  · refine Subtype.ext (G.bijOn_collapse.injOn ((G.mem_points_iff _).1 y'.2).1
      ((G.mem_points_iff _).1 y.2).1 ?_)
    exact congrArg Subtype.val ((D.isMarkedDisc (G.keep y)).2.2.2.2.2 (G.keep y')
      ⟨z, by rw [← hec, hz]; rfl⟩)
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
    exact disjoint_left.1 (D.disjoint (G.injective_keep.ne hy))
      ⟨z, hz, (hec y z).symm⟩ ⟨w, hw, by rw [← hec, h]⟩

end FarTopology.ConformalBlocks.Skein

end
