import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraphCoverCarried

/-!
# The image of a ribbon graph under a map that embeds a neighbourhood

A map that is an injective immersion on an open set takes a graph inside that set to a graph whose
points, framings and rays are exactly the images of those of the first.

## Main results

* `Canon.EmbeddedRibbonGraph.exists_image_of_injOn`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.EmbeddedRibbonGraph

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- A graph inside an open set on which a map is an injective immersion has an image that covers
exactly what it covers along the map. -/
theorem exists_image_of_injOn {f : M → N} {V : Set M} (hV : IsOpen V) (hinj : InjOn f V)
    (hf : ContMDiffOn I J ∞ f V) (himm : ∀ x ∈ V, Injective (mfderiv I J f x))
    (T : EmbeddedRibbonGraph κ Coupon I M) (h : T.image ⊆ V) :
    ∃ T' : EmbeddedRibbonGraph κ Coupon J N, T'.numEnds = T.numEnds ∧ T'.image = f '' T.image ∧
      IsCarriedBy f T T' ∧ T'.couponsAlong id = T.couponsAlong f ∧
      T'.strandsAlong J id univ = T.strandsAlong J f univ := by
  let W : TopologicalSpace.Opens M := ⟨V, hV⟩
  obtain ⟨T₁, hn, hpieces⟩ := T.exists_map_val W h
  have hval : ContMDiff I I ∞ (Subtype.val : W → M) := contMDiff_subtype_val
  have hfd : ∀ w : W, MDifferentiableAt I J f w.1 := fun w ↦
    (hf.contMDiffAt (hV.mem_nhds w.2)).mdifferentiableAt (by simp)
  have hg : ContMDiff I J ∞ (f ∘ (Subtype.val : W → M)) := fun w ↦
    (hf.contMDiffAt (hV.mem_nhds w.2)).comp w hval.contMDiffAt
  have hgi : Injective (f ∘ (Subtype.val : W → M)) := fun v w e ↦ Subtype.ext (hinj v.2 w.2 e)
  have hgd : ∀ w : W, Injective (mfderiv I J (f ∘ (Subtype.val : W → M)) w) := fun w ↦ by
    rw [mfderiv_comp w (hfd w) (hval.mdifferentiable (by simp) w)]
    exact (himm w.1 w.2).comp (injective_mfderiv_opens_val_of_isManifold W w)
  refine ⟨T₁.map hg hgi hgd, hn, ?_, ?_, ?_, ?_⟩
  · rw [image_map, image_comp, ← image_map (hf := hval) (hinj := Subtype.val_injective)
      (himm := injective_mfderiv_opens_val_of_isManifold W)]
    exact congrArg (f '' ·) hpieces.image_eq_image
  · obtain ⟨eL, eE, eC, hLc, hEc, hCl, hL, hE, hC⟩ := hpieces
    have htm : ∀ p : TangentBundle I W, tangentMap I J (f ∘ (Subtype.val : W → M)) p =
        tangentMap I J f (tangentMap I I (Subtype.val : W → M) p) := fun p ↦
      tangentMap_comp_at p (hfd _) (hval.mdifferentiable (by simp) _)
    exact .of_tangentMap_eq eL eE eC hLc hEc hCl
      (fun i t ↦ ((htm _).trans (congrArg (tangentMap I J f) (hL i t))).symm)
      (fun i t ht ↦ ((htm _).trans (congrArg (tangentMap I J f) (hE i t ht))).symm)
      fun c p hp ↦ (congrArg f (hC c p hp)).symm
  · exact (T₁.couponsAlong_map hg hgi hgd id).trans
      ((T₁.couponsAlong_map hval Subtype.val_injective _ f).symm.trans
        (hpieces.couponsAlong_eq f))
  · exact (T₁.strandsAlong_map hg hgi hgd fun _ ↦ mdifferentiableAt_id).trans
      ((T₁.strandsAlong_map hval Subtype.val_injective _ hfd).symm.trans
        (hpieces.strandsAlong_eq f univ))

end Canon.EmbeddedRibbonGraph

end
