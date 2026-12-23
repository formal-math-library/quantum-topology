/-
The surface glued from two others along the outer parts of their collars.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.StatementNotions.OpenModuli.ClosedEnds
import Canon.Lemmas.StatementNotions.OpenModuli.NeckStretch
import Canon.Lemmas.StatementNotions.OpenModuli.OpenGluingExists

/-!
# The surface glued from two others

At a fixed parameter, the last outgoing half-annuli of a surface and the first incoming ones of
another one are glued by `z = 4 w`.  The result is a Hausdorff surface.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.exists_gluing`
-/

open Set Filter Topology Function Manifold TopologicalSpace
open scoped Manifold ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli.SurfaceFamily

variable {L : Type u} {α β γ : OpenClosedBoundary L} {n : ℕ}

/-- Points of two surfaces that are not glued along the outer parts of their collars have
neighbourhoods that are not. -/
theorem exists_separation (X : SurfaceFamily α β n) (Y : SurfaceFamily β γ n)
    (b : ExtendedSimplex n) {x : X.carrier} (hx : ∀ k z, 4 < radius z → X.outgoing k b z ≠ x)
    (y : Y.carrier) :
    ∃ (A : Set X.carrier) (B : Set Y.carrier), IsOpen A ∧ IsOpen B ∧ x ∈ A ∧ y ∈ B ∧
      ∀ k z w, radius z = 4 * radius w → X.outgoing k b z ∈ A → Y.incoming k b w ∉ B := by
  obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
  obtain ⟨K', hK', hyK'⟩ := exists_compact_mem_nhds y
  have h1 : ∀ k, ∃ s < 8, ∀ z, s < radius z → X.outgoing k b z ∉ K := fun k => by
    obtain ⟨T, hT, hTK⟩ := (X.tendsto_outgoing k b).eventually hK.compl_mem_cocompact
    obtain ⟨s, hs, hsT⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hT
    exact ⟨s, hs, fun z hz => hTK (hsT ⟨hz, z.2.2⟩)⟩
  have h2 : ∀ k, ∃ r > 1, ∀ w, radius w < r → Y.incoming k b w ∉ K' := fun k => by
    obtain ⟨T, hT, hTK⟩ := (Y.tendsto_incoming k b).eventually hK'.compl_mem_cocompact
    obtain ⟨r, hr, hrT⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hT
    exact ⟨r, hr, fun w hw => hTK (hrT ⟨w.2.1, hw⟩)⟩
  choose s hs hsK using h1
  choose r hr hrK using h2
  let C : Fin β.numOpen → Set X.carrier := fun k =>
    X.outgoing k b '' {z | 4 * r k ≤ radius z ∧ radius z ≤ s k}
  have hC : ∀ k, IsClosed (C k) := fun k =>
    ((isCompact_radius_mem_Icc (by linarith [hr k]) (hs k)).image
      ((X.isCollar_outgoing k).isEmbeddingFamily.isOpenEmbedding b).continuous).isClosed
  refine ⟨interior K ∩ ⋂ k, (C k)ᶜ, interior K', isOpen_interior.inter
    (isOpen_iInter_of_finite fun k => (hC k).isOpen_compl), isOpen_interior,
    ⟨mem_interior_iff_mem_nhds.2 hxK, mem_iInter.2 fun k => ?_⟩, mem_interior_iff_mem_nhds.2 hyK',
    fun k z w hzw hz hw => ?_⟩
  · rintro ⟨z, hz, e⟩
    exact hx k z (by linarith [hr k, hz.1]) e
  · refine mem_iInter.1 hz.2 k ⟨z, ⟨?_, ?_⟩, rfl⟩
    · rw [hzw]
      linarith [not_lt.1 fun h => hrK k w h (interior_subset hw)]
    · exact not_lt.1 fun h => hsK k z h (interior_subset hz.1)

/-- Two surfaces can be glued along the outer parts of their collars. -/
theorem exists_gluing (X : SurfaceFamily α β n) (Y : SurfaceFamily β γ n) (b : ExtendedSimplex n) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 2) W)
      (_ : IsManifold (𝓡∂ 2) ∞ W) (_ : T2Space W) (f : X.carrier → W) (g : Y.carrier → W),
      IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ f ∧ Injective f ∧ IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ g ∧
      Injective g ∧ (∀ w, w ∈ range f ∨ w ∈ range g) ∧ ∀ x y, f x = g y ↔
        ∃ k, ∃ z w : halfAnnulus, z.1.1 = (4 : ℝ) • w.1.1 ∧ X.outgoing k b z = x ∧
          Y.incoming k b w = y := by
  obtain ⟨p, q, hp, hpi, hq, hqi, -, -, -, hpq⟩ := exists_neck
  let P : Opens halfAnnulus := ⟨p ⁻¹' range q, hq.isOpenMap.isOpen_range.preimage
    hp.contMDiff.continuous⟩
  choose t ht using fun z : P => z.2
  have hpP : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ fun z : P => p z := fun z =>
    IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_subtype_val P z) (hp _)
  have htl : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ t := fun z =>
    isLocalDiffeomorphAt_of_comp_left hqi (hq _) (by
      rw [show q ∘ t = fun z : P => p z from funext ht]
      exact hpP z)
  have ht4 : ∀ z, z.1.1.1 = (4 : ℝ) • (t z).1.1 := fun z => (hpq _ _).1 (ht z).symm
  have hP4 : ∀ z : P, radius z = 4 * radius (t z) := fun z => by
    rw [radius, ht4, norm_smul, Real.norm_of_nonneg (by norm_num), radius]
  have hP : ∀ z : halfAnnulus, 4 < radius z → z ∈ P := fun z hz => by
    have hz0 := z.1.2
    have hz8 : ‖z.1.1‖ < 8 := z.2.2
    change 4 < ‖z.1.1‖ at hz
    have hn : ‖(1 / 4 : ℝ) • z.1.1‖ = 1 / 4 * ‖z.1.1‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    refine ⟨⟨⟨(1 / 4 : ℝ) • z.1.1, mul_nonneg (by norm_num) hz0⟩, ?_⟩, ((hpq _ _).2 ?_).symm⟩
    · exact (⟨by rw [hn]; linarith, by rw [hn]; linarith⟩ :
        1 < ‖(1 / 4 : ℝ) • z.1.1‖ ∧ ‖(1 / 4 : ℝ) • z.1.1‖ < 8)
    · rw [smul_smul]
      norm_num
  have hX := fun k => (X.isCollar_outgoing k).isEmbeddingFamily
  have hY := fun k => (Y.isCollar_incoming k).isEmbeddingFamily
  have hti : Injective t := fun z z' h => Subtype.ext (hpi (by rw [← ht, ← ht, h]))
  obtain ⟨W, w1, w2, w3, w4, f, g, hf, hfi, hg, hgi, hfg, h⟩ :=
    exists_openGluing (I := 𝓡∂ 2) (n := ∞) (κ := Fin β.numOpen) (P := P)
      (a := fun k z => X.outgoing k b z) (b := fun k z => Y.incoming k b (t z))
      (fun k z => IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_subtype_val P z)
        ((hX k).isLocalDiffeomorph_apply b _))
      (fun k z => IsLocalDiffeomorphAt.comp _ _ (htl z) ((hY k).isLocalDiffeomorph_apply b _))
      (fun ⟨k, z⟩ ⟨k', z'⟩ e => by
        obtain rfl : k = k' := by_contra fun hk => X.outgoing_ne k k' hk b _ _ e
        exact Prod.ext rfl (Subtype.ext ((hX k).injective b e)))
      (fun ⟨k, z⟩ ⟨k', z'⟩ e => by
        obtain rfl : k = k' := by_contra fun hk => Y.incoming_ne k k' hk b _ _ e
        exact Prod.ext rfl (hti ((hY k).injective b e)))
      fun x y hx _ => by
        obtain ⟨A, B, hA, hB, hxA, hyB, hAB⟩ := exists_separation X Y b
          (fun k z hz => hx k ⟨z, hP z hz⟩) y
        exact ⟨A, B, hA, hB, hxA, hyB, fun k z => hAB k z (t z) (hP4 z)⟩
  refine ⟨W, w1, w2, w3, w4, f, g, hf, hfi, hg, hgi, hfg, fun x y => (h x y).trans
    (exists_congr fun k => ⟨fun ⟨z, hx, hy⟩ => ⟨z, t z, ht4 z, hx, hy⟩,
      fun ⟨z, w, e, hx, hy⟩ => ?_⟩)⟩
  have hz : z ∈ P := ⟨w, ((hpq z w).2 e).symm⟩
  exact ⟨⟨z, hz⟩, hx, by rw [← hy, hqi ((ht ⟨z, hz⟩).trans ((hpq z w).2 e))]⟩

end StatementNotions.OpenModuli.SurfaceFamily

end
