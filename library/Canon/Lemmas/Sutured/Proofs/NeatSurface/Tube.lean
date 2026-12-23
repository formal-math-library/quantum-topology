/-
Product neighbourhoods of neat surfaces in sutured manifolds.
-/
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Sutured.Proofs.NeatSurface.PositiveField
import Canon.Lemmas.Sutured.Proofs.TraceClass.Tube

/-!
# Product neighbourhoods of neat surfaces

An oriented surface that is properly embedded in a sutured manifold, transversally to the boundary
and to the edges of the annuli, has a product neighbourhood whose fibres over the boundary stay in
`R₊`, in `R₋` or in the annuli.  The surfaces that have one are no others.

## Main results

* `Sutured.IsNeatSurface.exists_isTube`: the product neighbourhood.
* `Sutured.DecomposingSurface.isNeatSurface`: decomposing surfaces are neat surfaces.
-/

open Set Function Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Sutured

open TraceClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S]

/-- **A neat surface has a product neighbourhood** that respects the parts of the boundary, on the
positive side of the surface for positive times. -/
theorem IsNeatSurface.exists_isTube {f : S → M} (hf : IsNeatSurface γ f)
    (oS : Manifold.Orientation (𝓡∂ 2) S) : ∃ c : S × ℝ → M, IsTube γ c ∧ (∀ x, c (x, 0) = f x) ∧
      (oS.prod Manifold.lineOrientation).Preserves o c := by
  have : T2Space S := (hf.contMDiff.continuous.isClosedEmbedding hf.injective).isEmbedding.t2Space
  obtain ⟨V, u, hV, hVf⟩ := hf.exists_isEdgeField oS
  obtain ⟨Θ, hΘ, hΘ0, hΘV, hΘa⟩ := FurtherTheorems.FibredClass.exists_contMDiff_flow_of_tangent
    hV.contMDiff hV.apply_zero
  obtain ⟨g, hg, hg0, hgd, hco, hcb⟩ := Manifold.exists_isOpenEmbedding_flow hf.contMDiff
    hf.injective (fun x => (hf.mem_boundary_iff x).2) hΘ hΘ0 hΘa fun x => by
      have h := (IsNeatSurface.preservesAt_flow_iff oS hf.contMDiff hΘ hΘ0 hΘV (g := id)
        contDiff_id rfl x).2 (by rw [deriv_id, one_smul]; exact hVf x)
      obtain ⟨A, hA, -⟩ := h
      rw [show ⇑(mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (fun p : S × ℝ => Θ p.2 (f p.1)) (x, 0)) = A
        from funext fun v => (hA v).symm]
      exact A.bijective
  have hc : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ fun p : S × ℝ => Θ (g p.2) (f p.1) :=
    hΘ.comp ((hg.contMDiff.comp contMDiff_snd).prodMk (hf.contMDiff.comp contMDiff_fst))
  refine ⟨fun p => Θ (g p.2) (f p.1), ⟨hc, hco, hcb, fun p => ?_, fun x hx t _ => ?_⟩,
    fun x => by simp only [hg0, hΘ0], fun p => ?_⟩
  · exact (Set.ext_iff.1 (IsLocalDiffeomorph.preimage_boundary (by simp)
      (Manifold.isLocalDiffeomorph_flow hΘ hΘ0 hΘa (g p.2))) (f p.1)).trans
        (hf.mem_boundary_iff p.1)
  · have h := hV.flow_mem_iff hΘ0 hΘV hΘ hΘa ((hf.mem_boundary_iff x).2 hx) (g t)
    simpa only [hg0, hΘ0] using h
  · have h0 : (oS.prod Manifold.lineOrientation).PreservesAt o
        (fun p : S × ℝ => Θ (g p.2) (f p.1)) (p.1, 0) := by
      obtain ⟨φ, -, hφ⟩ := hf.exists_isOnPositiveSide_iff oS p.1
      refine (IsNeatSurface.preservesAt_flow_iff oS hf.contMDiff hΘ hΘ0 hΘV hg hg0 p.1).2
        ((hφ _).1.2 ?_)
      have h1 : φ (deriv g 0 • V (f p.1)) = deriv g 0 * φ (V (f p.1)) := φ.map_smul _ _
      rw [h1]
      exact mul_pos (hgd 0) ((hφ _).1.1 (hVf p.1))
    exact h0.of_isPreconnected (isPreconnected_singleton.prod isPreconnected_univ)
      (fun q _ => hc.of_le (by simp) q) (fun q _ => hcb q) ⟨rfl, mem_univ _⟩ ⟨rfl, mem_univ _⟩

/-- **The middle of the product neighbourhood of a decomposing surface is a neat surface.** -/
theorem DecomposingSurface.isNeatSurface (S : DecomposingSurface γ) :
    IsNeatSurface γ fun x => S.tube (x, 0) := by
  obtain ⟨hc, hco, hcb, hb, -⟩ := S.isDecomposingTube
  let D : S.Surface → EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    fun x => mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (x, 0)
  have hD (x : S.Surface) (v : EuclideanSpace ℝ (Fin 2)) :
      (mfderiv (𝓡∂ 2) (𝓡∂ 3) (fun x => S.tube (x, 0)) x v : EuclideanSpace ℝ (Fin 3)) =
        D x (v, 0) := by
    have hp : MDifferentiableAt (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (fun y : S.Surface => (y, (0 : ℝ))) x :=
      mdifferentiableAt_id.prodMk mdifferentiableAt_const
    have h := mfderiv_comp_apply x ((hc (x, 0)).mdifferentiableAt (by simp)) hp v
    rw [mfderiv_prod_left] at h
    exact h
  have hf : ContMDiff (𝓡∂ 2) (𝓡∂ 3) ∞ fun x : S.Surface => S.tube (x, 0) :=
    hc.comp (contMDiff_id.prodMk contMDiff_const)
  have hinj (x : S.Surface) : Injective (D x) := (hcb (x, 0)).1
  refine ⟨hf, fun x y h => congrArg Prod.fst (hco.injective h), fun x v w h => ?_,
    fun x => hb (x, 0), fun x hx => ?_, fun x i z a ha hx v hv => ?_⟩
  · have h1 := hinj x ((hD x v).symm.trans (h.trans (hD x w)))
    exact congrArg Prod.fst h1
  · have hbx : (𝓡∂ 3).IsBoundaryPoint (S.tube (x, 0)) := (hb (x, 0)).2 hx
    have h0 : @id (EuclideanSpace ℝ (Fin 3)) (S.fibreVelocity x) 0 = 0 := by
      rw [S.fibreVelocity_eq]
      exact Manifold.mfderiv_apply_zero_eq_zero ((hc.comp
        (contMDiff_const.prodMk contMDiff_id) 0).mdifferentiableAt (by simp))
        BoundarylessManifold.isInteriorPoint hbx (1 : ℝ)
    obtain ⟨ν, hν⟩ := Manifold.exists_isOutwardPointing hbx
    obtain ⟨⟨v, b⟩, hv⟩ : ∃ v, D x v = ν := (hcb (x, 0)).2 ν
    have h1 := ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 hν).2
    refine ⟨v, (Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2 ⟨hbx, ?_⟩⟩
    have h2 : (D x (v, b)) 0 = (D x (v, 0)) 0 := by
      rw [show ((v, b) : EuclideanSpace ℝ (Fin 2) × ℝ) = (v, 0) + b • (0, 1) by simp, map_add,
        map_smul, PiLp.add_apply, PiLp.smul_apply, show (D x (0, 1)) 0 = 0 from h0, smul_zero,
        add_zero]
    rw [← hv, h2, ← hD] at h1
    exact h1
  · have hx' : x ∈ (𝓡∂ 2).boundary S.Surface :=
      (hb (x, 0)).1 (hx ▸ γ.collar_subset i (mem_range_self _))
    obtain ⟨c, hc⟩ := S.exists_fibreVelocity_eq_smul hx' ha.symm hx.symm
    let w : EuclideanSpace ℝ (Fin 2) := v
    have h1 : D x (0, 1) = D x (c • w, 0) := by
      have h2 : c • D x (w, 0) = D x (c • w, 0) := by rw [← map_smul, Prod.smul_mk, smul_zero]
      exact hc.trans ((congrArg (fun e : EuclideanSpace ℝ (Fin 3) => c • e)
        (hv.symm.trans (hD x w))).trans h2)
    exact one_ne_zero (congrArg Prod.snd (hinj x h1))

end Sutured
