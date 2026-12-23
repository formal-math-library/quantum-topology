import Canon.Other.Proofs.Lemmas.Manifold.Surface.OrientationConj
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain

/-!
# Injections of the plane are positive or negative

The dichotomy for open embeddings of the plane into an oriented surface holds at each point for
maps that are only injective and continuous nearby.

## Main results

* `Canon.SurfaceOrientation.isPositiveAt_or_comp_conj`: the dichotomy in a surface.
-/

open Set Metric Filter Topology Function
open scoped ComplexConjugate

noncomputable section

namespace Canon

variable {g : ℂ → ℂ} {p : ℂ}

/-- A continuous injection about a point preserves the orientation there or does so after the
plane is conjugated. -/
theorem isPlaneOrientationPreservingAt_or_comp_conj {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn g (ball p r)) (hi : InjOn g (ball p r)) :
    IsPlaneOrientationPreservingAt g p ∨
      IsPlaneOrientationPreservingAt (g ∘ conj) (conj p) := by
  have hm : MapsTo (fun w : ℂ => p + w) (ball 0 r) (ball p r) := fun w hw => by
    simpa [mem_ball_iff_norm] using hw
  have hic : InjOn (fun w => g (p + w)) (ball 0 r) :=
    hi.comp (add_right_injective p).injOn hm
  have hcc : ContinuousOn (fun w => g (p + w)) (ball 0 r) := hc.comp (by fun_prop) hm
  let u : OpenPartialHomeomorph ℂ ℂ :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict hic.toPartialEquiv hcc
      (fun V hV => by
        rw [Set.domRestrict_eq, image_comp]
        exact isOpen_image_of_continuousOn_injOn (isOpen_ball.isOpenMap_subtype_val V hV)
          (hcc.mono (Subtype.coe_image_subset _ _)) (hic.mono (Subtype.coe_image_subset _ _)))
      isOpen_ball
  have h0 : (0 : ℂ) ∈ u.source := mem_ball_self hr
  have shift : ∀ (k : ℂ → ℂ) (q : ℂ), IsPlaneOrientationPreservingAt k 0 →
      ContinuousOn k (ball 0 r) → InjOn k (ball 0 r) →
      IsPlaneOrientationPreservingAt (fun z => k (z - q)) q := fun k q hk hkc hki =>
    ((SurfaceOrientation.isPositiveAt_plane
      (hkc.continuousAt (by simpa using ball_mem_nhds (0 : ℂ) hr))
      (by simpa using hk : IsPlaneOrientationPreservingAt k (q - q))).comp (f := fun z => z - q)
      ((isPlaneOrientationPreservingAt_affine one_ne_zero (-q) q).congr
        (Eventually.of_forall fun z => by ring))
      (by fun_prop) (by simpa using ball_mem_nhds (0 : ℂ) hr) hkc hki).preserves
  refine (isPlaneOrientationPreservingAt_or_conj h0).imp (fun h => ?_) fun h => ?_
  · exact (shift _ p h hcc hic).congr (Eventually.of_forall fun z => by simp [u])
  · have hm' : MapsTo (starRingEnd ℂ) (ball 0 r) (ball 0 r) := fun w hw => by simpa using hw
    exact (shift _ (conj p) h (hcc.comp Complex.continuous_conj.continuousOn hm')
      (hic.comp (star_injective (R := ℂ)).injOn hm')).congr
      (Eventually.of_forall fun z => by simp [u])

namespace SurfaceOrientation

variable {S : Type*} [TopologicalSpace S] {o : SurfaceOrientation S}

/-- A continuous injection about a point of the plane into an oriented surface without boundary is
positive there or is so after the plane is conjugated. -/
theorem isPositiveAt_or_comp_conj (hS : manifoldInterior 2 S = univ) {h : ℂ → S} {U : Set ℂ}
    (hU : U ∈ 𝓝 p) (hc : ContinuousOn h U) (hi : InjOn h U) :
    o.IsPositiveAt h p ∨ o.IsPositiveAt (h ∘ conj) (conj p) := by
  have hint : ∀ x, x ∈ manifoldInterior 2 S := fun x => hS ▸ mem_univ x
  obtain ⟨e, he, hpe⟩ := o.exists_chart _ (hint (h p))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1
    (inter_mem hU ((hc.continuousAt hU).preimage_mem_nhds (e.open_source.mem_nhds hpe)))
  have hGc : ContinuousOn (e ∘ h) (ball p r) :=
    e.continuousOn.comp (hc.mono fun z hz => (hsub hz).1) fun z hz => (hsub hz).2
  have hGi : InjOn (e ∘ h) (ball p r) := fun x hx y hy exy =>
    hi (hsub hx).1 (hsub hy).1 (e.injOn (hsub hx).2 (hsub hy).2 exy)
  have lift : ∀ (k : ℂ → ℂ) (q : ℂ) (W : Set ℂ), W ∈ 𝓝 q → MapsTo k W (ball p r) →
      ContinuousAt k q →
      IsPlaneOrientationPreservingAt (e ∘ h ∘ k) q → o.IsPositiveAt (h ∘ k) q := by
    intro k q W hW hkm hkc hk
    have hq := (hsub (hkm (mem_of_mem_nhds hW))).2
    refine ((isPositiveAt_symm he (e.map_source hq) (hint _)).comp (f := e ∘ h ∘ k) hk
      (((e.continuousAt hq).comp (hc.continuousAt (mem_of_superset
        (isOpen_ball.mem_nhds (hkm (mem_of_mem_nhds hW))) fun z hz => (hsub hz).1))).comp hkc)
      (e.open_target.mem_nhds (e.map_source hq)) e.continuousOn_symm e.symm.injOn).congr ?_
    filter_upwards [hW] with z hz
    exact e.left_inv (hsub (hkm hz)).2
  rcases isPlaneOrientationPreservingAt_or_comp_conj hr hGc hGi with hk | hk
  · exact Or.inl (lift id p (ball p r) (ball_mem_nhds p hr) (mapsTo_id _) continuousAt_id hk)
  · refine Or.inr (lift conj _ (ball (conj p) r) (ball_mem_nhds _ hr) ?_
      Complex.continuous_conj.continuousAt hk)
    intro z hz
    rw [mem_ball_iff_norm] at hz ⊢
    rw [← Complex.norm_conj, map_sub, Complex.conj_conj]
    exact hz

end SurfaceOrientation

end Canon
