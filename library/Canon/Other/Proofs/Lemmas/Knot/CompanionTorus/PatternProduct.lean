import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.BandSolidTorus
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.BandGlue
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.PatternBand
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.PatternRetraction

/-!
# A pattern whose complement is carried by the boundary of the solid torus

If the boundary of the solid torus carries the fundamental group of the complement of the core of
a smooth tube inside, the region between the two is a product.

## Main results

* `Canon.exists_product_of_bijective`
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval

namespace Canon

open CompanionTorus SolidTorus

/-- **The region of a pattern tube is a product** if the outer torus carries the fundamental group
of the solid torus without the core of the tube. -/
theorem exists_product_of_bijective (hH : ∀ k ≤ 3, Smoothing.HandleStraightens k)
    {f : Circle × ℂ → Circle × ℂ} (hf : IsOpenEmbedding f)
    (hfs : ContMDiff tubeModel tubeModel ∞ f)
    (hfd : ∀ p, Injective (mfderiv tubeModel tubeModel f p)) (hfr : ∀ p, ‖(f p).2‖ < 1)
    {ι : C(Torus, {p : SolidTorus // (p.1, (p.2 : ℂ)) ∉ f '' (univ ×ˢ {0})})}
    (hι : ∀ x, (ι x : SolidTorus) = boundaryMap x)
    (hπ : ∀ x, Bijective (FundamentalGroup.map ι x)) :
    ∃ h : Torus × I → SolidTorus, IsClosedEmbedding h ∧ (∀ x, h (x, 0) = boundaryMap x) ∧
      (∀ x, ((h (x, 1)).1, ((h (x, 1)).2 : ℂ)) ∈ f '' (univ ×ˢ sphere 0 1)) ∧
      range h = {p | (p.1, (p.2 : ℂ)) ∉ f '' (univ ×ˢ ball 0 1)} := by
  have hP : IsPatternTube f := ⟨hf, hfs, hfd, hfr⟩
  obtain ⟨b, T, i, hb, hi⟩ := hP.exists_isTorusBand (hP.bijective_outer hι hπ)
  obtain ⟨G, h0, h1, hl, hr⟩ := hb.exists_homeomorph_cutRegion hH
  obtain ⟨H, hH0, hH1⟩ := hb.exists_product G h0 h1 hl hr
  let j : patternRegion f → SolidTorus :=
    fun y => (y.1.1, ⟨y.1.2, mem_closedBall_zero_iff.2 y.2.1⟩)
  have hj : Continuous j := by fun_prop
  refine ⟨fun p => j (H (T.symm p.1, p.2)), Continuous.isClosedEmbedding (by fun_prop) ?_,
    fun x => ?_, fun x => ?_, ?_⟩
  · intro p q h
    have h' := H.injective (Subtype.ext (congrArg (fun s : SolidTorus => (s.1, (s.2 : ℂ))) h))
    exact Prod.ext (T.symm.injective (congrArg Prod.fst h' :)) (congrArg Prod.snd h' :)
  · show j (H (T.symm x, 0)) = _
    rw [hH0]
    simp [j, boundaryMap]
  · exact hi.subset (hH1 (T.symm x))
  · ext p
    refine ⟨fun ⟨q, hq⟩ => ?_, fun hp => ?_⟩
    · subst hq
      exact (H (T.symm q.1, q.2)).2.2
    · obtain ⟨⟨x, t⟩, hx⟩ :=
        H.surjective ⟨(p.1, p.2), mem_closedBall_zero_iff.1 p.2.2, hp⟩
      exact ⟨(T x, t), by show j (H (T.symm (T x), t)) = p; rw [T.symm_apply_apply, hx]⟩

end Canon
