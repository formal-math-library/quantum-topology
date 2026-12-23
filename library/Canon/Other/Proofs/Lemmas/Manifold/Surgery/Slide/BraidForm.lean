import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.CrossingSite
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.SiteBraiding
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.SiteTransfer

/-!
# A band slide on a braided link

Every band slide is, up to isotopy without directions, the slide at a crossing site of a link
braided about the origin with blackboard framings.

## Main results

* `Canon.SpatialFramedLink.IsBandSlide.exists_braided_site`
-/

namespace Canon.SpatialFramedLink

/-- A band slide of `A` is a slide at a crossing site of a braided generic link isotopic to `A`
without directions, its framings homotopic to the blackboard fields. -/
theorem IsBandSlide.exists_braided_site {A B : SpatialFramedLink} (h : A.IsBandSlide B) :
    ∃ (M : SpatialFramedLink) (i j : Fin M.numComponents) (p : ℝ × ℝ) (ρ : ℝ),
      A.IsIsotopicUnoriented M ∧ M.toLink.IsBraided ∧ M.toLink.IsGeneric ∧
      (∀ k, AreFramingsHomotopic (M.curve k) (M.framing k) (blackboardField (M.curve k))) ∧
      Nonempty (M.CrossingSite i j p ρ) ∧ M.IsSlideAt i j p B := by
  obtain ⟨r, A₁, i, j, ρ, hA, ⟨hs⟩, hB⟩ := h.exists_isSlideAt
  obtain ⟨M, e, p, ρ', hb, hg, hbb, ⟨hM⟩, hm⟩ := hs.exists_braided_blackboard
  exact ⟨M, e i, e j, p, ρ', ⟨r, hA.trans hm.isIsotopic⟩, hb, hg, hbb, ⟨hM⟩,
    hm.isSlideAt hs hM hB⟩

end Canon.SpatialFramedLink
