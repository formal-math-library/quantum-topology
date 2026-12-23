import Canon.Lemmas.SharedLemmasB.SkeinClasses
import Canon.Lemmas.SharedLemmasB.SkeinTubes
import Canon.Lemmas.Links3.Proofs.Skein.FramedLinks
import Canon.Lemmas.Port.Notions.Skein.FramedLink
import Canon.Lemmas.Skein.IsotopyExtension.Links

/-!
# Ported framed links and framed links given by tubes

The ported notion `Port.FramedLink` records a framed link of a manifold by closed curves with a
vector field along them that is nowhere tangent to them. The official notion `FramedLink` records
it by closed tubes, whose middle annuli are the framed link. In an oriented three-manifold without
boundary the ported framed links are the smooth official ones: the annuli have the curves as cores,
and across the cores they point in the direction of the vector field.

## Main results

* `Published3.Links.portFramedLink`: the ported framed links are those of `Canon.FramedLink`.
* `Published3.Links.portFramedLink_agreement`: the comparison with the official framed links.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The ported framed links are the framed links `Canon.FramedLink`, with the same curves and the
same vector fields. -/
def portFramedLink : Port.FramedLink I M ≃ Canon.FramedLink I M where
  toFun L := ⟨L.numComponents, L.band, L.isFramedLinkBand.smooth, L.isFramedLinkBand.periodic,
    L.isFramedLinkBand.injective, L.isFramedLinkBand.independent⟩
  invFun L := ⟨L.numComponents, L.band, L.isFramedLinkBand.smooth, L.isFramedLinkBand.periodic,
    L.isFramedLinkBand.injective, L.isFramedLinkBand.independent⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Framed links.** In an oriented three-manifold without boundary, every ported framed link `L`
is the framed link of an official one: there are tubes whose middle annuli are a thickening of `L`.
The official framed links that arise in this way are those whose annuli are smooth, and isotopic
ported framed links give isotopic official ones. -/
theorem portFramedLink_agreement [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]
    (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) :
    (∀ L : Port.FramedLink I M, ∃ T : FramedLink M, IsThickening (portFramedLink L) T.ribbon) ∧
    (∀ T : FramedLink M, (∃ L : Port.FramedLink I M, IsThickening (portFramedLink L) T.ribbon) ↔
      ∃ K : Skein.FramedLink I M, (K : Set M) = T.ribbon) ∧
    ∀ (L L' : Port.FramedLink I M) (T T' : FramedLink M), IsThickening (portFramedLink L) T.ribbon →
      IsThickening (portFramedLink L') T'.ribbon →
      (portFramedLink L).IsIsotopic (portFramedLink L') → T.Isotopic T' := by
  have hset : ∀ {L : Canon.FramedLink I M} {S : Set M}, IsThickening L S →
      ∃ K : Skein.FramedLink I M, (K : Set M) = S := by
    rintro L S ⟨b, hb, rfl, -⟩
    exact ⟨⟨_, _, b, hb, rfl⟩, rfl⟩
  refine ⟨fun L => ?_, fun T => ⟨fun ⟨L, hL⟩ => hset hL, fun ⟨K, hK⟩ => ?_⟩,
    fun L L' T T' h h' hL => ?_⟩
  · obtain ⟨K, hK⟩ := exists_isThickening (portFramedLink L)
    obtain ⟨T, hT⟩ := SharedLemmasB.exists_framedLink_ribbon_eq o hE K
    exact ⟨T, hT ▸ hK⟩
  · obtain ⟨L, hL⟩ := exists_isThickening_coe K
    exact ⟨portFramedLink.symm L, hK ▸ hL⟩
  · obtain ⟨K, hK⟩ := hset h
    obtain ⟨K', hK'⟩ := hset h'
    refine SharedLemmasB.isotopic_of_ambientIsotopic (J := I) ?_
    rw [← hK, ← hK']
    rw [← hK] at h
    rw [← hK'] at h'
    exact Skein.FramedLink.IsotopicB.ambientIsotopic hE
      (((isIsotopic_iff_isotopicB o hE).2.2 _ _ K K' h h').1 hL)

end Published3.Links
