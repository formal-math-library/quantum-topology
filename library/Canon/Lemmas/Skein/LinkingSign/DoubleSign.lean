/-
The push-off sign of the double of a framed link.
-/
import Canon.Lemmas.Skein.LinkingSign.DoublePushOff
import Canon.Lemmas.Skein.LinkingSign.Presentation

/-!
# The push-off sign of a double is `1`

The double of a family of bands consists of the two lengthwise sub-bands of quarter width of
every band about its curves at the levels `-1/2` and `1/2`.  A framed link swept out by these
sub-bands has the push-off sign `1` (`Skein.FramedLink.pushOffSign_double`): a linking transport
of any family of bands sweeping it out moves to the double itself without changing the push-off
sign (`Skein.IsBandFamily.exists_isLinkingTransport_of_bandSet_eq`), and every path transport on
the complement of the centre lines of the double has the product `1` over its upper edges
(`Skein.IsBandFamily.pushOffSign_doubleBand`).  No hypothesis on the class of the link is needed:
a link no family of bands of which has a linking transport has the push-off sign `1` by
definition.
-/

open Set
open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] {n : ℕ} {b : Fin n → ℝ × ℝ → M}

/-- **The push-off sign of a double is `1`.**  In an oriented Hausdorff three-manifold, a framed
link swept out by the quarter sub-bands of the bands of a family about their curves at the
levels `-1/2` and `1/2` has the push-off sign `1`. -/
theorem FramedLink.pushOffSign_double (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (hb : IsBandFamily I b) {D : FramedLink I M}
    (hD : (D : Set M) = bandSet (fun i p => b i (widthAffine (-1/2) (1/4) p)) ∪
      bandSet (fun i p => b i (widthAffine (1/2) (1/4) p))) :
    D.pushOffSign = 1 := by
  unfold FramedLink.pushOffSign
  split_ifs with h
  · obtain ⟨hDc, hτc⟩ := h.choose_spec.choose_spec.choose_spec.choose_spec
    obtain ⟨τ, -, hτ⟩ := h.choose_spec.choose_spec.choose.exists_isLinkingTransport_of_bandSet_eq
      o hE hb.doubleBand (hDc.symm.trans (hD.trans (bandSet_doubleBand_widthAffine b).symm)) hτc
    rw [← hτ]
    exact hb.pushOffSign_doubleBand o hE hb.doubleBand τ
  · rfl

end Skein
