import Canon.Lemmas.Tangle.FramedLinking
import Canon.Lemmas.Tangle.Ribbon.WordTops
import Canon.Lyubashenko.Proofs.DrawnWord

/-!
# The diagram of a class of closed tangles

A closed sliced word from whose minima strands climb to crossings gives a word of slabs, and
every framed tangle of the class of that word closes to a framed link which, read in Euclidean
space and in period one, is drawn by the word with the blackboard framing.

## Main results

* `Lyubashenko.representsFramed_of_isClassOf`
-/

noncomputable section

open scoped Real
open TangleB (tripleOfEuclid)

namespace Knot.FramedLink

variable {n : ℕ}

/-- Isotopic framed links stay isotopic in other coordinates. -/
theorem IsotopicB.mapLinear {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {K K' : FramedLink F n} (h : K.IsotopicB K')
    (e : F ≃L[ℝ] G) : (K.mapLinear e).IsotopicB (K'.mapLinear e) := by
  obtain ⟨P, hP, hP', rfl, rfl⟩ := h
  exact ⟨fun u => (P u).mapLinear e, fun i => e.contDiff.comp (hP i),
    fun i => e.contDiff.comp (hP' i), rfl, rfl⟩

/-- Equivalent framed links stay equivalent in other coordinates. -/
theorem Equivalent.mapLinear {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {K K' : FramedLink F n} (h : K.Equivalent K')
    (e : F ≃L[ℝ] G) : (K.mapLinear e).Equivalent (K'.mapLinear e) := by
  obtain ⟨σ, hσ⟩ := equivalent_iff.1 h
  exact equivalent_iff.2 ⟨σ, (IsotopicB.of_eq (ext' (fun _ _ => rfl) fun _ _ => rfl)).trans
    (hσ.mapLinear e)⟩

end Knot.FramedLink

namespace Lyubashenko

open Canon Canon.SlicedTangle

variable {c : ℕ}

/-- **The diagram of a class.** A closed word from whose minima strands climb to crossings draws,
with the blackboard framing, the framed link of every framed tangle of the class of the word of
its slabs. -/
theorem representsFramed_of_isClassOf {P : FramedTangleB 0 c}
    (d : SlicedTangle Unit (NoCoupon Unit) [] [])
    (hd : UnorientedWord.CupsReachCrossings (d.slices.map (·.forgetDirections)))
    (h : Autonomous.WordCat.IsPath (S := TangleB.RibbonCat.sig) [] (d.slices.map slabOfSlice) [])
    (hP : (TangleB.FramedHom.stacking.wordClass _ h).IsClassOf P)
    {K : Knot.FramedLink (ℝ × ℝ × ℝ) c} (hK : P.circleFramedLink.Equivalent K) :
    d.linkDiagram.RepresentsFramed (K.mapLinear tripleOfEuclid.symm).toPeriodOneFramed := by
  obtain ⟨a', c', F, hbb, hv, hE, hW⟩ :=
    TangleB.exists_isMorseWord_of_isPath (d.slices.map slabOfSlice) h
  have hF : (TangleB.FramedHom.stacking.wordClass _ h).IsClassOf F := by
    have key : ∀ {v w : List Bool} (h : Autonomous.WordCat.IsPath (S := TangleB.RibbonCat.sig) v
        (d.slices.map slabOfSlice) w), F.HasEnds v w →
        (TangleB.FramedHom.stacking.wordClass _ h).IsClassOf F := by
      intro v w h hT
      obtain ⟨rfl, rfl⟩ := hT
      exact TangleB.FramedHom.stacking.isClassOf_wordClass_of_isBlackboard hbb hv hW
    exact key h hE
  obtain ⟨rfl, rfl⟩ := hP.components hF
  have hFP := ((hP.freeEndIsotopic hF).equivalent_circleFramedLink.symm.trans hK).mapLinear
    tripleOfEuclid.symm
  obtain ⟨L, hL, hiso⟩ := representsFramed_of_isMorseWord d hd hbb hW
  exact ⟨L, hL, hiso.trans hFP.isIsotopic_toPeriodOneFramed⟩

end Lyubashenko

end
