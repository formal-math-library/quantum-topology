import Canon.Bridge.Proofs.WRT.Values
import Canon.Lemmas.Checks.KirbyMelvinFormula
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyMelvinFour
import Canon.Published3.WRT.KirbyMelvinLink

/-!
# The values of framed links in the normalisation of Kirby and Melvin

The proofs read the invariant `τ_r` of a framed link in space, in the normalisation of Kirby and
Melvin, from a diagram whose blackboard framing is that of the link. The official value belongs to a
framed link in the 3-sphere, given by curves and integers, and is read from a diagram with the
framings written on its components. If the link in space, moved to the sphere, is isotopic to the
official one and has the same framings, then the values agree.

## Main results

* `kirbyMelvinValue_eq`: the numbers of two diagrams.
* `isKirbyMelvinValue_iff`: the values of a framed link.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric Canon Canon.LinkDiagram Diagram

namespace Published3.Links.KirbyMelvinLink

variable {n r : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {F : SpatialFramedLink} {e : Fin n ≃ Fin F.numComponents} {t : ℂ}
  {P : PD} {o : P.Orientation} {f : P.Component → ℤ} {D : LinkDiagram}

/-- **The number of a diagram.** Let `D` be a diagram whose blackboard framing is that of the framed
link `F` in space, and let `(P, o)` with the integers `f` be an official diagram of the same framed
link, moved to the 3-sphere. Then the two numbers `τ_r`, for `r ≥ 2`, are equal. -/
theorem kirbyMelvinValue_eq (hr : 2 ≤ r) (hP : P.IsFramedDiagramOfSphere o f L)
    (hL : L.toLink.IsotopicB (Knot.Link.ofPeriodOne F.toLink e).toSphere)
    (hf : ∀ i, F.framingNumber (e i) = L.framing i) (hD : D.RepresentsFramed F) :
    WRT.kirbyMelvinValue r P o f = D.kirbyMelvinValue r := by
  obtain ⟨G, b, D', hG, hfG, hD', hs, hp, hq⟩ := _root_.WRT.exists_colouredSum_and_inertia_eq hP
  have hiso := _root_.WRT.isIsotopicUnoriented_of_isotopicB_toSphere hG hL hfG hf
  obtain ⟨hp', hq'⟩ := hD'.indices_eq hD hiso
  obtain ⟨M, hM, -⟩ := id hD'
  obtain ⟨-, -, -, -, e', -⟩ := hP
  have hn : Fintype.card P.Component = D.numComponents := by
    rw [hD.represents.numComponents_eq, Fintype.card_congr e', ← Fintype.card_congr e.symm,
      Fintype.card_fin]
  let a : ℂˣ := Units.mk0 (Complex.exp (Real.pi * Complex.I / (2 * r))) (Complex.exp_ne_zero _)
  have ha : _root_.WRT.wittenRoot r = -a := Units.ext rfl
  refine (Checks.KirbyMelvinFormula.diagramValue_eq hr P o f).trans ?_
  rw [LinkDiagram.kirbyMelvinValue, Matrix.signature, hp, hq, hp', hq', hn, hs, ha,
    ← hM.bracketEval_kirbyJones, hD'.kirbyJones_eq hD hiso]

/-- **The values of a framed link.** Let the framed link `F` in space, moved to the 3-sphere, be
isotopic to the official framed link `L` and have the same framings. Then the values `τ_r` of `F` in
the normalisation of Kirby and Melvin are the official values of `L`. -/
theorem isKirbyMelvinValue_iff
    (hL : L.toLink.IsotopicB (Knot.Link.ofPeriodOne F.toLink e).toSphere)
    (hf : ∀ i, F.framingNumber (e i) = L.framing i) :
    F.IsKirbyMelvinValue r t ↔ WRT.IsKirbyMelvinLinkValue r L t := by
  refine and_congr_right fun hr => ⟨?_, ?_⟩
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨P, o, f, hP⟩ := _root_.WRT.exists_isFramedDiagramOfSphere L
    exact ⟨P, o, f, hP, (kirbyMelvinValue_eq hr hP hL hf hD).symm⟩
  · rintro ⟨P, o, f, hP, rfl⟩
    obtain ⟨D, hD⟩ := F.exists_representsFramed
    exact ⟨D, hD, kirbyMelvinValue_eq hr hP hL hf hD⟩

end Published3.Links.KirbyMelvinLink
