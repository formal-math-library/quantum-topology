/-
The two stages of a bend are matched for coordinate systems of orientations.
-/
import Canon.HeegaardFloer.Invariance.Proofs.NeckSigns
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.ModelPlacement
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.MultiplicityBound
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.BendStage
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.StageClassClosed
import Canon.Lemmas.RefinedNotions.SignedNaturality.CoordinateMatching.Proofs.Diffeomorphisms

/-!
# Matchings at stabilisations

A diagram stabilised in the region of the basepoint is diffeomorphic to the model with a long neck
there.  The discs of the model up to a multiplicity are the discs of the first diagram, with equal
signs for coordinate systems, so the two diagrams are matched (Ozsváth and Szabó, *Holomorphic
disks and topological invariants for closed three-manifolds*, Theorem 10.1).

## Main results

* `RefinedNotions.SignedNaturality.coordinateMatched_of_isStabilisationMap`: stabilisations.
* `RefinedNotions.SignedNaturality.coordinateMatched_of_isBendStep`: the two stages of a bend.
-/

open Set HeegaardFloer FloerTheory.HFInvariance FloerAnalysis
open FloerAnalysis.Degeneration FloerAnalysis.FlavourLevels FloerAnalysis.MOV FloerAnalysis.Stab
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- **Stabilisations in the region of the basepoint match** the sets of generators that they
relate, where both have a strong domain antichain. -/
theorem coordinateMatched_of_isStabilisationMap {D D' : PointedDiagram} (hk : D.k = 1)
    (hD : D.IsAdmissible) {q : D.Surface} {g : OpenPartialHomeomorph D.Surface D'.Surface}
    (hg : D.IsStabilisationMap D' q g) (hw : range D'.w = g '' range D.w) (m : Fin D.k)
    (hq : q ∈ connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m))
    {S : Set D.Generator} {S' : Set D'.Generator} (hSS' : IsStabilisedSet g S S')
    (hS : IsClassClosed D S) (hS' : IsClassClosed D' S') (h : HasStrongDomainAntichain D S)
    (h' : HasStrongDomainAntichain D' S') (f : Flavour) : CoordinateMatched f D D' S S' := by
  obtain ⟨N₁, hN₁⟩ := h.exists_hasMultiplicityBound
  obtain ⟨N₂, hN₂⟩ := h'.exists_hasMultiplicityBound
  obtain ⟨A₀⟩ := Diag.nonempty_analyticData D
  obtain ⟨J₀, hJ₀⟩ := exists_isPlusRegular A₀
  obtain ⟨c, hc, hdis, A₁, J₁, hc₁, hJ₁, o₀, o₁, ho₀, ho₁, horb⟩ :=
    NeckSigns.exists_model_levelOrbits_diskSign hk hD hJ₀ m (max N₁ N₂)
  obtain ⟨Φ, hΦ, -, himg⟩ :=
    exists_modelDiffeomorph_eqOn (hc := hc) (hdis := hdis) hg hw.symm m hq hc₁
  obtain ⟨hD₁, hk₁⟩ := admissible_and_k_of_isStabilisationAt hk hD (isStabilisationAt_model hc hdis)
  have himg := himg _ _ hSS'
  have hS₁ := hS'.of_isImageSet hΦ himg
  have h₁ := h'.of_isImageSet hΦ himg
  refine (coordinateMatched_of_levelOrbits hk hk₁ hD₁ hS hS₁ (Or.inl h) (Or.inl h₁)
    (N := max N₁ N₂)
    (fun x hx y hy φ F hμ hF h0 i =>
      (hN₁ x hx y hy φ F hμ hF h0 i).trans (by exact_mod_cast le_max_left N₁ N₂))
    (fun x hx y hy φ F hμ hF h0 i =>
      (hN₂.of_isImageSet hΦ himg x hx y hy φ F hμ hF h0 i).trans
        (by exact_mod_cast le_max_right N₁ N₂)) (modelGenerator hc hdis)
    (fun x => (modelGenerator hc hdis).injective.mem_set_image.symm) m m hJ₀ hJ₁ ho₀ ho₁
    fun x _ y _ n _ hn => ?_).trans
    (coordinateMatched_of_isPointedDiffeomorphism Φ hΦ hk₁ himg hS₁ h₁) (by rw [hk₁]; exact one_pos)
  obtain ⟨e, he⟩ := horb x y n hn
  exact ⟨e, fun O φ ψ hμ hO hO' => (he O φ ψ hμ hO hO').1⟩

variable {M : Canon.ClosedOrientedManifold 3} [ConnectedSpace M.carrier] {A B : Stage M}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}

/-- **The two stages of a bend are matched** on the generators of a structure, where both have a
strong domain antichain on them. -/
theorem coordinateMatched_of_isBendStep (h : Stage.IsBendStep A B) (hA : IsSide A.side)
    (hD : A.diagram.IsAdmissible) (hAs : HasStrongDomainAntichain A.diagram (A.spinSet s))
    (hBs : HasStrongDomainAntichain B.diagram (B.spinSet s)) (f : Flavour) :
    CoordinateMatched f A.diagram B.diagram (A.spinSet s) (B.spinSet s) :=
  let ⟨_, _, hg, hw, ⟨m, hq⟩, hs⟩ := h.exists_isStabilisedSet_spinSet hA
  coordinateMatched_of_isStabilisationMap A.k_eq_one hD hg hw m hq (hs s)
    (Stage.isClassClosed_spinSet hA s) (Stage.isClassClosed_spinSet (h.isSide hA) s) hAs hBs f

end RefinedNotions.SignedNaturality

end
