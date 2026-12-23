import Canon.Other.Proofs.Knot.Families.TwoBridge.NormalForm
import Canon.Other.Proofs.Lemmas.Braid.CodeSoundness
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.Knot
import Canon.Other.Proofs.Lemmas.Knot.DiagramOrientation
import Canon.Other.Proofs.Lemmas.Knot.DiffeoIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Move
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.PlatPicture
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Reverse

/-!
# Two-bridge knots are plats of twist words

A knot drawn by the denominator closure of a rational tangle is isotopic to a knot on the plat of
the twist word of the continued fraction.

## Main results

* `Canon.PlatModel.exists_knot_image_platSet_twistWord`
* `Canon.Link.IsTwoBridgeOfType.exists_knot_image_platSet`
-/

noncomputable section

namespace Canon

open UnorientedVirtualTangleDiagram (rationalTangle denominatorClosure rationalTangleAux
  natAbs_continuedFractionPair_le_one numCrossings_rationalTangleAux)

/-- A code of a knot with a crossing has no free circle. -/
lemma UnorientedDiagram.Represents.numFreeCircles_eq_zero {U : UnorientedDiagram} {L : Link}
    (hU : U.Represents L) (hL : L.IsKnot) (hc : 0 < U.numCrossings) : U.numFreeCircles = 0 := by
  have h := hU.numComponents_eq.trans hL
  have hclass : 0 < numClassesUnder U.edge U.opposite :=
    Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ
      ((⟨0, hc⟩, 0) : Fin U.numCrossings × Fin 4))⟩
  unfold UnorientedDiagram.numComponents at h
  omega

/-- A knot drawn by the denominator closure of a rational tangle with a crossing is isotopic to a
knot on the plat of the twist word. -/
theorem PlatModel.exists_knot_image_platSet_twistWord {l : List ℤ} {K : Knot}
    (h : (denominatorClosure (rationalTangle l)).Represents K.1)
    (hc : 0 < (denominatorClosure (rationalTangle l)).numCrossings) :
    ∃ K' : Knot, K.1.IsIsotopic K'.1 ∧
      K'.1.image = PlatModel.platSet (PlatModel.twistWord true l) := by
  have hfree := h.numFreeCircles_eq_zero K.2 hc
  obtain ⟨L₀, hL₀⟩ := PlatModel.exists_link_image_platSet (PlatModel.twistWord_image true l)
  set Φ := PlatModel.pictureMap true l
  obtain ⟨ψ, hψ⟩ := AmbientIsotopy.exists_eq_of_det_pos Φ.contDiff Φ.symm.contDiff
    Φ.symm_apply_apply Φ.apply_symm_apply (PlatModel.det_fderiv_pictureMap_pos true l)
  have himg : (L₀.move ψ).image = PlatModel.viewSet true l := by
    rw [PlatModel.viewSet, ← hL₀, Link.image, Link.image, Set.image_iUnion]
    refine Set.iUnion_congr fun i => ?_
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun t => hψ _)
  obtain ⟨D, hD, hiso⟩ := PlatModel.exists_isProjectionOf_viewSet l (L₀.move ψ) himg hfree
  obtain ⟨E, hE, r, hr⟩ := h
  obtain ⟨r', hr'⟩ := hD.exists_represents_of_isIso (hiso.trans hE.symm)
  have hu : L₀.IsIsotopicUnoriented K.1 :=
    (Link.IsIsotopic.isIsotopicUnoriented (L₀.isIsotopic_move ψ)).trans
      (Link.IsIsotopicUnoriented.trans ⟨r', hr'.isIsotopic hr⟩
        (Link.IsIsotopicUnoriented.symm ⟨r, Link.isIsotopic_refl _⟩))
  obtain ⟨s, hs⟩ := hu
  exact ⟨⟨L₀.reverseComponents s, hs.numComponents_eq.trans K.2⟩, hs.symm,
    (Link.image_reverseComponents_eq s).trans hL₀⟩

/-- A two-bridge knot `b(p, m)` with `p > 1` is isotopic to a knot on the plat of the twist word of
a continued fraction whose denominator has size `p`. -/
theorem Link.IsTwoBridgeOfType.exists_knot_image_platSet {p : ℕ} {m : ℤ} {K : Knot}
    (h : K.1.IsTwoBridgeOfType p m) (hp : 1 < p) :
    ∃ l : List ℤ, (continuedFractionPair l).2.natAbs = p ∧ ∃ K' : Knot,
      K.1.IsIsotopic K'.1 ∧ K'.1.image = PlatModel.platSet (PlatModel.twistWord true l) := by
  obtain ⟨l, hrep, hpair⟩ := h
  have hd : (continuedFractionPair l).2.natAbs = p := by
    rcases hpair with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  refine ⟨l, hd, PlatModel.exists_knot_image_platSet_twistWord hrep ?_⟩
  show 0 < (rationalTangleAux true l).numCrossings
  rw [numCrossings_rationalTangleAux, Nat.pos_iff_ne_zero]
  intro h0
  have := (natAbs_continuedFractionPair_le_one l h0).2
  omega

end Canon

end
