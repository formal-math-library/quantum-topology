/-
The diagrams of a tangle, with and without orientation.
-/
import Canon.Lemmas.Links3.Proofs.Tangle.BoxPresents
import Canon.Lemmas.Links3.Proofs.Tangle.OrientedCode
import Canon.Lemmas.Links3.Proofs.Tangle.SlabClass
import Canon.Lemmas.Tangle.CodeChain
import Canon.Other.Proofs.Lemmas.Knot.Tangle.CodeIso
import Canon.Published3.Tangle.DiagramOf

/-!
# The diagrams of a tangle

A code represents a tangle in the slab, in the sense of the proofs, exactly when the official code
is a diagram of the official tangle in a box (`Published3.Links.Slab.toOriented`), with and without
orientation.

## Main results

* `Published3.Links.Slab.represents_iff`: oriented tangles.
* `Published3.Links.Slab.represents_unoriented_iff`: unoriented tangles.
-/

open Set

namespace Published3.Links.Slab

open PlanarCode (rawCode)

variable {n m : ℕ}

/-- **Diagrams of oriented tangles.** An oriented code represents a tangle in the slab exactly when
the official code is a diagram of the official tangle. -/
theorem represents_iff (D : Canon.VirtualTangleDiagram (n + m)) (T : Canon.Tangle n m) :
    D.Represents T ↔ ∃ hD : (rawCode D.toUnorientedVirtualTangleDiagram).IsPlanar,
      IsDiagramOfTangle ((rawCode D.toUnorientedVirtualTangleDiagram).toPD hD)
        (TangleB.PD.Orientation.ofRaw (orientation D)) (toOriented T).tangle := by
  have key (T' : Canon.Tangle n m) : D.IsProjectionOf T' ↔
      (rawCode D.toUnorientedVirtualTangleDiagram).IsPlanar ∧
        (rawCode D.toUnorientedVirtualTangleDiagram).Presents (orientation D)
          (toOriented T').tangle := by
    obtain ⟨R, h⟩ := exists_isBound T'
    rw [isProjectionOf_iff_presents D h, presents_toOriented_iff h]
    exact ⟨fun ⟨hp, hP⟩ => ⟨hp, hP⟩, fun ⟨hp, hP⟩ => ⟨hp, hP⟩⟩
  have hsigma {T' : Canon.Tangle n m} {k l : ℕ} {S : TangleB k l}
      (h : (toOriented T').toSigma = ⟨k, l, S⟩) :
      (rawCode D.toUnorientedVirtualTangleDiagram).Presents (orientation D)
        (toOriented T').tangle ↔
      (rawCode D.toUnorientedVirtualTangleDiagram).Presents (orientation D) S := by
    cases h
    rfl
  constructor
  · rintro ⟨T', hT, hD⟩
    obtain ⟨hp, hP⟩ := (key T').1 hD
    obtain ⟨k, l, S, S', hS, hS', hi⟩ := isotopic_of_isIsotopic hT
    cases hS
    exact ⟨hp, S', hi.symm, (hsigma hS').1 hP⟩
  · rintro ⟨hp, S, hS, hP⟩
    obtain ⟨S₁, hr, hf⟩ := hS.exists_rescaling
    have hP₁ := ((TangleB.PD.presents_toRaw _ _ _).2 hP).of_isRescaling hr
    obtain ⟨S₂, hg, hv⟩ := hP₁.1.exists_genericJoined_hasVerticalEnds
    have hf₂ := hf.symm.trans hg.fixedEndIsotopic
    obtain ⟨T', S', hS', hr'⟩ := exists_toOriented_of_hasVerticalEnds hf₂.width_eq.symm
      hf₂.height_eq.symm hv (hf₂.range_endPoint_eq.symm.trans (toOriented T).range_endPoint)
    exact ⟨T', isIsotopic_of_isotopic ⟨_, _, _, S', rfl, hS',
      .of_rescaling (.refl _) (hf₂.trans hr'.fixedEndIsotopic)⟩,
      (key T').2 ⟨hp, (hsigma hS').2 ((hP₁.of_genericJoined hg).of_isReparam hr')⟩⟩

/-- The reversal of components, on the tangles in a box. -/
theorem tangle_reverseComponents (T : Canon.Tangle n m) (r : Fin T.numArcs → Bool)
    (s : Fin T.numCircles → Bool) :
    (toOriented (T.reverseComponents r s)).tangle = (toOriented T).tangle.reverse r s := by
  have h := congrArg OrientedTangle.toSigma (toOriented_reverseComponents T r s)
  exact eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).2

/-- **Diagrams of unoriented tangles.** An unoriented code represents a tangle in the slab exactly
when the official code is a diagram of the unoriented tangle under the official tangle. -/
theorem represents_unoriented_iff (D : Canon.UnorientedVirtualTangleDiagram (n + m))
    (T : Canon.Tangle n m) :
    D.Represents T ↔ ∃ hD : (rawCode D).IsPlanar,
      IsDiagramOfUnorientedTangle ((rawCode D).toPD hD) (toOriented T).tangle := by
  have hplanar (D : Canon.UnorientedVirtualTangleDiagram (n + m)) :
      (rawCode D).IsPlanar ↔ D.IsPlanar :=
    (rawCode D).isPlanar_iff.trans (PlanarCode.isPlanar_agreement D).symm
  constructor
  · rintro ⟨D', hD, r, s, hT⟩
    obtain ⟨hp, S, hS, hP⟩ := (represents_iff D' _).1 hT
    obtain ⟨o, ho⟩ := exists_isoCarrying hD (orientation D')
    have hP' := ((TangleB.PD.presents_toRaw _ _ _).2 hP).of_isoCarrying ho
    rw [tangle_reverseComponents] at hS
    exact ⟨(hplanar D).2 (hD.isPlanar_iff.1 ((hplanar _).1 hp)), (toOriented T).tangle.reverse r s,
      TangleB.PD.Orientation.ofRaw o, rfl, rfl, TangleB.carrier_reverse _ r s, S, hS,
      (TangleB.PD.presents_toRaw _ _ _).1 hP'⟩
  · rintro ⟨hp, T', o, hw, hh, hc, S, hS, hP⟩
    obtain ⟨r, s, hr⟩ := TangleB.exists_isReparam_reverse_of_carrier_eq hw.symm hh.symm hc.symm
    have hP' := ((TangleB.PD.presents_toRaw _ _ _).2 hP).of_isoCarrying
      (isoCarrying_orient (D := D) o.toRaw)
    refine ⟨orient (D := D) o.toRaw, orient_isIso _, r, s, (represents_iff _ _).2
      ⟨(hplanar _).2 ((orient_isIso _).isPlanar_iff.2 ((hplanar D).1 hp)), S, ?_,
        (TangleB.PD.presents_toRaw _ _ _).1 hP'⟩⟩
    exact (tangle_reverseComponents T r s).symm ▸
      hS.trans (.of_rescaling (.refl _) hr.symm.fixedEndIsotopic)

end Published3.Links.Slab
