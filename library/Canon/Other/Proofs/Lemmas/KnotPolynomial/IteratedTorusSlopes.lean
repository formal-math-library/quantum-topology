import Canon.Other.Proofs.Knot.Sphere.IteratedTorusKnot
import Canon.Other.Proofs.Lemmas.Braid.CodeSoundness
import Canon.Other.Proofs.Lemmas.Knot.Cable.Exists
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.Realized
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.TubeChange
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.TubeFrame
import Canon.Other.Proofs.Lemmas.Knot.SatelliteClosure.Main
import Canon.Other.Proofs.Lemmas.KnotPolynomial.BranchSurfaces
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CableFormula.Companion
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CableFormula.KnotLevel
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Cable.Jones
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesSmall
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.LinkTypes

/-!
# The slope conjectures for iterated torus knots

The cabling formula for smooth cables and induction on the cablings give the branches of both
extreme degrees of an iterated torus knot together with surfaces that realise them.

## Main results

* `Canon.Knot.IsCable.coloredJones_eq`
* `Canon.Knot.IsIteratedTorusKnot.slopeConjectures`
-/

noncomputable section

open Set Topology LaurentPolynomial Filter

namespace Canon

open CableSurface

open BraidWord CableFormula in
/-- The cabling formula for a smooth cable with positive winding number. -/
theorem Knot.IsCable.coloredJones_eq {K K' : Knot} {P : ℤ} {Q : ℕ} (h : Knot.IsCable P Q K K')
    (hQ : 2 ≤ Q) {D D' : LinkDiagram} (hD : D.Represents K.1) (hD' : D'.Represents K'.1) (n : ℕ) :
    D'.coloredJones n = T (-(P * Q * ((n : ℤ) ^ 2 - 1))) *
      CableDegree.cableSum P Q D.coloredJones (fun _ => 1) n := by
  obtain ⟨hco, τ, L, ho, hS, hs, hK, hL, hiso⟩ := h
  have hQ0 : (0 : ℤ) < Q := by exact_mod_cast (by omega : 0 < Q)
  obtain ⟨m, w, hm, hasc, hw, hwr, hwK⟩ :=
    exists_isAscending_represents_writhe_le K.2 (min (-|P|) 0)
  have hnn : 0 ≤ P - Q * w.closureDiagram.writhe := by
    have h1 : w.closureDiagram.writhe ≤ 0 := hwr.trans (min_le_right _ _)
    have h2 : w.closureDiagram.writhe ≤ -|P| := hwr.trans (min_le_left _ _)
    have h3 : (Q : ℤ) * w.closureDiagram.writhe ≤ w.closureDiagram.writhe := by
      nlinarith
    linarith [neg_abs_le P]
  obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le hnn
  have hP : P = p + Q * w.closureDiagram.writhe := by linarith
  have hpQ : Nat.Coprime p Q := by
    have := hco.add_mul_left_left (-w.closureDiagram.writhe)
    rw [show P + Q * -w.closureDiagram.writhe = (p : ℤ) by linarith] at this
    exact Nat.isCoprime_iff_coprime.1 this
  have hwiso : K.1.IsIsotopic w.closedLink :=
    hwK.isIsotopic w.isProjectionOf_closedLink.represents
  have hsat := isIsotopicUnoriented_satellite_of_cablePattern hw hQ hpQ ho hS hs hK
    hwiso.isIsotopicUnoriented (hP ▸ hL)
  let u := toWord ((m + 1) * Q) (satelliteLetters Q (torusLetters Q p) (natLetters w))
  have hrep : u.closureDiagram.Represents u.closedLink :=
    u.isProjectionOf_closedLink.represents
  let U : Knot := ⟨u.closedLink, (hsat.numComponents_eq.symm.trans L.2 : _)⟩
  have hsum := coloredJones_eq_of_represents_satellite (K := K.1) (K' := u.closedLink)
    (D' := u.closureDiagram) hm hQ hpQ hw hasc hP hD hrep hwK hrep n
  rw [Knot.coloredJones_eq_of_isIsotopicUnoriented (K' := U) hD' hrep (hiso.trans hsat), hsum]
  simp [CableDegree.cableSum, CableDegree.cableTerm, summandWeight]

/-- The coloured Jones polynomials of an unknot are the quantum integers. -/
theorem Knot.coloredJones_eq_of_isUnknot {K : Knot} (h : K.1.IsUnknot) {D : LinkDiagram}
    (hD : D.Represents K.1) (n : ℕ) : D.coloredJones n = bracketQInt n := by
  have hc := represents_circles_of_isUnknot h
  rw [Knot.coloredJones_eq_of_isIsotopicUnoriented hD hc (Link.isIsotopicUnoriented_refl _)]
  rcases n with _ | m
  · have := LinkDiagram.coloredJones_neg (hc.isKnotDiagram_iff.2 K.2) 0
    simp only [neg_zero] at this
    rw [Nat.cast_zero, show (LinkDiagram.circles 1).coloredJones 0 = 0 from
      (mul_eq_zero.1 ((two_mul _).trans (eq_neg_iff_add_eq_zero.1 this))).resolve_left fun h2 => by
        simpa using congrArg (fun x : ℤ[T;T⁻¹] => x.coeff 0) h2]
    simp [bracketQInt, qInt, qNat]
  · exact LinkDiagram.coloredJones_circle m

/-- An iterated torus knot is realised in every smooth Seifert-framed tube about it. -/
theorem Knot.IsIteratedTorusKnot.isRealized {K : Knot} (h : Knot.IsIteratedTorusKnot K) :
    ∀ {τ : SolidTorus → SphereThree} (hτ : IsTube τ), IsOrientationPreservingTube τ →
      IsSeifertFramed τ → Canon.IsSmoothTube τ → tubeCore τ = K.1.sphereImage →
        ∀ {D : LinkDiagram}, D.Represents K.1 → IsRealized hτ D.coloredJones := by
  induction h with
  | @unknot K hu =>
    intro τ hτ ho hn hs hK D hD
    exact .inl ⟨isUnknottedTube_of_isUnknot hu hτ ho hn hs hK,
      Knot.coloredJones_eq_of_isUnknot hu hD⟩
  | @cable p q C K hC hc ih =>
    intro τ' hτ' ho' hn' hs' hK' D' hD'
    obtain ⟨P, Q, hQ, hcab⟩ := hc.exists_natCast
    obtain ⟨D, hD⟩ := C.1.exists_represents
    have hf := hcab.coloredJones_eq hQ hD hD'
    obtain ⟨hco, σ, L, ho, hn, hs, hC', hL, hiso⟩ := hcab
    have hσ := ho.isTube
    obtain ⟨f, hfo, hfσ⟩ := hσ
    have h1 : IsRealized (isTube_cableTube (one_le_two.trans hQ) hfo hfσ hco) D'.coloredJones :=
      (ih ho.isTube ho hn hs hC' hD).cable hQ hco _
        (fun m => LinkDiagram.coloredJones_neg (hD.isKnotDiagram_iff.2 C.2) m) hf
    obtain ⟨e, ε, hε, he⟩ := exists_exteriorHomeomorph_of_isIsotopicUnoriented hiso.symm
      (isTube_cableTube (one_le_two.trans hQ) hfo hfσ hco) hτ'
      (isOrientationPreservingTube_cableTube _ ho hco) ho'
      (isSeifertFramed_cableTube _ C ho hn hC' hco) hn' (isSmoothTube_cableTube _ hs hco) hs'
      ((tubeCore_cableTube _ σ).trans hL.symm) hK'
    exact h1.map e hε he

/-- Iterated torus knots satisfy the slope conjecture and, with their mirror images, the strong
slope conjecture on every branch. -/
theorem Knot.IsIteratedTorusKnot.slopeConjectures {K : Knot}
    (h : Knot.IsIteratedTorusKnot K) :
    K.SatisfiesSlopeConjecture ∧ K.HasMaxDegreeSurfaces ∧
      Knot.HasMaxDegreeSurfaces ⟨K.1.mirror, K.2⟩ := by
  obtain ⟨ψ, hψ, hn, hK⟩ := K.exists_seifertTubeLift
  obtain ⟨D, hD⟩ := K.1.exists_represents
  have ho := hψ.isOrientationPreservingTube
  obtain ⟨⟨a, b, c, hq, hS⟩, a', b', c', hq', hS'⟩ :=
    (h.isRealized hψ.isTube ho hn hψ.isSmoothTube hK hD).branchesRealized
  exact K.slopeConjectures_of_branchesRealized hD
    ⟨a, b, c, hq, fun n => hK ▸ (hS n).hasSurfaceOfSlopeAndRatio ho hn⟩
    ⟨a', b', c', hq', fun n => hK ▸ (hS' n).hasSurfaceOfSlopeAndRatio ho hn⟩

end Canon

end
