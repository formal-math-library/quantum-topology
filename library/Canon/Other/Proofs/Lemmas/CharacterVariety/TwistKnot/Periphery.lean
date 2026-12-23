import Canon.Other.Proofs.CharacterVariety.KnotAPolynomial
import Canon.Other.Proofs.Lemmas.CharacterVariety.APolynomial.Isotopy
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwistKnot.APolynomial
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwistKnot.Traversal
import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.MirrorPeriphery

/-!
# The A-polynomial of a knot with a twist knot diagram

A knot in general position with the diagram `J(2, l)` has in the Wirtinger group meridians `a`,
`b` with `w ^ n a = b w ^ n` and no other relation, `w = b a⁻¹ b⁻¹ a`, and up to conjugation its
meridian is `a` and its longitude that of the presentation or its inverse. So its A-polynomial is
`L - 1` times a curve, irreducible over `ℤ` of degree `rileyDegree n`.

## Main result

* `Canon.CharacterVariety.TwistKnot.exists_isKnotAPolynomial_of_visits`
* `Canon.CharacterVariety.TwistKnot.exists_isKnotAPolynomial_mirror_of_visits`
-/

noncomputable section

open Polynomial
open scoped MatrixGroups

namespace Canon.CharacterVariety.TwistKnot

open Canon.TwistKnot LinkDiagram

variable {l : ℤ} {D : UnorientedDiagram} (hl : l ≠ 0) (hD : HasTwistCode l D)

/-- The Wirtinger group of `J(2, l)`, its meridian and its longitude. -/
theorem exists_periphery :
    let x := segment hl hD 0
    let lam := x ^ (-turnCount hl hD (2 * l.natAbs + 4)) * turnProduct hl hD (2 * l.natAbs + 4)
    let n := relationExponent l
    ∃ a b c : (orientedDiagram hl hD).WirtingerGroup,
      word a b ^ n * a = b * word a b ^ n ∧
      (∀ A B : SL(2, ℂ), word A B ^ n * A = B * word A B ^ n →
        ∃ f : (orientedDiagram hl hD).WirtingerGroup →* SL(2, ℂ), f a = A ∧ f b = B) ∧
      c * x * c⁻¹ = a ∧
      (c * lam * c⁻¹ = longitude n a b ∨ c * lam * c⁻¹ = (longitude n a b)⁻¹) := by
  intro x lam n
  obtain ⟨hcl, hev, hod⟩ := clasp_turns hl hD
  -- two elements with the clasp relations are the images of the meridians at the band
  have hlift : ∀ X Y : SL(2, ℂ), ClaspRelations l X Y →
      ∃ f : (orientedDiagram hl hD).WirtingerGroup →* SL(2, ℂ),
        f x = X ∧ f (segment hl hD (2 * l.natAbs + 2)) = Y := by
    intro X Y h
    refine ⟨(isWirtingerLabelling_slotLabel hl hD h).hom fun _ => 1, ?_, ?_⟩
    · simp only [x, segment]
      rw [IsWirtingerLabelling.hom_arcGen]
      have hv : visit l 0 = (l.natAbs, true) := by simp [visit]
      show slotLabel l X Y (visit l 0).1 (portOut l (visit l 0)).2 = X
      rw [hv]
      exact ((slotLabel_clasp l X Y).1 portOut (.inr rfl)).1
    · simp only [segment]
      rw [IsWirtingerLabelling.hom_arcGen]
      have hv : visit l (2 * l.natAbs + 2) = (0, !firstPassOver l 0) := by
        simp [visit, show ¬ 2 * l.natAbs + 2 ≤ l.natAbs by omega,
          show 2 * l.natAbs + 2 ≠ l.natAbs + 1 by omega, hl]
      show slotLabel l X Y (visit l (2 * l.natAbs + 2)).1
        (portOut l (visit l (2 * l.natAbs + 2))).2 = Y
      rw [hv]
      exact (slotLabel_band X Y (c := 0) (by omega)).2.2.2.trans (by simp [signedTurns, bandSnd])
  rcases Int.even_or_odd' l with ⟨t, ht | ht⟩ <;> subst ht
  · have hn : n = t := by
      show relationExponent (2 * t) = t
      rw [relationExponent, if_pos (even_two_mul t)]
      omega
    obtain ⟨hQ, hrel, hlon⟩ := claspRelations_two_mul hcl
    obtain ⟨hcount, hprod⟩ := hev (even_two_mul t)
    rw [hn]
    refine ⟨x, _, 1, hrel, fun A B h => ?_, by group, .inl ?_⟩
    · obtain ⟨X, Y, hXY, -, hAB, -⟩ := exists_claspRelations (2 * t) (a := A) (b := B) (by
        rwa [show relationExponent (2 * t) = t from hn])
      obtain ⟨rfl, rfl⟩ := hAB (even_two_mul t)
      obtain ⟨f, hfx, hfy⟩ := hlift _ _ hXY
      exact ⟨f, hfx, by simp only [bandFst, map_mul, map_zpow, map_inv, hfy,
        show f (segment hl hD 0) = _ from hfx]⟩
    · rw [one_mul, inv_one, mul_one, ← hlon]
      simp only [lam, hcount, hprod]
      rw [show -(-(2 * t / 2) - (2 * t + 1) / 2 - 2) = t + t + 2 by omega]
  · have hn : n = -t := by
      show relationExponent (2 * t + 1) = -t
      rw [relationExponent, if_neg (Int.not_even_iff_odd.2 (odd_two_mul_add_one t))]
      omega
    obtain ⟨hQ, hrel, hlon⟩ := claspRelations_two_mul_add_one hcl
    obtain ⟨hcount, hprod⟩ := hod (odd_two_mul_add_one t)
    rw [hn]
    refine ⟨_, x, (x * (segment hl hD (2 * (2 * t + 1).natAbs + 2))⁻¹) ^ t, hrel,
      fun A B h => ?_, ?_, .inr ?_⟩
    · obtain ⟨X, Y, hXY, -, -, hAB⟩ := exists_claspRelations (2 * t + 1) (a := A) (b := B) (by
        rwa [show relationExponent (2 * t + 1) = -t from hn])
      obtain ⟨rfl, rfl⟩ := hAB (odd_two_mul_add_one t)
      obtain ⟨f, hfx, hfy⟩ := hlift _ _ hXY
      exact ⟨f, by simp only [bandFst, map_mul, map_zpow, map_inv, hfy,
        show f (segment hl hD 0) = _ from hfx], hfx⟩
    · simp only [bandFst, x, show (2 * t + 1) / 2 = t by omega]
    · rw [← hlon]
      simp only [lam, hcount, hprod]
      rw [show -(-((2 * t + 1) / 2) - (2 * t + 1 + 1) / 2 + 2) = t + (t + 1) - 2 by omega]

/-- A knot in general position with the diagram `J(2, l)` has a Seifert-framed tube and an
isomorphism of its group with one of the presentation, meridian to `a`, longitude to the
longitude or its inverse. -/
theorem exists_tube_periphery {M : Link} (hM : M.IsKnot)
    (V : (orientedDiagram hl hD).Visits M) :
    ∃ (τ : SolidTorus → SphereThree) (hτ : IsTube τ), IsOrientationPreservingTube τ ∧
      IsSeifertFramed τ ∧ tubeCore τ = M.sphereImage ∧
      ∃ (a b : (orientedDiagram hl hD).WirtingerGroup)
        (e : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl (1, 1)) ≃*
          (orientedDiagram hl hD).WirtingerGroup),
        word a b ^ relationExponent l * a = b * word a b ^ relationExponent l ∧
        (∀ A B : SL(2, ℂ),
          word A B ^ relationExponent l * A = B * word A B ^ relationExponent l →
          ∃ f : (orientedDiagram hl hD).WirtingerGroup →* SL(2, ℂ), f a = A ∧ f b = B) ∧
        e hτ.meridianClass = a ∧
        (e hτ.longitudeClass = longitude (relationExponent l) a b ∨
          e hτ.longitudeClass = (longitude (relationExponent l) a b)⁻¹) := by
  obtain ⟨τ, hτ, ho, hS, hcore, e, hμ, hlam⟩ := V.exists_seifertTube hM (traversal hl hD)
    (N := 2 * l.natAbs + 4) (by omega) (fun j hj => edge_traversal hl hD hj)
    (traversal_period hl hD).1 fun j h0 h => (traversal_period hl hD).2 j h0 h
  obtain ⟨a, b, c, hrel, hlift, hm, hl'⟩ := exists_periphery hl hD
  refine ⟨τ, hτ, ho, hS, hcore, a, b, e.trans (MulAut.conj c), hrel, hlift, ?_, ?_⟩
  · show c * e hτ.meridianClass * c⁻¹ = a
    rw [hμ]
    exact hm
  · show c * e hτ.longitudeClass * c⁻¹ = _ ∨ c * e hτ.longitudeClass * c⁻¹ = _
    rw [hlam]
    exact hl'

/-- Every knot in general position with the diagram `J(2, l)` has `L - 1` times an irreducible
curve of degree `rileyDegree` of the exponent of its relation as A-polynomial. -/
theorem exists_isKnotAPolynomial_of_visits (hn : relationExponent l ≠ 0) {M : Link}
    (hM : M.IsKnot) (V : (orientedDiagram hl hD).Visits M) :
    ∃ B : ℤ[X][X], Irreducible B ∧ B.natDegree = rileyDegree (relationExponent l) ∧
      IsKnotAPolynomial M.sphereImage ((X - 1) * B.map (mapRingHom (Int.castRingHom ℂ))) := by
  obtain ⟨τ, hτ, ho, hS, hcore, a, b, e, hrel, hlift, hme, hle⟩ :=
    exists_tube_periphery hl hD hM V
  obtain ⟨B, hB, hdeg, hA⟩ := exists_isAPolynomialOf hn hrel hlift hle
  refine ⟨B, hB, hdeg, τ, hτ, ho, hS, hcore, ?_⟩
  rw [← hme] at hA
  unfold IsAPolynomialOf at hA ⊢
  rwa [eigenvalueSet_mulEquiv] at hA

/-- So does its mirror image: the inverses of the generators satisfy the relation. -/
theorem exists_isKnotAPolynomial_mirror_of_visits (hn : relationExponent l ≠ 0) {M : Link}
    (hM : M.IsKnot) (V : (orientedDiagram hl hD).Visits M) :
    ∃ B : ℤ[X][X], Irreducible B ∧ B.natDegree = rileyDegree (relationExponent l) ∧
      IsKnotAPolynomial M.mirror.sphereImage
        ((X - 1) * B.map (mapRingHom (Int.castRingHom ℂ))) := by
  obtain ⟨τ, hτ, ho, hS, hcore, a, b, e, hrel, hlift, hme, hle⟩ :=
    exists_tube_periphery hl hD hM V
  obtain ⟨φ, hμ, hlam⟩ := hτ.exists_mirror_mulEquiv
  obtain ⟨hrel', hlon⟩ := relation_inv hrel
  have hlift' : ∀ A B : SL(2, ℂ),
      word A B ^ relationExponent l * A = B * word A B ^ relationExponent l →
      ∃ f : (orientedDiagram hl hD).WirtingerGroup →* SL(2, ℂ), f a⁻¹ = A ∧ f b⁻¹ = B := by
    intro A B h
    obtain ⟨f, hfa, hfb⟩ := hlift A⁻¹ B⁻¹ (relation_inv h).1
    exact ⟨f, by rw [map_inv, hfa, inv_inv], by rw [map_inv, hfb, inv_inv]⟩
  have hle' : φ.trans e (isTube_mirrorTube hτ).longitudeClass =
        longitude (relationExponent l) a⁻¹ b⁻¹ ∨
      φ.trans e (isTube_mirrorTube hτ).longitudeClass =
        (longitude (relationExponent l) a⁻¹ b⁻¹)⁻¹ := by
    rw [hlon, inv_inv, MulEquiv.trans_apply, hlam]
    exact hle.symm
  obtain ⟨B, hB, hdeg, hA⟩ := exists_isAPolynomialOf hn hrel' hlift' hle'
  refine ⟨B, hB, hdeg, mirrorTube τ, isTube_mirrorTube hτ,
    isOrientationPreservingTube_mirrorTube ho, isSeifertFramed_mirrorTube hS, ?_, ?_⟩
  · rw [tubeCore_mirrorTube, hcore, Link.sphereImage_mirror]
  · rw [show a⁻¹ = φ.trans e (isTube_mirrorTube hτ).meridianClass by
      rw [MulEquiv.trans_apply, hμ, map_inv, hme]] at hA
    unfold IsAPolynomialOf at hA ⊢
    rwa [eigenvalueSet_mulEquiv] at hA

end Canon.CharacterVariety.TwistKnot

end
