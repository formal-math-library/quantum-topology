import Canon.Other.Proofs.Lemmas.Knot.ProjectionPlanar
import Canon.Other.Proofs.Lemmas.KnotPolynomial.JonesLink
import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanTypes
import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanUniqueness
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QInvariant
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SkeinInvariantMaps
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Uniqueness

/-!
# Special parameters of the HOMFLY-PT and Kauffman polynomials

Skein invariants are unique if `z` is not a zero divisor, so at the parameters of the Jones
polynomial, of the Conway polynomial and of `Q` the two polynomials are these invariants.
-/

noncomputable section

namespace Canon

open LaurentPolynomial
open UnorientedDiagram (classicalBracket curlFactor)

variable {R S : Type*} [CommRing R] [CommRing S] {z : R}

/-- A homomorphism of the values carries a Kauffman polynomial to one. -/
theorem IsKauffmanPolynomial.map (f : R →+* S) {a : Rˣ} {F : NonemptyLinkType → R}
    (h : IsKauffmanPolynomial a z F) :
    IsKauffmanPolynomial (Units.map f.toMonoidHom a) (f z) fun T => f (F T) := by
  obtain ⟨Φ, hΦ, hF⟩ := h
  exact ⟨fun D => f (Φ D), hΦ.map f, fun L hL D hD => by
    simp only [hF L hL D hD, map_mul, ← map_zpow]
    rfl⟩

/-- With `v = y²` and `z = y - y⁻¹` a HOMFLY-PT invariant is the Jones polynomial at
`t ^ (1 / 2) = y`. -/
theorem IsHomflyInvariant.eq_eval₂_jonesPolynomial {y : Rˣ} {P : NonemptyLinkType → R}
    (hP : IsHomflyInvariant (y ^ 2) z P) (hz : z = y - (↑y⁻¹ : R)) (hreg : IsLeftRegular z)
    {L : Link} (hL : L.numComponents ≠ 0) {D : LinkDiagram} (hD : D.Represents L) :
    P (.of L hL) = eval₂ (Int.castRingHom R) y D.jonesPolynomial := by
  obtain ⟨P₁, hP₁, hval⟩ := exists_isHomflyInvariant_jones 1
    (v := (isUnit_T (R := ℤ) 2).unit) (by simp)
  have h₁ : IsHomflyInvariant (y ^ 2) z
      fun T => eval₂ (Int.castRingHom R) y (P₁ T) := by
    convert hP₁.map (eval₂ (Int.castRingHom R) y) using 1
    · ext; simp
    · rw [hz, map_sub, eval₂_T, eval₂_T]; simp
  rw [hP.unique hreg h₁]
  show eval₂ _ _ (P₁ (.of L hL)) = _
  rw [hval L hL D hD,
    show AddMonoidHom.mulLeft (1 : ℤ) = AddMonoidHom.id ℤ from AddMonoidHom.ext one_mul]
  simp

/-- With `v = 1` and `z = y - y⁻¹` a HOMFLY-PT invariant is the Conway polynomial at
`t ^ (1 / 2) = y` in the variable of the Alexander polynomial. -/
theorem IsHomflyInvariant.eq_eval₂_conwayToAlexander {y : Rˣ} {P : NonemptyLinkType → R}
    (hP : IsHomflyInvariant (1 : Rˣ) z P) (hz : z = y - (↑y⁻¹ : R)) (hreg : IsLeftRegular z)
    {N : NonemptyLinkType → Polynomial ℤ} (hN : IsConwayInvariant N) (X : NonemptyLinkType) :
    P X = eval₂ (Int.castRingHom R) y (conwayToAlexander (N X)) := by
  have h₁ : IsHomflyInvariant (1 : Rˣ) z
      fun T => eval₂ (Int.castRingHom R) y (conwayToAlexander (N T)) := by
    convert hN.isHomflyInvariant.map (eval₂ (Int.castRingHom R) y) using 1
    · exact (map_one _).symm
    · rw [hz, map_sub, eval₂_T, eval₂_T]; simp
  rw [hP.unique hreg h₁]

/-- With `a = -q⁻³` and `z = q + q⁻¹` a Kauffman polynomial is the Jones polynomial at
`t ^ (1 / 4) = q`. -/
theorem IsKauffmanPolynomial.eq_eval₂_jonesPolynomial {q : Rˣ} {F : NonemptyLinkType → R}
    (hF : IsKauffmanPolynomial (-q ^ (-3 : ℤ)) z F) (hz : z = q + (↑q⁻¹ : R))
    (hreg : IsLeftRegular z) {L : Link} (hL : L.numComponents ≠ 0) {D : LinkDiagram}
    (hD : D.Represents L) :
    F (.of L hL) = eval₂ (Int.castRingHom R) (q ^ 2) D.jonesPolynomial := by
  obtain ⟨Φ, hΦ, hF⟩ := hF
  set g := eval₂ (Int.castRingHom R) q⁻¹ with hg
  have h₁ : IsKauffmanLambda (-q ^ (-3 : ℤ)) z fun E => g (classicalBracket E) := by
    convert isKauffmanLambda_classicalBracket.map g using 1
    · ext
      simp [hg, curlFactor, zpow_neg]
    · rw [hz, hg, map_add, eval₂_T, eval₂_T]
      simp [add_comm]
  have hsubst : eval₂ (Int.castRingHom R) (q ^ 2) =
      g.comp jonesToBracketVariable.toRingHom := by
    refine AddMonoidAlgebra.ringHom_ext (fun r => ?_) fun n => ?_
    · show _ = g (jonesToBracketVariable (C r))
      rw [jonesToBracketVariable_C]
      show eval₂ _ _ (C r) = _
      rw [hg, eval₂_C, eval₂_C]
    · show _ = g (jonesToBracketVariable (T n))
      rw [jonesToBracketVariable_T]
      show eval₂ _ _ (T n) = _
      rw [hg, eval₂_T, eval₂_T, inv_zpow', ← zpow_natCast q 2, ← zpow_mul]
      norm_num
  have hDL : D.toUnorientedDiagram.Represents L :=
    .of_linkDiagram hD (UnorientedDiagram.isIso_refl _)
  have hne : D.numComponents ≠ 0 := hD.numComponents_eq ▸ hL
  rw [hF L hL D hD, hΦ.eq_of_represents hreg h₁ hDL, hsubst]
  show _ * g (classicalBracket _) = g (jonesToBracketVariable D.jonesPolynomial)
  rw [UnorientedDiagram.classicalBracket_of_isPlanar hDL.isPlanar hne,
    LinkDiagram.jonesToBracketVariable_jonesPolynomial, LinkDiagram.jonesPolynomialA, map_mul,
    map_mul, hg, eval₂_C, eval₂_T]
  congr 1
  have hu : (-q ^ (-3 : ℤ)) ^ (-D.writhe) = Units.map (Int.castRingHom R).toMonoidHom
      (-3 * D.writhe).negOnePow * q⁻¹ ^ (-3 * D.writhe) := by
    rw [← neg_one_mul, mul_zpow, show (-3 * D.writhe).negOnePow = (-D.writhe).negOnePow from
      Int.negOnePow_eq_iff _ _ |>.2 ⟨-D.writhe, by ring⟩, Int.negOnePow_def, map_zpow,
      inv_zpow', ← zpow_mul]
    congr 2
    · ext; simp
    · ring
  rw [hu]
  rfl

/-- A Kauffman polynomial with `a = 1` is the `Q` invariant of the link without orientation. -/
theorem IsQInvariant.eq_kauffmanPolynomial (hz : IsLeftRegular z)
    {Q : NonemptyUnorientedLinkType → R} (hQ : IsQInvariant z Q) {F : NonemptyLinkType → R}
    (hF : IsKauffmanPolynomial (1 : Rˣ) z F) {L : Link} (hL : L.numComponents ≠ 0) :
    Q (.of L hL) = F (.of L hL) := by
  obtain ⟨Φ, hΦ, hF⟩ := hF
  obtain ⟨D, hD⟩ := L.exists_represents
  rw [hF L hL D hD, one_zpow, Units.val_one, one_mul]
  exact hQ.eq_kauffmanLambda hz hΦ hL (.of_linkDiagram hD (UnorientedDiagram.isIso_refl _))

end Canon
