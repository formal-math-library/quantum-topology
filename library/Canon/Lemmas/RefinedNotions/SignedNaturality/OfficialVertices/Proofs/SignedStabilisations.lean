/-
The Floer groups over the integers of stabilised vertices.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.SignedNecks
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.CrossingHoms
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.SignedGroups
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.StabilisedReadings

/-!
# Stabilised vertices with signs

The Floer groups over the integers of the vertices of a manifold are signed groups.  For a long neck
between a vertex and its stabilisation the isomorphism `x ↦ x × {p}` of their signed groups is a map
of the theory of necks between them.

## Main definitions

* `RefinedNotions.SignedNaturality.signedStabilisations`: the Floer groups over the integers are read
  off the theories of necks with signs.
-/

open FloerAnalysis Bruschlinsky
open FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality hiding circleComplex
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- The zero classes agree. -/
theorem agreeOn_zero {P Q : PointedDiagram} {Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface}
    {L : Submodule ℤ (H1 P.Surface →ₗ[ℤ] ℤ)} : AgreeOn Φ L 0 0 := fun l _ => by
  rw [map_zero, map_zero, map_zero]

variable [Fact (1 ≤ (3 : ℝ≥0∞))]
  {X : BasedThreeManifold}
  (s : X.SpinClass)

/-- **The Floer groups over the integers** of stabilised vertices, read off the theories of necks
with signs. -/
def signedStabilisations : StabilisedGroups signedNecks s where
  toOwnGroups := signedGroups s
  crossing {n n' o o'} ho ho' {K ε J' k} hp hg hs hK hlong hi {m} hm {c} hc {e} he {hd hd' j} hj
      {E N i b hb} h₀ {ψ ψ'} hold hlower hupper {S a₁ b₁} hNa hNb {ha hb₁ hx Z r S' ha' hb' hx' Z'
      q} hr hq hS hS' {hk hS₀} := by
    subst hj
    have e := h₀.choose_spec.choose_spec
    obtain ⟨g, hg, key⟩ := exists_isCrossingHom_circleTwist hp hg hi
      (ho.exists_isAbsolute hd (cls_classMap 0)).choose_spec
      (ho'.exists_isAbsolute hd' (cls_classMap 0)).choose_spec hlong.2.1
      (isLowRegular_of_isLongNeck hlong hd' (by norm_num) ENNReal.ofNat_ne_top) hm hc he e.2.2.1
      e.2.2.2 hold hlower hupper hNa hNb hr hq hS hS' (hasTranslateIsos _ hk _ hS₀) hk hS₀
      ((cls_classMap 0).trans e.1.symm) ((cls_classMap 0).trans e.2.1.symm) agreeOn_zero.classMap
      agreeOn_zero.classMap
    exact ⟨g, hg, fun _ _ => key⟩

end RefinedNotions.SignedNaturality
