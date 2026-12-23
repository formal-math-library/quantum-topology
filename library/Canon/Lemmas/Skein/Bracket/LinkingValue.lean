/-
The Kauffman bracket at twelfth roots of unity is the linking value.
-/
import Canon.Lemmas.Skein.Bracket.Free
import Canon.Lemmas.Skein.EuclideanLinkingFunctional

/-!
# The Kauffman bracket at twelfth roots of unity

For a unit `A` of a commutative ring with `A ^ 12 = 1`, the Kauffman bracket of a framed link of
`ℝ³` with `c` components and total self-linking number `σ` modulo `4` is
`(-A² - A⁻²) ^ c * (-A³) ^ σ`.  Indeed the skein module of `ℝ³` is free of rank one on the class
of the empty link, and both the Kauffman bracket and the linking functional are linear forms on
it with the value `1` on that class.

## Main results

* `Skein.FramedLink.bracket_eq_linkingValue`: the Kauffman bracket is the linking value.
* `Skein.SkeinModule.mk_eq_linkingValue_smul`: the class of a framed link of `ℝ³` is its linking
  value times the class of the empty link.
* `Skein.SkeinModule.mk_eq_mk_of_linkingValue_eq`: framed links with the same number of
  components and the same total self-linking number modulo `4` have the same class.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- **The Kauffman bracket at a twelfth root of unity.**  If `A ^ 12 = 1`, the Kauffman bracket
of a framed link of `ℝ³` with `c` components and total self-linking number `σ` modulo `4` is
`(-A² - A⁻²) ^ c * (-A³) ^ σ`. -/
theorem FramedLink.bracket_eq_linkingValue (hA : A ^ 12 = 1)
    (L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :
    (L.bracket A : R) = linkingValue R A 1 L := by
  have h := congrArg (linkingFunctional R A hA) (SkeinModule.mk_eq_bracket_smul A L)
  rw [map_smul, linkingFunctional_mk, linkingFunctional_mk, linkingValue_empty, smul_eq_mul,
    mul_one] at h
  exact h.symm

namespace SkeinModule

/-- If `A ^ 12 = 1`, the class of a framed link of `ℝ³` with `c` components and total
self-linking number `σ` modulo `4` is `(-A² - A⁻²) ^ c * (-A³) ^ σ` times the class of the empty
link. -/
theorem mk_eq_linkingValue_smul (hA : A ^ 12 = 1)
    (L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :
    mk (Manifold.Orientation.euclidean 3) R A L =
      linkingValue R A 1 L • mk (Manifold.Orientation.euclidean 3) R A ∅ := by
  rw [mk_eq_bracket_smul A L, FramedLink.bracket_eq_linkingValue hA L]

/-- If `A ^ 12 = 1`, two framed links of `ℝ³` with the same linking value, for instance with
the same number of components and the same total self-linking number modulo `4`, have the same
class in the skein module. -/
theorem mk_eq_mk_of_linkingValue_eq (hA : A ^ 12 = 1)
    {L L' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (h : linkingValue R A 1 L = linkingValue R A 1 L') :
    mk (Manifold.Orientation.euclidean 3) R A L =
      mk (Manifold.Orientation.euclidean 3) R A L' := by
  rw [mk_eq_linkingValue_smul hA L, mk_eq_linkingValue_smul hA L', h]

end SkeinModule

end Skein
