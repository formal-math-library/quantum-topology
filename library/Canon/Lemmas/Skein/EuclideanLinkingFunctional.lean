/-
The linking functional of the skein module of `ℝ³` with its standard orientation.
-/
import Canon.Lemmas.Skein.LinkingFunctional
import Canon.Lemmas.Skein.SkeinTripleLinking
import Canon.Lemmas.Skein.TrivialUnionLinking

/-!
# The linking functional of `ℝ³` at twelfth roots of unity

For a unit `A` of a commutative ring with `A ^ 12 = 1`, the assignment

`L ↦ (-A² - A⁻²) ^ c * (-A³) ^ σ`,

where `c` is the number of components of the framed link `L` of Euclidean 3-space and `σ` its
total self-linking number modulo `4`, respects the Kauffman bracket skein relations for the
standard orientation: the three links of a skein triple obey the table of
`Skein.IsSkeinTriple.selfLinking_cases`, and a union with a trivial framed knot keeps the total
self-linking number.  It therefore induces a linear functional on the skein module.

## Main definitions and results

* `Skein.IsTrivialUnion.selfLinking_eq`: a union with a trivial framed knot has the same total
  self-linking number.
* `Skein.linkingFunctional`, `Skein.linkingFunctional_mk`: the functional and its values.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- Adding a trivial framed knot to a framed link of Euclidean 3-space does not change its total
self-linking number modulo `4`. -/
theorem IsTrivialUnion.selfLinking_eq
    {o : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    {L L' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (h : IsTrivialUnion o L L') : L'.selfLinking = L.selfLinking := by
  obtain ⟨φ, hφ, hdisj, hL'⟩ := h
  exact FramedLink.selfLinking_trivialUnion hφ.contDiff (fun x => hφ.injective_fderiv x) hφ.2.2
    hdisj hL'

/-- **The linking functional of `ℝ³`.**  For `A ^ 12 = 1`, the linear functional on the Kauffman
bracket skein module of Euclidean 3-space with its standard orientation which sends the class of
a framed link with `c` components and total self-linking number `σ` modulo `4` to
`(-A² - A⁻²) ^ c * (-A³) ^ σ`. -/
def linkingFunctional (hA : A ^ 12 = 1) :
    SkeinModule (Manifold.Orientation.euclidean 3) R A →ₗ[R] R :=
  linkingFunctionalOfTable (Manifold.Orientation.euclidean 3) R A hA (e := 1) (Or.inl rfl)
    (fun _ _ _ h => h.selfLinking_cases (Or.inl rfl) fun φ hφ p => by
      rw [Int.cast_one, one_mul]
      exact hφ.det3_pos p)
    (fun _ _ h => h.selfLinking_eq)

/-- The value of the linking functional on the class of a framed link. -/
theorem linkingFunctional_mk (hA : A ^ 12 = 1)
    (L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :
    linkingFunctional R A hA (SkeinModule.mk (Manifold.Orientation.euclidean 3) R A L) =
      linkingValue R A 1 L :=
  linkingFunctionalOfTable_mk (Manifold.Orientation.euclidean 3) R A hA _ _ _ L

end Skein
