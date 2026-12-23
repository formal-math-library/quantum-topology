/-
The skein algebra of the torus has no zero divisors.
-/
import Canon.Lemmas.QuantumTorus.OreDomain
import Canon.Lemmas.Skein.TorusCenter
import Canon.Lemmas.Surface.PuncturedClassification
import Canon.Lemmas.Surface.TorusType

/-!
# The skein algebra of the torus has no zero divisors

By the theorem of Frohman and Gelca the Kauffman bracket skein algebra of the torus is the
symmetric part of the quantum torus of the lattice `ℤ × ℤ` with the determinant form, a subring
of a twisted group algebra of `ℤ × ℤ`, which has no zero divisors over a domain.  The smooth
classification of surfaces carries this to every oriented surface of genus one.

## Main results

* `Skein.SkeinAlgebra.noZeroDivisors_torusOrientation`: the torus `Circle × Circle` with its
  standard orientation.
* `Skein.SkeinAlgebra.noZeroDivisors_of_isOfType_torus`: every oriented closed surface of genus
  one, over every domain and at every unit.
-/

open scoped Manifold ContDiff

namespace Skein

namespace SkeinAlgebra

variable (R : Type*) [CommRing R] [IsDomain R] (A : Rˣ)

/-- Over a domain and at every unit `A`, the skein algebra of the torus `Circle × Circle` with
its standard orientation has no zero divisors: it is isomorphic to the symmetric part of a
quantum torus. -/
theorem noZeroDivisors_torusOrientation :
    NoZeroDivisors (SkeinModule (thickenedOrientation Surface.torusOrientation) R A) := by
  obtain ⟨⟨Υ, -⟩, -⟩ := exists_algEquiv_symmetricSubalgebra_detForm_of_span
    (span_repFamily_torusThreaded_eq_top _ _ (span_curveClass_torus_eq_top _ _)) R A
  exact Υ.injective.noZeroDivisors Υ (map_zero Υ) (map_mul Υ)

/-- **The skein algebra of a closed surface of genus one has no zero divisors.**  Let `F` be an
oriented smooth surface of type `(1, 0, 0)`, a torus, charted over any model.  Over a domain `R`
and at every unit `A` of `R` its Kauffman bracket skein algebra has no zero divisors. -/
theorem noZeroDivisors_of_isOfType_torus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F] [IsManifold I ∞ F]
    (o : Manifold.Orientation I F) (hF : Surface.IsOfType F 1 0 0) :
    NoZeroDivisors (SkeinModule (thickenedOrientation o) R A) := by
  obtain ⟨Φ, hΦ⟩ := Surface.exists_diffeomorph_of_isOfType_punctured o Surface.torusOrientation hF
    Surface.isOfType_torus
  have := noZeroDivisors_torusOrientation R A
  exact (mapAlgEquiv (R := R) (A := A) Φ hΦ).injective.noZeroDivisors _ (map_zero _) (map_mul _)

end SkeinAlgebra

end Skein
