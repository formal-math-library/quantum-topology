import Canon.Lemmas.LanglandsSatake.Semisimple.Data
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.UnitExtensions

/-!
# The simple objects and their extensions in the Satake category

For the weight system of `(G, B, T)` the Satake category has a simple object `IC_μ` for each
dominant `μ`, and these are all the simple objects.  Their self-extensions split, and so do the
extensions of any object `IC_0` by `IC_μ` when `μ` is outside the cone.  These are the fields of
`LanglandsSatake.GradedFibreData` that need neither convolution nor cohomology.

## Main results

* `LanglandsSatake.exists_satakeFields`: the simple objects with their properties.
-/

universe u v

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedGeometry ClassicalLanglands
  LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] MatrixRealisation.smooth_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)

include hG

/-- **The simple objects of the Satake category and the extensions between them that split for
reasons of support alone.** -/
theorem exists_satakeFields {I : Type v} (S : WeightSystem I (X →+ ℤ))
    (hcone : S.cone = AddSubmonoid.closure P.positiveCoroots)
    (hdom : ∀ l, l ∈ S.dominant ↔ P.IsDominant l) :
    ∃ L : (X →+ ℤ) → ρ.SatakeCategory P,
      (∀ μ ∈ S.dominant, ρ.IsIntersectionCohomologySystem P μ (L μ)) ∧
      (∀ μ ∈ S.dominant, Simple (L μ)) ∧
      (∀ Z : ρ.SatakeCategory P, Simple Z → ∃ μ ∈ S.dominant, Nonempty (Z ≅ L μ)) ∧
      (∀ μ ∈ S.dominant, ∀ (E : ρ.SatakeCategory P) (f : L μ ⟶ E) (g : E ⟶ L μ)
        (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact → ∃ r : E ⟶ L μ, f ≫ r = 𝟙 _) ∧
      ∀ U : ρ.SatakeCategory P, ρ.IsIntersectionCohomologySystem P 0 U →
        ∀ μ ∈ S.dominant, μ ∉ S.cone → ∀ (E : ρ.SatakeCategory P) (f : L μ ⟶ E) (g : E ⟶ U)
          (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact → ∃ r : E ⟶ L μ, f ≫ r = 𝟙 _ := by
  obtain ⟨L, hL, hall⟩ := exists_simpleObject hG P ρ
  refine ⟨L, fun μ hμ => (hL μ ((hdom μ).1 hμ)).1, fun μ hμ => (hL μ ((hdom μ).1 hμ)).2,
    fun Z hZ => (hall Z hZ).imp fun l hl => ⟨(hdom l).2 hl.1, hl.2⟩,
    fun μ hμ E f g w hS => ?_, fun U hU μ hμ hμc E f g w hS => ?_⟩
  · exact exists_retraction_systems_selfExtension hG hS ((hdom μ).1 hμ)
      (hL μ ((hdom μ).1 hμ)).1 (hL μ ((hdom μ).1 hμ)).1
  · exact exists_retraction_systems_zero_of_not_mem_cone hG P ρ hS ((hdom μ).1 hμ)
      (hcone ▸ hμc) (hL μ ((hdom μ).1 hμ)).1 hU

end SatakePackage.LanglandsSatake

end
