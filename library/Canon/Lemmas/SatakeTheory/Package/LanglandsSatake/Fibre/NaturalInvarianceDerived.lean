import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenExtensionHolonomic
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.DModule.Components
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.NaturalInvariance

/-!
# The invariance isomorphism as an isomorphism of functors on Satake modules

The normalised identifications of the inverse images of Satake modules along the action and the
projection of the jets form one isomorphism of functors, for the underived and for the derived
inverse image.

## Main results

* `LanglandsSatake.nonempty_satakeModule_pullback_iso`: for the inverse image of modules.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry ClassicalLanglands

open LanglandsStatement LanglandsStatement.MatrixRealisation

namespace SatakePackage.LanglandsSatake

open SatakePackage

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [IsDomain H] [Algebra.Smooth k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X) (N : ℕ)

/-- **On Satake modules the inverse images along the action and the projection of the jets are
isomorphic functors.** -/
theorem nonempty_satakeModule_pullback_iso :
    Nonempty ((ρ.IsSatakeModule P N).ι ⋙
        (transferBimodule (ρ.ambientAction N)).sheafTensorOnSheaves ≅
      (ρ.IsSatakeModule P N).ι ⋙
        (transferBimodule (Y := (Over.map (Spec.map (CommRingCat.ofHom
          (algebraMap k (JetAlgebra k H (2 * N)))))).obj
            (ρ.latticeAmbient N (JetAlgebra k H (2 * N))))
          (ρ.ambientProjection N (JetAlgebra k H (2 * N)))).sheafTensorOnSheaves) := by
  obtain ⟨θ, hθ⟩ := exists_natural_invariance_ambient ρ N
  refine ⟨NatIso.ofComponents
    (fun A => θ A.obj A.property.1.isQuasicoherent A.property.2.2) fun {A B} f => ?_⟩
  exact hθ A.obj B.obj _ B.property.1.isQuasicoherent _ B.property.2.2 f.hom

end SatakePackage.LanglandsSatake

end
