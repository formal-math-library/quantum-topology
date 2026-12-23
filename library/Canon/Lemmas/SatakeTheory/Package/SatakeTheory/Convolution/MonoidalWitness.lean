import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.ConvolutionExistence
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Convolution.DeltaUnit

/-!
# The monoidal Satake category on the graphs

Universal classes on the graphs of consecutive windows and one natural step of the transition of
levels make the Satake category a `k`-linear monoidal category. Its product is convolution and its
unit is the delta object.

## Main results

* `SatakeTheory.convolution_clauses`: linearity, convolution and the unit of the closed windows.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsSatake SatakePackage.LanglandsSatake

namespace SatakePackage.SatakeTheory

open SatakePackage

attribute [local instance] MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt
  smooth_graphAmbient_prod

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  {ρ : MatrixRealisation k H} {P : HopfAlgebra.BorelTorus k H X}
  {hpent : (smoothAssociatorSystem k).IsPentagon}
  (U : (graphClassCategory ρ P (smoothAssociatorSystem k) hpent).pairing.Universal)
  (one : ρ.SatakeCategory P) (hone : satakeLevel ρ P one = 0)
  (β : ∀ {a b : ℕ} (_ : 0 < a) (_ : a < b),
    (U.product.tensor 0 a b).flip.obj
        ((satakeMember ρ P 0 a).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩) ≅
      windowModulesInclusion ρ P a b)
  (step : ∀ (b : ℕ) (_ : 0 < b) (A : ρ.SatakeCategory P) (hA : satakeLevel ρ P A ≤ b - 0),
    U.product.prod ((satakeMember ρ P b (b + 1)).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩)
        ((satakeMember ρ P 0 b).obj ⟨A, hA⟩) ≅
      (satakeMember ρ P 0 (b + 1)).obj
        ⟨A, Nat.le_trans hA (Nat.sub_le_sub_right (Nat.le_succ b) 0)⟩)
  (step_naturality : ∀ (b : ℕ) (hb : 0 < b)
    (A B : Window.Below (satakeLevel ρ P) (b - 0)) (f : A ⟶ B),
    U.product.wl _ ((satakeMember ρ P 0 b).map f) ≫ (step b hb B.1 B.2).hom =
      (step b hb A.1 A.2).hom ≫
        (satakeMember ρ P 0 (b + 1)).map (ObjectProperty.homMk f.hom))

/-- **Linearity, convolution and unit of the closed windows.** The monoidal structure closing the
windows under universal classes, with the delta object as unit, is bilinear, is the convolution
product and has the delta object as its unit. -/
theorem convolution_clauses (hdelta : IsDeltaAtBasePoint ρ P one) :
    letI := (satakeClosure hG ρ P U.product one hone β step step_naturality).monoidalCategory
    (∃ _ : MonoidalPreadditive (ρ.SatakeCategory P), MonoidalLinear k (ρ.SatakeCategory P)) ∧
      ρ.IsConvolutionProduct P (fun A B => A ⊗ B) ∧
        IsDeltaAtBasePoint ρ P (𝟙_ (ρ.SatakeCategory P)) :=
  ⟨monoidalLinear_satakeClosure hG U one hone β step step_naturality,
    (exists_isConvolutionProduct_satakeClosure hG one hone β step step_naturality hdelta).1,
    hdelta⟩

end SatakePackage.SatakeTheory

end
