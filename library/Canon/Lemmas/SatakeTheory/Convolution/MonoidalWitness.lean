/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.ConvolutionExistence
import Canon.Lemmas.LanglandsSatake.Convolution.DeltaMoveUniversal
import Canon.Lemmas.LanglandsSatake.Convolution.SmoothPentagonSystem

/-!
# The monoidal Satake category on the graphs

The associativity of external products of D-modules satisfies the pentagon, and for universal
classes on the graphs of consecutive windows the delta object at the base point is a unit on the
right. With one natural step of the transition of levels this makes the Satake category a
`k`-linear monoidal category whose product is convolution and whose unit is the delta object.

## Main results

* `SatakeTheory.isPentagon_smoothAssociatorSystem`
* `SatakeTheory.exists_delta_unit`: the delta object, a right unit of the products of the windows.
* `SatakeTheory.convolution_clauses`: linearity, convolution and the unit of the closed windows.
* `SatakeTheory.exists_monoidalCategory_convolution`: convolution as a monoidal structure.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsSatake

namespace SatakeTheory

attribute [local instance] MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt
  smooth_graphAmbient_prod

/-- The associativity of external products of D-modules satisfies the pentagon on graded
classes. -/
theorem isPentagon_smoothAssociatorSystem {k : Type u} [Field k] [CharZero k] :
    (smoothAssociatorSystem k).IsPentagon :=
  fun X Y Z T => pentagon_smoothAssociatorSystem X Y Z T

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  {ρ : MatrixRealisation k H} {P : HopfAlgebra.BorelTorus k H X}
  {hpent : (smoothAssociatorSystem k).IsPentagon}
  (U : (graphClassCategory ρ P (smoothAssociatorSystem k) hpent).pairing.Universal)

include hG in
/-- **The delta object is a right unit of the products of the windows**: it has level `0`, and the
product with its member at the windows `(0, a)` is the inclusion of the windows `(a, b)`. -/
theorem exists_delta_unit :
    ∃ (one : ρ.SatakeCategory P) (hone : satakeLevel ρ P one = 0),
      IsDeltaAtBasePoint ρ P one ∧
        Nonempty (∀ {a b : ℕ} (_ : 0 < a) (_ : a < b),
          (U.product.tensor 0 a b).flip.obj
              ((satakeMember ρ P 0 a).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩) ≅
            windowModulesInclusion ρ P a b) := by
  obtain ⟨one, hone, -, hdelta⟩ := exists_delta_satakeLevel_zero ρ P hG
  exact ⟨one, hone, hdelta, ⟨fun {a b} _ hab => (nonempty_product_delta_iso hG ρ P
    (smoothAssociatorSystem k) hpent U hab.le hone hdelta).some⟩⟩

variable (one : ρ.SatakeCategory P) (hone : satakeLevel ρ P one = 0)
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
    isConvolutionProduct_satakeClosure hG one hone β step step_naturality hdelta,
    hdelta⟩

include hG in
/-- **Convolution as a monoidal structure.** Universal classes on the graphs, with a natural step
of the transition for the delta object, make the Satake category monoidal and `k`-linear, with
convolution as product and the delta object as unit. -/
theorem exists_monoidalCategory_convolution
    (hstep : ∀ (one : ρ.SatakeCategory P) (hone : satakeLevel ρ P one = 0),
      IsDeltaAtBasePoint ρ P one →
      ∃ step : ∀ (b : ℕ) (_ : 0 < b) (A : ρ.SatakeCategory P)
          (hA : satakeLevel ρ P A ≤ b - 0),
          U.product.prod ((satakeMember ρ P b (b + 1)).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩)
              ((satakeMember ρ P 0 b).obj ⟨A, hA⟩) ≅
            (satakeMember ρ P 0 (b + 1)).obj
              ⟨A, Nat.le_trans hA (Nat.sub_le_sub_right (Nat.le_succ b) 0)⟩,
        ∀ (b : ℕ) (hb : 0 < b) (A B : Window.Below (satakeLevel ρ P) (b - 0)) (f : A ⟶ B),
          U.product.wl _ ((satakeMember ρ P 0 b).map f) ≫ (step b hb B.1 B.2).hom =
            (step b hb A.1 A.2).hom ≫
              (satakeMember ρ P 0 (b + 1)).map (ObjectProperty.homMk f.hom)) :
    ∃ _ : MonoidalCategory (ρ.SatakeCategory P),
      (∃ _ : MonoidalPreadditive (ρ.SatakeCategory P),
        MonoidalLinear k (ρ.SatakeCategory P)) ∧
      ρ.IsConvolutionProduct P (fun A B => A ⊗ B) ∧
      IsDeltaAtBasePoint ρ P (𝟙_ (ρ.SatakeCategory P)) := by
  obtain ⟨one, hone, hdelta, ⟨β⟩⟩ := exists_delta_unit hG U
  obtain ⟨step, hnat⟩ := hstep one hone hdelta
  exact ⟨(satakeClosure hG ρ P U.product one hone β step hnat).monoidalCategory,
    convolution_clauses hG U one hone β step hnat hdelta⟩

end SatakeTheory

end
