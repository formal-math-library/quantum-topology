import Canon.Lemmas.LanglandsSatake.Window.ClosureOfSurjective
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SatakeRealisation
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SatakeSurjective

/-!
# The monoidal Satake category of a product of the windows

A product of the windows of the Satake category whose products with the delta object are the
inclusions of windows gives a monoidal structure on the Satake category: the product of two objects
is the object whose members are the products of theirs, the delta object is the unit, and the
product is bilinear when that of the windows is.

## Main definitions

* `LanglandsSatake.satakeClosure`: the closed realisation.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsStatement.MatrixRealisation

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] smooth_latticeAmbient

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)
  (W : Window.Product fun a b => (windowModules ρ P a b).FullSubcategory)
  (one : ρ.SatakeCategory P) (hone : satakeLevel ρ P one = 0)
  (β : ∀ {a b : ℕ} (_ : 0 < a) (_ : a < b),
    (W.tensor 0 a b).flip.obj ((satakeMember ρ P 0 a).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩) ≅
      windowModulesInclusion ρ P a b)
  (step : ∀ (b : ℕ) (_ : 0 < b) (A : ρ.SatakeCategory P) (hA : satakeLevel ρ P A ≤ b - 0),
    W.prod ((satakeMember ρ P b (b + 1)).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩)
        ((satakeMember ρ P 0 b).obj ⟨A, hA⟩) ≅
      (satakeMember ρ P 0 (b + 1)).obj
        ⟨A, Nat.le_trans hA (Nat.sub_le_sub_right (Nat.le_succ b) 0)⟩)
  (step_naturality : ∀ (b : ℕ) (hb : 0 < b)
    (A B : Window.Below (satakeLevel ρ P) (b - 0)) (f : A ⟶ B),
    W.wl _ ((satakeMember ρ P 0 b).map f) ≫ (step b hb B.1 B.2).hom =
      (step b hb A.1 A.2).hom ≫
        (satakeMember ρ P 0 (b + 1)).map (ObjectProperty.homMk f.hom))

/-- **The Satake category is closed under the products of its windows.** -/
def satakeClosure : (satakeRealisation ρ P W one hone β step step_naturality).Closure :=
  Window.Realisation.closureOfSurjective _ fun n _ Y => exists_satakeMember_iso ρ P hG n Y

end SatakePackage.LanglandsSatake

end
