import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.ClosedCohomology.PairedGrassmannian
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.LevelClassPart

/-!
# A class on the affine Grassmannian is detected by its action

If the action of a class kills the class of an element of a level, the cup product of that element
with the class of the level is zero; so the class vanishes on every closed subset of the level
that the element reaches.

## Main results

* `SatakeTheory.Paired.IsActionOf.isCupProduct_zero_of_app_eq_zero`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsStatement.MatrixRealisation LanglandsSatake
  SatakePackage.LanglandsSatake

open scoped DirectSum

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {ρ : MatrixRealisation k H} {P : HopfAlgebra.BorelTorus k H X}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}
  {a : ℕ} {x : Paired.LevelClasses ρ a} {η : ρ.cohomology P γ ⟶ ρ.cohomology P γ}
  (hγ : ∀ n, IsFundamentalClass (γ n)) (hact : Paired.IsActionOf ρ γ P x η)

include hγ hact in
/-- **Where the action vanishes the cup product does.** -/
theorem Paired.IsActionOf.isCupProduct_zero_of_app_eq_zero (A : ρ.SatakeCategory P) {n : ℕ}
    (hn : StableSystem.start A.obj ≤ n) (hsat : ρ.IsSatakeModule P n (StableSystem.obj A.obj n))
    (e : ℤ) (h : (pointPushforward (ρ.latticeAmbient n k) e).obj (StableSystem.obj A.obj n))
    (h0 : (η.app A).hom (levelClass ρ γ P A hn e h) = 0) : Paired.IsCupProduct (x n) h 0 := by
  obtain ⟨u, hu, he⟩ := hact A n hn hsat e h
  rw [h0, levelClass_eq_comp] at he
  obtain rfl : u = 0 := DirectSum.of_injective (β := fun e =>
      ((pointPushforward (ρ.latticeAmbient n k) e).obj (StableSystem.obj A.obj n) : Type u)) _
    (((bijective_cohomologyLevel P ρ γ hγ A hn).1 (he.symm.trans (map_zero _).symm)).trans
      (map_zero _).symm)
  exact hu

end SatakePackage.SatakeTheory

end
