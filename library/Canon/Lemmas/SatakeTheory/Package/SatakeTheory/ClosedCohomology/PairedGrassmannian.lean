import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.ClosedCohomology.PairedClasses
import Canon.SatakeTheory.GrassmannianClass

/-!
# Classes on the affine Grassmannian as functionals

The notions of `Canon.SatakeTheory.GrassmannianClass` for the classes of closed subsets in the
description by functionals, in which the proofs are carried out.

## Main definitions

* `SatakeTheory.Paired.grassmannianCohomology`: the classes of degree `a` on the affine Grassmannian.
* `SatakeTheory.Paired.IsActionOf`: the action of a class on cohomology by cup product.
* `SatakeTheory.Paired.IsPrimitiveClass`, `SatakeTheory.Paired.IsLieAlgebraImage`: primitive classes and
  their images in a Lie algebra.
-/

universe v u

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry

open DerivedGeometry ClassicalLanglands LanglandsStatement

open scoped DirectSum

namespace SatakePackage.SatakeTheory.Paired

open _root_.SatakeTheory

open SatakePackage

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H)

variable [IsAlgClosed k] [CharZero k]

/-- A family with a class of degree `a` on each `Gr^{(n)}`, the ambient of the cohomology of the
affine Grassmannian. -/
abbrev LevelClasses (a : ℕ) : Type u :=
  ∀ n, closedCohomology (ρ.latticeAmbient n k) (isClosed_grassmannianPart ρ n) a

variable [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))

/-- The cohomology `H^a(Gr)` of the affine Grassmannian: the families of classes of degree `a` on
its parts of each level in which each class is the restriction of the next, said by the projection
formula: for a holonomic module on a level supported on that part, the Gysin map of `γ n` carries
cup product by the class of the level to cup product by the class of the next. -/
def grassmannianCohomology (a : ℕ) : Submodule k (LevelClasses ρ a) where
  carrier := {x | ∀ (n : ℕ)
    (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))),
    IsHolonomicDModule M →
    (∀ V : (ρ.latticeAmbient n k).left.Opens,
      Disjoint (V : Set (ρ.latticeAmbient n k).left) (grassmannianPart ρ n) → IsZeroOn M V) →
    ∀ (e : ℤ) (h : (pointPushforward (ρ.latticeAmbient n k) e).obj M),
      ∃ h' : (pointPushforward (ρ.latticeAmbient n k) (e + a)).obj M,
        IsCupProduct (x n) h h' ∧
          IsCupProduct (x (n + 1)) (((gysinMap (γ n) e).app M).hom h)
            (((gysinMap (γ n) (e + a)).app M).hom h')}
  zero_mem' n M _ _ e h := ⟨0, by simp [IsCupProduct, closedCup_zero], by
    simp [IsCupProduct, closedCup_zero]⟩
  add_mem' {x y} hx hy n M hM hV e h := by
    obtain ⟨u, hu, hu'⟩ := hx n M hM hV e h
    obtain ⟨v, hv, hv'⟩ := hy n M hM hV e h
    exact ⟨u + v, hu.add hv, by rw [map_add]; exact hu'.add hv'⟩
  smul_mem' c x hx n M hM hV e h := by
    obtain ⟨u, hu, hu'⟩ := hx n M hM hV e h
    exact ⟨c • u, hu.smul c, by rw [map_smul]; exact hu'.smul c⟩

variable {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (P : HopfAlgebra.BorelTorus k H X) {a : ℕ}

/-- A natural endomorphism `η` of cohomology is the action of a family `x` of classes by cup
product: at every level at which an object lives in the Satake category, every class `h` has a
cup product with the class of that level, to whose germ `η` sends that of `h`. As germs of levels
fill the cohomology and cup products are unique, there is then only one such `η`. -/
def IsActionOf (x : LevelClasses ρ a) (η : ρ.cohomology P γ ⟶ ρ.cohomology P γ) : Prop :=
  ∀ (A : ρ.SatakeCategory P) (n : ℕ) (hn : StableSystem.start A.obj ≤ n),
    ρ.IsSatakeModule P n (StableSystem.obj A.obj n) →
    ∀ (e : ℤ) (h : (pointPushforward (ρ.latticeAmbient n k) e).obj (StableSystem.obj A.obj n)),
      ∃ h' : (pointPushforward (ρ.latticeAmbient n k) (e + a)).obj (StableSystem.obj A.obj n),
        IsCupProduct (x n) h h' ∧
          (η.app A).hom (levelClass ρ γ P A hn e h) = levelClass ρ γ P A hn (e + a) h'

/-- A family `x` is a primitive class of degree `a` on the affine Grassmannian for a monoidal
structure on the cohomology of the Satake category: it is a class on the affine Grassmannian and
cup product by it is a derivation, `x` acting on a product as `x ⊗ 1 + 1 ⊗ x`. -/
def IsPrimitiveClass [MonoidalCategory (ρ.SatakeCategory P)] [(ρ.cohomology P γ).Monoidal]
    (x : LevelClasses ρ a) : Prop :=
  x ∈ grassmannianCohomology ρ γ a ∧
    ∃ η, IsActionOf ρ γ P x η ∧ (ρ.cohomology P γ).IsMonoidalDerivation η

/-- An element `ξ` of the Lie algebra of `Spec A` is the image of a family `x` of classes under
a functor `S` from the representations to the Satake category with an isomorphism `β` of
cohomology with the forgetful functor: `β` takes cup product by `x` to the action of `ξ`. -/
def IsLieAlgebraImage {A : Type v} [CommRing A] [HopfAlgebra k A]
    (S : FDComod k A ⥤ ρ.SatakeCategory P)
    (β : S ⋙ ρ.cohomology P γ ≅ FDComod.forgetModule)
    (x : LevelClasses ρ a) (ξ : HopfAlgebra.PointDerivation k A) : Prop :=
  ∃ η, IsActionOf ρ γ P x η ∧ ∀ V : FDComod k A, η.app (S.obj V) ≫ β.hom.app V =
    β.hom.app V ≫ ModuleCat.ofHom (HopfAlgebra.PointDerivation.differential V ξ)

end SatakePackage.SatakeTheory.Paired

end
