/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.LoopCoproduct.CoproductActions
import Canon.Lemmas.SatakeTheory.LoopCoproduct.Degrees

/-!
# Coproducts read on the cohomology of convolutions

Let the cohomology of a convolution `A ⋆ B` be read in the classes of a module on a space with maps
`m`, `π` and `π'` to the affine Grassmannian, so that classes act by their inverse images. Then
`m^* y = ∑ π^* xᵢ ∪ π'^* xᵢ'` says that `y` acts on the products of classes of `A` and `B` as
`∑ xᵢ ⊗ xᵢ'`.

## Main definitions

* `SatakeTheory.ReadsCupProducts`

## Main results

* `SatakeTheory.ReadsCupProducts.action_eq`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement
  LanglandsStatement.MatrixRealisation LanglandsSatake DerivedCategory TopologicalSpace
open scoped CategoryTheory.MonoidalCategory TensorProduct DirectSum

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard
  preservesFiniteLimits_transferPullback preservesFiniteColimits_transferPullback
  smooth_latticeAmbient isProper_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [_root_.Module.Free ℤ Λ]
  [_root_.Module.Finite ℤ Λ] {P : HopfAlgebra.BorelTorus k H Λ} {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)} [MonoidalCategory (ρ.SatakeCategory P)] [(ρ.cohomology P γ).Monoidal]

section Action

variable (P) {R : Over (Spec (CommRingCat.of k))}
  {K K' : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf R))}
  (t : (singleFunctor _ 0).obj (structureModule R) ⟶ K)
  {M : SheafOfModules.{u} (differentialOperatorSheaf R)} {V : Type*}
  {n : ℕ} (f : R ⟶ ρ.latticeAmbient n k) [Smooth f.left]

/-- Classes on the affine Grassmannian act on the classes of a module by the cup product with their
inverse images along a map `f`. -/
def ActsAlong (W : V → ∀ n, Ext (structureModule R) M n)
    (T : (ρ.cohomology P γ ⟶ ρ.cohomology P γ) → V → V) : Prop :=
  ∀ {a : ℕ} {x : LevelClasses ρ a} {η : ρ.cohomology P γ ⟶ ρ.cohomology P γ},
    IsActionOf ρ γ P x η →
    ∀ {z : ShiftedHom ((singleFunctor _ 0).obj (structureModule R)) K (a : ℤ)},
      IsInverseImage f (x n) t z → ∀ v, IsFamilyCup t z (W v) (W (T η v))

variable {b c : ℕ} (Z : Closeds R.left) (m π : R ⟶ ρ.latticeAmbient c k)
  (π' : R ⟶ ρ.latticeAmbient b k) [Smooth m.left] [Smooth π.left] [Smooth π'.left]

/-- A map `W` from the cohomology of `A ⋆ B` to the classes of a module on a closed subset `Z`
**reads cup products**: classes on the affine Grassmannian act on the cohomology of `A ⋆ B` by their
inverse images along `m`, and on that of `A` and of `B` by their inverse images along `π` and `π'`.
-/
structure ReadsCupProducts {A B : ρ.SatakeCategory P}
    (W : (ρ.cohomology P γ).obj (A ⊗ B) →ₗ[k] ∀ n, Ext (structureModule R) M n) : Prop where
  holonomic : IsHolonomicDModule M
  isZeroOn (V : R.left.Opens) : Disjoint (V : Set R.left) Z → IsZeroOn M V
  injective : Function.Injective W
  mul {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf R))}
    {t : (singleFunctor _ 0).obj (structureModule R) ⟶ K} (ht : IsConstantComplex Z t) :
    ActsAlong (γ := γ) P t m W fun η => (η.app (A ⊗ B)).hom
  fst {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf R))}
    {t : (singleFunctor _ 0).obj (structureModule R) ⟶ K} (ht : IsConstantComplex Z t) :
    ActsAlong (γ := γ) P t π
      (fun v : (ρ.cohomology P γ).obj A × (ρ.cohomology P γ).obj B =>
        W ((Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B).hom (v.1 ⊗ₜ[k] v.2)))
      fun η v => ((η.app A).hom v.1, v.2)
  snd {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf R))}
    {t : (singleFunctor _ 0).obj (structureModule R) ⟶ K} (ht : IsConstantComplex Z t) :
    ActsAlong (γ := γ) P t π'
      (fun v : (ρ.cohomology P γ).obj A × (ρ.cohomology P γ).obj B =>
        W ((Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B).hom (v.1 ⊗ₜ[k] v.2)))
      fun η v => (v.1, (η.app B).hom v.2)

variable {P Z m π π' t} {act : TotalCohomology ρ γ →ₗ[k] (ρ.cohomology P γ ⟶ ρ.cohomology P γ)}
  (hact : ∀ a x, IsActionOf ρ γ P x.1
    (act (DirectSum.lof k ℕ (fun a => grassmannianCohomology ρ γ a) a x)))
  {r : ℕ} {p q : Fin r → ℕ} (x : ∀ i, grassmannianCohomology ρ γ (p i))
  (x' : ∀ i, grassmannianCohomology ρ γ (q i)) (y : TotalCohomology ρ γ)

include hact in
/-- The inverse images of classes act through the actions of the classes on cohomology. -/
theorem ReadsCupProducts.isActedOn {A B : ρ.SatakeCategory P}
    {W : (ρ.cohomology P γ).obj (A ⊗ B) →ₗ[k] ∀ n, Ext (structureModule R) M n}
    (h : ReadsCupProducts P Z m π π' W) (ht : IsConstantComplex Z t)
    (u : (ρ.cohomology P γ).obj A) (v : (ρ.cohomology P γ).obj B) :
    IsActedOn m π π' (fun a => (y a).1 c) (fun i => (x i).1 c) (fun i => (x' i).1 b) t
      (W ((Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B).hom (u ⊗ₜ[k] v)))
      (fun a => W (actionOf act (y a) (A ⊗ B)
        ((Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B).hom (u ⊗ₜ[k] v))))
      (fun i => W ((Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B).hom
        (u ⊗ₜ[k] actionOf act (x' i) B v)))
      fun i => W ((Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B).hom
        (actionOf act (x i) A u ⊗ₜ[k] actionOf act (x' i) B v)) where
  inverse a _ hz := h.mul ht (hact a (y a)) hz _
  second i _ hz := h.snd ht (hact _ (x' i)) hz (u, v)
  first i _ hz := h.fst ht (hact _ (x i)) hz (u, actionOf act (x' i) B v)

variable [Smooth R.hom]

include hact in
/-- If `m^* y = ∑ π^* xᵢ ∪ π'^* xᵢ'`, then `y` acts on products as `∑ xᵢ ⊗ xᵢ'`, in each degree. -/
theorem ReadsCupProducts.action_eq {A B : ρ.SatakeCategory P}
    {W : (ρ.cohomology P γ).obj (A ⊗ B) →ₗ[k] ∀ n, Ext (structureModule R) M n}
    (h : ReadsCupProducts P Z m π π' W) (ht : IsConstantComplex Z t)
    (hy : IsCoproductAlong π π' m (fun a => (y a).1 c) (fun i => (x i).1 c) (fun i => (x' i).1 b) t)
    (a : ℕ) (u : (ρ.cohomology P γ).obj A) (v : (ρ.cohomology P γ).obj B) :
    actionOf act (y a) (A ⊗ B) ((Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B).hom (u ⊗ₜ[k] v)) =
      ∑ i with p i + q i = a, (Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B).hom
        (actionOf act (x i) A u ⊗ₜ[k] actionOf act (x' i) B v) := by
  refine h.injective ?_
  rw [map_sum]
  exact hy.action_eq (h.isActedOn hact x x' y ht u v) ht h.holonomic h.isZeroOn a

end Action

end SatakeTheory

end
