import Canon.Lemmas.LanglandsTheory.RunPush.RunPushMap
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.Charts
import Canon.Lemmas.SatakeTheory.LocalHecke.Proofs.ColourSigns
import Canon.Lemmas.SatakeTheory.Tori.DetRatio.Exists

/-!
# Canonical roots for a commutative group

For a commutative group the relative determinant of every run of steps is the algebra.  So every
chain of modifications has the algebra as a square root, functorially.

## Main definitions

* `SatakeTheory.Tori.withUnitRoots`: a chain with these roots.
* `SatakeTheory.Tori.unitRoots`: the morphism of prestacks.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement SSet
  LanglandsSpectral LanglandsTheory.Hecke DerivedGeometry
open SatakeTheory.OneLabel (chainsOver)
open SatakeTheory.LocalHecke (localFibre)
open scoped TensorProduct

namespace SatakeTheory.Tori

section Ring

variable {R : Type u} [CommRing R] {N : ModuleCat.{u} R} {s : N →ₗ[R] R}
  (hs : Function.Bijective s)

/-- The square of a ring as a module that is the ring. -/
def ringSquare : ModuleCat.of R R ⊗[R] ModuleCat.of R R →ₗ[R] N :=
  scalarMap (RingHom.id R) hs (LinearMap.mul' R R)

theorem apply_ringSquare (a b : R) : s (ringSquare hs (a ⊗ₜ b)) = a * b :=
  apply_scalarMap (RingHom.id R) hs (LinearMap.mul' R R) (a ⊗ₜ b)

theorem bijective_mul (R : Type u) [CommRing R] : Function.Bijective (LinearMap.mul' R R) := by
  have h : LinearMap.mul' R R = (TensorProduct.lid R R).toLinearMap :=
    TensorProduct.ext' fun a b => rfl
  rw [h]
  exact (TensorProduct.lid R R).bijective

theorem bijective_ringSquare : Function.Bijective (ringSquare hs) :=
  (LinearEquiv.ofBijective s hs).symm.bijective.comp (bijective_mul R)

end Ring

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [Coalgebra.IsCocomm k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H)

/-- The square of the algebra as the relative determinant of a run. -/
def unitSquare (A : ChainPoint.{u, w} X (hopfGroup k H)) (D : RootSet A.operation) :
    A.SquareMap D (ModuleCat.of A.algebra A.algebra) :=
  ringSquare (runScalar_bijective hH D)

theorem runScalar_unitSquare (A : ChainPoint.{u, w} X (hopfGroup k H)) (D : RootSet A.operation)
    (a b : A.algebra) : runScalar A D (unitSquare hH A D (a ⊗ₜ b)) = a * b := by
  rw [unitSquare, apply_ringSquare]

theorem bijective_unitSquare (A : ChainPoint.{u, w} X (hopfGroup k H)) (D : RootSet A.operation) :
    Function.Bijective (unitSquare hH A D) := by
  unfold unitSquare
  with_reducible exact bijective_ringSquare (runScalar_bijective hH D)

theorem isSquareMul_unitSquare (A : ChainPoint.{u, w} X (hopfGroup k H))
    {D₁ D₂ D₃ : RootSet A.operation} (h : RootSet.IsSplit D₁ D₂ D₃) :
    A.IsSquareMul h (unitSquare hH A D₁) (unitSquare hH A D₂) (unitSquare hH A D₃)
      (LinearMap.mul' A.algebra A.algebra) := fun x₁ y₁ x₂ y₂ =>
  isRunComposite_of_runScalar_eq_mul hH h (by
    rw [runScalar_unitSquare, runScalar_unitSquare, runScalar_unitSquare]
    exact mul_mul_mul_comm _ _ _ _)

/-- A chain with the algebra as the root of every run. -/
def withUnitRoots (A : ChainPoint.{u, w} X (hopfGroup k H)) : RootedChainPoint.{u, w} k H X where
  chain := A
  root _ := ModuleCat.of A.algebra A.algebra
  invertible _ := inferInstanceAs (Module.Invertible A.algebra A.algebra)
  square D := unitSquare hH A D
  square_bijective D := bijective_unitSquare hH A D
  mul _ := LinearMap.mul' A.algebra A.algebra
  mul_bijective _ := bijective_mul A.algebra
  square_mul h := isSquareMul_unitSquare hH A h
  mul_mul _ _ _ _ := fun (x y z : A.algebra) => mul_assoc x y z
  mul_swap _ _ := fun (x y : A.algebra) => mul_comm y x

variable {A B : ChainPoint.{u, w} X (hopfGroup k H)}

/-- The map of algebras is one of unit roots. -/
theorem isRootSquare_unitSquare (f : ChainPoint.Hom A B) {D : RootSet A.operation}
    {E : RootSet B.operation} (h : RootSet.IsComap f.operation D E) :
    ∀ x y : A.algebra, ChainPoint.IsRunPushed f h (unitSquare hH A D (x ⊗ₜ y))
      (unitSquare hH B E (f.map.hom x ⊗ₜ f.map.hom y)) := fun x y => by
  obtain ⟨p, -, hp⟩ := LanglandsTheory.exists_runPushMap hH f h
  refine (hp _ _).2 ((runScalar_bijective hH E).1 ?_)
  rw [runScalar_of_isRunPushed hH f h ((hp _ _).2 rfl), runScalar_unitSquare, runScalar_unitSquare]
  exact (map_mul f.map.hom _ _).symm

/-- The map of the unit roots of a map of chains. -/
def unitRootsMap (f : A ⟶ B) : withUnitRoots hH A ⟶ withUnitRoots hH B where
  chain := f
  root _ := (ChainPoint.Hom.map f).hom.toRingHom.toSemilinearMap
  span_root _ := top_unique fun (b : B.algebra) _ => by
    have h := Submodule.smul_mem (Submodule.span B.algebra
      (Set.range (ChainPoint.Hom.map f).hom.toRingHom.toSemilinearMap)) b
      (Submodule.subset_span ⟨1, map_one (ChainPoint.Hom.map f).hom⟩)
    rwa [smul_eq_mul, mul_one] at h
  root_square h := isRootSquare_unitSquare hH f h
  root_mul _ _ _ _ _ := fun (x y : A.algebra) => map_mul (ChainPoint.Hom.map f).hom x y

theorem unitRootsMap_id (A : ChainPoint.{u, w} X (hopfGroup k H)) :
    unitRootsMap hH (𝟙 A) = 𝟙 (withUnitRoots hH A) :=
  RootedChainPoint.Hom.ext' rfl fun h _ x => by
    obtain rfl := RootSet.isComap_id_iff.1 h
    rfl

theorem unitRootsMap_comp {C : ChainPoint.{u, w} X (hopfGroup k H)} (f : A ⟶ B) (g : B ⟶ C) :
    unitRootsMap hH (f ≫ g) = unitRootsMap hH f ≫ unitRootsMap hH g :=
  RootedChainPoint.Hom.ext' rfl fun _ _ _ => rfl

section Prestack

variable {ρ : FactorisationOperation.{u + 1}}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

variable (ρ) in
/-- **The chains over an operation with the unit roots.** -/
def unitRoots :
    (chainsOver k H X ρ).toBasedCategory ⥤ᵇ (localFibre hL ρ).toBasedCategory where
  obj a := ⟨withUnitRoots hH a.1, a.2⟩
  map {a b} φ := ⟨unitRootsMap hH φ.1, IsHomLift.of_fac' _ _ _ a.2 b.2
    ((fiber_map_fst (chainBase k H X) φ).trans (by simp; exact (eqToHom_trans _ _).symm))⟩
  map_id a := Subtype.ext (unitRootsMap_id hH a.1)
  map_comp φ ψ := Subtype.ext (unitRootsMap_comp hH φ.1 ψ.1)
  w := rfl

end Prestack

end SatakeTheory.Tori
