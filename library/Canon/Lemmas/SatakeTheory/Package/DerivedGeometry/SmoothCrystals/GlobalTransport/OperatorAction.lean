import Canon.Lemmas.SatakeTheory.Package.DerivedGeometry.SmoothCrystals.AffineSections
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Operators of the functions on an affine open acting on sheaves of D-modules

On an affine open of a smooth scheme the operators of finite order on the functions are the
sections of the sheaf of operators, so they act on the sections of a sheaf of D-modules. On a
smaller affine open they have unique extensions, and expansions along a point restrict.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.sheafOperator`: the section of an operator.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace SatakePackage.DerivedGeometry.SmoothCrystals

open _root_.DerivedGeometry _root_.DerivedGeometry.SmoothCrystals

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- The inclusion of an affine open in another is formally étale on functions. -/
theorem formallyEtale_restrictSections {U U' : X.left.Opens} (hU : IsAffineOpen U)
    (hU' : IsAffineOpen U') (h : U' ≤ U) :
    letI := (restrictSections X h).toRingHom.toAlgebra
    Algebra.FormallyEtale Γ(X.left, U) Γ(X.left, U') := by
  let := (restrictSections X h).toRingHom.toAlgebra
  have hh : ((𝟙 X.left : X.left ⟶ X.left).appLE U U' h).hom.Etale :=
    Scheme.Hom.etale_appLE _ hU hU' _
  rw [show ((𝟙 X.left : X.left ⟶ X.left).appLE U U' h) = X.left.presheaf.map (homOfLE h).op by
    simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]; exact Category.id_comp _] at hh
  have : Algebra.Etale Γ(X.left, U) Γ(X.left, U') := hh
  infer_instance

/-- Operators of finite order into an algebra over the functions on a smaller affine open are
determined by their restrictions. -/
theorem eq_of_comp_restrictSections {U U' : X.left.Opens} (hU : IsAffineOpen U)
    (hU' : IsAffineOpen U') (h : U' ≤ U) {B : Type u} [CommRing B] [Algebra k B]
    [Algebra Γ(X.left, U') B] [IsScalarTower k Γ(X.left, U') B] {P Q : Γ(X.left, U') →ₗ[k] B}
    (hP : P ∈ operators k Γ(X.left, U') B) (hQ : Q ∈ operators k Γ(X.left, U') B)
    (e : ∀ r, P (restrictSections X h r) = Q (restrictSections X h r)) : P = Q := by
  let := (restrictSections X h).toRingHom.toAlgebra
  let := ((algebraMap Γ(X.left, U') B).comp (restrictSections X h).toRingHom).toAlgebra
  have : IsScalarTower k Γ(X.left, U) Γ(X.left, U') :=
    IsScalarTower.of_algebraMap_eq' (restrictSections X _).comp_algebraMap.symm
  have : IsScalarTower Γ(X.left, U) Γ(X.left, U') B := IsScalarTower.of_algebraMap_eq fun r => rfl
  have : IsScalarTower k Γ(X.left, U) B := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k Γ(X.left, U') B]
    exact congrArg _ ((restrictSections X h).commutes c).symm
  have := formallyEtale_restrictSections hU hU' h
  exact (restrictOperator_bijOn_operators (k := k) (R := Γ(X.left, U)) (S := Γ(X.left, U'))
    (N := B)).injOn hP hQ (LinearMap.ext e)

section Sheaf

variable {U : X.left.Opens} (hU : IsAffineOpen U)

include hU in
/-- An operator on the functions on an affine open as a section of the sheaf of operators. -/
theorem exists_sheafOperator (P : operators k Γ(X.left, U) Γ(X.left, U)) :
    ∃ Q : differentialOperatorsOn X U, Q.1 ⟨U, le_rfl⟩ = P.1 := by
  obtain ⟨n, hn⟩ := (mem_operators _ _ _).1 P.2
  exact exists_eval_eq_of_isAffineOpen X hU P.1 hn

/-- The section of the sheaf of operators given by an operator. -/
def sheafOperator (P : operators k Γ(X.left, U) Γ(X.left, U)) : differentialOperatorsOn X U :=
  (exists_sheafOperator hU P).choose

@[simp]
theorem sheafOperator_eval (P : operators k Γ(X.left, U) Γ(X.left, U)) :
    (sheafOperator hU P).1 ⟨U, le_rfl⟩ = P.1 :=
  (exists_sheafOperator hU P).choose_spec

include hU in
/-- The value at an affine open of a section of the sheaf of operators has finite order. -/
theorem eval_mem_operators (Q : differentialOperatorsOn X U) :
    Q.1 ⟨U, le_rfl⟩ ∈ operators k Γ(X.left, U) Γ(X.left, U) :=
  (mem_operators _ _ _).2 (exists_isDifferentialOperatorLE_of_isCompact X Q ⟨U, le_rfl⟩
    hU.isCompact)

end Sheaf

end SatakePackage.DerivedGeometry.SmoothCrystals
