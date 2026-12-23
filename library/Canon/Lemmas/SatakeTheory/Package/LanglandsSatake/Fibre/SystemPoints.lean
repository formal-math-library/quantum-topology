import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PointProductsInstance

/-!
# Products with the point for smooth spaces

In the system of smooth spaces the functions of a product are the exterior product of the functions
of the factors, by an isomorphism.

## Main definitions

* `LanglandsSatake.systemPoints`

## Main results

* `LanglandsSatake.isIso_systemPoints_iota`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SmoothSpace

section Points

universe v v' u₁ u'

variable {V : Type u'} [Category.{v'} V] {M : V → Type u₁} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ} {pt : V} {T : IsTerminal pt}
  {O : M pt} {π : ∀ P, P ⟶ pt}
  {iota : ∀ P Q, (Φ.pull (π ((E.tensor.obj P).obj Q))).obj O ⟶
    ((E.ext P Q).obj ((Φ.pull (π P)).obj O)).obj ((Φ.pull (π Q)).obj O)}
  {N : AssociatorSystem E}

/-- Products written with named maps to the point are invertible when the given ones are. -/
theorem PointProducts.isIso_ofMaps_iota
    (htheta : ∀ {P U Q W : V} (f : P ⟶ U) (g : Q ⟶ W), IotaTheta T O π iota f g)
    (hassoc : ∀ P Q R : V, IotaAssoc T O π iota N P Q R) (h : ∀ P Q, IsIso (iota P Q)) (P Q : V) :
    IsIso ((PointProducts.ofMaps T O π iota N htheta hassoc).iota P Q) := by
  obtain rfl : π = fun P => T.from P := funext fun P => T.hom_ext _ _
  exact h P Q

end Points

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k]

variable (k) in
/-- The products out of the point in the system of smooth spaces. -/
abbrev systemPoints : PointProducts (smoothAssociatorSystem k) :=
  smoothPointProducts _ carriesPairing_smoothAssociatorSystem

/-- The products out of the point of the system are invertible. -/
theorem isIso_systemPoints_iota (P Q : SmoothSpace k) : IsIso ((systemPoints k).iota P Q) := by
  unfold systemPoints smoothPointProducts PointProducts.ofPairing
  generalize_proofs
  exact PointProducts.isIso_ofMaps_iota (by assumption) (by assumption)
    (fun P Q => isIso_pointIota P Q) P Q

end SatakePackage.LanglandsSatake

end
