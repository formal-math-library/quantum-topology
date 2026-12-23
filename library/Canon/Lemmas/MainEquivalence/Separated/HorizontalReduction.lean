/-
Horizontal reductions of a bundle with connection extend from the generic point.
-/
import Canon.Lemmas.MainEquivalence.Separated.CocharacterPosition
import Canon.Lemmas.MainEquivalence.Separated.HorizontalFamilies
import Canon.Lemmas.MainEquivalence.Separated.PointReduction
import Canon.Lemmas.MainEquivalence.Separated.ReductionGluing

/-!
# Reductions of a bundle with connection from the field of functions

A bundle with connection along a curve, over a field of parameters, has over the field of functions
of the curve a horizontal reduction to a closed subgroup. It is that of a reduction of the bundle
that is compatible with the connections.

## Main results

* `MainEquivalence.exists_isCompatible_of_homAlong`
* `MainEquivalence.exists_isCompatible_of_isConnectionAt`: the reduction given by a frame at which
  the connection lies in the subgroup.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  HopfAlgebra TensorProduct ClassicalLanglands ClassicalLanglands.BunG LanglandsSpectral
  PositiveGradedBialgebra
open ClassicalLanglands.BunG.TwoChartTorsor (FamilyConnection)
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open LanglandsStatement.ProjectiveLine (baseDerivation)
open SatakeTheory.CoarseFunctor.Presentation (Restriction)

namespace MainEquivalence

variable {k H H' F : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [CommRing H'] [HopfAlgebra k H'] {π : H →ₐc[k] H'}
  [Field F] [Algebra k F] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {C : TwoChartCover X.hom} {E : C.toTwoChartCurve.CoordinateFields} (hE : E.IsDual)
  {R : CommAlgCat.{u} k} (hR : IsField R)
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ (algSpec (.of k)).obj (op R))}
  {W : Restriction C (⟨R, P⟩ : BunPoint X _)} {c : FamilyConnection E W.family}
  {D : P.ConnectionAlongFst} (hc : IsConnectionOf c D) (hπ : Function.Surjective π)
  {ψ : R ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : Function.Injective ψ)
  (hdiv : ∀ z, ∃ a b, z = ψ a / ψ b)

include hE hR hc hπ hψ hdiv

/-- **A horizontal reduction over the field of functions gives a reduction of the bundle** that is
compatible with the connections. -/
theorem exists_isCompatible_of_homAlong {V : AffineTorsor k H' F} (u : HomAlong π ψ W.family.P V)
    (hu : ∀ a, u.toAlgHom a = 0 → u.toAlgHom (c.conn a) = 0) :
    ∃ (Q : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k)))
        (X ⊗ (algSpec (.of k)).obj (op R))) (D' : Q.ConnectionAlongFst) (w : TorsorMapAlong π Q P),
      w.IsCompatible D' D := by
  let _ := hR.toField
  let _ : Algebra R F := (ψ.toRingHom.comp Algebra.TensorProduct.includeLeftRingHom).toAlgebra
  have : IsScalarTower k R F := .of_algebraMap_eq fun c => (ψ.commutes c).symm
  let ψ' : R ⊗[k] C.toTwoChartCurve.A →ₐ[R] F := { ψ.toRingHom with commutes' := fun _ => rfl }
  have : Algebra.FinitePresentation k H' := Algebra.FinitePresentation.of_finiteType.1
    (.of_surjective (π : H →ₐ[k] H') hπ)
  obtain ⟨U, c', r, h₀, h₁⟩ := exists_familyAlong_of_homAlong hπ hE (ψ := ψ') ⟨hψ, hdiv⟩ u hu
  obtain ⟨Q, D', q₀, q₁, h, hc'⟩ := exists_isConnectionOf_mk hE c'
  obtain ⟨w, hw₀, hw₁⟩ := exists_torsorMapAlong_of_familyAlong r (model W) ⟨Q, q₀, q₁, h⟩
  exact ⟨Q, D', w, isCompatible_of_familyAlong hE hc hc' h₀ h₁ hw₀ hw₁⟩

/-- **A frame over the field of functions at which the connection lies in a closed subgroup** gives
a reduction of the bundle that is compatible with the connections. -/
theorem exists_isCompatible_of_isConnectionAt {d : Derivation k F F}
    (hd : ∀ b, d (ψ b) = ψ (baseDerivation R E.D b)) {x : W.family.P₁.A →ₐ[k] F}
    (hx : ∀ b, x (algebraMap _ W.family.P₁.A b) = ψ (C.toTwoChartCurve.res₁ R b))
    {g : Points k H (DualNumber F)}
    (hg : IsConnectionAt W.family.P₁.isAlgebraCoaction c.conn₁ d x g)
    (hgπ : ∀ h, π h = 0 → pointHom g h = 0) :
    ∃ (Q : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k)))
        (X ⊗ (algSpec (.of k)).obj (op R))) (D' : Q.ConnectionAlongFst) (w : TorsorMapAlong π Q P),
      w.IsCompatible D' D := by
  obtain ⟨y, ⟨hyx, hy⟩, -⟩ := W.family.ι₁.existsUnique_algHom x ψ hx
  replace hy := DFunLike.congr_fun hy
  have hyd : IsHorizontalOver y (baseDerivation R E.D) d := fun s => by
    rw [show y (algebraMap _ W.family.P.A s) = ψ s from hy s, hd]
    exact (hy _).symm
  have hxd : IsHorizontalOver x (baseDerivation R E.D₁) d := fun s => by
    rw [hx, hx, hd]
    exact congrArg ψ ((E.baseDerivation_res₁ R s).trans (one_mul _))
  obtain ⟨g', hg', -⟩ := hyd.existsUnique c.isConnection
  obtain rfl : g' = g := (hxd.existsUnique c.isConnection₁).unique
    (hyx ▸ hg'.comp_right W.family.ι₁.isEquivariant fun a =>
      ((c.isRestriction₁ a).trans (by rw [map_one, one_mul])).symm) hg
  exact exists_isCompatible_of_homAlong hE hR hc hπ hψ hdiv (reductionOfPoint π y hy)
    fun a ha => reductionOfPoint_derivation_eq_zero hπ c.isConnection hy hg' hgπ ha

end MainEquivalence
