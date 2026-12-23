import Mathlib.Algebra.EuclideanDomain.Defs
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExternalProduct.AffineSections
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilySetting
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TripleInstance

/-!
# Quasi-coherent modules on quasi-compact separated smooth spaces

They are closed under external products, their classes out of the point vanish in large degrees,
and the objects of the Satake category are of this kind on all wide windows of graphs: with the
Künneth formula out of the point (`LanglandsSatake.kunnethBijective_smoothExternalSystem`) the
hypotheses under which products of classes on windows are bijective.

## Main definitions

* `LanglandsSatake.quasicoherentModules`

## Main results

* `LanglandsSatake.quasicoherentModules_externalProduct`
* `LanglandsSatake.exists_bound_of_quasicoherentModules`
* `LanglandsSatake.exists_quasicoherentModules_windowObj`
-/

noncomputable section

universe w u

open CategoryTheory Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] sectionsAlgebra MatrixRealisation.smooth_latticeAmbient

open SmoothSpace

variable {k : Type u} [Field k] [CharZero k]

/-- The quasi-coherent modules on a quasi-compact separated smooth space, and none otherwise. -/
def quasicoherentModules (P : SmoothSpace k) : ObjectProperty P.Modules := fun A =>
  QuasiCompact P.toOver.hom ∧ IsSeparated P.toOver.hom ∧ isQuasicoherentDModule P.toOver A

/-- External products of quasi-coherent modules are quasi-coherent. -/
theorem quasicoherentModules_externalProduct {P Q : SmoothSpace k} {A : P.Modules} {B : Q.Modules}
    (hA : quasicoherentModules P A) (hB : quasicoherentModules Q B) :
    quasicoherentModules (P.prod Q) (((externalProduct P.toOver Q.toOver).obj A).obj B) := by
  obtain ⟨hPq, hPs, hA⟩ := hA
  obtain ⟨hQq, hQs, hB⟩ := hB
  let P' : SmoothVariety k := ⟨P.toOver, P.smooth, hPs, hPq⟩
  let Q' : SmoothVariety k := ⟨Q.toOver, Q.smooth, hQs, hQq⟩
  exact ⟨(prodVariety P' Q').property.2.2, (prodVariety P' Q').property.2.1,
    isQuasicoherentDModule_externalProduct P.toOver Q.toOver hA hB⟩

section Classes

variable {P : SmoothSpace k} [HasExt.{w} P.Modules]

/-- The classes out of the point of a quasi-coherent module vanish in large degrees. -/
theorem exists_bound_of_quasicoherentModules (p : P ⟶ point k) {A : P.Modules}
    (hA : quasicoherentModules P A) :
    ∃ d, ∀ n, d ≤ n → Subsingleton
      (Ext.{w} (((smoothPullbackSystem k).pull p).obj (SmoothSpace.pointModule k)) A n) :=
  have := hA.1
  have := hA.2.1
  exists_bound_ext_pullPointModule p hA.2.2

end Classes

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {ρ : MatrixRealisation k H}
  {P : HopfAlgebra.BorelTorus k H X}

/-- **An object is quasi-coherent on all wide windows.** -/
theorem exists_quasicoherentModules_windowObj (A : ρ.SatakeCategory P) :
    ∃ n, ∀ a b, a + n ≤ b → quasicoherentModules (windowSpace ρ a b) (windowObj ρ P A a b) :=
  (exists_isHolonomicDModule_windowObj A).imp fun _ hn a b hb =>
    ⟨quasiCompact_graphAmbient ρ a b, isSeparated_graphAmbient ρ a b, (hn a b hb).isQuasicoherent⟩

end SatakePackage.LanglandsSatake

end
