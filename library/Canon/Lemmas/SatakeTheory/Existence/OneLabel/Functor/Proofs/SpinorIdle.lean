import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.IdleRoots
import Canon.Lemmas.SatakeTheory.Existence.Spinor.IdleVacuum
import Canon.Lemmas.SatakeTheory.Existence.Spinor.Proofs.SpinorRoot

/-!
# The canonical roots of idle chains

The vacua are generators of square one for the canonical roots of the idle runs of chains with a
chart with spinors.

## Main definitions

* `SatakeTheory.spinorIdleRoots`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
open LanglandsStatement.FactorisationOperation (Label)
open scoped TensorProduct

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

section Rooted

variable {A B : ChainPoint.{u, w} X (hopfGroup k H)} {V W : Type u} [AddCommGroup V]
  [Module A.algebra V] [AddCommGroup W] [Module B.algebra W] [Subsingleton (Label A.operation)]
  [Subsingleton (Label B.operation)] (S : SpinorSpace A V) {T : SpinorSpace B W}
  (hA : ∀ D, IsIdleRun A D) (hB : ∀ D, IsIdleRun B D)

/-- The vacuum of an idle run as an element of the root. -/
def SpinorSpace.rootedVacuum {D : RootSet A.operation} (hD : IsIdleRun A D) :
    (S.toRooted hH).root D :=
  S.idleVacuum hD

theorem SpinorSpace.isOne_square {D : RootSet A.operation} (hD : IsIdleRun A D) :
    hD.IsOne ((S.square hH D).map (S.idleVacuum hD ⊗ₜ S.idleVacuum hD)) :=
  S.scalar_square hH hD

/-- The vacua of idle runs are generators of square one. -/
def SpinorSpace.idleGenerators : IdleGenerators (S.toRooted hH) where
  isIdleRun := hA
  root D := S.rootedVacuum hH (hA D)
  isOne_square D := S.isOne_square hH (hA D)

variable {S} in
theorem SpinorMap.isMap {f : ChainPoint.Hom A B} (φ : SpinorMap S T f) :
    (S.idleGenerators hH hA).IsMap (T.idleGenerators hH hB) (φ.toRooted hH) := fun _ _ h =>
  φ.lineMap_idleVacuum (hA _) (hB _) h

end Rooted

variable (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)

/-- The vacua of a chain with a chart with spinors. -/
def spinorGenerators (A : (hasSpinorChart.{u, w} 𝒜 F).FullSubcategory)
    (hA : ∀ D, IsIdleRun A.obj D) : IdleGenerators ((spinorRoot hH 𝒜 F).obj A) :=
  have := A.property.choose_spec.subsingleton
  (A.property.choose_spec.toSpinorSpace hH).idleGenerators hH hA

variable {𝒜 F} in
theorem isMap_spinorGenerators {A B : (hasSpinorChart.{u, w} 𝒜 F).FullSubcategory} (f : A ⟶ B)
    (hA : ∀ D, IsIdleRun A.obj D) (hB : ∀ D, IsIdleRun B.obj D) :
    (spinorGenerators hH 𝒜 F A hA).IsMap (spinorGenerators hH 𝒜 F B hB)
      ((spinorRoot hH 𝒜 F).map f) :=
  have := A.property.choose_spec.subsingleton
  have := B.property.choose_spec.subsingleton
  SpinorMap.isMap hH hA hB (A.property.choose_spec.toSpinorMap hH B.property.choose_spec f.hom)

/-- **The vacua are generators of square one** of the canonical roots of idle runs. -/
def spinorIdleRoots {𝒟 : Type*} [Category* 𝒟]
    (T : 𝒟 ⥤ (hasSpinorChart.{u, w} 𝒜 F).FullSubcategory)
    (hT : ∀ d D, IsIdleRun (T.obj d).obj D) : IdleRoots (T ⋙ spinorRoot hH 𝒜 F) where
  generators d := spinorGenerators hH 𝒜 F (T.obj d) (hT d)
  isMap φ := isMap_spinorGenerators hH (T.map φ) _ _

end SatakeTheory
