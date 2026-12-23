import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Mathlib.RingTheory.RingHom.Smooth

/-!
# Steps with principal pieces

An open part of a prestack in groupoids may be enlarged by points that lie, smooth locally, in a
fixed number of principal open sets, each contained in the larger part.

## Main definition

* `DerivedGeometry.ClassicalPrestack.IsPrincipalStep`: enlargements by `N` principal open sets.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] (X : ClassicalPrestack k)

/-- Smooth locally on each point over an algebra of finite type, `N` principal open sets lie in the
open part `U'` and contain its points over the ground ring outside `U`. -/
def IsPrincipalStep (N : ℕ) (U U' : ObjectProperty X.obj) : Prop :=
  ∀ (x : X.obj) [Algebra.FiniteType k (X.p.obj x)] (p : PrimeSpectrum (X.p.obj x)),
    ∃ (y : X.obj) (g : x ⟶ y), (X.p.map g).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (X.p.map g).hom.toRingHom) ∧
      ∃ f : Fin N → X.p.obj y, ∀ (z : X.obj) (h : y ⟶ z),
        ((∃ i, IsUnit ((X.p.map h).hom (f i))) → U' z) ∧
        (Function.Bijective (algebraMap k (X.p.obj z)) → U' z → ¬U z →
          ∃ i, IsUnit ((X.p.map h).hom (f i)))

end DerivedGeometry.ClassicalPrestack

end
