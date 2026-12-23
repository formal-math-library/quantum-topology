import Canon.Lemmas.PDG.Derived.GroundFieldOp
import Canon.Published3.PDG.ConeMap
import Canon.Published3.PDG.EulerClass
import Canon.Published3.PDG.Regular

/-!
# Classes of p-DG modules

The proof that computes the Grothendieck group of p-complexes uses the graded dimension of a module
modulo `1 + T^δ + ⋯ + T^((p-1)δ)`, the value of the graded dimension in the ring `O_p`, the regular
module of a p-DG algebra and the morphism of cones of a commutative square. They are the official
ones.

## Main results

* `Published3.Links.PDGClasses.eulerIdeal_eq`, `eulerClass_eq`, `cyclotomicClass_eq`
* `Published3.Links.PDGClasses.regular_eq`, `coneMap_eq`
-/

open CategoryTheory

namespace Published3.Links.PDGClasses

universe u

/-- **The ideal of relations.** The two ideals are equal. -/
theorem eulerIdeal_eq (p : ℕ) (δ : ℤ) :
    PDG.Ground.eulerIdeal p δ = Published3.PDG.eulerIdeal p δ :=
  rfl

/-- **The regular module.** The two modules are equal. -/
theorem regular_eq {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} (A : PDG.Alg k p δ) :
    PDG.Mod.regular A = Published3.PDG.regular A :=
  rfl

section Field

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ}

/-- **Euler classes.** The two classes of a finite-dimensional module are equal. -/
theorem eulerClass_eq {A : PDG.Alg k p δ} (M : PDG.Mod A) [FiniteDimensional k M.carrier] :
    PDG.Ground.eulerClass M = Published3.PDG.eulerClass M :=
  rfl

/-- **Classes in `O_p`.** The two classes of a finite-dimensional module are equal. -/
theorem cyclotomicClass_eq [NeZero p] {A : PDG.Alg k p 2} (M : PDG.Mod A)
    [FiniteDimensional k M.carrier] :
    PDG.Ground.cyclotomicClass M = Published3.PDG.cyclotomicClass M :=
  rfl

end Field

/-- **Morphisms of cones.** The two morphisms of a commutative square are equal. -/
theorem coneMap_eq {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ}
    {A : PDG.Alg k p δ} {M N M' N' : PDG.Mod A} {u : M ⟶ N} {u' : M' ⟶ N'} (a : M ⟶ M')
    (b : N ⟶ N') (h : a ≫ u' = u ≫ b) :
    PDG.Mod.coneMap a b h = Published3.PDG.coneMap a b h.symm :=
  rfl

end Published3.Links.PDGClasses
