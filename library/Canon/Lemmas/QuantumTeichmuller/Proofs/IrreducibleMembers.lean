/-
Irreducible representations of the polynomial core by a single triangulation.
-/
import Canon.QuantumTeichmuller.HyperbolicShadow.Proofs.Representation

/-!
# A representation of the polynomial core is irreducible when one of its members is

The members of a finite-dimensional representation of the polynomial core have one image in the
endomorphisms of the space.  So the family is irreducible exactly when its member at any one ideal
triangulation, a representation of the Chekhov–Fock algebra of that triangulation, is irreducible.

## Main results

* `FareySet.CoreRepresentation.isIrreducible_iff_member`: the condition at one triangulation.
* `FareySet.CoreRepresentation.isIrreducible_iff_forall_member`: the condition at every one.
-/

namespace FareySet.CoreRepresentation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι] {k : Type*} [Field k]
  {κ : kˣ} {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- A finite-dimensional representation of the polynomial core is irreducible exactly when its
member at the ideal triangulation `T` is an irreducible representation of the Chekhov–Fock algebra
of `T`. -/
theorem isIrreducible_iff_member (ρ : CoreRepresentation G p cusp ι κ V)
    (T : IdealTriangulation G p cusp ι) :
    ρ.IsIrreducible ↔ Nontrivial V ∧
      ∀ W : Submodule k V, (∀ X, ∀ v ∈ W, ρ.hom T X v ∈ W) → W = ⊥ ∨ W = ⊤ :=
  ⟨fun h => ⟨h.1, isIrreducible_member h T⟩, fun h => ⟨h.1, fun W hW => h.2 W (hW T)⟩⟩

/-- When there is an ideal triangulation, a finite-dimensional representation of the polynomial
core is irreducible exactly when all its members are irreducible representations of the
Chekhov–Fock algebras. -/
theorem isIrreducible_iff_forall_member [Nonempty (IdealTriangulation G p cusp ι)]
    (ρ : CoreRepresentation G p cusp ι κ V) :
    ρ.IsIrreducible ↔ ∀ T : IdealTriangulation G p cusp ι, Nontrivial V ∧
      ∀ W : Submodule k V, (∀ X, ∀ v ∈ W, ρ.hom T X v ∈ W) → W = ⊥ ∨ W = ⊤ :=
  ⟨fun h T => (ρ.isIrreducible_iff_member T).1 h,
    fun h => (ρ.isIrreducible_iff_member (Classical.arbitrary _)).2 (h _)⟩

end FareySet.CoreRepresentation
