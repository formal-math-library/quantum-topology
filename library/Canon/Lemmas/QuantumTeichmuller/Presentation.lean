import Canon.Lemmas.Checks.FareySet.EdgeFractions
import Canon.Lemmas.QuantumTorus.Presentation

/-!
# The Chekhov–Fock algebras by generators and relations

The Chekhov–Fock algebra of an ideal triangulation is the algebra with an invertible generator for
each edge and one relation for each pair of edges, given by the adjacency matrix; the one of a
marked surface has the generators of the inner edges only.

## Main results

* `FareySet.IdealTriangulation.existsUnique_algHom_chekhovFock`
* `FareySet.IdealTriangulation.existsUnique_algHom_innerChekhovFock`
* `FareySet.IdealTriangulation.existsUnique_algHom_markedChekhovFock`
-/

open Skein.QuantumTorus

namespace FareySet.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {R : Type*} [CommRing R] {B : Type*} [Ring B] [Algebra R B]

/-- **The Chekhov–Fock algebra** has the generators `X i`, one for each edge, their inverses, and
the relations `X i * X j = q ^ (2 * σ i j) • (X j * X i)` with the adjacency matrix `σ`: invertible
elements of an algebra that satisfy the relations are the values of exactly one homomorphism. -/
theorem existsUnique_algHom_chekhovFock (T : IdealTriangulation G p cusp ι) (q : Rˣ) (u : ι → Bˣ)
    (hu : ∀ i j, (u i : B) * u j =
      ((q ^ (2 * T.adjacency i j) : Rˣ) : R) • ((u j : B) * u i)) :
    ∃! φ : T.ChekhovFock R q →ₐ[R] B, ∀ i, φ (ChekhovFock.gen q T i) = u i :=
  existsUnique_algHom_single q T.edgeForm (fun a b => T.edgeForm_antisymm b a) u fun i j => by
    rw [edgeForm_single_single, hu]

/-- **The Chekhov–Fock algebra on the inner edges** has the generators `X i`, one for each inner
edge, their inverses, and the relations `X i * X j = q ^ (2 * σ i j) • (X j * X i)` with the
adjacency matrix `σ`. -/
theorem existsUnique_algHom_innerChekhovFock (T : IdealTriangulation G p cusp ι) (q : Rˣ)
    (u : {i // T.IsInnerEdge i} → Bˣ)
    (hu : ∀ i j : {i // T.IsInnerEdge i}, (u i : B) * u j =
      ((q ^ (2 * T.adjacency i j) : Rˣ) : R) • ((u j : B) * u i)) :
    ∃! φ : T.InnerChekhovFock R q →ₐ[R] B,
      ∀ i : {i // T.IsInnerEdge i}, φ (InnerChekhovFock.gen q T i i.2) = u i :=
  have : Fintype {i // T.IsInnerEdge i} := Fintype.ofFinite _
  existsUnique_algHom_single q T.edgeFormInner
    (Checks.RationalFractions.edgeFormInner_antisymm T) u fun i j => by
      rw [Checks.RationalFractions.edgeFormInner_single_single, hu]

/-- **The Chekhov–Fock algebra of a marked surface** has the generators `Y a`, one for each inner
edge, their inverses, and the relations `Y a * Y b = q ^ (4 * σ a b) • (Y b * Y a)` with the
adjacency matrix `σ`. -/
theorem existsUnique_algHom_markedChekhovFock (T : IdealTriangulation G p cusp ι) (q : Rˣ)
    (u : {i // T.IsInnerEdge i} → Bˣ)
    (hu : ∀ i j : {i // T.IsInnerEdge i}, (u i : B) * u j =
      ((q ^ (4 * T.adjacency i j) : Rˣ) : R) • ((u j : B) * u i)) :
    ∃! φ : T.MarkedChekhovFock R q →ₐ[R] B,
      ∀ i : {i // T.IsInnerEdge i}, φ (MarkedChekhovFock.gen q T i i.2) = u i :=
  existsUnique_algHom_innerChekhovFock T (q ^ 2) u fun i j => by
    rw [hu, ← zpow_natCast, ← zpow_mul, ← mul_assoc]
    rfl

end FareySet.IdealTriangulation
