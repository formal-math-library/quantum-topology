import Canon.Lemmas.SSet.HomSpaceNerveWeak
import Canon.Lemmas.SSet.KanLifting

/-!
# Weakly contractible Kan complexes

A Kan complex `E` whose map to the point is a weak equivalence (`SSet.IsWeakEquivalence`: a
bijection on homotopy classes of maps into every Kan complex) is a contractible Kan complex: the
map `E ⟶ Δ⁰` is a trivial fibration, that is, every sphere `∂Δ[n] ⟶ E` extends over `Δ[n]`.

The identity of `E` is joined to a constant map by a chain of homotopies. Restriction of maps
into `E` along `∂Δ[n] ⟶ Δ[n]` is a Kan fibration of function complexes, so a vertex over one end
of an edge can be moved to the other end: if one of two homotopic maps `∂Δ[n] ⟶ E` extends over
`Δ[n]`, so does the other. A constant sphere extends.

## Main results

* `SSet.exists_extension_iff_of_homotopy`: homotopic maps into a Kan complex extend together
  along a monomorphism.
* `SSet.trivialFibrations_toUnit_of_isWeakEquivalence`: a weakly contractible Kan complex is
  contractible.
-/

universe u

namespace SSet

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
open HomotopicalAlgebra KanHomotopy

/-- If one of two homotopic maps into a Kan complex extends along a monomorphism `i`, so does the
other: a homotopy is an edge of the function complex, and restriction along `i` is a Kan
fibration. -/
theorem exists_extension_of_homotopy {A B E : SSet.{u}} [KanComplex E] (i : A ⟶ B) [Mono i]
    {f g : A ⟶ E} (H : Homotopy f g) (hf : ∃ τ : B ⟶ E, i ≫ τ = f) :
    ∃ τ : B ⟶ E, i ≫ τ = g := by
  obtain ⟨τ, rfl⟩ := hf
  obtain ⟨w, hw⟩ := exists_vertex_of_fibration ((MonoidalClosed.pre i).app E) (funVertex τ)
    (y := funVertex g) (by rw [pre_app_funVertex]; exact homotopyEdge H)
  obtain ⟨l, rfl⟩ := funVertex_surjective w
  exact ⟨l, funVertex_injective (by rw [← pre_app_funVertex]; exact hw)⟩

/-- Homotopic maps into a Kan complex extend together along a monomorphism. -/
theorem exists_extension_iff_of_homotopy {A B E : SSet.{u}} [KanComplex E] (i : A ⟶ B) [Mono i]
    {f g : A ⟶ E} (H : Homotopy f g) :
    (∃ τ : B ⟶ E, i ≫ τ = f) ↔ ∃ τ : B ⟶ E, i ≫ τ = g :=
  ⟨exists_extension_of_homotopy i H, exists_extension_of_homotopy i (homotopy_symm ⟨H⟩).some⟩

/-- Maps into a Kan complex joined by a chain of homotopies extend together along a
monomorphism. -/
theorem exists_extension_iff_of_eqvGen_homotopy {A B E : SSet.{u}} [KanComplex E] (i : A ⟶ B)
    [Mono i] {f g : A ⟶ E}
    (h : Relation.EqvGen (fun a b : A ⟶ E ↦ Nonempty (Homotopy a b)) f g) :
    (∃ τ : B ⟶ E, i ≫ τ = f) ↔ ∃ τ : B ⟶ E, i ≫ τ = g := by
  induction h with
  | rel _ _ h => exact exists_extension_iff_of_homotopy i h.some
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A weakly contractible Kan complex is contractible: its map to the point is a trivial
fibration. The identity is joined to a constant map by a chain of homotopies, and a constant
sphere extends over the simplex. -/
theorem trivialFibrations_toUnit_of_isWeakEquivalence {E : SSet.{u}} [KanComplex E]
    (h : IsWeakEquivalence (toUnit E)) : trivialFibrations (toUnit E) := by
  rw [trivialFibrations_toUnit_iff_boundary]
  intro n s
  obtain ⟨k, hk⟩ := (h E).1 (𝟙 E)
  have hs := exists_extension_iff_of_eqvGen_homotopy (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
    (eqvGen_homotopy_precomp s hk)
  rw [Category.comp_id] at hs
  exact hs.1 ⟨toUnit _ ≫ k, by
    rw [← Category.assoc, ← Category.assoc, toUnit_unique (∂Δ[n].ι ≫ toUnit _) (s ≫ toUnit E)]⟩

end SSet
