/-
The quantum Teichmüller space as a quotient of the disjoint union of the fraction algebras.
-/
import Canon.Lemmas.QuantumTeichmuller.QuantumTeichmullerSpace

/-!
# The quantum Teichmüller space as a quotient

The fraction algebras of all ideal triangulations are glued along the Chekhov–Fock coordinate
changes.  The classes are the elements of the quantum Teichmüller space.

## Main results

* `FareySet.exists_quotient_equiv_quantumTeichmullerSpace`: the bijection.
-/

namespace FareySet

open IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*}
  [CommRing R] [IsDomain R] {κ : Rˣ}
  {Φ : ∀ T T' : IdealTriangulation G p cusp ι,
    T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ}

/-- **The quantum Teichmüller space is the quotient of the disjoint union of the fraction algebras
by the coordinate changes `Φ`.**  The operations are those of the fraction algebra of any `T`, as
`x ↦ x T` is a homomorphism. -/
theorem exists_quotient_equiv_quantumTeichmullerSpace [Nonempty (IdealTriangulation G p cusp ι)]
    (hΦ : IsCoordinateChange κ Φ) :
    ∃ e : quantumTeichmullerSpace G p cusp ι κ ≃
      Quot fun x x' : Σ T : IdealTriangulation G p cusp ι, T.InnerFractionAlgebra R κ =>
        x.2 = Φ x.1 x'.1 x'.2, ∀ x T, e x = Quot.mk _ ⟨T, x.1 T⟩ := by
  obtain ⟨T₀⟩ := ‹Nonempty (IdealTriangulation G p cusp ι)›
  have hmk (x : quantumTeichmullerSpace G p cusp ι κ) (T) :
      (Quot.mk _ ⟨T₀, x.1 T₀⟩ : Quot fun x x' : Σ T : IdealTriangulation G p cusp ι,
        T.InnerFractionAlgebra R κ => x.2 = Φ x.1 x'.1 x'.2) = Quot.mk _ ⟨T, x.1 T⟩ :=
    Quot.sound (quantumTeichmullerSpace.apply_eq hΦ x T₀ T)
  refine ⟨Equiv.ofBijective (fun x => Quot.mk _ ⟨T₀, x.1 T₀⟩) ⟨fun x y h => ?_, ?_⟩, hmk⟩
  · refine quantumTeichmullerSpace.ext_of_apply_eq T₀ ?_
    have := congrArg (Quot.lift (fun z => Φ T₀ z.1 z.2) fun a b hab => by
      rw [hab, ← hΦ.2.1]) h
    simpa only [hΦ.1] using this
  · rintro ⟨T, y⟩
    obtain ⟨x, rfl, -⟩ := quantumTeichmullerSpace.existsUnique_apply_eq κ T y
    exact ⟨x, hmk x T⟩

end FareySet
