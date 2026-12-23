import Canon.Lemmas.SatakeTheory.OpenWindow.ClassLevel

/-!
# The levels exhaust the classes of loops

Every loop has a level, so every point with the class of a loop lies in the part of some level, and
in those of all higher levels.

## Main results

* `SatakeTheory.OneLabel.exists_hasLevel`
* `SatakeTheory.OpenWindow.NaturalClass.exists_level`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement HopfAlgebra DerivedGeometry
open SatakeTheory.OneLabel

namespace SatakeTheory

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- Every loop has a level. -/
theorem OneLabel.exists_hasLevel (ρ : MatrixRealisation k H) {R : Type u} [CommRing R]
    [Algebra k R] (g : LoopGroup k H R) : ∃ N, ∀ M ≥ N, HasLevel ρ M g := by
  obtain ⟨N, hN⟩ := Finset.exists_le (Finset.univ.image fun p : Σ j : Fin ρ.count,
    Fin (ρ.size j) × Fin (ρ.size j) => max (-(ρ.matrix g p.1 p.2.1 p.2.2).order).toNat
      (-(ρ.matrix g⁻¹ p.1 p.2.1 p.2.2).order).toNat)
  have h (j a b) := hN _ (Finset.mem_image.2 ⟨⟨j, a, b⟩, Finset.mem_univ _, rfl⟩)
  dsimp only at h
  exact ⟨N, fun M hM =>
    ⟨fun j a b n hn => HahnSeries.coeff_eq_zero_of_lt_order (by have := h j a b; omega),
      fun j a b n hn => HahnSeries.coeff_eq_zero_of_lt_order (by have := h j a b; omega)⟩⟩

/-- **Points with classes of loops have a level.** -/
theorem OpenWindow.NaturalClass.exists_level [Algebra.FinitePresentation k H]
    {P : ClassicalPrestack k} (c : NaturalClass H P) (ρ : MatrixRealisation k H) {a : P.obj}
    (h : ∃ g, loopTorsorClass k H (P.p.obj a) g = c.cls a) : ∃ N, ∀ M ≥ N, c.level ρ M a := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨N, hN⟩ := exists_hasLevel ρ g
  exact ⟨N, fun M hM => ⟨g, hN M hM, hg⟩⟩

end SatakeTheory

end
