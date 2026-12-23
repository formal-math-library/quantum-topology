/-
Every family of units at the small vertices is a family of roots of coordinates.
-/
import Canon.Lemmas.QuantumTrace.SLn.FramedHolonomy

/-!
# Coordinates with given roots

The variables of the snake matrices of a triangulated surface are units at the small vertices.  The
inverses of their `m`-th powers are nonzero numbers, one for each index of the chart of Fock and
Goncharov, and on a punctured closed surface they are the coordinates of a framed local system.

## Main results

* `FockGoncharov.exists_coordinates_of_roots`: the numbers with given roots.
* `FockGoncharov.exists_hasCoordinates_isInverseRoot`: a framed local system with these coordinates.
-/

open Surface

noncomputable section

namespace FockGoncharov

universe u v

/-- **Every family of units is a family of roots.**  The inverses of the `m`-th powers of the units
at the small vertices are nonzero numbers at the indices of the chart. -/
theorem exists_coordinates_of_roots {K : Type*} [Field K] {m : ℕ} {S F E : Type*}
    [TopologicalSpace S] {T : Surface.IdealTriangulation S F E} {σ : E → F × Fin 3}
    (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e) (x : T.smallVertices m → Kˣ) :
    ∃ X : ChartIndex F E m → K, (∀ i, X i ≠ 0) ∧ IsInverseRoot T σ X x := by
  have := T.finite_faces
  have : Finite E := Finite.of_surjective (fun p : F × Fin 3 => T.side p.1 p.2) fun e =>
    ⟨σ e, hσ e⟩
  obtain ⟨φ, h1, h2⟩ := Checks.SubdivisionVertices.exists_equiv T hσ m
  have h0 : ∀ v, (x v : K) ^ m ≠ 0 := fun v => pow_ne_zero _ (x v).ne_zero
  exact ⟨fun i => ((x (φ i) : K) ^ m)⁻¹, fun i => inv_ne_zero (h0 _),
    fun f a b hb => by simp only [h1 f a b hb, mul_inv_cancel₀ (h0 _)],
    fun e a b hb hb' => by simp only [h2 e a b hb hb', mul_inv_cancel₀ (h0 _)]⟩

/-- **Every family of units is a family of roots of the coordinates of a framed local system** on a
triangulated closed surface without some of its points. -/
theorem exists_hasCoordinates_isInverseRoot {K : Type v} [Field K] {m : ℕ} (hm : 0 < m)
    {M : Type u} [TopologicalSpace M] [CompactSpace M] [T2Space M] {P : Finset M} {F E : Type*}
    {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E} (hT : ∀ q, ∃ q', T.IsMate q q')
    (x : T.smallVertices m → Kˣ) :
    ∃ (σ : E → F × Fin 3) (X : ChartIndex F E m → K) (L : FramedLocalSystem K m P),
      HasCoordinates T σ L X ∧ IsInverseRoot T σ X x := by
  choose f k hfk using T.side_surjective
  obtain ⟨X, hX, hx⟩ := exists_coordinates_of_roots (σ := fun e => (f e, k e)) hfk x
  obtain ⟨L, hL⟩ := exists_hasCoordinates (σ := fun e => (f e, k e)) hm hfk hT hX
  exact ⟨_, X, L, hL, hx⟩

end FockGoncharov
