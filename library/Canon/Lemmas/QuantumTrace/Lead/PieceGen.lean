/-
A single vertical arc of the model triangle with the states `+`, `+` is a corner generator.
-/
import Canon.Lemmas.QuantumTrace.FaceTrace
import Canon.Lemmas.QuantumTrace.Lead.NormalParam
import Canon.Lemmas.QuantumTrace.Unique.ArcSingle

/-!
# One all-plus arc of the model triangle is a corner generator

A family of vertical arcs with all states `+` (`Skein.IsPlusArcFamily`) which has one arc is a
vertical arc in the sense of Bonahon and Wong, with the state `+` at both ends.  If the arc
joins two different sides of the model triangle, these are the sides `k + 1` and `k` of a corner
`k`, in one of the two orders; the arc may be read in either direction, so its class in the
stated skein algebra is the image of the generator `(k, +, +)` under the presentation by the
corner arcs.

## Main results

* `Skein.IsPlusArcFamily.isVerticalArc`: a family with one arc is a vertical arc.
* `Skein.IsPlusArcFamily.mk_eq_gen`: one arc which joins two different sides of the model
  triangle is a corner generator.
-/

open scoped Manifold ContDiff
open Set Surface

universe u

noncomputable section

namespace Skein.IsPlusArcFamily

/-- **A family with one vertical arc is a vertical arc**, from the point over the start of the
arc, at the height of the start, to the point over its end, with the state `+` at both ends. -/
theorem isVerticalArc {D : Type u} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
    [IsManifold (𝓡∂ 2) ∞ D] {T : StatedSurfaceTangle (𝓡∂ 2) D} {α : Fin 1 → ℝ → D}
    {η : Fin 1 → ℝ → ℝ} {r : ℝ} (hT : IsPlusArcFamily T α η r) :
    T.IsVerticalArc (α 0 0, η 0 0) (α 0 1, η 0 1) 1 1 := by
  obtain ⟨hr, -, -, -, hinj, h, rfl⟩ := hT
  have ea : (fun j : Fin 1 => verticalBand (α j) (η j) r) =
      fun _ : Fin 1 => verticalBand (α 0) (η 0) r := by
    funext j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl
  have eσ : (fun (_ : Fin 1) (_ : Bool) => (1 : ℤˣ)) = fun _ b => bif b then 1 else 1 := by
    funext j b
    cases b <;> rfl
  refine ⟨verticalBand (α 0) (η 0) r, ea ▸ h, ?_, fun t _ s _ => rfl,
    fun t _ s _ s' _ hss' => ?_, fun t ht t' ht' e => (hinj 0 0 t ht t' ht' e).2,
    by simp [verticalBand], by simp [verticalBand]⟩
  · refine Prod.ext ?_ ?_
    · change bandSystemSet (fun i : Fin 0 => i.elim0)
        (fun j : Fin 1 => verticalBand (α j) (η j) r) = _
      rw [ea]
    · change bandEnds (fun j : Fin 1 => verticalBand (α j) (η j) r) (fun _ _ => (1 : ℤˣ)) =
        bandEnds (fun _ : Fin 1 => verticalBand (α 0) (η 0) r) (fun _ b => bif b then 1 else 1)
      rw [ea, eσ]
  · have := mul_lt_mul_of_pos_left hss' hr
    simpa [verticalBand] using this

/-- **One all-plus arc around a corner is a generator.**  A single vertical arc of the model
triangle with the states `+`, `+` which joins two different sides is a corner generator: its
class in the stated skein algebra is the image of a generator `(k, 1, 1)` under every
presentation of that algebra by the corner arcs.  Here `k` is the corner between the two sides:
the arc is read from the side `k + 1` to the side `k`. -/
theorem mk_eq_gen (R : Type*) [CommRing R] (r₀ : Rˣ)
    {ψ : TriangleAlgebra R r₀ ≃ₐ[R] StatedSkein ModelTriangle.orientation.{u} R r₀}
    (hψ : IsCornerArcPresentation r₀ ψ) {T : StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u}}
    {α : Fin 1 → ℝ → ModelTriangle.{u}} {η : Fin 1 → ℝ → ℝ} {r : ℝ}
    (hT : IsPlusArcFamily T α η r) {a b : Fin 3} (hab : a ≠ b)
    (h0 : α 0 0 ∈ ModelTriangle.triangulation.{u}.edgeSet a)
    (h1 : α 0 1 ∈ ModelTriangle.triangulation.{u}.edgeSet b) :
    ∃ k : Fin 3, StatedSkein.mk ModelTriangle.orientation R r₀ T =
      ψ (TriangleAlgebra.gen R r₀ (k, 1, 1)) := by
  have hcases : ∀ a b : Fin 3, a = b ∨ a = b + 1 ∨ b = a + 1 := by decide
  have hK := hT.isVerticalArc
  rcases hcases a b with e | rfl | rfl
  · exact absurd e hab
  · exact ⟨b, (hψ b 1 1 T _ _ hK h0 h1).symm⟩
  · exact ⟨a, (hψ a 1 1 T _ _ hK.symm h1 h0).symm⟩

end Skein.IsPlusArcFamily
