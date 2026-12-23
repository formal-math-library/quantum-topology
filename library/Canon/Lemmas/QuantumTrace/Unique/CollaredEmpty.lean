/-
The collar normal form of the stated tangles of a triangulated surface without faces.
-/
import Canon.Lemmas.QuantumTrace.Unique.Diagram
import Canon.Lemmas.Skein.Wall.IsotopicTrans

/-!
# The collar normal form on a surface without faces

A space with an ideal triangulation without faces is empty, so a stated tangle over it has no
component with ends, and every parametrisation of it is collared (`Skein.IsCollared`) for want
of an end.  This is the degenerate case of the collar normal form of the stated tangles of a
triangulated surface without inner edges.

## Main results

* `Surface.IdealTriangulation.isEmpty_of_isEmpty`: a space with an ideal triangulation without
  faces is empty.
* `Skein.exists_isCollared_of_isEmpty`: every stated tangle of a triangulated surface without
  faces is isotopic to a collared one.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Surface.IdealTriangulation

/-- A space with an ideal triangulation without faces is empty. -/
theorem isEmpty_of_isEmpty {S : Type*} [TopologicalSpace S] {F E : Type*} [IsEmpty F]
    (lam : Surface.IdealTriangulation S F E) : IsEmpty S :=
  ⟨fun x => by
    obtain ⟨p, -⟩ := Quot.exists_rep (lam.toHomeomorph.symm x)
    exact isEmptyElim p.1⟩

end Surface.IdealTriangulation

namespace Skein

/-- **Collar normal form, no face.**  Every stated tangle of a triangulated surface without
faces is isotopic to a collared one: the surface is empty, the tangle has no component with
ends, and it is its own collar normal form. -/
theorem exists_isCollared_of_isEmpty {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} [IsEmpty F]
    (lam : Surface.IdealTriangulation S F E) (T : StatedSurfaceTangle (𝓡∂ 2) S) :
    ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) (f : Fin m → F)
      (hca : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a) (σ : Fin m → Bool → ℤˣ),
      IsCollared lam f a ∧ T.IsotopicB (StatedTangle.ofParam hca σ) := by
  have hS : IsEmpty S := lam.isEmpty_of_isEmpty
  obtain ⟨n, m, c, a, σ, h, hB, he⟩ := T.2
  obtain rfl : m = 0 := by
    by_contra hm
    exact hS.false (a ⟨0, Nat.pos_of_ne_zero hm⟩ (0, 0)).1
  refine ⟨n, 0, c, a, fun j => j.elim0, h, σ,
    ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, 1, 1, one_pos,
      one_pos, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩, ?_⟩
  have hT : T = StatedTangle.ofParam h σ := Subtype.ext (Prod.ext hB he)
  rw [← hT]
  exact StatedTangle.IsotopicB.refl T

end Skein
