import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.Fintype.List
import Canon.Lemmas.RepresentationTheory.CellAction.Forest
import Canon.Lemmas.Soergel.Cartan.CellGraded

/-!
# The vertices over a forest are finite in number and have homogeneous ideals

A vertex is a base and a path without repetitions, and the levels of an edge are bounded by the
length of its braid relation. The ideals of the bases are spanned by homogeneous polynomials and
pulling along the path keeps them homogeneous.

* `Soergel.finite_vertex`: there are finitely many vertices.
* `Soergel.isHomogeneousIdeal_ideal`: the ideal of a vertex is homogeneous.
-/

open MvPolynomial CellAction

noncomputable section

namespace Soergel

/-- A forest has finitely many vertices. -/
theorem finite_vertex {k S : Type} [Field k] [Finite S] (Ω : Weights k S) (len : S → S → ℕ) :
    Finite (Vertex Ω len) := by
  classical
  have := Fintype.ofFinite S
  have hbase : Set.Finite {β : Base S | Ω.IsBase len β} := by
    refine ((Set.finite_range (Base.root (S := S))).union (Set.finite_range fun x :
      (Σ s : S, Σ o : S, Fin (len s o)) => Base.level x.1 x.2.1 x.2.2.1)).subset fun β hβ => ?_
    cases β with
    | root r => exact Or.inl ⟨r, rfl⟩
    | level s o m => exact Or.inr ⟨⟨s, o, m, hβ.2.2⟩, rfl⟩
  have := hbase.to_subtype
  refine Finite.of_injective (fun v : Vertex Ω len =>
    ((⟨v.base, v.isBase⟩ : {β : Base S | Ω.IsBase len β}),
      (⟨v.path, v.isPath.nodup⟩ : {l : List S // l.Nodup}))) fun v w h => ?_
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
  exact Vertex.ext h.1 h.2

variable {k : Type} [Field k] [NeZero (2 : k)] {n : ℕ} (Ω : Weights k (Fin n))

omit [NeZero (2 : k)] in
/-- The ideal of a base is homogeneous. -/
theorem isHomogeneousIdeal_baseIdeal : ∀ β : Base (Fin n), IsHomogeneousIdeal (Ω.baseIdeal β)
  | .root r => isHomogeneousIdeal_span fun g hg => by
    rcases hg with rfl | ⟨a, -, rfl⟩
    exacts [⟨2, (isHomogeneous_X k r).pow 2⟩, ⟨1, isHomogeneous_X k a⟩]
  | .level s o j => by
    change IsHomogeneousIdeal (Ω.levelIdeal s o j)
    rw [Weights.levelIdeal, Weights.edgeIdeal, ← Ideal.span_union]
    refine isHomogeneousIdeal_span fun g hg => ?_
    rcases hg with (rfl | ⟨a, -, rfl⟩) | rfl
    · refine ⟨2, ?_⟩
      rw [Weights.quad]
      refine (IsHomogeneous.add (IsHomogeneous.add ?_ ?_) ?_)
      · exact ((isHomogeneous_X k s).pow 2).C_mul _
      · exact (((isHomogeneous_X k s).mul (isHomogeneous_X k o))).C_mul _
      · exact ((isHomogeneous_X k o).pow 2).C_mul _
    · exact ⟨1, isHomogeneous_X k a⟩
    · exact ⟨1 * j, (isHomogeneous_X k o).pow j⟩

/-- The ideal of the end of a path is homogeneous. -/
theorem isHomogeneousIdeal_pathIdeal (β : Base (Fin n)) :
    ∀ l : List (Fin n), IsHomogeneousIdeal (Ω.pathIdeal β l)
  | [] => isHomogeneousIdeal_baseIdeal Ω β
  | c :: l => isHomogeneousIdeal_pull Ω c (isHomogeneousIdeal_pathIdeal β l)

/-- The ideal of a vertex is homogeneous. -/
theorem isHomogeneousIdeal_ideal {len : Fin n → Fin n → ℕ} (v : Vertex Ω len) :
    IsHomogeneousIdeal v.ideal :=
  isHomogeneousIdeal_pathIdeal Ω v.base v.path

end Soergel
