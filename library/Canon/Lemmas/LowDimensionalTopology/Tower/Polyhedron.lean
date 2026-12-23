/-
Polyhedra of space with boundedly many simplices.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Polyhedra of bounded size

A polyhedron of size `t` is a union of at most `t` convex hulls of four points of space.  They may
meet in any way and may be flat.

## Main definitions

* `LowDimensionalTopology.Tower.IsPolyhedronWith`

## Main results

* `LowDimensionalTopology.Tower.IsPolyhedronWith.isCompact`, `LowDimensionalTopology.Tower.IsPolyhedronWith.union`,
  `LowDimensionalTopology.Tower.IsPolyhedronWith.biUnion_finset`,
  `LowDimensionalTopology.Tower.isPolyhedronWith_convexHull`.
* `LowDimensionalTopology.Tower.exists_range_eq_of_card_le_four`: few points as the corners of a simplex.
-/

open Set

namespace LowDimensionalTopology.Tower

/-- `X` is a union of at most `t` simplices of space. -/
def IsPolyhedronWith (t : ℕ) (X : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ s ≤ t, ∃ T : Fin s → Fin 4 → EuclideanSpace ℝ (Fin 3), X = ⋃ i, convexHull ℝ (range (T i))

namespace IsPolyhedronWith

variable {t u : ℕ} {X Y : Set (EuclideanSpace ℝ (Fin 3))}

/-- More simplices may be allowed. -/
theorem mono (hX : IsPolyhedronWith t X) (htu : t ≤ u) : IsPolyhedronWith u X :=
  let ⟨s, hs, T, hT⟩ := hX
  ⟨s, hs.trans htu, T, hT⟩

/-- A polyhedron is compact. -/
theorem isCompact (hX : IsPolyhedronWith t X) : IsCompact X := by
  obtain ⟨s, -, T, rfl⟩ := hX
  exact isCompact_iUnion fun i => (finite_range (T i)).isCompact_convexHull ℝ

/-- A polyhedron is closed. -/
theorem isClosed (hX : IsPolyhedronWith t X) : IsClosed X :=
  hX.isCompact.isClosed

/-- The sizes add under unions. -/
theorem union (hX : IsPolyhedronWith t X) (hY : IsPolyhedronWith u Y) :
    IsPolyhedronWith (t + u) (X ∪ Y) := by
  obtain ⟨a, ha, S, rfl⟩ := hX
  obtain ⟨b, hb, T, rfl⟩ := hY
  refine ⟨a + b, Nat.add_le_add ha hb, Fin.append S T, ?_⟩
  ext x
  simp only [mem_union, mem_iUnion]
  refine ⟨?_, fun ⟨i, hi⟩ => ?_⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact ⟨i.castAdd b, by rwa [Fin.append_left]⟩
    · exact ⟨i.natAdd a, by rwa [Fin.append_right]⟩
  · induction i using Fin.addCases with
    | left i => exact Or.inl ⟨i, by rwa [Fin.append_left] at hi⟩
    | right i => exact Or.inr ⟨i, by rwa [Fin.append_right] at hi⟩

/-- Boundedly many polyhedra of bounded size make one. -/
theorem biUnion_finset {ι : Type*} (s : Finset ι) {B : ℕ}
    {P : ι → Set (EuclideanSpace ℝ (Fin 3))} (hP : ∀ i ∈ s, IsPolyhedronWith B (P i)) :
    IsPolyhedronWith (s.card * B) (⋃ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_of_eq (by simp), Fin.elim0, by simp⟩
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha, add_mul, one_mul, add_comm]
    exact (hP a (Finset.mem_insert_self a s)).union
      (ih fun i hi => hP i (Finset.mem_insert_of_mem hi))

end IsPolyhedronWith

/-- A simplex is a polyhedron of size one. -/
theorem isPolyhedronWith_convexHull (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    IsPolyhedronWith 1 (convexHull ℝ (range p)) :=
  ⟨1, le_rfl, fun _ => p, (iUnion_const _).symm⟩

/-- A nonempty set of at most four points lists four of them. -/
theorem exists_range_eq_of_card_le_four {α : Type*} {A : Finset α} (hne : A.Nonempty)
    (hA : A.card ≤ 4) : ∃ f : Fin 4 → α, range f = A := by
  obtain ⟨g⟩ : Nonempty (A ↪ Fin 4) := Function.Embedding.nonempty_of_card_le (by simpa using hA)
  have : Nonempty A := hne.to_subtype
  refine ⟨fun i => ((Function.invFun g i : A) : α), ?_⟩
  rw [show (fun i => ((Function.invFun g i : A) : α)) = Subtype.val ∘ Function.invFun g from rfl,
    range_comp, (Function.invFun_surjective g.injective).range_eq, image_univ,
    Subtype.range_coe_subtype]
  exact ofPred_mem_eq

end LowDimensionalTopology.Tower
