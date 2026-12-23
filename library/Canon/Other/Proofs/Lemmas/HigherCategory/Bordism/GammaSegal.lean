import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.SegalMapPaths
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Straightened

/-!
# Disjoint union makes bordisms symmetric monoidal

A tuple of families of bordisms is homotopic to one in which all have one grid and pairwise
different first coordinates. So the Segal maps of the bordism Gamma-space are homotopy equivalences.

## Main results

* `Canon.isWeakEquivalence_segalMap_pBord`: the Segal maps of `PBord n` are weak equivalences.
-/

open CategoryTheory Opposite Set

namespace Canon.Bordism

variable {n m : ℕ} {K : Fin n → ℕ} {a b : SimplexCategory} {l : ℕ}

/-- The translations `u (β + 1)`. -/
noncomputable def shiftWeight (u : C(TopologicalSimplex l, unitInterval)) (β : Fin m) :
    C(TopologicalSimplex l, ℝ) :=
  ⟨fun s ↦ (u s : ℝ) * ((β : ℝ) + 1),
    (continuous_subtype_val.comp u.continuous).mul continuous_const⟩

theorem shiftWeight_injective {u : C(TopologicalSimplex l, unitInterval)}
    {s : TopologicalSimplex l} (hu : (u s : ℝ) ≠ 0) :
    Function.Injective fun β : Fin m ↦ shiftWeight u β s := fun _ _ h ↦
  Fin.ext (Nat.cast_injective (R := ℝ) (add_right_cancel (mul_left_cancel₀ hu h)))

theorem shiftWeight_eq_zero {u : C(TopologicalSimplex l, unitInterval)} {s : TopologicalSimplex l}
    (hu : (u s : ℝ) = 0) (β : Fin m) : shiftWeight u β s = 0 := by
  simp [shiftWeight, hu]

namespace BordismFamily

/-- The component of a labelled family with one label. -/
noncomputable abbrev component (σ : BordismFamily n m K a.len) (β : Fin m) :
    BordismFamily n 1 K a.len :=
  σ.reindex (SegalGamma.proj m β).toFun (fun _ ↦ OrderHom.id) (𝟙 a)

theorem component_intervals (σ : BordismFamily n m K a.len) (β : Fin m) :
    (σ.component β).intervals = σ.intervals :=
  σ.intervals.reindex_id

theorem component_part (σ : BordismFamily n m K a.len) (β : Fin m) (γ : Fin 1) :
    (σ.component β).part γ = σ.part β := by
  ext p
  simp only [component, reindex, reindexPart, IntervalGrid.reindex_id, TopologicalSimplex.map_id,
    mem_ofPred_eq, SegalGamma.proj]
  refine ⟨fun ⟨_, δ, hδ, hp⟩ ↦ ?_, fun hp ↦ ⟨(σ.isBordismFamily β).mem_box p hp, β, ?_, hp⟩⟩
  · obtain rfl : δ = β := by
      by_contra hne
      simp [hne] at hδ
    exact hp
  · simp [Subsingleton.elim γ 0]

/-- A tuple of families on one grid with pairwise different first coordinates. -/
noncomputable def merge (σ : Fin m → BordismFamily n 1 K l) : BordismFamily n m K l :=
  straightened (fun β ↦ (σ β).intervals) (IntervalGrid.common fun β ↦ (σ β).intervals) id
    (fun β ↦ (σ β).part 0) (fun β ↦ (σ β).isBordismFamily 0) (.const _ 1) (.const _ 1)
    (shiftWeight (.const _ 1)) (fun _ ↦ IntervalGrid.combine_one _ _)
    (AmbientMove.disjoint_straighten _ _ _ _ fun _ ↦
      Or.inr ⟨rfl, shiftWeight_injective one_ne_zero⟩)

/-- The path from one of a tuple of families to its component of the merged family. -/
noncomputable def moveComponent (σ : Fin m → BordismFamily n 1 K l) (β : Fin m)
    (u : C(TopologicalSimplex l, unitInterval)) : BordismFamily n 1 K l :=
  straightened (fun γ ↦ (σ γ).intervals)
    ((σ β).intervals.combine (IntervalGrid.common fun γ ↦ (σ γ).intervals) u) (fun _ ↦ β)
    (fun γ ↦ (σ β).part γ) (fun γ ↦ (σ β).isBordismFamily γ) u u (fun _ ↦ shiftWeight u β)
    (fun _ ↦ rfl) (Subsingleton.pairwise)

/-- The path from a labelled family to one on the common grid, every coordinate shifted. -/
noncomputable def toCommonGrid (σ : BordismFamily n m K l)
    (u : C(TopologicalSimplex l, unitInterval)) : BordismFamily n m K l :=
  straightened (fun _ : Fin m ↦ σ.intervals)
    (σ.intervals.combine (IntervalGrid.common fun _ : Fin m ↦ σ.intervals) u) id σ.part
    σ.isBordismFamily u u (fun _ ↦ .const _ 0) (fun _ ↦ rfl)
    (AmbientMove.disjoint_straighten _ _ _ _ fun _ ↦
      Or.inl ⟨fun _ _ ↦ ⟨rfl, fun _ _ ↦ ⟨rfl, rfl⟩⟩, σ.disjoint⟩)

/-- The path separating the parts by their first coordinates. -/
noncomputable def separate (σ : BordismFamily n m K l)
    (u : C(TopologicalSimplex l, unitInterval)) : BordismFamily n m K l :=
  straightened (fun _ : Fin m ↦ σ.intervals)
    (IntervalGrid.common fun _ : Fin m ↦ σ.intervals) id σ.part σ.isBordismFamily (.const _ 1)
    (.const _ 1) (shiftWeight u) (fun _ ↦ IntervalGrid.combine_one _ _)
    (AmbientMove.disjoint_straighten _ _ _ _ fun s ↦ by
      by_cases hu : (u s : ℝ) = 0
      · exact Or.inl ⟨fun β γ ↦ ⟨(shiftWeight_eq_zero hu β).trans (shiftWeight_eq_zero hu γ).symm,
          fun _ _ ↦ ⟨rfl, rfl⟩⟩, σ.disjoint⟩
      · exact Or.inr ⟨rfl, shiftWeight_injective hu⟩)

theorem merge_reindex (σ : Fin m → BordismFamily n 1 K b.len) (f : a ⟶ b) :
    (merge σ).reindex some (fun _ ↦ OrderHom.id) f =
      merge fun β ↦ (σ β).reindex some (fun _ ↦ OrderHom.id) f :=
  eq_of_sameMember fun s ↦ (sameMember_reindex _ f s).trans (sameMember_straightened (merge σ)
    (s := s) (s' := TopologicalSimplex.map f s)
    (fun _ ↦ rfl) (IntervalGrid.SameAt.common fun _ _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ _ ↦ ⟨rfl, rfl⟩)
    (fun β _ ↦ (σ β).mem_reindex_part_iff f) rfl rfl fun _ ↦ rfl).symm

theorem moveComponent_reindex (σ : Fin m → BordismFamily n 1 K b.len) (β : Fin m)
    (u : C(TopologicalSimplex b.len, unitInterval)) (f : a ⟶ b) :
    (moveComponent σ β u).reindex some (fun _ ↦ OrderHom.id) f =
      moveComponent (fun γ ↦ (σ γ).reindex some (fun _ ↦ OrderHom.id) f) β
        (u.comp (TopologicalSimplex.map f)) :=
  eq_of_sameMember fun s ↦ (sameMember_reindex _ f s).trans
    (sameMember_straightened (moveComponent σ β u) (s := s) (s' := TopologicalSimplex.map f s)
      (fun _ ↦ rfl)
      (IntervalGrid.SameAt.combine (fun _ _ ↦ ⟨rfl, rfl⟩)
        (IntervalGrid.SameAt.common fun _ _ _ ↦ ⟨rfl, rfl⟩) rfl)
      (fun _ _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ ↦ (σ β).mem_reindex_part_iff f) rfl rfl fun _ ↦ rfl).symm

theorem toCommonGrid_reindex (σ : BordismFamily n m K b.len)
    (u : C(TopologicalSimplex b.len, unitInterval)) (f : a ⟶ b) :
    (σ.toCommonGrid u).reindex some (fun _ ↦ OrderHom.id) f =
      (σ.reindex some (fun _ ↦ OrderHom.id) f).toCommonGrid (u.comp (TopologicalSimplex.map f)) :=
  eq_of_sameMember fun s ↦ (sameMember_reindex _ f s).trans
    (sameMember_straightened (σ.toCommonGrid u) (s := s) (s' := TopologicalSimplex.map f s)
      (fun _ ↦ rfl)
      (IntervalGrid.SameAt.combine (fun _ _ ↦ ⟨rfl, rfl⟩)
        (IntervalGrid.SameAt.common fun _ _ _ ↦ ⟨rfl, rfl⟩) rfl)
      (fun _ _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ ↦ σ.mem_reindex_part_iff f) rfl rfl fun _ ↦ rfl).symm

theorem separate_reindex (σ : BordismFamily n m K b.len)
    (u : C(TopologicalSimplex b.len, unitInterval)) (f : a ⟶ b) :
    (σ.separate u).reindex some (fun _ ↦ OrderHom.id) f =
      (σ.reindex some (fun _ ↦ OrderHom.id) f).separate (u.comp (TopologicalSimplex.map f)) :=
  eq_of_sameMember fun s ↦ (sameMember_reindex _ f s).trans (sameMember_straightened (σ.separate u)
    (s := s) (s' := TopologicalSimplex.map f s)
    (fun _ ↦ rfl) (IntervalGrid.SameAt.common fun _ _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ _ ↦ ⟨rfl, rfl⟩)
    (fun _ _ ↦ σ.mem_reindex_part_iff f) rfl rfl fun _ ↦ rfl).symm

theorem moveComponent_zero (σ : Fin m → BordismFamily n 1 K l) (β : Fin m)
    (u : C(TopologicalSimplex l, unitInterval)) (hu : ∀ s, (u s : ℝ) = 0) :
    moveComponent σ β u = σ β :=
  eq_of_sameMember fun s ↦ sameMember_straightened_zero (σ β)
    (IntervalGrid.combine_eq_left _ _ (hu s)) (fun _ _ ↦ Iff.rfl) (hu s) (hu s)
    fun _ ↦ shiftWeight_eq_zero (hu s) _

theorem moveComponent_one (σ : Fin m → BordismFamily n 1 K a.len) (β : Fin m)
    (u : C(TopologicalSimplex a.len, unitInterval)) (hu : ∀ s, (u s : ℝ) = 1) :
    moveComponent σ β u = (merge σ).component β :=
  eq_of_sameMember fun s ↦ sameMember_straightened ((merge σ).component β)
    (I' := fun _ ↦ (σ β).intervals) (M' := fun _ ↦ (σ β).part 0) (u' := .const _ 1)
    (b' := .const _ 1) (w' := fun _ ↦ shiftWeight (.const _ 1) β)
    (fun γ ↦ component_part _ β γ)
    (by rw [component_intervals]; exact IntervalGrid.combine_eq_right _ _ (hu s))
    (fun _ _ _ ↦ ⟨rfl, rfl⟩) (fun γ e ↦ by rw [Subsingleton.elim γ 0])
    (Subtype.ext (hu s)) (Subtype.ext (hu s)) fun _ ↦ by simp [shiftWeight, hu s]

theorem toCommonGrid_zero (σ : BordismFamily n m K l)
    (u : C(TopologicalSimplex l, unitInterval)) (hu : ∀ s, (u s : ℝ) = 0) :
    σ.toCommonGrid u = σ :=
  eq_of_sameMember fun s ↦ sameMember_straightened_zero σ
    (IntervalGrid.combine_eq_left _ _ (hu s)) (fun _ _ ↦ Iff.rfl) (hu s) (hu s) fun _ ↦ rfl

theorem toCommonGrid_one_eq_separate_zero (σ : BordismFamily n m K l)
    (u v : C(TopologicalSimplex l, unitInterval)) (hu : ∀ s, (u s : ℝ) = 1)
    (hv : ∀ s, (v s : ℝ) = 0) : σ.toCommonGrid u = σ.separate v :=
  eq_of_sameMember fun s ↦ sameMember_straightened (σ.separate v) (fun _ ↦ rfl)
    (IntervalGrid.combine_eq_right _ _ (hu s)) (fun _ _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ ↦ Iff.rfl)
    (Subtype.ext (hu s)) (Subtype.ext (hu s)) fun β ↦ (shiftWeight_eq_zero (hv s) β).symm

theorem separate_one (σ : BordismFamily n m K a.len)
    (u : C(TopologicalSimplex a.len, unitInterval)) (hu : ∀ s, (u s : ℝ) = 1) :
    σ.separate u = merge σ.component :=
  eq_of_sameMember fun s ↦ sameMember_straightened (merge σ.component) (fun _ ↦ rfl)
    (IntervalGrid.SameAt.common fun β i t ↦ by simp only [component_intervals, and_self])
    (fun β i t ↦ by simp only [component_intervals, id, and_self])
    (fun β e ↦ by rw [component_part]) rfl rfl fun β ↦ by simp [shiftWeight, hu s]

end BordismFamily

end Canon.Bordism

namespace Canon

open Bordism

/-- The Segal maps of the bordism Gamma-space are weak equivalences: disjoint union of bordisms is
a symmetric monoidal structure. -/
theorem isWeakEquivalence_segalMap_pBord {n : ℕ} (m : ℕ) (k : (MultiSimplex n)ᵒᵖ) :
    IsWeakEquivalence ((PBord n).segalMap m k) :=
  GammaSpace.isWeakEquivalence_segalMap_of_paths (PBord n) m k
    (fun _ x ↦ BordismFamily.merge x) (fun _ x β u ↦ BordismFamily.moveComponent x β u)
    (fun _ y u ↦ BordismFamily.toCommonGrid y u) (fun _ y u ↦ BordismFamily.separate y u)
    (fun _ _ f x ↦ (BordismFamily.merge_reindex x f.unop).symm)
    (fun _ _ f x β u ↦ (BordismFamily.moveComponent_reindex x β u f.unop).symm)
    (fun _ _ f y u ↦ (BordismFamily.toCommonGrid_reindex y u f.unop).symm)
    (fun _ _ f y u ↦ (BordismFamily.separate_reindex y u f.unop).symm)
    (fun _ x β u hu ↦ BordismFamily.moveComponent_zero x β u hu)
    (fun _ x β u hu ↦ BordismFamily.moveComponent_one x β u hu)
    (fun _ y u hu ↦ BordismFamily.toCommonGrid_zero y u hu)
    (fun _ y u v hu hv ↦ BordismFamily.toCommonGrid_one_eq_separate_zero y u v hu hv)
    fun _ y u hu ↦ BordismFamily.separate_one y u hu

end Canon
