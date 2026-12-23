import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GammaSegal
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.StraightenedFields
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.IsoInvariance

/-!
# Disjoint union makes bordisms with fields symmetric monoidal

The paths which give homotopy inverses to the Segal maps of bordisms carry fields of any kind along
by the derivatives of the moves. Tangential structures are one kind of field.

## Main results

* `Canon.isWeakEquivalence_segalMap_fieldStructure`: the Segal maps of bordisms with fields are
  weak equivalences.
-/

open CategoryTheory Opposite Set

namespace Canon.Bordism.FieldFamily

variable {n m : ℕ} {K : Fin n → ℕ} {a b : SimplexCategory} {D : FieldType n}

/-- The component of a labelled family with fields with one label. -/
noncomputable abbrev component (σ : StructuredFamily (fieldStructure D) m K a) (β : Fin m) :
    StructuredFamily (fieldStructure D) 1 K a :=
  σ.reindex (SegalGamma.proj m β).toFun (fun _ ↦ OrderHom.id) (𝟙 a)

/-- The values of a component are those of the family. -/
theorem value_component (σ : StructuredFamily (fieldStructure D) m K a) (β : Fin m)
    {p : Point n a.len} (hp : p ∈ (component σ β).family.total) (hp' : p ∈ σ.family.total) :
    ((component σ β).str : TangentField D (component σ β).family.total).value ⟨p, hp⟩ =
      (σ.str : TangentField D σ.family.total).value ⟨p, hp'⟩ :=
  congrArg (σ.str : TangentField D σ.family.total).value (Subtype.ext
    (show ((p.1, TopologicalSimplex.map (𝟙 a) p.2) : Point n a.len) = p by simp))

/-- The fields of the parts of a pulled back family are pulled back. -/
theorem partField_reindex (σ : StructuredFamily (fieldStructure D) m K b) (f : a ⟶ b)
    (β : Fin m) {e : Ambient n} {s : TopologicalSimplex a.len}
    (he : (e, s) ∈ (σ.reindex some (fun _ ↦ OrderHom.id) f).family.part β)
    (he' : (e, TopologicalSimplex.map f s) ∈ σ.family.part β) :
    (partField (σ.reindex some (fun _ ↦ OrderHom.id) f) β).value ⟨(e, s), he⟩ =
      (partField σ β).value ⟨_, he'⟩ := by
  rw [value_partField, value_partField]
  rfl

/-- A tuple of families with fields on one grid with pairwise different first coordinates. -/
noncomputable def merge (σ : Fin m → StructuredFamily (fieldStructure D) 1 K a) :
    StructuredFamily (fieldStructure D) m K a :=
  straightened (fun β ↦ (σ β).family.intervals) _ id (fun β ↦ (σ β).family.part 0)
    (fun β ↦ (σ β).family.isBordismFamily 0) (.const _ 1) (.const _ 1)
    (shiftWeight (.const _ 1)) (fun _ ↦ IntervalGrid.combine_one _ _)
    (BordismFamily.merge fun β ↦ (σ β).family).disjoint fun β ↦ partField (σ β) 0

/-- The path from one of a tuple of families with fields to its component of the merged family. -/
noncomputable def moveComponent (σ : Fin m → StructuredFamily (fieldStructure D) 1 K a)
    (β : Fin m) (u : C(TopologicalSimplex a.len, unitInterval)) :
    StructuredFamily (fieldStructure D) 1 K a :=
  straightened (fun γ ↦ (σ γ).family.intervals) _ (fun _ ↦ β) (fun γ ↦ (σ β).family.part γ)
    (fun γ ↦ (σ β).family.isBordismFamily γ) u u (fun _ ↦ shiftWeight u β)
    (fun _ ↦ rfl) Subsingleton.pairwise fun γ ↦ partField (σ β) γ

/-- The path from a labelled family with fields to one on the common grid, every coordinate
shifted. -/
noncomputable def toCommonGrid (σ : StructuredFamily (fieldStructure D) m K a)
    (u : C(TopologicalSimplex a.len, unitInterval)) :
    StructuredFamily (fieldStructure D) m K a :=
  straightened (fun _ : Fin m ↦ σ.family.intervals)
    (σ.family.intervals.combine (IntervalGrid.common fun _ : Fin m ↦ σ.family.intervals) u) id
    σ.family.part σ.family.isBordismFamily u u (fun _ ↦ .const _ 0) (fun _ ↦ rfl)
    (σ.family.toCommonGrid u).disjoint (partField σ)

/-- The path separating the parts by their first coordinates. -/
noncomputable def separate (σ : StructuredFamily (fieldStructure D) m K a)
    (u : C(TopologicalSimplex a.len, unitInterval)) :
    StructuredFamily (fieldStructure D) m K a :=
  straightened (fun _ : Fin m ↦ σ.family.intervals) _ id σ.family.part σ.family.isBordismFamily
    (.const _ 1) (.const _ 1) (shiftWeight u) (fun _ ↦ IntervalGrid.combine_one _ _)
    (σ.family.separate u).disjoint (partField σ)

/-- Merging is natural in the simplex. -/
theorem merge_reindex (σ : Fin m → StructuredFamily (fieldStructure D) 1 K b) (f : a ⟶ b) :
    (merge σ).reindex some (fun _ ↦ OrderHom.id) f =
      merge fun β ↦ (σ β).reindex some (fun _ ↦ OrderHom.id) f :=
  StructuredFamily.eq_of_sameFieldMember fun s ↦
    (StructuredFamily.sameFieldMember_reindex _ f s).trans (sameMember_straightened (merge σ)
    (s := s) (s' := TopologicalSimplex.map f s) (fun _ ↦ rfl)
    (fun β p hp h ↦ value_straightened _ _ _ _ _ _ _ _ _ _ _ β p hp h)
    (IntervalGrid.SameAt.common fun _ _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ _ ↦ ⟨rfl, rfl⟩)
    (fun β _ ↦ (σ β).family.mem_reindex_part_iff f)
    (fun β _ he he' ↦ partField_reindex (σ β) f 0 he he') rfl rfl fun _ ↦ rfl).symm

/-- Moving a component is natural in the simplex. -/
theorem moveComponent_reindex (σ : Fin m → StructuredFamily (fieldStructure D) 1 K b)
    (β : Fin m) (u : C(TopologicalSimplex b.len, unitInterval)) (f : a ⟶ b) :
    (moveComponent σ β u).reindex some (fun _ ↦ OrderHom.id) f =
      moveComponent (fun γ ↦ (σ γ).reindex some (fun _ ↦ OrderHom.id) f) β
        (u.comp (TopologicalSimplex.map f)) :=
  StructuredFamily.eq_of_sameFieldMember fun s ↦
    (StructuredFamily.sameFieldMember_reindex _ f s).trans
    (sameMember_straightened (moveComponent σ β u) (s := s) (s' := TopologicalSimplex.map f s)
      (fun _ ↦ rfl) (fun γ p hp h ↦ value_straightened _ _ _ _ _ _ _ _ _ _ _ γ p hp h)
      (IntervalGrid.SameAt.combine (fun _ _ ↦ ⟨rfl, rfl⟩)
        (IntervalGrid.SameAt.common fun _ _ _ ↦ ⟨rfl, rfl⟩) rfl)
      (fun _ _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ ↦ (σ β).family.mem_reindex_part_iff f)
      (fun γ _ he he' ↦ partField_reindex (σ β) f γ he he') rfl rfl fun _ ↦ rfl).symm

/-- The path to the common grid is natural in the simplex. -/
theorem toCommonGrid_reindex (σ : StructuredFamily (fieldStructure D) m K b)
    (u : C(TopologicalSimplex b.len, unitInterval)) (f : a ⟶ b) :
    (toCommonGrid σ u).reindex some (fun _ ↦ OrderHom.id) f =
      toCommonGrid (σ.reindex some (fun _ ↦ OrderHom.id) f) (u.comp (TopologicalSimplex.map f)) :=
  StructuredFamily.eq_of_sameFieldMember fun s ↦
    (StructuredFamily.sameFieldMember_reindex _ f s).trans
    (sameMember_straightened (toCommonGrid σ u) (s := s) (s' := TopologicalSimplex.map f s)
      (fun _ ↦ rfl) (fun γ p hp h ↦ value_straightened _ _ _ _ _ _ _ _ _ _ _ γ p hp h)
      (IntervalGrid.SameAt.combine (fun _ _ ↦ ⟨rfl, rfl⟩)
        (IntervalGrid.SameAt.common fun _ _ _ ↦ ⟨rfl, rfl⟩) rfl)
      (fun _ _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ ↦ σ.family.mem_reindex_part_iff f)
      (fun γ _ he he' ↦ partField_reindex σ f γ he he') rfl rfl fun _ ↦ rfl).symm

/-- Separating is natural in the simplex. -/
theorem separate_reindex (σ : StructuredFamily (fieldStructure D) m K b)
    (u : C(TopologicalSimplex b.len, unitInterval)) (f : a ⟶ b) :
    (separate σ u).reindex some (fun _ ↦ OrderHom.id) f =
      separate (σ.reindex some (fun _ ↦ OrderHom.id) f) (u.comp (TopologicalSimplex.map f)) :=
  StructuredFamily.eq_of_sameFieldMember fun s ↦
    (StructuredFamily.sameFieldMember_reindex _ f s).trans (sameMember_straightened (separate σ u)
    (s := s) (s' := TopologicalSimplex.map f s) (fun _ ↦ rfl)
    (fun γ p hp h ↦ value_straightened _ _ _ _ _ _ _ _ _ _ _ γ p hp h)
    (IntervalGrid.SameAt.common fun _ _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ _ ↦ ⟨rfl, rfl⟩)
    (fun _ _ ↦ σ.family.mem_reindex_part_iff f)
    (fun γ _ he he' ↦ partField_reindex σ f γ he he') rfl rfl fun _ ↦ rfl).symm

/-- The moving path starts at the given family. -/
theorem moveComponent_zero (σ : Fin m → StructuredFamily (fieldStructure D) 1 K a) (β : Fin m)
    (u : C(TopologicalSimplex a.len, unitInterval)) (hu : ∀ s, (u s : ℝ) = 0) :
    moveComponent σ β u = σ β :=
  StructuredFamily.eq_of_sameFieldMember fun s ↦ sameMember_straightened_zero (σ β)
    (IntervalGrid.combine_eq_left _ _ (hu s)) (fun _ _ ↦ Iff.rfl) (fun _ _ _ _ ↦ rfl)
    (hu s) (hu s) fun _ ↦ shiftWeight_eq_zero (hu s) _

/-- The moving path ends at the component of the merged family. -/
theorem moveComponent_one (σ : Fin m → StructuredFamily (fieldStructure D) 1 K a) (β : Fin m)
    (u : C(TopologicalSimplex a.len, unitInterval)) (hu : ∀ s, (u s : ℝ) = 1) :
    moveComponent σ β u = component (merge σ) β :=
  StructuredFamily.eq_of_sameFieldMember fun s ↦ sameMember_straightened (component (merge σ) β)
    (I' := fun _ ↦ (σ β).family.intervals) (M' := fun _ ↦ (σ β).family.part 0)
    (φ' := fun _ ↦ partField (σ β) 0) (u' := .const _ 1) (b' := .const _ 1)
    (w' := fun _ ↦ shiftWeight (.const _ 1) β)
    (fun γ ↦ BordismFamily.component_part _ β γ)
    (fun _ p hp h ↦ (value_component _ _ h (BordismFamily.mem_total_of_mem_part _ (β := β)
      (⟨p, hp, rfl⟩ : _ ∈ (merge σ).family.part β))).trans
        (value_straightened _ _ _ _ _ _ _ _ _ _ _ β p hp _))
    (by
      show IntervalGrid.SameAt _ s ((merge σ).family.component β).intervals s
      rw [BordismFamily.component_intervals]
      exact IntervalGrid.combine_eq_right _ _ (hu s))
    (fun _ _ _ ↦ ⟨rfl, rfl⟩) (fun γ e ↦ by rw [Subsingleton.elim γ 0])
    (fun γ e he he' ↦ by cases Subsingleton.elim γ 0; rfl)
    (Subtype.ext (hu s)) (Subtype.ext (hu s)) fun _ ↦ by simp [shiftWeight, hu s]

/-- The path to the common grid starts at the family. -/
theorem toCommonGrid_zero (σ : StructuredFamily (fieldStructure D) m K a)
    (u : C(TopologicalSimplex a.len, unitInterval)) (hu : ∀ s, (u s : ℝ) = 0) :
    toCommonGrid σ u = σ :=
  StructuredFamily.eq_of_sameFieldMember fun s ↦ sameMember_straightened_zero σ
    (IntervalGrid.combine_eq_left _ _ (hu s)) (fun _ _ ↦ Iff.rfl) (fun _ _ _ _ ↦ rfl)
    (hu s) (hu s) fun _ ↦ rfl

/-- Separating starts where the path to the common grid ends. -/
theorem toCommonGrid_one_eq_separate_zero (σ : StructuredFamily (fieldStructure D) m K a)
    (u v : C(TopologicalSimplex a.len, unitInterval)) (hu : ∀ s, (u s : ℝ) = 1)
    (hv : ∀ s, (v s : ℝ) = 0) : toCommonGrid σ u = separate σ v :=
  StructuredFamily.eq_of_sameFieldMember fun s ↦
    sameMember_straightened (separate σ v) (fun _ ↦ rfl)
    (fun γ p hp h ↦ value_straightened _ _ _ _ _ _ _ _ _ _ _ γ p hp h)
    (IntervalGrid.combine_eq_right _ _ (hu s)) (fun _ _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ ↦ Iff.rfl)
    (fun _ _ _ _ ↦ rfl) (Subtype.ext (hu s)) (Subtype.ext (hu s))
    fun β ↦ (shiftWeight_eq_zero (hv s) β).symm

/-- Separating ends at the merged components. -/
theorem separate_one (σ : StructuredFamily (fieldStructure D) m K a)
    (u : C(TopologicalSimplex a.len, unitInterval)) (hu : ∀ s, (u s : ℝ) = 1) :
    separate σ u = merge (component σ) :=
  StructuredFamily.eq_of_sameFieldMember fun s ↦
    sameMember_straightened (merge (component σ)) (fun _ ↦ rfl)
    (fun γ p hp h ↦ value_straightened _ _ _ _ _ _ _ _ _ _ _ γ p hp h)
    (IntervalGrid.SameAt.common fun β i t ↦ by
      show _ = ((σ.family.component β).intervals i).lo t s ∧
        _ = ((σ.family.component β).intervals i).hi t s
      simp only [BordismFamily.component_intervals, and_self])
    (fun β i t ↦ by
      show _ = ((σ.family.component β).intervals i).lo t s ∧
        _ = ((σ.family.component β).intervals i).hi t s
      simp only [BordismFamily.component_intervals, and_self])
    (fun β e ↦ by
      show _ ↔ _ ∈ (σ.family.component β).part 0
      rw [BordismFamily.component_part])
    (fun β e he he' ↦ by
      rw [value_partField, value_partField]
      exact (value_component σ β _ _).symm)
    rfl rfl fun β ↦ by simp [shiftWeight, hu s]

end Canon.Bordism.FieldFamily

namespace Canon

open Bordism

/-- The Segal maps of bordisms with fields are weak equivalences: disjoint union is a symmetric
monoidal structure. -/
theorem isWeakEquivalence_segalMap_fieldStructure {n : ℕ} (D : FieldType n) (m : ℕ)
    (k : (MultiSimplex n)ᵒᵖ) :
    IsWeakEquivalence ((StructuredFamily.gammaSpace (fieldStructure D)).segalMap m k) :=
  GammaSpace.isWeakEquivalence_segalMap_of_paths _ m k
    (fun _ x ↦ FieldFamily.merge x) (fun _ x β u ↦ FieldFamily.moveComponent x β u)
    (fun _ y u ↦ FieldFamily.toCommonGrid y u) (fun _ y u ↦ FieldFamily.separate y u)
    (fun _ _ f x ↦ (FieldFamily.merge_reindex x f.unop).symm)
    (fun _ _ f x β u ↦ (FieldFamily.moveComponent_reindex x β u f.unop).symm)
    (fun _ _ f y u ↦ (FieldFamily.toCommonGrid_reindex y u f.unop).symm)
    (fun _ _ f y u ↦ (FieldFamily.separate_reindex y u f.unop).symm)
    (fun _ x β u hu ↦ FieldFamily.moveComponent_zero x β u hu)
    (fun _ x β u hu ↦ FieldFamily.moveComponent_one x β u hu)
    (fun _ y u hu ↦ FieldFamily.toCommonGrid_zero y u hu)
    (fun _ y u v hu hv ↦ FieldFamily.toCommonGrid_one_eq_separate_zero y u v hu hv)
    fun _ y u hu ↦ FieldFamily.separate_one y u hu

end Canon
