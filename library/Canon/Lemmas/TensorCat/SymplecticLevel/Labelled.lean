/-
Braided categorifications labelled by the symplectic label set at equal rank and level.
-/
import Canon.KazhdanWenzl.BraidedCategorification
import Canon.Lemmas.BoxRule.YoungDiagram
import Canon.Lemmas.Grothendieck.SimpleClasses
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.ModelFamilies
import Canon.Lemmas.KazhdanWenzl.BCD.BoxLevel
import Canon.Lemmas.KazhdanWenzl.BCD.Symmetry.BoxParity
import Canon.Lemmas.TensorCat.GradingSimple
import Canon.Lemmas.TensorCat.SubcategoryGrading

/-!
# Categories labelled by `symplecticLabels N N`

* `TensorCat.SymplecticLevel.finite_labels`: the label sets are finite;
* `TensorCat.SymplecticLevel.isFusion_of_labelling`: such a categorification is fusion;
* `TensorCat.SymplecticLevel.exists_model`: one exists;
* `TensorCat.SymplecticLevel.component_of_retract_lpow`: retracts of tensor powers of the
  one-box object are homogeneous.
-/

open CategoryTheory MonoidalCategory CategoryTheory.Limits KazhdanWenzl TubaWenzl

namespace TensorCat.SymplecticLevel

universe w v u

/-- The symplectic label sets are connected below. -/
theorem isConnectedBelow_symplecticLabels (N M : ℕ) :
    IsConnectedBelow (symplecticLabels N M) :=
  IsConnectedBelow.of_le fun μ hμ ν hν => by
    obtain ⟨h₁, h₂⟩ := hμ
    refine ⟨le_trans ?_ h₁, le_trans ?_ h₂⟩
    · exact colLen_mono hν 0
    · exact rowLen_mono hν 0

/-- The symplectic label sets are finite. -/
theorem finite_labels (N M : ℕ) : (symplecticLabels N M).Finite :=
  (YoungDiagram.finite_setOf_cells_subset (Finset.range N ×ˢ Finset.range M)).subset
    fun _ h => YoungDiagram.cells_subset_of_colLen_le_of_rowLen_le h.1 h.2

/-- Transposition exchanges rank and level in the symplectic label sets. -/
theorem transpose_mem_labels_iff (N M : ℕ) (μ : YoungDiagram) :
    μ.transpose ∈ symplecticLabels N M ↔ μ ∈ symplecticLabels M N := by
  change μ.transpose.colLen 0 ≤ N ∧ μ.transpose.rowLen 0 ≤ M ↔ μ.colLen 0 ≤ M ∧ μ.rowLen 0 ≤ N
  rw [YoungDiagram.colLen_transpose, YoungDiagram.rowLen_transpose, and_comm]

/-- All diagrams of three boxes lie in the symplectic label sets with bounds at least three. -/
theorem three_mem_symplecticLabels {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M) {μ : YoungDiagram}
    (hμ : μ.card = 3) : μ ∈ symplecticLabels N M := by
  refine ⟨le_trans ?_ hN, le_trans ?_ hM⟩ <;> rw [← hμ]
  · rw [YoungDiagram.colLen_eq_card]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  · rw [YoungDiagram.rowLen_eq_card]
    exact Finset.card_le_card (Finset.filter_subset _ _)

variable {A : Type w} [Ring A] {B : Set A}

/-- A categorification labelled by a symplectic label set is a fusion category. -/
theorem isFusion_of_labelling {N M : ℕ} (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B)
    {X : YoungDiagram → 𝒞.C} (hX : IsBoxRuleLabelling (symplecticLabels N M) X) :
    IsFusion ℂ 𝒞.C := by
  have h : GrothendieckRing.simpleClasses 𝒞.C ⊆
      (fun μ => GrothendieckRing.mk (X μ)) '' symplecticLabels N M := by
    rintro _ ⟨Z, hZ, rfl⟩
    obtain ⟨μ, ⟨hμ, ⟨e⟩⟩, -⟩ := hX.2.2.2.2.1 Z hZ
    exact ⟨μ, hμ, GrothendieckRing.mk_eq_of_iso e.symm⟩
  have := 𝒞.isTensor
  have := 𝒞.isSemisimple
  exact { isMultifusion_of_finite_simpleClasses ℂ 𝒞.C (((finite_labels N M).image _).subset h) with
    unit_end := 𝒞.isTensor.unit_end }

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- A tensor power of an odd object has the degree of the exponent. -/
theorem component_lpow (γ : Grading (Multiplicative (ZMod 2)) C) {X : C}
    (hX : γ.component (Multiplicative.ofAdd 1) X) (n : ℕ) :
    γ.component (Multiplicative.ofAdd (n : ZMod 2)) (lpow X n) := by
  induction n with
  | zero => simpa using γ.unit_mem
  | succ n ih =>
    rw [lpow_succ, Nat.cast_succ, ofAdd_add]
    exact γ.tensor_mem ih hX

/-- A retract of a tensor power of an odd object has the degree of the exponent. -/
theorem component_of_retract_lpow (γ : Grading (Multiplicative (ZMod 2)) C) {X Z : C}
    (hX : γ.component (Multiplicative.ofAdd 1) X) {n : ℕ} (r : Retract Z (lpow X n)) :
    γ.component (Multiplicative.ofAdd (n : ZMod 2)) Z :=
  γ.of_retract r.i r.r r.retract (component_lpow γ hX n)

omit [Preadditive C] in
/-- A monoidal functor takes tensor powers to tensor powers. -/
theorem nonempty_obj_lpow_iso {D : Type*} [Category D] [MonoidalCategory D] (F : C ⥤ D)
    [F.Monoidal] {X : C} {X' : D} (e : F.obj X ≅ X') (n : ℕ) :
    Nonempty (F.obj (lpow X n) ≅ lpow X' n) := by
  induction n with
  | zero => exact ⟨(Functor.Monoidal.εIso F).symm⟩
  | succ n ih =>
    rw [lpow_succ, lpow_succ]
    exact ⟨(Functor.Monoidal.μIso F _ _).symm ≪≫ (ih.some ⊗ᵢ e)⟩

/-- The symplectic label set at rank and level `N` has a labelled categorification. -/
theorem exists_model {N : ℕ} (hN : 3 ≤ N) :
    ∃ (A : Type w) (_ : Ring A) (B : Set A) (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B)
      (X : YoungDiagram → 𝒞.C), IsBoxRuleLabelling (symplecticLabels N N) X := by
  obtain ⟨A, _, B, 𝒞, X, q, r, γ, hX, -, -⟩ :=
    exists_fusion_model.{w, v, u} (o := false) (N := N) (M := N)
      (fun μ hμ => by rw [labelSet_false_false]; exact three_mem_symplecticLabels hN hN hμ)
      (fun h => absurd h (by simp))
  exact ⟨A, inferInstance, B, 𝒞, X, labelSet_false_false N N ▸ hX⟩

end TensorCat.SymplecticLevel
