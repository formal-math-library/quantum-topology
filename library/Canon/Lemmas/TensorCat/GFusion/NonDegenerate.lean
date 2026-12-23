import Canon.Lemmas.TensorCat.GCentre.Setup
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.TensorCat.AdditiveSpherical

/-!
# Non-degeneracy of a spherical fusion graded category

* `TensorCat.Grading.IsGFusion.scalarDim_ne_zero`: an object with scalar endomorphisms and
  non-zero identity has non-zero dimension.
* `TensorCat.Grading.IsGFusion.isNonDegenerate`: the trace pairings are non-degenerate, because
  every object is covered by simple objects of non-zero dimension and every morphism is regular.
-/

open CategoryTheory MonoidalCategory

universe w w' v u

noncomputable section

namespace TensorCat.Grading.IsGFusion

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C] {γ : Grading G C}
  (hγ : γ.IsGFusion k)

include hγ

/-- An object with scalar endomorphisms and non-zero identity has non-zero dimension. -/
theorem scalarDim_ne_zero {X : C} (hX : 𝟙 X ≠ 0) (hend : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) :
    PivotalCategoryB.scalarDim k X ≠ 0 := fun h0 => by
  let _ := PivotalCategoryB.leftDualPairing X
  refine hγ.rightTrace_id_ne_zero X (Xᘁ : C) hX hend ?_
  rw [PivotalCategoryB.rightTrace_leftDualPairing_id_of_isSpherical k hγ.unit_end, h0, zero_smul]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C] in
/-- A non-zero morphism out of a chosen simple object can be followed back to the identity. -/
theorem exists_comp_eq_id {S Y : C} (hS : hγ.IsChosenSimple S) {f : S ⟶ Y} (hf : f ≠ 0) :
    ∃ g : Y ⟶ S, f ≫ g = 𝟙 S := by
  obtain ⟨g, hg⟩ := hγ.exists_regular f
  obtain ⟨d, i, rfl⟩ := hS
  obtain ⟨c, hc⟩ := hγ.end_eq_smul d i (f ≫ g)
  refine ⟨g, ?_⟩
  rw [← Category.assoc, hc, Linear.smul_comp, Category.id_comp] at hg
  have h1 : c = 1 := smul_left_injective k hf (hg.trans (one_smul k f).symm)
  rw [hc, h1, one_smul]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C] in
/-- A non-zero morphism into a chosen simple object can be preceded by a section. -/
theorem exists_comp_eq_id' {S Y : C} (hS : hγ.IsChosenSimple S) {f : Y ⟶ S} (hf : f ≠ 0) :
    ∃ g : S ⟶ Y, g ≫ f = 𝟙 S := by
  obtain ⟨g, hg⟩ := hγ.exists_regular f
  obtain ⟨d, i, rfl⟩ := hS
  obtain ⟨c, hc⟩ := hγ.end_eq_smul d i (g ≫ f)
  refine ⟨g, ?_⟩
  rw [hc, Linear.comp_smul, Category.comp_id] at hg
  have h1 : c = 1 := smul_left_injective k hf (hg.trans (one_smul k f).symm)
  rw [hc, h1, one_smul]

/-- The trace pairings of a spherical fusion graded category are non-degenerate. -/
theorem isNonDegenerate : IsNonDegenerate C := by
  have hdim : ∀ S : C, hγ.IsChosenSimple S → PivotalCategoryB.leftTrace (𝟙 S) ≠ 0 := by
    rintro _ ⟨d, i, rfl⟩ h
    refine hγ.scalarDim_ne_zero (hγ.simples_id_ne_zero d i) (hγ.end_eq_smul d i) ?_
    exact (TensorCat.endScalar_eq_zero_iff hγ.unit_end _).2 h
  intro X Y
  refine ⟨fun f hf => ?_, fun g hg => ?_⟩
  · by_contra h0
    obtain ⟨n, S, ι, π, hS, hsum⟩ := hγ.exists_cover X
    obtain ⟨a, ha⟩ : ∃ a, ι a ≫ f ≠ 0 := by
      by_contra hall
      refine h0 ?_
      rw [← Category.id_comp f, ← hsum, Preadditive.sum_comp]
      exact Finset.sum_eq_zero fun a _ => by
        rw [Category.assoc, not_ne_iff.1 (not_exists.1 hall a), Limits.comp_zero]
    obtain ⟨r, hr⟩ := hγ.exists_comp_eq_id (hS a) ha
    refine hdim _ (hS a) ?_
    rw [← hr, ← hf (r ≫ ι a), ← Category.assoc f r (ι a),
      PivotalCategoryB.leftTrace_comp_comm (f ≫ r) (ι a), Category.assoc]
  · by_contra h0
    obtain ⟨n, S, ι, π, hS, hsum⟩ := hγ.exists_cover X
    obtain ⟨a, ha⟩ : ∃ a, g ≫ π a ≠ 0 := by
      by_contra hall
      refine h0 ?_
      rw [← Category.comp_id g, ← hsum, Preadditive.comp_sum]
      exact Finset.sum_eq_zero fun a _ => by
        rw [← Category.assoc, not_ne_iff.1 (not_exists.1 hall a), Limits.zero_comp]
    obtain ⟨r, hr⟩ := hγ.exists_comp_eq_id' (hS a) ha
    refine hdim _ (hS a) ?_
    rw [← hr, ← hg (π a ≫ r), Category.assoc, PivotalCategoryB.leftTrace_comp_comm (π a) (r ≫ g),
      Category.assoc]

end TensorCat.Grading.IsGFusion
