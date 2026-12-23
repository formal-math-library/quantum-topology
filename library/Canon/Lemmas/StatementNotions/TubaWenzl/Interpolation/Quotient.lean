/-
The category of interpolation data at the point without data.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.MatrixModel.Charge
import Canon.Lemmas.StatementNotions.TubaWenzl.Interpolation.Category
import Canon.Lemmas.StatementNotions.TubaWenzl.Interpolation.Value
import Canon.TensorCat.QuotientBraided

/-!
# The quotient at the point without data

The charged sums of an endomorphism at the points with braiding data are the values of a function
of the point, so they have a value at the last point. The morphisms whose composites have the value
zero there form a tensor ideal.

* `StatementNotions.Interpolation.value`: the charged sum at the last point.
* `StatementNotions.Interpolation.negligible`: the ideal.
* `StatementNotions.Interpolation.Model`: the quotient. Composition in it pairs opposite morphism
  spaces without kernel (`exists_comp_ne_zero`, `exists_comp_ne_zero'`), the endomorphisms of the
  unit object are the scalars (`bijective_algebraMap_unit`), and the functions of the point act by
  their value at the last point (`map_eq_smul`).
-/

namespace StatementNotions

open KazhdanWenzl TubaWenzl WordArray CategoryTheory MonoidalCategory

namespace Interpolation

attribute [local instance] fintype decidableEq

variable {D : Interpolation}

/-- The cups are drawn. -/
theorem gen_cup : D.Gen 0 2 fun i => (D.datum i).C := by
  simpa only [padR_zero (D.datum _).C_mem] using Gen.cup (D := D) 0

/-- The caps are drawn. -/
theorem gen_cap : D.Gen 2 0 fun i => (D.datum i).D := by
  simpa only [padR_zero (D.datum _).D_mem] using Gen.cap (D := D) 0

/-- Morphisms with further strands on the right. -/
theorem padR_mem_hom {m n : ℕ} {F : D.Arrays} (hF : F ∈ D.hom m n) (b : ℕ) :
    (fun i => padR m n (F i) b) ∈ D.hom (m + b) (n + b) :=
  kron_mem_hom hF (Gen.one b).mem_hom

/-- The closures of the last strand are a morphism. -/
theorem close_mem_hom {m n : ℕ} {F : D.Arrays} (hF : F ∈ D.hom (m + 1) (n + 1)) :
    (fun i => (D.datum i).close m n (F i)) ∈ D.hom m n := by
  have h := comp_mem_hom (gen_cup.padL m).mem_hom
    (comp_mem_hom (padR_mem_hom hF 1) (gen_cap.padL n).mem_hom)
  simp only [BraidDatum.close_apply]
  exact h

/-- **Charged sums are functions.** The charged sums of an endomorphism at the points with data are
the values of a function of the point. -/
theorem exists_charged : ∀ {n : ℕ} {F : D.Arrays}, F ∈ D.hom n n →
    ∃ f ∈ D.functions, ∀ i, f (some i) = (D.datum i).charged n (F i)
  | 0, F, hF => by
    obtain ⟨f, hf, h⟩ := D.exists_eq_smul_one hF
    exact ⟨f, hf, fun i => by
      rw [h, map_smul, BraidDatum.charged_one, pow_zero, smul_eq_mul, mul_one]⟩
  | n + 1, F, hF => by
    obtain ⟨f, hf, h⟩ := exists_charged (close_mem_hom hF)
    exact ⟨f, hf, fun i => by rw [h, BraidDatum.charged_close]⟩

/-- Functions with the same values at the points with data have the same value at the last
point. -/
theorem eq_none {f g : Option D.I → ℂ} (hf : f ∈ D.functions) (hg : g ∈ D.functions)
    (h : ∀ i, f (some i) = g (some i)) : f none = g none :=
  sub_eq_zero.1 (D.eq_zero (f - g) (sub_mem hf hg) fun i => sub_eq_zero.2 (h i))

/-- The charged sum of an endomorphism at the last point. -/
noncomputable def value (X : D.Cat) : (X ⟶ X) →ₗ[ℂ] ℂ where
  toFun f := (exists_charged f.2).choose none
  map_add' f g := eq_none (exists_charged (f + g).2).choose_spec.1
    (add_mem (exists_charged f.2).choose_spec.1 (exists_charged g.2).choose_spec.1) fun i => by
      rw [(exists_charged (f + g).2).choose_spec.2, Pi.add_apply,
        (exists_charged f.2).choose_spec.2, (exists_charged g.2).choose_spec.2, ← map_add]
      rfl
  map_smul' c f := eq_none (exists_charged (c • f).2).choose_spec.1
    (Subalgebra.smul_mem _ (exists_charged f.2).choose_spec.1 c) fun i => by
      rw [(exists_charged (c • f).2).choose_spec.2, Pi.smul_apply,
        (exists_charged f.2).choose_spec.2, ← map_smul]
      rfl

/-- The charged sum at the last point is the value there of the function that gives the charged
sums at the other points. -/
theorem value_eq {X : D.Cat} {f : X ⟶ X} {g : Option D.I → ℂ} (hg : g ∈ D.functions)
    (h : ∀ i, g (some i) = (D.datum i).charged X.as (f.1 i)) : value X f = g none :=
  eq_none (exists_charged f.2).choose_spec.1 hg fun i =>
    ((exists_charged f.2).choose_spec.2 i).trans (h i).symm

/-- Endomorphisms with the same charged sums at the points with data have the same charged sum at
the last point. -/
theorem value_congr {X Y : D.Cat} {f : X ⟶ X} {g : Y ⟶ Y}
    (h : ∀ i, (D.datum i).charged X.as (f.1 i) = (D.datum i).charged Y.as (g.1 i)) :
    value X f = value Y g := by
  obtain ⟨c, hc, e⟩ := exists_charged g.2
  exact (value_eq hc fun i => (e i).trans (h i).symm).trans (value_eq hc e).symm

/-- The charged sum at the last point is cyclic. -/
theorem value_comp_comm {X Y : D.Cat} (f : X ⟶ Y) (g : Y ⟶ X) :
    value X (f ≫ g) = value Y (g ≫ f) :=
  value_congr fun i => (D.datum i).charged_comp_comm (mem_system f.2 i) (g.1 i)

/-- The charged sum of the identity at the last point is a power of the loop value. -/
theorem value_id (X : D.Cat) : value X (𝟙 X) = (D.par none).d ^ X.as :=
  value_eq (pow_mem D.d_mem X.as) fun i => ((D.datum i).charged_one X.as).symm

/-- A morphism with further strands on the right composed with an opposite morphism has the
charged sums of the morphism composed with another opposite morphism. -/
theorem exists_charged_padR_comp {m n : ℕ} {F : D.Arrays} (hF : F ∈ D.hom m n) :
    ∀ (r : ℕ) {G : D.Arrays}, G ∈ D.hom (n + r) (m + r) → ∃ G' ∈ D.hom n m, ∀ i,
      (D.datum i).charged (m + r) (comp (n + r) (padR m n (F i) r) (G i)) =
        (D.datum i).charged m (comp n (F i) (G' i))
  | 0, G, hG => ⟨G, hG, fun i => by
      rw [padR_zero ((D.datum i).system.hom_le _ _ (mem_system hF i))]
      rfl⟩
  | r + 1, G, hG => by
    obtain ⟨G', hG', h⟩ := exists_charged_padR_comp hF r (close_mem_hom hG)
    refine ⟨G', hG', fun i => ?_⟩
    rw [← h, ← padR_padR m n (F i) r 1, ← Nat.add_assoc m r 1, ← Nat.add_assoc n r 1,
      ← (D.datum i).charged_close, (D.datum i).close_comp_left
        (padR_mem ((D.datum i).system.hom_le _ _ (mem_system hF i)) r)]

/-- The morphisms whose composites with the opposite morphisms have the charged sum zero at the
last point. -/
noncomputable def negligibleHom (X Y : D.Cat) : Submodule ℂ (X ⟶ Y) where
  carrier := {f | ∀ g : Y ⟶ X, value X (f ≫ g) = 0}
  zero_mem' g := by simp
  add_mem' {f f'} hf hf' g := by rw [Preadditive.add_comp, map_add, hf g, hf' g, add_zero]
  smul_mem' c f hf g := by rw [Linear.smul_comp, map_smul, hf g, smul_zero]

/-- A negligible morphism composed with any morphism before it is negligible. -/
theorem negligible_comp_left {X Y Z : D.Cat} {f : X ⟶ Y} (hf : f ∈ negligibleHom X Y)
    (h : Z ⟶ X) : h ≫ f ∈ negligibleHom Z Y := fun g => by
  rw [Category.assoc, value_comp_comm, Category.assoc]
  exact hf (g ≫ h)

/-- A negligible morphism composed with any morphism after it is negligible. -/
theorem negligible_comp_right {X Y Z : D.Cat} {f : X ⟶ Y} (hf : f ∈ negligibleHom X Y)
    (h : Y ⟶ Z) : f ≫ h ∈ negligibleHom X Z := fun g => by
  rw [Category.assoc]
  exact hf (h ≫ g)

/-- A negligible morphism tensored with an identity on the right is negligible. -/
theorem negligible_whiskerRight {X Y : D.Cat} {f : X ⟶ Y} (hf : f ∈ negligibleHom X Y)
    (Z : D.Cat) : f ▷ Z ∈ negligibleHom (X ⊗ Z) (Y ⊗ Z) := fun g => by
  obtain ⟨G, hG, h⟩ := exists_charged_padR_comp f.2 Z.as g.2
  exact (value_congr (f := f ▷ Z ≫ g) (g := f ≫ homMk G hG) h).trans (hf _)

/-- A negligible morphism tensored with an identity on the left is negligible. -/
theorem negligible_whiskerLeft (Z : D.Cat) {X Y : D.Cat} {f : X ⟶ Y}
    (hf : f ∈ negligibleHom X Y) : Z ◁ f ∈ negligibleHom (Z ⊗ X) (Z ⊗ Y) := by
  have h : Z ◁ f = (β_ Z X).hom ≫ f ▷ Z ≫ (β_ Z Y).inv := by
    rw [← BraidedCategory.braiding_naturality_right_assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h]
  exact negligible_comp_left (negligible_comp_right (negligible_whiskerRight hf Z) _) _

variable (D) in
/-- The negligible morphisms at the last point form a tensor ideal. -/
noncomputable def negligible : TensorIdeal ℂ D.Cat where
  hom := negligibleHom
  comp_mem hα β γ := ⟨negligible_comp_left hα γ, negligible_comp_right hα β⟩
  tensor_mem {X Y Z T α} hα β := by
    refine ⟨?_, ?_⟩
    · rw [tensorHom_def]
      exact negligible_comp_right (negligible_whiskerRight hα Z) _
    · rw [tensorHom_def]
      exact negligible_comp_left (negligible_whiskerLeft T hα) _

variable (D) in
/-- The quotient by the negligible morphisms. -/
noncomputable abbrev Model := D.negligible.Quotient

variable (D) in
/-- The functor onto the quotient. -/
noncomputable abbrev toModel : D.Cat ⥤ D.Model := D.negligible.quotientFunctor

/-- Composition in the quotient pairs opposite morphism spaces without kernel on the left. -/
theorem exists_comp_ne_zero {X Y : D.Model} (f : X ⟶ Y) (hf : f ≠ 0) :
    ∃ g : Y ⟶ X, f ≫ g ≠ 0 := by
  obtain ⟨X, rfl⟩ := D.negligible.quotientFunctor_obj_surjective X
  obtain ⟨Y, rfl⟩ := D.negligible.quotientFunctor_obj_surjective Y
  obtain ⟨f, rfl⟩ := D.negligible.quotientFunctor_map_surjective X Y f
  by_contra h
  push Not at h
  refine hf ((D.negligible.quotientFunctor_map_eq_zero_iff f).2 fun g => ?_)
  have h' := h (D.toModel.map g)
  rw [← Functor.map_comp, D.negligible.quotientFunctor_map_eq_zero_iff] at h'
  simpa using h' (𝟙 X)

/-- Composition in the quotient pairs opposite morphism spaces without kernel on the right. -/
theorem exists_comp_ne_zero' {X Y : D.Model} (f : X ⟶ Y) (hf : f ≠ 0) :
    ∃ g : Y ⟶ X, g ≫ f ≠ 0 := by
  obtain ⟨X, rfl⟩ := D.negligible.quotientFunctor_obj_surjective X
  obtain ⟨Y, rfl⟩ := D.negligible.quotientFunctor_obj_surjective Y
  obtain ⟨f, rfl⟩ := D.negligible.quotientFunctor_map_surjective X Y f
  by_contra h
  push Not at h
  refine hf ((D.negligible.quotientFunctor_map_eq_zero_iff f).2 fun g => ?_)
  have h' := h (D.toModel.map g)
  rw [← Functor.map_comp, D.negligible.quotientFunctor_map_eq_zero_iff] at h'
  rw [value_comp_comm]
  simpa using h' (𝟙 Y)

/-- A function of the point acts on the quotient by its value at the last point. -/
theorem map_eq_smul {X Y : D.Cat} {c : Option D.I → ℂ} (hc : c ∈ D.functions) {f g : X ⟶ Y}
    (h : ∀ i, f.1 i = c (some i) • g.1 i) : D.toModel.map f = c none • D.toModel.map g := by
  rw [← Functor.map_smul, D.negligible.quotientFunctor_map_eq_iff]
  intro t
  obtain ⟨b, hb, e⟩ := exists_charged (g ≫ t).2
  rw [Preadditive.sub_comp, Linear.smul_comp, map_sub, map_smul, value_eq hb e]
  refine sub_eq_zero.2 (value_eq (mul_mem hc hb) fun i => ?_)
  rw [Pi.mul_apply, e, ← smul_eq_mul, ← map_smul]
  refine congrArg _ (Eq.symm ?_)
  change comp Y.as (f.1 i) (t.1 i) = _
  rw [h, smul_comp]
  rfl

/-- The endomorphisms of the unit object of the quotient are the scalars. -/
theorem bijective_algebraMap_unit :
    Function.Bijective (algebraMap ℂ (End (𝟙_ D.Model))) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
    rw [Algebra.algebraMap_eq_smul_one] at hc
    have h : D.toModel.map (c • 𝟙 (𝟙_ D.Cat)) = 0 := by
      rw [Functor.map_smul, CategoryTheory.Functor.map_id]
      exact hc
    have h' := (D.negligible.quotientFunctor_map_eq_zero_iff _).1 h (𝟙 _)
    rwa [Category.comp_id, map_smul, value_id, show (𝟙_ D.Cat).as = 0 from rfl, pow_zero,
      smul_eq_mul, mul_one] at h'
  · intro f
    obtain ⟨f, rfl⟩ := D.negligible.quotientFunctor_map_surjective _ _ f
    obtain ⟨c, hc, h⟩ := D.exists_eq_smul_one f.2
    refine ⟨c none, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    refine Eq.symm ((map_eq_smul hc (g := 𝟙 (𝟙_ D.Cat)) h).trans ?_)
    rw [CategoryTheory.Functor.map_id]
    rfl

end Interpolation

end StatementNotions
