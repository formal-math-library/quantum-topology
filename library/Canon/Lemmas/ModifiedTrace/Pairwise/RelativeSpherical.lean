/-
The generic simple objects of a relative spherical category.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.AmbidextrousSpherical
import Canon.Lemmas.ModifiedTrace.Pairwise.Shifts
import Canon.Lemmas.Pivotal.DualFamily
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# The generic simple objects of a relative spherical category

In a relative spherical category whose modified dimension respects the partial traces of all
endomorphisms the generic simple objects form a pairwise ambidextrous family
(`RelativeModular.IsAmbidextrousSpherical.isPairwiseAmbidextrous`). When every object is a sum of
homogeneous ones, every generic degree has a simple object and the tensor product of two generic
simple objects is not zero, the family has shifts (`RelativeModular.IsRelativeSpherical.hasShifts`):
by smallness a degree `g ∉ X` with `h + g ∉ X` exists for every `h`.

## Main definitions

* `RelativeModular.StatementNotions.IsAmbidextrousSpherical k 𝒞 X d`: the conditions on such a
  category that do not involve basic data.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w₁ w v u

namespace RelativeModular

open PivotalCategoryB TensorCat ModifiedTrace

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G] {𝒞 : G → ObjectProperty C} {X : Set G}
  {d : C → k}

attribute [local instance] leftDualPairing

omit [PivotalCategoryB C] in
/-- The dual of an object with scalar endomorphisms has scalar endomorphisms. -/
theorem isSimple_rightDual_of_isSimple {V : C} (hV : ModifiedTrace.IsSimple k V) :
    ModifiedTrace.IsSimple k (Vᘁ : C) :=
  ⟨smul_left_injective k (Pivotal.id_ne_zero_dual V (Vᘁ : C) hV.id_ne_zero),
    fun g => (Pivotal.scalarEnd_dual V (Vᘁ : C) (fun f => (hV.2 f).imp fun _ hc => hc.symm)
      g).imp fun _ hc => hc.symm⟩

omit [PivotalCategoryB C] [MonoidalPreadditive C] in
/-- Symmetry of a small symmetric set. -/
theorem IsSmallSymmetric.neg_notMem (hX : IsSmallSymmetric X) {g : G} (hg : g ∉ X) : -g ∉ X :=
  fun h => hg (by rw [← hX.1]; simpa using h)

omit [PivotalCategoryB C] [MonoidalPreadditive C] in
/-- Smallness gives a generic degree that keeps a given degree generic after addition. -/
theorem IsSmallSymmetric.exists_notMem_add_notMem (hX : IsSmallSymmetric X) (h : G) :
    ∃ g, g ∉ X ∧ h + g ∉ X := by
  classical
  by_contra hc
  push Not at hc
  refine hX.2 {0, -h} (Set.eq_univ_of_forall fun g => ?_)
  simp only [Finset.mem_insert, Finset.mem_singleton, Set.iUnion_iUnion_eq_or_left,
    Set.iUnion_iUnion_eq_left, Set.mem_union]
  by_cases hg : g ∈ X
  · exact .inl ⟨g, hg, zero_vadd G g⟩
  · exact .inr ⟨h + g, hc g hg, by simp⟩

omit [PivotalCategoryB C] in
/-- The dual of a generic simple object is generic simple. -/
theorem IsGenericSimple.rightDual (hX : IsSmallSymmetric X) (h𝒞 : IsGrading 𝒞) {V : C}
    (hV : IsGenericSimple k 𝒞 X V) : IsGenericSimple k 𝒞 X (Vᘁ : C) := by
  obtain ⟨hs, g, hg, hgV⟩ := hV
  exact ⟨isSimple_rightDual_of_isSimple hs, -g, hX.neg_notMem hg, h𝒞.rightDual_mem hgV⟩

omit [PivotalCategoryB C] [MonoidalPreadditive C] in
/-- When the generic degrees are semisimple, a non-zero morphism between generic simple objects is
an isomorphism. -/
theorem IsGenericSimple.isIso_of_ne_zero (h𝒞 : IsGrading 𝒞)
    (hs : ∀ g, g ∉ X → FurtherTheory.IsSemisimpleClass k (𝒞 g)) {V W : C}
    (hV : IsGenericSimple k 𝒞 X V) (hW : IsGenericSimple k 𝒞 X W) (f : V ⟶ W) (hf : f ≠ 0) :
    IsIso f := by
  obtain ⟨hsV, g, hg, hgV⟩ := hV
  obtain ⟨hsW, g', -, hgW⟩ := hW
  obtain rfl : g = g' := by
    by_contra hne
    exact hf (h𝒞.eq_zero_of_ne hgV hgW hne f)
  obtain ⟨e⟩ : Nonempty (V ≅ W) := by
    by_contra he
    exact hf ((hs g hg).eq_zero_of_isEmpty_iso V W hgV hgW hsV hsW (not_nonempty_iff.1 he) f)
  obtain ⟨c, hc⟩ := hsV.2 (f ≫ e.inv)
  have hf' : f = c • e.hom := by
    rw [← Category.comp_id f, ← e.inv_hom_id, ← Category.assoc, ← hc, Linear.smul_comp,
      Category.id_comp]
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hf (hf'.trans (zero_smul k _))
  exact ⟨c⁻¹ • e.inv, by simp [hf', Linear.smul_comp, Linear.comp_smul, smul_smul, hc0],
    by simp [hf', Linear.smul_comp, Linear.comp_smul, smul_smul, hc0]⟩

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [AddCommGroup G] in
/-- An object of a semisimple generic degree is a sum of generic simple objects of that degree. -/
theorem splitsThrough_of_isSemisimpleClass {g : G} (hg : g ∉ X)
    (hs : FurtherTheory.IsSemisimpleClass k (𝒞 g)) {P : C} (hP : 𝒞 g P) :
    SplitsThrough (fun V => IsGenericSimple k 𝒞 X V) P := by
  obtain ⟨n, W, b, rfl, ⟨hb⟩, hW⟩ := hs.exists_bicone P hP
  exact ⟨n, W, b.π, b.ι, fun i => ⟨(hW i).2, g, hg, (hW i).1⟩, IsBilimit.total hb⟩

/-! ### Without basic data

A generic simple object that is isomorphic to its dual can have the Frobenius–Schur indicator `-1`.
Then there are no basic data, but the generic simple objects can still be pairwise ambidextrous. -/

namespace StatementNotions

/-- The conditions on a relative spherical category that do not involve the isomorphisms of basic
data. -/
structure IsRelativeSpherical (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [RightRigidCategory C] (𝒞 : G → ObjectProperty C) (X : Set G)
    (d : C → k) : Prop where
  /-- The endomorphisms of the unit object are the scalars. -/
  unit_simple : ModifiedTrace.IsSimple k (𝟙_ C)
  /-- The set `X` is small and symmetric. -/
  small : IsSmallSymmetric X
  /-- The family `𝒞` is a grading. -/
  grading : IsGrading 𝒞
  /-- The unit object has degree `0`. -/
  unit_mem : 𝒞 0 (𝟙_ C)
  /-- The objects of a degree outside `X` form a semisimple class. -/
  isSemisimpleClass : ∀ g, g ∉ X → FurtherTheory.IsSemisimpleClass k (𝒞 g)
  /-- A degree outside `X` has finitely many simple objects up to isomorphism. -/
  generic_finite : ∀ g, g ∉ X → ∃ (n : ℕ) (S : Fin n → C),
    ∀ V : C, 𝒞 g V → ModifiedTrace.IsSimple k V → ∃ i, Nonempty (V ≅ S i)
  /-- The modified dimension of a generic simple object is not zero. -/
  dim_ne_zero : ∀ V : C, IsGenericSimple k 𝒞 X V → d V ≠ 0
  /-- A generic simple object and its dual have the same modified dimension. -/
  dim_rightDual : ∀ V : C, IsGenericSimple k 𝒞 X V → d (Vᘁ : C) = d V

/-- The same with a modified dimension that respects the partial traces of all endomorphisms of the
tensor product of two generic simple objects. -/
structure IsAmbidextrousSpherical (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
    (𝒞 : G → ObjectProperty C) (X : Set G) (d : C → k) : Prop extends
    IsRelativeSpherical k 𝒞 X d where
  /-- If an endomorphism of `V ⊗ W` has the partial trace `a` on `V` and `b` on `W`, then
  `d V * a = d W * b`. -/
  ambidextrous : ∀ V W : C, IsGenericSimple k 𝒞 X V → IsGenericSimple k 𝒞 X W →
    ∀ (f : V ⊗ W ⟶ V ⊗ W) (a b : k), partialTracePlus pivotalNatIso f = a • 𝟙 V →
      partialTraceMinus pivotalNatIso f = b • 𝟙 W → d V * a = d W * b

namespace IsAmbidextrousSpherical

/-- The conditions with the semisimplicity of the generic degrees spelled out. -/
theorem of_ambidextrous (unit_simple : ModifiedTrace.IsSimple k (𝟙_ C))
    (small : IsSmallSymmetric X) (grading : IsGrading 𝒞) (unit_mem : 𝒞 0 (𝟙_ C))
    (generic_semisimple : ∀ g : G, g ∉ X → ∀ V : C, 𝒞 g V →
      ∃ (n : ℕ) (W : Fin n → C) (b : Bicone W),
        b.pt = V ∧ Nonempty b.IsBilimit ∧ ∀ i, 𝒞 g (W i) ∧ ModifiedTrace.IsSimple k (W i))
    (generic_hom_eq_zero : ∀ g : G, g ∉ X → ∀ V W : C, 𝒞 g V → 𝒞 g W →
      ModifiedTrace.IsSimple k V → ModifiedTrace.IsSimple k W → IsEmpty (V ≅ W) →
        ∀ f : V ⟶ W, f = 0)
    (generic_finite : ∀ g : G, g ∉ X → ∃ (n : ℕ) (S : Fin n → C),
      ∀ V : C, 𝒞 g V → ModifiedTrace.IsSimple k V → ∃ i, Nonempty (V ≅ S i))
    (dim_ne_zero : ∀ V : C, IsGenericSimple k 𝒞 X V → d V ≠ 0)
    (dim_rightDual : ∀ V : C, IsGenericSimple k 𝒞 X V → d (Vᘁ : C) = d V)
    (ambidextrous : ∀ V W : C, IsGenericSimple k 𝒞 X V → IsGenericSimple k 𝒞 X W →
      ∀ (f : V ⊗ W ⟶ V ⊗ W) (a b : k), partialTracePlus pivotalNatIso f = a • 𝟙 V →
        partialTraceMinus pivotalNatIso f = b • 𝟙 W → d V * a = d W * b) :
    IsAmbidextrousSpherical k 𝒞 X d :=
  ⟨⟨unit_simple, small, grading, unit_mem, fun g hg =>
    (Supplements.isSemisimpleClass_iff_isSimple unit_simple).2 ⟨generic_semisimple g hg,
      generic_hom_eq_zero g hg⟩, generic_finite, dim_ne_zero, dim_rightDual⟩, ambidextrous⟩

/-- The generic simple objects are pairwise ambidextrous. -/
theorem isPairwiseAmbidextrous (hC : IsAmbidextrousSpherical k 𝒞 X d) :
    IsPairwiseAmbidextrous k (fun V => IsGenericSimple k 𝒞 X V) d where
  simple hV := hV.1
  dual_mem hV := hV.rightDual hC.small hC.grading
  apply_dual hV := hC.dim_rightDual _ hV
  ambidextrous {V W} hV hW f := by
    refine hC.ambidextrous V W hV hW f _ _ ?_ ?_
    · rw [partialTracePlus_eq_ptrRight]
      exact (hV.1.endScalar_smul_id_eq _).symm
    · rw [partialTraceMinus_eq_ptrLeft]
      exact (hW.1.endScalar_smul_id_eq _).symm

end IsAmbidextrousSpherical

end StatementNotions

/-! ### Relative spherical categories -/

variable (hC : IsRelativeSpherical k 𝒞 X d)

include hC in
/-- The dual of a generic simple object is generic simple. -/
theorem IsRelativeSpherical.isGenericSimple_rightDual {V : C}
    (hV : IsGenericSimple k 𝒞 X V) : IsGenericSimple k 𝒞 X (Vᘁ : C) :=
  hV.rightDual hC.small hC.grading

/-- A relative spherical category satisfies the conditions that do not involve basic data. -/
theorem IsAmbidextrousSpherical.toStatementNotions (hC : IsAmbidextrousSpherical k 𝒞 X d) :
    StatementNotions.IsAmbidextrousSpherical k 𝒞 X d where
  unit_simple := hC.unit_simple
  small := hC.small
  grading := hC.grading
  unit_mem := hC.unit_mem
  isSemisimpleClass := hC.isSemisimpleClass
  generic_finite g hg := let ⟨n, S, _, hS⟩ := hC.generic_finite g hg; ⟨n, S, hS⟩
  dim_ne_zero := hC.dim_ne_zero
  dim_rightDual := hC.dim_rightDual
  ambidextrous := hC.ambidextrous

/-- The generic simple objects are pairwise ambidextrous. -/
theorem IsAmbidextrousSpherical.isPairwiseAmbidextrous (hC : IsAmbidextrousSpherical k 𝒞 X d) :
    IsPairwiseAmbidextrous k (fun V => IsGenericSimple k 𝒞 X V) d :=
  hC.toStatementNotions.isPairwiseAmbidextrous

include hC in
/-- A non-zero morphism between generic simple objects is an isomorphism. -/
theorem IsRelativeSpherical.isIso_of_ne_zero {V W : C} (hV : IsGenericSimple k 𝒞 X V)
    (hW : IsGenericSimple k 𝒞 X W) (f : V ⟶ W) (hf : f ≠ 0) : IsIso f :=
  hV.isIso_of_ne_zero hC.grading hC.isSemisimpleClass hW f hf

include hC in
/-- An object of generic degree is a sum of generic simple objects of that degree. -/
theorem IsRelativeSpherical.splitsThrough {g : G} {P : C} (hg : g ∉ X) (hP : 𝒞 g P) :
    SplitsThrough (fun V => IsGenericSimple k 𝒞 X V) P :=
  splitsThrough_of_isSemisimpleClass hg (hC.isSemisimpleClass g hg) hP

include hC in
/-- When every object is a sum of homogeneous ones, with a simple object in every generic degree
and non-zero tensor products of generic simple objects, the generic simple objects have
shifts. -/
theorem IsRelativeSpherical.hasShifts
    (hdec : ∀ V : C, ∃ (n : ℕ) (g : Fin n → G) (W : Fin n → C) (b : Bicone W),
      b.pt = V ∧ Nonempty b.IsBilimit ∧ ∀ i, 𝒞 (g i) (W i))
    (hne : ∀ g, g ∉ X → ∃ V, 𝒞 g V ∧ ModifiedTrace.IsSimple k V)
    (htensor : ∀ V W : C, IsGenericSimple k 𝒞 X V → IsGenericSimple k 𝒞 X W → ¬IsZero (V ⊗ W)) :
    HasShifts (fun V => IsGenericSimple k 𝒞 X V) := by
  refine hasShifts_of_grading hC.grading (fun W => ?_) (fun hV => hV.2)
    (fun hg hP => hC.splitsThrough hg hP) (fun hV hW f hf => hC.isIso_of_ne_zero hV hW f hf)
    fun h V hV => ?_
  · obtain ⟨n, g, Q, b, rfl, ⟨hb⟩, hQ⟩ := hdec W
    exact ⟨n, g, Q, b.π, b.ι, IsBilimit.total hb, hQ⟩
  · obtain ⟨g, hg, hhg⟩ := hC.small.exists_notMem_add_notMem h
    obtain ⟨V₁, hgV₁, hs₁⟩ := hne g hg
    have h₁ : IsGenericSimple k 𝒞 X V₁ := ⟨hs₁, g, hg, hgV₁⟩
    exact ⟨g, V₁, hhg, hgV₁, h₁, fun h0 =>
      htensor _ _ (hC.isGenericSimple_rightDual h₁) hV ((IsZero.iff_id_eq_zero _).2 h0)⟩

end RelativeModular
