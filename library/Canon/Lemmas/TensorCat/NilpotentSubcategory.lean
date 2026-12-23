/-
Full monoidal subcategories of cyclically nilpotent categories.
-/
import Canon.Lemmas.TensorCat.FaithfulOfFusion
import Canon.Lemmas.TensorCat.GradingCoarsen
import Canon.Lemmas.TensorCat.GradingTransport
import Canon.Lemmas.TensorCat.NilpotentExtension
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.ThickMonoidal
import Canon.Lemmas.TensorCat.Vec
import Canon.TensorCat.Nilpotent
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Subcategories of cyclically nilpotent categories

Let `C` be a cyclically nilpotent category in which the tensor product of two non-zero objects is
not zero and every family of non-zero objects without non-zero morphisms between different members
is finite, for instance a cyclically nilpotent fusion category
(`TensorCat.not_isZero_tensor_of_isFusion`, `TensorCat.hasFiniteOrthogonalFamilies_of_isFusion`).
Every full subcategory of `C` that contains the unit object and is closed under tensor products,
retracts and direct sums of two objects is cyclically nilpotent
(`TensorCat.IsCyclicallyNilpotent.fullSubcategory`).

The second hypothesis makes the groups of the chain finite. A faithful grading of `C` by a
finite group `G` restricts to the subcategory, where it is a faithful grading by the subgroup
of the degrees of its non-zero homogeneous objects (`TensorCat.Grading.support`); the
component of degree `1` of the restricted grading is a subcategory of the same kind of the
component of degree `1` of `C` (`TensorCat.Grading.exists_restrict_of_isThickMonoidal`). In a
category tensor equivalent to the vector spaces such a subcategory is everything
(`TensorCat.IsThickMonoidal.prop_of_isTensorEquivalent_vec`).
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe x w v u

section Zero

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- An object of a full subcategory is a zero object exactly when it is one in the ambient
category. -/
theorem isZero_fullSubcategory_iff {P : ObjectProperty C} (X : P.FullSubcategory) :
    IsZero X ↔ IsZero X.obj := by
  rw [IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero]
  constructor
  · intro h
    exact congrArg (fun f => f.hom) h
  · intro h
    ext
    exact h

end Zero

section TensorNonzero

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

include k in
/-- In a fusion category the tensor product of two non-zero objects is not zero: if
`X ⊗ Y` is zero and `Y` is not, the functor `- ⊗ Y` kills the coevaluation of `X` with a
dual, a morphism from the simple unit object to a direct sum of finitely many simple objects,
which is therefore zero, and then `X` is zero. -/
theorem not_isZero_tensor_of_isFusion [IsFusion k C] {X Y : C} (hX : ¬ IsZero X)
    (hY : ¬ IsZero Y) : ¬ IsZero (X ⊗ Y) := by
  have : HasKernels C := IsLocallyFinite.hasKernels k C
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  have : Simple (𝟙_ C) := IsFusion.simple_unit k C
  intro h0
  have hunit : (tensorRight Y).map (𝟙 (𝟙_ C)) ≠ 0 := by
    intro h
    apply hY
    have h1 : IsZero (𝟙_ C ⊗ Y) := (IsZero.iff_id_eq_zero _).2 (by simpa using h)
    exact h1.of_iso (λ_ Y).symm
  have hzero : IsZero (((ᘁX) ⊗ X) ⊗ Y) := by
    refine IsZero.of_iso ((IsZero.iff_id_eq_zero _).2 ?_) (α_ (ᘁX) X Y)
    rw [← MonoidalCategory.whiskerLeft_id, (IsZero.iff_id_eq_zero _).1 h0,
      MonoidalPreadditive.whiskerLeft_zero]
  have hη : (tensorRight Y).map (η_ (ᘁX) X) = 0 := hzero.eq_of_tgt _ _
  have hη0 : η_ (ᘁX) X = 0 :=
    IsSemisimpleObject.eq_zero_of_map_eq_zero (exists_bicone_simple k ((ᘁX) ⊗ X))
      (tensorRight Y) hunit _ hη
  apply hX
  rw [IsZero.iff_id_eq_zero]
  have hz := ExactPairing.coevaluation_evaluation (ᘁX) X
  rw [hη0, MonoidalPreadditive.whiskerLeft_zero, zero_comp] at hz
  calc 𝟙 X = (ρ_ X).inv ≫ ((ρ_ X).hom ≫ (λ_ X).inv) ≫ (λ_ X).hom := by simp
    _ = 0 := by rw [← hz, zero_comp, comp_zero]

end TensorNonzero

section Support

variable {G : Type*} [Group G] [Finite G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C]

/-- The degrees of the non-zero homogeneous objects of a full monoidal subcategory, in a
graded category with non-zero unit object in which tensor products of non-zero objects are
not zero: a subgroup of the finite grading group. -/
def Grading.support (γ : Grading G C) (P : ObjectProperty C) [P.IsMonoidal]
    (h1 : ¬ IsZero (𝟙_ C))
    (hC : ∀ X Y : C, ¬ IsZero X → ¬ IsZero Y → ¬ IsZero (X ⊗ Y)) : Subgroup G where
  carrier := {g | ∃ X, P X ∧ γ.component g X ∧ ¬ IsZero X}
  one_mem' := ⟨𝟙_ C, P.prop_unit, γ.unit_mem, h1⟩
  mul_mem' := by
    rintro g g' ⟨X, hX, hXg, hX0⟩ ⟨Y, hY, hYg, hY0⟩
    exact ⟨X ⊗ Y, P.prop_tensor hX hY, γ.tensor_mem hXg hYg, hC X Y hX0 hY0⟩
  inv_mem' := by
    intro a ha
    have hpow : ∀ n : ℕ, ∃ X, P X ∧ γ.component (a ^ n) X ∧ ¬ IsZero X := by
      intro n
      induction n with
      | zero => exact ⟨𝟙_ C, P.prop_unit, by simpa using γ.unit_mem, h1⟩
      | succ n ih =>
        obtain ⟨X, hX, hXg, hX0⟩ := ih
        obtain ⟨Y, hY, hYg, hY0⟩ := ha
        exact ⟨X ⊗ Y, P.prop_tensor hX hY, by simpa [pow_succ] using γ.tensor_mem hXg hYg,
          hC X Y hX0 hY0⟩
    have hinv : a⁻¹ = a ^ (orderOf a - 1) :=
      inv_eq_of_mul_eq_one_right (by
        rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos a), pow_orderOf_eq_one])
    rw [hinv]
    exact hpow _

theorem Grading.mem_support (γ : Grading G C) (P : ObjectProperty C) [P.IsMonoidal]
    (h1 : ¬ IsZero (𝟙_ C))
    (hC : ∀ X Y : C, ¬ IsZero X → ¬ IsZero Y → ¬ IsZero (X ⊗ Y)) (g : G) :
    g ∈ γ.support P h1 hC ↔ ∃ X, P X ∧ γ.component g X ∧ ¬ IsZero X :=
  Iff.rfl

end Support

section Vec

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- In a category tensor equivalent to the vector spaces, a class of objects that contains the
unit object and is closed under retracts and direct sums of two objects contains every object:
every object is a retract of a direct sum of copies of the unit object. -/
theorem IsThickMonoidal.prop_of_isTensorEquivalent_vec (P : ObjectProperty C)
    [IsThickMonoidal P] (h : IsTensorEquivalent k C (FGModuleCat.{w} k)) (X : C) : P X := by
  obtain ⟨F, hM, hF, hE⟩ := h
  have := hF.additive
  have : HasFiniteProducts C := ⟨fun n => Adjunction.hasLimitsOfShape_of_equivalence F⟩
  have : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteProducts
  obtain ⟨n, π, ι, hπι⟩ : ∃ (n : ℕ) (π : Fin n → (F.obj X ⟶ 𝟙_ (FGModuleCat.{w} k)))
      (ι : Fin n → (𝟙_ (FGModuleCat.{w} k) ⟶ F.obj X)), ∑ i, π i ≫ ι i = 𝟙 (F.obj X) :=
    ⟨_, (fgModuleCatBasisBicone (F.obj X)).π, (fgModuleCatBasisBicone (F.obj X)).ι,
      fgModuleCatBasisBicone_total (F.obj X)⟩
  let π' : Fin n → (X ⟶ 𝟙_ C) := fun i => F.preimage (π i ≫ (Functor.Monoidal.εIso F).hom)
  let ι' : Fin n → (𝟙_ C ⟶ X) := fun i => F.preimage ((Functor.Monoidal.εIso F).inv ≫ ι i)
  have hsum : ∑ i, π' i ≫ ι' i = 𝟙 X := by
    apply F.map_injective
    rw [F.map_sum, F.map_id, ← hπι]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [F.map_comp, F.map_preimage, F.map_preimage, Category.assoc, Iso.hom_inv_id_assoc]
  refine P.prop_of_retract ⟨biproduct.lift π', biproduct.desc ι', ?_⟩
    (IsThickMonoidal.prop_of_bicone P (biproduct.bicone fun _ => 𝟙_ C)
      (biproduct.isBilimit _) fun _ => P.prop_unit)
  rw [biproduct.lift_desc]
  exact hsum

/-- A full monoidal subcategory that contains every object is tensor equivalent to the
category. -/
theorem isTensorEquivalent_fullSubcategory_of_forall (P : ObjectProperty C) [P.IsMonoidal]
    (h : ∀ X, P X) : IsTensorEquivalent k C P.FullSubcategory :=
  SubcategoryLift.isTensorEquivalent P (𝟭 C) h (fun Y _ => ⟨Y, ⟨Iso.refl _⟩⟩)

end Vec

section Step

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- The property that tensor products of non-zero objects are not zero passes to every category
that is tensor equivalent to a full monoidal subcategory. -/
theorem not_isZero_tensor_of_isTensorEquivalent_fullSubcategory (Q : ObjectProperty C)
    [Q.IsMonoidal] (hD : IsTensorEquivalent k D Q.FullSubcategory)
    (hC : ∀ X Y : C, ¬ IsZero X → ¬ IsZero Y → ¬ IsZero (X ⊗ Y)) (X Y : D)
    (hX : ¬ IsZero X) (hY : ¬ IsZero Y) : ¬ IsZero (X ⊗ Y) := by
  obtain ⟨F, hM, hF, hE⟩ := hD
  have := hF.additive
  have hne : ∀ Z : D, ¬ IsZero Z → ¬ IsZero (F.obj Z).obj := by
    intro Z hZ h0
    apply hZ
    rw [← isZero_fullSubcategory_iff, IsZero.iff_id_eq_zero] at h0
    rw [IsZero.iff_id_eq_zero]
    apply F.map_injective
    rw [F.map_id, h0, F.map_zero]
  intro h0
  have h1 : IsZero (F.obj X ⊗ F.obj Y) :=
    (F.map_isZero h0).of_iso (Functor.Monoidal.μIso F X Y)
  rw [isZero_fullSubcategory_iff] at h1
  exact hC _ _ (hne X hX) (hne Y hY) h1

/-- The unit object of a category that is tensor equivalent to a full monoidal subcategory of
a category with non-zero unit object is not zero. -/
theorem not_isZero_unit_of_isTensorEquivalent_fullSubcategory (Q : ObjectProperty C)
    [Q.IsMonoidal] (hD : IsTensorEquivalent k D Q.FullSubcategory) (h1 : ¬ IsZero (𝟙_ C)) :
    ¬ IsZero (𝟙_ D) := by
  obtain ⟨F, hM, hF, hE⟩ := hD
  have := hF.additive
  intro h0
  have h2 : IsZero (𝟙_ Q.FullSubcategory) :=
    (F.map_isZero h0).of_iso (Functor.Monoidal.εIso F)
  rw [isZero_fullSubcategory_iff] at h2
  exact h1 h2

/-- A faithful grading by a finite group, restricted to a full subcategory that contains the
unit object and is closed under tensor products, retracts and direct sums of two objects:
the subcategory is faithfully graded by the subgroup of the degrees of its non-zero
homogeneous objects, and the component of degree `1` of this grading is tensor equivalent to a
subcategory of the same kind of any category `D` tensor equivalent to the component of degree
`1` of the grading. -/
theorem Grading.exists_restrict_of_isThickMonoidal {G : Type x} [Group G] [Finite G]
    (γ : Grading G C) (h1 : ¬ IsZero (𝟙_ C))
    (hC : ∀ X Y : C, ¬ IsZero X → ¬ IsZero Y → ¬ IsZero (X ⊗ Y))
    (P : ObjectProperty C) [IsThickMonoidal P]
    (hD : IsTensorEquivalent k D (γ.component 1).FullSubcategory) :
    ∃ (H : Subgroup G) (γ' : Grading H P.FullSubcategory) (P' : ObjectProperty D)
      (_ : IsThickMonoidal P'),
      γ'.IsFaithful ∧
        IsTensorEquivalent k P'.FullSubcategory (γ'.component 1).FullSubcategory := by
  have hH : ∀ {g : G} {X : C}, P X → γ.component g X → ¬ IsZero X →
      g ∈ γ.support P h1 hC := fun hP hX hX0 => ⟨_, hP, hX, hX0⟩
  obtain ⟨F, hM, hF, hE⟩ := hD
  have := hF.additive
  have := hF.linear
  let P' : ObjectProperty D := (P.inverseImage (γ.component 1).ι).inverseImage F
  have hP' : IsThickMonoidal P' := inferInstance
  refine ⟨γ.support P h1 hC, γ.restrict P _ hH, P', hP',
    γ.restrict_isFaithful P _ hH fun g hg => hg, ?_⟩
  let Φ₀ : P'.FullSubcategory ⥤ C := P'.ι ⋙ F ⋙ (γ.component 1).ι
  have hΦ₀ : ∀ d, P (Φ₀.obj d) := fun d => d.property
  let _ : (P.lift Φ₀ hΦ₀).Monoidal := SubcategoryLift.monoidal P Φ₀ hΦ₀
  have : (P.lift Φ₀ hΦ₀).Additive := SubcategoryLift.additive P Φ₀ hΦ₀
  have : (P.lift Φ₀ hΦ₀).Linear k := SubcategoryLift.linear (k := k) P Φ₀ hΦ₀
  refine SubcategoryLift.isTensorEquivalent ((γ.restrict P _ hH).component 1) (P.lift Φ₀ hΦ₀)
    (fun d => (F.obj d.obj).property) ?_
  intro Y hY
  let Y₁ : (γ.component 1).FullSubcategory := ⟨Y.obj, hY⟩
  have hd : P' (F.objPreimage Y₁) :=
    IsThickMonoidal.prop_of_iso P ((γ.component 1).ι.mapIso (F.objObjPreimageIso Y₁).symm)
      Y.property
  exact ⟨⟨F.objPreimage Y₁, hd⟩,
    ⟨P.isoMk ((γ.component 1).ι.mapIso (F.objObjPreimageIso Y₁))⟩⟩

end Step

section Nilpotent

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- In a cyclically nilpotent category with non-zero unit object, in which tensor products of
non-zero objects are not zero and orthogonal families of non-zero objects are finite, every
full subcategory that contains the unit object and is closed under tensor products, retracts
and direct sums of two objects is cyclically nilpotent: a subgroup of a cyclic group is
cyclic. -/
theorem IsCyclicallyNilpotent.fullSubcategory (h : IsCyclicallyNilpotent k C) :
    ¬ IsZero (𝟙_ C) → (∀ X Y : C, ¬ IsZero X → ¬ IsZero Y → ¬ IsZero (X ⊗ Y)) →
      HasFiniteOrthogonalFamilies C →
      ∀ (P : ObjectProperty C) [IsThickMonoidal P],
        IsCyclicallyNilpotent k P.FullSubcategory := by
  induction h with
  | vec C h =>
    intro _ _ _ P _
    exact IsCyclicallyNilpotent.vec _ ((isTensorEquivalent_fullSubcategory_of_forall P
      (IsThickMonoidal.prop_of_isTensorEquivalent_vec P h)).symm.trans_vec h)
  | extension C D G γ hγ hD _ ih =>
    intro h1 hC hW P _
    have : Finite G := γ.finite_of_hasFiniteOrthogonalFamilies hγ hW
    obtain ⟨H, γ', P', hP', hγ', he⟩ := γ.exists_restrict_of_isThickMonoidal h1 hC P hD
    have hWD : HasFiniteOrthogonalFamilies D := by
      obtain ⟨F, hM, hF, hE⟩ := hD
      have := hF.additive
      exact hW.of_fullyFaithful (F ⋙ (γ.component 1).ι)
    exact IsCyclicallyNilpotent.extension P.FullSubcategory P'.FullSubcategory H γ' hγ' he
      (ih (not_isZero_unit_of_isTensorEquivalent_fullSubcategory (γ.component 1) hD h1)
        (not_isZero_tensor_of_isTensorEquivalent_fullSubcategory (γ.component 1) hD hC) hWD P')

end Nilpotent

end TensorCat
