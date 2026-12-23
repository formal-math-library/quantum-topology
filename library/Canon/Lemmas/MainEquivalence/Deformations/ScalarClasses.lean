import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.MainEquivalence.Deformations.ClassOperators

/-!
# Deformations with a scalar class

The class of a deformation of a line bundle, as of a sheaf that is its product with a constant one,
is the multiplication by a map from the unit to the degree.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsScalarClass`
* `SatakeTheory.MainEquivalence.isScalarClass_classOf`: the class of a trivialisation.
* `SatakeTheory.MainEquivalence.IsScalarClass.tensor`, `SatakeTheory.MainEquivalence.IsScalarClass.neg`:
  tensor products and inverses.
* `SatakeTheory.MainEquivalence.IsScalarClass.of_power`: powers of a line bundle.
-/

noncomputable section

open CategoryTheory Category MonoidalCategory Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal LanglandsSpectral.RankOne

namespace SatakeTheory.MainEquivalence

universe v₁ v₂ u₁ u₂

section

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] {L M N : C}

/-- The multiplication by a map on the first factor. -/
theorem leibnizLeft_rightUnitor_inv (a : 𝟙_ C ⟶ L) :
    leibnizLeft ((ρ_ M).inv ≫ M ◁ a) (𝟙 N) = (ρ_ (M ⊗ N)).inv ≫ (M ⊗ N) ◁ a := by
  rw [← leibnizLeft_comp_whiskerLeft]
  congr 1
  rw [leibnizLeft, id_comp, ← cancel_mono (ρ_ _).hom, assoc, assoc, ← unitors_equal,
    ← rightUnitor_monoidal, tensorHom_comp_tensorHom]
  simp

/-- The multiplication by a map on the second factor. -/
theorem leibnizRight_rightUnitor_inv (a : 𝟙_ C ⟶ L) :
    leibnizRight (𝟙 M) ((ρ_ N).inv ≫ N ◁ a) = (ρ_ (M ⊗ N)).inv ≫ (M ⊗ N) ◁ a := by
  rw [← leibnizRight_comp_whiskerLeft]
  congr 1
  rw [leibnizRight, id_comp, ← cancel_mono (ρ_ _).hom, assoc, assoc, ← rightUnitor_monoidal,
    tensorHom_comp_tensorHom]
  simp

end

variable {A : Type*} [Category* A] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [HasShift D ℤ]
  [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {I : D ⥤ C} {S : C ⥤ D}

section

variable [I.Monoidal] {adj : I ⊣ S} (T : UnitTriangle adj) (R : A ⥤ D)

/-- The class of a deformation `M` is the **multiplication by a map** from the unit to the
degree. -/
def IsScalarClass (M : D) (a : 𝟙_ C ⟶ T.degree) : Prop :=
  IsDeformationClass T R (M := M) ((ρ_ _).inv ≫ I.obj M ◁ a)

variable {T R}

/-- Isomorphic deformations have the same scalar classes. -/
theorem IsScalarClass.of_iso {M M' : D} {a : 𝟙_ C ⟶ T.degree} (h : IsScalarClass T R M a)
    (e : M ≅ M') : IsScalarClass T R M' a := by
  have h' := IsDeformationClass.of_iso h e
  rwa [assoc, whisker_exchange, ← rightUnitor_inv_naturality_assoc, ← I.map_comp_assoc,
    Iso.inv_hom_id, I.map_id, id_comp] at h'

/-- A trivialisation of `I M` gives the class. -/
theorem isScalarClass_classOf [MonoidalCategory A] [R.Monoidal] [(R ⋙ I).Full] {M : D}
    (t : I.obj M ≅ 𝟙_ C) : IsScalarClass T R M (T.classOf t) := by
  have h₁ {B : C} (s : I.obj M ⟶ B) : descend adj (adj.homEquiv _ _ s ≫ (λ_ _).inv) =
      s ≫ (λ_ B).inv ≫ ε I ▷ B := by
    have h := descend_unit adj (adj.homEquiv _ _ s ≫ (λ_ _).inv)
    rw [assoc, Iso.inv_hom_id, comp_id, Equiv.symm_apply_apply] at h
    conv_rhs => rw [← h]
    simp
  have h : IsObstruction T (t.hom ≫ ε I)
      (((ρ_ _).inv ≫ _ ◁ T.classOf t) ≫ (t.hom ≫ ε I) ▷ _) := by
    refine ⟨adj.homEquiv _ _ t.hom ≫ (λ_ _).inv, ?_, ?_⟩
    · rw [h₁]
      simp [unitors_inv_equal]
    · rw [assoc, ← leftUnitor_inv_naturality, ← assoc, T.lift_boundary, h₁, assoc, assoc,
        leftUnitor_inv_naturality_assoc, whisker_exchange, whisker_exchange,
        ← rightUnitor_inv_naturality_assoc, unitors_inv_equal, ← rightUnitor_inv_naturality_assoc,
        assoc]
  exact isDeformationClass_of_iso (t ≪≫ Functor.Monoidal.εIso I ≪≫
    I.mapIso (Functor.Monoidal.εIso R)) (by simpa using h.comp_right (ε R))

end

variable [MonoidalCategory A] [BraidedCategory C] [BraidedCategory D] [I.Braided] [S.LaxMonoidal]
  {adj : I ⊣ S} [adj.IsMonoidal] {T : UnitTriangle adj} [Preadditive C] [MonoidalPreadditive C]
  [MonoidalPreadditive D] [I.Additive] {R : A ⥤ D} [R.Monoidal] [(R ⋙ I).Full]

/-- Constant deformations have the class zero. -/
theorem isScalarClass_zero (c : A) : IsScalarClass T R (R.obj c) 0 := by
  unfold IsScalarClass
  simpa using isDeformationClass_zero (T := T) (R := R) c

variable [(R ⋙ I).EssSurj]

/-- Tensor products have the sum of the classes. -/
theorem IsScalarClass.tensor (hT : T.IsDerivation) {M N : D} {a b : 𝟙_ C ⟶ T.degree}
    (h : IsScalarClass T R M a) (h' : IsScalarClass T R N b) :
    IsScalarClass T R (M ⊗ N) (a + b) := by
  have h₁ := IsDeformationClass.tensor hT h h'
  rw [leibniz, leibnizLeft_rightUnitor_inv, leibnizRight_rightUnitor_inv] at h₁
  rwa [← Preadditive.comp_add, ← MonoidalPreadditive.whiskerLeft_add, assoc, whisker_exchange,
    ← rightUnitor_inv_naturality_assoc, Functor.Monoidal.δ_μ_assoc] at h₁

variable [∀ a, IsIso (adj.projectionMap (R.obj a) (𝟙_ C))]

/-- The inverse of a deformation has the opposite class. -/
theorem IsScalarClass.neg (hT : T.IsDerivation) {M N : D} {a : 𝟙_ C ⟶ T.degree}
    (h : IsScalarClass T R M a) (e : M ⊗ N ≅ 𝟙_ D) : IsScalarClass T R N (-a) := by
  let i : I.obj M ⊗ I.obj N ≅ 𝟙_ C :=
    Functor.Monoidal.μIso I M N ≪≫ I.mapIso e ≪≫ (Functor.Monoidal.εIso I).symm
  have := isEquivalence_tensorLeft_of_tensorIso (β_ _ _ ≪≫ i) i
  obtain ⟨x, hx⟩ := exists_isDeformationClass (T := T) (R := R) N
  obtain ⟨b, hb⟩ := (tensorLeft (I.obj N)).map_surjective ((ρ_ _).hom ≫ x)
  obtain rfl : (ρ_ _).inv ≫ I.obj N ◁ b = x := (Iso.inv_comp_eq _).2 hb
  have h₀ := ((h.tensor hT hx).of_iso e).unique
    ((isScalarClass_zero (𝟙_ A)).of_iso (Functor.Monoidal.εIso R).symm)
  rw [cancel_epi, ← cancel_epi (ε I ▷ _), ← whisker_exchange, ← whisker_exchange, cancel_mono,
    whiskerLeft_iff] at h₀
  rwa [neg_eq_of_add_eq_zero_right h₀]

/-- **The classes of twists by powers of a line bundle.** -/
theorem IsScalarClass.of_power (hT : T.IsDerivation) {χ : Multiplicative ℤ →* Skeleton D}
    {a : 𝟙_ C ⟶ T.degree} {M₁ : D} (h₁ : IsScalarClass T R M₁ a)
    (hM₁ : toSkeleton M₁ = χ (.ofAdd 1)) {n : ℤ} {M : D} {c : A}
    (hM : toSkeleton M = χ (.ofAdd n) * toSkeleton (R.obj c)) : IsScalarClass T R M (n • a) := by
  let L (m : ℤ) : D := (fromSkeleton D).obj (χ (.ofAdd m))
  have hL (m : ℤ) : toSkeleton (L m) = χ (.ofAdd m) := toSkeleton_fromSkeleton_obj _
  have e₀ : toSkeleton (L 0) = toSkeleton (𝟙_ D) := (hL 0).trans χ.map_one
  have e (m m' l : ℤ) (h : m + m' = l) : toSkeleton (L m ⊗ L m') = toSkeleton (L l) := by
    rw [Skeleton.toSkeleton_tensorObj, hL, hL, hL, ← map_mul, ← ofAdd_add, h]
  have h₂ : IsScalarClass T R (L 1) a := h₁.of_iso (Skeleton.isoOfEq (hM₁.trans (hL 1).symm))
  have h₃ : IsScalarClass T R (L (-1)) (-a) :=
    h₂.neg hT (Skeleton.isoOfEq ((e 1 (-1) 0 (by lia)).trans e₀))
  have h (m : ℤ) : IsScalarClass T R (L m) (m • a) := by
    induction m using Int.induction_on with
    | zero =>
      rw [zero_smul]
      exact (isScalarClass_zero (𝟙_ A)).of_iso
        ((Functor.Monoidal.εIso R).symm ≪≫ Skeleton.isoOfEq e₀.symm)
    | succ m hm =>
      rw [add_smul, one_smul]
      exact (hm.tensor hT h₂).of_iso (Skeleton.isoOfEq (e _ _ _ rfl))
    | pred m hm =>
      rw [sub_eq_add_neg, add_smul, neg_one_smul]
      exact (hm.tensor hT h₃).of_iso (Skeleton.isoOfEq (e _ _ _ rfl))
  have h' := (h n).tensor hT (isScalarClass_zero c)
  rw [add_zero] at h'
  exact h'.of_iso (Skeleton.isoOfEq (by rw [Skeleton.toSkeleton_tensorObj, hL, hM]))

end SatakeTheory.MainEquivalence
