import Mathlib.RingTheory.Finiteness.Basic
import Canon.TensorCat.AdditiveSpherical
import Canon.TensorCat.NegligibleIdeal
import Canon.Lemmas.TensorCat.TensorIdeal
import Canon.TensorCat.QuotientPivotal
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.TensorCat.PivotalTrace

/-!
# The quotient of an additive spherical category by its negligible morphisms

The negligible tensor ideal `TensorIdeal.negligible k C` of a pivotal linear category is the
tensor ideal whose members are exactly the morphisms `f : X ⟶ Y` with `leftTrace (f ≫ g) = 0`
for every `g : Y ⟶ X`, when there is such an ideal, and the zero ideal otherwise.  The first
lemmas unfold this: any tensor ideal with these members is the negligible ideal
(`TensorIdeal.negligible_eq_of_forall_mem_iff`), without one the negligible ideal is zero
(`TensorIdeal.negligible_eq_bot_of_not_exists`), and in both cases the members of the negligible
ideal have left trace zero against every morphism in the opposite direction
(`TensorIdeal.leftTrace_comp_of_mem_negligible`).

In a spherical linear category a morphism `f : X ⟶ Y` lies in the negligible tensor ideal
`TensorIdeal.negligible` exactly when `leftTrace (f ≫ g) = 0` for every `g : Y ⟶ X`: traces over
a tensor product are traces of partial traces, so this condition is stable under tensoring with
identities on both sides.

For an additive spherical category over `k`, the quotient by the negligible ideal is again an
additive spherical category over `k`, and it is non-degenerate. The unit object survives in the
quotient because its dimension is invertible.

Non-degeneracy does not depend on the side of the trace: the left trace of an endomorphism is
the right trace of its mate (`PivotalCategoryB.leftTrace_eq_rightTrace_rightAdjointMate`), so in
a pivotal category with additive tensor product the trace pairing `leftTrace (f ≫ g)` is
non-degenerate for all pairs of objects exactly when the pairing `rightTrace (f ≫ g)` is
(`isNonDegenerate_iff_rightTrace_fst`, `isNonDegenerate_iff_rightTrace_snd`), and
non-degeneracy in one argument is enough (`isNonDegenerate_iff_forall_eq_zero`).

Neither does the negligible ideal: in a pivotal linear category, a tensor ideal has as members
exactly the morphisms `f` with `leftTrace (f ≫ g) = 0` for all `g` if and only if it has as
members exactly the morphisms `f` with `rightTrace (f ≫ g) = 0` for all `g`
(`TensorIdeal.forall_mem_iff_leftTrace_iff_forall_mem_iff_rightTrace`).
-/

universe w v u

namespace CategoryTheory

open MonoidalCategory PivotalCategoryB

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

namespace TensorIdeal

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The only members of the zero tensor ideal are the zero morphisms. -/
theorem mem_bot_iff {X Y : C} (f : X ⟶ Y) : f ∈ (⊥ : TensorIdeal k C).hom X Y ↔ f = 0 :=
  Submodule.mem_bot k

/-- A tensor ideal whose members are exactly the morphisms with left trace zero against every
morphism in the opposite direction is the negligible ideal. -/
theorem negligible_eq_of_forall_mem_iff (J : TensorIdeal k C)
    (hJ : ∀ (X Y : C) (f : X ⟶ Y),
      f ∈ J.hom X Y ↔ ∀ g : Y ⟶ X, leftTrace (f ≫ g) = 0) :
    negligible k C = J := by
  have h : ∃ J : TensorIdeal k C, ∀ (X Y : C) (f : X ⟶ Y),
      f ∈ J.hom X Y ↔ ∀ g : Y ⟶ X, leftTrace (f ≫ g) = 0 := ⟨J, hJ⟩
  rw [negligible, dif_pos h]
  refine ext' fun X Y => ?_
  ext f
  rw [h.choose_spec X Y f, hJ X Y f]

/-- When no tensor ideal has as members exactly the morphisms with left trace zero against
every morphism in the opposite direction, the negligible ideal is the zero ideal. -/
theorem negligible_eq_bot_of_not_exists
    (h : ¬ ∃ J : TensorIdeal k C, ∀ (X Y : C) (f : X ⟶ Y),
      f ∈ J.hom X Y ↔ ∀ g : Y ⟶ X, leftTrace (f ≫ g) = 0) :
    negligible k C = ⊥ := by
  rw [negligible, dif_neg h]

/-- A member of the negligible ideal has left trace zero against every morphism in the opposite
direction. -/
theorem leftTrace_comp_of_mem_negligible {X Y : C} {f : X ⟶ Y}
    (hf : f ∈ (negligible k C).hom X Y) (g : Y ⟶ X) : leftTrace (f ≫ g) = 0 := by
  by_cases h : ∃ J : TensorIdeal k C, ∀ (X Y : C) (f : X ⟶ Y),
      f ∈ J.hom X Y ↔ ∀ g : Y ⟶ X, leftTrace (f ≫ g) = 0
  · rw [negligible, dif_pos h] at hf
    exact (h.choose_spec X Y f).1 hf g
  · rw [negligible_eq_bot_of_not_exists h, mem_bot_iff] at hf
    rw [hf, Limits.zero_comp, leftTrace_zero]

/-- In a spherical category the morphisms whose left trace pairing with every morphism in the
opposite direction vanishes form a tensor ideal: traces over a tensor product are traces of
partial traces. -/
theorem exists_forall_mem_iff_leftTrace_comp_eq_zero [IsSpherical C] :
    ∃ J : TensorIdeal k C, ∀ (X Y : C) (f : X ⟶ Y),
      f ∈ J.hom X Y ↔ ∀ g : Y ⟶ X, leftTrace (f ≫ g) = 0 := by
  refine ⟨ofTrace (k := k) (M := (𝟙_ C ⟶ 𝟙_ C))
    (fun X : C =>
      { toFun := fun f : X ⟶ X => leftTrace f
        map_add' := fun f g => leftTrace_add f g
        map_smul' := fun a f => leftTrace_smul a f })
    (fun f g => leftTrace_comp_comm f g), fun X Y f => ⟨?_, ?_⟩⟩
  · intro hf g
    have h : leftTrace ((𝟙_ C ◁ f) ▷ 𝟙_ C ≫
        (ρ_ _).hom ≫ (λ_ Y).hom ≫ g ≫ (λ_ X).inv ≫ (ρ_ _).inv) = 0 :=
      hf (𝟙_ C) (𝟙_ C) ((ρ_ _).hom ≫ (λ_ Y).hom ≫ g ≫ (λ_ X).inv ≫ (ρ_ _).inv)
    have e : (𝟙_ C ◁ f) ▷ 𝟙_ C ≫ (ρ_ _).hom ≫ (λ_ Y).hom ≫ g ≫ (λ_ X).inv ≫ (ρ_ _).inv =
        ((ρ_ _).hom ≫ (λ_ X).hom) ≫ ((f ≫ g) ≫ (λ_ X).inv ≫ (ρ_ _).inv) := by
      simp
    rw [e, leftTrace_comp_comm] at h
    simpa using h
  · intro hf W Z g
    change leftTrace ((W ◁ f) ▷ Z ≫ g) = 0
    rw [IsSpherical.leftTrace_eq_rightTrace, rightTrace_whiskerRight_comp,
      ← IsSpherical.leftTrace_eq_rightTrace, leftTrace_whiskerLeft_comp]
    exact hf _

/-- In a spherical category, the members of the negligible tensor ideal are the morphisms whose
left trace pairing with every morphism in the opposite direction vanishes. -/
theorem mem_negligible_iff_forall_leftTrace_comp_eq_zero [IsSpherical C] {X Y : C}
    (f : X ⟶ Y) :
    f ∈ (negligible k C).hom X Y ↔ ∀ g : Y ⟶ X, leftTrace (f ≫ g) = 0 := by
  obtain ⟨J, hJ⟩ := exists_forall_mem_iff_leftTrace_comp_eq_zero (k := k) (C := C)
  rw [negligible_eq_of_forall_mem_iff J hJ]
  exact hJ X Y f

/-- The quotient of a spherical category by a tensor ideal is spherical. -/
theorem quotient_isSpherical (I : TensorIdeal k C) [IsSpherical C] : IsSpherical I.Quotient where
  leftTrace_eq_rightTrace := by
    intro X f
    obtain ⟨f, rfl⟩ := I.quotientFunctor_map_surjective X.as X.as f
    exact ((I.quotientFunctor_map_leftTrace f).symm.trans
      (congrArg _ (IsSpherical.leftTrace_eq_rightTrace f))).trans
      (I.quotientFunctor_map_rightTrace f)

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The morphism spaces of the quotient by a tensor ideal are finite-dimensional when those of
the category are. -/
theorem quotient_finite_hom (I : TensorIdeal k C) [∀ X Y : C, Module.Finite k (X ⟶ Y)]
    (X Y : I.Quotient) : Module.Finite k (X ⟶ Y) :=
  Module.Finite.of_surjective (I.quotientFunctor.mapLinearMap k (X := X.as) (Y := Y.as))
    (I.quotientFunctor_map_surjective X.as Y.as)

end TensorIdeal

namespace IsAdditiveSpherical

variable (k C)
variable [IsAdditiveSpherical k C]

include k in
/-- The identity of the unit object of an additive spherical category is not zero. -/
theorem id_tensorUnit_ne_zero : 𝟙 (𝟙_ C) ≠ 0 := by
  intro h
  have hinj := (IsAdditiveSpherical.algebraMap_bijective (k := k) (C := C)).1
  have : algebraMap k (End (𝟙_ C)) 1 = algebraMap k (End (𝟙_ C)) 0 := by
    rw [map_one, map_zero]; exact h
  exact one_ne_zero (hinj this)

include k in
/-- The dimension of the unit object of an additive spherical category is not zero. -/
theorem dim_tensorUnit_ne_zero : dim (𝟙_ C) ≠ 0 := by
  intro h
  have := isIso_dim_unit (C := C)
  apply id_tensorUnit_ne_zero k C
  have e : dim (𝟙_ C) ≫ inv (dim (𝟙_ C)) = 0 := by
    have := congrArg (fun t => t ≫ inv (dim (𝟙_ C))) h
    simpa using this
  exact (IsIso.hom_inv_id (dim (𝟙_ C))).symm.trans e

/-- In an additive spherical category the only negligible endomorphism of the unit object is
zero. -/
theorem eq_zero_of_mem_negligible_tensorUnit {t : 𝟙_ C ⟶ 𝟙_ C}
    (ht : t ∈ (TensorIdeal.negligible k C).hom (𝟙_ C) (𝟙_ C)) : t = 0 := by
  obtain ⟨a, rfl⟩ := (IsAdditiveSpherical.algebraMap_bijective (k := k) (C := C)).2 t
  have h := (TensorIdeal.mem_negligible_iff_forall_leftTrace_comp_eq_zero _).1 ht (𝟙 _)
  rw [Category.comp_id, Algebra.algebraMap_eq_smul_one] at h
  have h' : a • dim (𝟙_ C) = 0 := by
    rw [dim, ← leftTrace_smul]; exact h
  rcases smul_eq_zero.1 h' with ha | hd
  · rw [ha, map_zero]
  · exact absurd hd (dim_tensorUnit_ne_zero k C)

/-- The scalars are exactly the endomorphisms of the unit object of the quotient of an additive
spherical category by its negligible morphisms. -/
theorem negligible_quotient_algebraMap_bijective :
    Function.Bijective (algebraMap k (End (𝟙_ (TensorIdeal.negligible k C).Quotient))) := by
  have hne : (TensorIdeal.negligible k C).quotientFunctor.map (𝟙 (𝟙_ C)) ≠ 0 := fun h =>
    id_tensorUnit_ne_zero k C (eq_zero_of_mem_negligible_tensorUnit k C
      (((TensorIdeal.negligible k C).quotientFunctor_map_eq_zero_iff (𝟙 (𝟙_ C))).1 h))
  have hmap : ∀ a : k, algebraMap k (End (𝟙_ (TensorIdeal.negligible k C).Quotient)) a =
      a • (TensorIdeal.negligible k C).quotientFunctor.map (𝟙 (𝟙_ C)) := by
    intro a
    rw [Algebra.algebraMap_eq_smul_one, Functor.map_id]
    rfl
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    rw [hmap] at ha
    exact (smul_eq_zero.1 ha).resolve_right hne
  · intro f'
    obtain ⟨f, rfl⟩ :=
      (TensorIdeal.negligible k C).quotientFunctor_map_surjective (𝟙_ C) (𝟙_ C) f'
    obtain ⟨a, rfl⟩ := (IsAdditiveSpherical.algebraMap_bijective (k := k) (C := C)).2 f
    refine ⟨a, ?_⟩
    have h1 : algebraMap k (End (𝟙_ C)) a = a • 𝟙 (𝟙_ C) := Algebra.algebraMap_eq_smul_one a
    rw [hmap, ← Functor.map_smul]
    exact congrArg _ h1.symm

/-- The quotient of an additive spherical category by its negligible morphisms is an additive
spherical category. -/
theorem negligible_quotient : IsAdditiveSpherical k (TensorIdeal.negligible k C).Quotient :=
  { toIsSpherical := (TensorIdeal.negligible k C).quotient_isSpherical
    algebraMap_bijective := negligible_quotient_algebraMap_bijective k C
    finite_hom :=
      haveI := fun X Y : C => IsAdditiveSpherical.finite_hom (k := k) X Y
      (TensorIdeal.negligible k C).quotient_finite_hom }

/-- The quotient of an additive spherical category by its negligible morphisms is
non-degenerate. -/
theorem negligible_quotient_isNonDegenerate :
    IsNonDegenerate (TensorIdeal.negligible k C).Quotient := by
  have key : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X),
      leftTrace ((TensorIdeal.negligible k C).quotientFunctor.map f ≫
        (TensorIdeal.negligible k C).quotientFunctor.map g) = 0 → leftTrace (f ≫ g) = 0 := by
    intro X Y f g h
    refine eq_zero_of_mem_negligible_tensorUnit k C
      (((TensorIdeal.negligible k C).quotientFunctor_map_eq_zero_iff _).1 ?_)
    rw [(TensorIdeal.negligible k C).quotientFunctor_map_leftTrace, Functor.map_comp]
    exact h
  intro X Y
  constructor
  · intro f hf
    obtain ⟨f, rfl⟩ := (TensorIdeal.negligible k C).quotientFunctor_map_surjective X.as Y.as f
    exact ((TensorIdeal.negligible k C).quotientFunctor_map_eq_zero_iff f).2
      ((TensorIdeal.mem_negligible_iff_forall_leftTrace_comp_eq_zero f).2 fun g =>
        key f g (hf ((TensorIdeal.negligible k C).quotientFunctor.map g)))
  · intro g hg
    obtain ⟨g, rfl⟩ := (TensorIdeal.negligible k C).quotientFunctor_map_surjective Y.as X.as g
    refine ((TensorIdeal.negligible k C).quotientFunctor_map_eq_zero_iff g).2
      ((TensorIdeal.mem_negligible_iff_forall_leftTrace_comp_eq_zero g).2 fun f => ?_)
    rw [leftTrace_comp_comm]
    exact key f g (hg ((TensorIdeal.negligible k C).quotientFunctor.map f))

end IsAdditiveSpherical

/-! ### Non-degeneracy and the right trace -/

section RightTrace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

attribute [local instance] leftDualPairing in
/-- The left trace of an endomorphism is the right trace of its mate, an endomorphism of the
dual object. -/
theorem PivotalCategoryB.leftTrace_eq_rightTrace_rightAdjointMate {X : C} (f : X ⟶ X) :
    leftTrace f = rightTrace (fᘁ) := by
  rw [leftTrace_eq, rightTrace_eq, ← Pivotal.rightTrace_rightMate X (Xᘁ : C) f]
  exact Pivotal.rightTrace_eq_of_matesAgree (Xᘁ : C) X ((Xᘁ : C)ᘁ : C)
    (matesAgree_id_rightDual X) _

variable [Preadditive C] [MonoidalPreadditive C]

/-- If the left trace pairing detects every non-zero morphism of a pivotal category with
additive tensor product, then so does the right trace pairing. -/
theorem PivotalCategoryB.eq_zero_of_forall_rightTrace_comp_eq_zero
    (h : ∀ (X Y : C) (f : X ⟶ Y), (∀ g : Y ⟶ X, leftTrace (f ≫ g) = 0) → f = 0)
    {X Y : C} (f : X ⟶ Y) (hf : ∀ g : Y ⟶ X, rightTrace (f ≫ g) = 0) : f = 0 := by
  have h1 : fᘁ = 0 := by
    refine h _ _ (fᘁ) fun g' => ?_
    rw [leftTrace_eq_rightTrace_rightAdjointMate, comp_rightAdjointMate,
      ← pivotalIso_inv_comp_comp f, ← Category.assoc, rightTrace_comp_comm]
    have := hf ((pivotalIso Y).hom ≫ g'ᘁ ≫ (pivotalIso X).inv)
    simpa only [Category.assoc] using this
  have h2 : f ≫ (pivotalIso Y).hom = 0 := by
    rw [pivotalIso_naturality, h1]
    simp [rightAdjointMate]
  rw [← cancel_mono (pivotalIso Y).hom, h2, Limits.zero_comp]

/-- Non-degeneracy in one argument, for all pairs of objects, is enough: the trace pairing is
symmetric. -/
theorem isNonDegenerate_iff_forall_eq_zero :
    IsNonDegenerate C ↔
      ∀ (X Y : C) (f : X ⟶ Y), (∀ g : Y ⟶ X, leftTrace (f ≫ g) = 0) → f = 0 :=
  ⟨fun h X Y => (h X Y).1, fun h X Y => ⟨h X Y, fun g hg => h Y X g fun f => by
    rw [leftTrace_comp_comm]
    exact hg f⟩⟩

/-- Non-degeneracy may be tested with the right trace in the first argument. -/
theorem isNonDegenerate_iff_rightTrace_fst :
    IsNonDegenerate C ↔ ∀ X Y : C,
      (∀ f : X ⟶ Y, (∀ g : Y ⟶ X, rightTrace (f ≫ g) = 0) → f = 0) ∧
        (∀ g : Y ⟶ X, (∀ f : X ⟶ Y, leftTrace (f ≫ g) = 0) → g = 0) := by
  refine ⟨fun h X Y => ⟨fun f hf => eq_zero_of_forall_rightTrace_comp_eq_zero
    (isNonDegenerate_iff_forall_eq_zero.1 h) f hf, (h X Y).2⟩, fun h => ?_⟩
  refine isNonDegenerate_iff_forall_eq_zero.2 fun X Y f hf => (h Y X).2 f fun g => ?_
  rw [leftTrace_comp_comm]
  exact hf g

/-- Non-degeneracy may be tested with the right trace in the second argument. -/
theorem isNonDegenerate_iff_rightTrace_snd :
    IsNonDegenerate C ↔ ∀ X Y : C,
      (∀ f : X ⟶ Y, (∀ g : Y ⟶ X, leftTrace (f ≫ g) = 0) → f = 0) ∧
        (∀ g : Y ⟶ X, (∀ f : X ⟶ Y, rightTrace (f ≫ g) = 0) → g = 0) := by
  refine ⟨fun h X Y => ⟨(h X Y).1, fun g hg => eq_zero_of_forall_rightTrace_comp_eq_zero
    (isNonDegenerate_iff_forall_eq_zero.1 h) g fun f => ?_⟩,
    fun h => isNonDegenerate_iff_forall_eq_zero.2 fun X Y => (h X Y).1⟩
  rw [rightTrace_comp_comm]
  exact hg f

end RightTrace

/-! ### The negligible morphisms of the left and of the right trace -/

section Sides

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- Every morphism between right duals is a mate: the mate of
`(pivotalIso Y).hom ≫ gᘁ ≫ (pivotalIso X).inv` is `g`. -/
theorem PivotalCategoryB.rightAdjointMate_pivotalIso_comp {X Y : C}
    (g : (Xᘁ : C) ⟶ (Yᘁ : C)) :
    ((pivotalIso Y).hom ≫ gᘁ ≫ (pivotalIso X).inv)ᘁ = g := by
  have h1 : ((pivotalIso X).inv)ᘁ ≫ (pivotalIso (Xᘁ : C)).inv = 𝟙 _ := by
    have e : ((pivotalIso X).hom)ᘁ = (pivotalIso (Xᘁ : C)).inv := by
      rw [← cancel_epi (pivotalIso (Xᘁ : C)).hom, pivotalIso_rightDual_hom_comp,
        Iso.hom_inv_id]
    rw [← e, ← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id]
  rw [comp_rightAdjointMate, comp_rightAdjointMate, ← pivotalIso_inv_comp_comp g]
  simp only [Category.assoc]
  rw [pivotalIso_rightDual_hom_comp, Category.comp_id, reassoc_of% h1]

variable [Preadditive C]

/-- If the right trace pairing of `f` with every morphism in the opposite direction vanishes,
then so does the left trace pairing of its mate. -/
theorem PivotalCategoryB.leftTrace_rightAdjointMate_comp_eq_zero {X Y : C} {f : X ⟶ Y}
    (hf : ∀ g : Y ⟶ X, rightTrace (f ≫ g) = 0) (g' : (Xᘁ : C) ⟶ (Yᘁ : C)) :
    leftTrace (fᘁ ≫ g') = 0 := by
  rw [leftTrace_eq_rightTrace_rightAdjointMate, comp_rightAdjointMate,
    ← pivotalIso_inv_comp_comp f, ← Category.assoc, rightTrace_comp_comm]
  have := hf ((pivotalIso Y).hom ≫ g'ᘁ ≫ (pivotalIso X).inv)
  simpa only [Category.assoc] using this

/-- If the left trace pairing of `f` with every morphism in the opposite direction vanishes,
then so does the right trace pairing of its mate. -/
theorem PivotalCategoryB.rightTrace_rightAdjointMate_comp_eq_zero {X Y : C} {f : X ⟶ Y}
    (hf : ∀ g : Y ⟶ X, leftTrace (f ≫ g) = 0) (g' : (Xᘁ : C) ⟶ (Yᘁ : C)) :
    rightTrace (fᘁ ≫ g') = 0 := by
  rw [← rightAdjointMate_pivotalIso_comp g', ← comp_rightAdjointMate,
    ← leftTrace_eq_rightTrace_rightAdjointMate, leftTrace_comp_comm]
  exact hf _

variable {k : Type w} [Field k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

namespace TensorIdeal

omit [PivotalCategoryB C] in
/-- The mate of a member of a tensor ideal is a member. -/
theorem rightAdjointMate_mem (J : TensorIdeal k C) {X Y : C} {f : X ⟶ Y}
    (hf : f ∈ J.hom X Y) : fᘁ ∈ J.hom (Yᘁ : C) (Xᘁ : C) := by
  dsimp only [rightAdjointMate]
  exact J.comp_mem_left _ (J.comp_mem_left _
    (J.comp_mem_right (J.whiskerLeft_mem _ (J.whiskerRight_mem hf _)) _))

/-- A morphism whose double mate is a member of a tensor ideal is a member. -/
theorem mem_of_rightAdjointMate_rightAdjointMate_mem (J : TensorIdeal k C) {X Y : C}
    {f : X ⟶ Y} (hf : (fᘁ)ᘁ ∈ J.hom _ _) : f ∈ J.hom X Y := by
  have e : f = (pivotalIso X).hom ≫ (fᘁ)ᘁ ≫ (pivotalIso Y).inv := by
    rw [← Category.assoc, ← pivotalIso_naturality, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [e]
  exact J.comp_mem_left _ (J.comp_mem_right hf _)

/-- If the members of a tensor ideal are the morphisms whose left trace pairing with every
morphism in the opposite direction vanishes, they are also the morphisms whose right trace
pairing with every morphism in the opposite direction vanishes. -/
theorem forall_mem_iff_rightTrace_of_forall_mem_iff_leftTrace (J : TensorIdeal k C)
    (hJ : ∀ (X Y : C) (f : X ⟶ Y),
      f ∈ J.hom X Y ↔ ∀ g : Y ⟶ X, leftTrace (f ≫ g) = 0)
    (X Y : C) (f : X ⟶ Y) : f ∈ J.hom X Y ↔ ∀ g : Y ⟶ X, rightTrace (f ≫ g) = 0 := by
  have key : ∀ (X Y : C) (f : X ⟶ Y), f ∈ J.hom X Y → ∀ g : Y ⟶ X, rightTrace (f ≫ g) = 0 := by
    intro X Y f hf g
    have h1 := (hJ _ _ _).1 (J.whiskerRight_mem (J.comp_mem_right hf g) (Xᘁ : C))
      (((pivotalIso X).hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) ≫ η_ X (Xᘁ : C))
    rw [← Category.assoc, leftTrace_comp_comm, leftTrace_unit, dim_unit, Category.id_comp] at h1
    rw [← h1]
    dsimp only [rightTrace]
    rw [comp_whiskerRight, Category.assoc]
  refine ⟨key X Y f, fun hf => ?_⟩
  refine J.mem_of_rightAdjointMate_rightAdjointMate_mem ((hJ _ _ _).2 fun g => ?_)
  exact leftTrace_rightAdjointMate_comp_eq_zero
    (key _ _ _ ((hJ _ _ _).2 fun g' => leftTrace_rightAdjointMate_comp_eq_zero hf g')) g

/-- If the members of a tensor ideal are the morphisms whose right trace pairing with every
morphism in the opposite direction vanishes, they are also the morphisms whose left trace
pairing with every morphism in the opposite direction vanishes. -/
theorem forall_mem_iff_leftTrace_of_forall_mem_iff_rightTrace (J : TensorIdeal k C)
    (hJ : ∀ (X Y : C) (f : X ⟶ Y),
      f ∈ J.hom X Y ↔ ∀ g : Y ⟶ X, rightTrace (f ≫ g) = 0)
    (X Y : C) (f : X ⟶ Y) : f ∈ J.hom X Y ↔ ∀ g : Y ⟶ X, leftTrace (f ≫ g) = 0 := by
  refine ⟨fun hf g => ?_, fun hf => ?_⟩
  · rw [leftTrace_eq_rightTrace_rightAdjointMate, comp_rightAdjointMate, rightTrace_comp_comm]
    exact (hJ _ _ _).1 (J.rightAdjointMate_mem hf) _
  · exact J.mem_of_rightAdjointMate_rightAdjointMate_mem (J.rightAdjointMate_mem
      ((hJ _ _ _).2 fun g' => rightTrace_rightAdjointMate_comp_eq_zero hf g'))

/-- The left and the right trace define the same negligible morphisms as soon as those of one
of them form a tensor ideal: a tensor ideal has as members the morphisms with vanishing left
trace pairing exactly when it has as members those with vanishing right trace pairing. -/
theorem forall_mem_iff_leftTrace_iff_forall_mem_iff_rightTrace (J : TensorIdeal k C) :
    (∀ (X Y : C) (f : X ⟶ Y), f ∈ J.hom X Y ↔ ∀ g : Y ⟶ X, leftTrace (f ≫ g) = 0) ↔
      ∀ (X Y : C) (f : X ⟶ Y), f ∈ J.hom X Y ↔ ∀ g : Y ⟶ X, rightTrace (f ≫ g) = 0 :=
  ⟨J.forall_mem_iff_rightTrace_of_forall_mem_iff_leftTrace,
    J.forall_mem_iff_leftTrace_of_forall_mem_iff_rightTrace⟩

end TensorIdeal

end Sides

end CategoryTheory
