/-
Comparison of two presentations of tensor categories, bimodule categories and centered
structures in the presentable setting.
-/
import Canon.CategoryTheory.Monoidal.Braided.BrTens
import Canon.PrTensor.Centered

/-!
# Two presentations of the cells of the presentable Morita theory

The library has tensor categories in the presentable setting twice: as an object
`C : CategoryTheory.Pr k` with `CategoryTheory.Pr.IsTensorCategory k C`, with bimodule
categories `CategoryTheory.Pr.BimoduleCategory` and centered structures
`CategoryTheory.Pr.CenteredStructure`; and as a category with `PrTensor.IsPrTensor`, with
bimodule categories `PrTensor.BimodCatB` and centered bimodule categories
`PrTensor.CenteredBimod`. The lemmas here pass from one to the other.

* `PrTensorLemmas.isTensorCategory_of_isPrTensor`,
  `PrTensorLemmas.monoidalPreadditive_of_isTensorCategory`,
  `PrTensorLemmas.monoidalLinear_of_isTensorCategory`: the two notions of tensor category.
* `PrTensorLemmas.isBilinearCocontinuous_of_isCocontinuousBilinear` and its converse: the two
  notions of a functor cocontinuous and linear in each variable.
* `PrTensorLemmas.bimoduleActionOfBimoduleCategory`,
  `PrTensorLemmas.bimoduleCategoryOfBimoduleAction`: the two notions of bimodule category.
* `PrTensorLemmas.centeredStructure_naturality`, `PrTensorLemmas.centering_naturality_left`,
  `PrTensorLemmas.centering_naturality_right`: naturality of a centered structure in both
  variables at once, or in one at a time.
-/

universe w v u v₁ u₁

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Pr

open scoped MonoidalLeftAction MonoidalRightAction

section Tensor

variable {k : Type w} [CommRing k] (C : Pr.{w, v, u} k) [MonoidalCategory C]
  [IsTensorCategory k C]

/-- The tensor product of a tensor category in `Pr` is additive in each variable. -/
theorem monoidalPreadditive_of_isTensorCategory : MonoidalPreadditive C where
  whiskerLeft_zero := fun {x} {y z} => by
    obtain ⟨_, _, _⟩ := (IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := C)).1 x
    exact ((curriedTensor C).obj x).map_zero y z
  zero_whiskerRight := fun {x} {y z} => by
    obtain ⟨_, _, _⟩ := (IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := C)).2 x
    exact ((curriedTensor C).flip.obj x).map_zero y z
  whiskerLeft_add := fun {x} {y z} f g => by
    obtain ⟨_, _, _⟩ := (IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := C)).1 x
    exact ((curriedTensor C).obj x).map_add
  add_whiskerRight := fun {x} {y z} f g => by
    obtain ⟨_, _, _⟩ := (IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := C)).2 x
    exact ((curriedTensor C).flip.obj x).map_add

/-- The tensor product of a tensor category in `Pr` is linear in each variable. -/
theorem monoidalLinear_of_isTensorCategory :
    letI := monoidalPreadditive_of_isTensorCategory (k := k) C
    MonoidalLinear k C :=
  letI := monoidalPreadditive_of_isTensorCategory (k := k) C
  { whiskerLeft_smul := fun x {y z} r f => by
      obtain ⟨_, _, _⟩ := (IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := C)).1 x
      exact ((curriedTensor C).obj x).map_smul r f
    smul_whiskerRight := fun r {y z} f x => by
      obtain ⟨_, _, _⟩ := (IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := C)).2 x
      exact ((curriedTensor C).flip.obj x).map_smul r f }

/-- In a tensor category in `Pr` the product of an object with a zero object is a zero
object. -/
theorem isZero_tensor_right_of_isTensorCategory (x : C) {z : C} (hz : IsZero z) :
    IsZero (x ⊗ z) := by
  obtain ⟨_, _, _⟩ := (IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := C)).1 x
  exact ((curriedTensor C).obj x).map_isZero hz

/-- In a tensor category in `Pr` the product of a zero object with an object is a zero
object. -/
theorem isZero_tensor_left_of_isTensorCategory {z : C} (hz : IsZero z) (x : C) :
    IsZero (z ⊗ x) := by
  obtain ⟨_, _, _⟩ := (IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := C)).2 x
  exact ((curriedTensor C).flip.obj x).map_isZero hz

end Tensor

section Comparison

variable {k : Type u} [Field k]

/-- A tensor category of the presentable setting in the sense of `PrTensor.IsPrTensor` is a
tensor category in `Pr`. -/
theorem isTensorCategory_of_isPrTensor (C : Type (u + 1)) [Category.{u} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] (h : PrTensor.IsPrTensor k C) :
    letI := h.locallyPresentable
    IsTensorCategory k (⟨C⟩ : Pr.{u, u, u + 1} k) :=
  letI := h.locallyPresentable
  letI := h.monoidalPreadditiveB
  letI := h.monoidalLinear
  ⟨⟨fun x => ⟨inferInstanceAs (tensorLeft x).Additive,
      inferInstanceAs ((tensorLeft x).Linear k), h.preservesColimits_tensorLeft x⟩,
    fun y => ⟨inferInstanceAs (tensorRight y).Additive,
      inferInstanceAs ((tensorRight y).Linear k), h.preservesColimits_tensorRight y⟩⟩⟩

/-- A functor of two variables that is cocontinuous and linear in each variable in the sense
of `PrTensor.IsCocontinuousBilinear` is so in the sense of `Pr.IsBilinearCocontinuous`. -/
theorem isBilinearCocontinuous_of_isCocontinuousBilinear {C D E : Pr.{u, u, u + 1} k}
    (F : C ⥤ D ⥤ E) (h : PrTensor.IsCocontinuousBilinear k F) : IsBilinearCocontinuous k F :=
  ⟨fun a => ⟨(h.1 a).1, (h.1 a).2.1, (h.1 a).2.2⟩,
    fun b => ⟨(h.2 b).1, (h.2 b).2.1, (h.2 b).2.2⟩⟩

/-- A functor of two variables that is cocontinuous and linear in each variable in the sense
of `Pr.IsBilinearCocontinuous` is so in the sense of `PrTensor.IsCocontinuousBilinear`. -/
theorem isCocontinuousBilinear_of_isBilinearCocontinuous {C D E : Pr.{u, u, u + 1} k}
    (F : C ⥤ D ⥤ E) (h : IsBilinearCocontinuous k F) : PrTensor.IsCocontinuousBilinear k F :=
  ⟨fun a => by
      obtain ⟨h₁, h₂, h₃⟩ := h.1 a
      exact ⟨h₁, h₂, h₃⟩,
    fun b => by
      obtain ⟨h₁, h₂, h₃⟩ := h.2 b
      exact ⟨h₁, h₂, h₃⟩⟩

end Comparison

section Bimodule

variable (C D M : Type u) [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] [Category.{v} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]

/-- A bimodule category in the sense of `TensorCat.BimoduleCategory`, as a bimodule action:
the same middle associator. -/
@[instance_reducible]
def bimoduleActionOfBimoduleCategory [TensorCat.BimoduleCategory C D M] :
    MonoidalCategory.BimoduleAction C D M where
  middleAssoc := TensorCat.BimoduleCategory.middleAssocIso
  middleAssoc_naturality_left f m b := by
    simpa using TensorCat.BimoduleCategory.middleAssocIso_hom_naturality f (𝟙 m) (𝟙 b)
  middleAssoc_naturality_mid a _ _ g b := by
    simpa using TensorCat.BimoduleCategory.middleAssocIso_hom_naturality (𝟙 a) g (𝟙 b)
  middleAssoc_naturality_right a m _ _ h := by
    simpa using TensorCat.BimoduleCategory.middleAssocIso_hom_naturality (𝟙 a) (𝟙 m) h
  pentagon_left a a' m b := (TensorCat.BimoduleCategory.pentagon_left a a' m b).symm
  pentagon_right := TensorCat.BimoduleCategory.pentagon_right
  triangle_left := TensorCat.BimoduleCategory.triangle_left
  triangle_right := TensorCat.BimoduleCategory.triangle_right

/-- A bimodule action, as a bimodule category in the sense of `TensorCat.BimoduleCategory`:
the same middle associator. -/
@[instance_reducible]
def bimoduleCategoryOfBimoduleAction [MonoidalCategory.BimoduleAction C D M] :
    TensorCat.BimoduleCategory C D M where
  middleAssocIso := BimoduleAction.middleAssoc
  middleAssocIso_hom_naturality {c c' m m' d d'} f g h := by
    rw [MonoidalLeftAction.actionHom_def f g, MonoidalRightAction.actionHom_def _ h,
      MonoidalRightAction.actionHom_def g h, MonoidalLeftAction.actionHom_def f,
      MonoidalRightAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_comp,
      Category.assoc, Category.assoc, BimoduleAction.middleAssoc_naturality_right,
      ← Category.assoc ((c' ⊴ₗ g) ⊵ᵣ d), BimoduleAction.middleAssoc_naturality_mid,
      Category.assoc, ← Category.assoc ((f ⊵ₗ m) ⊵ᵣ d),
      BimoduleAction.middleAssoc_naturality_left, Category.assoc]
  pentagon_left a a' m b := (BimoduleAction.pentagon_left a a' m b).symm
  pentagon_right := BimoduleAction.pentagon_right
  triangle_left := BimoduleAction.triangle_left
  triangle_right := BimoduleAction.triangle_right

end Bimodule

section Centered

variable {k : Type u} [Field k]

/-- A centered structure in the sense of `Pr.CenteredStructure` is natural in both variables
at once. -/
theorem centeredStructure_naturality {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
    {C D M : Pr.{u, u, u + 1} k} [MonoidalCategory C] [IsTensorCategory k C]
    [MonoidalCategory D] [IsTensorCategory k D] {F : X ⥤ Center C} [F.Monoidal]
    {G : X ⥤ Center D} [G.Monoidal] [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [BimoduleCategory C D M] (s : CenteredStructure F G M) {x x' : X} {m m' : M} (f : x ⟶ x')
    (g : m ⟶ m') :
    ((F.map f).f ⊙ₗₘ g) ≫ (s.η x' m').hom = (s.η x m).hom ≫ (g ⊙ᵣₘ (G.map f).f) := by
  rw [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def, Category.assoc,
    s.naturality_right x' g, ← Category.assoc, s.naturality_left f m, Category.assoc,
    MonoidalRightAction.action_exchange]

variable {A B : PrTensor.BrTensCat k} {C D : PrTensor.CentralAlg A B}

/-- The centered structure of a centered bimodule category is natural in the pair. -/
theorem centering_naturality_left (M : PrTensor.CenteredBimod C D)
    {p p' : A.carrier × B.bop.carrier} (f : p ⟶ p') (m : M.carrier) :
    (C.functor.map f).f ⊵ₗ m ≫ (M.centering p' m).hom =
      (M.centering p m).hom ≫ m ⊴ᵣ (D.functor.map f).f := by
  simpa using M.centering_naturality f (𝟙 m)

/-- The centered structure of a centered bimodule category is natural in the object of the
bimodule category. -/
theorem centering_naturality_right (M : PrTensor.CenteredBimod C D)
    (p : A.carrier × B.bop.carrier) {m m' : M.carrier} (g : m ⟶ m') :
    (C.functor.obj p).1 ⊴ₗ g ≫ (M.centering p m').hom =
      (M.centering p m).hom ≫ g ⊵ᵣ (D.functor.obj p).1 := by
  simpa using M.centering_naturality (𝟙 p) g

end Centered

end PrTensorLemmas
