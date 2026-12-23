/-
Fusion 2-categories are the prefusion 2-categories with direct sums in which separable monads split.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.TwoCategory
import Canon.Lemmas.Bicategory.Presemisimple.SimpleIdentity
import Canon.Lemmas.Bicategory.Semistrict.Dimension
import Canon.Lemmas.Bicategory.SignDeloopSemistrict
import Canon.Lemmas.HigherFusion.Suspension.Presemisimple

/-!
# Fusion and prefusion 2-categories

Prefusion 2-categories are defined on semistrict monoidal 2-categories, fusion 2-categories on
monoidal 2-categories.  When the two structures have the same unit object and the same tensor
products with an object, they have the same duals and are linear together.  So over an algebraically
closed field such a 2-category is a fusion 2-category exactly when it is a prefusion 2-category
which has direct sums and in which separable monads split.

## Main definitions and results

* `SharedLemmasB.FusionTwoCategories.SameTensor`: the two structures have the same tensor product.
* `SharedLemmasB.FusionTwoCategories.sameTensor_sign`: an example.
* `SharedLemmasB.FusionTwoCategories.isFusionTwoCategory_iff`: fusion is prefusion with direct sums
  and splittings of separable monads.
-/

universe w' w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace SharedLemmasB.FusionTwoCategories

variable {B : Type u} [Bicategory.{w, v} B]

/-- The tensor product of two 2-morphisms is composed of tensor products with an identity. -/
theorem exists_tensorHom₂_eq (M : MonoidalBicategory B) {a b a' b' : B} (f g : a ⟶ b)
    (f' g' : a' ⟶ b') :
    ∃ (i : M.tensorHom f f' ⟶ M.tensorHom f (𝟙 a') ≫ M.tensorHom (𝟙 b) f')
      (j : M.tensorHom g (𝟙 a') ≫ M.tensorHom (𝟙 b) g' ⟶ M.tensorHom g g'),
      ∀ (η : f ⟶ g) (θ : f' ⟶ g'), M.tensorHom₂ η θ =
        i ≫ M.tensorHom₂ η (𝟙 (𝟙 a')) ▷ M.tensorHom (𝟙 b) f' ≫
          M.tensorHom g (𝟙 a') ◁ M.tensorHom₂ (𝟙 (𝟙 b)) θ ≫ j := by
  refine ⟨M.tensor.map₂ (f := f ×ₘ f') (g := (f ×ₘ 𝟙 a') ≫ (𝟙 b ×ₘ f'))
      ((ρ_ f).inv ×ₘ (λ_ f').inv) ≫ (M.tensor.mapComp (f ×ₘ 𝟙 a') (𝟙 b ×ₘ f')).hom,
    (M.tensor.mapComp (g ×ₘ 𝟙 a') (𝟙 b ×ₘ g')).inv ≫
      M.tensor.map₂ (f := (g ×ₘ 𝟙 a') ≫ (𝟙 b ×ₘ g')) (g := g ×ₘ g')
        ((ρ_ g).hom ×ₘ (λ_ g').hom), fun η θ => ?_⟩
  have h₁ := M.tensor.map₂_whisker_right (f := f ×ₘ 𝟙 a') (g := g ×ₘ 𝟙 a') (η ×ₘ 𝟙 (𝟙 a'))
    (𝟙 b ×ₘ f')
  have h₂ := M.tensor.map₂_whisker_left (g ×ₘ 𝟙 a') (g := 𝟙 b ×ₘ f') (h := 𝟙 b ×ₘ g')
    (𝟙 (𝟙 b) ×ₘ θ)
  have h : (η ×ₘ θ : (f ×ₘ f') ⟶ (g ×ₘ g')) = ((ρ_ f).inv ×ₘ (λ_ f').inv) ≫
      ((η ×ₘ 𝟙 (𝟙 a') : (f ×ₘ 𝟙 a') ⟶ (g ×ₘ 𝟙 a')) ▷ (𝟙 b ×ₘ f')) ≫
      ((g ×ₘ 𝟙 a') ◁ (𝟙 (𝟙 b) ×ₘ θ : (𝟙 b ×ₘ f') ⟶ (𝟙 b ×ₘ g'))) ≫
      ((ρ_ g).hom ×ₘ (λ_ g').hom) := Prod.ext (by simp) (by simp)
  have h' := congrArg M.tensor.map₂ h
  rw [M.tensor.map₂_comp, M.tensor.map₂_comp, M.tensor.map₂_comp, h₁, h₂] at h'
  refine h'.trans ?_
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

variable [Bicategory.Strict B]

/-- The monoidal structures `M'`, in semistrict form, and `M` on one strict 2-category have the same
unit object and the same tensor products `A ⊗ -` and `- ⊗ A` of objects, 1-morphisms and
2-morphisms. -/
structure SameTensor (M' : SemistrictMonoidal B) (M : MonoidalBicategory B) : Prop where
  tensorUnit : M'.tensorUnit = M.tensorUnit.unit
  tensorObj (A X : B) : M'.tensorObj A X = M.tensorObj A X
  tensorLeft_obj (A : B) {X Y : B} (f : X ⟶ Y) :
    HEq ((M'.tensorLeft A).obj f) (M.tensorHom (𝟙 A) f)
  tensorRight_obj (A : B) {X Y : B} (f : X ⟶ Y) :
    HEq ((M'.tensorRight A).obj f) (M.tensorHom f (𝟙 A))
  tensorLeft_map (A : B) {X Y : B} {f g : X ⟶ Y} (α : f ⟶ g) :
    HEq ((M'.tensorLeft A).map α) (M.tensorHom₂ (𝟙 (𝟙 A)) α)
  tensorRight_map (A : B) {X Y : B} {f g : X ⟶ Y} (α : f ⟶ g) :
    HEq ((M'.tensorRight A).map α) (M.tensorHom₂ α (𝟙 (𝟙 A)))

/-- The two monoidal structures of the sign 2-category have the same tensor product. -/
theorem sameTensor_sign : SameTensor SignDeloop.semistrict SignDeloop.monoidal :=
  ⟨rfl, fun _ _ => rfl, fun _ _ _ _ => HEq.rfl, fun _ _ _ _ => HEq.rfl,
    fun _ _ _ _ _ _ => HEq.rfl, fun _ _ _ _ _ _ => HEq.rfl⟩

variable {M' : SemistrictMonoidal B} {M : MonoidalBicategory B}

/-- Right duals are the same for the two structures. -/
theorem isRightDual_iff (h : SameTensor M' M)
    (hG : IsGrayMonoid M.toTensorAssociator M.pentagonator M.twoUnitors) (A A' : B) :
    M'.IsRightDual A A' ↔ ∃ P : M.DualPair, P.left = A ∧ P.right = A' := by
  obtain ⟨hU, hO, hL, hR, _, _⟩ := h
  rcases M' with ⟨tensorObj, tensorUnit, tensorLeft, tensorRight, hl₁, hl₂, hl₃, hl₄, hr₁, hr₂,
    hr₃, hr₄, hul, hur, ha, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only at hU hO hL hR
  subst hU
  obtain rfl : tensorObj = fun A X => M.tensorObj A X := funext fun A => funext fun X => hO A X
  simp only [heq_eq_eq] at hL hR
  have hl (e : M.tensorObj A A' ⟶ M.tensorUnit.unit) (i : M.tensorUnit.unit ⟶ M.tensorObj A' A) :
      eqToHom (hur A).symm ≫ (tensorLeft A).obj i ≫ eqToHom (ha A A' A).symm ≫
        (tensorRight A).obj e ≫ eqToHom (hul A) = M.leftCuspPath e i := by
    rw [hL, hR]
    dsimp only [MonoidalBicategory.leftCuspPath]
    rw [hG.lApp, hG.assocInvApp, hG.rInvApp]
    rfl
  have hr (e : M.tensorObj A A' ⟶ M.tensorUnit.unit) (i : M.tensorUnit.unit ⟶ M.tensorObj A' A) :
      eqToHom (hul A').symm ≫ (tensorRight A').obj i ≫ eqToHom (ha A' A A') ≫
        (tensorLeft A').obj e ≫ eqToHom (hur A') = M.rightCuspPath e i := by
    rw [hL, hR]
    dsimp only [MonoidalBicategory.rightCuspPath]
    rw [hG.rApp, hG.assocApp, hG.lInvApp]
    rfl
  constructor
  · rintro ⟨e, i, ⟨α⟩, ⟨β⟩⟩
    exact ⟨⟨A, A', e, i, eqToIso (hl e i).symm ≪≫ α, eqToIso (hr e i).symm ≪≫ β.symm⟩, rfl, rfl⟩
  · rintro ⟨P, rfl, rfl⟩
    exact ⟨P.ev, P.coev, ⟨eqToIso (hl _ _) ≪≫ P.cuspLeft⟩,
      ⟨P.cuspRight.symm ≪≫ eqToIso (hr _ _).symm⟩⟩

variable {k : Type w'} [Field k] [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]

omit [Bicategory.Strict B] in
/-- An equation between linear combinations of 2-morphisms, along equalities of 1-morphisms. -/
theorem eq_add_smul_iff {X X' Y Y' : B} (hX : X = X') (hY : Y = Y') {f g : X ⟶ Y}
    {f' g' : X' ⟶ Y'} (hf : HEq f f') (hg : HEq g g') {α β γ : f ⟶ g} {α' β' γ' : f' ⟶ g'}
    (hα : HEq α α') (hβ : HEq β β') (hγ : HEq γ γ') (r : k) :
    γ = α + r • β ↔ γ' = α' + r • β' := by
  subst hX hY hf hg hα hβ hγ
  rfl

/-- The tensor products with an object are linear for `M'` when they are for `M`, and conversely. -/
theorem isLinear_iff (h : SameTensor M' M) : M.IsLinear k ↔ LocallyLinear k B ∧
    ∀ (A : B) {X Y : B} {f g : X ⟶ Y} (α β : f ⟶ g) (r : k),
      (M'.tensorLeft A).map (α + r • β) = (M'.tensorLeft A).map α + r • (M'.tensorLeft A).map β ∧
      (M'.tensorRight A).map (α + r • β) =
        (M'.tensorRight A).map α + r • (M'.tensorRight A).map β := by
  have hl (A : B) {X Y : B} {f g : X ⟶ Y} (α β : f ⟶ g) (r : k) :=
    eq_add_smul_iff (h.tensorObj A X) (h.tensorObj A Y) (h.tensorLeft_obj A f)
      (h.tensorLeft_obj A g) (h.tensorLeft_map A α) (h.tensorLeft_map A β)
      (h.tensorLeft_map A (α + r • β)) r
  have hr (A : B) {X Y : B} {f g : X ⟶ Y} (α β : f ⟶ g) (r : k) :=
    eq_add_smul_iff (h.tensorObj X A) (h.tensorObj Y A) (h.tensorRight_obj A f)
      (h.tensorRight_obj A g) (h.tensorRight_map A α) (h.tensorRight_map A β)
      (h.tensorRight_map A (α + r • β)) r
  simp only [hl, hr]
  refine ⟨fun H => ⟨H.toLocallyLinear, fun A X Y f g α β r =>
    ⟨H.map₂_add_smul_right _ α β r, H.map₂_add_smul_left α β _ r⟩⟩, fun ⟨H, H'⟩ =>
    { toLocallyLinear := H
      map₂_add_smul_right := fun {a b a' b'} {f g f' g'} η θ θ' c => ?_
      map₂_add_smul_left := fun {a b a' b'} {f g f' g'} η η' θ c => ?_ }⟩
  · obtain ⟨i, j, hij⟩ := exists_tensorHom₂_eq M f g f' g'
    simp only [hij, (H' _ _ _ _).1, LocallyLinear.whiskerLeft_add (k := k),
      LocallyLinear.whiskerLeft_smul, Preadditive.comp_add, Preadditive.add_comp,
      Linear.comp_smul, Linear.smul_comp]
  · obtain ⟨i, j, hij⟩ := exists_tensorHom₂_eq M f g f' g'
    simp only [hij, (H' _ _ _ _).2, LocallyLinear.add_whiskerRight (k := k),
      LocallyLinear.smul_whiskerRight, Preadditive.comp_add, Preadditive.add_comp,
      Linear.comp_smul, Linear.smul_comp]

omit [Bicategory.Strict B] in
/-- In a presemisimple 2-category the classes of simple objects are the classes of the objects with
a simple identity. -/
theorem finite_classes_iff [LocallyLinear k B] (h : Presemisimple k B) :
    Finite (Quot fun X Y : {X : B // IsSimple X} => Nonempty (Bicategory.Equivalence X.1 Y.1)) ↔
      Finite (Quot fun X Y : {X : B // Simple (𝟙 X)} =>
        Nonempty (Bicategory.Equivalence X.1 Y.1)) := by
  rw [show (fun X : B => Simple (𝟙 X)) = fun X => IsSimple X from
    funext fun X => propext ⟨fun _ => h.isSimple_of_simple_id, h.simple_id_of_isSimple⟩]

/-- Over an algebraically closed field a fusion 2-category is a prefusion 2-category which has
direct sums and in which separable monads split. -/
theorem isFusionTwoCategory_iff [IsAlgClosed k] (h : SameTensor M' M)
    (hG : IsGrayMonoid M.toTensorAssociator M.pentagonator M.twoUnitors) :
    IsFusionTwoCategory k M ↔
      M'.IsPrefusion k ∧ HasFiniteDirectSums B ∧ SeparableMonadsSplit B := by
  constructor
  · intro H
    obtain ⟨hl, ht⟩ := (isLinear_iff h).1 H.isLinear
    have hs := H.isFiniteSemisimpleTwoCategory
    have hp := HigherFusion.Suspension.presemisimple hs
    have hl₀ (A : B) {X Y : B} (f g : X ⟶ Y) : (M'.tensorLeft A).map (0 : f ⟶ g) = 0 := by
      simpa using (ht A (0 : f ⟶ g) 0 1).1
    have hr₀ (A : B) {X Y : B} (f g : X ⟶ Y) : (M'.tensorRight A).map (0 : f ⟶ g) = 0 := by
      simpa using (ht A (0 : f ⟶ g) 0 1).2
    refine ⟨⟨hl, hp, fun A X => ?_, (finite_classes_iff hp).2 hs.finite_equivalenceClasses,
      fun A X Y f g α β => ?_, fun A X Y f g r α => ?_, fun A X Y f g α β => ?_,
      fun A X Y f g r α => ?_, fun A => ?_, fun A => ?_, ?_⟩, hs.hasFiniteDirectSums,
      hs.separableMonadsSplit⟩
    · have hAX := hs.isFiniteSemisimple A X
      exact
        { toIsSemisimpleCategory := hAX.1
          finiteDimensional_hom := hAX.2.1
          finite_simpleClasses := hAX.finite_simpleClasses }
    · simpa using (ht A α β 1).1
    · simpa [hl₀] using (ht A 0 α r).1
    · simpa using (ht A α β 1).2
    · simpa [hr₀] using (ht A 0 α r).2
    · obtain ⟨P, hP⟩ := H.exists_rightDual A
      exact ⟨P.right, (isRightDual_iff h hG A P.right).2 ⟨P, hP, rfl⟩⟩
    · obtain ⟨P, hP⟩ := H.exists_leftDual A
      exact ⟨P.left, (isRightDual_iff h hG P.left A).2 ⟨P, rfl, hP⟩⟩
    · rw [h.tensorUnit]
      have := H.simple_unit
      exact hp.isSimple_of_simple_id
  · rintro ⟨H, hd, hsp⟩
    have hl := H.locallyLinear
    have hf := H.isFinitePresemisimple
    refine ⟨(isLinear_iff h).2 ⟨hl, fun A X Y f g α β r => ⟨?_, ?_⟩⟩,
      fun {_} => ⟨hf.isFiniteSemisimple, fun f => hf.presemisimple.2.1 f, hd, hsp,
        (finite_classes_iff hf.presemisimple).1 hf.finite_equivalenceClasses⟩,
      fun A => ?_, fun A => ?_, ?_⟩
    · rw [H.tensorLeft_map_add, H.tensorLeft_map_smul]
    · rw [H.tensorRight_map_add, H.tensorRight_map_smul]
    · obtain ⟨A', hA⟩ := H.exists_isRightDual A
      obtain ⟨P, hP, -⟩ := (isRightDual_iff h hG A A').1 hA
      exact ⟨P, hP⟩
    · obtain ⟨A', hA⟩ := H.exists_isLeftDual A
      obtain ⟨P, -, hP⟩ := (isRightDual_iff h hG A' A).1 hA
      exact ⟨P, hP⟩
    · rw [← h.tensorUnit]
      exact hf.presemisimple.simple_id_of_isSimple H.isSimple_tensorUnit

end SharedLemmasB.FusionTwoCategories
