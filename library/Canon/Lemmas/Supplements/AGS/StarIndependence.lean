import Canon.Lemmas.FurtherTheory.AGS.StarCharacter
import Canon.Lemmas.TensorCat.Unitarise.MonoidalEquivalence

/-!
# The `*` of the invariant elements does not depend on the adjoints

A braided fusion category may have several choices of adjoints that make it unitary.  Each gives the
matrices with entries in the graph algebra a `*`.  By Reutter's theorem two choices differ by
conjugation with automorphisms that are multiplicative for the tensor product, so on the invariant
elements, the matrices with one entry, the two `*` agree.

## Main results

* `Supplements.AGS.exists_dagger_eq_conj`: two unitary structures differ by a conjugation.
* `Supplements.AGS.isGraphStar_conj`: so do the `*` of the matrices.
* `Supplements.AGS.invariantStar_eq`: the `*` of the invariant elements are the same.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat
open _root_.AGS FurtherTheory.AGS

namespace Supplements.AGS

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C]

/-- **Unitary structures on a fusion category differ by a conjugation** with automorphisms of the
objects that are multiplicative for the tensor product. -/
theorem exists_dagger_eq_conj (d d' : DaggerCategory C) (hd : @IsUnitaryFusion C _ _ _ _ _ d)
    (hd' : @IsUnitaryFusion C _ _ _ _ _ d') :
    ∃ h : ∀ X : C, X ≅ X, (h (𝟙_ C)).hom = 𝟙 (𝟙_ C) ∧
      (∀ X Y, (h (X ⊗ Y)).hom = (h X).hom ⊗ₘ (h Y).hom) ∧
        (∀ X, d.dagger (h X).hom = (h X).hom) ∧
          ∀ {X Y : C} (f : X ⟶ Y), d'.dagger f = (h Y).inv ≫ d.dagger f ≫ (h X).hom := by
  have hc : @IsCStarFusion C _ _ _ _ _ d :=
    @IsCStarFusion.mk C _ _ _ _ _ d hd fun _ _ f => hd.exists_comp_dagger_eq f
  have hc' : @IsCStarFusion C _ _ _ _ _ d' :=
    @IsCStarFusion.mk C _ _ _ _ _ d' hd' fun _ _ f => hd'.exists_comp_dagger_eq f
  obtain ⟨G, _, -, -, -, i, hi, hG, hμ, hε⟩ :=
    @exists_iso_isUnitaryMonoidalFunctor_of_isEquivalence C _ _ _ _ _ d hc C _ _ _ _ _ d' hc'
      (𝟭 C) _ _ _ _
  have hnat : ∀ {X Y : C} (f : X ⟶ Y), f ≫ i.hom.app Y = i.hom.app X ≫ G.map f := fun f =>
    i.hom.naturality f
  let h : ∀ X : C, X ≅ X := fun X => i.app X ≪≫ d'.daggerIso (i.app X)
  have key : ∀ {X Y : C} (f : X ⟶ Y), d'.dagger f = (h Y).inv ≫ d.dagger f ≫ (h X).hom :=
    fun {X Y} f => by
      rw [Iso.eq_inv_comp]
      have e := congrArg d'.dagger (hnat f)
      rw [d'.dagger_comp, d'.dagger_comp, ← hG] at e
      show (i.hom.app Y ≫ d'.dagger (i.hom.app Y)) ≫ d'.dagger f =
        d.dagger f ≫ i.hom.app X ≫ d'.dagger (i.hom.app X)
      rw [Category.assoc, e, ← Category.assoc, ← hnat, Category.assoc]
  refine ⟨h, ?_, fun X Y => ?_, fun X => ?_, key⟩
  · have e : i.hom.app (𝟙_ C) = Functor.LaxMonoidal.ε G := (Category.id_comp _).symm.trans hi.unit
    show i.hom.app (𝟙_ C) ≫ d'.dagger (i.hom.app (𝟙_ C)) = _
    rw [e, hε, Functor.Monoidal.ε_η]
  · have e : i.hom.app (X ⊗ Y) = (i.hom.app X ⊗ₘ i.hom.app Y) ≫ Functor.LaxMonoidal.μ G X Y :=
      (Category.id_comp _).symm.trans (hi.tensor X Y)
    show i.hom.app (X ⊗ Y) ≫ d'.dagger (i.hom.app (X ⊗ Y)) = _
    rw [e, d'.dagger_comp, hμ, hd'.dagger_tensorHom, Category.assoc,
      Functor.Monoidal.μ_δ_assoc, tensorHom_comp_tensorHom]
    rfl
  · have e : d'.dagger (h X).hom = (h X).hom := by
      show d'.dagger (i.hom.app X ≫ d'.dagger (i.hom.app X)) = _
      rw [d'.dagger_comp, d'.dagger_dagger]
      rfl
    rw [key, Iso.inv_comp_eq] at e
    exact (cancel_mono (h X).hom).1 e

section Matrices

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [MonObj A] {X Y Z W : C}

/-- A map of the rows passes out of a product of matrices. -/
theorem comp_matrixMul (f : X ⟶ Y) (x : Y ⟶ Z ⊗ A) (y : Z ⟶ W ⊗ A) :
    matrixMul (f ≫ x) y = f ≫ matrixMul x y :=
  Category.assoc _ _ _

/-- A map of the columns passes out of a product of matrices. -/
theorem matrixMul_whiskerRight (x : X ⟶ Y ⊗ A) (y : Y ⟶ Z ⊗ A) (f : Z ⟶ W) :
    matrixMul x (y ≫ f ▷ A) = matrixMul x y ≫ f ▷ A := by
  rw [← mul_constMatrix, ← matrixMul_assoc, mul_constMatrix]

/-- In a product of matrices a map may be applied to the columns of the first or to the rows of the
second. -/
theorem whiskerRight_matrixMul (x : X ⟶ Y ⊗ A) (f : Y ⟶ Z) (y : Z ⟶ W ⊗ A) :
    matrixMul (x ≫ f ▷ A) y = matrixMul x (f ≫ y) := by
  rw [← mul_constMatrix, matrixMul_assoc, constMatrix_mul]

/-- A map of the columns of a constant matrix. -/
theorem constMatrix_whiskerRight (f : X ⟶ Y) (e : Y ⟶ Z) :
    constMatrix A f ≫ e ▷ A = constMatrix A (f ≫ e) := by
  simp only [constMatrix, Category.assoc, whisker_exchange, rightUnitor_inv_naturality_assoc,
    comp_whiskerRight]

/-- A map of the rows of a constant matrix. -/
theorem comp_constMatrix (f : X ⟶ Y) (e : Y ⟶ Z) :
    f ≫ constMatrix A e = constMatrix A (f ≫ e) := by
  simp only [constMatrix, Category.assoc]

end Matrices

section Natural

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {A : C}

/-- The matrices of a natural monodromy commute with the maps of the objects. -/
theorem comp_matrixOf {N : Monodromy A} (hN : IsNatural N) {V W : C} (f : V ⟶ W) :
    f ≫ matrixOf N W = matrixOf N V ≫ f ▷ A := by
  simp only [matrixOf, tensorLeftHomEquiv, Equiv.coe_fn_mk, Category.assoc]
  calc _ = (λ_ V).inv ≫ η_ W (Wᘁ : C) ▷ V ≫ (α_ _ _ _).hom ≫
        W ◁ ((Wᘁ : C) ◁ f ≫ matrixAt N W) := by
        rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
        simp only [tensor_whiskerLeft, Category.assoc, Iso.inv_hom_id_assoc,
          MonoidalCategory.whiskerLeft_comp]
    _ = (λ_ V).inv ≫ (η_ W (Wᘁ : C) ≫ W ◁ fᘁ) ▷ V ≫ (α_ _ _ _).hom ≫ W ◁ matrixAt N V := by
        rw [← hN]
        simp only [comp_whiskerRight, whisker_assoc, Category.assoc, Iso.inv_hom_id_assoc,
          MonoidalCategory.whiskerLeft_comp]
    _ = _ := by
        rw [coevaluation_comp_rightAdjointMate, whisker_exchange]
        simp only [comp_whiskerRight, Category.assoc, whiskerRight_tensor, Iso.hom_inv_id_assoc]

end Natural

variable [BraidedCategory C] [RightRigidCategory C] {κ : 𝟭 C ≅ 𝟭 C}
  {F : BraidedCategory.CoendAlgebra C} [∀ X : C, (tensorLeft X).IsLeftAdjoint] {g m : ℕ}

omit [IsFusion ℂ C] in
/-- **The `*` for one choice of adjoints is conjugate to the `*` for every other.** -/
theorem isGraphStar_conj {d d' : DaggerCategory C} {h : ∀ X : C, X ≅ X}
    (htensor : ∀ X Y, (h (X ⊗ Y)).hom = (h X).hom ⊗ₘ (h Y).hom)
    (hself : ∀ X, d.dagger (h X).hom = (h X).hom)
    (hdagger : ∀ {X Y : C} (f : X ⟶ Y), d'.dagger f = (h Y).inv ≫ d.dagger f ≫ (h X).hom)
    {s : ∀ X Y : C, (X ⟶ Y ⊗ (graphAlgebra F g m).X) → (Y ⟶ X ⊗ (graphAlgebra F g m).X)}
    (hs : @IsGraphStar C _ _ _ _ _ _ d κ F _ g m s) :
    @IsGraphStar C _ _ _ _ _ _ d' κ F _ g m fun X Y x =>
      (h Y).inv ≫ s X Y x ≫ (h X).hom ▷ (graphAlgebra F g m).X := by
  obtain ⟨hlin, hinv, hmul, hten, hc, hloop⟩ := hs
  let L := (graphAlgebra F g m).X
  have hself' : ∀ X, d.dagger (h X).inv = (h X).inv := fun X => by
    have e := congrArg d.dagger (h X).hom_inv_id
    rw [d.dagger_comp, hself, d.dagger_id] at e
    exact (Iso.comp_hom_eq_id _).1 e
  have left : ∀ {X Y Z : C} (f : X ⟶ Y) (x : Y ⟶ Z ⊗ L),
      s X Z (f ≫ x) = s Y Z x ≫ d.dagger f ▷ L := fun f x => by
    rw [← constMatrix_mul, hmul, hc, mul_constMatrix]
  have right : ∀ {X Y Z : C} (x : X ⟶ Y ⊗ L) (f : Y ⟶ Z),
      s X Z (x ≫ f ▷ L) = d.dagger f ≫ s X Y x := fun x f => by
    rw [← mul_constMatrix, hmul, hc, constMatrix_mul]
  refine ⟨fun X Y a x y => ?_, fun X Y x => ?_, fun X Y Z x y => ?_, fun W X Y x => ?_,
    fun X Y f => ?_, fun i V => ?_⟩ <;> beta_reduce
  · simp only [hlin, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
      Linear.comp_smul]
  · rw [left, right, hself, hself', hinv]
    simp
  · rw [hmul, comp_matrixMul, whiskerRight_matrixMul, Iso.hom_inv_id_assoc, matrixMul_whiskerRight]
  · have e : (h (W ⊗ Y)).inv = (h W).inv ⊗ₘ (h Y).inv :=
      (Iso.inv_eq_inv (h (W ⊗ Y)) (h W ⊗ᵢ h Y)).2 (htensor W Y)
    have e' : (h W).inv ▷ X ≫ ((h W).hom ⊗ₘ (h X).hom) = W ◁ (h X).hom := by
      rw [MonoidalCategory.tensorHom_def, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
        id_whiskerRight, Category.id_comp]
    rw [hten, e, htensor, MonoidalCategory.tensorHom_def', Category.assoc, Category.assoc,
      ← whisker_exchange_assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight, e']
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle]
  · rw [hc, constMatrix_whiskerRight, comp_constMatrix, hdagger]
  · have h1 : (h V).inv ≫ constMatrix L (𝟙 V) ≫ (h V).hom ▷ L = constMatrix L (𝟙 V) := by
      rw [constMatrix_whiskerRight, comp_constMatrix, Category.id_comp, Iso.inv_hom_id]
    have key : ∀ M : V ⟶ V ⊗ L, (∀ f : V ⟶ V, f ≫ M = M ≫ f ▷ L) →
        matrixMul M (s V V M) = constMatrix L (𝟙 V) ∧
          matrixMul (s V V M) M = constMatrix L (𝟙 V) →
        matrixMul M ((h V).inv ≫ s V V M ≫ (h V).hom ▷ L) = constMatrix L (𝟙 V) ∧
          matrixMul ((h V).inv ≫ s V V M ≫ (h V).hom ▷ L) M = constMatrix L (𝟙 V) :=
      fun M hM h' => by
        rw [← whiskerRight_matrixMul, ← hM, comp_matrixMul, comp_matrixMul, matrixMul_whiskerRight,
          whiskerRight_matrixMul, hM, matrixMul_whiskerRight, h'.1, h'.2, h1]
        exact ⟨rfl, rfl⟩
    exact key _ (comp_matrixOf (isNatural_loopMonodromy F κ (graphPattern g m) i)) (hloop i V)

/-- The `*` of the matrices is the same for every square root `κ` of the inverse twist. -/
theorem isGraphStar_root [DaggerCategory C] {κ' : 𝟭 C ≅ 𝟭 C} (hκ : κ ≪≫ κ = κ' ≪≫ κ')
    (h : IsModular ℂ (κ ≪≫ κ).symm)
    {s : ∀ X Y : C, (X ⟶ Y ⊗ (graphAlgebra F g m).X) → (Y ⟶ X ⊗ (graphAlgebra F g m).X)}
    (hs : IsGraphStar κ F g m s) : IsGraphStar κ' F g m s := by
  obtain ⟨hlin, hinv, hmul, hten, hc, hloop⟩ := hs
  refine ⟨hlin, hinv, hmul, hten, hc, fun i V => ?_⟩
  have : Finite (TensorCat.SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  have := Fintype.ofFinite (TensorCat.SimpleClass C)
  have hr : IsRibbon (κ' ≪≫ κ').symm := hκ ▸ h.1.2
  let L := (graphAlgebra F g m).X
  let u : V ≅ V := (κ'.app V).symm ≪≫ κ.app V
  have hu : DaggerCategory.dagger u.hom = u.inv := by
    show DaggerCategory.dagger (κ'.inv.app V ≫ κ.hom.app V) = κ.inv.app V ≫ κ'.hom.app V
    rw [DaggerCategory.dagger_comp, dagger_root h, ← dagger_root (κ := κ') (hκ ▸ h),
      DaggerCategory.dagger_dagger]
  have hM : tensorLeftHomEquiv V V (Vᘁ : C) _ (loopMonodromy κ' (graphPattern g m) F i V) =
      u.hom ≫ tensorLeftHomEquiv V V (Vᘁ : C) _ (loopMonodromy κ (graphPattern g m) F i V) := by
    have e : ∀ c : 𝟭 C ≅ 𝟭 C, IsRibbon (c ≪≫ c).symm →
        tensorLeftHomEquiv V V (Vᘁ : C) _ (loopMonodromy c (graphPattern g m) F i V) =
          c.inv.app V ≫ matrixOf (generator (graphPattern g m) F i) V := fun c hc =>
      (congrArg (tensorLeftHomEquiv V V (Vᘁ : C) _) (loopMonodromy_apply hc _ F i V)).trans
        (matrixOf_whiskerLeft (generator (graphPattern g m) F i) (c.inv.app V))
    rw [e κ' hr, e κ h.1.2]
    show _ = (κ'.inv.app V ≫ κ.hom.app V) ≫ κ.inv.app V ≫ _
    rw [Category.assoc, Iso.hom_inv_id_app_assoc]
  have key : ∀ M : V ⟶ V ⊗ L, matrixMul M (s V V M) = constMatrix L (𝟙 V) ∧
      matrixMul (s V V M) M = constMatrix L (𝟙 V) →
        matrixMul (u.hom ≫ M) (s V V (u.hom ≫ M)) = constMatrix L (𝟙 V) ∧
          matrixMul (s V V (u.hom ≫ M)) (u.hom ≫ M) = constMatrix L (𝟙 V) := fun M h' => by
    have e : s V V (u.hom ≫ M) = s V V M ≫ u.inv ▷ L := by
      rw [← constMatrix_mul, hmul, hc, mul_constMatrix, hu]
    rw [e, comp_matrixMul, matrixMul_whiskerRight, h'.1, whiskerRight_matrixMul,
      Iso.inv_hom_id_assoc, h'.2, constMatrix_whiskerRight, comp_constMatrix, Category.id_comp,
      Iso.hom_inv_id]
    exact ⟨rfl, rfl⟩
  show matrixMul (tensorLeftHomEquiv V V (Vᘁ : C) _ (loopMonodromy κ' (graphPattern g m) F i V)) _ =
    _ ∧ _
  rw [hM]
  exact key _ (hloop i V)

/-- **The `*` of the invariant elements of the graph algebra does not depend on the adjoints**, nor
on the square root `κ` of the inverse twist. -/
theorem invariantStar_eq {d d' : DaggerCategory C}
    (hd : @IsUnitaryBraidedFusion C _ _ _ _ _ _ d)
    (hd' : @IsUnitaryBraidedFusion C _ _ _ _ _ _ d') {κ' : 𝟭 C ≅ 𝟭 C} (hκ : κ ≪≫ κ = κ' ≪≫ κ')
    (hm : IsModular ℂ (κ ≪≫ κ).symm)
    {s s' : ∀ X Y : C, (X ⟶ Y ⊗ (graphAlgebra F g m).X) → (Y ⟶ X ⊗ (graphAlgebra F g m).X)}
    (hs : @IsGraphStar C _ _ _ _ _ _ d κ F _ g m s)
    (hs' : @IsGraphStar C _ _ _ _ _ _ d' κ' F _ g m s') (x : 𝟙_ C ⟶ (graphAlgebra F g m).X) :
    invariantStar s x = invariantStar s' x := by
  obtain ⟨h, hunit, htensor, hself, hdagger⟩ := exists_dagger_eq_conj d d'
    hd.toIsUnitaryFusion hd'.toIsUnitaryFusion
  have e := @isGraphStar_ext C _ _ _ _ _ _ d' κ' F _ g m _ _
    (@isGraphStar_root C _ _ _ _ _ _ _ κ F _ g m d' κ' hκ hm _
      (isGraphStar_conj htensor hself hdagger hs)) hs'
  have hinv : (h (𝟙_ C)).inv = 𝟙 (𝟙_ C) := (Iso.inv_eq_inv (h (𝟙_ C)) (Iso.refl _)).2 hunit
  rw [← e, invariantStar, invariantStar, hinv, hunit]
  simp

end Supplements.AGS
