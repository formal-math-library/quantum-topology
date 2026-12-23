import Canon.Other.Proofs.Lemmas.Category.FusionBases.Symbols
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

/-!
# Skeletal models

A category with bases of its fusion spaces is tensor equivalent to the category of the
6j-symbols of these bases, by the functor that sends a based graded space to the corresponding
biproduct of simple objects.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon.FusionBases

universe v v' u u' w

open GradedVect (matrix homMk)

variable {k : Type v'} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [HasFiniteBiproducts C]
  {L : Type w} (S : FusionSymbols k L) (B : FusionBases k C S.fusion S.unit)

omit [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasFiniteBiproducts C] in
theorem biproduct_total {J : Type*} [Fintype J] (f : J → C) [HasBiproduct f] :
    ∑ j, biproduct.π f j ≫ biproduct.ι f j = 𝟙 (⨁ f) :=
  IsBilimit.total (biproduct.isBilimit f)

omit [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasFiniteBiproducts C] in
theorem biproduct_lift_desc {J : Type*} [Fintype J] (f : J → C) [HasBiproduct f] {T U : C}
    (g : ∀ j, T ⟶ f j) (h : ∀ j, f j ⟶ U) :
    biproduct.lift g ≫ biproduct.desc h = ∑ j, g j ≫ h j := by
  rw [← Category.comp_id (biproduct.lift g), ← biproduct_total f, Preadditive.comp_sum,
    Preadditive.sum_comp]
  simp

open scoped Classical in
/-- The scalar morphism between two simple objects, zero unless the labels agree. -/
noncomputable def scalarHom (i j : L) (c : k) : B.obj i ⟶ B.obj j :=
  if h : i = j then c • eqToHom (congrArg B.obj h) else 0

omit [MonoidalPreadditive C] [MonoidalLinear k C] [HasFiniteBiproducts C] in
@[simp]
theorem scalarHom_self (i : L) (c : k) : B.scalarHom S i i c = c • 𝟙 _ := by
  simp [scalarHom]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [HasFiniteBiproducts C] in
theorem scalarHom_comp (i j l : L) (a b : k) (h : i ≠ j → a = 0) :
    B.scalarHom S i j a ≫ B.scalarHom S j l b = B.scalarHom S i l (a * b) := by
  by_cases hij : i = j
  · subst hij
    by_cases hil : i = l
    · subst hil
      simp [smul_smul, mul_comm]
    · simp [scalarHom, hil]
  · simp [scalarHom, hij, h hij]

/-- The biproduct of simple objects given by a based graded space. -/
noncomputable abbrev realizeObj (X : GradedVect k L) : C :=
  ⨁ fun s : X.Index => B.obj (X.degree s)

/-- The morphism of biproducts with the given matrix. -/
noncomputable def realizeMap {X Y : GradedVect k L} (f : X ⟶ Y) :
    B.realizeObj S X ⟶ B.realizeObj S Y :=
  biproduct.desc fun s => biproduct.lift fun t =>
    B.scalarHom S (X.degree s) (Y.degree t) (matrix f s t)

omit [MonoidalPreadditive C] [MonoidalLinear k C] [HasFiniteBiproducts C] in
theorem scalarHom_sum {α : Type*} (T : Finset α) (i j : L) (f : α → k) :
    B.scalarHom S i j (∑ a ∈ T, f a) = ∑ a ∈ T, B.scalarHom S i j (f a) := by
  by_cases h : i = j
  · subst h
    simp [Finset.sum_smul]
  · simp [scalarHom, h]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
@[reassoc]
theorem ι_realizeMap_π {X Y : GradedVect k L} (f : X ⟶ Y) (s : X.Index) (t : Y.Index) :
    biproduct.ι _ s ≫ B.realizeMap S f ≫ biproduct.π _ t =
      B.scalarHom S (X.degree s) (Y.degree t) (matrix f s t) := by
  simp [realizeMap]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [HasFiniteBiproducts C] in
theorem scalarHom_add (i j : L) (a b : k) :
    B.scalarHom S i j (a + b) = B.scalarHom S i j a + B.scalarHom S i j b := by
  by_cases h : i = j
  · subst h
    simp [add_smul]
  · simp [scalarHom, h]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [HasFiniteBiproducts C] in
theorem scalarHom_mul (i j : L) (a b : k) :
    B.scalarHom S i j (a * b) = a • B.scalarHom S i j b := by
  by_cases h : i = j
  · subst h
    simp [smul_smul]
  · simp [scalarHom, h]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
theorem realize_hom_ext {X Y : GradedVect k L} {φ ψ : B.realizeObj S X ⟶ B.realizeObj S Y}
    (h : ∀ s t, biproduct.ι (fun s : X.Index => B.obj (X.degree s)) s ≫ φ ≫ biproduct.π _ t =
      biproduct.ι (fun s : X.Index => B.obj (X.degree s)) s ≫ ψ ≫ biproduct.π _ t) : φ = ψ :=
  biproduct.hom_ext' _ _ fun s => biproduct.hom_ext _ _ fun t => by
    simpa [Category.assoc] using h s t

/-- The functor from based graded spaces to the category with the bases. -/
@[simps]
noncomputable def realize : GradedVect k L ⥤ C where
  obj X := B.realizeObj S X
  map f := B.realizeMap S f
  map_id X := by
    classical
    refine B.realize_hom_ext S fun s t => ?_
    rw [ι_realizeMap_π, Category.id_comp, biproduct.ι_π]
    rw [GradedVect.matrix_id_apply]
    by_cases h : s = t
    · subst h
      simp
    · simp [h, scalarHom]
  map_comp {X Y Z} f g := by
    refine B.realize_hom_ext S fun s u => ?_
    rw [ι_realizeMap_π]
    rw [GradedVect.matrix_comp]
    rw [Matrix.mul_apply, scalarHom_sum]
    simp only [realizeMap, Category.assoc, biproduct.ι_desc_assoc]
    rw [← Category.assoc, biproduct_lift_desc, Preadditive.sum_comp]
    simp only [Category.assoc, biproduct.lift_π]
    exact Finset.sum_congr rfl fun t _ =>
      (B.scalarHom_comp S _ _ _ _ _ fun h => GradedVect.matrix_eq_zero f h).symm

instance realize_additive : (B.realize S).Additive where
  map_add {X Y f g} := B.realize_hom_ext S fun s t => by
    erw [Preadditive.add_comp, Preadditive.comp_add]
    simp only [realize_map, ι_realizeMap_π, GradedVect.matrix_add, Matrix.add_apply,
      scalarHom_add]

instance realize_linear : (B.realize S).Linear k where
  map_smul {X Y} f r := B.realize_hom_ext S fun s t => by
    erw [Linear.smul_comp, Linear.comp_smul]
    simp only [realize_map, ι_realizeMap_π, GradedVect.matrix_smul, Matrix.smul_apply,
      smul_eq_mul, scalarHom_mul]

instance realize_full : (B.realize S).Full where
  map_surjective {X Y} φ := by
    classical
    let c : ∀ (s : X.Index) (t : Y.Index), k := fun s t =>
      if h : X.degree s = Y.degree t then
        B.isSplittingFamily.coeff ((biproduct.ι (fun s : X.Index => B.obj (X.degree s)) s ≫ φ ≫
          biproduct.π (fun t : Y.Index => B.obj (Y.degree t)) t) ≫
            eqToHom (congrArg B.obj h.symm))
      else 0
    refine ⟨homMk c fun s t h => dif_neg h, B.realize_hom_ext S fun s t => ?_⟩
    rw [realize_map, ι_realizeMap_π, GradedVect.matrix_homMk]
    by_cases h : X.degree s = Y.degree t
    · simp only [scalarHom, c, dif_pos h]
      have key : ∀ (a : k) (e : B.obj (X.degree s) = B.obj (Y.degree t)),
          a • eqToHom e = (a • 𝟙 (B.obj (X.degree s))) ≫ eqToHom e := fun a e => by simp
      rw [key, IsSplittingFamily.coeff_smul_id]
      simp
      rfl
    · rw [scalarHom, dif_neg h]
      exact (B.isSplittingFamily.eq_zero _ _ h _).symm

instance realize_faithful : (B.realize S).Faithful where
  map_injective {X Y f g} h := GradedVect.hom_ext fun s t => by
    have e := congrArg (fun φ => biproduct.ι (fun s : GradedVect.Index (k := k) X =>
      B.obj (GradedVect.degree X s)) s ≫ φ ≫ biproduct.π _ t) h
    simp only [realize_map, ι_realizeMap_π] at e
    by_cases hd : GradedVect.degree X s = GradedVect.degree Y t
    · simp only [scalarHom, dif_pos hd] at e
      have e' := congrArg (· ≫ eqToHom (congrArg B.obj hd.symm)) e
      simp only [Linear.smul_comp, eqToHom_trans, eqToHom_refl] at e'
      exact B.isSplittingFamily.eq_of_smul_id_eq e'
    · rw [GradedVect.matrix_eq_zero f hd, GradedVect.matrix_eq_zero g hd]

instance realize_essSurj : (B.realize S).EssSurj where
  mem_essImage Y := by
    obtain ⟨n, idx, b, ⟨hb⟩, hpt⟩ := B.isSplittingFamily.exists_fin_bicone Y
    subst hpt
    exact ⟨(⟨ULift (Fin n), fun a => idx a.down⟩ : GradedVect k L),
      ⟨(biproduct.whiskerEquiv (f := fun a : ULift (Fin n) => B.obj (idx a.down))
          (g := fun a => B.obj (idx a)) Equiv.ulift (fun _ => Iso.refl _)) ≪≫
        (biproduct.uniqueUpToIso _ hb).symm⟩⟩

instance realize_isEquivalence : (B.realize S).IsEquivalence where

/-- The tensorator of `realize`. -/
noncomputable def tensoratorHom (X Y : GradedVect k L) :
    B.realizeObj S X ⊗ B.realizeObj S Y ⟶ B.realizeObj S (S.tensor X Y) :=
  biproduct.lift fun a => (biproduct.π _ a.1.1 ⊗ₘ biproduct.π _ a.1.2) ≫
    B.proj (X.degree a.1.1) (Y.degree a.1.2) a.2.1

/-- The inverse tensorator of `realize`. -/
noncomputable def tensoratorInv (X Y : GradedVect k L) :
    B.realizeObj S (S.tensor X Y) ⟶ B.realizeObj S X ⊗ B.realizeObj S Y :=
  biproduct.desc fun a => B.incl (X.degree a.1.1) (Y.degree a.1.2) a.2.1 ≫
    (biproduct.ι (fun s : X.Index => B.obj (X.degree s)) a.1.1 ⊗ₘ
      biproduct.ι (fun t : Y.Index => B.obj (Y.degree t)) a.1.2)

omit [MonoidalLinear k C] in
open scoped Classical in
theorem tensoratorInv_hom (X Y : GradedVect k L) :
    B.tensoratorInv S X Y ≫ B.tensoratorHom S X Y = 𝟙 _ := by
  refine B.realize_hom_ext S fun a b => ?_
  simp only [tensoratorInv, tensoratorHom, Category.assoc, biproduct.lift_π, biproduct.ι_desc_assoc,
    Category.id_comp, biproduct.ι_π, tensorHom_comp_tensorHom_assoc]
  by_cases h : a = b
  · subst h
    simp [B.incl_proj _ _ _ a.2.2]
  · rw [dif_neg h]
    by_cases h₁ : a.1.1 = b.1.1
    · by_cases h₂ : a.1.2 = b.1.2
      · have h₃ : a.2.1 ≠ b.2.1 := fun h₃ => h (FusionSymbols.tensor_index_ext.2 ⟨h₁, h₂, h₃⟩)
        obtain ⟨⟨s, t⟩, z, hz⟩ := a
        obtain ⟨⟨s', t'⟩, z', hz'⟩ := b
        cases h₁
        cases h₂
        simp [B.incl_proj_of_ne _ _ h₃]
      · simp [dif_neg h₂]
    · simp [dif_neg h₁]

omit [MonoidalLinear k C] in
theorem tensoratorHom_inv (X Y : GradedVect k L) :
    B.tensoratorHom S X Y ≫ B.tensoratorInv S X Y = 𝟙 _ := by
  rw [tensoratorHom, tensoratorInv, biproduct_lift_desc, Fintype.sum_sigma, Fintype.sum_prod_type]
  calc _ = ∑ s, ∑ t, (biproduct.π (fun s : X.Index => B.obj (X.degree s)) s ⊗ₘ
        biproduct.π (fun t : Y.Index => B.obj (Y.degree t)) t) ≫
        (biproduct.ι (fun s : X.Index => B.obj (X.degree s)) s ⊗ₘ
          biproduct.ι (fun t : Y.Index => B.obj (Y.degree t)) t) := by
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
        conv_rhs => rw [← Category.id_comp (_ ⊗ₘ biproduct.ι _ t), ← B.total,
          Preadditive.sum_comp, Preadditive.comp_sum, ← Finset.sum_coe_sort]
        exact Finset.sum_congr rfl fun z _ => by simp
    _ = 𝟙 _ := by
        simp only [tensorHom_comp_tensorHom, ← tensor_sum, biproduct_total, ← sum_tensor,
          id_tensorHom_id]

/-- The tensorator of `realize`, as an isomorphism. -/
@[simps]
noncomputable def tensorator (X Y : GradedVect k L) :
    B.realizeObj S X ⊗ B.realizeObj S Y ≅ B.realizeObj S (S.tensor X Y) :=
  ⟨B.tensoratorHom S X Y, B.tensoratorInv S X Y, B.tensoratorHom_inv S X Y,
    B.tensoratorInv_hom S X Y⟩

omit [MonoidalPreadditive C] [MonoidalLinear k C] [HasFiniteBiproducts C] in
open scoped Classical in
theorem scalarHom_ite (i j : L) (c : k) :
    B.scalarHom S i j (if i = j then c else 0) = B.scalarHom S i j c := by
  by_cases h : i = j
  · rw [if_pos h]
  · simp [scalarHom, h]

omit [HasFiniteBiproducts C] in
theorem incl_scalarHom_proj {x y x' y' z : L} (hz : z ∈ S.fusion x y) (z' : L) (a b : k)
    (ha : x ≠ x' → a = 0) (hb : y ≠ y' → b = 0) :
    B.incl x y z ≫ (B.scalarHom S x x' a ⊗ₘ B.scalarHom S y y' b) ≫ B.proj x' y' z' =
      B.scalarHom S z z' (a * b) := by
  by_cases hx : x = x'
  · subst hx
    by_cases hy : y = y'
    · subst hy
      by_cases hzz : z = z'
      · subst hzz
        rw [scalarHom_self, scalarHom_self, scalarHom_self, tensorHom_def,
          MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul]
        simp [B.incl_proj x y z hz, smul_smul, mul_comm]
      · simp [B.incl_proj_of_ne x y hzz, scalarHom, hzz, tensorHom_def,
          MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight]
    · simp [hb hy, scalarHom, hy]
  · simp [ha hx, scalarHom, hx]

theorem tensorator_natural {X X' Y Y' : GradedVect k L} (f : X ⟶ X') (g : Y ⟶ Y') :
    (B.realizeMap S f ⊗ₘ B.realizeMap S g) ≫ B.tensoratorHom S X' Y' =
      B.tensoratorHom S X Y ≫ B.realizeMap S (S.tensorMap f g) := by
  rw [← cancel_epi (B.tensorator S X Y).inv, tensorator_inv,
    ← Category.assoc _ (B.tensoratorHom S X Y),
    B.tensoratorInv_hom, Category.id_comp]
  refine B.realize_hom_ext S fun a b => ?_
  rw [ι_realizeMap_π]
  simp only [tensoratorInv, tensoratorHom, Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π,
    tensorHom_comp_tensorHom_assoc, FusionSymbols.tensorMap, GradedVect.matrix_homMk, scalarHom_ite,
    ι_realizeMap_π]
  exact B.incl_scalarHom_proj S a.2.2 _ _ _ (fun h => GradedVect.matrix_eq_zero f h)
    (fun h => GradedVect.matrix_eq_zero g h)

omit [MonoidalPreadditive C] [MonoidalLinear k C] [HasFiniteBiproducts C] in
theorem scalarHom_symbol (hF : ∀ x y z w p q, B.symbol x y z w p q = S.F x y z w p q)
    {x y z x' y' z' w w' p q : L} (hx : x = x') (hy : y = y') (hz : z = z')
    (hq : q ∈ S.fusion y' z') (hw' : w' ∈ S.fusion x' q) :
    B.incl p z w ≫ B.incl x y p ▷ B.obj z ≫ (α_ _ _ _).hom ≫
      (eqToHom (congrArg B.obj hx) ⊗ₘ (eqToHom (congrArg B.obj hy) ⊗ₘ
        eqToHom (congrArg B.obj hz))) ≫ B.obj x' ◁ B.proj y' z' q ≫ B.proj x' q w' =
      B.scalarHom S w w' (S.F x y z w p q) := by
  subst hx hy hz
  by_cases hw : w = w'
  · subst hw
    simpa [inclLeft, projRight, hF] using B.inclLeft_projRight (p := p) hq hw'
  · rw [B.isSplittingFamily.eq_zero w w' hw (B.incl p z w ≫ _), scalarHom, dif_neg hw]

omit [MonoidalLinear k C] in
/-- The associativity of the tensorator, on components. -/
theorem tensorator_associativity
    (hF : ∀ x y z w p q, B.symbol x y z w p q = S.F x y z w p q) (X Y Z : GradedVect k L) :
    B.tensoratorHom S X Y ▷ B.realizeObj S Z ≫ B.tensoratorHom S (S.tensor X Y) Z ≫
        B.realizeMap S (S.associatorHom X Y Z) =
      (α_ _ _ _).hom ≫ B.realizeObj S X ◁ B.tensoratorHom S Y Z ≫
        B.tensoratorHom S X (S.tensor Y Z) := by
  classical
  rw [← cancel_epi ((B.tensorator S (S.tensor X Y) Z).inv ≫
    (B.tensorator S X Y).inv ▷ B.realizeObj S Z)]
  simp only [tensorator_inv, Category.assoc, ← comp_whiskerRight_assoc, B.tensoratorInv_hom,
    id_whiskerRight, Category.id_comp]
  rw [← Category.assoc (B.tensoratorInv S _ Z) (B.tensoratorHom S _ Z), B.tensoratorInv_hom,
    Category.id_comp]
  refine B.realize_hom_ext S fun a b => ?_
  obtain ⟨⟨⟨⟨s, t⟩, p, hp⟩, u⟩, w, hw⟩ := a
  obtain ⟨⟨s', ⟨⟨t', u'⟩, q, hq⟩⟩, w', hw'⟩ := b
  rw [ι_realizeMap_π]
  simp only [tensoratorInv, tensoratorHom, Category.assoc, biproduct.ι_desc_assoc,
    biproduct.lift_π, FusionSymbols.associatorHom, GradedVect.matrix_homMk]
  simp only [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id,
    Category.id_comp, biproduct.ι_desc, biproduct.lift_π]
  rw [show ∀ (f : B.obj p ⟶ B.obj (X.degree s) ⊗ B.obj (Y.degree t))
      (g : B.obj (X.degree s) ⊗ B.obj (Y.degree t) ⟶ B.realizeObj S X ⊗ B.realizeObj S Y)
      (h : B.obj (Z.degree u) ⟶ B.realizeObj S Z), (f ≫ g) ⊗ₘ h = f ▷ _ ≫ (g ⊗ₘ h) from
      fun f g h => by simp [← tensorHom_id, tensorHom_comp_tensorHom],
    show ∀ (h : B.realizeObj S X ⟶ B.obj (X.degree s'))
      (g : B.realizeObj S Y ⊗ B.realizeObj S Z ⟶ B.obj (Y.degree t') ⊗ B.obj (Z.degree u'))
      (f : B.obj (Y.degree t') ⊗ B.obj (Z.degree u') ⟶ B.obj q),
      h ⊗ₘ (g ≫ f) = (h ⊗ₘ g) ≫ _ ◁ f from
      fun h g f => by simp [← id_tensorHom, tensorHom_comp_tensorHom]]
  simp only [Category.assoc, associator_naturality_assoc, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom, biproduct.ι_π]
  by_cases h : s = s' ∧ t = t' ∧ u = u'
  · obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [true_and, scalarHom_ite, dite_true]
    exact (B.scalarHom_symbol S hF rfl rfl rfl hq hw').symm
  · rw [if_neg fun e => h ⟨e.1, e.2.1, e.2.2.1⟩]
    have hz : B.scalarHom S w w' 0 = 0 := by simp [scalarHom]
    rw [hz]
    simp only [not_and_or] at h
    rcases h with h | h | h <;> simp [dif_neg h]

/-- The unit comparison of `realize`. -/
noncomputable def realizeUnit :
    𝟙_ C ≅ B.realizeObj S (GradedVect.single S.unit) where
  hom := B.unitIso.inv ≫ biproduct.ι (fun _ : PUnit.{w + 1} => B.obj S.unit) PUnit.unit
  inv := biproduct.π (fun _ : PUnit.{w + 1} => B.obj S.unit) PUnit.unit ≫ B.unitIso.hom
  hom_inv_id := by simp
  inv_hom_id := by
    refine B.realize_hom_ext S fun s t => ?_
    simp

omit [MonoidalLinear k C] in
theorem realize_left_unitality (X : GradedVect k L) :
    (λ_ (B.realizeObj S X)).hom = (B.realizeUnit S).hom ▷ B.realizeObj S X ≫
      B.tensoratorHom S (GradedVect.single S.unit) X ≫ B.realizeMap S (S.leftUnitorHom X) := by
  classical
  have key : (B.realizeUnit S).hom ▷ B.realizeObj S X ≫
      B.tensoratorHom S (GradedVect.single S.unit) X =
        (λ_ _).hom ≫ B.realizeMap S (S.leftUnitorInv X) := by
    rw [← cancel_epi (λ_ (B.realizeObj S X)).inv, Iso.inv_hom_id_assoc]
    refine B.realize_hom_ext S fun s a => ?_
    rw [ι_realizeMap_π]
    obtain ⟨⟨⟨⟩, t⟩, z, hz⟩ := a
    obtain rfl : z = X.degree t := by simpa [S.unit_fusion] using hz
    simp only [tensoratorHom, realizeUnit, Category.assoc, biproduct.lift_π,
      FusionSymbols.leftUnitorInv, GradedVect.matrix_homMk]
    rw [leftUnitor_inv_naturality_assoc, ← tensorHom_id, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
    by_cases h : s = t
    · subst h
      simp [B.proj_unit_left S.unit_fusion]
    · simp [biproduct.ι_π_ne _ h, if_neg (Ne.symm h), scalarHom]
  have e : B.realizeMap S (S.leftUnitorInv X) ≫ B.realizeMap S (S.leftUnitorHom X) = 𝟙 _ :=
    ((B.realize S).map_comp _ _).symm.trans
      ((congrArg (B.realize S).map (S.leftUnitorInv_hom X)).trans ((B.realize S).map_id X))
  rw [reassoc_of% key, e, Category.comp_id]

omit [MonoidalLinear k C] in
theorem realize_right_unitality (X : GradedVect k L) :
    (ρ_ (B.realizeObj S X)).hom = B.realizeObj S X ◁ (B.realizeUnit S).hom ≫
      B.tensoratorHom S X (GradedVect.single S.unit) ≫ B.realizeMap S (S.rightUnitorHom X) := by
  classical
  have key : B.realizeObj S X ◁ (B.realizeUnit S).hom ≫
      B.tensoratorHom S X (GradedVect.single S.unit) =
        (ρ_ _).hom ≫ B.realizeMap S (S.rightUnitorInv X) := by
    rw [← cancel_epi (ρ_ (B.realizeObj S X)).inv, Iso.inv_hom_id_assoc]
    refine B.realize_hom_ext S fun s a => ?_
    rw [ι_realizeMap_π]
    obtain ⟨⟨t, ⟨⟩⟩, z, hz⟩ := a
    obtain rfl : z = X.degree t := by simpa [S.fusion_unit] using hz
    simp only [tensoratorHom, realizeUnit, Category.assoc, biproduct.lift_π,
      FusionSymbols.rightUnitorInv, GradedVect.matrix_homMk]
    rw [rightUnitor_inv_naturality_assoc, ← tensorHom_id, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
    by_cases h : s = t
    · subst h
      simp [B.proj_unit_right S.fusion_unit]
    · simp [biproduct.ι_π_ne _ h, if_neg (Ne.symm h), scalarHom]
  have e : B.realizeMap S (S.rightUnitorInv X) ≫ B.realizeMap S (S.rightUnitorHom X) = 𝟙 _ :=
    ((B.realize S).map_comp _ _).symm.trans
      ((congrArg (B.realize S).map (S.rightUnitorInv_hom X)).trans ((B.realize S).map_id X))
  rw [reassoc_of% key, e, Category.comp_id]

/-- The comparison functor out of the category of the 6j-symbols. -/
noncomputable def skeletalFunctor : S.Cat ⥤ C :=
  B.realize S

instance skeletalFunctor_isEquivalence : (B.skeletalFunctor S).IsEquivalence :=
  inferInstanceAs (B.realize S).IsEquivalence

instance skeletalFunctor_additive : (B.skeletalFunctor S).Additive :=
  inferInstanceAs (B.realize S).Additive

instance skeletalFunctor_linear : (B.skeletalFunctor S).Linear k :=
  inferInstanceAs ((B.realize S).Linear k)

/-- The monoidal structure of the comparison functor. -/
noncomputable def skeletalCoreMonoidal
    (hF : ∀ x y z w p q, B.symbol x y z w p q = S.F x y z w p q) :
    (B.skeletalFunctor S).CoreMonoidal where
  εIso := B.realizeUnit S
  μIso X Y := B.tensorator S X Y
  μIso_hom_natural_left {X Y} f Z := by
    refine Eq.trans (congrArg (· ≫ _) ?_) (B.tensorator_natural S f (𝟙 Z))
    exact (tensorHom_id _ _).symm.trans
      (congrArg (fun g => B.realizeMap S f ⊗ₘ g) ((B.realize S).map_id Z).symm)
  μIso_hom_natural_right {X Y} Z f := by
    refine Eq.trans (congrArg (· ≫ _) ?_) (B.tensorator_natural S (𝟙 Z) f)
    exact (id_tensorHom _ _).symm.trans
      (congrArg (fun g => g ⊗ₘ B.realizeMap S f) ((B.realize S).map_id Z).symm)
  associativity X Y Z := B.tensorator_associativity S hF X Y Z
  left_unitality X := B.realize_left_unitality S X
  right_unitality X := B.realize_right_unitality S X

/-- A category with bases of its fusion spaces is tensor equivalent to the category of their
6j-symbols, by a functor sending a label to its simple object. -/
theorem exists_skeletal_equivalence
    (hF : ∀ x y z w p q, B.symbol x y z w p q = S.F x y z w p q) :
    ∃ (F : S.Cat ⥤ C) (_ : F.Monoidal), F.Additive ∧ Functor.Linear k F ∧ F.IsEquivalence ∧
      ∀ x, Nonempty (F.obj (GradedVect.single x) ≅ B.obj x) :=
  ⟨B.skeletalFunctor S, (B.skeletalCoreMonoidal S hF).toMonoidal, inferInstance, inferInstance,
    inferInstance, fun x => ⟨biproductUniqueIso fun _ : PUnit.{w + 1} => B.obj x⟩⟩

end Canon.FusionBases
