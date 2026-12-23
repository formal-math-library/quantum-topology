import Canon.Other.Proofs.Algebra.MoritaBicategory
import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# Bimodules and their composites on elements

Bimodules and bimodule maps are built from bilinear actions and equivariant linear maps
(`Alg2.ofActions`, `Alg2.homMk`, `Alg2.isoMk`), linear maps out of a composite from balanced
bilinear maps (`Alg2.cdesc`), and the structural isomorphisms of the Morita bicategory are
computed on pure tensors.
-/

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct

namespace Canon.Alg2

attribute [local instance] preservesColimits_tensorRight

universe u

variable {k : Type u} [CommRing k] {A B C : Alg2 k}

variable (k) in
/-- A bimodule from its two bilinear actions. -/
noncomputable def ofActions (A B : Alg2 k) (X : ModuleCat.{u} k)
    (l : B →ₗ[k] X →ₗ[k] X) (r : X →ₗ[k] A →ₗ[k] X)
    (one_l : ∀ x, l 1 x = x) (mul_l : ∀ b b' x, l (b * b') x = l b (l b' x))
    (r_one : ∀ x, r x 1 = x) (r_mul : ∀ x a a', r x (a * a') = r (r x a) a')
    (l_r : ∀ b x a, r (l b x) a = l b (r x a)) : A ⟶ B where
  X := X
  actLeft := ModuleCat.ofHom (TensorProduct.lift l)
  actRight := ModuleCat.ofHom (TensorProduct.lift r)
  one_actLeft := ModuleCat.MonoidalCategory.tensor_ext fun c x => by
    show l (algebraMap k B c) x = c • x
    rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply, one_l]
  left_assoc := ModuleCat.MonoidalCategory.tensor_ext₃' fun b b' x => mul_l b b' x
  actRight_one := ModuleCat.MonoidalCategory.tensor_ext fun x c => by
    show r x (algebraMap k A c) = c • x
    rw [Algebra.algebraMap_eq_smul_one, map_smul, r_one]
  right_assoc := ModuleCat.MonoidalCategory.tensor_ext₃ fun x a a' => r_mul x a a'
  middle_assoc := ModuleCat.MonoidalCategory.tensor_ext₃' fun b x a => l_r b x a

/-- A map of bimodules from a linear map commuting with both actions. -/
noncomputable def homMk {M N : A ⟶ B} (φ : space M →ₗ[k] space N)
    (hl : ∀ b m, φ (lact M b m) = lact N b (φ m))
    (hr : ∀ m a, φ (ract M m a) = ract N (φ m) a) : M ⟶ N where
  hom := ModuleCat.ofHom φ
  left_act_hom := ModuleCat.MonoidalCategory.tensor_ext hl
  right_act_hom := ModuleCat.MonoidalCategory.tensor_ext hr

section
variable (M : A ⟶ B)

/-- The left action is unital. -/
@[simp] lemma lact_one (m : space M) : lact M 1 m = m := by
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Bimod.one_actLeft M)) ((1 : k) ⊗ₜ m)
  exact (congrArg (fun b => lact M b m) (map_one (algebraMap k B)).symm).trans
    (h.trans (one_smul k m))

/-- The left action is associative. -/
lemma lact_mul (b b' : B) (m : space M) : lact M (b * b') m = lact M b (lact M b' m) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Bimod.left_assoc M)) (b ⊗ₜ b' ⊗ₜ m)

/-- The right action is unital. -/
@[simp] lemma ract_one (m : space M) : ract M m 1 = m := by
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Bimod.actRight_one M)) (m ⊗ₜ (1 : k))
  exact (congrArg (fun a => ract M m a) (map_one (algebraMap k A)).symm).trans
    (h.trans (one_smul k m))

/-- The right action is associative. -/
lemma ract_mul (m : space M) (a a' : A) : ract M m (a * a') = ract M (ract M m a) a' :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Bimod.right_assoc M)) (m ⊗ₜ (a ⊗ₜ a'))

/-- The two actions commute. -/
lemma ract_lact (b : B) (m : space M) (a : A) :
    ract M (lact M b m) a = lact M b (ract M m a) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Bimod.middle_assoc M)) (b ⊗ₜ m ⊗ₜ a)

/-- On a bimodule given by its actions, the left action is the given one. -/
@[simp] lemma lact_ofActions {X : ModuleCat.{u} k} {l r h₁ h₂ h₃ h₄ h₅} (b : B) (x : X) :
    lact (ofActions k A B X l r h₁ h₂ h₃ h₄ h₅) b x = l b x :=
  rfl

/-- On a bimodule given by its actions, the right action is the given one. -/
@[simp] lemma ract_ofActions {X : ModuleCat.{u} k} {l r h₁ h₂ h₃ h₄ h₅} (x : X) (a : A) :
    ract (ofActions k A B X l r h₁ h₂ h₃ h₄ h₅) x a = r x a :=
  rfl

/-- The left action of the identity bimodule is multiplication. -/
@[simp] lemma lact_id (b a : A) : lact (𝟙 A) b a = (b * a : A) :=
  rfl

/-- The right action of the identity bimodule is multiplication. -/
@[simp] lemma ract_id (a b : A) : ract (𝟙 A) a b = (a * b : A) :=
  rfl

variable {M} {N : A ⟶ B}

/-- A map of bimodules commutes with the left actions. -/
lemma app_lact (φ : M ⟶ N) (b : B) (m : space M) :
    app φ (lact M b m) = lact N b (app φ m) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Bimod.Hom.left_act_hom φ)) (b ⊗ₜ m)

/-- A map of bimodules commutes with the right actions. -/
lemma app_ract (φ : M ⟶ N) (m : space M) (a : A) :
    app φ (ract M m a) = ract N (app φ m) a :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Bimod.Hom.right_act_hom φ)) (m ⊗ₜ a)

/-- Two maps of bimodules are equal if their linear maps agree. -/
lemma hom₂_ext {φ ψ : M ⟶ N} (h : ∀ m, app φ m = app ψ m) : φ = ψ :=
  Bimod.hom_ext φ ψ (ModuleCat.hom_ext (LinearMap.ext h))

/-- The linear map of `homMk` is the given one. -/
@[simp] lemma app_homMk (φ : space M →ₗ[k] space N) {hl hr} (m : space M) :
    app (homMk φ hl hr) m = φ m :=
  rfl

/-- The identity map of a bimodule is the identity on elements. -/
@[simp] lemma app_id (m : space M) : app (𝟙 M) m = m :=
  rfl

/-- Maps of bimodules compose as linear maps. -/
@[simp] lemma app_comp {P : A ⟶ B} (φ : M ⟶ N) (ψ : N ⟶ P) (m : space M) :
    app (φ ≫ ψ) m = app ψ (app φ m) :=
  rfl

end

section Composite

variable (f : A ⟶ B) (g : B ⟶ C)

/-- In a composite, an element of the middle algebra moves across the tensor sign. -/
lemma cmk_ract (n : space g) (b : B) (m : space f) :
    cmk f g (ract g n b) m = cmk f g n (lact f b m) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (coequalizer.condition (Bimod.actRight g ▷ Bimod.X f)
      ((MonoidalCategoryStruct.associator _ _ _).hom ≫ Bimod.X g ◁ Bimod.actLeft f))) (n ⊗ₜ b ⊗ₜ m)

/-- Linear maps out of a composite agree if they agree on pure tensors. -/
lemma cmk_ext {X : Type u} [AddCommGroup X] [Module k X] {φ ψ : space (f ≫ g) →ₗ[k] X}
    (h : ∀ n m, φ (cmk f g n m) = ψ (cmk f g n m)) : φ = ψ := by
  have h' : coequalizer.π (Bimod.actRight g ▷ Bimod.X f)
      ((MonoidalCategoryStruct.associator _ _ _).hom ≫ Bimod.X g ◁ Bimod.actLeft f) ≫
          ModuleCat.ofHom φ =
      coequalizer.π _ _ ≫ ModuleCat.ofHom ψ :=
    ModuleCat.MonoidalCategory.tensor_ext h
  exact congrArg ModuleCat.Hom.hom ((cancel_epi _).1 h')

/-- To prove a property of all elements of a composite, it is enough to prove it for zero, for pure
tensors and for sums. -/
lemma cmk_induction {motive : space (f ≫ g) → Prop} (x : space (f ≫ g)) (zero : motive 0)
    (tmul : ∀ n m, motive (cmk f g n m)) (add : ∀ x y, motive x → motive y → motive (x + y)) :
    motive x := by
  obtain ⟨t, rfl⟩ := (ModuleCat.epi_iff_surjective
    (coequalizer.π (Bimod.actRight g ▷ Bimod.X f)
      ((MonoidalCategoryStruct.associator _ _ _).hom ≫ Bimod.X g ◁ Bimod.actLeft f))).1
          inferInstance x
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero
  | tmul n m => exact tmul n m
  | add t t' ht ht' => rw [map_add]; exact add _ _ ht ht'

variable {f g} in
/-- A bilinear map balanced over the middle algebra descends to the composite. -/
noncomputable def cdesc {X : Type u} [AddCommGroup X] [Module k X]
    (φ : space g →ₗ[k] space f →ₗ[k] X)
    (h : ∀ n b m, φ (ract g n b) m = φ n (lact f b m)) : space (f ≫ g) →ₗ[k] X :=
  (coequalizer.desc (f := Bimod.actRight g ▷ Bimod.X f)
    (g := (MonoidalCategoryStruct.associator _ _ _).hom ≫ Bimod.X g ◁ Bimod.actLeft f)
    (ModuleCat.ofHom (TensorProduct.lift φ) : Bimod.X g ⊗ Bimod.X f ⟶ ModuleCat.of k X)
    (ModuleCat.MonoidalCategory.tensor_ext₃' h)).hom

/-- The descended map takes the given value on pure tensors. -/
@[simp] lemma cdesc_cmk {X : Type u} [AddCommGroup X] [Module k X]
    (φ : space g →ₗ[k] space f →ₗ[k] X) (h : ∀ n b m, φ (ract g n b) m = φ n (lact f b m))
    (n : space g) (m : space f) : cdesc φ h (cmk f g n m) = φ n m :=
  by
  unfold cdesc
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (coequalizer.π_desc
    (f := Bimod.actRight g ▷ Bimod.X f)
    (g := (MonoidalCategoryStruct.associator _ _ _).hom ≫ Bimod.X g ◁ Bimod.actLeft f)
    (ModuleCat.ofHom (TensorProduct.lift φ) : Bimod.X g ⊗ Bimod.X f ⟶ ModuleCat.of k X)
    (ModuleCat.MonoidalCategory.tensor_ext₃' h))) (n ⊗ₜ m)

/-- The left action on a composite. -/
@[simp] lemma lact_cmk (c : C) (n : space g) (m : space f) :
    lact (f ≫ g) c (cmk f g n m) = cmk f g (lact g c n) m :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (Bimod.TensorBimod.whiskerLeft_π_actLeft g f)) (c ⊗ₜ (n ⊗ₜ m))

/-- The right action on a composite. -/
@[simp] lemma ract_cmk (n : space g) (m : space f) (a : A) :
    ract (f ≫ g) (cmk f g n m) a = cmk f g n (ract f m a) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (Bimod.TensorBimod.π_tensor_id_actRight g f)) (n ⊗ₜ m ⊗ₜ a)

/-- Whiskering on the left acts on the second tensor factor of the composite. -/
@[simp] lemma app_whiskerLeft_cmk {g' : B ⟶ C} (η : g ⟶ g') (n : space g) (m : space f) :
    app (Bicategory.whiskerLeft f η) (cmk f g n m) = cmk f g' (app η n) m := by
  have e : coequalizer.π (Bimod.actRight g ▷ Bimod.X f)
      ((MonoidalCategoryStruct.associator _ _ _).hom ≫ Bimod.X g ◁ Bimod.actLeft f) ≫
        Bimod.Hom.hom (Bimod.whiskerRight η f) =
      Bimod.Hom.hom η ▷ Bimod.X f ≫ coequalizer.π _ _ := by
    simp only [Bimod.whiskerRight]
    exact ι_colimMap _ WalkingParallelPair.one
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) (n ⊗ₜ m)

/-- Whiskering on the right acts on the other tensor factor of the composite. -/
@[simp] lemma app_whiskerRight_cmk {f' : A ⟶ B} (η : f ⟶ f') (n : space g) (m : space f) :
    app (Bicategory.whiskerRight η g) (cmk f g n m) = cmk f' g n (app η m) := by
  have e : coequalizer.π (Bimod.actRight g ▷ Bimod.X f)
      ((MonoidalCategoryStruct.associator _ _ _).hom ≫ Bimod.X g ◁ Bimod.actLeft f) ≫
        Bimod.Hom.hom (Bimod.whiskerLeft g η) =
      Bimod.X g ◁ Bimod.Hom.hom η ≫ coequalizer.π _ _ := by
    simp only [Bimod.whiskerLeft]
    exact ι_colimMap _ WalkingParallelPair.one
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) (n ⊗ₜ m)

/-- The left unitor multiplies by the element of the source algebra. -/
@[simp] lemma app_leftUnitor_hom_cmk (m : space f) (a : A) :
    app (Bicategory.leftUnitor f).hom (cmk (𝟙 A) f m a) = ract f m a :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (coequalizer.π_desc (Bimod.actRight f) _)) (m ⊗ₜ a)

/-- The right unitor multiplies by the element of the target algebra. -/
@[simp] lemma app_rightUnitor_hom_cmk (b : B) (m : space f) :
    app (Bicategory.rightUnitor f).hom (cmk f (𝟙 B) b m) = lact f b m :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (coequalizer.π_desc (Bimod.actLeft f) _)) (b ⊗ₜ m)

/-- The inverse of the left unitor tensors with the unit. -/
@[simp] lemma app_leftUnitor_inv (m : space f) :
    app (Bicategory.leftUnitor f).inv m = cmk (𝟙 A) f m (1 : A) := by
  conv_lhs => rw [← ract_one f m, ← app_leftUnitor_hom_cmk f m 1]
  rw [← app_comp, Iso.hom_inv_id, app_id]

/-- The inverse of the right unitor tensors with the unit. -/
@[simp] lemma app_rightUnitor_inv (m : space f) :
    app (Bicategory.rightUnitor f).inv m = cmk f (𝟙 B) (1 : B) m := by
  conv_lhs => rw [← lact_one f m, ← app_rightUnitor_hom_cmk f 1 m]
  rw [← app_comp, Iso.hom_inv_id, app_id]

/-- The associator rebrackets pure tensors. -/
@[simp] lemma app_associator_hom_cmk {D : Alg2 k} (h : C ⟶ D) (p : space h) (n : space g)
    (m : space f) :
    app (Bicategory.associator f g h).hom (cmk (f ≫ g) h p (cmk f g n m)) = cmk f (g ≫ h)
        (cmk g h p n) m := by
  have e : Bimod.X h ◁ coequalizer.π (Bimod.actRight g ▷ Bimod.X f)
        ((MonoidalCategoryStruct.associator _ _ _).hom ≫ Bimod.X g ◁ Bimod.actLeft f) ≫
      coequalizer.π (Bimod.actRight h ▷ Bimod.X (Bimod.tensorBimod g f))
        ((MonoidalCategoryStruct.associator _ _ _).hom ≫
          Bimod.X h ◁ Bimod.actLeft (Bimod.tensorBimod g f)) ≫
      Bimod.Hom.hom (Bimod.associatorBimod h g f).inv =
      (MonoidalCategoryStruct.associator _ _ _).inv ≫
        coequalizer.π (Bimod.actRight h ▷ Bimod.X g)
          ((MonoidalCategoryStruct.associator _ _ _).hom ≫ Bimod.X h ◁ Bimod.actLeft g) ▷
            Bimod.X f ≫ coequalizer.π _ _ := by
    simp only [Bimod.associatorBimod, Bimod.isoOfIso, Bimod.AssociatorBimod.inv]
    erw [coequalizer.π_desc]
    exact id_tensor_π_preserves_coequalizer_inv_desc _ _ _ _
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) (p ⊗ₜ (n ⊗ₜ m))

/-- The inverse associator rebrackets pure tensors. -/
@[simp] lemma app_associator_inv_cmk {D : Alg2 k} (h : C ⟶ D) (p : space h) (n : space g)
    (m : space f) :
    app (Bicategory.associator f g h).inv (cmk f (g ≫ h) (cmk g h p n) m) = cmk (f ≫ g) h p
        (cmk f g n m) := by
  rw [← app_associator_hom_cmk f g h, ← app_comp, Iso.hom_inv_id, app_id]

/-- A linear map out of a composite commutes with the left actions if it does so on pure
tensors. -/
lemma comm_lact_of_cmk {N : A ⟶ C} (φ : space (f ≫ g) →ₗ[k] space N)
    (h : ∀ c n m, φ (cmk f g (lact g c n) m) = lact N c (φ (cmk f g n m)))
    (c : C) (x : space (f ≫ g)) : φ (lact (f ≫ g) c x) = lact N c (φ x) :=
  LinearMap.congr_fun (cmk_ext f g (φ := φ.comp (lact (f ≫ g) c)) (ψ := (lact N c).comp φ)
    fun n m => (congrArg φ (lact_cmk f g c n m)).trans (h c n m)) x

/-- A linear map out of a composite commutes with the right actions if it does so on pure
tensors. -/
lemma comm_ract_of_cmk {N : A ⟶ C} (φ : space (f ≫ g) →ₗ[k] space N)
    (h : ∀ n m a, φ (cmk f g n (ract f m a)) = ract N (φ (cmk f g n m)) a)
    (x : space (f ≫ g)) (a : A) : φ (ract (f ≫ g) x a) = ract N (φ x) a :=
  LinearMap.congr_fun (cmk_ext f g (φ := φ.comp ((ract (f ≫ g)).flip a))
    (ψ := ((ract N).flip a).comp φ)
    fun n m => (congrArg φ (ract_cmk f g n m a)).trans (h n m a)) x

end Composite

/-- An isomorphism of bimodules from a linear equivalence commuting with both actions. -/
noncomputable def isoMk {M N : A ⟶ B} (φ : space M ≃ₗ[k] space N)
    (hl : ∀ b m, φ (lact M b m) = lact N b (φ m))
    (hr : ∀ m a, φ (ract M m a) = ract N (φ m) a) : M ≅ N where
  hom := homMk φ.toLinearMap hl hr
  inv := homMk φ.symm.toLinearMap
    (fun b n => φ.injective ((φ.apply_symm_apply _).trans
      (by simp only [hl, LinearEquiv.coe_coe, φ.apply_symm_apply])))
    (fun n a => φ.injective ((φ.apply_symm_apply _).trans
      (by simp only [hr, LinearEquiv.coe_coe, φ.apply_symm_apply])))
  hom_inv_id := hom₂_ext fun m => φ.symm_apply_apply m
  inv_hom_id := hom₂_ext fun n => φ.apply_symm_apply n

end Canon.Alg2
