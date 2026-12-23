import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Monoidal.Internal.Module

/-!
# Categories of bimodules over a pair

A braided category is the category of bimodules over two copies of its unit, and the modules of a
commutative `k`-algebra `A`, with the tensor product over `A`, are the bimodules over `A` and the
unit in the category of `k`-modules.
-/

universe v u

namespace TensorCat.BimoduleModelModels

open CategoryTheory MonoidalCategory MonObj TensorProduct

/-! ### Bimodules over the unit -/

section Unit

variable (E : Type u) [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]

/-- An object as a bimodule over two copies of the unit. -/
def unitBimod : E ⥤ Bimod (Mon.mk (𝟙_ E)) (Mon.mk (𝟙_ E)) where
  obj X :=
    { X := X
      actLeft := (λ_ X).hom
      actRight := (ρ_ X).hom
      one_actLeft := by simp
      actRight_one := by simp
      left_assoc := by dsimp; monoidal
      right_assoc := by dsimp; monoidal
      middle_assoc := by dsimp; monoidal }
  map f :=
    { hom := f
      left_act_hom := (leftUnitor_naturality f).symm
      right_act_hom := (rightUnitor_naturality f).symm }

variable {E}

omit [BraidedCategory E] in
theorem actLeft_eq_leftUnitor {B : E} [MonObj B]
    (P : Bimod (Mon.mk (𝟙_ E)) (Mon.mk B)) : P.actLeft = (λ_ P.X).hom := by
  have h : ∀ a : 𝟙_ E ⊗ P.X ⟶ P.X, 𝟙 (𝟙_ E) ▷ P.X ≫ a = (λ_ P.X).hom → a = (λ_ P.X).hom :=
    fun a ha => by rwa [id_whiskerRight, Category.id_comp] at ha
  exact h P.actLeft P.one_actLeft

omit [BraidedCategory E] in
theorem actRight_eq_rightUnitor {A : E} [MonObj A]
    (P : Bimod (Mon.mk A) (Mon.mk (𝟙_ E))) : P.actRight = (ρ_ P.X).hom := by
  have h : ∀ a : P.X ⊗ 𝟙_ E ⟶ P.X, P.X ◁ 𝟙 (𝟙_ E) ≫ a = (ρ_ P.X).hom → a = (ρ_ P.X).hom :=
    fun a ha => by rwa [whiskerLeft_id, Category.id_comp] at ha
  exact h P.actRight P.actRight_one

/-- Over two copies of the unit the actions are balanced for every morphism. -/
theorem balanced_units (X Y : Bimod (Mon.mk (𝟙_ E)) (Mon.mk (𝟙_ E))) {Z : E}
    (h : X.X ⊗ Y.X ⟶ Z) :
    X.actLeft ▷ Y.X ≫ h =
        (β_ (𝟙_ E) X.X).hom ▷ Y.X ≫ (α_ X.X (𝟙_ E) Y.X).hom ≫ X.X ◁ Y.actLeft ≫ h ∧
      X.actRight ▷ Y.X ≫ h =
        (α_ X.X (𝟙_ E) Y.X).hom ≫ X.X ◁ ((β_ Y.X (𝟙_ E)).inv ≫ Y.actRight) ≫ h := by
  constructor
  · rw [actLeft_eq_leftUnitor, actLeft_eq_leftUnitor]
    simp
  · rw [actRight_eq_rightUnitor, actRight_eq_rightUnitor]
    simp [braiding_inv_tensorUnit_right]

omit [BraidedCategory E] in
/-- An action on the left commutes with the action of the unit on the right. -/
theorem middle_assoc_unit {A X : E} (a : A ⊗ X ⟶ X) :
    a ▷ 𝟙_ E ≫ (ρ_ X).hom = (α_ A X (𝟙_ E)).hom ≫ A ◁ (ρ_ X).hom ≫ a := by
  simp

/-- The actions of the unit on the right of the two factors are balanced. -/
theorem balanced_unit_right {X Y Z : E} (h : X ⊗ Y ⟶ Z) :
    (ρ_ X).hom ▷ Y ≫ h =
      (α_ X (𝟙_ E) Y).hom ≫ X ◁ ((β_ Y (𝟙_ E)).inv ≫ (ρ_ Y).hom) ≫ h := by
  simp [braiding_inv_tensorUnit_right]

omit [BraidedCategory E] in
/-- The action of the unit on the right of a product is that on the second factor. -/
theorem actRight_tensor_unit {X Y Z : E} (c : X ⊗ Y ⟶ Z) :
    c ▷ 𝟙_ E ≫ (ρ_ Z).hom = (α_ X Y (𝟙_ E)).hom ≫ X ◁ (ρ_ Y).hom ≫ c := by
  simp

variable (E)

omit [BraidedCategory E] in
theorem unitBimod_isEquivalence : (unitBimod E).IsEquivalence where
  faithful := ⟨fun h => congrArg Bimod.Hom.hom h⟩
  full := ⟨fun f => ⟨f.hom, Bimod.hom_ext _ _ rfl⟩⟩
  essSurj := ⟨fun P => ⟨P.X, ⟨Bimod.isoOfIso (Iso.refl _)
    (by simp [unitBimod, actLeft_eq_leftUnitor])
    (by simp [unitBimod, actRight_eq_rightUnitor])⟩⟩⟩

instance unitBimodUnderlyingLax :
    (unitBimod E ⋙ Bimod.forget (Mon.mk (𝟙_ E))).LaxMonoidal :=
  (inferInstance : (𝟭 E).LaxMonoidal)

end Unit

/-! ### Modules of a commutative algebra -/

section Algebra

variable (k A : Type u) [CommRing k] [CommRing A] [Algebra k A]

/-- The algebra as an object of the category of `k`-modules. -/
abbrev algebraObj : ModuleCat.{u} k := ModuleCat.of k A

/-- Its multiplication and unit. -/
@[instance_reducible]
noncomputable def algebraMon : MonObj (algebraObj k A) :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of k A)

attribute [local instance] algebraMon

/-- The restriction of scalars to `k`. -/
noncomputable abbrev restrict : ModuleCat.{u} A ⥤ ModuleCat.{u} k :=
  ModuleCat.restrictScalars (algebraMap k A)

/-- A module of `A` as a module of `k`. -/
@[instance_reducible]
noncomputable def restrictModule (M : ModuleCat.{u} A) : Module k M :=
  Module.compHom M (algebraMap k A)

attribute [local instance] restrictModule

/-- The action of `A` on an element of the restriction of a module. -/
noncomputable def scale (M : ModuleCat.{u} A) (a : A) (m : (restrict k A).obj M) : (restrict k A).obj M :=
  (a • (m : M) : M)

/-- The action of `A` on a module, over `k`. -/
noncomputable def act (M : ModuleCat.{u} A) :
    algebraObj k A ⊗ (restrict k A).obj M ⟶ (restrict k A).obj M :=
  ModuleCat.ofHom <| TensorProduct.lift
    ({ toFun := fun a =>
        { toFun := scale k A M a
          map_add' := fun m n => smul_add a (m : M) (n : M)
          map_smul' := fun c m => smul_comm a (algebraMap k A c) (m : M) }
       map_add' := fun a b => LinearMap.ext fun m => add_smul a b (m : M)
       map_smul' := fun c a => LinearMap.ext fun m => by
        refine (congrArg (fun x : A => x • (m : M)) (Algebra.smul_def c a)).trans ?_
        exact mul_smul (algebraMap k A c) a (m : M) } :
      A →ₗ[k] (restrict k A).obj M →ₗ[k] (restrict k A).obj M)

@[simp]
theorem act_tmul (M : ModuleCat.{u} A) (a : A) (m : (restrict k A).obj M) :
    (act k A M).hom (a ⊗ₜ[k] m) = scale k A M a m :=
  rfl

/-- A module as a bimodule over `A` and the unit. -/
noncomputable def moduleBimod :
    ModuleCat.{u} A ⥤ Bimod (Mon.mk (algebraObj k A)) (Mon.mk (𝟙_ (ModuleCat.{u} k))) where
  obj M :=
    { X := (restrict k A).obj M
      actLeft := act k A M
      actRight := (ρ_ _).hom
      one_actLeft := by
        refine ModuleCat.hom_ext (TensorProduct.ext' fun r m => ?_)
        change algebraMap k A r • (m : M) = r • m
        rfl
      left_assoc := by
        refine ModuleCat.hom_ext (TensorProduct.ext' fun x m => ?_)
        induction x using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
        | tmul a b =>
          change (a * b : A) • (m : M) = a • b • (m : M)
          exact mul_smul a b _
      actRight_one := by simp
      right_assoc := by dsimp; simp [unitors_equal]
      middle_assoc := middle_assoc_unit _ }
  map {M N} f :=
    { hom := (restrict k A).map f
      left_act_hom := by
        refine ModuleCat.hom_ext (TensorProduct.ext' fun a m => ?_)
        change f.hom (a • (m : M)) = a • f.hom (m : M)
        exact map_smul f.hom a _
      right_act_hom := (rightUnitor_naturality ((restrict k A).map f)).symm }

noncomputable instance moduleBimodUnderlyingLax :
    (moduleBimod k A ⋙
      Bimod.forget (Mon.mk (algebraObj k A))).LaxMonoidal :=
  inferInstanceAs (restrict k A).LaxMonoidal

/-- The module of `A` underlying a bimodule over `A` and the unit. -/
@[instance_reducible]
noncomputable def ofBimod (P : Bimod (Mon.mk (algebraObj k A)) (Mon.mk (𝟙_ (ModuleCat.{u} k)))) :
    Module A P.X where
  smul a x := P.actLeft.hom (a ⊗ₜ[k] x)
  one_smul x := by
    have h := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp P.one_actLeft) ((1 : k) ⊗ₜ[k] x)
    change P.actLeft.hom (algebraMap k A 1 ⊗ₜ[k] x) = (1 : k) • x at h
    rw [map_one, one_smul] at h
    exact h
  mul_smul a b x :=
    LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp P.left_assoc) ((a ⊗ₜ[k] b) ⊗ₜ[k] x)
  smul_zero a :=
    (congrArg P.actLeft.hom (TensorProduct.tmul_zero P.X a)).trans (map_zero _)
  smul_add a x y :=
    (congrArg P.actLeft.hom (TensorProduct.tmul_add a x y)).trans (map_add _ _ _)
  add_smul a b x :=
    (congrArg P.actLeft.hom (TensorProduct.add_tmul a b x)).trans (map_add _ _ _)
  zero_smul x :=
    (congrArg P.actLeft.hom (TensorProduct.zero_tmul A x)).trans (map_zero _)

theorem moduleBimod_isEquivalence : (moduleBimod k A).IsEquivalence where
  faithful := ⟨fun h => (restrict k A).map_injective (congrArg Bimod.Hom.hom h)⟩
  full := ⟨fun {M N} f => ⟨ModuleCat.ofHom
    { toFun := fun m => f.hom.hom m
      map_add' := fun m n => map_add f.hom.hom m n
      map_smul' := fun a m =>
        LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp f.left_act_hom)
          ((a : A) ⊗ₜ[k] (m : (restrict k A).obj M)) }, Bimod.hom_ext _ _ rfl⟩⟩
  essSurj := ⟨fun P => by
    let _ : Module A P.X := ofBimod k A P
    have hk : ∀ (c : k) (x : P.X), algebraMap k A c • x = c • x := fun c x =>
      LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp P.one_actLeft) (c ⊗ₜ[k] x)
    let e₀ : @LinearEquiv k k _ _ (RingHom.id k) (RingHom.id k) _ _ P.X P.X _ _
        (restrictModule k A (ModuleCat.of A P.X)) P.X.isModule :=
      @LinearEquiv.mk k k _ _ (RingHom.id k) (RingHom.id k) _ _ P.X P.X _ _
        (restrictModule k A (ModuleCat.of A P.X)) P.X.isModule
        (@LinearMap.mk k k _ _ (RingHom.id k) P.X P.X _ _
          (restrictModule k A (ModuleCat.of A P.X)) P.X.isModule
          ⟨id, fun _ _ => rfl⟩ fun c x => (hk c x).symm ▸ rfl)
        id (fun _ => rfl) (fun _ => rfl)
    let e : ((moduleBimod k A).obj (ModuleCat.of A P.X)).X ≅ P.X :=
      @LinearEquiv.toModuleIso k _ P.X P.X _ _
        (restrictModule k A (ModuleCat.of A P.X)) P.X.isModule e₀
    refine ⟨ModuleCat.of A P.X, ⟨Bimod.isoOfIso e ?_ ?_⟩⟩
    · exact ModuleCat.hom_ext (TensorProduct.ext' fun a x => rfl)
    · rw [actRight_eq_rightUnitor P]
      exact (rightUnitor_naturality e.hom).symm⟩

end Algebra

end TensorCat.BimoduleModelModels

/-! ### The natural numbers under maximum and addition -/

namespace TensorCat.BimoduleModelModels

open CategoryTheory MonoidalCategory


/-- The natural numbers in their order, to be tensored by maximum. -/
structure MaxNat where
  /-- The number. -/
  val : ℕ

instance : Preorder MaxNat := Preorder.lift MaxNat.val

/-- The natural numbers in their order, to be tensored by addition. -/
structure SumNat where
  /-- The number. -/
  val : ℕ

instance : Preorder SumNat := Preorder.lift SumNat.val

instance : MonoidalCategory MaxNat where
  tensorObj x y := ⟨max x.val y.val⟩
  whiskerLeft x {_ _} f := homOfLE (max_le_max (le_refl x.val) (leOfHom f))
  whiskerRight f z := homOfLE (max_le_max (leOfHom f) (le_refl z.val))
  tensorUnit := ⟨0⟩
  associator x y z := eqToIso (congrArg MaxNat.mk (max_assoc x.val y.val z.val))
  leftUnitor x := eqToIso (congrArg MaxNat.mk (Nat.zero_max x.val))
  rightUnitor x := eqToIso (congrArg MaxNat.mk (Nat.max_zero x.val))
  tensorHom_def _ _ := Subsingleton.elim _ _
  id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

instance : BraidedCategory MaxNat where
  braiding x y := eqToIso (congrArg MaxNat.mk (max_comm x.val y.val))
  braiding_naturality_right _ _ _ _ := Subsingleton.elim _ _
  braiding_naturality_left _ _ := Subsingleton.elim _ _
  hexagon_forward _ _ _ := Subsingleton.elim _ _
  hexagon_reverse _ _ _ := Subsingleton.elim _ _

instance : MonoidalCategory SumNat where
  tensorObj x y := ⟨x.val + y.val⟩
  whiskerLeft x {_ _} f := homOfLE (Nat.add_le_add (le_refl x.val) (leOfHom f))
  whiskerRight f z := homOfLE (Nat.add_le_add (leOfHom f) (le_refl z.val))
  tensorUnit := ⟨0⟩
  associator x y z := eqToIso (congrArg SumNat.mk (Nat.add_assoc x.val y.val z.val))
  leftUnitor x := eqToIso (congrArg SumNat.mk (Nat.zero_add x.val))
  rightUnitor x := eqToIso (congrArg SumNat.mk (Nat.add_zero x.val))
  tensorHom_def _ _ := Subsingleton.elim _ _
  id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

/-- The sums as numbers under maximum. -/
def sumToMax : SumNat ⥤ MaxNat where
  obj x := ⟨x.val⟩
  map f := homOfLE (show _ ≤ _ from leOfHom f)

instance : sumToMax.LaxMonoidal where
  ε := homOfLE (le_refl (0 : ℕ))
  μ x y := homOfLE (max_le (Nat.le_add_right x.val y.val) (Nat.le_add_left y.val x.val))
  μ_natural_left _ _ := Subsingleton.elim _ _
  μ_natural_right _ _ := Subsingleton.elim _ _
  associativity _ _ _ := Subsingleton.elim _ _
  left_unitality _ := Subsingleton.elim _ _
  right_unitality _ := Subsingleton.elim _ _

theorem sumToMax_isEquivalence : sumToMax.IsEquivalence where
  faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  full := ⟨fun f => ⟨homOfLE (show _ ≤ _ from leOfHom f), Subsingleton.elim _ _⟩⟩
  essSurj := ⟨fun x => ⟨⟨x.val⟩, ⟨Iso.refl _⟩⟩⟩

/-- The sums as bimodules over the unit among numbers under maximum. -/
def sumBimod : SumNat ⥤ Bimod (Mon.mk (𝟙_ MaxNat)) (Mon.mk (𝟙_ MaxNat)) :=
  sumToMax ⋙ unitBimod MaxNat

instance sumBimodUnderlyingLax :
    (sumBimod ⋙ Bimod.forget (Mon.mk (𝟙_ MaxNat))).LaxMonoidal :=
  inferInstanceAs sumToMax.LaxMonoidal

theorem sumBimod_isEquivalence : sumBimod.IsEquivalence :=
  have := sumToMax_isEquivalence
  have := unitBimod_isEquivalence MaxNat
  inferInstanceAs (sumToMax ⋙ unitBimod MaxNat).IsEquivalence

end TensorCat.BimoduleModelModels
