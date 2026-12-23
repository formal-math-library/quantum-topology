/-
Every fusion category has an induction section.
-/
import Canon.Lemmas.TensorCat.MoritaCentre.InductionSection
import Canon.Lemmas.TensorCat.MoritaCentre.InductionSummands
import Canon.Lemmas.DrinfeldCenter.Regular

/-!
# Fusion categories have induction sections

* `TensorCat.MoritaCentre.inductionSection`: the induction section of a rigid linear category
  with finite direct sums given by a finite split semisimple family one of whose members is
  isomorphic to the unit object;
* `TensorCat.MoritaCentre.nonempty_inductionSection`: the one of a fusion category over an
  algebraically closed field.
-/

universe w' w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal
open CategoryTheory.Semisimple

noncomputable section

namespace TensorCat.MoritaCentre

open CenterInduction
open DrinfeldCenter (forget halfBraiding homMk)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable [Preadditive C] [MonoidalPreadditive C]
variable {k : Type w'} [Semiring k] [Linear k C] [MonoidalLinear k C]
variable [RigidCategory C] [HasFiniteBiproducts C]
variable {ι : Type w} [Fintype ι] {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
variable (h : IsSplitSemisimple k X)

/-- The induction of `V`, as an object of the Drinfeld centre. -/
def indCenter (V : C) : DrinfeldCenter C :=
  DrinfeldCenter.mk (indObj X X' V) (CenterInduction.halfBraiding X' V h)

/-- The morphism out of an induced object that corresponds to `Φ`. -/
def indDesc {V : C} {Y : DrinfeldCenter C} (Φ : V ⟶ (forget C).obj Y) : indCenter X' h V ⟶ Y :=
  inductionDesc X' h (show Center C from Y) Φ

/-- A morphism corresponding to `Φ` restricts to `Φ` along the unit. -/
theorem inductionUnit_indDesc {V : C} {Y : DrinfeldCenter C} (Φ : V ⟶ (forget C).obj Y) :
    inductionUnit X' V h ≫ (forget C).map (indDesc X' h Φ) = Φ :=
  inductionUnit_adjHom X' h _ Φ

/-- Morphisms out of an induced object are equal when they agree along the unit. -/
theorem indCenter_hom_ext {V : C} {Y : DrinfeldCenter C} {f g : indCenter X' h V ⟶ Y}
    (hfg : inductionUnit X' V h ≫ (forget C).map f = inductionUnit X' V h ≫ (forget C).map g) :
    f = g :=
  (inductionHomEquiv X' h (show Center C from Y)).injective hfg

/-- The induction of a morphism. -/
def indMap {V W : C} (f : V ⟶ W) : indCenter X' h V ⟶ indCenter X' h W :=
  indDesc X' h (Y := indCenter X' h W) (f ≫ inductionUnit X' W h)

/-- The induction of a morphism restricts along the unit to the morphism. -/
theorem inductionUnit_indMap {V W : C} (f : V ⟶ W) :
    inductionUnit X' V h ≫ (forget C).map (indMap X' h f) = f ≫ inductionUnit X' W h :=
  inductionUnit_indDesc X' h (Y := indCenter X' h W) _

/-- The morphism `ind (Z ⊗ V) ⟶ Z ⊗ ind V` determined by `Z ◁` the unit. -/
def thetaHom (Z : DrinfeldCenter C) (V : C) :
    indCenter X' h ((forget C).obj Z ⊗ V) ⟶ Z ⊗ indCenter X' h V :=
  indDesc X' h (Y := Z ⊗ indCenter X' h V) ((forget C).obj Z ◁ inductionUnit X' V h)

/-- The morphism `thetaHom` restricts along the unit to `Z ◁` the unit. -/
theorem inductionUnit_thetaHom (Z : DrinfeldCenter C) (V : C) :
    inductionUnit X' ((forget C).obj Z ⊗ V) h ≫ (forget C).map (thetaHom X' h Z V) =
      (forget C).obj Z ◁ inductionUnit X' V h :=
  inductionUnit_indDesc X' h (Y := Z ⊗ indCenter X' h V) _

/-- The half-braiding of `Z ⊗ ind V` at a member of the family. -/
theorem tensor_indCenter_β (Z : DrinfeldCenter C) (V : C) (i : ι) :
    ((show Center C from Z ⊗ indCenter X' h V).2.β (X i)).hom =
      (α_ _ _ _).hom ≫ (forget C).obj Z ◁ sigma X' V h (X i) (X' i) ≫ (α_ _ _ _).inv ≫
        ((show Center C from Z).2.β (X i)).hom ▷ indObj X X' V ≫ (α_ _ _ _).hom := by
  rw [← induction_β_hom X' V h (X i) (X' i)]
  exact DrinfeldCenter.halfBraiding_tensorObj Z (indCenter X' h V) (X i)

/-- The morphism `thetaHom` is invertible. -/
theorem isIso_thetaHom (Z : DrinfeldCenter C) (V : C) : IsIso (thetaHom X' h Z V) :=
  have : IsIso ((forget C).map (thetaHom X' h Z V)) :=
    isIso_adjHom_whiskerLeft_inductionUnit X' h V (show Center C from Z).2
      (show Center C from Z ⊗ indCenter X' h V).2 (tensor_indCenter_β X' h Z V)
  isIso_of_reflects_iso _ (forget C)

/-- The induction functor. -/
def indFunctor : C ⥤ DrinfeldCenter C where
  obj V := indCenter X' h V
  map f := indMap X' h f
  map_id V := indCenter_hom_ext X' h (by
    rw [inductionUnit_indMap, CategoryTheory.Functor.map_id, Category.id_comp]
    exact (Category.comp_id _).symm)
  map_comp f g := indCenter_hom_ext X' h (by
    rw [inductionUnit_indMap, Functor.map_comp]
    refine Eq.trans ?_ ((eq_whisker (inductionUnit_indMap X' h f) _).symm.trans
      (Category.assoc _ _ _))
    simp only [Category.assoc]
    exact (whisker_eq f (inductionUnit_indMap X' h g).symm).trans (Category.assoc _ _ _).symm)

/-- Restriction along the unit of a composite beginning with an induced morphism. -/
theorem inductionUnit_indMap_comp {V W : C} (f : V ⟶ W) {Y : DrinfeldCenter C}
    (g : indCenter X' h W ⟶ Y) :
    inductionUnit X' V h ≫ (forget C).map (indMap X' h f ≫ g) =
      f ≫ inductionUnit X' W h ≫ (forget C).map g :=
  Eq.trans (whisker_eq (inductionUnit X' V h) ((forget C).map_comp (indMap X' h f) g))
    ((Category.assoc (inductionUnit X' V h) ((forget C).map (indMap X' h f))
      ((forget C).map g)).symm.trans
    ((eq_whisker (inductionUnit_indMap X' h f) ((forget C).map g)).trans
      (Category.assoc f (inductionUnit X' W h) ((forget C).map g))))

/-- Restriction along the unit of a composite beginning with `thetaHom`. -/
theorem inductionUnit_thetaHom_comp (Z : DrinfeldCenter C) (V : C) {Y : DrinfeldCenter C}
    (g : Z ⊗ indCenter X' h V ⟶ Y) :
    inductionUnit X' ((forget C).obj Z ⊗ V) h ≫ (forget C).map (thetaHom X' h Z V ≫ g) =
      (forget C).obj Z ◁ inductionUnit X' V h ≫ (forget C).map g :=
  Eq.trans (whisker_eq (inductionUnit X' ((forget C).obj Z ⊗ V) h)
      ((forget C).map_comp (thetaHom X' h Z V) g))
    ((Category.assoc (inductionUnit X' ((forget C).obj Z ⊗ V) h)
      ((forget C).map (thetaHom X' h Z V)) ((forget C).map g)).symm.trans
    (eq_whisker (inductionUnit_thetaHom X' h Z V) ((forget C).map g)))

/-- Induction is additive. -/
theorem indMap_add {V W : C} (f g : V ⟶ W) :
    indMap X' h (f + g) = indMap X' h f + indMap X' h g := by
  refine indCenter_hom_ext X' h ((inductionUnit_indMap X' h (f + g)).trans ?_)
  rw [Preadditive.add_comp, ← inductionUnit_indMap, ← inductionUnit_indMap,
    DrinfeldCenter.forget_map_add]
  exact (Preadditive.comp_add _ _ _ _ _ _).symm

/-- Induction is linear. -/
theorem indMap_smul {V W : C} (c : k) (f : V ⟶ W) :
    indMap X' h (c • f) = c • indMap X' h f := by
  refine indCenter_hom_ext X' h ((inductionUnit_indMap X' h (c • f)).trans ?_)
  rw [Linear.smul_comp, ← inductionUnit_indMap, DrinfeldCenter.forget_map_smul]
  exact (Linear.comp_smul _ _ _ _ _ _).symm

/-- `thetaHom` is natural in the object of the centre. -/
theorem thetaHom_naturality_left {Z Z' : DrinfeldCenter C} (f : Z ⟶ Z') (V : C) :
    indMap X' h ((forget C).map f ▷ V) ≫ thetaHom X' h Z' V =
      thetaHom X' h Z V ≫ f ▷ indCenter X' h V := by
  refine indCenter_hom_ext X' h ((inductionUnit_indMap_comp X' h _ _).trans
    (Eq.trans ?_ (inductionUnit_thetaHom_comp X' h Z V _).symm))
  rw [inductionUnit_thetaHom]
  exact (whisker_exchange ((forget C).map f) (inductionUnit X' V h)).symm

/-- `thetaHom` is natural in the object of `C`. -/
theorem thetaHom_naturality_right (Z : DrinfeldCenter C) {V W : C} (g : V ⟶ W) :
    indMap X' h ((forget C).obj Z ◁ g) ≫ thetaHom X' h Z W =
      thetaHom X' h Z V ≫ Z ◁ indMap X' h g := by
  refine indCenter_hom_ext X' h ((inductionUnit_indMap_comp X' h _ _).trans
    (Eq.trans ?_ (inductionUnit_thetaHom_comp X' h Z V _).symm))
  rw [inductionUnit_thetaHom]
  exact ((MonoidalCategory.whiskerLeft_comp _ g (inductionUnit X' W h)).symm.trans
    (congrArg (fun m => (forget C).obj Z ◁ m) (inductionUnit_indMap X' h g).symm)).trans
    (MonoidalCategory.whiskerLeft_comp _ _ _)

/-- `thetaHom` of a tensor product. -/
theorem thetaHom_tensor (Z Z' : DrinfeldCenter C) (V : C) :
    thetaHom X' h (Z ⊗ Z') V =
      indMap X' h (α_ ((forget C).obj Z) ((forget C).obj Z') V).hom ≫
        thetaHom X' h Z ((forget C).obj Z' ⊗ V) ≫ Z ◁ thetaHom X' h Z' V ≫
          (α_ Z Z' (indCenter X' h V)).inv := by
  refine indCenter_hom_ext X' h ((inductionUnit_thetaHom X' h (Z ⊗ Z') V).trans
    (Eq.trans ?_ (inductionUnit_indMap_comp X' h _ _).symm))
  rw [inductionUnit_thetaHom_comp, Functor.map_comp, DrinfeldCenter.forget_map_whiskerLeft,
    DrinfeldCenter.forget_map_associator_inv]
  refine Eq.trans ?_ (whisker_eq _ (Category.assoc _ _ _))
  exact (tensor_whiskerLeft ((forget C).obj Z) ((forget C).obj Z')
    (inductionUnit X' V h)).trans (whisker_eq _ (eq_whisker
    ((congrArg (fun m => (forget C).obj Z ◁ m) (inductionUnit_thetaHom X' h Z' V).symm).trans
      (MonoidalCategory.whiskerLeft_comp _ _ _)) _))

/-- `thetaHom` of the unit of the centre. -/
theorem thetaHom_unit (V : C) :
    thetaHom X' h (𝟙_ (DrinfeldCenter C)) V =
      indMap X' h (λ_ V).hom ≫ (λ_ (indCenter X' h V)).inv := by
  refine indCenter_hom_ext X' h ((inductionUnit_thetaHom X' h _ V).trans
    (Eq.trans ?_ (inductionUnit_indMap_comp X' h _ _).symm))
  rw [DrinfeldCenter.forget_map_leftUnitor_inv]
  exact id_whiskerLeft _

variable (u : ι) (e : X u ≅ 𝟙_ C)

/-- The induction section given by a finite split semisimple family with a member isomorphic to
the unit object. -/
def inductionSection : InductionSection k C where
  J := indFunctor X' h
  J_additive := ⟨fun {_ _ f g} => indMap_add X' h f g⟩
  J_linear := ⟨fun f c => indMap_smul X' h c f⟩
  η V := inductionUnit X' V h
  κ V := kappa X' u e V
  η_naturality f := (inductionUnit_indMap X' h f).symm
  κ_naturality f := kappa_naturality X' h u e f
  η_κ V := inductionUnit_kappa X' h u e V
  hom_ext _ _ hfg := indCenter_hom_ext X' h hfg
  θ Z V := @asIso _ _ _ _ (thetaHom X' h Z V) (isIso_thetaHom X' h Z V)
  θ_naturality_left f V := thetaHom_naturality_left X' h f V
  θ_naturality_right Z _ _ g := thetaHom_naturality_right X' h Z g
  θ_tensor Z Z' V := thetaHom_tensor X' h Z Z' V
  θ_unit V := thetaHom_unit X' h V
  η_θ Z V := inductionUnit_thetaHom X' h Z V
  θ_κ Z V := adjHom_whiskerLeft_kappa X' h u e V (show Center C from Z).2
    (show Center C from Z ⊗ indCenter X' h V).2 (tensor_indCenter_β X' h Z V)
  exists_loop_eq_sum d := exists_loop_eq_sum X' h u e d dᘁ

/-- **A fusion category over an algebraically closed field has an induction section.** -/
theorem nonempty_inductionSection (k : Type w') [Field k] [IsAlgClosed k] (D : Type u)
    [Category.{v} D] [Preadditive D] [MonoidalCategory D] [MonoidalPreadditive D] [Linear k D]
    [MonoidalLinear k D] [IsFusion k D] : Nonempty (InductionSection k D) := by
  obtain ⟨R⟩ := IsMultitensor.rigid (k := k) (C := D)
  have := SimpleClass.finite_of_isFiniteAbelian k D
  let _ : Fintype (SimpleClass D) := Fintype.ofFinite _
  have h := isSplitSemisimple_out k (inferInstance : IsFusion k D)
  have : Simple (𝟙_ D) := IsFusion.simple_unit k D
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (𝟙_ D)
  obtain ⟨ab, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := D)
  have : HasFiniteBiproducts D := Abelian.hasFiniteBiproducts
  exact ⟨inductionSection (fun a : SimpleClass D => ((a.out)ᘁ : D)) h _ e⟩

end TensorCat.MoritaCentre
