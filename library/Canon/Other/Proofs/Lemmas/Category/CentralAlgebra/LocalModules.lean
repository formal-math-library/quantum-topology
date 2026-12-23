import Canon.Other.Proofs.Category.Ribbon
import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.Absorbing
import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.Completion
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.ObjectProperty.Retract

/-!
# The braided category of local modules

A module over a commutative algebra in a braided category, presented as a summand of a free module,
is local when its idempotent absorbs the double braiding with the algebra. Local modules form a
monoidal subcategory of all modules, closed under duals and retracts, on which the braiding of the
generators is a braiding. It is a ribbon category when the algebra has trivial twist.
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory ExactPairing
open scoped MonObj

namespace Canon

universe v u

variable {Q : Type u} [Category.{v} Q] [MonoidalCategory Q] [BraidedCategory Q] {A : Q}
  [MonObj A] [IsCommMonObj A]

open CentralAlgebra FreeModule

omit [IsCommMonObj A] in
/-- The identity of the unit absorbs the double braiding. -/
theorem FreeModule.absorbsMonodromy_id_unit :
    AbsorbsMonodromy (𝟙 (𝟙_ (FreeModule (centralOf A)))) := by
  simp [AbsorbsMonodromy]

variable (A) in
/-- The local modules among the modules over `A`. -/
abbrev isLocalModule : ObjectProperty (ModuleCompletion (centralOf A)) :=
  fun P => AbsorbsMonodromy P.p

instance : (isLocalModule A).IsMonoidal where
  prop_unit := absorbsMonodromy_id_unit
  prop_tensor _ _ h h' := h.tensor h'

instance : (isLocalModule A).IsStableUnderRetracts where
  of_retract {P R} r h := by
    have h' : r.i.f ≫ r.r.f = P.p := congrArg Karoubi.Hom.f r.retract
    change AbsorbsMonodromy P.p
    rw [← h', ← Karoubi.comp_p r.i, Category.assoc]
    exact (h.comp _).comp_left _

variable (A) in
/-- The category of local modules over `A`. -/
abbrev LocalModules :=
  (isLocalModule A).FullSubcategory

namespace LocalModules

omit [IsCommMonObj A] in
/-- Maps of local modules absorb the double braiding. -/
theorem absorbsMonodromy_hom {P R : LocalModules A} (f : P ⟶ R) :
    AbsorbsMonodromy f.hom.f := by
  rw [← Karoubi.p_comp f.hom]
  exact P.property.comp _

/-- The braiding commutes with tensor products of maps when the second absorbs. -/
theorem tensor_comp_braid {X X' Y Y' : FreeModule (centralOf A)} (f : X ⟶ X') {g : Y ⟶ Y'}
    (hg : AbsorbsMonodromy g) {W : FreeModule (centralOf A)} (h : Y' ⊗ X' ⟶ W) :
    (f ⊗ₘ g) ≫ (braid X' Y').hom ≫ h = (braid X Y).hom ≫ (g ⊗ₘ f) ≫ h := by
  rw [← Category.assoc, hg.tensorHom_comp_braid f, Category.assoc]

omit [IsCommMonObj A] in
/-- The braiding with a product in the first place. -/
theorem braid_tensor_left (X Y Z : FreeModule (centralOf A)) :
    (braid (X ⊗ Y) Z).hom = (α_ X Y Z).hom ≫ X ◁ (braid Y Z).hom ≫ (α_ X Z Y).inv ≫
      (braid X Z).hom ▷ Y ≫ (α_ Z X Y).hom := by
  refine hom_ext ?_
  simp only [FreeModule.comp_map, whiskerLeft_map, whiskerRight_map, braid_hom_map,
    associator_hom_map, associator_inv_map, tensor_of, BraidedCategory.braiding_tensor_left_hom,
    comp_whiskerRight, swap, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    Iso.symm_hom, Iso.symm_inv, Category.assoc]
  symm
  calc _ = (α_ X.of Y.of Z.of).hom ▷ A ⊗≫ X.of ◁ (β_ Y.of Z.of).hom ▷ A ⊗≫
        ((X.of ⊗ Z.of) ◁ (β_ Y.of A).hom ≫ (β_ X.of Z.of).hom ▷ (A ⊗ Y.of)) ⊗≫
          (Z.of ⊗ X.of) ◁ (β_ Y.of A).inv ⊗≫ 𝟙 _ := by monoidal
    _ = (α_ X.of Y.of Z.of).hom ▷ A ⊗≫ X.of ◁ (β_ Y.of Z.of).hom ▷ A ⊗≫
        (β_ X.of Z.of).hom ▷ (Y.of ⊗ A) ⊗≫
          (Z.of ⊗ X.of) ◁ ((β_ Y.of A).hom ≫ (β_ Y.of A).inv) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = _ := by rw [Iso.hom_inv_id]; monoidal

/-- Idempotents around the braiding collapse when the second absorbs. -/
theorem idem_comp_braid {X Y : FreeModule (centralOf A)} {p : X ⟶ X} (hp : p ≫ p = p) {q : Y ⟶ Y}
    (hq : q ≫ q = q) (hq' : AbsorbsMonodromy q) {W : FreeModule (centralOf A)} (h : Y ⊗ X ⟶ W) :
    (p ⊗ₘ q) ≫ (braid X Y).hom ≫ (q ⊗ₘ p) ≫ h = (p ⊗ₘ q) ≫ (braid X Y).hom ≫ h := by
  rw [← tensor_comp_braid p hq', tensorHom_comp_tensorHom_assoc, hp, hq]

/-- The braiding of two local modules. -/
def braiding (P R : LocalModules A) : P ⊗ R ≅ R ⊗ P :=
  (isLocalModule A).isoMk
    { hom := ⟨(P.obj.p ⊗ₘ R.obj.p) ≫ (braid P.obj.X R.obj.X).hom, by
        change (P.obj.p ⊗ₘ R.obj.p) ≫ ((P.obj.p ⊗ₘ R.obj.p) ≫ (braid P.obj.X R.obj.X).hom) ≫
          (R.obj.p ⊗ₘ P.obj.p) = _
        rw [R.property.tensorHom_comp_braid]
        simp only [Category.assoc, tensorHom_comp_tensorHom, Karoubi.idem]
        rw [← Category.assoc, R.property.tensorHom_comp_braid, Category.assoc,
          tensorHom_comp_tensorHom, Karoubi.idem, Karoubi.idem]⟩
      inv := ⟨(R.obj.p ⊗ₘ P.obj.p) ≫ (braid P.obj.X R.obj.X).inv, by
        change (R.obj.p ⊗ₘ P.obj.p) ≫ ((R.obj.p ⊗ₘ P.obj.p) ≫ (braid P.obj.X R.obj.X).inv) ≫
          (P.obj.p ⊗ₘ R.obj.p) = _
        rw [← cancel_mono (braid P.obj.X R.obj.X).hom]
        simp only [Category.assoc, R.property.tensorHom_comp_braid, Iso.inv_hom_id_assoc,
          Iso.inv_hom_id, Category.comp_id, tensorHom_comp_tensorHom, Karoubi.idem]⟩
      hom_inv_id := Karoubi.hom_ext _ _ <| by
        change ((P.obj.p ⊗ₘ R.obj.p) ≫ (braid P.obj.X R.obj.X).hom) ≫
          (R.obj.p ⊗ₘ P.obj.p) ≫ (braid P.obj.X R.obj.X).inv = P.obj.p ⊗ₘ R.obj.p
        rw [← cancel_mono (braid P.obj.X R.obj.X).hom]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rw [← R.property.tensorHom_comp_braid, tensorHom_comp_tensorHom_assoc, Karoubi.idem,
          Karoubi.idem]
      inv_hom_id := Karoubi.hom_ext _ _ <| by
        change ((R.obj.p ⊗ₘ P.obj.p) ≫ (braid P.obj.X R.obj.X).inv) ≫
          (P.obj.p ⊗ₘ R.obj.p) ≫ (braid P.obj.X R.obj.X).hom = R.obj.p ⊗ₘ P.obj.p
        rw [R.property.tensorHom_comp_braid]
        simp }

instance : BraidedCategory (LocalModules A) where
  braiding := braiding
  braiding_naturality_right P {R S} f := ObjectProperty.hom_ext _ <| Karoubi.hom_ext _ _ <| by
    change (P.obj.p ⊗ₘ f.hom.f) ≫ (P.obj.p ⊗ₘ S.obj.p) ≫ (braid P.obj.X S.obj.X).hom =
      ((P.obj.p ⊗ₘ R.obj.p) ≫ (braid P.obj.X R.obj.X).hom) ≫ (f.hom.f ⊗ₘ P.obj.p)
    simp only [Category.assoc, ← (absorbsMonodromy_hom f).tensorHom_comp_braid,
      tensorHom_comp_tensorHom_assoc, Karoubi.idem, Karoubi.p_comp, Karoubi.comp_p]
  braiding_naturality_left {P R} f S := ObjectProperty.hom_ext _ <| Karoubi.hom_ext _ _ <| by
    change (f.hom.f ⊗ₘ S.obj.p) ≫ (R.obj.p ⊗ₘ S.obj.p) ≫ (braid R.obj.X S.obj.X).hom =
      ((P.obj.p ⊗ₘ S.obj.p) ≫ (braid P.obj.X S.obj.X).hom) ≫ (S.obj.p ⊗ₘ f.hom.f)
    simp only [Category.assoc, ← S.property.tensorHom_comp_braid,
      tensorHom_comp_tensorHom_assoc, Karoubi.idem, Karoubi.p_comp, Karoubi.comp_p]
  hexagon_forward P R S := ObjectProperty.hom_ext _ <| Karoubi.hom_ext _ _ <| by
    set p := P.obj.p
    set q := R.obj.p
    set r := S.obj.p
    have hp : p ≫ p = p := P.obj.idem
    have hq : q ≫ q = q := R.obj.idem
    have hr : r ≫ r = r := S.obj.idem
    have hqr : (q ⊗ₘ r) ≫ (q ⊗ₘ r) = q ⊗ₘ r := by rw [tensorHom_comp_tensorHom, hq, hr]
    change (((p ⊗ₘ q) ⊗ₘ r) ≫ (α_ _ _ _).hom) ≫
        ((p ⊗ₘ (q ⊗ₘ r)) ≫ (braid P.obj.X (R.obj.X ⊗ S.obj.X)).hom) ≫
          (((q ⊗ₘ r) ⊗ₘ p) ≫ (α_ _ _ _).hom) =
      (((p ⊗ₘ q) ≫ (braid P.obj.X R.obj.X).hom) ⊗ₘ r) ≫
        (((q ⊗ₘ p) ⊗ₘ r) ≫ (α_ _ _ _).hom) ≫ (q ⊗ₘ (p ⊗ₘ r) ≫ (braid P.obj.X S.obj.X).hom)
    have c : (braid P.obj.X R.obj.X).hom ▷ S.obj.X ≫ ((q ⊗ₘ p) ⊗ₘ r) =
        ((p ⊗ₘ q) ⊗ₘ r) ≫ (braid P.obj.X R.obj.X).hom ▷ S.obj.X := by
      rw [whiskerRight_comp_tensorHom, tensorHom_comp_whiskerRight,
        R.property.tensorHom_comp_braid p]
    rw [← tensorHom_comp_whiskerRight, ← tensorHom_comp_whiskerLeft]
    simp only [Category.assoc]
    rw [idem_comp_braid hp hqr (R.property.tensor S.property), ← associator_naturality_assoc,
      ← associator_naturality_assoc, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hp, hq, hr, reassoc_of% c,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, hp, hq, hr, braid_tensor_right]
    simp
  hexagon_reverse P R S := ObjectProperty.hom_ext _ <| Karoubi.hom_ext _ _ <| by
    set p := P.obj.p
    set q := R.obj.p
    set r := S.obj.p
    have hp : p ≫ p = p := P.obj.idem
    have hq : q ≫ q = q := R.obj.idem
    have hr : r ≫ r = r := S.obj.idem
    have hpq : (p ⊗ₘ q) ≫ (p ⊗ₘ q) = p ⊗ₘ q := by rw [tensorHom_comp_tensorHom, hp, hq]
    change ((p ⊗ₘ (q ⊗ₘ r)) ≫ (α_ _ _ _).inv) ≫
        (((p ⊗ₘ q) ⊗ₘ r) ≫ (braid (P.obj.X ⊗ R.obj.X) S.obj.X).hom) ≫
          ((r ⊗ₘ (p ⊗ₘ q)) ≫ (α_ _ _ _).inv) =
      (p ⊗ₘ (q ⊗ₘ r) ≫ (braid R.obj.X S.obj.X).hom) ≫
        ((p ⊗ₘ (r ⊗ₘ q)) ≫ (α_ _ _ _).inv) ≫ (((p ⊗ₘ r) ≫ (braid P.obj.X S.obj.X).hom) ⊗ₘ q)
    have c : P.obj.X ◁ (braid R.obj.X S.obj.X).hom ≫ (p ⊗ₘ (r ⊗ₘ q)) =
        (p ⊗ₘ (q ⊗ₘ r)) ≫ P.obj.X ◁ (braid R.obj.X S.obj.X).hom := by
      rw [whiskerLeft_comp_tensorHom, tensorHom_comp_whiskerLeft,
        S.property.tensorHom_comp_braid q]
    rw [← tensorHom_comp_whiskerRight, ← tensorHom_comp_whiskerLeft]
    simp only [Category.assoc]
    rw [idem_comp_braid hpq hr S.property, ← associator_inv_naturality_assoc,
      ← associator_inv_naturality_assoc, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hp, hq,
      hr, reassoc_of% c, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, hp, hq, hr,
      braid_tensor_left]
    simp

instance [RigidCategory Q] : RightRigidCategory (LocalModules A) where
  rightDual P :=
    letI R : LocalModules A := ⟨P.objᘁ, by
      change AbsorbsMonodromy (rightAdjointMate P.obj.p)
      have h := P.property.bend (ε_ P.obj.X P.obj.Xᘁ) (η_ P.obj.X P.obj.Xᘁ)
      convert h using 1
      simp only [rightAdjointMate]
      monoidal⟩
    { rightDual := R
      exact :=
        { evaluation' := ObjectProperty.homMk (ε_ P.obj P.objᘁ)
          coevaluation' := ObjectProperty.homMk (η_ P.obj P.objᘁ)
          evaluation_coevaluation' := by
            ext1; exact ExactPairing.evaluation_coevaluation P.obj P.objᘁ
          coevaluation_evaluation' := by
            ext1; exact ExactPairing.coevaluation_evaluation P.obj P.objᘁ } }

instance [RigidCategory Q] : LeftRigidCategory (LocalModules A) where
  leftDual P :=
    { leftDual := Pᘁ
      exact := BraidedCategory.exactPairing_swap P Pᘁ }

instance [RigidCategory Q] : RigidCategory (LocalModules A) where

section Ribbon

variable [RigidCategory Q] [RibbonCategory Q]

/-- The twist of the generator, as an automorphism of a free module. -/
def generatorTwist (X : FreeModule (centralOf A)) : X ≅ X :=
  (FreeModule.free (centralOf A)).mapIso (RibbonCategory.twist X.of)

omit [IsCommMonObj A] in
/-- The twist of the generator, in `Q`. -/
@[simp]
theorem generatorTwist_hom_map (X : FreeModule (centralOf A)) :
    (generatorTwist X).hom.map = (RibbonCategory.twist X.of).hom ▷ A :=
  rfl

/-- The twist of the generator of a product is balanced. -/
theorem generatorTwist_tensor (X Y : FreeModule (centralOf A)) :
    (generatorTwist (X ⊗ Y)).hom = (braid X Y).hom ≫ (braid Y X).hom ≫
      ((generatorTwist X).hom ⊗ₘ (generatorTwist Y).hom) := by
  have h : (generatorTwist X).hom ⊗ₘ (generatorTwist Y).hom =
      (FreeModule.free (centralOf A)).map
        ((RibbonCategory.twist X.of).hom ⊗ₘ (RibbonCategory.twist Y.of).hom) := by
    rw [Functor.Monoidal.map_tensor]
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  rw [h]
  refine hom_ext ?_
  change (RibbonCategory.twist (X.of ⊗ Y.of)).hom ▷ A = (β_ X.of Y.of).hom ▷ A ≫
    (β_ Y.of X.of).hom ▷ A ≫
      ((RibbonCategory.twist X.of).hom ⊗ₘ (RibbonCategory.twist Y.of).hom) ▷ A
  simp [RibbonCategory.twist_tensor]

omit [RibbonCategory Q] in
/-- The free module functor preserves mates. -/
theorem free_map_rightAdjointMate {X Y : Q} (f : X ⟶ Y) :
    rightAdjointMate ((FreeModule.free (centralOf A)).map f) =
      (FreeModule.free (centralOf A)).map (rightAdjointMate f) := by
  let F := FreeModule.free (centralOf A)
  let g : (F.obj Y)ᘁ ⟶ (F.obj X)ᘁ := F.map (rightAdjointMate f)
  have h : g ▷ F.obj X ≫ ε_ (F.obj X) (F.obj X)ᘁ =
      rightAdjointMate (F.map f) ▷ F.obj X ≫ ε_ (F.obj X) (F.obj X)ᘁ := by
    rw [rightAdjointMate_comp_evaluation]
    change F.map (rightAdjointMate f) ▷ F.obj X ≫ Functor.LaxMonoidal.μ F Xᘁ X ≫
        F.map (ε_ X Xᘁ) ≫ Functor.OplaxMonoidal.η F =
      F.obj Yᘁ ◁ F.map f ≫ Functor.LaxMonoidal.μ F Yᘁ Y ≫ F.map (ε_ Y Yᘁ) ≫
        Functor.OplaxMonoidal.η F
    rw [Functor.LaxMonoidal.μ_natural_left_assoc, ← F.map_comp_assoc,
      rightAdjointMate_comp_evaluation, F.map_comp_assoc,
      ← Functor.LaxMonoidal.μ_natural_right_assoc]
  have h' := congrArg (tensorRightHomEquiv _ (F.obj X) (F.obj X)ᘁ _) h
  rw [tensorRightHomEquiv_whiskerRight_comp_evaluation,
    tensorRightHomEquiv_whiskerRight_comp_evaluation] at h'
  exact ((cancel_mono _).1 h').symm

/-- The mate of the twist of a generator is the twist of the dual generator. -/
theorem rightAdjointMate_generatorTwist (X : FreeModule (centralOf A)) :
    rightAdjointMate (generatorTwist X).hom = (generatorTwist Xᘁ).hom :=
  (free_map_rightAdjointMate (A := A) (RibbonCategory.twist X.of).hom).trans
    (congrArg (FreeModule.free (centralOf A)).map (RibbonCategory.twist_rightDual X.of).symm)

variable (hθ : (RibbonCategory.twist A).hom = 𝟙 A)

include hθ

omit [IsCommMonObj A] in
/-- Before an absorbing map, absorbing maps commute with the twists of the generators. -/
theorem twist_comp {Z W W' : FreeModule (centralOf A)} {f : Z ⟶ W} (hf : AbsorbsMonodromy f)
    {q : W ⟶ W'} (hq : AbsorbsMonodromy q) :
    f ≫ (generatorTwist W).hom ≫ q = (generatorTwist Z).hom ≫ f ≫ q := by
  have key : ∀ {U V : FreeModule (centralOf A)} {g : U ⟶ V}, AbsorbsMonodromy g →
      (RibbonCategory.twist (U.of ⊗ A)).hom ≫ g.map =
        (RibbonCategory.twist U.of).hom ▷ A ≫ g.map := by
    intro U V g hg
    have h : (β_ U.of A).hom ≫ (β_ A U.of).hom ≫ (RibbonCategory.twist U.of).hom ▷ A =
        (RibbonCategory.twist U.of).hom ▷ A ≫ (β_ U.of A).hom ≫ (β_ A U.of).hom := by
      rw [BraidedCategory.braiding_naturality_left_assoc,
          ← BraidedCategory.braiding_naturality_right]
    rw [RibbonCategory.twist_tensor, hθ, tensorHom_id, h, Category.assoc, hg]
  refine hom_ext ?_
  simp only [FreeModule.comp_map, generatorTwist_hom_map]
  rw [← key hq, RibbonCategory.twist_naturality_assoc, reassoc_of% (key hf)]

/-- An absorbing idempotent commutes with the twist of the generator. -/
theorem idem_comp_twist (P : LocalModules A) :
    P.obj.p ≫ (generatorTwist P.obj.X).hom ≫ P.obj.p = (generatorTwist P.obj.X).hom ≫ P.obj.p := by
  rw [twist_comp hθ P.property P.property, Karoubi.idem]

/-- An absorbing idempotent commutes with the inverse twist of the generator. -/
theorem idem_comp_twist_inv (P : LocalModules A) :
    P.obj.p ≫ (generatorTwist P.obj.X).inv ≫ P.obj.p = (generatorTwist P.obj.X).inv ≫ P.obj.p := by
  rw [← cancel_epi (generatorTwist P.obj.X).hom,
      ← twist_comp hθ P.property (P.property.comp_left _),
    Iso.hom_inv_id_assoc, Karoubi.idem]

/-- The twist of a local module. -/
def twist (P : LocalModules A) : P ≅ P :=
  (isLocalModule A).isoMk
    { hom := ⟨(generatorTwist P.obj.X).hom ≫ P.obj.p, by
        rw [Category.assoc, Karoubi.idem, idem_comp_twist hθ]⟩
      inv := ⟨(generatorTwist P.obj.X).inv ≫ P.obj.p, by
        rw [Category.assoc, Karoubi.idem, idem_comp_twist_inv hθ]⟩
      hom_inv_id := Karoubi.hom_ext _ _ <| by
        change ((generatorTwist P.obj.X).hom ≫ P.obj.p) ≫
          (generatorTwist P.obj.X).inv ≫ P.obj.p = P.obj.p
        rw [Category.assoc, idem_comp_twist_inv hθ, Iso.hom_inv_id_assoc]
      inv_hom_id := Karoubi.hom_ext _ _ <| by
        change ((generatorTwist P.obj.X).inv ≫ P.obj.p) ≫
          (generatorTwist P.obj.X).hom ≫ P.obj.p = P.obj.p
        rw [Category.assoc, idem_comp_twist hθ, Iso.inv_hom_id_assoc] }

/-- Local modules form a ribbon category. -/
@[instance_reducible]
def ribbonCategory : RibbonCategory (LocalModules A) where
  twist := twist hθ
  twist_naturality {P R} f := ObjectProperty.hom_ext _ <| Karoubi.hom_ext _ _ <| by
    change f.hom.f ≫ (generatorTwist R.obj.X).hom ≫ R.obj.p =
      ((generatorTwist P.obj.X).hom ≫ P.obj.p) ≫ f.hom.f
    rw [twist_comp hθ (absorbsMonodromy_hom f) R.property]
    simp
  twist_tensor P R := ObjectProperty.hom_ext _ <| Karoubi.hom_ext _ _ <| by
    change (generatorTwist (P.obj.X ⊗ R.obj.X)).hom ≫ (P.obj.p ⊗ₘ R.obj.p) =
      ((P.obj.p ⊗ₘ R.obj.p) ≫ (braid P.obj.X R.obj.X).hom) ≫
        ((R.obj.p ⊗ₘ P.obj.p) ≫ (braid R.obj.X P.obj.X).hom) ≫
          (((generatorTwist P.obj.X).hom ≫ P.obj.p) ⊗ₘ ((generatorTwist R.obj.X).hom ≫ R.obj.p))
    rw [Category.assoc, Category.assoc,
      idem_comp_braid P.obj.idem R.obj.idem R.property,
      tensor_comp_braid P.obj.p R.property, tensor_comp_braid R.obj.p P.property,
      tensorHom_comp_tensorHom, idem_comp_twist hθ, idem_comp_twist hθ,
      ← tensorHom_comp_tensorHom, generatorTwist_tensor]
    simp
  twist_rightDual P := ObjectProperty.hom_ext _ <| Karoubi.hom_ext _ _ <| by
    have e : (rightAdjointMate (twist hθ P).hom).hom = rightAdjointMate (twist hθ P).hom.hom := rfl
    rw [e, karoubi_rightAdjointMate_f]
    change (generatorTwist (P.obj.X)ᘁ).hom ≫ rightAdjointMate P.obj.p =
      rightAdjointMate ((generatorTwist P.obj.X).hom ≫ P.obj.p)
    rw [← idem_comp_twist hθ P, comp_rightAdjointMate, comp_rightAdjointMate,
      rightAdjointMate_generatorTwist, Category.assoc]
    exact (idem_comp_twist hθ Pᘁ).symm

end Ribbon

end LocalModules

end Canon
