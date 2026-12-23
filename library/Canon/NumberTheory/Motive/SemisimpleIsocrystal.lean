import Canon.AlgebraicGeometry.Group.Reductive
import Canon.NumberTheory.Motive.BObject
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.RingTheory.WittVector.Isocrystal


set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory
open scoped Isocrystal TensorProduct

namespace WittVector

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]

def FractionRing.frobeniusFixedField : Subfield K(p, k) :=
  φ(p, k).eqLocusField (RingHom.id _)

set_option hygiene false in
local notation "L₀" => FractionRing.frobeniusFixedField p k
variable {p k} (r : ℕ) (hr : ∀ c : K(p, k), φ(p, k)^[r] c = c)
  (V : Type) [AddCommGroup V] [Isocrystal p k V]

def Isocrystal.frobeniusPow : Module.End K(p, k) V where
  toFun := (Φ(p, k) : V → V)^[r]
  map_add' := iterate_map_add (Φ(p, k) : V ≃ᶠˡ[p, k] V) r
  map_smul' c x := by
    have key : ∀ (n : ℕ) (c : K(p, k)) (x : V), (Φ(p, k) : V → V)^[n]
        (c • x) = φ(p, k)^[n] c • (Φ(p, k) : V → V)^[n] x := by
      intro n; induction n with
      | zero => intro c x; rfl
      | succ n ih => intro c x; simp only [Function.iterate_succ_apply, LinearEquiv.map_smulₛₗ, ih]
    rw [key, hr]; rfl

def Isocrystal.endFrob : Subalgebra L₀ (Module.End K(p, k) V) where
  carrier := {f | ∀ x, Φ(p, k) (f x) = f (Φ(p, k) x)}
  mul_mem' hf hg x := (hf _).trans (congrArg _ (hg x))
  add_mem' hf hg x := by simp only [LinearMap.add_apply, map_add, hf x, hg x]
  algebraMap_mem' c x := by
    show Φ(p, k) ((c : K(p, k)) • x) = (c : K(p, k)) • Φ(p, k) x
    rw [LinearEquiv.map_smulₛₗ]; exact congrArg (· • _) c.2

def Isocrystal.IsSemisimple : Prop :=
  Nat.card k = p ^ r ∧ FiniteDimensional K(p, k) V ∧ (Isocrystal.frobeniusPow r hr V).IsSemisimple

def Isocrystal.homSubmodule (W : Type) [AddCommGroup W] [Isocrystal p k W] :
    Submodule L₀ (V →ₗ[K(p, k)] W) where
  carrier := {f | ∀ x, Φ(p, k) (f x) = f (Φ(p, k) x)}
  add_mem' hf hg x := by simp only [LinearMap.add_apply, map_add, hf x, hg x]
  zero_mem' x := by simp only [LinearMap.zero_apply, map_zero]
  smul_mem' c f hf x := by
    show Φ(p, k) ((c : K(p, k)) • f x) = (c : K(p, k)) • f (Φ(p, k) x)
    rw [LinearEquiv.map_smulₛₗ, hf x]; exact congrArg (· • _) c.2

set_option hygiene false in
local notation "𝓗" => Isocrystal.homSubmodule (p := p) (k := k)
variable (p k)

structure SemisimpleIsocrystal where
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [isocrystal : Isocrystal p k carrier]
  isSemisimple : Isocrystal.IsSemisimple r hr carrier

attribute [instance] SemisimpleIsocrystal.addCommGroup SemisimpleIsocrystal.isocrystal

namespace SemisimpleIsocrystal

instance category : Category (SemisimpleIsocrystal p k r hr) where
  Hom X Y := 𝓗 X.carrier Y.carrier
  id _ := ⟨LinearMap.id, fun _ => rfl⟩
  comp f g := ⟨g.1 ∘ₗ f.1, fun x => (g.2 _).trans (congrArg g.1 (f.2 x))⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

instance preadditive : Preadditive (SemisimpleIsocrystal p k r hr) where
  homGroup X Y := inferInstanceAs (AddCommGroup (𝓗 X.carrier Y.carrier))
  add_comp _ Y Z _ _ g :=
    Subtype.ext (LinearMap.ext fun _ => map_add (g : 𝓗 Y.carrier Z.carrier).1 _ _)
  comp_add _ _ _ _ _ _ := rfl

instance linear : Linear L₀ (SemisimpleIsocrystal p k r hr) where
  homModule X Y := inferInstanceAs (Module _ (𝓗 X.carrier Y.carrier))
  smul_comp _ Y Z c _ g := Subtype.ext (LinearMap.ext fun _ =>
    (g : 𝓗 Y.carrier Z.carrier).1.map_smul_of_tower c _)
  comp_smul _ _ _ _ _ _ := rfl

variable (B : Type) [Ring B] [Algebra L₀ B]

abbrev BObject : Type 1 := CategoryTheory.BObject L₀ B (SemisimpleIsocrystal p k r hr)

variable {p k r hr B}

def piCenter (Y : SemisimpleIsocrystal p k r hr) : Subalgebra.center L₀ (End Y) :=
  ⟨(⟨Isocrystal.frobeniusPow r hr Y.carrier, fun x =>
    (Function.iterate_succ_apply' _ r x).symm.trans (Function.iterate_succ_apply _ r x)⟩ : 𝓗 _ _),
    Subalgebra.mem_center_iff.mpr fun g => Subtype.ext (LinearMap.ext fun x =>
      ((Function.Commute.iterate_left (f := (Φ(p, k) : Y.carrier → _))
        (g : 𝓗 _ _).2 r) x).symm)⟩

def IsBObjectOfUnit (π : (Subalgebra.center L₀ B)ˣ)
    (X : CategoryTheory.BObject L₀ B (SemisimpleIsocrystal p k r hr)) : Prop :=
  Simple X ∧ ∃ (Y : SemisimpleIsocrystal p k r hr) (_ : Simple Y)
    (ψ : Subalgebra.center L₀ (End Y) →ₐ[L₀] Subalgebra.center L₀ B),
    ψ (piCenter Y) = π ∧ IsIsotypicObjectOfType ((CategoryTheory.BObject.forget _ _ _).obj X) Y ∧
    CategoryTheory.BObject.factorIdeal X Y =
      RingHom.ker (Algebra.TensorProduct.lift (AlgHom.id L₀ _) ψ fun _ _ => Commute.all _ _)

def bObjectOfUnit (π : (Subalgebra.center L₀ B)ˣ)
    (h : ∃ X : CategoryTheory.BObject L₀ B (SemisimpleIsocrystal p k r hr), IsBObjectOfUnit π X) :
    CategoryTheory.BObject L₀ B (SemisimpleIsocrystal p k r hr) :=
  h.choose

end SemisimpleIsocrystal

end WittVector

namespace AlgebraicTorus

variable {F : Type} [Field F] (T : CommAlgCat.{0} F ⥤ CommGrpCat.{0}) (L : CommAlgCat.{0} F)
  (σ : L ⟶ L)

abbrev KottwitzSet : Type :=
  T.obj L ⧸ (MonoidHom.id (T.obj L) / (T.map σ).hom).range

variable {T L σ}

def KottwitzSet.map {T' : CommAlgCat.{0} F ⥤ CommGrpCat.{0}} (f : T ⟶ T') :
    KottwitzSet T L σ →* KottwitzSet T' L σ :=
  QuotientGroup.map _ _ (f.app L).hom (by
    rintro _ ⟨t, rfl⟩
    refine ⟨(f.app L).hom t, ?_⟩
    simp only [MonoidHom.div_apply, MonoidHom.id_apply, map_div, ← CommGrpCat.comp_apply,
      ← f.naturality])

variable {E : Type} [Field E] [Algebra F E]

def crystallineFunctor (hμ : weilRestrictionGm E ⟶ T) {Γ : Type} [Group Γ]
    (rec : Γ →* (E ⊗[F] F)ˣ) :
    Action (FGModuleCat F) (T.obj (.of F F)) ⥤ Action (FGModuleCat F) Γ :=
  Action.res _ ((hμ.app (.of F F)).hom.comp rec)

instance crystallineFunctor.additive (hμ : weilRestrictionGm E ⟶ T) {Γ : Type} [Group Γ]
    (rec : Γ →* (E ⊗[F] F)ˣ) : (crystallineFunctor hμ rec).Additive :=
  inferInstanceAs (Action.res _ _).Additive

instance crystallineFunctor.linear (hμ : weilRestrictionGm E ⟶ T) {Γ : Type} [Group Γ]
    (rec : Γ →* (E ⊗[F] F)ˣ) : (crystallineFunctor hμ rec).Linear F :=
  Action.res_linear _

set_option backward.defeqAttrib.useBackward true in
instance crystallineFunctor.monoidal (hμ : weilRestrictionGm E ⟶ T) {Γ : Type} [Group Γ]
    (rec : Γ →* (E ⊗[F] F)ˣ) : (crystallineFunctor hμ rec).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _
      associativity _ _ _ := by
        ext : 1
        simp only [crystallineFunctor, Action.tensorObj_V, Action.res_obj_V, Iso.refl_hom,
          Action.comp_hom, Action.whiskerRight_hom, Action.id_hom,
          MonoidalCategory.id_whiskerRight, Action.res_map_hom, Action.associator_hom_hom,
          ObjectProperty.associator_def, ObjectProperty.isoMk_hom, ObjectProperty.tensorObj_obj,
          Category.id_comp, Action.whiskerLeft_hom, MonoidalCategory.whiskerLeft_id,
          Category.comp_id]
      left_unitality _ := by
        ext : 1
        simp only [crystallineFunctor, Action.tensorObj_V, Action.tensorUnit_V, Action.res_obj_V,
          Action.leftUnitor_hom_hom, ObjectProperty.leftUnitor_def, ObjectProperty.isoMk_hom,
          ObjectProperty.tensorObj_obj, ObjectProperty.tensorUnit_obj, Iso.refl_hom,
          Action.comp_hom, Action.whiskerRight_hom, Action.id_hom,
          MonoidalCategory.id_whiskerRight, Action.res_map_hom, Category.id_comp]
      right_unitality _ := by
        ext : 1
        simp only [crystallineFunctor, Action.tensorObj_V, Action.res_obj_V, Action.tensorUnit_V,
          Action.rightUnitor_hom_hom, ObjectProperty.rightUnitor_def, ObjectProperty.isoMk_hom,
          ObjectProperty.tensorObj_obj, ObjectProperty.tensorUnit_obj, Iso.refl_hom,
          Action.comp_hom, Action.whiskerLeft_hom, Action.id_hom,
          MonoidalCategory.whiskerLeft_id, Action.res_map_hom, Category.id_comp] }

end AlgebraicTorus
