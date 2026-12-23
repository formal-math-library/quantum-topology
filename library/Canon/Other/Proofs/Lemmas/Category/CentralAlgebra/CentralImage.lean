import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.LocalModules
import Canon.Other.Proofs.Lemmas.Category.Karoubi.Center

/-!
# Free and local modules in the centre of the category of modules

Over a commutative algebra in a braided category a free module passes every module by the braiding
of the generators and a local module by the inverse one. These crossings are half-braidings, and
they send commutative algebras among the local modules to commutative algebras in the centre.
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory
open scoped MonObj

namespace Canon

universe v u

variable {Q : Type u} [Category.{v} Q] [MonoidalCategory Q] [BraidedCategory Q] {A : Q}
  [MonObj A] [IsCommMonObj A]

open CentralAlgebra FreeModule

namespace ModuleCompletion

variable (A)

/-- A free module, in the centre of the category of modules by the braiding. -/
def freeCentre (X : Q) : Center (ModuleCompletion (centralOf A)) :=
  ⟨(free (centralOf A)).obj X,
    karoubiHalfBraiding _ (fun U => braid ⟨X⟩ U)
      (fun f =>
        ((congrArg (· ≫ _) (id_tensorHom (⟨X⟩ : FreeModule (centralOf A)) f)).trans
          (braid_naturality_right ⟨X⟩ f)).trans
            (congrArg (_ ≫ ·) (tensorHom_id f (⟨X⟩ : FreeModule (centralOf A))).symm))
      fun U V => braid_tensor_right _ U V⟩

/-- The crossing of a free module, among free modules. -/
theorem freeCentre_β_hom_f (X : Q) (U : ModuleCompletion (centralOf A)) :
    ((freeCentre A X).2.β U).hom.f =
      (⟨X⟩ : FreeModule (centralOf A)) ◁ U.p ≫ (braid ⟨X⟩ U.X).hom :=
  congrArg (· ≫ _) (id_tensorHom (⟨X⟩ : FreeModule (centralOf A)) U.p)

end ModuleCompletion

namespace LocalModules

variable (P R : LocalModules A)

/-- The inverse braiding after the idempotent of a local module is natural. -/
theorem braid_inv_nat {U V : FreeModule (centralOf A)} (f : U ⟶ V) :
    (P.obj.p ⊗ₘ f) ≫ (braid V P.obj.X).inv = (braid U P.obj.X).inv ≫ (f ⊗ₘ P.obj.p) := by
  rw [← cancel_mono (braid V P.obj.X).hom, Category.assoc, Category.assoc,
    P.property.tensorHom_comp_braid f, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id]

/-- A local module, in the centre of the category of modules by the inverse braiding. -/
def centre : Center (ModuleCompletion (centralOf A)) :=
  ⟨P.obj,
    karoubiHalfBraiding _ (fun U => (braid U P.obj.X).symm) (braid_inv_nat P) fun U V => by
      rw [Iso.symm_hom, Iso.symm_hom, Iso.symm_hom, ← cancel_mono (braid (U ⊗ V) P.obj.X).hom,
        Iso.inv_hom_id, braid_tensor_left]
      simp⟩

variable {P R}

/-- Maps of local modules commute with the crossings. -/
theorem hom_comm_centre (g : P ⟶ R) (U : ModuleCompletion (centralOf A)) :
    g.hom ▷ U ≫ ((centre R).2.β U).hom = ((centre P).2.β U).hom ≫ U ◁ g.hom := by
  have h := (absorbsMonodromy_hom g).tensorHom_comp_braid U.p
  have h' : (g.hom.f ⊗ₘ U.p) ≫ (braid U.X R.obj.X).inv =
      (braid U.X P.obj.X).inv ≫ (U.p ⊗ₘ g.hom.f) := by
    rw [← cancel_mono (braid U.X R.obj.X).hom, Category.assoc, Category.assoc, h,
      Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id]
  refine Karoubi.hom_ext _ _ ?_
  change (g.hom.f ⊗ₘ U.p) ≫ (R.obj.p ⊗ₘ U.p) ≫ (braid U.X R.obj.X).inv =
    ((P.obj.p ⊗ₘ U.p) ≫ (braid U.X P.obj.X).inv) ≫ (U.p ⊗ₘ g.hom.f)
  rw [Category.assoc, ← h', tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
  simp

variable (P R)

/-- The crossing of a product of local modules is the product of the crossings. -/
theorem centre_tensor_β (U : ModuleCompletion (centralOf A)) :
    ((centre P ⊗ centre R).2.β U).hom = ((centre (P ⊗ R)).2.β U).hom := by
  set p := P.obj.p
  set q := R.obj.p
  set u := U.p
  have hp : p ≫ p = p := P.obj.idem
  have hq : q ≫ q = q := R.obj.idem
  have hu : u ≫ u = u := U.idem
  rw [Center.tensor_β]
  refine Karoubi.hom_ext _ _ ?_
  change (((p ⊗ₘ q) ⊗ₘ u) ≫ (α_ _ _ _).hom) ≫
      (p ⊗ₘ ((q ⊗ₘ u) ≫ (braid U.X R.obj.X).inv)) ≫ ((p ⊗ₘ (u ⊗ₘ q)) ≫ (α_ _ _ _).inv) ≫
        (((p ⊗ₘ u) ≫ (braid U.X P.obj.X).inv) ⊗ₘ q) ≫ (((u ⊗ₘ p) ⊗ₘ q) ≫ (α_ _ _ _).hom) =
    ((p ⊗ₘ q) ⊗ₘ u) ≫ (braid U.X (P.obj.X ⊗ R.obj.X)).inv
  have e : (braid U.X (P.obj.X ⊗ R.obj.X)).inv = (α_ _ _ _).hom ≫
      P.obj.X ◁ (braid U.X R.obj.X).inv ≫ (α_ _ _ _).inv ≫
        (braid U.X P.obj.X).inv ▷ R.obj.X ≫ (α_ _ _ _).hom := by
    rw [← cancel_mono (braid U.X (P.obj.X ⊗ R.obj.X)).hom, Iso.inv_hom_id, braid_tensor_right]
    simp
  have h1 : (braid U.X P.obj.X).inv ▷ R.obj.X ≫ ((u ⊗ₘ p) ⊗ₘ q) =
      ((p ⊗ₘ u) ⊗ₘ q) ≫ (braid U.X P.obj.X).inv ▷ R.obj.X := by
    rw [whiskerRight_comp_tensorHom, tensorHom_comp_whiskerRight, braid_inv_nat]
  have h2 : P.obj.X ◁ (braid U.X R.obj.X).inv ≫ (p ⊗ₘ (u ⊗ₘ q)) =
      (p ⊗ₘ (q ⊗ₘ u)) ≫ P.obj.X ◁ (braid U.X R.obj.X).inv := by
    rw [whiskerLeft_comp_tensorHom, tensorHom_comp_whiskerLeft, braid_inv_nat]
  rw [e, ← tensorHom_comp_whiskerRight, ← tensorHom_comp_whiskerLeft]
  simp only [Category.assoc]
  rw [reassoc_of% h1]
  simp only [← associator_inv_naturality_assoc, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom, hp, hq, hu]
  rw [reassoc_of% h2, ← associator_naturality_assoc]
  simp only [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, hp, hq, hu]
  rw [← associator_naturality_assoc, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom, hp, hq, hu]

/-- The crossing of the unit is trivial. -/
theorem centre_unit_β (U : ModuleCompletion (centralOf A)) :
    ((centre (𝟙_ (LocalModules A))).2.β U).hom = (λ_ U).hom ≫ (ρ_ U).inv := by
  refine Karoubi.hom_ext _ _ ?_
  change (𝟙 (𝟙_ (FreeModule (centralOf A))) ⊗ₘ U.p) ≫ (braid U.X (𝟙_ _)).inv =
    ((λ_ U.X).hom ≫ U.p) ≫ U.p ≫ (ρ_ U.X).inv
  have e : (braid U.X (𝟙_ _)).inv = (λ_ U.X).hom ≫ (ρ_ U.X).inv := by
    have h : (braid U.X (𝟙_ _)).hom = (ρ_ U.X).hom ≫ (λ_ U.X).inv := by
      refine hom_ext ?_
      simp [braiding_tensorUnit_right, leftUnitor_inv_map]
    rw [← cancel_mono (braid U.X (𝟙_ _)).hom, Iso.inv_hom_id, h]
    simp
  rw [e, id_tensorHom, Category.assoc, Karoubi.idem_assoc, leftUnitor_naturality_assoc]

variable [MonObj P]

instance : MonObj (centre P) where
  one := ⟨(η[P]).hom, fun U => by
    have h := hom_comm_centre η[P] U
    rw [centre_unit_β] at h
    rw [Center.tensorUnit_β]
    exact h⟩
  mul := ⟨(μ[P]).hom, fun U => by
    have h := hom_comm_centre μ[P] U
    rw [← centre_tensor_β] at h
    exact h⟩
  one_mul := Center.ext _ _ (congrArg (fun g => g.hom) (MonObj.one_mul P))
  mul_one := Center.ext _ _ (congrArg (fun g => g.hom) (MonObj.mul_one P))
  mul_assoc := Center.ext _ _ (congrArg (fun g => g.hom) (MonObj.mul_assoc P))

instance [IsCommMonObj P] : IsCommMonObj (centre P) where
  mul_comm := Center.ext _ _ <| by
    have h := congrArg (fun g : P ⊗ P ⟶ P => ((β_ P P).inv ≫ g).hom) (IsCommMonObj.mul_comm P)
    simp only [Iso.inv_hom_id_assoc] at h
    exact h.symm

omit [MonObj P] in
/-- A free module crosses a local module by the inverse of their crossing the other way. -/
theorem freeCentre_β_centre (X : Q) :
    ((ModuleCompletion.freeCentre A X).2.β P.obj).hom ≫
      ((centre P).2.β ((ModuleCompletion.free (centralOf A)).obj X)).hom = 𝟙 _ := by
  have key : ((⟨X⟩ : FreeModule (centralOf A)) ◁ P.obj.p ≫ (braid ⟨X⟩ P.obj.X).hom) ≫
      (P.obj.p ⊗ₘ 𝟙 (⟨X⟩ : FreeModule (centralOf A))) ≫ (braid ⟨X⟩ P.obj.X).inv =
        𝟙 (⟨X⟩ : FreeModule (centralOf A)) ⊗ₘ P.obj.p := by
    rw [tensorHom_id, id_tensorHom, Category.assoc, ← braid_naturality_right_assoc,
      Iso.hom_inv_id, Category.comp_id, ← MonoidalCategory.whiskerLeft_comp, Karoubi.idem]
  refine Karoubi.hom_ext _ _ ?_
  exact (congrArg (fun t => t ≫ (P.obj.p ⊗ₘ 𝟙 (⟨X⟩ : FreeModule (centralOf A))) ≫
    (braid ⟨X⟩ P.obj.X).inv) (ModuleCompletion.freeCentre_β_hom_f A X P.obj)).trans key

end LocalModules

end Canon
