import Canon.Other.Proofs.Category.Fusion.Basic
import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.Linear
import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.LocalIdempotent
import Canon.Other.Proofs.Lemmas.Category.Center.Semisimple
import Canon.Other.Proofs.Lemmas.Category.FiniteCategory.FiniteSimpleClass
import Canon.Other.Proofs.Lemmas.Category.HomFinrank
import Canon.Other.Proofs.Lemmas.Category.Karoubi.Rigid
import Canon.Other.Proofs.Lemmas.Category.RegularSemisimple
import Canon.Other.Proofs.Lemmas.Category.Split.Abelian
import Mathlib.CategoryTheory.Idempotents.Biproducts

/-!
# The category of modules over a separable central algebra

The idempotent completion of the free modules over a separable connected commutative central
algebra in a fusion category is a fusion category. The free module functor is monoidal, every
object is a retract of a free module, and it has a right adjoint taking the unit to the algebra.
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory Limits

namespace Canon

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : Center C} [MonObj A]

open CentralAlgebra

namespace CentralAlgebra

variable (A) in
/-- A central algebra is separable if its multiplication has a section in `C` which is a map of
bimodules. -/
def IsSeparable : Prop :=
  ∃ s : A.1 ⟶ A.1 ⊗ A.1, s ≫ mul A = 𝟙 A.1 ∧
    mul A ≫ s = A.1 ◁ s ≫ (α_ A.1 A.1 A.1).inv ≫ mul A ▷ A.1 ∧
    mul A ≫ s = s ▷ A.1 ≫ (α_ A.1 A.1 A.1).hom ≫ A.1 ◁ mul A

end CentralAlgebra

/-- The category of modules over a central algebra: direct summands of free modules. -/
abbrev ModuleCompletion (A : Center C) [MonObj A] :=
  Karoubi (FreeModule A)

namespace ModuleCompletion

variable [IsCommMonObj A]

instance : MonoidalCategory (ModuleCompletion A) :=
  karoubiMonoidal _

instance [RigidCategory C] : RigidCategory (ModuleCompletion A) :=
  karoubiRigidCategory _

instance : (toKaroubi (FreeModule A)).Monoidal :=
  toKaroubiMonoidal _

section Preadditive

variable [Preadditive C] [MonoidalPreadditive C]

instance : MonoidalPreadditive (ModuleCompletion A) :=
  karoubiMonoidalPreadditive _

variable (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C]

instance : Linear k (ModuleCompletion A) :=
  karoubiLinear k _

instance : MonoidalLinear k (ModuleCompletion A) :=
  karoubiMonoidalLinear _ k

instance : Functor.Linear k (toKaroubi (FreeModule A)) where
  map_smul _ _ := Karoubi.hom_ext _ _ rfl

end Preadditive

/-- The free module functor to the category of modules. -/
abbrev free (A : Center C) [MonObj A] : C ⥤ ModuleCompletion A :=
  FreeModule.free A ⋙ toKaroubi _

/-- Every module is a retract of a free one. -/
def retractFree (P : ModuleCompletion A) : Retract P ((free A).obj P.X.of) :=
  Karoubi.retract P

section Adjunction

variable [IsIdempotentComplete C]

omit [IsCommMonObj A] in
/-- The underlying object of a module is an image of its idempotent. -/
theorem exists_underlying (P : ModuleCompletion A) :
    ∃ (U : C) (i : U ⟶ P.X.of ⊗ A.1) (e : P.X.of ⊗ A.1 ⟶ U), i ≫ e = 𝟙 U ∧ e ≫ i = P.p.map :=
  IsIdempotentComplete.idempotents_split _ _ (by rw [← FreeModule.comp_map, P.idem])

/-- The underlying object of a module. -/
def underlying (P : ModuleCompletion A) : C :=
  (exists_underlying P).choose

/-- The inclusion of the underlying object in that of a free module. -/
def underlyingι (P : ModuleCompletion A) : underlying P ⟶ P.X.of ⊗ A.1 :=
  (exists_underlying P).choose_spec.choose

/-- The projection to the underlying object from that of a free module. -/
def underlyingπ (P : ModuleCompletion A) : P.X.of ⊗ A.1 ⟶ underlying P :=
  (exists_underlying P).choose_spec.choose_spec.choose

omit [IsCommMonObj A] in
/-- The underlying object is a retract. -/
@[reassoc (attr := simp)]
theorem underlyingι_π (P : ModuleCompletion A) : underlyingι P ≫ underlyingπ P = 𝟙 _ :=
  (exists_underlying P).choose_spec.choose_spec.choose_spec.1

omit [IsCommMonObj A] in
/-- The underlying object is the image of the idempotent. -/
@[reassoc (attr := simp)]
theorem underlyingπ_ι (P : ModuleCompletion A) : underlyingπ P ≫ underlyingι P = P.p.map :=
  (exists_underlying P).choose_spec.choose_spec.choose_spec.2

variable (A)

/-- Forgetting the action of a module. -/
def forget : ModuleCompletion A ⥤ C where
  obj P := underlying P
  map {P Q} f := underlyingι P ≫ f.f.map ≫ underlyingπ Q
  map_id P := by
    change _ ≫ P.p.map ≫ _ = _
    rw [← underlyingπ_ι]
    erw [Category.assoc, underlyingι_π_assoc, underlyingι_π]
  map_comp {P Q R} f g := by
    simp only [Karoubi.comp_f, FreeModule.comp_map, Category.assoc]
    rw [underlyingπ_ι_assoc, ← FreeModule.comp_map_assoc Q.p, Karoubi.p_comp]

/-- The free module functor is left adjoint to forgetting the action. -/
def freeForgetAdjunction : free A ⊣ forget A :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X P =>
        { toFun := fun f => FreeModule.restrict f.f ≫ underlyingπ P
          invFun := fun h =>
            ⟨FreeModule.extend (X := ⟨X⟩) (h ≫ underlyingι P), by
              change 𝟙 (⟨X⟩ : FreeModule A) ≫ FreeModule.extend (X := ⟨X⟩) _ ≫ P.p = _
              rw [Category.id_comp, FreeModule.extend_comp]
              refine congrArg FreeModule.extend ?_
              erw [Category.assoc, ← underlyingπ_ι, underlyingι_π_assoc]⟩
          left_inv := fun f => Karoubi.hom_ext _ _ <| by
            change FreeModule.extend _ = f.f
            erw [Category.assoc, underlyingπ_ι, ← FreeModule.extend_comp,
                FreeModule.extend_restrict,
              Karoubi.comp_p]
          right_inv := fun h => by
            change FreeModule.restrict (FreeModule.extend _) ≫ _ = h
            erw [FreeModule.restrict_extend, Category.assoc, underlyingι_π, Category.comp_id] }
      homEquiv_naturality_left_symm := fun {X' X P} f g => Karoubi.hom_ext _ _ <| by
        refine FreeModule.hom_ext ?_
        change ((f ≫ g) ≫ _) ▷ A.1 ≫ (α_ _ _ _).hom ≫ P.X.of ◁ mul A =
          f ▷ A.1 ≫ ((g ≫ _) ▷ A.1 ≫ (α_ _ _ _).hom ≫ P.X.of ◁ mul A)
        erw [Category.assoc, comp_whiskerRight_assoc]
      homEquiv_naturality_right := fun {X P Q} f g => by
        change FreeModule.restrict (f.f ≫ g.f) ≫ _ =
          (FreeModule.restrict f.f ≫ underlyingπ P) ≫ underlyingι P ≫ g.f.map ≫ _
        simp only [FreeModule.restrict, FreeModule.comp_map, Category.assoc]
        erw [underlyingπ_ι_assoc, Category.assoc, Category.assoc, Category.assoc,
          ← FreeModule.comp_map_assoc P.p, Karoubi.p_comp] }

/-- The underlying object of the unit is the algebra. -/
theorem nonempty_forget_unit_iso :
    Nonempty ((forget A).obj (𝟙_ (ModuleCompletion A)) ≅ A.1) :=
  ⟨{ hom := underlyingι (𝟙_ (ModuleCompletion A)) ≫ (λ_ A.1).hom
     inv := (λ_ A.1).inv ≫ underlyingπ (𝟙_ (ModuleCompletion A))
     hom_inv_id := by
      erw [Category.assoc, Iso.hom_inv_id_assoc]
      exact underlyingι_π _
     inv_hom_id := by
      erw [Category.assoc, underlyingπ_ι_assoc]
      change (λ_ A.1).inv ≫ 𝟙 (𝟙_ C ⊗ A.1) ≫ (λ_ A.1).hom = 𝟙 A.1
      simp }⟩

end Adjunction

section Fusion

variable {k : Type w} [Field k] [Abelian C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [IsFusionCategory k C]

include k in
omit [IsCommMonObj A] in
/-- Every morphism of modules has a generalised inverse. -/
theorem exists_generalisedInverse (hA : CentralAlgebra.IsSeparable A) {P Q : ModuleCompletion A}
    (f : P ⟶ Q) : ∃ g : Q ⟶ P, f ≫ g ≫ f = f := by
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := C)
  obtain ⟨Δ, hs, hl, hr⟩ := hA
  obtain ⟨g₀, hg₀⟩ := Canon.exists_generalisedInverse f.f.map
  obtain ⟨g, hg⟩ : ∃ g, f.f ≫ g ≫ f.f = f.f :=
    ⟨_, FreeModule.exists_comp_comp_eq_self hl hr hs f.f g₀ hg₀⟩
  refine ⟨⟨Q.p ≫ g ≫ P.p, by simp⟩, Karoubi.hom_ext _ _ ?_⟩
  simp [hg]

include k in
/-- Modules over a separable algebra form an abelian category. -/
@[instance_reducible]
def abelian (hA : CentralAlgebra.IsSeparable A) : Abelian (ModuleCompletion A) :=
  haveI : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  abelianOfGeneralisedInverse _ fun f => exists_generalisedInverse (k := k) hA f

/-- Spaces of maps of modules are finite dimensional. -/
instance finite_hom (P Q : ModuleCompletion A) : Module.Finite k (P ⟶ Q) := by
  let L : (P ⟶ Q) →ₗ[k] (P.X.of ⟶ Q.X.of ⊗ A.1) :=
    (FreeModule.homLinearEquiv k P.X Q.X).toLinearMap.comp
      ({ toFun := fun f => f.f, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
        (P ⟶ Q) →ₗ[k] (P.X ⟶ Q.X))
  exact Module.Finite.of_injective L fun f g h =>
    Karoubi.hom_ext _ _ ((FreeModule.homLinearEquiv k P.X Q.X).injective h)

/-- Modules over a separable connected algebra form a fusion category. -/
theorem isFusionCategory (hA : CentralAlgebra.IsSeparable A)
    (hconn : Module.finrank k (𝟙_ C ⟶ A.1) = 1) :
    letI := abelian (k := k) hA
    IsFusionCategory k (ModuleCompletion A) := by
  let := abelian (k := k) hA
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := C)
  have : IsSemisimpleCategory (ModuleCompletion A) :=
    isSemisimpleCategory_of_generalisedInverse k fun f => exists_generalisedInverse (k := k) hA f
  have : Finite (SimpleClass C) := IsMultifusionCategory.finite_simpleClass (k := k)
  refine { finiteDimensional_hom := fun P Q => finite_hom P Q, finite_simpleClass := ?_,
           finrank_end_unit := ?_ }
  · refine finite_simpleClass_of_family (fun t : SimpleClass C => (free A).obj t.rep) fun P hP => ?_
    obtain ⟨n, T, p, i, hT, hip, htot⟩ :=
      (IsSemisimpleCategory.isSemisimpleObject P.X.of).exists_total
    by_contra hall
    simp only [not_exists, not_not] at hall
    refine id_nonzero P ?_
    rw [← (retractFree P).retract, ← Category.id_comp (retractFree P).r, ← (free A).map_id,
      ← htot, Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    have := hT a
    obtain ⟨e⟩ := SimpleClass.rep_mk (T a)
    rw [show p a ≫ i a = (p a ≫ e.inv) ≫ e.hom ≫ i a by simp, (free A).map_comp, Category.assoc,
      hall (SimpleClass.mk (T a)) ((free A).map (e.hom ≫ i a) ≫ (retractFree P).r)]
    simp
  · let L : (𝟙_ (ModuleCompletion A) ⟶ 𝟙_ (ModuleCompletion A)) ≃ₗ[k]
        (𝟙_ (FreeModule A) ⟶ 𝟙_ (FreeModule A)) :=
      { toFun := fun f => f.f
        invFun := fun f => ⟨f, by change 𝟙 _ ≫ f ≫ 𝟙 _ = f; simp⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [(L.trans (FreeModule.homLinearEquiv k _ _)).finrank_eq]
    exact (HomFinrank.finrank_hom_congr (Iso.refl (𝟙_ C)) (λ_ A.1)).trans hconn

end Fusion

end ModuleCompletion

end Canon
