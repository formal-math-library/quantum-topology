import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.LocalModulesFusion
import Canon.Other.Proofs.Lemmas.Category.Modular.Balancing
import Canon.Other.Proofs.Lemmas.Category.MuegerCentre
import Canon.Other.Proofs.Lemmas.Category.Pointed.Invertible

/-!
# Local modules as retracts of free modules

An object centralizing a commutative algebra generates a free local module. A local module that is
a retract of the free module on `Z` is determined, up to isomorphism, by an idempotent of that free
module; so its twist is that of `Z`, and it does not centralize an invertible free local module
whose generator braids with `Z` by `-1`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents Limits MonoidalCategory
open scoped MonObj

namespace Canon

universe w v u

open CentralAlgebra (centralOf)
open FreeModule

variable {Q : Type u} [Category.{v} Q] [MonoidalCategory Q] [BraidedCategory Q] {A : Q}
  [MonObj A] [IsCommMonObj A]

namespace LocalModules

omit [IsCommMonObj A] in
/-- The free module on an object centralizing the algebra is local. -/
theorem absorbsMonodromy_id_of_centralizes {X : Q} (h : Centralizes X A) :
    AbsorbsMonodromy (𝟙 (⟨X⟩ : FreeModule (centralOf A))) :=
  (Category.comp_id _).trans h

omit [IsCommMonObj A] in
/-- An object with local free module centralizes the algebra. -/
theorem centralizes_of_absorbsMonodromy_id {X : Q}
    (h : AbsorbsMonodromy (𝟙 (⟨X⟩ : FreeModule (centralOf A)))) : Centralizes X A :=
  (Category.comp_id _).symm.trans h

/-- The free local module on an object centralizing the algebra. -/
abbrev ofCentralizes (X : Q) (h : Centralizes X A) : LocalModules A :=
  ⟨(ModuleCompletion.free (centralOf A)).obj X, absorbsMonodromy_id_of_centralizes h⟩

/-- Isomorphic free modules give isomorphic free local modules. -/
def ofCentralizesIso {X Y : Q} (hX : Centralizes X A) (hY : Centralizes Y A)
    (θ : (⟨X⟩ : FreeModule (centralOf A)) ≅ ⟨Y⟩) : ofCentralizes X hX ≅ ofCentralizes Y hY :=
  (isLocalModule A).isoMk ((toKaroubi _).mapIso θ)

/-- A local module that is a retract of a free module comes from an idempotent of that module. -/
theorem exists_iso_of_retract {P : LocalModules A} {Z : Q}
    (r : Retract P.obj ((ModuleCompletion.free (centralOf A)).obj Z)) :
    ∃ (e : (⟨Z⟩ : FreeModule (centralOf A)) ⟶ ⟨Z⟩) (he : e ≫ e = e) (hl : AbsorbsMonodromy e),
      Nonempty (P ≅ ⟨⟨⟨Z⟩, e, he⟩, hl⟩) := by
  let e : (⟨Z⟩ : FreeModule (centralOf A)) ⟶ ⟨Z⟩ := (r.r ≫ r.i).f
  have hir : r.i.f ≫ r.r.f = P.obj.p := congrArg Karoubi.Hom.f r.retract
  have hp : r.r.f ≫ P.obj.p = r.r.f := Karoubi.comp_p r.r
  have hi : P.obj.p ≫ r.i.f = r.i.f := Karoubi.p_comp r.i
  have he : e ≫ e = e := by
    change (r.r.f ≫ r.i.f) ≫ r.r.f ≫ r.i.f = r.r.f ≫ r.i.f
    rw [Category.assoc, reassoc_of% hir, hi]
  have hl : AbsorbsMonodromy e := by
    change AbsorbsMonodromy (r.r.f ≫ r.i.f)
    rw [← hi]
    exact (AbsorbsMonodromy.comp_left (P.property.comp r.i.f) r.r.f)
  refine ⟨e, he, hl, ⟨(isLocalModule A).isoMk ⟨⟨r.i.f, ?_⟩, ⟨r.r.f, ?_⟩, ?_, ?_⟩⟩⟩
  · change P.obj.p ≫ r.i.f ≫ r.r.f ≫ r.i.f = r.i.f
    rw [reassoc_of% hir, hi, hi]
  · change (r.r.f ≫ r.i.f) ≫ r.r.f ≫ P.obj.p = r.r.f
    rw [hp, Category.assoc, hir, hp]
  · exact Karoubi.hom_ext _ _ hir
  · exact Karoubi.hom_ext _ _ rfl

section Linear

variable {k : Type w} [Field k] [Preadditive Q] [Linear k Q] [MonoidalPreadditive Q]
  [MonoidalLinear k Q]

/-- The twist of a local module with scalar endomorphisms is that of its generator. -/
theorem twistScalar_eq_of_retract [RigidCategory Q] [RibbonCategory Q]
    (hθ : (RibbonCategory.twist A).hom = 𝟙 A) {P : LocalModules A} [HasScalarEnd_o k P] {Z : Q}
    [HasScalarEnd_o k Z] (r : Retract P.obj ((ModuleCompletion.free (centralOf A)).obj Z)) :
    letI := ribbonCategory hθ
    twistScalar k P = twistScalar k Z := by
  let := ribbonCategory hθ
  obtain ⟨e, he, hl, ⟨i⟩⟩ := exists_iso_of_retract r
  have h : (RibbonCategory.twist (⟨⟨⟨Z⟩, e, he⟩, hl⟩ : LocalModules A)).hom =
      twistScalar k Z • 𝟙 _ := ObjectProperty.hom_ext _ <| Karoubi.hom_ext _ _ <| by
    refine FreeModule.hom_ext ?_
    change (RibbonCategory.twist Z).hom ▷ A ≫ e.map = twistScalar k Z • e.map
    rw [twist_eq_smul (k := k) Z, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
      Linear.smul_comp, Category.id_comp]
  rw [twistScalar, endScalar_eq_iff, ← cancel_mono i.hom, ← RibbonCategory.twist_naturality, h]
  simp

/-- A local module on `Z` does not centralize an invertible free local module whose generator
braids with `Z` by `-1`. -/
theorem not_centralizes_of_monodromy_eq_neg (h2 : (2 : k) ≠ 0) {P : LocalModules A} (hP : 𝟙 P ≠ 0)
    {Z Y : Q} (r : Retract P.obj ((ModuleCompletion.free (centralOf A)).obj Z))
    (hY : Centralizes Y A) (j : Y ⊗ Y ≅ 𝟙_ Q)
    (hm : (β_ Z Y).hom ≫ (β_ Y Z).hom = -𝟙 (Z ⊗ Y)) :
    ¬ Centralizes P (ofCentralizes Y hY) := by
  obtain ⟨e, he, hl, ⟨i⟩⟩ := exists_iso_of_retract r
  intro hc
  have hc' := congrArg (fun f => f.hom.f) (hc.of_iso_left i)
  change ((e ⊗ₘ 𝟙 _) ≫ (braid ⟨Z⟩ ⟨Y⟩).hom) ≫ (𝟙 _ ⊗ₘ e) ≫ (braid ⟨Y⟩ ⟨Z⟩).hom = e ⊗ₘ 𝟙 _ at hc'
  rw [Category.assoc, idem_comp_braid he (Category.id_comp _)
    (absorbsMonodromy_id_of_centralizes hY)] at hc'
  have hb : (braid (⟨Z⟩ : FreeModule (centralOf A)) ⟨Y⟩).hom ≫ (braid ⟨Y⟩ ⟨Z⟩).hom = -𝟙 _ := by
    refine FreeModule.hom_ext ?_
    change (β_ Z Y).hom ▷ A ≫ (β_ Y Z).hom ▷ A = -𝟙 _
    rw [← comp_whiskerRight, hm, neg_whiskerRight, id_whiskerRight]
  rw [hb, Preadditive.comp_neg, Category.comp_id, tensorHom_id] at hc'
  have h0 : e ▷ (⟨Y⟩ : FreeModule (centralOf A)) = 0 := by
    have : (2 : k) • (e ▷ (⟨Y⟩ : FreeModule (centralOf A))) = 0 := by
      rw [two_smul]
      nth_rw 1 [← hc']
      exact neg_add_cancel _
    exact (smul_eq_zero.1 this).resolve_left h2
  -- cancel the invertible generator
  let F := FreeModule.free (centralOf A)
  let J : (⟨Y⟩ : FreeModule (centralOf A)) ⊗ ⟨Y⟩ ≅ 𝟙_ _ :=
    Functor.Monoidal.μIso F Y Y ≪≫ F.mapIso j ≪≫ (Functor.Monoidal.εIso F).symm
  have h1 : e ▷ ((⟨Y⟩ : FreeModule (centralOf A)) ⊗ ⟨Y⟩) = 0 := by
    rw [MonoidalCategory.whiskerRight_tensor, h0, MonoidalPreadditive.zero_whiskerRight, zero_comp,
      comp_zero]
  have h3 : e ▷ 𝟙_ (FreeModule (centralOf A)) = 0 := by
    rw [← cancel_epi (⟨Z⟩ ◁ J.hom), whisker_exchange, h1, zero_comp, comp_zero]
  have he0 : e = 0 := by
    rw [← cancel_epi (ρ_ _).hom, ← rightUnitor_naturality, h3, zero_comp, comp_zero]
  refine hP ?_
  rw [← cancel_mono i.hom, zero_comp, Category.id_comp]
  refine ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ ?_)
  rw [← Karoubi.comp_p i.hom.hom]
  change i.hom.hom.f ≫ e = 0
  exact (congrArg (i.hom.hom.f ≫ ·) he0).trans comp_zero

omit [Linear k Q] [MonoidalLinear k Q] in
/-- The free local module on an object braiding with itself by `-1` does so too. -/
theorem braiding_self_ofCentralizes {f : Q} (hb : (β_ f f).hom = -𝟙 (f ⊗ f))
    (hc : Centralizes f A) :
    (β_ (ofCentralizes f hc) (ofCentralizes f hc)).hom = -𝟙 _ := by
  refine ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ ?_)
  change (𝟙 _ ⊗ₘ 𝟙 _) ≫ (braid ⟨f⟩ ⟨f⟩).hom = -(𝟙 _ ⊗ₘ 𝟙 _)
  rw [id_tensorHom_id, Category.id_comp]
  refine FreeModule.hom_ext ?_
  change (β_ f f).hom ▷ A = -𝟙 _
  rw [hb, neg_whiskerRight, id_whiskerRight]

end Linear

end LocalModules

end Canon
