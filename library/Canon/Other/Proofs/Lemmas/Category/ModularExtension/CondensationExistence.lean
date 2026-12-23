import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.BosonUnitary
import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.LocalUnitary
import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.Transparent
import Canon.Other.Proofs.Lemmas.Category.Fusion.SmallModel
import Canon.Other.Proofs.Lemmas.Category.Modular.BosonCentralizer
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.StackingCharge
import Canon.Other.Proofs.Lemmas.Category.MuegerCentre.Image
import Canon.Other.Proofs.Lemmas.Category.Unitary.SmallModel
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Condensing a boson in a modular category

The centralizer of a boson `φ` has the unit and `φ` as its only simple transparent objects. So
the local modules over `𝟙 ⊞ φ` in the centralizer are all its modules, they form a modular
category with positive dimensions, and the free module functor condenses `φ`. They form a unitary
category when the category does.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits
open scoped MonObj

namespace Canon

universe w v u v' u' v'' u''

/-- A condensation followed by a braided equivalence is a condensation. -/
theorem IsCondensation.comp_isEquivalence {k : Type w} [Field k]
    {Q : Type u} [Category.{v} Q] [Abelian Q] [Linear k Q] [MonoidalCategory Q]
    [MonoidalPreadditive Q] [MonoidalLinear k Q] [RigidCategory Q] [BraidedCategory Q]
    [IsFusionCategory k Q]
    {D : Type u'} [Category.{v'} D] [Abelian D] [Linear k D] [MonoidalCategory D]
    [MonoidalPreadditive D] [MonoidalLinear k D] [RigidCategory D] [BraidedCategory D]
    [IsFusionCategory k D]
    {P : Type u''} [Category.{v''} P] [Abelian P] [Linear k P] [MonoidalCategory P]
    [MonoidalPreadditive P] [MonoidalLinear k P] [RigidCategory P] [BraidedCategory P]
    [IsFusionCategory k P] {φ : Q}
    {F : (centralizer (ObjectProperty.singleton φ)).FullSubcategory ⥤ D} [F.Braided] [F.Additive]
    [F.Linear k] (hF : IsCondensation k φ F) (E : D ⥤ P) [E.Braided] [E.Additive] [E.Linear k]
    [E.IsEquivalence] : IsCondensation k φ (F ⋙ E) := by
  obtain ⟨hφ, hgen, R, ⟨adj⟩, ⟨eR⟩⟩ := hF
  refine ⟨hφ, fun Y => ?_, E.inv ⋙ R, ⟨adj.comp E.asEquivalence.toAdjunction⟩, ?_⟩
  · obtain ⟨X, ⟨r⟩⟩ := hgen (E.inv.obj Y)
    exact ⟨X, ⟨(Retract.ofIso (E.asEquivalence.counitIso.app Y).symm).trans (r.map E)⟩⟩
  · exact ⟨(centralizer (ObjectProperty.singleton φ)).ι.mapIso
      (R.mapIso (E.inv.mapIso (Functor.Monoidal.εIso E) ≪≫
        (E.asEquivalence.unitIso.app (𝟙_ D)).symm)) ≪≫ eR⟩

namespace BosonData

variable {Q : Type u} [Category.{v} Q] [Abelian Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [RigidCategory Q] [BraidedCategory Q]
  (b : BosonData Q)

/-- The centralizer of a boson as a tensor subcategory. -/
abbrev centralizing : TensorSubcategory Q :=
  centralizerSubcategory (ObjectProperty.singleton b.obj)

omit [Linear ℂ Q] [MonoidalLinear ℂ Q] in
/-- Membership in the centralizer of a boson. -/
theorem centralizing_iff (X : Q) : b.centralizing.prop X ↔ Centralizes X b.obj :=
  ⟨fun h => h _ ((ObjectProperty.singleton_iff _ _).2 rfl), fun h Y hY => by
    obtain rfl := (ObjectProperty.singleton_iff _ _).1 hY
    exact h⟩

omit [Linear ℂ Q] [MonoidalLinear ℂ Q] in
/-- A boson centralizes itself. -/
theorem centralizing_obj : b.centralizing.prop b.obj :=
  (b.centralizing_iff _).2 (by rw [Centralizes, b.braiding_self, Category.comp_id])

/-- The boson in its own centralizer. -/
def inCentralizer : BosonData b.centralizing.prop.FullSubcategory where
  obj := ⟨b.obj, b.centralizing_obj⟩
  mulIso := b.centralizing.prop.isoMk b.mulIso
  braiding_self := b.centralizing.prop.hom_ext b.braiding_self

omit [Linear ℂ Q] [MonoidalLinear ℂ Q] in
/-- The centralizer centralizes the algebra of its boson. -/
theorem centralizes_algebra_inCentralizer (X : b.centralizing.prop.FullSubcategory) :
    Centralizes X b.inCentralizer.algebra :=
  b.inCentralizer.centralizes_algebra <| b.centralizing.prop.hom_ext <|
    show Centralizes X.obj b.obj from (b.centralizing_iff _).1 X.property

variable [IsFusionCategory ℂ Q] [RibbonCategory Q]

omit [IsFusionCategory ℂ Q] [MonoidalLinear ℂ Q] in
/-- The centralizer of a boson inherits positive dimensions. -/
theorem hasPositiveDimensions_centralizing (hpos : HasPositiveDimensions Q) :
    HasPositiveDimensions b.centralizing.prop.FullSubcategory := fun X hX => by
  obtain ⟨r, hr, he⟩ := hpos X.obj (b.centralizing.simple_iff.1 hX)
  exact ⟨r, hr, b.centralizing.prop.hom_ext he⟩

omit [IsFusionCategory ℂ Q] [RibbonCategory Q] [MonoidalLinear ℂ Q] in
/-- The centralizer of a boson of a unitary category is unitary. -/
theorem isUnitary_centralizing (hU : IsUnitary Q) :
    IsUnitary b.centralizing.prop.FullSubcategory := by
  obtain ⟨U⟩ := hU
  exact ⟨{ toMonoidalUnitaryStructure :=
             MonoidalUnitaryStructure.restrict U.toMonoidalUnitaryStructure b.centralizing.prop
           dagger_braiding := fun X Y =>
             b.centralizing.prop.hom_ext (U.dagger_braiding X.obj Y.obj) }⟩

variable (hS : IsModularCategory ℂ Q) (hpos : HasPositiveDimensions Q)
  (hne : ¬ Nonempty (b.obj ≅ 𝟙_ Q))

include hS hpos in
/-- In the centralizer of a boson of a modular category a simple transparent object is the unit or
the boson. -/
theorem nonempty_iso_of_muegerCentre (X : b.centralizing.prop.FullSubcategory) [Simple X]
    (hX : muegerCentre _ X) :
    Nonempty (X ≅ 𝟙_ _) ∨ Nonempty (X ≅ b.inCentralizer.obj) := by
  have : Finite (SimpleClass Q) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  have : Simple X.obj := b.centralizing.simple_iff.1 inferInstance
  rcases b.nonempty_iso_unit_or_obj hS.isUnit_sMatrix hpos X.obj fun Y _ hY =>
    (muegerCentre_iff.1 hX ⟨Y, (b.centralizing_iff _).2 hY⟩).map b.centralizing.prop.ι with h | h
  · exact Or.inl (h.map b.centralizing.prop.isoMk)
  · exact Or.inr (h.map b.centralizing.prop.isoMk)

include hS hpos hne in
/-- A boson other than the unit in a modular category with positive dimensions can be condensed
to a modular category with positive dimensions, unitary if the category is. -/
theorem exists_isCondensation_localModules :
    ∃ (P : Type (max u v)) (_ : Category.{v} P) (_ : Abelian P) (_ : Linear ℂ P)
      (_ : MonoidalCategory P) (_ : MonoidalPreadditive P) (_ : MonoidalLinear ℂ P)
      (_ : RigidCategory P) (_ : IsFusionCategory ℂ P) (_ : BraidedCategory P)
      (_ : RibbonCategory P)
      (F : (centralizer (ObjectProperty.singleton b.obj)).FullSubcategory ⥤ P) (_ : F.Braided)
      (_ : F.Additive) (_ : F.Linear ℂ),
      IsModularCategory ℂ P ∧ HasPositiveDimensions P ∧ IsCondensation ℂ b.obj F ∧
        (IsUnitary Q → IsUnitary P) := by
  classical
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := Q)
  have : IsFusionCategory ℂ b.centralizing.prop.FullSubcategory :=
    b.centralizing.isFusionCategory ℂ
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ
    (C := b.centralizing.prop.FullSubcategory)
  let c := b.inCentralizer
  have hne' : ¬ Nonempty (c.obj ≅ 𝟙_ _) := fun ⟨e⟩ => hne ⟨b.centralizing.prop.ι.mapIso e⟩
  have hposC := b.hasPositiveDimensions_centralizing hpos
  have hsep := c.isSeparable hne' hposC
  have hconn := c.finrank_hom_algebra hne'
  have hθ := c.twist_algebra hposC
  have hA := b.centralizes_algebra_inCentralizer
  let P := LocalModules c.algebra
  let : Abelian P := LocalModules.abelian (k := ℂ) hsep
  let : RibbonCategory P := LocalModules.ribbonCategory hθ
  have hfus : IsFusionCategory ℂ P := LocalModules.isFusionCategory hsep hconn
  let F := LocalModules.free hA
  let R := (isLocalModule c.algebra).ι ⋙
    ModuleCompletion.forget (CentralAlgebra.centralOf c.algebra)
  let adj : F ⊣ R := LocalModules.freeForgetAdjunction hA
  have : R.Additive := adj.right_adjoint_additive
  obtain ⟨eR⟩ : Nonempty (R.obj (𝟙_ P) ≅ c.algebra) :=
    ModuleCompletion.nonempty_forget_unit_iso (A := CentralAlgebra.centralOf c.algebra)
  have := simple_unit ℂ (C := P)
  have hφ : Nonempty (F.obj c.obj ≅ 𝟙_ P) := by
    let i : F.obj c.obj ⊗ F.obj c.obj ≅ 𝟙_ P :=
      Functor.Monoidal.μIso F _ _ ≪≫ F.mapIso c.mulIso ≪≫ (Functor.Monoidal.εIso F).symm
    have hinv : IsInvertibleObject (F.obj c.obj) := ⟨_, ⟨i⟩, ⟨i⟩⟩
    have := hinv.simple_tensor_right (𝟙_ P)
    have : Simple (F.obj c.obj) := Simple.of_iso (λ_ (F.obj c.obj)).symm
    let g : c.obj ⟶ R.obj (𝟙_ P) := c.inr ≫ eR.inv
    have hg : (adj.homEquiv c.obj (𝟙_ P)).symm g ≠ 0 := fun h => by
      have h' : g = 0 := by
        rw [← (adj.homEquiv c.obj (𝟙_ P)).apply_symm_apply g, h, Adjunction.homEquiv_unit,
          Functor.map_zero, comp_zero]
      have := c.simple_obj
      exact id_nonzero c.obj (by
        rw [← c.inr_snd, show c.inr = 0 from (cancel_mono eR.inv).1 (h'.trans zero_comp.symm),
          zero_comp])
    have := isIso_of_hom_simple hg
    exact ⟨asIso ((adj.homEquiv c.obj (𝟙_ P)).symm g)⟩
  have hcentre : HasTrivialMuegerCentre P := LocalModules.hasTrivialMuegerCentre hA hsep hconn
    fun s _ hs => by
      rcases b.nonempty_iso_of_muegerCentre hS hpos s hs with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
      · exact ⟨F.mapIso e ≪≫ (Functor.Monoidal.εIso F).symm⟩
      · exact ⟨F.mapIso e ≪≫ hφ.some⟩
  have hposP : HasPositiveDimensions P :=
    LocalModules.hasPositiveDimensions hsep hconn hθ hposC
  have hdim : ∀ [Finite (SimpleClass P)],
      (∑ s : SimpleClass P, qdim ℂ s.rep ^ 2) ≠ 0 := fun {_} => by
    choose r hr he using fun s : SimpleClass P => hposP.exists_qdim_eq s.rep
    simp only [he, ← Complex.ofReal_pow, ← Complex.ofReal_sum, ne_eq, Complex.ofReal_eq_zero]
    exact (Finset.sum_pos (fun s _ => pow_pos (hr s) 2)
      ⟨unitClass ℂ P, Finset.mem_univ _⟩).ne'
  refine ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hfus, inferInstance, inferInstance, F,
    (inferInstance : (LocalModules.free hA).Braided),
    (inferInstance : (LocalModules.free hA).Additive),
    (inferInstance : (LocalModules.free hA).Linear ℂ),
    ⟨(isUnit_sMatrix_iff ℂ).2 ⟨hdim, hcentre⟩⟩, hposP, ⟨⟨b.mulIso⟩, ?_, R, ⟨adj⟩, ?_⟩,
    fun hU => ?_⟩
  · exact fun Y => ⟨_, ⟨LocalModules.retractFree hA Y⟩⟩
  · have : PreservesBinaryBiproducts b.centralizing.prop.ι :=
      preservesBinaryBiproducts_of_preservesBiproducts _
    exact ⟨b.centralizing.prop.ι.mapIso eR ≪≫ b.centralizing.prop.ι.mapBiprod _ _⟩
  · obtain ⟨U, hpd, hsum⟩ := (b.isUnitary_centralizing hU).exists_isPositiveDefinite
    obtain ⟨D⟩ := c.nonempty_adjointData U hpd hne'
    exact LocalModules.isUnitary U hsum D

include hS hpos hne in
/-- A boson other than the unit in a modular category with positive dimensions can be condensed
to a modular category with positive dimensions in the same universes, unitary if the category
is. -/
theorem exists_isCondensation :
    ∃ (P : Type u) (_ : Category.{v} P) (_ : Abelian P) (_ : Linear ℂ P) (_ : MonoidalCategory P)
      (_ : MonoidalPreadditive P) (_ : MonoidalLinear ℂ P) (_ : RigidCategory P)
      (_ : IsFusionCategory ℂ P) (_ : BraidedCategory P) (_ : RibbonCategory P)
      (F : (centralizer (ObjectProperty.singleton b.obj)).FullSubcategory ⥤ P) (_ : F.Braided)
      (_ : F.Additive) (_ : F.Linear ℂ),
      IsModularCategory ℂ P ∧ HasPositiveDimensions P ∧ IsCondensation ℂ b.obj F ∧
        (IsUnitary Q → IsUnitary P) := by
  obtain ⟨D, _, _, _, _, _, _, _, _, _, _, F, _, _, _, hD, hposD, hF, hDU⟩ :=
    b.exists_isCondensation_localModules hS hpos hne
  by_cases hU : IsUnitary Q
  · obtain ⟨P, _, _, _, _, _, _, _, _, _, _, E, _, _, _, hE, hmod, hposP, hP⟩ :=
      exists_smallModel_isUnitary.{u, v} (hDU hU)
    exact ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, F ⋙ E,
      inferInstance, inferInstance, inferInstance, hmod hD, hposP hposD, hF.comp_isEquivalence E,
      fun _ => hP⟩
  · obtain ⟨P, _, _, _, _, _, _, _, _, _, _, E, _, _, _, hE, hmod, hposP⟩ :=
      exists_smallModel.{u, v} (D := D)
    exact ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, F ⋙ E,
      inferInstance, inferInstance, inferInstance, hmod hD, hposP hposD, hF.comp_isEquivalence E,
      fun h => absurd h hU⟩

end BosonData

end Canon
