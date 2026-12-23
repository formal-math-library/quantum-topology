import Canon.Lemmas.MainEquivalence.Families.Proofs.CarriedComparisons
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ActingFirst
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.RestrictedComparisons

/-!
# Comparisons of colours beside any labels

Colours are compared beside any number of labels of a module that is not there.  The labels do not
matter: a comparison beside no labels extends to all others.

## Main results

* `SatakeTheory.MainEquivalence.carries_relabelArrow`: comparisons are carried along changes of the
  labels.
* `SatakeTheory.MainEquivalence.ColourComparison.existsUnique_of_alone`: comparisons of colours are
  those beside no labels.
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad
open CategoryTheory.Functor (BaseChange)
open LanglandsStatement.ModuleOperation (modulePosition positionsMap_modulePosition)
open LanglandsTheory (IsNodeBijective)
open SatakeTheory.ModuleFibre (mapOperation relabelModule)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Operations

variable {C : FactorisationOperad.{u}} {r t : ℕ}

/-- A change of the labels of the module keeps the positions of the colours. -/
theorem positionsMap_relabelModule (l : Fin r → Fin t) (c : Fin C.index.card)
    (j : Fin (ModuleFibre.withModule C r).positions) :
    positionsMap (relabelModule C l) j = some (Fin.castAdd _ c) ↔ j = Fin.castAdd _ c := by
  induction j using Fin.addCases with
  | left a =>
    have h : positionsMap (relabelModule C l) (Fin.castAdd _ a) = some (Fin.castAdd _ a) := by
      rw [positionsMap, Fin.addCases_left]
      exact if_neg Bool.false_ne_true
    rw [h, Option.some_inj]
  | right i =>
    obtain rfl : i = Fin.last _ := Subsingleton.elim (α := Fin 1) _ _
    rw [positionsMap_modulePosition, Option.some_inj]

/-- Maps that keep the colours change the labels of the module. -/
theorem eq_relabelModule {g : (⟨C, r⟩ : PlainOperator.{u}) ⟶ ⟨C, t⟩}
    (h : PlainOperator.colours.map g = 𝟙 C) :
    g = relabelModule C (HeckeActionOperad.Hom.label g) := by
  have hp : HeckeActionOperad.Hom.points g = 𝟙 C := h
  have ha (a) : HeckeActionOperad.Hom.act g a = none := Option.not_isSome_iff_eq_none.1
    (not_isSome_act g (b := a) (congrFun (congrArg FactorisationOperad.Hom.index hp) a))
  refine Hom.ext_of hp (funext fun i => Fin.elim0 i) ha rfl fun a a' =>
    iff_of_false (fun h => ?_) id
  exact absurd (Hom.acting_of_before g a a' h).1.1 (Option.not_isSome_iff_eq_none.2 (ha a))

/-- Colours beside no labels, as colours beside any labels. -/
def addLabels {X : PlainOperator.{u}} (h : C = X.points) : (⟨C, 0⟩ : PlainOperator.{u}) ⟶ X :=
  (ofPoints (eqToHom h) Fin.elim0 : ModuleFibre.withModule C 0 ⟶ X.operator)

end Operations

/-- Isomorphisms are universal for functors that are fully faithful. -/
theorem isUniversalOver_of_fullyFaithful {C C' D : Type*} [Category* C] [Category* C'] [Category* D]
    {P : C ⥤ D} {P' : C' ⥤ D} {R : C' ⥤ C} [R.Full] [R.Faithful] (hR : R ⋙ P = P') {a b c : D}
    {φ : a ⟶ b} {ψ : b ⟶ c} {x : C} {y : C'} {θ : x ⟶ R.obj y} (hθ : P.IsHomLift φ θ) [IsIso θ] :
    LanglandsSpectral.IsUniversalOver P P' R φ ψ θ := by
  subst hR
  intro W g hg
  obtain ⟨χ, ⟨hχ, rfl⟩, -⟩ :=
    Functor.IsStronglyCocartesian.universal_property P φ θ ψ (φ ≫ ψ) rfl g
  obtain ⟨f, rfl⟩ := R.map_surjective χ
  exact ⟨f, ⟨SegalAction.isHomLift_of_map ψ f, rfl⟩, fun f' hf' =>
    R.map_injective ((cancel_epi θ).1 hf'.2)⟩

variable {k : Type u} [Field k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳 𝒳₁ 𝒳₂ : Type*} [Category* 𝒳] [Category* 𝒳₁] [Category* 𝒳₂]
  {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}}
  {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}} {R₁ : ColourReadings hlift hfac P₁}
  {R₂ : ColourReadings hlift hfac P₂} {C : FactorisationOperad.{u + 1}} {r t : ℕ} {T : 𝒳} {T₁ : 𝒳₁}
  {T₂ : 𝒳₂}

/-- The labels of the module beside colours are changed. -/
abbrev relabelArrow (l : Fin r → Fin t) (hT : P.obj T = C) :
    (⟨⟨C, r⟩, T, hT⟩ : BaseChange PlainOperator.colours P) ⟶ ⟨⟨C, t⟩, T, hT⟩ :=
  ⟨relabelModule C l, 𝟙 T, IsHomLift.id hT⟩

/-- There is one map from colours beside no labels that keeps the colours. -/
theorem eq_of_isHomLift_id {X : PlainOperator.{u + 1}} {g g' : (⟨C, 0⟩ : PlainOperator) ⟶ X}
    (e : P.IsHomLift (PlainOperator.colours.map g) (𝟙 T))
    (e' : P.IsHomLift (PlainOperator.colours.map g') (𝟙 T)) : g = g' := by
  obtain ⟨D, t⟩ := X
  obtain rfl : C = D := (@IsHomLift.domain_eq _ _ _ _ P _ _ _ _ _ _ e).symm.trans
    (@IsHomLift.codomain_eq _ _ _ _ P _ _ _ _ _ _ e)
  have h : PlainOperator.colours.map g = 𝟙 C := eq_id_of_isHomLift e
  have h' : PlainOperator.colours.map g' = 𝟙 C := eq_id_of_isHomLift e'
  exact (eq_relabelModule h).trans ((congrArg (relabelModule C) (funext fun i => Fin.elim0 i)).trans
    (eq_relabelModule h').symm)

/-- There is one arrow from colours beside no labels over their identity. -/
theorem hom_ext_alone {X : PlainOperator.{u + 1}} {hT : P.obj T = C} {hX : P.obj T = X.points}
    {f g : ColourReadings.alone hT ⟶ (⟨X, T, hX⟩ : BaseChange PlainOperator.colours P)}
    (hf : BaseChange.Hom.total f = 𝟙 T) (hg : BaseChange.Hom.total g = 𝟙 T) : f = g :=
  BaseChange.Hom.ext (eq_of_isHomLift_id (P := P) (hf ▸ BaseChange.Hom.isHomLift f)
    (hg ▸ BaseChange.Hom.isHomLift g)) (hf.trans hg.symm)

namespace ColourReadings.IsRead

variable {R : ColourReadings hlift hfac P} (H : R.IsRead) {ρ : Operation toFinPtd.{u + 1}}
  (hρ : moduleOutputs ρ) {A : BaseChange PlainOperator.colours P}
  (v : ρ ⟶ Operation.identity A.base.operator (modulePosition _))
  {x y : ((SSet.truncation 2).obj (ImagedTuples hlift hfac ρ)).HomotopyCategory}

include H hρ

/-- There is a map to the reading at a module over each map of positions. -/
theorem exists_isHomLift {m : FinPtd.{u + 1}} (hx : (imagedIndex hlift hfac ρ).obj x = m)
    (f : m ⟶ (RootTuple.part ρ).obj (RootTuple.single v)) :
    ∃ φ : x ⟶ (R.read ρ).obj ⟨RootTuple.single v, A, rfl⟩,
      (imagedIndex hlift hfac ρ).IsHomLift f φ := by
  subst hx
  exact (H.existsUnique_module hρ v f).exists

/-- There is one map to an object that is the reading at a module. -/
theorem eq_of_isHomLift (hy : y = (R.read ρ).obj ⟨RootTuple.single v, A, rfl⟩) {φ ψ : x ⟶ y}
    {a b : FinPtd.{u + 1}} {f : a ⟶ b} (hφ : (imagedIndex hlift hfac ρ).IsHomLift f φ)
    (hψ : (imagedIndex hlift hfac ρ).IsHomLift f ψ) : φ = ψ := by
  subst hy
  exact H.hom_ext hρ f hφ hψ

end ColourReadings.IsRead

variable (hE : ∀ {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ), IsNodeBijective o →
    (pullImaged (hlift := hlift) (hfac := hfac)
      (ModuleOperation.toOperation.map o)).IsEquivalence)
  (H₁ : R₁.IsRead) (H₂ : R₂.IsRead)

include hE H₁ H₂

/-- **Comparisons are carried along changes of the labels.** -/
theorem carries_relabelArrow (l : Fin r → Fin t) (h₁ : P₁.obj T₁ = C) (h₂ : P₂.obj T₂ = C)
    {S : HeckeActionOperad.{u + 1}} {τ : ModuleFibre.withModule C t ⟶ S} {i s}
    (h : InfinityCat.positionMap toFinPtd τ i = some s) (hs : moduleOutputs (operationAt τ s)) :
    R₁.Carries R₂ (relabelModule C l) h (relabelArrow l h₁)
      (⟨⟨C, t⟩, T₂, h₂⟩ : BaseChange PlainOperator.colours P₂) := by
  obtain rfl : s = modulePosition S := hs
  let g := relabelModule C l
  let v : (mapOperation (g ≫ τ)).toOperationObj ⟶ (mapOperation τ).toOperationObj :=
    relabelFirst l τ
  intro hx hy ha hy₂ f hf
  let b : (⟨RootTuple.before g h, ⟨⟨C, r⟩, T₁, h₁⟩, hx⟩ : BaseChange (RootTuple.operator _)
      (BaseChange.toBase PlainOperator.colours P₁ ⋙ PlainOperator.toHecke)) ⟶
    ⟨.single (toSecond rfl _ ≫ toInputAt h), ⟨⟨C, t⟩, T₁, h₁⟩, hy⟩ :=
      ⟨RootTuple.ofBefore g h, relabelArrow l h₁, ha⟩
  have hl := @IsHomLift.eqToHom_comp_lift _ _ _ _ _ _ _ _ _ _ _
    (isHomLift_of_comp_eq (R₁.read_index _) b) _ (R₁.read_comp_single hy rfl)
  induction i using Fin.addCases with
  | left c =>
    have hc : InfinityCat.positionMap toFinPtd (g ≫ τ) (Fin.castAdd _ c) =
        some (modulePosition S) := (positionMap_comp toFinPtd _ _ _).trans
      ((congrArg (Option.bind · _) ((positionsMap_relabelModule l c _).2 rfl)).trans h)
    have hY : RootTuple.before g h = RootTuple.single (toInputAt hc) := by
      have key : ∀ {E : Set (Fin (ModuleFibre.withModule C r).positions)}
          (_ : E = {Fin.castAdd _ c}) (e₁) (e₂),
          (⟨PartTuple.ofSet _ E, 𝟙 _, g ≫ τ, e₁, e₂⟩ :
            RootTuple (mapOperation (g ≫ τ)).toOperationObj) = RootTuple.single (toInputAt hc) := by
        rintro _ rfl _ _
        rfl
      exact key (Set.ext fun j => positionsMap_relabelModule l c j) _ _
    have hi : IsIso ((R₁.read _).map b) := by
      have key : ∀ {Y : RootTuple (mapOperation (g ≫ τ)).toOperationObj}
          (_ : Y = RootTuple.single (toInputAt hc)) (k)
          (f : Y ⟶ .single (toSecond rfl _ ≫ toInputAt h))
          (e : (BaseChange.toBase PlainOperator.colours P₁ ⋙ PlainOperator.toHecke).IsHomLift
            ((RootTuple.operator _).map f) (relabelArrow l h₁)),
          IsIso ((R₁.read _).map (⟨f, relabelArrow l h₁, e⟩ : (⟨Y, _, k⟩ : BaseChange _ _) ⟶
            ⟨_, _, hy⟩)) := by
        rintro _ rfl k f e
        exact H₁.isIso_read rfl (relabelArrow l h₁) (@Functor.IsStronglyCocartesian.of_isIso _ _ _ _
          P₁ _ _ _ _ (𝟙 C) (𝟙 T₁) (IsHomLift.id h₁) inferInstance)
            (isKeptColour_relabelModule l c) (toInputAt hc) _ f e
      exact key hY hx (RootTuple.ofBefore g h) ha
    have := hE (relabelFirst l τ) (isNodeBijective_relabelFirst l τ)
    have : (pullImaged (hlift := hlift) (hfac := hfac) v).IsEquivalence := this
    have hi' : IsIso ((R₁.read _).map b ≫ eqToHom (R₁.read_comp_single hy rfl)) :=
      @IsIso.comp_isIso _ _ _ _ _ _ _ hi (inferInstanceAs (IsIso (eqToHom _)))
    exact @isUniversalOver_of_fullyFaithful _ _ _ _ _ _ _ _ _ _ _ (pullImaged_index v) _ _ _ _ _ _
      _ _ hl hi' _ f hf
  | right i =>
    obtain rfl : i = Fin.last _ := Subsingleton.elim (α := Fin 1) _ _
    obtain ⟨n, hn⟩ := H₂.exists_isHomLift rfl (A := ⟨⟨C, t⟩, T₂, h₂⟩) (toInputAt h)
      (Functor.congr_obj (R₁.read_index _) ⟨RootTuple.single (toInputAt h), ⟨⟨C, t⟩, T₁, h₁⟩, rfl⟩)
      (𝟙 _)
    refine ⟨n, ⟨hn, ?_⟩, fun n' hn' =>
      H₂.eq_of_isHomLift rfl (A := ⟨⟨C, t⟩, T₂, h₂⟩) (toInputAt h) rfl hn'.1 hn⟩
    have hn' := LanglandsTheory.Hecke.isHomLift_map (pullImaged_index v) hn
    exact H₂.eq_of_isHomLift rfl (A := ⟨⟨C, t⟩, T₂, h₂⟩) (toSecond rfl _ ≫ toInputAt h)
      (R₂.read_comp_single hy₂ rfl).symm (@IsHomLift.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl hn') hf

/-- **Comparisons are carried along maps that keep the colours.** -/
theorem existsUnique_commutes_of_kept [CharZero k] {X Y : PlainOperator.{u + 1}}
    {k₁ : P₁.obj T₁ = X.points} {k₂ : P₂.obj T₂ = X.points} {k₁' : P₁.obj T₁ = Y.points}
    {k₂' : P₂.obj T₂ = Y.points} {g : X ⟶ Y}
    (e₁ : P₁.IsHomLift (PlainOperator.colours.map g) (𝟙 T₁))
    (e₂ : P₂.IsHomLift (PlainOperator.colours.map g) (𝟙 T₂))
    (c : Comparison R₁ R₂ moduleOutputs ⟨X, T₁, k₁⟩ ⟨X, T₂, k₂⟩) :
    ∃! d : Comparison R₁ R₂ moduleOutputs ⟨Y, T₁, k₁'⟩ ⟨Y, T₂, k₂'⟩,
      c.Commutes d ⟨g, 𝟙 T₁, e₁⟩ ⟨g, 𝟙 T₂, e₂⟩ := by
  obtain ⟨C, r⟩ := X
  obtain ⟨D, t⟩ := Y
  obtain rfl : C = D := k₁.symm.trans k₁'
  obtain ⟨l, rfl⟩ : ∃ l, g = relabelModule C l := ⟨_, eq_relabelModule (eq_id_of_isHomLift e₁)⟩
  exact Comparison.existsUnique_carried (fun {_ _ _} _ _ {_} h => h) H₁.keepsSelections
    H₂.keepsSelections (isHomLift_toHecke (relabelArrow l k₁))
    (isHomLift_toHecke (relabelArrow l k₂))
    (fun h hs => carries_relabelArrow hE H₁ H₂ l k₁ k₂ h hs) c

namespace ColourComparison

omit hE H₁ H₂ in
/-- Comparisons of colours are equal if they are beside all labels. -/
theorem ext_app {c d : ColourComparison R₁ R₂ T₁ T₂} (h : ∀ {X : PlainOperator.{u + 1}} k₁ k₂,
    c.app (X := X) k₁ k₂ = d.app k₁ k₂) : c = d := by
  obtain ⟨_, a, _⟩ := c
  obtain ⟨_, b, _⟩ := d
  obtain rfl : @a = @b := by
    funext X k₁ k₂
    exact h k₁ k₂
  rfl

/-- **Comparisons of colours are those beside no labels.** -/
theorem existsUnique_of_alone [CharZero k] (h₁ : P₁.obj T₁ = C) (h₂ : P₂.obj T₂ = C)
    (c : Comparison R₁ R₂ moduleOutputs (ColourReadings.alone h₁) (ColourReadings.alone h₂)) :
    ∃! d : ColourComparison R₁ R₂ T₁ T₂, d.app (X := ⟨C, 0⟩) h₁ h₂ = c := by
  have e₁ {X : PlainOperator.{u + 1}} (k₁ : P₁.obj T₁ = X.points) :
      P₁.IsHomLift (PlainOperator.colours.map (addLabels (h₁.symm.trans k₁))) (𝟙 T₁) :=
    IsHomLift.id_lift_eqToHom_domain (h₁.symm.trans k₁) h₁
  have e₂ {X : PlainOperator.{u + 1}} (k₁ : P₁.obj T₁ = X.points) :
      P₂.IsHomLift (PlainOperator.colours.map (addLabels (h₁.symm.trans k₁))) (𝟙 T₂) :=
    IsHomLift.id_lift_eqToHom_domain (h₁.symm.trans k₁) h₂
  have key {X : PlainOperator.{u + 1}} (k₁ : P₁.obj T₁ = X.points) (k₂ : P₂.obj T₂ = X.points) :=
    existsUnique_commutes_of_kept (k₁' := k₁) (k₂' := k₂) hE H₁ H₂ (e₁ k₁) (e₂ k₁) c
  choose a ha hu using @key
  have hu' {X : PlainOperator.{u + 1}} {k₁ : P₁.obj T₁ = X.points} {k₂ : P₂.obj T₂ = X.points} {b}
      {f₁ : ColourReadings.alone h₁ ⟶ (⟨X, T₁, k₁⟩ : BaseChange PlainOperator.colours P₁)}
      {f₂ : ColourReadings.alone h₂ ⟶ (⟨X, T₂, k₂⟩ : BaseChange PlainOperator.colours P₂)}
      (i₁ : BaseChange.Hom.total f₁ = 𝟙 T₁) (i₂ : BaseChange.Hom.total f₂ = 𝟙 T₂)
      (h : c.Commutes b f₁ f₂) : b = a k₁ k₂ := by
    obtain rfl := hom_ext_alone (g := ⟨addLabels (h₁.symm.trans k₁), 𝟙 T₁, e₁ k₁⟩) i₁ rfl
    obtain rfl := hom_ext_alone (g := ⟨addLabels (h₁.symm.trans k₁), 𝟙 T₂, e₂ k₁⟩) i₂ rfl
    exact hu k₁ k₂ b h
  refine ⟨⟨h₁.trans h₂.symm, fun k₁ k₂ => a k₁ k₂, fun v k₁ k₂ k₁' k₂' i₁ i₂ => ?_⟩,
    (hu' rfl rfl c.commutes_id).symm, fun d hd => ext_app fun k₁ k₂ => ?_⟩
  · obtain ⟨b, hb, -⟩ := existsUnique_commutes_of_kept (k₁' := k₁') (k₂' := k₂') hE H₁ H₂ i₁ i₂
      (a k₁ k₂)
    exact hu' (Category.comp_id _) (Category.comp_id _) ((ha k₁ k₂).comp hb) ▸ hb
  · subst hd
    exact hu k₁ k₂ _ (d.commutes (addLabels (h₁.symm.trans k₁)) h₁ h₂ k₁ k₂ (e₁ k₁) (e₂ k₁))

end ColourComparison

end SatakeTheory.MainEquivalence

end
