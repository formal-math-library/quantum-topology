import Canon.Lemmas.MainEquivalence.Families.Proofs.PartComparisons
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ActingFirst
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ColourComparisons

/-!
# Comparisons of colours that are kept

A comparison of colours at a colour that is kept is an isomorphism where the comparison at what this
colour becomes is one.

## Main results

* `SatakeTheory.MainEquivalence.ColourComparison.Commutes.isIso_map_single_iff`: what the colour
  becomes.
* `SatakeTheory.MainEquivalence.ColourComparison.isIso_map_relabel_iff`: other labels of the module.
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad
open CategoryTheory.Functor (BaseChange)
open LanglandsTheory.HeckeSteps (IsKeptColour)
open SatakeTheory.ModuleFibre (relabelModule)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- What goes to a colour that is kept is one colour. -/
theorem eq_castAdd_of_isKeptColour {X Y : HeckeActionOperad.{u}} {g : X ⟶ Y}
    {m : Fin X.points.index.card} {r : Fin Y.points.index.card} (h : IsKeptColour g r)
    (hm : g.points.index m = some r) {j : Fin X.positions}
    (hj : positionsMap g j = some (Fin.castAdd _ r)) : j = Fin.castAdd _ m := by
  obtain ⟨a, ha, -⟩ := h
  induction j using Fin.addCases with
  | left b =>
    rw [positionsMap, Fin.addCases_left] at hj
    split at hj
    · exact absurd (congrArg Fin.val (Option.some_injective _ hj)) (by simp; omega)
    · obtain ⟨r', hr', e⟩ := Option.map_eq_some_iff.1 hj
      obtain rfl := Fin.castAdd_injective _ _ e
      rw [((ha b).1 hr').trans ((ha m).1 hm).symm]
  | right i =>
    rw [positionsMap, Fin.addCases_right] at hj
    obtain ⟨r', -, e⟩ := Option.map_eq_some_iff.1 hj
    exact absurd (congrArg Fin.val e) (by simp; omega)

variable {k : Type u} [Field k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳₁ 𝒳₂ : Type*} [Category* 𝒳₁] [Category* 𝒳₂] {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}}
  {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}} {R₁ : ColourReadings hlift hfac P₁}
  {R₂ : ColourReadings hlift hfac P₂} {T₁ K₁ : 𝒳₁} {T₂ K₂ : 𝒳₂} {c : ColourComparison R₁ R₂ T₁ T₂}
  {d : ColourComparison R₁ R₂ K₁ K₂} {a₁ : T₁ ⟶ K₁} {a₂ : T₂ ⟶ K₂}

/-- **A comparison at a colour that is kept** is an isomorphism where the comparison at what this
colour becomes is one. -/
theorem ColourComparison.Commutes.isIso_map_single_iff (h : c.Commutes d a₁ a₂) (hR₁ : R₁.IsRead)
    (hR₂ : R₂.IsRead) {Y Z : PlainOperator.{u + 1}} {g : Y ⟶ Z}
    (ha₁ : P₁.IsStronglyCocartesian (PlainOperator.colours.map g) a₁)
    (ha₂ : P₂.IsStronglyCocartesian (PlainOperator.colours.map g) a₂)
    {m : Fin Y.points.index.card} {r : Fin Z.points.index.card} (hr : IsKeptColour g r)
    (hm : (PlainOperator.colours.map g).index m = some r)
    {ρ : Operation HeckeActionOperad.toFinPtd.{u + 1}} (hρ : moduleOutputs ρ)
    {v : ρ ⟶ Operation.identity Y.operator (Fin.castAdd _ m)}
    {w : ρ ⟶ Operation.identity Z.operator (Fin.castAdd _ r)}
    (hv : Epi v.pre) (e : v.pre ≫ PlainOperator.toHecke.map g = w.pre) {h₁ h₂ h₁' h₂'} {D : Type*}
    [Category* D]
    (F : _ ⥤ D) : IsIso (F.map ((c.app h₁ h₂).app hρ (RootTuple.single v) rfl rfl)) ↔
      IsIso (F.map ((d.app h₁' h₂').app hρ (RootTuple.single w) rfl rfl)) := by
  have hm' (j) (hj : InfinityCat.positionMap toFinPtd (PlainOperator.toHecke.map g) j =
      some (Fin.castAdd _ r)) : j = Fin.castAdd _ m :=
    eq_castAdd_of_isKeptColour (X := Y.operator) (Y := Z.operator) (g := g) hr hm hj
  have e' : PlainOperator.toHecke.map g ≫ w.post = v.post := (cancel_epi v.pre).1
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ w.post) e).trans
      ((congrArg (w.pre ≫ ·) (Category.id_comp w.post)).symm.trans (w.fac.trans
        (v.fac.symm.trans (congrArg (v.pre ≫ ·) (Category.id_comp v.post)))))))
  let f : RootTuple.single v ⟶ RootTuple.single w :=
    RootTuple.singleMap (PlainOperator.toHecke.map g) hm' e e'
  let b₁ : (⟨Y, T₁, h₁⟩ : BaseChange PlainOperator.colours P₁) ⟶ ⟨Z, K₁, h₁'⟩ :=
    ⟨g, a₁, ha₁.toIsHomLift⟩
  let b₂ : (⟨Y, T₂, h₂⟩ : BaseChange PlainOperator.colours P₂) ⟶ ⟨Z, K₂, h₂'⟩ :=
    ⟨g, a₂, ha₂.toIsHomLift⟩
  have l₁ : (BaseChange.toBase PlainOperator.colours P₁ ⋙ PlainOperator.toHecke).IsHomLift
      ((RootTuple.operator _).map f) b₁ :=
    inferInstanceAs ((BaseChange.toBase _ _ ⋙ PlainOperator.toHecke).IsHomLift
      ((BaseChange.toBase _ _ ⋙ PlainOperator.toHecke).map b₁) b₁)
  have l₂ : (BaseChange.toBase PlainOperator.colours P₂ ⋙ PlainOperator.toHecke).IsHomLift
      ((RootTuple.operator _).map f) b₂ :=
    inferInstanceAs ((BaseChange.toBase _ _ ⋙ PlainOperator.toHecke).IsHomLift
      ((BaseChange.toBase _ _ ⋙ PlainOperator.toHecke).map b₂) b₂)
  have i₁ := hR₁.isIso_read hρ b₁ ha₁ hr v w f l₁
  have i₂ := hR₂.isIso_read hρ b₂ ha₂ hr v w f l₂
  have hb : (c.app h₁ h₂).Commutes (d.app h₁' h₂') b₁ b₂ :=
    h g h₁ h₂ h₁' h₂' ha₁.toIsHomLift ha₂.toIsHomLift
  exact hb.isIso_map_app_iff hρ i₁ i₂ F

variable (c) in
/-- **Comparisons at one colour** are isomorphisms in the same places for all labels of the
module. -/
theorem ColourComparison.isIso_map_relabel_iff (hR₁ : R₁.IsRead) (hR₂ : R₂.IsRead)
    {C : FactorisationOperad.{u + 1}} (h₁ : P₁.obj T₁ = C) (h₂ : P₂.obj T₂ = C) {s t : ℕ}
    (l : Fin s → Fin t) {m : Fin C.index.card}
    {ρ : Operation HeckeActionOperad.toFinPtd.{u + 1}} (hρ : moduleOutputs ρ)
    {v : ρ ⟶ Operation.identity (ModuleFibre.withModule C s) (Fin.castAdd _ m)}
    {w : ρ ⟶ Operation.identity (ModuleFibre.withModule C t) (Fin.castAdd _ m)}
    (hv : Epi v.pre) (e : v.pre ≫ relabelModule C l = w.pre) {D : Type*} [Category* D]
    (F : _ ⥤ D) :
    IsIso (F.map ((c.app (X := ⟨C, s⟩) h₁ h₂).app hρ (RootTuple.single v) rfl rfl)) ↔
      IsIso (F.map ((c.app (X := ⟨C, t⟩) h₁ h₂).app hρ (RootTuple.single w) rfl rfl)) :=
  have i₁ : P₁.IsStronglyCocartesian (𝟙 C) (𝟙 T₁) :=
    have := IsHomLift.id (p := P₁) h₁
    inferInstance
  have i₂ : P₂.IsStronglyCocartesian (𝟙 C) (𝟙 T₂) :=
    have := IsHomLift.id (p := P₂) h₂
    inferInstance
  let g : (⟨C, s⟩ : PlainOperator.{u + 1}) ⟶ ⟨C, t⟩ := relabelModule C l
  Commutes.isIso_map_single_iff (c := c) (d := c) c.commutes hR₁ hR₂ (g := g) i₁ i₂
    (isKeptColour_relabelModule l m) rfl hρ hv e F

end SatakeTheory.MainEquivalence

end
