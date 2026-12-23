import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ExtendedComparisons

/-!
# Comparisons of colours give comparisons of tuples

If the colours of two tuples are compared, then there is a comparison of the tuples that commutes
with those of the colours.  An operation out of the colour is cut after it acts, and after the first
part the rest may be forgotten.  There the comparison of the tuples is the one that fits.

## Main results

* `SatakeTheory.MainEquivalence.ComparedLetters.exists_restricts`
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad
open CategoryTheory.Functor (BaseChange)
open LanglandsStatement.ModuleOperation (modulePosition)
open LanglandsTheory (IsNodeBijective)
open SatakeTheory.ModuleFibre (mapOperation colourAction)

noncomputable section

namespace SatakeTheory.MainEquivalence.ComparedLetters

variable {k : Type u} [Field k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳₁ 𝒳₂ : Type*} [Category* 𝒳₁] [Category* 𝒳₂]
  {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}} {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}}
  {R₁ : ColourReadings hlift hfac P₁} {R₂ : ColourReadings hlift hfac P₂}
  {T₁ : 𝒳₁} {T₂ : 𝒳₂}
  (hE : ∀ {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ), IsNodeBijective o →
    (pullImaged (hlift := hlift) (hfac := hfac) (ModuleOperation.toOperation.map o)).IsEquivalence)

include hE

section

variable {Y : PlainOperator.{u + 1}} {l : ComparedLetters R₁ R₂ Y.points T₁ T₂}
  {h₁ : P₁.obj T₁ = Y.points} {h₂ : P₂.obj T₂ = Y.points}

/-- The comparison of the tuples fits to those of the colours. -/
theorem fits_of_isExtended (H₂ : R₂.IsRead)
    {d : Comparison R₁ R₂ moduleOutputs ⟨Y, T₁, h₁⟩ ⟨Y, T₂, h₂⟩}
    (hd : ∀ {S : HeckeActionOperad.{u + 1}} {τ : Y.operator ⟶ S} {i : Fin Y.operator.positions}
      {s : Fin S.positions} (h : InfinityCat.positionMap HeckeActionOperad.toFinPtd τ i = some s)
      (hs : moduleOutputs (operationAt τ s)),
      l.IsExtended h₁ h₂ h (d.app hs (RootTuple.single (toInputAt h)) rfl rfl))
    {a : Fin Y.points.index.card} {m : ℕ}
    {g : Y ⟶ (⟨(heckeObject (l.card a)).points, m⟩ : PlainOperator.{u + 1})}
    (hg : PlainOperator.colours.map g = l.map a)
    (e₁ : P₁.IsHomLift (PlainOperator.colours.map g) (l.toLeft a))
    (e₂ : P₂.IsHomLift (PlainOperator.colours.map g) (l.toRight a)) (k₁ k₂)
    {S : HeckeActionOperad.{u + 1}}
    (w : (⟨(heckeObject (l.card a)).points, m⟩ : PlainOperator.{u + 1}).operator ⟶ S)
    {s : Fin S.positions} (hw : InfinityCat.positionMap HeckeActionOperad.toFinPtd w
      (Fin.castAdd _ (0 : Fin 1)) = some s)
    (h : InfinityCat.positionMap HeckeActionOperad.toFinPtd (PlainOperator.toHecke.map g ≫ w)
      (Fin.castAdd _ a) = some s)
    (hs : moduleOutputs (operationAt (PlainOperator.toHecke.map g ≫ w) s)) :
    ((l.comparison a).app k₁ k₂).Fits hs
      (RootTuple.singleHom (u := toInputAt h) (w := toSecond rfl _ ≫ toInputAt hw)
        (PlainOperator.toHecke.map g) (fun _ => l.eq_of_positionMap hg)
        ((Category.id_comp _).trans (Category.comp_id _).symm)
        (congrArg (_ ≫ ·) (Category.comp_id _)))
      (isHomLift_toHecke (⟨g, l.toLeft a, e₁⟩ : (⟨Y, T₁, h₁⟩ : BaseChange _ P₁) ⟶
        ⟨⟨(heckeObject (l.card a)).points, m⟩, _, k₁⟩))
      (isHomLift_toHecke (⟨g, l.toRight a, e₂⟩ : (⟨Y, T₂, h₂⟩ : BaseChange _ P₂) ⟶
        ⟨⟨(heckeObject (l.card a)).points, m⟩, _, k₂⟩))
      (d.app hs (RootTuple.single (toInputAt h)) rfl rfl) := by
  obtain rfl : s = modulePosition S := hs
  let K : PlainOperator.{u + 1} := ⟨(heckeObject (l.card a)).points, m⟩
  have hk : KeepsLetter (𝟙 K.points) (0 : Fin 1) :=
    ⟨fun _ => ⟨fun h => Option.some_injective _ h, fun h => congrArg some h⟩,
      fun _ => Function.bijective_id⟩
  have hcut := hk.exists_cut w (isSome_act_of_positionsMap w (0 : Fin 1) hw)
  obtain ⟨Y', b, c, v, e, hi, rfl, hv, hb⟩ := hcut
  let G := PlainOperator.toHecke.map g
  let B := PlainOperator.toHecke.map b
  have hG : InfinityCat.positionMap HeckeActionOperad.toFinPtd G (Fin.castAdd _ a) =
      some (Fin.castAdd _ (0 : Fin 1)) :=
    (positionsMap_eq_castAdd _ _ _).2 ⟨a, rfl, ((hg ▸ l.keepsLetter a :
      KeepsLetter (PlainOperator.colours.map g) a).index_eq_some a).2 rfl⟩
  have hB : InfinityCat.positionMap HeckeActionOperad.toFinPtd B (Fin.castAdd _ (0 : Fin 1)) =
      some (modulePosition _) := (toActingColour B hi).map_root
  have hGB : InfinityCat.positionMap HeckeActionOperad.toFinPtd (G ≫ B) (Fin.castAdd _ a) =
      some (modulePosition _) :=
    (positionMap_comp _ G B _).trans ((congrArg (Option.bind · _) hG).trans hB)
  -- the colour acts last
  have fac : (G ≫ B) ≫ PlainOperator.toHecke.map Y'.toModule =
      PlainOperator.toHecke.map (g ≫ v) ≫ colourAction _ e :=
    (Category.assoc _ _ _).trans ((congrArg (G ≫ ·) hb).trans (Category.assoc _ _ _).symm)
  have hg' : PlainOperator.colours.map (g ≫ v) = l.map a :=
    (PlainOperator.colours.map_comp g v).trans ((congrArg (_ ≫ ·) hv).trans
      ((Category.comp_id _).trans hg))
  have hA := positionMap_eq_module fac hGB
  have hj := positionMap_eq_module (f' := PlainOperator.toHecke.map Y'.toModule)
    (f'' := PlainOperator.toHecke.map v ≫ colourAction _ e) hb hB
  have H := ((hd hA rfl).fits hg').of_relabel H₂ hg hv e₁ e₂ k₁ k₂ hj
    ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (Category.assoc _ _ _).symm)
  -- nothing is lost if the rest is forgotten
  let o : mapOperation (PlainOperator.toHecke.map (g ≫ v) ≫ colourAction _ e) ⟶
    mapOperation (G ≫ B) := toFirstModule fac
  have ho := hE o (isNodeBijective_of_pre_eq o rfl (fun _ => rfl) Function.bijective_id)
  have hf := toFirstModule_toInputAt fac hGB hA
  have hf' : toFirstModule fac ≫ toSecond rfl _ ≫ toInputAt hB =
      toSecond (Category.assoc G (PlainOperator.toHecke.map v) (colourAction _ e)).symm _ ≫
        toInputAt hj :=
    Operation.Hom.ext (Category.id_comp _)
      ((congrArg (· ≫ _) (Category.comp_id B)).trans (hb.trans (Category.comp_id _).symm))
  have H' : ((l.comparison a).app k₁ k₂).Fits rfl
      (RootTuple.singleHom (u := toInputAt hGB) (w := toSecond rfl _ ≫ toInputAt hB) G
        (fun _ => l.eq_of_positionMap hg) ((Category.id_comp _).trans (Category.comp_id _).symm)
        (congrArg (G ≫ ·) (Category.comp_id B)))
      (isHomLift_toHecke (⟨g, l.toLeft a, e₁⟩ : (⟨Y, T₁, h₁⟩ : BaseChange _ P₁) ⟶
        ⟨⟨(heckeObject (l.card a)).points, m⟩, _, k₁⟩))
      (isHomLift_toHecke (⟨g, l.toRight a, e₂⟩ : (⟨Y, T₂, h₂⟩ : BaseChange _ P₂) ⟶
        ⟨⟨(heckeObject (l.card a)).points, m⟩, _, k₂⟩))
      (d.app rfl (RootTuple.single (toInputAt hGB)) rfl rfl) :=
    Comparison.Fits.of_along_single (toFirstModule fac) ho.faithful hf hf' H
      (d.app_single_heq rfl rfl (toFirstModule fac) hf rfl rfl)
  have fac' : (G ≫ B) ≫ c = G ≫ B ≫ c := Category.assoc G B c
  have hl := toFirstModule_toInputAt fac' hGB h
  exact H'.along_single (toFirstModule fac') hl
    (Operation.Hom.ext (Category.id_comp _)
      ((congrArg (· ≫ _) (Category.comp_id B)).trans (Category.comp_id _).symm))
    (d.app_single_heq rfl rfl (toFirstModule fac') hl rfl rfl)

end

/-- **Comparisons of the colours of two tuples** give one of the tuples. -/
theorem exists_restricts [CharZero k] (H₁ : R₁.IsRead) (H₂ : R₂.IsRead)
    {D : FactorisationOperad.{u + 1}} (l : ComparedLetters R₁ R₂ D T₁ T₂)
    {Y : PlainOperator.{u + 1}} (hY : Y.points = D) (h₁ : P₁.obj T₁ = Y.points)
    (h₂ : P₂.obj T₂ = Y.points) :
    ∃ d : Comparison R₁ R₂ moduleOutputs ⟨Y, T₁, h₁⟩ ⟨Y, T₂, h₂⟩, l.Restricts d := by
  subst hY
  obtain ⟨d, hd⟩ := l.exists_isExtended h₁ h₂ hE H₁ H₂
  refine ⟨d, fun a Z g k₁ k₂ e₁ e₂ => ?_⟩
  have hl := (l.isStronglyCocartesian_toLeft a).toIsHomLift
  obtain ⟨P, m⟩ := Z
  obtain rfl : P = (heckeObject (l.card a)).points :=
    k₁.symm.trans (IsHomLift.codomain_eq P₁ (l.map a) (l.toLeft a))
  have hg : PlainOperator.colours.map g = l.map a :=
    (@IsHomLift.fac _ _ _ _ P₁ _ _ _ _ _ (l.toLeft a) e₁).trans
      (@IsHomLift.fac _ _ _ _ P₁ _ _ _ _ (l.map a) (l.toLeft a) hl).symm
  let Z : PlainOperator.{u + 1} := ⟨(heckeObject (l.card a)).points, m⟩
  let b₁ : (⟨Y, T₁, h₁⟩ : BaseChange PlainOperator.colours P₁) ⟶ ⟨Z, l.left a, k₁⟩ :=
    ⟨g, l.toLeft a, e₁⟩
  let b₂ : (⟨Y, T₂, h₂⟩ : BaseChange PlainOperator.colours P₂) ⟶ ⟨Z, l.right a, k₂⟩ :=
    ⟨g, l.toRight a, e₂⟩
  refine Comparison.commutes_of_single H₂.keepsSelections (isHomLift_toHecke b₁)
    (isHomLift_toHecke b₂) rfl rfl ?_
  intro ρ hρ i u W f s₁ s₂ i₁ i₂
  induction i using Fin.addCases with
  | right i =>
    obtain rfl : i = Fin.last _ := Subsingleton.elim (α := Fin 1) _ _
    have l₁ := isHomLift_of_comp_eq (R₁.read_index ρ)
      (⟨f, b₁, i₁⟩ : (⟨W, ⟨Y, T₁, h₁⟩, s₁⟩ : BaseChange _ _) ⟶ ⟨.single u, ⟨Z, _, k₁⟩, rfl⟩)
    have l₂ := isHomLift_of_comp_eq (R₂.read_index ρ)
      (⟨f, b₂, i₂⟩ : (⟨W, ⟨Y, T₂, h₂⟩, s₂⟩ : BaseChange _ _) ⟶ ⟨.single u, ⟨Z, _, k₂⟩, rfl⟩)
    have l₃ := d.isHomLift hρ W s₁ s₂
    have l₄ := ((l.comparison a).app k₁ k₂).isHomLift hρ (RootTuple.single u) rfl rfl
    exact H₂.hom_ext hρ (A := ⟨Z, _, k₂⟩) (v := u) ((RootTuple.part ρ).map f)
      (@IsHomLift.comp_lift_id_right _ _ _ _ _ _ _ _ _ _ _ _ l₁ _ l₄)
      (@IsHomLift.comp_lift_id_left _ _ _ _ _ _ _ _ _ _ _ _ l₂ _ l₃)
  | left i =>
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    have hG : InfinityCat.positionMap HeckeActionOperad.toFinPtd (PlainOperator.toHecke.map g)
        (Fin.castAdd _ a) = some (Fin.castAdd _ (0 : Fin 1)) :=
      (positionsMap_eq_castAdd _ _ _).2 ⟨a, rfl, ((hg ▸ l.keepsLetter a :
        KeepsLetter (PlainOperator.colours.map g) a).index_eq_some a).2 rfl⟩
    exact Comparison.map_comp_app_of_fits (fun _ _ _ h => h) (isHomLift_toHecke b₁)
      (isHomLift_toHecke b₂) hG (fun _ => l.eq_of_positionMap hg)
      (fun w _ hw h hs => fits_of_isExtended hE H₂ hd hg e₁ e₂ k₁ k₂ w hw h hs) hρ u f s₁ s₂ i₁ i₂

end SatakeTheory.MainEquivalence.ComparedLetters

end
