import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LastComparisons

/-!
# Comparisons at the last colour after a change of the labels

Maps of readings that fit to the comparison of a colour which acts last still do so when the labels
of the module are changed, before or after this colour acts.

## Main results

* `SatakeTheory.MainEquivalence.ComparedLetters.Fits.relabel`: the labels may be changed.
* `SatakeTheory.MainEquivalence.ComparedLetters.Fits.of_relabel`: the change may be left out.
* `SatakeTheory.MainEquivalence.ComparedLetters.IsLast.comp`: inverse images keep maps that fit after
  the other colours are forgotten.
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad
open CategoryTheory.Functor (BaseChange)
open LanglandsStatement.ModuleOperation (modulePosition)
open SatakeTheory.ModuleFibre (colourAction relabelModule)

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
  {T₁ : 𝒳₁} {T₂ : 𝒳₂} {Y : PlainOperator.{u + 1}} {l : ComparedLetters R₁ R₂ Y.points T₁ T₂}
  {h₁ : P₁.obj T₁ = Y.points} {h₂ : P₂.obj T₂ = Y.points} {a : Fin Y.points.index.card} {m m' : ℕ}

/-- Maps that fit do so after a change of the labels. -/
theorem Fits.relabel {g : Y ⟶ (⟨(heckeObject (l.card a)).points, m⟩ : PlainOperator.{u + 1})}
    {hg : PlainOperator.colours.map g = l.map a} {e : Fin (l.card a + 1) → Fin m}
    (r : Fin m → Fin m')
    {h : InfinityCat.positionMap HeckeActionOperad.toFinPtd
      (PlainOperator.toHecke.map g ≫ colourAction _ e) (Fin.castAdd _ a) = some (modulePosition _)}
    {φ : (R₁.read _).obj ⟨RootTuple.single (toInputAt h), ⟨Y, T₁, h₁⟩, rfl⟩ ⟶
      (R₂.read _).obj ⟨RootTuple.single (toInputAt h), ⟨Y, T₂, h₂⟩, rfl⟩}
    (H : l.Fits h₁ h₂ hg e h φ)
    {g' : Y ⟶ (⟨(heckeObject (l.card a)).points, m'⟩ : PlainOperator.{u + 1})}
    (hr : g ≫ (relabelModule _ r : (⟨(heckeObject (l.card a)).points, m⟩ : PlainOperator.{u + 1}) ⟶
      ⟨(heckeObject (l.card a)).points, m'⟩) = g')
    (w : (PlainOperator.toHecke.map g ≫ colourAction _ e) ≫ relabelModule _ r =
      PlainOperator.toHecke.map g' ≫ colourAction _ (r ∘ e))
    {hg' : PlainOperator.colours.map g' = l.map a} {h'}
    {φ' : (R₁.read _).obj ⟨RootTuple.single (toInputAt h'), ⟨Y, T₁, h₁⟩, rfl⟩ ⟶
      (R₂.read _).obj ⟨RootTuple.single (toInputAt h'), ⟨Y, T₂, h₂⟩, rfl⟩}
    (hφ : φ' ≍ (pullImaged (toFirstModule w)).map φ) : l.Fits h₁ h₂ hg' (r ∘ e) h' φ' := by
  intro e₁' e₂' k₁' k₂' hj'
  have e₁ : P₁.IsHomLift (PlainOperator.colours.map g) (l.toLeft a) :=
    hg ▸ (l.isStronglyCocartesian_toLeft a).toIsHomLift
  have e₂ : P₂.IsHomLift (PlainOperator.colours.map g) (l.toRight a) :=
    hg ▸ (l.isStronglyCocartesian_toRight a).toIsHomLift
  have k₁ := IsHomLift.codomain_eq P₁ (PlainOperator.colours.map g) (l.toLeft a)
  have k₂ := IsHomLift.codomain_eq P₂ (PlainOperator.colours.map g) (l.toRight a)
  have hj := (toActingColour (colourAction _ e) (i := (0 : Fin 1)) rfl).map_root
  have H' := H e₁ e₂ k₁ k₂ hj
  have hf := toFirstModule_toInputAt w h h'
  have hs : moduleOutputs (operationAt (PlainOperator.toHecke.map g' ≫ colourAction _ (r ∘ e))
    (modulePosition _)) := rfl
  let K : PlainOperator.{u + 1} := ⟨(heckeObject (l.card a)).points, m⟩
  let K' : PlainOperator.{u + 1} := ⟨(heckeObject (l.card a)).points, m'⟩
  let v : K ⟶ K' := relabelModule _ r
  have i₁ : P₁.IsHomLift (PlainOperator.colours.map v) (𝟙 (l.left a)) := IsHomLift.id k₁
  have i₂ : P₂.IsHomLift (PlainOperator.colours.map v) (𝟙 (l.right a)) := IsHomLift.id k₂
  let b₁ : (⟨K, l.left a, k₁⟩ : BaseChange PlainOperator.colours P₁) ⟶ ⟨K', l.left a, k₁'⟩ :=
    ⟨v, 𝟙 _, i₁⟩
  let b₂ : (⟨K, l.right a, k₂⟩ : BaseChange PlainOperator.colours P₂) ⟶ ⟨K', l.right a, k₂'⟩ :=
    ⟨v, 𝟙 _, i₂⟩
  have hv (x : Fin K.operator.positions) (hx : InfinityCat.positionMap HeckeActionOperad.toFinPtd
      (PlainOperator.toHecke.map v) x = some (Fin.castAdd _ (0 : Fin 1))) :
      x = Fin.castAdd _ (0 : Fin 1) := by
    obtain ⟨y, rfl, hy⟩ := (positionsMap_eq_castAdd _ x _).1 hx
    exact congrArg (Fin.castAdd _) (Option.some_injective _ hy)
  have hp : (𝟙 Y.operator ≫ PlainOperator.toHecke.map g ≫ 𝟙 _) ≫ PlainOperator.toHecke.map v =
      PlainOperator.toHecke.map g' ≫ 𝟙 _ :=
    (congrArg (· ≫ _) ((Category.id_comp _).trans (Category.comp_id _))).trans
      (hr.trans (Category.comp_id g').symm)
  have hp' : PlainOperator.toHecke.map v ≫ colourAction _ (r ∘ e) ≫ 𝟙 _ =
      (colourAction _ e ≫ 𝟙 _) ≫ relabelModule _ r :=
    (congrArg (_ ≫ ·) (Category.comp_id _)).trans ((ModuleFibre.colourAction_comp_relabelModule _ e
      r).symm.trans (congrArg (· ≫ _) (Category.comp_id _).symm))
  let f' : RootTuple.single (toFirstModule w ≫ toSecond rfl _ ≫ toInputAt hj) ⟶
      RootTuple.single (toSecond (rfl : PlainOperator.toHecke.map g' ≫ _ = _) _ ≫ toInputAt hj') :=
    RootTuple.singleHom (PlainOperator.toHecke.map v) hv hp hp'
  have hq : 𝟙 Y.operator ≫ PlainOperator.toHecke.map g =
      𝟙 Y.operator ≫ PlainOperator.toHecke.map g ≫ 𝟙 _ := congrArg (_ ≫ ·) (Category.comp_id _).symm
  have hq' : PlainOperator.toHecke.map g ≫ (colourAction _ e ≫ 𝟙 _) ≫ relabelModule _ r =
      PlainOperator.toHecke.map g' ≫ colourAction _ (r ∘ e) :=
    (congrArg (_ ≫ ·) (congrArg (· ≫ _) (Category.comp_id _))).trans
      ((Category.assoc _ _ _).symm.trans w)
  refine Comparison.Fits.comp (f' := f') (b₁ := b₁) (b₂ := b₂) (j₁ := isHomLift_toHecke b₁)
    (j₂ := isHomLift_toHecke b₂) ?_ ?_ ?_ ((l.comparison a).commutes v k₁ k₂ k₁' k₂' i₁ i₂)
      (H'.along_single (hρ := hs) (toFirstModule w) hf rfl (r := hq) (r' := hq') hφ)
  · exact RootTuple.hom_ext hr
  · exact BaseChange.Hom.ext hr (Category.comp_id _)
  · exact BaseChange.Hom.ext hr (Category.comp_id _)

/-- Maps that fit after a change of the labels do so before it. -/
theorem Fits.of_relabel (H₂ : R₂.IsRead)
    {g : Y ⟶ (⟨(heckeObject (l.card a)).points, m⟩ : PlainOperator.{u + 1})}
    (hg : PlainOperator.colours.map g = l.map a)
    {v : (⟨(heckeObject (l.card a)).points, m⟩ : PlainOperator.{u + 1}) ⟶
      ⟨(heckeObject (l.card a)).points, m'⟩} (hv : PlainOperator.colours.map v = 𝟙 _)
    {hg' : PlainOperator.colours.map (g ≫ v) = l.map a} {e : Fin (l.card a + 1) → Fin m'} {h}
    {φ : (R₁.read _).obj ⟨RootTuple.single (toInputAt h), ⟨Y, T₁, h₁⟩, rfl⟩ ⟶
      (R₂.read _).obj ⟨RootTuple.single (toInputAt h), ⟨Y, T₂, h₂⟩, rfl⟩}
    (H : l.Fits h₁ h₂ hg' e h φ)
    (e₁ : P₁.IsHomLift (PlainOperator.colours.map g) (l.toLeft a))
    (e₂ : P₂.IsHomLift (PlainOperator.colours.map g) (l.toRight a)) (k₁ k₂)
    (hj : InfinityCat.positionMap HeckeActionOperad.toFinPtd
      (PlainOperator.toHecke.map v ≫ colourAction _ e) (Fin.castAdd _ (0 : Fin 1)) =
        some (modulePosition _)) (p p') :
    ((l.comparison a).app k₁ k₂).Fits rfl
      (RootTuple.singleHom (u := toInputAt h) (w := toSecond (Category.assoc
          (PlainOperator.toHecke.map g) (PlainOperator.toHecke.map v) (colourAction _ e)).symm _ ≫
            toInputAt hj) (PlainOperator.toHecke.map g) (fun _ => l.eq_of_positionMap hg) p p')
      (isHomLift_toHecke (⟨g, l.toLeft a, e₁⟩ : (⟨Y, T₁, h₁⟩ : BaseChange _ P₁) ⟶
        ⟨⟨(heckeObject (l.card a)).points, m⟩, _, k₁⟩))
      (isHomLift_toHecke (⟨g, l.toRight a, e₂⟩ : (⟨Y, T₂, h₂⟩ : BaseChange _ P₂) ⟶
        ⟨⟨(heckeObject (l.card a)).points, m⟩, _, k₂⟩)) φ := by
  let K : PlainOperator.{u + 1} := ⟨(heckeObject (l.card a)).points, m⟩
  let K' : PlainOperator.{u + 1} := ⟨(heckeObject (l.card a)).points, m'⟩
  have e₁' : P₁.IsHomLift (PlainOperator.colours.map (g ≫ v)) (l.toLeft a) :=
    hg' ▸ (l.isStronglyCocartesian_toLeft a).toIsHomLift
  have e₂' : P₂.IsHomLift (PlainOperator.colours.map (g ≫ v)) (l.toRight a) :=
    hg' ▸ (l.isStronglyCocartesian_toRight a).toIsHomLift
  have k₁' := IsHomLift.codomain_eq P₁ (PlainOperator.colours.map (g ≫ v)) (l.toLeft a)
  have k₂' := IsHomLift.codomain_eq P₂ (PlainOperator.colours.map (g ≫ v)) (l.toRight a)
  have i₁ : P₁.IsHomLift (PlainOperator.colours.map v) (𝟙 (l.left a)) := hv ▸ IsHomLift.id k₁
  have i₂ : P₂.IsHomLift (PlainOperator.colours.map v) (𝟙 (l.right a)) := hv ▸ IsHomLift.id k₂
  let b₁ : (⟨K, l.left a, k₁⟩ : BaseChange PlainOperator.colours P₁) ⟶ ⟨K', l.left a, k₁'⟩ :=
    ⟨v, 𝟙 _, i₁⟩
  let b₂ : (⟨K, l.right a, k₂⟩ : BaseChange PlainOperator.colours P₂) ⟶ ⟨K', l.right a, k₂'⟩ :=
    ⟨v, 𝟙 _, i₂⟩
  have hj' := (toActingColour (colourAction _ e) (i := (0 : Fin 1)) rfl).map_root
  have hx (x : Fin K.operator.positions) (hx : InfinityCat.positionMap HeckeActionOperad.toFinPtd
      (PlainOperator.toHecke.map v) x = some (Fin.castAdd _ (0 : Fin 1))) :
      x = Fin.castAdd _ (0 : Fin 1) := by
    obtain ⟨y, rfl, -⟩ := (positionsMap_eq_castAdd _ x _).1 hx
    exact congrArg (Fin.castAdd _) (Subsingleton.elim (α := Fin 1) y 0)
  have hk : KeepsLetter (PlainOperator.colours.map v) (0 : Fin 1) := hv ▸
    ⟨fun _ => ⟨fun h => Option.some_injective _ h, fun h => congrArg some h⟩,
      fun _ => Function.bijective_id⟩
  let f' : RootTuple.single (toSecond (Category.assoc (PlainOperator.toHecke.map g)
        (PlainOperator.toHecke.map v) (colourAction _ e)).symm _ ≫ toInputAt hj) ⟶
      RootTuple.single (toSecond (rfl : PlainOperator.toHecke.map (g ≫ v) ≫ _ = _) _ ≫
        toInputAt hj') :=
    RootTuple.singleHom (PlainOperator.toHecke.map v) hx
      ((congrArg (· ≫ _) (Category.comp_id _)).trans (Category.comp_id _).symm)
      (Category.assoc _ _ _).symm
  refine Comparison.Fits.of_comp (f' := f') (b₁ := b₁) (b₂ := b₂) (j₁ := isHomLift_toHecke b₁)
    (j₂ := isHomLift_toHecke b₂) ?_ ?_ ?_ ((l.comparison a).commutes v k₁ k₂ k₁' k₂' i₁ i₂)
      (fun r r' => ?_) (H e₁' e₂' k₁' k₂' hj')
  · exact RootTuple.hom_ext rfl
  · exact BaseChange.Hom.ext rfl (Category.comp_id _)
  · exact BaseChange.Hom.ext rfl (Category.comp_id _)
  · exact @IsIso.mono_of_iso _ _ _ _ _ (H₂.isIso_read rfl b₂
      (Functor.IsStronglyCocartesian.of_isIso _ _ _) hk.isKeptColour _ _ f' (isHomLift_toHecke b₂))

/-- Maps that fit after the other colours are forgotten do so in longer operations. -/
theorem IsLast.comp {K K' : PlainOperator.{u + 1}} {b : Y ⟶ K} {c : K ⟶ K'} {b' : Y ⟶ K'}
    (w' : PlainOperator.toHecke.map b ≫ PlainOperator.toHecke.map c = PlainOperator.toHecke.map b')
    (r : Fin K.size → Fin K'.size)
    (hc : PlainOperator.toHecke.map c ≫ PlainOperator.toHecke.map K'.toModule =
      PlainOperator.toHecke.map K.toModule ≫ relabelModule _ r)
    {hb : InfinityCat.positionMap HeckeActionOperad.toFinPtd (PlainOperator.toHecke.map b)
      (Fin.castAdd _ a) = some (modulePosition _)}
    {hb' : InfinityCat.positionMap HeckeActionOperad.toFinPtd (PlainOperator.toHecke.map b')
      (Fin.castAdd _ a) = some (modulePosition _)}
    {n : (R₁.read _).obj ⟨RootTuple.single (toInputAt hb), ⟨Y, T₁, h₁⟩, rfl⟩ ⟶
      (R₂.read _).obj ⟨RootTuple.single (toInputAt hb), ⟨Y, T₂, h₂⟩, rfl⟩}
    {n' : (R₁.read _).obj ⟨RootTuple.single (toInputAt hb'), ⟨Y, T₁, h₁⟩, rfl⟩ ⟶
      (R₂.read _).obj ⟨RootTuple.single (toInputAt hb'), ⟨Y, T₂, h₂⟩, rfl⟩}
    (H : l.IsLast h₁ h₂ a hb n) (hn : n' ≍ (pullImaged (toFirstModule w')).map n) :
    l.IsLast h₁ h₂ a hb' n' := by
  obtain ⟨g, hg, e, w, h, φ, hφ, H⟩ := H
  let v : (⟨(heckeObject (l.card a)).points, K.size⟩ : PlainOperator.{u + 1}) ⟶
    ⟨(heckeObject (l.card a)).points, K'.size⟩ := relabelModule _ r
  have hv : (PlainOperator.toHecke.map g ≫ colourAction _ e) ≫ relabelModule _ r =
      PlainOperator.toHecke.map (g ≫ v) ≫ colourAction _ (r ∘ e) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (ModuleFibre.colourAction_comp_relabelModule _ e
      r)).trans (Category.assoc _ _ _).symm)
  have w₂ : PlainOperator.toHecke.map b' ≫ PlainOperator.toHecke.map K'.toModule =
      PlainOperator.toHecke.map (g ≫ v) ≫ colourAction _ (r ∘ e) :=
    (congrArg (· ≫ _) w'.symm).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hc).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) w).trans hv))))
  have h' := positionMap_eq_module w₂ hb'
  have hf := toFirstModule_toInputAt w₂ hb' h'
  obtain ⟨φ', hφ', -⟩ := exists_heq_pullImaged (toFirstModule w₂)
    (R₁.read_comp_single (y₁ := ⟨Y, T₁, h₁⟩) rfl hf)
    (R₂.read_comp_single (y₁ := ⟨Y, T₂, h₂⟩) rfl hf)
    (IsHomLift.map (imagedIndex hlift hfac _) n')
  refine ⟨g ≫ v, (PlainOperator.colours.map_comp g v).trans ((Category.comp_id _).trans hg), r ∘ e,
    w₂, h', φ', hφ', H.relabel r rfl hv ?_⟩
  have s₁ := toFirstModule_toInputAt w' hb hb'
  have s₂ := toFirstModule_toInputAt w hb h
  have hu : toFirstModule w₂ ≫ toFirstModule w' = toFirstModule hv ≫ toFirstModule w :=
    Operation.Hom.ext rfl hc
  exact hφ'.trans ((heq_pullImaged_comp (toFirstModule w₂) (toFirstModule w')
    (R₁.read_comp_single (y₁ := ⟨Y, T₁, h₁⟩) rfl s₁)
    (R₂.read_comp_single (y₁ := ⟨Y, T₂, h₂⟩) rfl s₁) hn).trans
      ((congr_arg_heq (fun u => (pullImaged u).map n) hu).trans (heq_pullImaged_comp
        (toFirstModule hv) (toFirstModule w) (R₁.read_comp_single (y₁ := ⟨Y, T₁, h₁⟩) rfl s₂)
          (R₂.read_comp_single (y₁ := ⟨Y, T₂, h₂⟩) rfl s₂) hφ).symm))

end SatakeTheory.MainEquivalence.ComparedLetters

end
