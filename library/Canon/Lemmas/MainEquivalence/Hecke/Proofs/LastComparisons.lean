import Canon.Lemmas.MainEquivalence.Families.Proofs.FittingMaps
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LastColours
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.RestrictedComparisons

/-!
# Comparisons at the last colour that acts

Let the colours of two tuples be compared.  Where one of these colours acts last, the comparison of
this colour gives one map of the readings of the tuples.  It does not depend on how the labels of
the module are named, and it is known after all other colours are forgotten.

## Main definitions

* `SatakeTheory.MainEquivalence.ComparedLetters.Fits`: a map that fits to the comparison of a colour
  which acts last.
* `SatakeTheory.MainEquivalence.ComparedLetters.IsLast`: a map that does so after the other colours
  are forgotten.

## Main results

* `SatakeTheory.MainEquivalence.ComparedLetters.existsUnique_isLast`: there is one such map.
* `SatakeTheory.MainEquivalence.ComparedLetters.IsLast.comp`: inverse images keep such maps.
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad
open CategoryTheory.Functor (BaseChange)
open LanglandsStatement.ModuleOperation (modulePosition positionsMap_modulePosition)
open LanglandsTheory (IsNodeBijective)
open SatakeTheory.ModuleFibre (mapOperation colourAction relabelModule)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Modules

variable {A B C : HeckeActionOperad.{u + 1}} {f : A ⟶ B} {f' : B ⟶ C} {f'' : A ⟶ C}
  (w : f ≫ f' = f'')

/-- The first part of an operation at the module. -/
abbrev toFirstModule :
    operationAt (π := HeckeActionOperad.toFinPtd.{u + 1}) f'' (modulePosition C) ⟶
      operationAt (π := HeckeActionOperad.toFinPtd.{u + 1}) f (modulePosition B) :=
  toFirst w (positionsMap_modulePosition f')

variable {i : Fin A.positions}
  (h : InfinityCat.positionMap HeckeActionOperad.toFinPtd.{u + 1} f i = some (modulePosition B))

include w h in
/-- What goes to the module does so in longer operations. -/
theorem positionMap_eq_module :
    InfinityCat.positionMap HeckeActionOperad.toFinPtd.{u + 1} f'' i = some (modulePosition C) :=
  w ▸ (positionMap_comp HeckeActionOperad.toFinPtd.{u + 1} f f' i).trans
    ((congrArg (Option.bind · _) h).trans (positionsMap_modulePosition f'))

/-- The inputs of the first part are inputs of the operation. -/
theorem toFirstModule_toInputAt (h') : toFirstModule w ≫ toInputAt h = toInputAt h' :=
  toFirst_toInputAt w h (positionsMap_modulePosition f') h'

end Modules

variable {k : Type u} [Field k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳₁ 𝒳₂ : Type*} [Category* 𝒳₁] [Category* 𝒳₂]
  {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}} {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}}
  {R₁ : ColourReadings hlift hfac P₁} {R₂ : ColourReadings hlift hfac P₂}
  {T₁ : 𝒳₁} {T₂ : 𝒳₂} {Y : PlainOperator.{u + 1}}

namespace ComparedLetters

section

variable (l : ComparedLetters R₁ R₂ Y.points T₁ T₂) (h₁ : P₁.obj T₁ = Y.points)
  (h₂ : P₂.obj T₂ = Y.points) {a : Fin Y.points.index.card} {m : ℕ}
  {g : Y ⟶ (⟨(heckeObject (l.card a)).points, m⟩ : PlainOperator.{u + 1})}
  (hg : PlainOperator.colours.map g = l.map a) (e : Fin (l.card a + 1) → Fin m)

include l in
/-- All colours of the tuple are of Hecke kind. -/
theorem isHecke (x : Fin Y.points.index.card) : (Y.points.colour x).isHecke = true :=
  (l.keepsLetter x).isHecke

include hg in
/-- Only one colour is kept. -/
theorem eq_of_positionMap {x : Fin Y.operator.positions}
    (hx : InfinityCat.positionMap HeckeActionOperad.toFinPtd (PlainOperator.toHecke.map g) x =
      some (Fin.castAdd _ (0 : Fin 1))) : x = Fin.castAdd _ a := by
  obtain ⟨y, rfl, hy⟩ := (positionsMap_eq_castAdd _ x _).1 hx
  exact congrArg (Fin.castAdd _) (((l.keepsLetter a).index_eq_some y).1 (hg ▸ hy))

/-- A map of readings at a colour that acts last fits to the comparison of this colour. -/
def Fits (h : InfinityCat.positionMap HeckeActionOperad.toFinPtd
      (PlainOperator.toHecke.map g ≫ colourAction _ e) (Fin.castAdd _ a) = some (modulePosition _))
    (φ : (R₁.read _).obj ⟨RootTuple.single (toInputAt h), ⟨Y, T₁, h₁⟩, rfl⟩ ⟶
      (R₂.read _).obj ⟨RootTuple.single (toInputAt h), ⟨Y, T₂, h₂⟩, rfl⟩) : Prop :=
  ∀ (e₁ : P₁.IsHomLift (PlainOperator.colours.map g) (l.toLeft a))
    (e₂ : P₂.IsHomLift (PlainOperator.colours.map g) (l.toRight a)) (k₁ k₂)
    (hj : InfinityCat.positionMap HeckeActionOperad.toFinPtd (colourAction _ e)
      (Fin.castAdd _ (0 : Fin 1)) = some (modulePosition _)),
    ((l.comparison a).app k₁ k₂).Fits rfl
      (RootTuple.singleHom (u := toInputAt h) (w := toSecond rfl _ ≫ toInputAt hj)
        (PlainOperator.toHecke.map g) (fun _ => l.eq_of_positionMap hg)
        ((Category.id_comp _).trans (Category.comp_id _).symm)
        (congrArg (_ ≫ ·) (Category.comp_id _)))
      (isHomLift_toHecke (⟨g, l.toLeft a, e₁⟩ : (⟨Y, T₁, h₁⟩ : BaseChange _ P₁) ⟶
        ⟨⟨(heckeObject (l.card a)).points, m⟩, _, k₁⟩))
      (isHomLift_toHecke (⟨g, l.toRight a, e₂⟩ : (⟨Y, T₂, h₂⟩ : BaseChange _ P₂) ⟶
        ⟨⟨(heckeObject (l.card a)).points, m⟩, _, k₂⟩)) φ

/-- A map of readings at a colour fits to the comparison of this colour after all other colours are
forgotten. -/
def IsLast (a : Fin Y.points.index.card) {K : PlainOperator.{u + 1}} {b : Y ⟶ K}
    (hb : InfinityCat.positionMap HeckeActionOperad.toFinPtd (PlainOperator.toHecke.map b)
      (Fin.castAdd _ a) = some (modulePosition _))
    (n : (R₁.read _).obj ⟨RootTuple.single (toInputAt hb), ⟨Y, T₁, h₁⟩, rfl⟩ ⟶
      (R₂.read _).obj ⟨RootTuple.single (toInputAt hb), ⟨Y, T₂, h₂⟩, rfl⟩) : Prop :=
  ∃ (g : Y ⟶ (⟨(heckeObject (l.card a)).points, K.size⟩ : PlainOperator.{u + 1}))
    (hg : PlainOperator.colours.map g = l.map a) (e : Fin (l.card a + 1) → Fin K.size)
    (w : PlainOperator.toHecke.map b ≫ PlainOperator.toHecke.map K.toModule =
      PlainOperator.toHecke.map g ≫ colourAction _ e) (h : _)
    (n' : (R₁.read _).obj ⟨RootTuple.single (toInputAt h), ⟨Y, T₁, h₁⟩, rfl⟩ ⟶
      (R₂.read _).obj ⟨RootTuple.single (toInputAt h), ⟨Y, T₂, h₂⟩, rfl⟩),
    n' ≍ (pullImaged (toFirstModule w)).map n ∧ l.Fits h₁ h₂ hg e h n'

/-- **There is one map that fits after the other colours are forgotten.** -/
theorem existsUnique_isLast [CharZero k] (hE : ∀ {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ),
      IsNodeBijective o → (pullImaged (hlift := hlift) (hfac := hfac)
        (ModuleOperation.toOperation.map o)).IsEquivalence) (H₂ : R₂.IsRead)
    {K : PlainOperator.{u + 1}} {b : Y ⟶ K}
    (hb : InfinityCat.positionMap HeckeActionOperad.toFinPtd (PlainOperator.toHecke.map b)
      (Fin.castAdd _ a) = some (modulePosition _))
    {g : Y ⟶ (⟨(heckeObject (l.card a)).points, K.size⟩ : PlainOperator.{u + 1})}
    (hg : PlainOperator.colours.map g = l.map a) (e : Fin (l.card a + 1) → Fin K.size)
    (w : PlainOperator.toHecke.map b ≫ PlainOperator.toHecke.map K.toModule =
      PlainOperator.toHecke.map g ≫ colourAction _ e) :
    ∃! n, (imagedIndex hlift hfac _).IsHomLift
      (𝟙 ((RootTuple.part _).obj (RootTuple.single (toInputAt hb)))) n ∧
        l.IsLast h₁ h₂ a hb n := by
  have h := positionMap_eq_module w hb
  let o : mapOperation (PlainOperator.toHecke.map g ≫ colourAction _ e) ⟶
    mapOperation (PlainOperator.toHecke.map b) := toFirstModule w
  have ho := hE o (isNodeBijective_of_pre_eq o rfl (fun _ => rfl) Function.bijective_id)
  have e₁ : P₁.IsHomLift (PlainOperator.colours.map g) (l.toLeft a) :=
    hg ▸ (l.isStronglyCocartesian_toLeft a).toIsHomLift
  have e₂ : P₂.IsHomLift (PlainOperator.colours.map g) (l.toRight a) :=
    hg ▸ (l.isStronglyCocartesian_toRight a).toIsHomLift
  have k₁ := IsHomLift.codomain_eq P₁ (PlainOperator.colours.map g) (l.toLeft a)
  have k₂ := IsHomLift.codomain_eq P₂ (PlainOperator.colours.map g) (l.toRight a)
  have hj := (toActingColour (colourAction _ e) (i := (0 : Fin 1)) rfl).map_root
  have hk : KeepsLetter (PlainOperator.colours.map g) a := hg ▸ l.keepsLetter a
  let f : RootTuple.single (toInputAt h) ⟶ RootTuple.single (toSecond rfl _ ≫ toInputAt hj) :=
    RootTuple.singleHom (PlainOperator.toHecke.map g) (fun _ => l.eq_of_positionMap hg)
      ((Category.id_comp _).trans (Category.comp_id _).symm) (congrArg (_ ≫ ·) (Category.comp_id _))
  let a₁ : (⟨Y, T₁, h₁⟩ : BaseChange PlainOperator.colours P₁) ⟶
    ⟨⟨(heckeObject (l.card a)).points, K.size⟩, _, k₁⟩ := ⟨g, l.toLeft a, e₁⟩
  let a₂ : (⟨Y, T₂, h₂⟩ : BaseChange PlainOperator.colours P₂) ⟶
    ⟨⟨(heckeObject (l.card a)).points, K.size⟩, _, k₂⟩ := ⟨g, l.toRight a, e₂⟩
  have hfit := Comparison.existsUnique_fits ((l.comparison a).app k₁ k₂) rfl (f := f)
    (isHomLift_toHecke a₁) (isHomLift_toHecke a₂) rfl rfl fun r r' =>
      H₂.isIso_read rfl a₂ (hg ▸ l.isStronglyCocartesian_toRight a) hk.isKeptColour _ _ f _
  obtain ⟨n', ⟨hn', fn'⟩, un'⟩ := hfit
  have hf := toFirstModule_toInputAt w hb h
  have r₁ := R₁.read_comp_single (y₁ := ⟨Y, T₁, h₁⟩) rfl hf
  have r₂ := R₂.read_comp_single (y₁ := ⟨Y, T₂, h₂⟩) rfl hf
  obtain ⟨n, hn, hl⟩ := exists_pullImaged_heq (toFirstModule w) ho.full r₁ r₂ hn'
  refine ⟨n, ⟨hl, g, hg, e, w, h, n', hn, fun _ _ _ _ _ => fn'⟩, fun n₀ ⟨hl₀, h₀⟩ => ?_⟩
  obtain ⟨g₀, hg₀, e₀, w₀, h', n₀', hn₀, fn₀⟩ := h₀
  obtain ⟨rfl, rfl⟩ := hk.eq_of_comp_colourAction l.isHecke (hg₀.trans hg.symm) (w.symm.trans w₀)
  have hn₀' := un' n₀' ⟨isHomLift_of_heq (toFirstModule w) r₁ r₂ hn₀ hl₀, fn₀ e₁ e₂ k₁ k₂ hj⟩
  exact ho.faithful.map_injective (eq_of_heq (hn₀.symm.trans ((heq_of_eq hn₀').trans hn)))

end

end ComparedLetters

end SatakeTheory.MainEquivalence

end
