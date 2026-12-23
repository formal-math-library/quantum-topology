import Canon.Lemmas.MainEquivalence.Families.Proofs.DeterminedComparisons
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.RelabelledComparisons

/-!
# A comparison of tuples of colours

Let the colours of two tuples be compared.  An operation out of them is cut after one of the colours
that act.  There the comparison of this colour gives a map of readings, and the inverse images of
these maps form a comparison of the tuples.

## Main definitions

* `SatakeTheory.MainEquivalence.ComparedLetters.IsExtended`: a map of readings given by the comparison
  of a colour.

## Main results

* `SatakeTheory.MainEquivalence.ComparedLetters.existsUnique_isExtended`: there is one such map.
* `SatakeTheory.MainEquivalence.ComparedLetters.exists_isExtended`: they form a comparison.
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad
open CategoryTheory.Functor (BaseChange)
open LanglandsStatement.ModuleOperation (modulePosition positionsMap_modulePosition)
open LanglandsTheory (IsNodeBijective)
open SatakeTheory.ModuleFibre (colourAction relabelModule)

noncomputable section

namespace SatakeTheory.MainEquivalence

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

/-- Colours that act go to the module. -/
theorem positionMap_actingOn {Z : HeckeActionOperad.{u + 1}} {τ : Y.operator ⟶ Z}
    {S : Set (Fin Y.points.index.card)} {a : Fin Y.points.index.card} (ha : a ∈ S)
    (hi : (τ.act a).isSome) : InfinityCat.positionMap HeckeActionOperad.toFinPtd
      (PlainOperator.toHecke.map (actingOn τ S (eraseColours S) fun _ => index_eraseColours S))
        (Fin.castAdd _ a) = some (modulePosition _) := by
  refine (toActingColour (PlainOperator.toHecke.map (actingOn τ S (eraseColours S) fun _ =>
    index_eraseColours S)) (i := a) ?_).map_root
  exact (congrArg Option.isSome (act_actingOn_of_mem τ _ (fun _ => index_eraseColours S) ha)).trans
    hi

namespace ComparedLetters

section

variable (l : ComparedLetters R₁ R₂ Y.points T₁ T₂) (h₁ : P₁.obj T₁ = Y.points)
  (h₂ : P₂.obj T₂ = Y.points)

/-- A map of readings of a tuple at an operation comes from the part up to the colour at the
position, where it fits to the comparison of this colour. -/
def IsExtended {Z : HeckeActionOperad.{u + 1}} {τ : Y.operator ⟶ Z} {i : Fin Y.operator.positions}
    {s : Fin Z.positions} (h : InfinityCat.positionMap HeckeActionOperad.toFinPtd τ i = some s)
    (φ : (R₁.read _).obj ⟨RootTuple.single (toInputAt h), ⟨Y, T₁, h₁⟩, rfl⟩ ⟶
      (R₂.read _).obj ⟨RootTuple.single (toInputAt h), ⟨Y, T₂, h₂⟩, rfl⟩) : Prop :=
  ∀ a, i = Fin.castAdd _ a → ∃ (S : Set (Fin Y.points.index.card)) (_ : IsUpTo τ S a)
    (hS : ∀ x ∈ S, (τ.act x).isSome)
    (fac : PlainOperator.toHecke.map (actingOn τ S (eraseColours S) fun _ => index_eraseColours S) ≫
      laterHom τ S hS = τ)
    (hc : InfinityCat.positionMap HeckeActionOperad.toFinPtd (laterHom τ S hS) (modulePosition _) =
      some s)
    (hb : InfinityCat.positionMap HeckeActionOperad.toFinPtd
      (PlainOperator.toHecke.map (actingOn τ S (eraseColours S) fun _ => index_eraseColours S))
        (Fin.castAdd _ a) = some (modulePosition _))
    (n : (R₁.read _).obj ⟨RootTuple.single (toInputAt hb), ⟨Y, T₁, h₁⟩, rfl⟩ ⟶
      (R₂.read _).obj ⟨RootTuple.single (toInputAt hb), ⟨Y, T₂, h₂⟩, rfl⟩),
    (imagedIndex hlift hfac _).IsHomLift
      (𝟙 ((RootTuple.part _).obj (RootTuple.single (toInputAt hb)))) n ∧
        φ ≍ (pullImaged (toFirst fac hc)).map n ∧ l.IsLast h₁ h₂ a hb n

/-- **There is one such map** at each position. -/
theorem existsUnique_isExtended [CharZero k] (hE : ∀ {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ),
      IsNodeBijective o → (pullImaged (hlift := hlift) (hfac := hfac)
        (ModuleOperation.toOperation.map o)).IsEquivalence) (H₂ : R₂.IsRead)
    {Z : HeckeActionOperad.{u + 1}} {τ : Y.operator ⟶ Z} {i : Fin Y.operator.positions}
    {s : Fin Z.positions} (h : InfinityCat.positionMap HeckeActionOperad.toFinPtd τ i = some s)
    (hs : moduleOutputs (operationAt τ s)) :
    ∃! φ, (imagedIndex hlift hfac _).IsHomLift
      (𝟙 ((RootTuple.part _).obj (RootTuple.single (toInputAt h)))) φ ∧
        l.IsExtended h₁ h₂ h φ := by
  obtain rfl : s = modulePosition Z := hs
  induction i using Fin.addCases with
  | right i =>
    obtain rfl : i = Fin.last _ := Subsingleton.elim (α := Fin 1) _ _
    have e := Functor.congr_obj (R₁.read_index _)
      ⟨RootTuple.single (toInputAt h), (⟨Y, T₁, h₁⟩ : BaseChange PlainOperator.colours P₁), rfl⟩
    obtain ⟨φ, hφ, -⟩ := H₂.existsUnique_module (A := ⟨Y, T₂, h₂⟩) rfl (toInputAt h) (eqToHom e)
    have hφ' : (imagedIndex hlift hfac _).IsHomLift
        (𝟙 ((RootTuple.part _).obj (RootTuple.single (toInputAt h)))) φ :=
      (IsHomLift.lift_eqToHom_comp_iff _ _ _ e).1 ((Category.comp_id (eqToHom e)).symm ▸ hφ)
    exact ⟨φ, ⟨hφ', fun a ha => (Nat.not_lt.2 ((Nat.le_add_right _ _).trans_eq
      (congrArg Fin.val ha)) a.isLt).elim⟩, fun φ' h' => H₂.hom_ext rfl (𝟙 _) h'.1 hφ'⟩
  | left a =>
    let S : Set (Fin Y.points.index.card) := {x | IsActingHecke τ.act x ∧ (x = a ∨ τ.before x a)}
    have hS : IsUpTo τ S a := fun _ => Iff.rfl
    have hS' : ∀ x ∈ S, (τ.act x).isSome := fun x hx => hx.1.1
    have hi : (τ.act a).isSome := isSome_act_of_positionsMap τ a h
    have ha : a ∈ S := ⟨⟨hi, l.isHecke a⟩, Or.inl rfl⟩
    obtain ⟨e, he⟩ := hS.exists_comp_colourAction hi (l.keepsLetter a) fun x hx =>
      (l.keepsLetter a).index_eq_none hx.2
    have hb := positionMap_actingOn ha hi
    obtain ⟨n, ⟨hn, hl⟩, u⟩ := l.existsUnique_isLast h₁ h₂ hE H₂ hb rfl e he
    have fac := actingOn_laterHom τ S hS' fun x hx y hy hy' => hS.before hx hy hy'
    have hf := toFirstModule_toInputAt fac hb h
    obtain ⟨φ, hφ, hφ'⟩ := exists_heq_pullImaged (toFirstModule fac)
      (R₁.read_comp_single (y₁ := ⟨Y, T₁, h₁⟩) rfl hf)
      (R₂.read_comp_single (y₁ := ⟨Y, T₂, h₂⟩) rfl hf) hn
    refine ⟨φ, ⟨hφ', fun a' ha' => ?_⟩, fun φ' ⟨h', H'⟩ => ?_⟩
    · obtain rfl := Fin.castAdd_injective _ _ ha'
      exact ⟨S, hS, hS', fac, _, hb, n, hn, hφ, hl⟩
    · obtain ⟨S', hS'', hS', fac', hc', hb', n', hn', hφ'', hl'⟩ := H' a rfl
      obtain rfl : S = S' := Set.ext fun x => (hS x).trans (hS'' x).symm
      obtain rfl := u n' ⟨hn', hl'⟩
      exact eq_of_heq (hφ''.trans hφ.symm)

end

variable {l : ComparedLetters R₁ R₂ Y.points T₁ T₂} {h₁ : P₁.obj T₁ = Y.points}
  {h₂ : P₂.obj T₂ = Y.points}

/-- Inverse images keep such maps. -/
theorem IsExtended.comp {Z Z' : HeckeActionOperad.{u + 1}} {τ : Y.operator ⟶ Z} {β : Z ⟶ Z'}
    {i : Fin Y.operator.positions} {s : Fin Z.positions} {s' : Fin Z'.positions}
    {h : InfinityCat.positionMap HeckeActionOperad.toFinPtd τ i = some s}
    (h' : InfinityCat.positionMap HeckeActionOperad.toFinPtd β s = some s')
    {h'' : InfinityCat.positionMap HeckeActionOperad.toFinPtd (τ ≫ β) i = some s'}
    (hs : moduleOutputs (operationAt τ s)) (hs' : moduleOutputs (operationAt (τ ≫ β) s'))
    {φ : (R₁.read _).obj ⟨RootTuple.single (toInputAt h), ⟨Y, T₁, h₁⟩, rfl⟩ ⟶
      (R₂.read _).obj ⟨RootTuple.single (toInputAt h), ⟨Y, T₂, h₂⟩, rfl⟩}
    {φ' : (R₁.read _).obj ⟨RootTuple.single (toInputAt h''), ⟨Y, T₁, h₁⟩, rfl⟩ ⟶
      (R₂.read _).obj ⟨RootTuple.single (toInputAt h''), ⟨Y, T₂, h₂⟩, rfl⟩}
    (H : l.IsExtended h₁ h₂ h φ) (hφ : φ' ≍ (pullImaged (toFirst rfl h')).map φ) :
    l.IsExtended h₁ h₂ h'' φ' := by
  rintro a rfl
  obtain rfl : s = modulePosition Z := hs
  obtain rfl : s' = modulePosition Z' := hs'
  obtain ⟨S, hS, hS', fac, hc, hb, n, hn, hφ₀, hl⟩ := H a rfl
  have haS : a ∈ S := (hS a).2 ⟨⟨isSome_act_of_positionsMap τ a h, l.isHecke a⟩, Or.inl rfl⟩
  have hS₁ : IsUpTo (τ ≫ β) S a := hS.comp (isSome_act_of_positionsMap τ a h) β
  have hS₁' : ∀ x ∈ S, ((τ ≫ β).act x).isSome := fun x hx => ((hS₁ x).1 hx).1.1
  have fac' := actingOn_laterHom (τ ≫ β) S hS₁' fun x hx y hy hy' => hS₁.before hx hy hy'
  have hb' := positionMap_actingOn haS (hS₁' a haS)
  let c : (⟨laterColours S, Z.size⟩ : PlainOperator.{u + 1}) ⟶ ⟨laterColours S, Z'.size⟩ :=
    relabelModule (laterColours S) β.label
  have w : PlainOperator.toHecke.map (actingOn τ S (eraseColours S) fun _ =>
      index_eraseColours S) ≫ PlainOperator.toHecke.map c = PlainOperator.toHecke.map
        (actingOn (τ ≫ β) S (eraseColours S) fun _ => index_eraseColours S) :=
    (actingOn_hom τ S (eraseColours S) (fun _ => index_eraseColours S) hS' β).symm
  have hf := toFirstModule_toInputAt w hb hb'
  obtain ⟨n', hn', hn''⟩ := exists_heq_pullImaged (toFirstModule w)
    (R₁.read_comp_single (y₁ := ⟨Y, T₁, h₁⟩) rfl hf)
    (R₂.read_comp_single (y₁ := ⟨Y, T₂, h₂⟩) rfl hf) hn
  refine ⟨S, hS₁, hS₁', fac', positionsMap_modulePosition _, hb', n', hn'', ?_, hl.comp w β.label
    (ModuleFibre.ofPoints_comp_forgetColours (𝟙 (laterColours S)) β.label) hn'⟩
  have hu : toFirst rfl h' ≫ toFirst fac hc = toFirstModule fac' ≫ toFirstModule w :=
    Operation.Hom.ext rfl (laterHom_comp τ S hS' β hS₁')
  have hf' := toFirstModule_toInputAt fac hb h
  exact hφ.trans ((heq_pullImaged_comp (toFirst rfl h') (toFirst fac hc)
    (R₁.read_comp_single (y₁ := ⟨Y, T₁, h₁⟩) rfl hf')
    (R₂.read_comp_single (y₁ := ⟨Y, T₂, h₂⟩) rfl hf') hφ₀).trans
      ((congr_arg_heq (fun u => (pullImaged u).map n) hu).trans
        (heq_pullImaged_comp (toFirstModule fac') (toFirstModule w)
          (R₁.read_comp_single (y₁ := ⟨Y, T₁, h₁⟩) rfl hf)
          (R₂.read_comp_single (y₁ := ⟨Y, T₂, h₂⟩) rfl hf) hn').symm))

/-- Where a colour acts last such maps fit to its comparison. -/
theorem IsExtended.fits {a : Fin Y.points.index.card} {m : ℕ}
    {g : Y ⟶ (⟨(heckeObject (l.card a)).points, m⟩ : PlainOperator.{u + 1})}
    (hg : PlainOperator.colours.map g = l.map a) {e : Fin (l.card a + 1) → Fin m}
    {h : InfinityCat.positionMap HeckeActionOperad.toFinPtd
      (PlainOperator.toHecke.map g ≫ colourAction _ e) (Fin.castAdd _ a) = some (modulePosition _)}
    {φ : (R₁.read _).obj ⟨RootTuple.single (toInputAt h), ⟨Y, T₁, h₁⟩, rfl⟩ ⟶
      (R₂.read _).obj ⟨RootTuple.single (toInputAt h), ⟨Y, T₂, h₂⟩, rfl⟩}
    (H : l.IsExtended h₁ h₂ h φ) : l.Fits h₁ h₂ hg e h φ := by
  have hk : KeepsLetter (PlainOperator.colours.map g) a := hg ▸ l.keepsLetter a
  obtain ⟨S, hS, hS', fac, hc, hb, n, -, hφ, g', hg', e', w, h', n', hn', H⟩ := H a rfl
  have hm := hS.laterHom_eq_toModule l.isHecke hk hS'
  have hw : PlainOperator.toHecke.map g ≫ colourAction _ e =
      PlainOperator.toHecke.map g' ≫ colourAction _ e' :=
    fac.symm.trans ((congrArg (_ ≫ ·) hm).trans w)
  obtain ⟨rfl, rfl⟩ := hk.eq_of_comp_colourAction l.isHecke (hg'.trans hg.symm) hw
  have hu : toFirst fac hc = toFirstModule w := Operation.Hom.ext rfl hm
  obtain rfl : φ = n' := eq_of_heq (hφ.trans ((congr_arg_heq (fun u => (pullImaged u).map n)
    hu).trans hn'.symm))
  exact H

variable (l h₁ h₂)

/-- **These maps form a comparison** of the tuples. -/
theorem exists_isExtended [CharZero k] (hE : ∀ {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ),
      IsNodeBijective o → (pullImaged (hlift := hlift) (hfac := hfac)
        (ModuleOperation.toOperation.map o)).IsEquivalence) (H₁ : R₁.IsRead) (H₂ : R₂.IsRead) :
    ∃ d : Comparison R₁ R₂ moduleOutputs ⟨Y, T₁, h₁⟩ ⟨Y, T₂, h₂⟩,
      ∀ {S : HeckeActionOperad.{u + 1}} {τ : Y.operator ⟶ S} {i : Fin Y.operator.positions}
        {s : Fin S.positions}
        (h : InfinityCat.positionMap HeckeActionOperad.toFinPtd τ i = some s)
        (hs : moduleOutputs (operationAt τ s)),
        l.IsExtended h₁ h₂ h (d.app hs (RootTuple.single (toInputAt h)) rfl rfl) := by
  have he {S : HeckeActionOperad.{u + 1}} {τ : Y.operator ⟶ S} {i : Fin Y.operator.positions}
      {s : Fin S.positions} (h : InfinityCat.positionMap HeckeActionOperad.toFinPtd τ i = some s)
      (hs : moduleOutputs (operationAt τ s)) := l.existsUnique_isExtended h₁ h₂ hE H₂ h hs
  exact Comparison.exists_of_start (R₁ := R₁) (R₂ := R₂) (t := Y.operator) (Z := moduleOutputs)
    (x₁ := ⟨Y, T₁, h₁⟩) (x₂ := ⟨Y, T₂, h₂⟩) (fun _ _ _ h => h) H₁.keepsSelections
    H₂.keepsSelections (h₁ := rfl) (h₂ := rfl) (fun h φ => l.IsExtended h₁ h₂ h φ) he
    fun _ h' _ hs hs' _ _ H hφ => H.comp h' hs hs' hφ

end ComparedLetters

end SatakeTheory.MainEquivalence

end
