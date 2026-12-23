import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LabelledComparisons

/-!
# Comparisons of colours are maps of their sheaves

A colour that acts on the module acts first.  So comparisons of two colours are given by the maps of
their sheaves on the chains with one modification.

## Main results

* `SatakeTheory.MainEquivalence.ColourComparison.existsUnique_app_letter`: comparisons beside no
  labels.
* `SatakeTheory.MainEquivalence.ColourComparison.existsUnique_of_letter`
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad
open LanglandsStatement.ModuleOperation (modulePosition positionsMap_modulePosition)
open LanglandsTheory (IsNodeBijective)
open SatakeTheory.ModuleFibre (mapOperation relabelModule)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Operations

variable {n : ℕ} {S : HeckeActionOperad.{u}} {τ : heckeObject n ⟶ S}

/-- What follows the action of a colour is determined by the composite. -/
theorem eq_of_heckeMap_comp_eq {g g' : moduleObject (n + 1) ⟶ S}
    (h : heckeMap n ≫ g = heckeMap n ≫ g') : g = g' := by
  have e := congrFun (congrArg Hom.act h) (0 : Fin 1)
  have hl : g.label = g'.label := Option.some_injective _ ((compAct_of_none (heckeMap n) g
    (a := (0 : Fin 1)) rfl).symm.trans (e.trans (compAct_of_none (heckeMap n) g' rfl)))
  exact Hom.ext_of (FactorisationOperad.Hom.ext_of (funext fun a => Fin.elim0 a)
    (fun a => Fin.elim0 a) fun b j a => Fin.elim0 a) (funext fun i => Fin.elim0 i)
      (fun a => Fin.elim0 a) hl fun a => Fin.elim0 a

/-- A colour that goes to the module acts first. -/
theorem exists_heckeMap_comp_eq
    (h : positionsMap τ (Fin.castAdd _ (0 : Fin 1)) = some (modulePosition S)) :
    ∃ g : moduleObject (n + 1) ⟶ S, heckeMap n ≫ g = τ := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (isSome_act_of_positionsMap τ (0 : Fin 1) h)
  obtain ⟨g, -, e⟩ := exists_heckeMap_comp τ hl
  rw [show relabelModule (heckeObject n).points (Fin.elim0 : Fin 0 → Fin 0) = 𝟙 _ from
    Hom.ext_of rfl (funext fun i => Fin.elim0 i) (fun _ => rfl) (funext fun i => Fin.elim0 i)
      fun _ _ => Iff.rfl] at e
  exact ⟨g, e.symm.trans (Category.id_comp τ)⟩

/-- An operation that begins with the action of a colour. -/
abbrev toFirstAction {g : moduleObject (n + 1) ⟶ S} (e : heckeMap n ≫ g = τ) :
    (mapOperation τ).toOperationObj ⟶ (mapOperation (heckeMap n)).toOperationObj :=
  ⟨𝟙 _, g, (Category.id_comp _).trans e, positionsMap_modulePosition g⟩

end Operations

variable {k : Type u} [Field k] [CharZero k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳₁ 𝒳₂ : Type*} [Category* 𝒳₁] [Category* 𝒳₂] {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}}
  {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}} {R₁ : ColourReadings hlift hfac P₁}
  {R₂ : ColourReadings hlift hfac P₂} {n : ℕ} {K₁ : 𝒳₁} {K₂ : 𝒳₂}
  (hE : ∀ {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ), IsNodeBijective o →
    (pullImaged (hlift := hlift) (hfac := hfac)
      (ModuleOperation.toOperation.map o)).IsEquivalence)
  (H₁ : R₁.IsRead) (H₂ : R₂.IsRead)

namespace ColourComparison

include H₁ H₂

/-- **Comparisons of colours beside no labels** are maps of their sheaves. -/
theorem existsUnique_app_letter (h₁ : P₁.obj K₁ = (heckeObject n).points)
    (h₂ : P₂.obj K₂ = (heckeObject n).points) {f : R₁.letter h₁ ⟶ R₂.letter h₂}
    (hf : (imagedIndex hlift hfac _).IsHomLift (𝟙 ((RootTuple.part _).obj
      (RootTuple.single (toActingColour (heckeMap n) (i := (0 : Fin 1)) rfl)))) f) :
    ∃! d : Comparison R₁ R₂ moduleOutputs (ColourReadings.alone h₁) (ColourReadings.alone h₂),
      d.app (ρ := (mapOperation (heckeMap n)).toOperationObj) rfl
        (RootTuple.single (toActingColour (heckeMap n) (i := (0 : Fin 1)) rfl)) rfl rfl = f := by
  have r {S : HeckeActionOperad.{u + 1}} {τ : heckeObject n ⟶ S} {g : moduleObject (n + 1) ⟶ S}
      (e : heckeMap n ≫ g = τ)
      (h : InfinityCat.positionMap toFinPtd τ (Fin.castAdd _ (0 : Fin 1)) =
        some (modulePosition S)) :
      toFirstAction e ≫ toActingColour (heckeMap n) (i := (0 : Fin 1)) rfl = toInputAt h :=
    Operation.Hom.ext (Category.comp_id _) e
  have r₁ {S : HeckeActionOperad.{u + 1}} {τ : heckeObject n ⟶ S} {g : moduleObject (n + 1) ⟶ S}
      (e : heckeMap n ≫ g = τ) h := R₁.read_comp_single (y₁ := ColourReadings.alone h₁) rfl (r e h)
  have r₂ {S : HeckeActionOperad.{u + 1}} {τ : heckeObject n ⟶ S} {g : moduleObject (n + 1) ⟶ S}
      (e : heckeMap n ≫ g = τ) h := R₂.read_comp_single (y₁ := ColourReadings.alone h₂) rfl (r e h)
  -- the maps at the operations out of the colour
  have key {S : HeckeActionOperad.{u + 1}} {τ : heckeObject n ⟶ S} {i s}
      (h : InfinityCat.positionMap toFinPtd τ i = some s) (hs : moduleOutputs (operationAt τ s)) :
      ∃ m : (R₁.read _).obj ⟨RootTuple.single (toInputAt h), ColourReadings.alone h₁, rfl⟩ ⟶
          (R₂.read _).obj ⟨RootTuple.single (toInputAt h), ColourReadings.alone h₂, rfl⟩,
        (imagedIndex hlift hfac _).IsHomLift
            (𝟙 ((RootTuple.part _).obj (RootTuple.single (toInputAt h)))) m ∧
          ∀ (_ : i = Fin.castAdd _ (0 : Fin 1)) {g : moduleObject (n + 1) ⟶ S}
            (e : heckeMap n ≫ g = τ), m ≍ (pullImaged (toFirstAction e)).map f := by
    obtain rfl : s = modulePosition S := hs
    induction i using Fin.addCases with
    | left i =>
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
      obtain ⟨g, e⟩ := exists_heckeMap_comp_eq (τ := τ) h
      obtain ⟨m, hm, hm'⟩ := exists_heq_pullImaged (toFirstAction e) (r₁ e h) (r₂ e h) hf
      exact ⟨m, hm', fun _ {g'} e' => eq_of_heckeMap_comp_eq (e.trans e'.symm) ▸ hm⟩
    | right i =>
      obtain rfl : i = Fin.last _ := Subsingleton.elim (α := Fin 1) _ _
      obtain ⟨m, hm⟩ := H₂.exists_isHomLift rfl (A := ColourReadings.alone h₂) (toInputAt h)
        (Functor.congr_obj (R₁.read_index _) ⟨.single (toInputAt h), ColourReadings.alone h₁, rfl⟩)
          (𝟙 _)
      exact ⟨m, hm, fun h => absurd (congrArg Fin.val h : (1 : ℕ) = 0) one_ne_zero⟩
  choose m hm hm' using @key
  obtain ⟨d, hd, hu⟩ := Comparison.existsUnique_of_start (t := heckeObject n) (R₁ := R₁) (R₂ := R₂)
    (Z := moduleOutputs) (y₁ := ColourReadings.alone h₁) (y₂ := ColourReadings.alone h₂)
    (fun {_ _ _} _ _ {_} h => h) H₁.keepsSelections H₂.keepsSelections (fun h hs => m h hs)
    (fun h hs => hm h hs) fun {S S' τ β i s s'} h h' h'' hs hs' => by
      obtain rfl : s = modulePosition S := hs
      obtain rfl : s' = modulePosition S' := hs'
      have w := toFirst_toInputAt (rfl : τ ≫ β = _) h h' h''
      induction i using Fin.addCases with
      | left i =>
        obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
        obtain ⟨g, e⟩ := exists_heckeMap_comp_eq (τ := τ) h
        have e' : heckeMap n ≫ g ≫ β = τ ≫ β :=
          (Category.assoc _ _ _).symm.trans (congrArg (· ≫ β) e)
        have hv : toFirstAction e' = toFirst rfl h' ≫ toFirstAction e :=
          Operation.Hom.ext (Category.comp_id _).symm rfl
        refine (hm' h'' rfl rfl e').trans (HEq.trans ?_ (map_heq (pullImaged (toFirst rfl h'))
          (r₁ e h).symm (r₂ e h).symm (hm' h rfl rfl e).symm))
        rw [hv]
        exact Functor.hcongr_hom (pullImaged_comp (toFirst rfl h') (toFirstAction e)) f
      | right i =>
        obtain rfl : i = Fin.last _ := Subsingleton.elim (α := Fin 1) _ _
        obtain ⟨l, hl, hl'⟩ := exists_heq_pullImaged (toFirst rfl h')
          (R₁.read_comp_single (y₁ := ColourReadings.alone h₁) rfl w)
          (R₂.read_comp_single (y₁ := ColourReadings.alone h₂) rfl w) (hm h rfl)
        exact (heq_of_eq (H₂.eq_of_isHomLift rfl (A := ColourReadings.alone h₂) (toInputAt h'') rfl
          (hm h'' rfl) hl')).trans hl
  refine ⟨d, ?_, fun d' hd' => hu d' fun {S τ i s} h hs => ?_⟩
  · have h : InfinityCat.positionMap toFinPtd (heckeMap n) (Fin.castAdd _ (0 : Fin 1)) =
      some (modulePosition _) := (toActingColour (heckeMap n) (i := (0 : Fin 1)) rfl).map_root
    have hf' : (imagedIndex hlift hfac _).IsHomLift (𝟙 (FinPtd.of 1)) f :=
      (ULift.ext _ _ (PartTuple.card_ofSet_singleton (F := toFinPtd) _) : (RootTuple.part _).obj
        (RootTuple.single (toActingColour (heckeMap n) (i := (0 : Fin 1)) rfl)) = FinPtd.of 1) ▸ hf
    refine (hd h rfl).trans (eq_of_heq ((hm' h rfl rfl (Category.comp_id _)).trans ?_))
    rw [show toFirstAction (Category.comp_id (heckeMap n)) = 𝟙 _ from Operation.Hom.ext rfl rfl]
    exact pullImaged_id_map
      (R₁.read_comp_single (y₁ := ColourReadings.alone h₁) rfl (Category.id_comp _)).symm
      (R₂.read_comp_single (y₁ := ColourReadings.alone h₂) rfl (Category.id_comp _)).symm hf'
  · obtain rfl : s = modulePosition S := hs
    induction i using Fin.addCases with
    | left i =>
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
      obtain ⟨g, e⟩ := exists_heckeMap_comp_eq (τ := τ) h
      have key : ∀ {v w : (mapOperation τ).toOperationObj ⟶ Operation.identity (π := toFinPtd)
          (heckeObject n) (Fin.castAdd _ (0 : Fin 1))} (_ : v = w),
          d'.app (ρ := (mapOperation τ).toOperationObj) rfl (RootTuple.single v) rfl rfl ≍
            d'.app (ρ := (mapOperation τ).toOperationObj) rfl (RootTuple.single w) rfl rfl := by
        rintro _ _ rfl
        rfl
      refine eq_of_heq ((key (r e h).symm).trans (HEq.trans ?_ (hm' h rfl rfl e).symm))
      rw [← hd']
      exact d'.along (ρ := (mapOperation τ).toOperationObj)
        (σ := (mapOperation (heckeMap n)).toOperationObj) rfl rfl (toFirstAction e)
          (RootTuple.single (toActingColour (heckeMap n) (i := (0 : Fin 1)) rfl)) rfl rfl
    | right i =>
      obtain rfl : i = Fin.last _ := Subsingleton.elim (α := Fin 1) _ _
      exact H₂.eq_of_isHomLift rfl (A := ColourReadings.alone h₂) (toInputAt h) rfl
        (d'.isHomLift rfl _ _ _) (hm h rfl)

include hE in
/-- **Comparisons of colours are maps of their sheaves.** -/
theorem existsUnique_of_letter (h₁ : P₁.obj K₁ = (heckeObject n).points)
    (h₂ : P₂.obj K₂ = (heckeObject n).points) {f : R₁.letter h₁ ⟶ R₂.letter h₂}
    (hf : (imagedIndex hlift hfac _).IsHomLift (𝟙 ((RootTuple.part _).obj
      (RootTuple.single (toActingColour (heckeMap n) (i := (0 : Fin 1)) rfl)))) f) :
    ∃! d : ColourComparison R₁ R₂ K₁ K₂, d.letter h₁ h₂ = f := by
  obtain ⟨c, hc, uc⟩ := existsUnique_app_letter H₁ H₂ h₁ h₂ hf
  obtain ⟨d, rfl, ud⟩ := existsUnique_of_alone hE H₁ H₂ h₁ h₂ c
  exact ⟨d, hc, fun d' h' => ud d' (uc _ h')⟩

end ColourComparison

end SatakeTheory.MainEquivalence

end
