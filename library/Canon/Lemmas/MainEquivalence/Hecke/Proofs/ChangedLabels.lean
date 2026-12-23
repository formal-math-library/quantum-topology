import Canon.Lemmas.MainEquivalence.Families.Proofs.CocartesianReadings
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.OwnLabels
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ProductComparisons

/-!
# Comparisons of colours where labels are changed

If the labels of a colour are changed, its sheaf is the inverse image of the sheaf of the colour.
So comparisons agree where labels are changed if and only if the inverse images of their sheaves do.

## Main results

* `SatakeTheory.MainEquivalence.ColourReadings.HasProducts.changesLabels`: colours with changed labels
  are read as inverse images if products are universal.
* `SatakeTheory.MainEquivalence.ColourComparison.map_letter_eq_iff`
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad
open LanglandsTheory (IsNodeBijective)
open LanglandsStatement.ModuleOperation (modulePosition positionsMap_modulePosition)
open SatakeTheory.ModuleFibre (mapOperation)

noncomputable section

namespace SatakeTheory.MainEquivalence

open NewLabels

section Operations

variable {n m : ℕ} (s : (⟨n, Fin.elim0⟩ : NewLabels.{u + 1} 0) ⟶ ⟨m, Fin.elim0⟩)

/-- The labels of one colour do not change the nodes. -/
theorem isNodeBijective_toOneStep : IsNodeBijective (toOneStep (colour.map s)) := by
  have ha : (joinedAction (colour.map s)).hom.act (0 : Fin 1) = some (Hom.label s) :=
    compAct_of_index (PlainOperator.toHecke.map (PlainOperator.besideModule.map (colour.map s)))
      (heckeMap m) (a := (0 : Fin 1)) (b := (0 : Fin 1)) rfl
  have hi (a : GlobalNode (mapOperation (heckeMap m))) :
      (a.lift (toOneStep (colour.map s))).inputs = a.inputs := Set.ext fun (x : Fin 1) => by
    obtain rfl : x = 0 := Subsingleton.elim x 0
    refine ⟨?_, fun h => ⟨⟨ha ▸ rfl, rfl⟩, Or.inr ⟨(0 : Fin 1), rfl, h⟩⟩⟩
    rintro ⟨-, h | ⟨y, -, h⟩⟩
    · exact nomatch h
    · exact Subsingleton.elim (α := Fin 1) y 0 ▸ h
  have hp (a : GlobalNode (mapOperation (heckeMap m))) :
      (a.lift (toOneStep (colour.map s))).punctured = a.punctured := Set.image_id _
  refine ⟨⟨fun a b e => ?_, fun a => ?_⟩, fun {a b} h => ?_, Function.bijective_id⟩
  · exact GlobalNode.ext ((hi a).symm.trans ((congrArg GlobalNode.inputs e).trans (hi b)))
      ((hp a).symm.trans ((congrArg GlobalNode.punctured e).trans (hp b)))
  · let b : GlobalNode (mapOperation (heckeMap m)) :=
      { inputs := a.inputs
        punctured := a.punctured
        inputs_subset := fun _ _ => ⟨rfl, rfl⟩
        mem_of_before := fun (x : Fin 1) (y : Fin 1) _ h => Subsingleton.elim y x ▸ h }
    exact ⟨b, GlobalNode.ext (hi b) (hp b)⟩
  · refine ⟨(hp a).symm.subset.trans (h.1.trans (hp b).subset), fun x hx j _ => ?_⟩
    obtain ⟨i, hj⟩ := Hom.surjective s j
    exact (hp b).subset (h.2 x (by rwa [hi, hi]) j ⟨_, ha, i, hj⟩)

/-- One colour goes to one colour. -/
theorem positionMap_colour_eq_some_iff (i) :
    InfinityCat.positionMap toFinPtd (joinedColours (colour.map s)).hom i =
      some (Fin.castAdd _ (0 : Fin 1)) ↔ i = Fin.castAdd _ (0 : Fin 1) := by
  obtain rfl | rfl := eq_castAdd_or_eq_modulePosition i
  · exact iff_of_true rfl rfl
  · have h₀ : modulePosition (heckeObject.{u + 1} n) ≠ Fin.castAdd _ (0 : Fin 1) :=
      fun h => absurd (congrArg Fin.val h : (1 : ℕ) = 0) one_ne_zero
    exact iff_of_false (fun h => h₀ (Option.some_injective _
      ((positionsMap_modulePosition (PlainOperator.toHecke.map
        (PlainOperator.besideModule.map (colour.map s)))).symm.trans h))) h₀

/-- The colour that is changed is the colour that acts. -/
theorem along_toOwnLabels :
    (RootTuple.along (toJoined (colour.map s))).obj (RootTuple.inputs (joinedColours _)) =
      (RootTuple.along (ModuleOperation.toOperation.map (toOwnLabels s))).obj
        (RootTuple.single (toActingColour (heckeMap n) (i := (0 : Fin 1)) rfl)) := by
  have key : ∀ {S S' f f' g g'} (_ : S = S') (_ : f = f') (_ : g = g') h₁ h₂ h₁' h₂',
      (⟨PartTuple.ofSet (heckeObject n) S, f, g, h₁, h₂⟩ :
        RootTuple (joinedAction (colour.map s)).toOperationObj) =
      ⟨PartTuple.ofSet (heckeObject n) S', f', g', h₁', h₂'⟩ := by
    rintro _ _ _ _ _ _ rfl rfl rfl _ _ _ _
    rfl
  exact key (Set.ext (positionMap_colour_eq_some_iff s)) rfl
    (heckeMap_comp_changedLabels s).symm _ _ _ _

end Operations

variable {k : Type u} [Field k] [CharZero k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳 𝒳₁ 𝒳₂ : Type*} [Category* 𝒳] [Category* 𝒳₁] [Category* 𝒳₂]
  {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}}
  {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}} {R₁ : ColourReadings hlift hfac P₁}
  {R₂ : ColourReadings hlift hfac P₂}

/-- Products that are universal change labels. -/
theorem ColourReadings.HasProducts.changesLabels
    (hE : ∀ {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ), IsNodeBijective o →
      (pullImaged (hlift := hlift) (hfac := hfac)
        (ModuleOperation.toOperation.map o)).IsEquivalence)
    {R : ColourReadings hlift hfac P} (h : R.HasProducts) : R.ChangesLabels := by
  intro n m s T K hT hK a ha
  have hO (ρ) : Operators.IsOperatorCategory (imagedIndex hlift hfac ρ) :=
    Operators.isOperatorCategory_homotopyIndex (valueTensor (imagedPrestack q hlift hfac ρ).deRham)
  have he := hE _ (isNodeBijective_toOneStep s)
  have hc := @isStronglyCocartesian_of_isUniversalOver _ _ _ _ _ _ (hO _) (hO _) _ he
    (pullImaged_index _) _ _ _ _ _ _ _ (R.isHomLift_joined hT hK ha.toIsHomLift) rfl
      ((congrArg (LanglandsSpectral.IsUniversalOver _ _ _ _ _) (Category.comp_id _)).mpr
        (h (fun _ => rfl) hT hK ha))
  exact @Functor.IsStronglyCocartesian.isIso_of_base_isIso _ _ _ _ (imagedIndex hlift hfac _) _ _ _
    _ _ _ hc (RootTuple.isIso_part_operation (positionMap_colour_eq_some_iff s))

/-- Maps in two squares with the same isomorphisms. -/
theorem eq_iff_of_square {C : Type*} [Category* C] {A B A' B' : C} {i : A ⟶ B} {i' : A' ⟶ B'}
    (hi : IsIso i) (hi' : IsIso i') {f g : A ⟶ A'} {f' g' : B ⟶ B'} (hf : i ≫ f' = f ≫ i')
    (hg : i ≫ g' = g ≫ i') : f = g ↔ f' = g' := by
  rw [← cancel_mono i', ← hf, ← hg, cancel_epi]

/-- Maps that are equal up to equalities of objects. -/
theorem eq_iff_of_heq {C : Type*} [Category* C] {A B A' B' : C} (hA : A = A') (hB : B = B')
    {f g : A ⟶ B} {f' g' : A' ⟶ B'} (hf : f ≍ f') (hg : g ≍ g') : f = g ↔ f' = g' := by
  subst hA hB
  rw [eq_of_heq hf, eq_of_heq hg]

omit [CharZero k] in
/-- Comparisons of the sheaves of one colour, as inverse images. -/
theorem ColourComparison.letters_eq_iff {n m : ℕ}
    (s : (⟨n, Fin.elim0⟩ : NewLabels.{u + 1} 0) ⟶ ⟨m, Fin.elim0⟩) {T₁ : 𝒳₁} {T₂ : 𝒳₂}
    (c d : ColourComparison R₁ R₂ T₁ T₂) (hT₁ : P₁.obj T₁ = (heckeObject n).points)
    (hT₂ : P₂.obj T₂ = (heckeObject n).points) :
    c.letters (colour.map s) hT₁ hT₂ = d.letters (colour.map s) hT₁ hT₂ ↔
      (pullImaged (ModuleOperation.toOperation.map (toOwnLabels s))).map (c.letter hT₁ hT₂) =
        (pullImaged (ModuleOperation.toOperation.map (toOwnLabels s))).map
          (d.letter hT₁ hT₂) := by
  let c' := c.app (X := ⟨_, 0⟩) hT₁ hT₂
  let d' := d.app (X := ⟨_, 0⟩) hT₁ hT₂
  have key {Y Y' : RootTuple (joinedAction (colour.map s)).toOperationObj} (h : Y = Y')
      (h₁ h₂ h₁' h₂') : c'.app rfl Y h₁ h₂ = d'.app rfl Y h₁ h₂ ↔
        c'.app rfl Y' h₁' h₂' = d'.app rfl Y' h₁' h₂' := by
    subst h
    rfl
  let v := ModuleOperation.toOperation.map (toOwnLabels s)
  let Y := RootTuple.single (toActingColour (heckeMap n) (i := (0 : Fin 1)) rfl)
  exact (key (along_toOwnLabels s) rfl rfl rfl rfl).trans (eq_iff_of_heq
    (Functor.congr_obj (R₁.moveBase_read v) ⟨Y, ColourReadings.alone hT₁, rfl⟩)
      (Functor.congr_obj (R₂.moveBase_read v) ⟨Y, ColourReadings.alone hT₂, rfl⟩)
        (c'.along rfl rfl v Y rfl rfl) (d'.along rfl rfl v Y rfl rfl))

/-- **Comparisons agree where labels are changed** if and only if their sheaves do. -/
theorem ColourComparison.map_letter_eq_iff
    (hE : ∀ {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ), IsNodeBijective o →
      (pullImaged (hlift := hlift) (hfac := hfac)
        (ModuleOperation.toOperation.map o)).IsEquivalence)
    (H₁ : R₁.IsRead) (H₂ : R₂.IsRead) (h₁ : R₁.ChangesLabels) (h₂ : R₂.ChangesLabels) {n m : ℕ}
    (s : (⟨n, Fin.elim0⟩ : NewLabels.{u + 1} 0) ⟶ ⟨m, Fin.elim0⟩) {T₁ S₁ : 𝒳₁} {T₂ S₂ : 𝒳₂}
    {t₁ : T₁ ⟶ S₁} {t₂ : T₂ ⟶ S₂} (ht₁ : P₁.IsStronglyCocartesian (colour.map s) t₁)
    (ht₂ : P₂.IsStronglyCocartesian (colour.map s) t₂) {c d : ColourComparison R₁ R₂ T₁ T₂}
    {e e' : ColourComparison R₁ R₂ S₁ S₂} (hc : c.Commutes e t₁ t₂) (hd : d.Commutes e' t₁ t₂)
    (hT₁ : P₁.obj T₁ = (heckeObject n).points) (hT₂ : P₂.obj T₂ = (heckeObject n).points) :
    (pullImaged (ModuleOperation.toOperation.map (toOwnLabels s))).map (c.letter hT₁ hT₂) =
      (pullImaged (ModuleOperation.toOperation.map (toOwnLabels s))).map (d.letter hT₁ hT₂) ↔
        e = e' := by
  have k₁ : P₁.obj S₁ = (heckeObject m).points := (IsHomLift.codomain_eq P₁ (colour.map s) t₁ :)
  have k₂ : P₂.obj S₂ = (heckeObject m).points := (IsHomLift.codomain_eq P₂ (colour.map s) t₂ :)
  have i₁ := h₁ s hT₁ k₁ ht₁
  have i₂ := h₂ s hT₂ k₂ ht₂
  have he := hE _ (isNodeBijective_toOneStep s)
  have e₁ := hc.joined_comp_map hT₁ hT₂ k₁ k₂ ht₁.toIsHomLift ht₂.toIsHomLift
  have e₂ := hd.joined_comp_map hT₁ hT₂ k₁ k₂ ht₁.toIsHomLift ht₂.toIsHomLift
  refine (letters_eq_iff s c d hT₁ hT₂).symm.trans ((eq_iff_of_square i₁ i₂ e₁ e₂).trans
    ⟨fun h => ?_, fun h => h ▸ rfl⟩)
  exact (existsUnique_of_letter hE H₁ H₂ k₁ k₂ ((e'.app (X := ⟨_, 0⟩) k₁ k₂).isHomLift
    (ρ := (mapOperation (heckeMap m)).toOperationObj) rfl (RootTuple.single (toActingColour
      (heckeMap m) (i := (0 : Fin 1)) rfl)) rfl rfl)).unique (he.faithful.map_injective h) rfl

end SatakeTheory.MainEquivalence

end
