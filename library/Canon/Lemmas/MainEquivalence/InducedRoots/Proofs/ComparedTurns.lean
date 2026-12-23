import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ActingComparisons
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.PairClasses

/-!
# Comparisons of two colours that act in turn

Let chains with one step go to chains with two steps, one of which is the given step.  Comparisons
of two colours that act on the module in turn are then read there.  At this step they are those of
the colour that makes it.

## Main results

* `SatakeTheory.MainEquivalence.mapsCorrespond_actsSecond`: the second of the two colours, at any
  chains with both steps, and `SatakeTheory.MainEquivalence.mapsCorrespond_second` at one step.
* `SatakeTheory.MainEquivalence.mapsCorrespond_actsFirst`,
  `SatakeTheory.MainEquivalence.mapsCorrespond_first`: the first one.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry LanglandsStatement LanglandsSpectral
  LanglandsStatement.HeckeActionOperad LanglandsTheory
open LanglandsTheory.HeckeSteps (IsKeptColour)
open SatakeTheory.ModuleFibre (mapOperation colourAction relabelModule)
open _root_.MainEquivalence (toJointAction)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}

/-- Maps that are inverse images along a map of operations, on a prestack over the objects. -/
theorem MapsCorrespond.restrict {S : ClassicalPrestack k}
    {ρ σ : Operation HeckeActionOperad.toFinPtd.{u + 1}} {o : ρ ⟶ σ}
    {j : S.toBasedCategory ⥤ᵇ (imagedPrestack q hlift hfac ρ).toBasedCategory}
    {j' : S.toBasedCategory ⥤ᵇ (imagedPrestack q hlift hfac σ).toBasedCategory}
    (δ : j.comp (imagedAlong o) ⟶ j') {I : Type*}
    {x₁ x₂ : ((SSet.truncation 2).obj (ImagedTuples hlift hfac ρ)).HomotopyCategory}
    {y₁ y₂ : ((SSet.truncation 2).obj (ImagedTuples hlift hfac σ)).HomotopyCategory}
    {f : I → (x₁ ⟶ x₂)} {g : I → (y₁ ⟶ y₂)}
    (w : MapsCorrespond f fun x => (pullImaged o).map (g x)) :
    MapsCorrespond (fun x => (restrictImaged j).map (f x)) fun x => (restrictImaged j').map (g x) :=
  have ⟨i⟩ := nonempty_pullValues_iso δ
  (w.map (restrictImaged j)).trans (.of_iso g (F := pullImaged _ ⋙ restrictImaged j)
    (eqToIso (pullValues_comp (deRhamMap_comp' j _).symm) ≪≫ i))

variable {𝒳₁ 𝒳₂ : Type*} [Category* 𝒳₁] [Category* 𝒳₂] {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}}
  {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}} {R₁ : ColourReadings hlift hfac P₁}
  {R₂ : ColourReadings hlift hfac P₂} (hR₁ : R₁.IsRead) (hR₂ : R₂.IsRead) {I : Type*}

omit [CharZero k] in
include hR₁ hR₂ in
/-- Comparisons of colours, with other labels of the module. -/
theorem mapsCorrespond_relabel {C : FactorisationOperad.{u + 1}} {T₁ : 𝒳₁} {T₂ : 𝒳₂}
    (hT₁ : P₁.obj T₁ = C) (hT₂ : P₂.obj T₂ = C) {s t : ℕ} (l : Fin s → Fin t)
    {Z Z' : HeckeActionOperad.{u + 1}} {p : ModuleFibre.withModule C s ⟶ Z}
    {p' : ModuleFibre.withModule C t ⟶ Z'} (o : mapOperation p ⟶ mapOperation p')
    (ho : o.pre = relabelModule C l) {i : Fin C.index.card} (hi : (p.act i).isSome)
    (hi' : (p'.act i).isSome) (c : I → ColourComparison R₁ R₂ T₁ T₂) :
    MapsCorrespond (fun x => (c x).acting (A := ⟨C, s⟩) p hi hT₁ hT₂) fun x =>
      (pullImaged (ModuleOperation.toOperation.map o)).map
        ((c x).acting (A := ⟨C, t⟩) p' hi' hT₁ hT₂) := by
  let g : (⟨C, s⟩ : PlainOperator.{u + 1}) ⟶ ⟨C, t⟩ := relabelModule C l
  have h₁ : P₁.IsStronglyCocartesian (PlainOperator.colours.map g) (𝟙 T₁) :=
    @Functor.IsStronglyCocartesian.of_isIso _ _ _ _ P₁ _ _ _ _ _ (𝟙 T₁) (IsHomLift.id hT₁)
      inferInstance
  have h₂ : P₂.IsStronglyCocartesian (PlainOperator.colours.map g) (𝟙 T₂) :=
    @Functor.IsStronglyCocartesian.of_isIso _ _ _ _ P₂ _ _ _ _ _ (𝟙 T₂) (IsHomLift.id hT₂)
      inferInstance
  exact mapsCorrespond_acting hR₁ hR₂ o (A := ⟨C, s⟩) (A' := ⟨C, t⟩) (g := g) ho
    (isKeptColour_relabelModule l i) rfl hi hi' hT₁ hT₁ hT₂ hT₂ h₁ h₂ fun x => (c x).commutes

variable {n r m : ℕ} {c : Fin (n + r + 1 + 1) → Fin (m + 1)} {hc : Function.Surjective c}
  {T₁ K₁ : 𝒳₁} {T₂ K₂ : 𝒳₂} (hT₁ : P₁.obj T₁ = (pairObject.{u + 1} n r).points)
  (hT₂ : P₂.obj T₂ = (pairObject.{u + 1} n r).points) {a₁ : T₁ ⟶ K₁} {a₂ : T₂ ⟶ K₂}
  {p : I → ColourComparison R₁ R₂ T₁ T₂} {κ : I → ColourComparison R₁ R₂ K₁ K₂}
  (h : ∀ x, (p x).Commutes (κ x) a₁ a₂)

/-- Colours in turn act on the module. -/
private theorem isSome_act {C : FactorisationOperad.{u + 1}} {t s : ℕ}
    (f : C ⟶ (heckeObject t).points) (e : Fin (t + 1) → Fin s) {i : Fin C.index.card}
    (hi : f.index i = some (0 : Fin 1)) : ((joinBeside f s ≫ colourAction t e).act i).isSome :=
  (congrArg Option.isSome (compAct_of_index (joinBeside f s) (colourAction t e) (a := i)
    (b := (0 : Fin 1)) hi)).trans rfl

section Second

variable {hK₁ : P₁.obj K₁ = (heckeObject r).points} {hK₂ : P₂.obj K₂ = (heckeObject r).points}
  (ha₁ : P₁.IsStronglyCocartesian (actFirstMap n r).points a₁)
  (ha₂ : P₂.IsStronglyCocartesian (actFirstMap n r).points a₂)

include hR₁ hR₂ h ha₁ ha₂

/-- **Comparisons of two colours in turn, at the second one**, are those of this colour: at any
chains with both steps. -/
theorem mapsCorrespond_actsSecond {S : ClassicalPrestack k}
    {j : S.toBasedCategory ⥤ᵇ
      (imagedPrestack q hlift hfac (joinedAction (pairJoin c hc)).toOperationObj).toBasedCategory}
    {j' : S.toBasedCategory ⥤ᵇ (imagedPrestack q hlift hfac
      (mapOperation (colourAction r (id ∘ c ∘ rightLabel n r))).toOperationObj).toBasedCategory}
    (δ : (j.comp (imagedAlong (ModuleOperation.toOperation.map (toJointAction
      (pairJoin c hc))))).comp (imagedAlong (ModuleOperation.toOperation.map
        (secondOfPair c hc id))) ⟶ j') (hi) :
    MapsCorrespond (fun x => (restrictImaged j).map ((p x).acting
      (A := ⟨(pairObject n r).points, 0⟩) (joinedAction (pairJoin c hc)).hom (i := (1 : Fin 2)) hi
        hT₁ hT₂)) fun x => (restrictImaged j').map ((κ x).acting (A := ⟨_, m + 1⟩)
          (colourAction r (id ∘ c ∘ rightLabel n r)) (i := (0 : Fin 1)) rfl hK₁ hK₂) := by
  have hi' := isSome_act (pairJoin.{u + 1} c hc) id (i := (1 : Fin 2)) rfl
  have w₁ := (mapsCorrespond_relabel hR₁ hR₂ hT₁ hT₂ Fin.elim0 (toJointAction (pairJoin c hc)) rfl
    hi hi' p).restrict (j := j) (𝟙 _)
  have w₂ := (mapsCorrespond_acting hR₁ hR₂ (secondOfPair c hc id)
    (A := ⟨(pairObject n r).points, m + 1⟩) (A' := ⟨(heckeObject r).points, m + 1⟩)
    (g := actBeside r (id ∘ c ∘ leftLabel n r)) (i := (1 : Fin 2)) (j := (0 : Fin 1)) rfl
      (KeepsLetter.isKeptColour (keepsLetter_actFirstMap n r)) rfl hi' rfl hT₁ hK₁ hT₂ hK₂ ha₁ ha₂
        h).restrict δ
  exact w₁.trans w₂

/-- **Comparisons of two colours in turn, at the second one**, are those of this colour. -/
theorem mapsCorrespond_second
    {o : mapOperation (heckeMap r) ⟶ mapOperation (colourAction r (id ∘ c ∘ rightLabel n r))}
    (ho : o.pre = relabelModule _ Fin.elim0)
    {j : (imagedPrestack q hlift hfac (mapOperation (heckeMap r)).toOperationObj).toBasedCategory ⥤ᵇ
      (imagedPrestack q hlift hfac (joinedAction (pairJoin c hc)).toOperationObj).toBasedCategory}
    (δ : (j.comp (imagedAlong (ModuleOperation.toOperation.map (toJointAction
      (pairJoin c hc))))).comp (imagedAlong (ModuleOperation.toOperation.map
        (secondOfPair c hc id))) ⟶ imagedAlong (ModuleOperation.toOperation.map o)) (hi) :
    MapsCorrespond (fun x => (restrictImaged j).map ((p x).acting
      (A := ⟨(pairObject n r).points, 0⟩) (joinedAction (pairJoin c hc)).hom (i := (1 : Fin 2)) hi
        hT₁ hT₂)) fun x => (κ x).letter hK₁ hK₂ :=
  (mapsCorrespond_actsSecond hR₁ hR₂ hT₁ hT₂ h ha₁ ha₂ δ hi).trans (mapsCorrespond_relabel hR₁ hR₂
    hK₁ hK₂ Fin.elim0 o ho (i := (0 : Fin 1)) rfl rfl κ).symm

end Second

section First

variable {hK₁ : P₁.obj K₁ = (heckeObject n).points} {hK₂ : P₂.obj K₂ = (heckeObject n).points}
  (ha₁ : P₁.IsStronglyCocartesian (keepFirst n r) a₁)
  (ha₂ : P₂.IsStronglyCocartesian (keepFirst n r) a₂)

include hR₁ hR₂ h ha₁ ha₂

/-- **Comparisons of two colours in turn, at the first one**, are those of this colour: at any
chains with both steps. -/
theorem mapsCorrespond_actsFirst {S : ClassicalPrestack k}
    {j : S.toBasedCategory ⥤ᵇ
      (imagedPrestack q hlift hfac (joinedAction (pairJoin c hc)).toOperationObj).toBasedCategory}
    {ξ : S.toBasedCategory ⥤ᵇ (imagedPrestack q hlift hfac (jointAction (keepFirst n r)
      (id ∘ c ∘ leftLabel n r)).toOperationObj).toBasedCategory}
    (δ : ξ.comp (imagedAlong (ModuleOperation.toOperation.map (forgetKept r _))) ⟶
      (j.comp (imagedAlong (ModuleOperation.toOperation.map (toJointAction
        (pairJoin c hc))))).comp (imagedAlong (ModuleOperation.toOperation.map
          (keptOfPair c hc id))))
    {j' : S.toBasedCategory ⥤ᵇ (imagedPrestack q hlift hfac
      (mapOperation (colourAction n (id ∘ c ∘ leftLabel n r))).toOperationObj).toBasedCategory}
    (δ' : ξ.comp (imagedAlong (ModuleOperation.toOperation.map (toJoinAction (keepFirst n r) _))) ⟶
      j') (hi) :
    MapsCorrespond (fun x => (restrictImaged j).map ((p x).acting
      (A := ⟨(pairObject n r).points, 0⟩) (joinedAction (pairJoin c hc)).hom (i := (0 : Fin 2)) hi
        hT₁ hT₂)) fun x => (restrictImaged j').map ((κ x).acting (A := ⟨_, m + 1⟩)
          (colourAction n (id ∘ c ∘ leftLabel n r)) (i := (0 : Fin 1)) rfl hK₁ hK₂) := by
  let l := id ∘ c ∘ leftLabel n r
  let A : PlainOperator.{u + 1} := ⟨(pairObject n r).points, m + 1⟩
  have hi₁ := isSome_act (pairJoin.{u + 1} c hc) id (i := (0 : Fin 2)) rfl
  have hi₃ := isSome_act (keepFirst.{u + 1} n r) l (i := (0 : Fin 2)) rfl
  have h₁ : P₁.IsStronglyCocartesian (PlainOperator.colours.map (𝟙 A)) (𝟙 T₁) :=
    @Functor.IsStronglyCocartesian.of_isIso _ _ _ _ P₁ _ _ _ _ _ (𝟙 T₁)
      ((PlainOperator.colours.map_id A).symm ▸ IsHomLift.id hT₁) inferInstance
  have h₂ : P₂.IsStronglyCocartesian (PlainOperator.colours.map (𝟙 A)) (𝟙 T₂) :=
    @Functor.IsStronglyCocartesian.of_isIso _ _ _ _ P₂ _ _ _ _ _ (𝟙 T₂)
      ((PlainOperator.colours.map_id A).symm ▸ IsHomLift.id hT₂) inferInstance
  have hk : IsKeptColour (𝟙 A) (0 : Fin 2) := isKeptColour_id _
  have w₁ := (mapsCorrespond_relabel hR₁ hR₂ hT₁ hT₂ Fin.elim0 (toJointAction (pairJoin c hc)) rfl
    hi hi₁ p).restrict (j := j) (𝟙 _)
  have w₂ := (mapsCorrespond_acting hR₁ hR₂ (keptOfPair c hc id) (A := A) (A' := A) (g := 𝟙 A)
    (i := (0 : Fin 2)) (j := (0 : Fin 2)) rfl hk rfl hi₁ rfl hT₁ hT₁ hT₂ hT₂ h₁ h₂
      fun x => (p x).commutes).restrict (j := j.comp (imagedAlong (ModuleOperation.toOperation.map
        (toJointAction (pairJoin c hc))))) (𝟙 _)
  have w₃ := (mapsCorrespond_acting hR₁ hR₂ (forgetKept r l) (A := A) (A' := A) (g := 𝟙 A)
    (i := (0 : Fin 2)) (j := (0 : Fin 2)) rfl hk rfl hi₃ rfl hT₁ hT₁ hT₂ hT₂ h₁ h₂
      fun x => (p x).commutes).restrict δ
  have w₄ := (mapsCorrespond_acting hR₁ hR₂ (toJoinAction (keepFirst n r) l) (A := A)
    (A' := ⟨(heckeObject n).points, m + 1⟩)
    (g := (PlainOperator.besideLabels (m + 1)).map (keepFirst n r)) (i := (0 : Fin 2))
    (j := (0 : Fin 1)) rfl (KeepsLetter.isKeptColour (keepsLetter_keepFirst n r)) rfl hi₃ rfl
      hT₁ hK₁ hT₂ hK₂ ha₁ ha₂ h).restrict δ'
  exact w₁.trans (w₂.trans (w₃.symm.trans w₄))

/-- **Comparisons of two colours in turn, at the first one**, are those of this colour. -/
theorem mapsCorrespond_first
    {o : mapOperation (heckeMap n) ⟶ mapOperation (colourAction n (id ∘ c ∘ leftLabel n r))}
    (ho : o.pre = relabelModule _ Fin.elim0)
    {j : (imagedPrestack q hlift hfac (mapOperation (heckeMap n)).toOperationObj).toBasedCategory ⥤ᵇ
      (imagedPrestack q hlift hfac (joinedAction (pairJoin c hc)).toOperationObj).toBasedCategory}
    {ξ : (imagedPrestack q hlift hfac (mapOperation (heckeMap n)).toOperationObj).toBasedCategory ⥤ᵇ
      (imagedPrestack q hlift hfac (jointAction (keepFirst n r)
        (id ∘ c ∘ leftLabel n r)).toOperationObj).toBasedCategory}
    (δ : ξ.comp (imagedAlong (ModuleOperation.toOperation.map (forgetKept r _))) ⟶
      (j.comp (imagedAlong (ModuleOperation.toOperation.map (toJointAction
        (pairJoin c hc))))).comp (imagedAlong (ModuleOperation.toOperation.map
          (keptOfPair c hc id))))
    (δ' : ξ.comp (imagedAlong (ModuleOperation.toOperation.map (toJoinAction (keepFirst n r) _))) ⟶
      imagedAlong (ModuleOperation.toOperation.map o)) (hi) :
    MapsCorrespond (fun x => (restrictImaged j).map ((p x).acting
      (A := ⟨(pairObject n r).points, 0⟩) (joinedAction (pairJoin c hc)).hom (i := (0 : Fin 2)) hi
        hT₁ hT₂)) fun x => (κ x).letter hK₁ hK₂ :=
  (mapsCorrespond_actsFirst hR₁ hR₂ hT₁ hT₂ h ha₁ ha₂ δ δ' hi).trans (mapsCorrespond_relabel hR₁ hR₂
    hK₁ hK₂ Fin.elim0 o ho (i := (0 : Fin 1)) rfl rfl κ).symm

end First

end SatakeTheory.MainEquivalence

end
