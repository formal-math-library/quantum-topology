import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LosingColours

/-!
# Comparisons of two colours on the chains that lose given degrees

Let `M → G` be a map of groups, and let two colours act in turn, beside no labels of the module.
Comparisons of both of them on the chains for which each one loses a given degree, along the line of
a character of `M`, come from those of the colours on the chains that lose this degree.

## Main result

* `SatakeTheory.MainEquivalence.ColourComparison.isIso_restrict_letters`: they are isomorphisms if
  those of the colours are.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra DerivedGeometry
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory
  SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre SatakeTheory.Tori SatakeTheory.MainEquivalence
  SatakeTheory.CoarseFunctor LanglandsStatement.HeckeActionOperad InfinityCat
open LanglandsTheory.HeckeSteps (IsKeptColour)

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing H₂] [HopfAlgebra k H₂]
  [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {L R : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  {i : StackLine.Iso (L.tensor (R.tensor R)) (L₂.pullback (bunHopfMap X φ))}
  {χ : RatioFamily.{u, u + 1} L₂} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L}
  {hχ' : IsDetRatio χ'} (hG : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ' hχ')))
  {𝒳₁ 𝒳₂ : Type*} [Category* 𝒳₁] [Category* 𝒳₂] {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}}
  {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}}
  {R₁ : ColourReadings (InducedPair.exists_isHomLift (i := i) hG hM)
    (InducedPair.existsUnique_factor (i := i) hG hM) P₁}
  {R₂ : ColourReadings (InducedPair.exists_isHomLift (i := i) hG hM)
    (InducedPair.existsUnique_factor (i := i) hG hM) P₂} {S₁ T₁ K₁ : 𝒳₁} {S₂ T₂ K₂ : 𝒳₂}
  (hR₁ : R₁.IsRead) (hR₂ : R₂.IsRead) {c : ColourComparison R₁ R₂ T₁ T₂}

include hR₁ hR₂

omit [IsAlgClosed k] in
/-- Comparisons at colours that act in turn, from those with labels of the module. -/
theorem isIso_joinedAction {C : FactorisationOperad.{u + 1}} {t : ℕ}
    (s : C ⟶ (heckeObject t).points) {m : Fin C.index.card}
    {v : (joinedAction s).toOperationObj ⟶
      Operation.identity (ModuleFibre.withModule.{u + 1} C 0) (Fin.castAdd _ m)} (hv : v.pre = 𝟙 _)
    {w : (jointAction s id).toOperationObj ⟶
      Operation.identity (ModuleFibre.withModule.{u + 1} C (t + 1)) (Fin.castAdd _ m)}
    (hw : w.pre = 𝟙 _) (h₁ : P₁.obj T₁ = C) (h₂ : P₂.obj T₂ = C)
    {A : ObjectProperty (rootedCurveFibre L (joinedAction s)).obj}
    {hA : ∀ {x y : (rootedCurveFibre L (joinedAction s)).obj}, (x ⟶ y) → A x → A y}
    {B : ObjectProperty (rootedCurveFibre L (jointAction s id)).obj}
    {hB : ∀ {x y : (rootedCurveFibre L (jointAction s id)).obj}, (x ⟶ y) → B x → B y}
    (hAB : ∀ y, A y → B ((rootedCurveTransport L (toJointAction s)).obj y))
    (h : IsIso ((restrictImaged (restrictPairsι i hG hM B hB)).map
      ((c.app (X := ⟨C, t + 1⟩) h₁ h₂).app (ρ := (jointAction s id).toOperationObj) rfl
        (RootTuple.single w) rfl rfl))) :
    IsIso ((restrictImaged (restrictPairsι i hG hM A hA)).map
      ((c.app (X := ⟨C, 0⟩) h₁ h₂).app (ρ := (joinedAction s).toOperationObj) rfl
        (RootTuple.single v) rfl rfl)) := by
  have h₀ := isIso_restrictPairs_along (o := toJointAction s) (hA := hA) (hB := hB)
    (Z := moduleOutputs) (hρ := rfl) (hσ := rfl) hAB h
  exact (c.isIso_map_relabel_iff hR₁ hR₂ h₁ h₂ (Fin.elim0 : Fin 0 → Fin (t + 1))
    (ρ := (joinedAction s).toOperationObj) rfl (v := v)
    (w := ModuleOperation.toOperation.map (toJointAction s) ≫ w) (hv.symm ▸
      inferInstanceAs (Epi (𝟙 (ModuleFibre.withModule C 0))))
    ((congrArg (· ≫ relabelModule _ _) hv).trans ((Category.id_comp _).trans
      ((congrArg (relabelModule _ _ ≫ ·) hw).trans (Category.comp_id _)).symm)) _).2 h₀

variable {κ : ColourComparison R₁ R₂ K₁ K₂} {ν : ColourComparison R₁ R₂ S₁ S₂} {n r t : ℕ}
  {W : FDComod.{u, u} k H₁} {w₁ w₂ : ℤ} (q : Fin (n + r + 1 + 1) → Fin (t + 1))
  (hq : Function.Surjective q)

/-- Comparisons of two colours at the second one. -/
theorem isIso_secondOfPair {b₁ : T₁ ⟶ S₁} {b₂ : T₂ ⟶ S₂} (h : c.Commutes ν b₁ b₂)
    (hb₁ : P₁.IsStronglyCocartesian (actFirstMap n r).points b₁)
    (hb₂ : P₂.IsStronglyCocartesian (actFirstMap n r).points b₂) (hν : ν.IsIsoLosing hG hM W w₂)
    {v : (joinedAction (pairJoin q hq)).toOperationObj ⟶ Operation.identity
      (ModuleFibre.withModule.{u + 1} (pairObject n r).points 0) (Fin.castAdd _ (1 : Fin 2))}
    (hv : v.pre = 𝟙 _) (h₁ : P₁.obj T₁ = (pairObject n r).points)
    (h₂ : P₂.obj T₂ = (pairObject n r).points) :
    IsIso ((restrictImaged (restrictPairsι i hG hM (losesTurn L q hq W w₁ w₂)
      losesTurn.of_hom)).map ((c.app (X := ⟨(pairObject n r).points, 0⟩) h₁ h₂).app
        (ρ := (joinedAction (pairJoin q hq)).toOperationObj) rfl (RootTuple.single v) rfl
          rfl)) := by
  have k₁ : P₁.obj S₁ = (heckeObject r).points :=
    @IsHomLift.codomain_eq _ _ _ _ P₁ _ _ _ _ _ _ hb₁.toIsHomLift
  have k₂ : P₂.obj S₂ = (heckeObject r).points :=
    @IsHomLift.codomain_eq _ _ _ _ P₂ _ _ _ _ _ _ hb₂.toIsHomLift
  let l := id ∘ q ∘ rightLabel n r
  let B : ObjectProperty (rootedCurveFibre L (jointAction (pairJoin.{u} q hq) id)).obj :=
    (losesDegree L l W w₂).inverseImage (laterOfPair L q hq id).toFunctor
  have hB {x y} (m : x ⟶ y) : B x → B y :=
    losesDegree.of_hom L l W w₂ ((laterOfPair L q hq id).map m)
  have h₀ := isIso_restrictPairs_along (o := secondOfPair q hq id) (hA := hB)
    (hB := losesDegree.of_hom L l W w₂) (Z := moduleOutputs) (hρ := rfl) (hσ := rfl)
    (fun _ h => h) (hν.isIso_losesDegree hG hM hR₁ hR₂ l k₁ k₂)
  let g : (⟨(pairObject.{u + 1} n r).points, t + 1⟩ : PlainOperator.{u + 1}) ⟶
    ⟨(heckeObject r).points, t + 1⟩ := actBeside r (id ∘ q ∘ leftLabel n r)
  have ha : ((joinBeside (pairJoin.{u} q hq) (t + 1) ≫
      colourAction t id).act (1 : Fin 2)).isSome :=
    (congrArg Option.isSome (compAct_of_index (joinBeside (pairJoin q hq) (t + 1))
      (colourAction t id) (a := (1 : Fin 2)) (b := (0 : Fin 1)) rfl)).trans rfl
  have hg : IsKeptColour g (0 : Fin 1) := ⟨(1 : Fin 2), fun (a : Fin 2) => by
    match a with
    | 0 => exact ⟨nofun, nofun⟩
    | 1 => exact ⟨fun _ => rfl, fun _ => rfl⟩, rfl, rfl, Function.bijective_id, fun _ _ h => h⟩
  have h₁' := (h.isIso_map_single_iff hR₁ hR₂ (g := g) hb₁ hb₂ (m := (1 : Fin 2)) (r := (0 : Fin 1))
    hg rfl (ρ := (jointAction (pairJoin q hq) id).toOperationObj) rfl
    (v := toActingColour (joinBeside (pairJoin q hq) (t + 1) ≫ colourAction t id) ha)
    (w := ModuleOperation.toOperation.map (secondOfPair q hq id) ≫ toColourPart l)
    (inferInstanceAs (Epi (𝟙 (ModuleFibre.withModule (pairObject.{u + 1} n r).points (t + 1)))))
    ((Category.id_comp _).trans (Category.comp_id _).symm) (h₁ := h₁) (h₂ := h₂) _).2 h₀
  exact isIso_joinedAction hG hM hR₁ hR₂ (pairJoin q hq) hv rfl h₁ h₂ (hB := hB)
    (fun _ h => h.2) h₁'

/-- Comparisons of two colours at the first one. -/
theorem isIso_firstOfPair {a₁ : T₁ ⟶ K₁} {a₂ : T₂ ⟶ K₂} (h : c.Commutes κ a₁ a₂)
    (ha₁ : P₁.IsStronglyCocartesian (keepFirst n r) a₁)
    (ha₂ : P₂.IsStronglyCocartesian (keepFirst n r) a₂) (hκ : κ.IsIsoLosing hG hM W w₁)
    {v : (joinedAction (pairJoin q hq)).toOperationObj ⟶ Operation.identity
      (ModuleFibre.withModule.{u + 1} (pairObject n r).points 0) (Fin.castAdd _ (0 : Fin 2))}
    (hv : v.pre = 𝟙 _) (h₁ : P₁.obj T₁ = (pairObject n r).points)
    (h₂ : P₂.obj T₂ = (pairObject n r).points) :
    IsIso ((restrictImaged (restrictPairsι i hG hM (losesTurn L q hq W w₁ w₂)
      losesTurn.of_hom)).map ((c.app (X := ⟨(pairObject n r).points, 0⟩) h₁ h₂).app
        (ρ := (joinedAction (pairJoin q hq)).toOperationObj) rfl (RootTuple.single v) rfl
          rfl)) := by
  have k₁ : P₁.obj K₁ = (heckeObject n).points :=
    @IsHomLift.codomain_eq _ _ _ _ P₁ _ _ _ _ _ _ ha₁.toIsHomLift
  have k₂ : P₂.obj K₂ = (heckeObject n).points :=
    @IsHomLift.codomain_eq _ _ _ _ P₂ _ _ _ _ _ _ ha₂.toIsHomLift
  let l := id ∘ q ∘ leftLabel n r
  let A : ObjectProperty (rootedCurveFibre L (jointAction (keepFirst.{u + 1} n r) l)).obj :=
    (losesDegree L l W w₁).inverseImage (rootedCurveTransport L (toJoinAction _ l)).toFunctor
  have hA {x y} (m : x ⟶ y) : A x → A y :=
    losesDegree.of_hom L l W w₁ ((rootedCurveTransport L (toJoinAction _ l)).map m)
  let B : ObjectProperty (rootedCurveFibre L (mapOperation (actBeside.{u} r l))).obj := fun x =>
    ∃ y, A y ∧ Nonempty ((rootedCurveTransport L (forgetKept r l)).obj y ⟶ x)
  have hB {x y} (m : x ⟶ y) : B x → B y := fun ⟨z, hz, ⟨f⟩⟩ => ⟨z, hz, ⟨f ≫ m⟩⟩
  have hAB (y) : A y ↔ B ((rootedCurveTransport L (forgetKept r l)).obj y) :=
    ⟨fun h => ⟨y, h, ⟨𝟙 _⟩⟩, fun ⟨_, hz, ⟨f⟩⟩ =>
      hA ((isPointEquivalence_forgetKept L l).1 _ _ |>.2 f).choose hz⟩
  have h₀ := isIso_restrictPairs_along (o := toJoinAction (keepFirst n r) l) (hA := hA)
    (hB := losesDegree.of_hom L l W w₁) (Z := moduleOutputs) (hρ := rfl) (hσ := rfl)
    (fun _ h => h) (hκ.isIso_losesDegree hG hM hR₁ hR₂ l k₁ k₂)
  let g : (⟨(pairObject.{u + 1} n r).points, t + 1⟩ : PlainOperator.{u + 1}) ⟶
    ⟨(heckeObject n).points, t + 1⟩ := joinBeside (keepFirst n r) (t + 1)
  have hg : IsKeptColour g (0 : Fin 1) := ⟨(0 : Fin 2), fun (a : Fin 2) => by
    match a with
    | 0 => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | 1 => exact ⟨nofun, nofun⟩, rfl, rfl, Function.bijective_id, fun _ _ h => h⟩
  let u := toActingColour (actBeside.{u} r l) (i := (0 : Fin 2)) rfl
  have h₁' := (h.isIso_map_single_iff hR₁ hR₂ (g := g) ha₁ ha₂ (m := (0 : Fin 2)) (r := (0 : Fin 1))
    hg rfl (ρ := (jointAction (keepFirst n r) l).toOperationObj) rfl
    (v := ModuleOperation.toOperation.map (forgetKept r l) ≫ u)
    (w := ModuleOperation.toOperation.map (toJoinAction (keepFirst n r) l) ≫ toColourPart l)
    (inferInstanceAs (Epi (𝟙 (ModuleFibre.withModule (pairObject.{u + 1} n r).points (t + 1)) ≫
      𝟙 _))) ((congrArg (· ≫ g) (Category.comp_id _)).trans ((Category.id_comp _).trans
        (Category.comp_id _).symm)) (h₁ := h₁) (h₂ := h₂) _).2 h₀
  have h₂' := isIso_restrictPairs_of_along (o := forgetKept r l) (hA := hA) (Z := moduleOutputs)
    (hB := hB) (hρ := rfl) (hσ := rfl) (Y := RootTuple.single u)
    (isPointEquivalence_forgetKept L l) hAB h₁'
  have h₃' := isIso_restrictPairs_along (o := keptOfPair q hq id) (Z := moduleOutputs)
    (hA := fun m => hB ((rootedCurveTransport L (keptOfPair q hq id)).map m)) (hB := hB)
    (hρ := rfl) (hσ := rfl) (fun _ h => h) h₂'
  exact isIso_joinedAction hG hM hR₁ hR₂ (pairJoin q hq) hv
    (w := ModuleOperation.toOperation.map (keptOfPair q hq id) ≫ u) (Category.comp_id _) h₁ h₂
    (hB := fun m => hB ((rootedCurveTransport L (keptOfPair q hq id)).map m)) (fun _ h => ⟨_, h.1,
      ⟨(firstAloneHom L q hq id).toNatTrans.app _⟩⟩) h₃'

variable {a₁ : T₁ ⟶ K₁} {a₂ : T₂ ⟶ K₂} {b₁ : T₁ ⟶ S₁} {b₂ : T₂ ⟶ S₂} (h : c.Commutes κ a₁ a₂)
  (h' : c.Commutes ν b₁ b₂) (ha₁ : P₁.IsStronglyCocartesian (keepFirst n r) a₁)
  (ha₂ : P₂.IsStronglyCocartesian (keepFirst n r) a₂)
  (hb₁ : P₁.IsStronglyCocartesian (actFirstMap n r).points b₁)
  (hb₂ : P₂.IsStronglyCocartesian (actFirstMap n r).points b₂)
  (hκ : κ.IsIsoLosing hG hM W w₁) (hν : ν.IsIsoLosing hG hM W w₂)

include h h' ha₁ ha₂ hb₁ hb₂ hκ hν

/-- Comparisons of two colours, on the chains for which each of them loses a given degree. -/
theorem isIso_letters_losesTurn (h₁ h₂) :
    IsIso ((restrictImaged (restrictPairsι i hG hM (losesTurn L q hq W w₁ w₂)
      losesTurn.of_hom)).map (c.letters (pairJoin q hq) h₁ h₂)) := by
  refine (c.app (X := ⟨(pairObject n r).points, 0⟩) h₁ h₂).isIso_restrict_of_single
    hR₁.keepsSelections hR₂.keepsSelections (ρ := (joinedAction (pairJoin q hq)).toOperationObj) rfl
    _ rfl rfl fun p => ?_
  have key {j : Fin (ModuleFibre.withModule.{u + 1} (pairObject n r).points 0).positions}
      {v : (joinedAction (pairJoin q hq)).toOperationObj ⟶
        Operation.identity (ModuleFibre.withModule.{u + 1} (pairObject n r).points 0) j}
      (hv : v.pre = 𝟙 _) (hj : positionsMap (PlainOperator.besideModule.map (pairJoin.{u} q hq)) j =
        some (Fin.castAdd _ (0 : Fin 1))) :
      IsIso ((restrictImaged (restrictPairsι i hG hM (losesTurn L q hq W w₁ w₂)
        losesTurn.of_hom)).map ((c.app (X := ⟨(pairObject n r).points, 0⟩) h₁ h₂).app
          (ρ := (joinedAction (pairJoin q hq)).toOperationObj) rfl (RootTuple.single v) rfl
            rfl)) := by
    induction j using Fin.addCases with
    | left a =>
      obtain rfl | rfl : a = (0 : Fin 2) ∨ a = (1 : Fin 2) :=
        (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) a
      · exact isIso_firstOfPair hG hM hR₁ hR₂ q hq h ha₁ ha₂ hκ hv h₁ h₂
      · exact isIso_secondOfPair hG hM hR₁ hR₂ q hq h' hb₁ hb₂ hν hv h₁ h₂
    | right a =>
      obtain rfl : a = Fin.last _ := Subsingleton.elim (α := Fin 1) _ _
      have e := Option.some_injective _ ((ModuleOperation.positionsMap_modulePosition
        (PlainOperator.toHecke.map (PlainOperator.besideModule.map (pairJoin q hq)))).symm.trans hj)
      exact absurd (congrArg Fin.val e : (1 : ℕ) = 0) Nat.one_ne_zero
  exact key (Category.comp_id _) (PartTuple.position_mem_ofSet p)

/-- **Comparisons of two colours** are isomorphisms on the chains that lose given degrees in turn if
those of both colours are on the chains that lose theirs. -/
theorem _root_.SatakeTheory.MainEquivalence.ColourComparison.isIso_restrict_letters (h₁ h₂) :
    IsIso ((restrictImaged (restrictPairsOverι i hG hM (toOneStep (pairJoin q hq))
      (losesTurn L q hq W w₁ w₂) losesTurn.of_hom (losesStep L t W (w₁ + w₂))
        losesStep.of_hom)).map (c.letters (pairJoin q hq) h₁ h₂)) :=
  isIso_restrict_of_le (hS := inducedOver.of_hom (i := i) (hG := hG) (hM := hM)
      (o := toOneStep (pairJoin q hq)) losesTurn.of_hom losesStep.of_hom)
    (hT := fun m => losesTurn.of_hom ((imagedCurve i hG hM _).map m)) (fun _ h => h.1)
    (isIso_letters_losesTurn hG hM hR₁ hR₂ q hq h h' ha₁ ha₂ hb₁ hb₂ hκ hν h₁ h₂)

end MainEquivalence

end
