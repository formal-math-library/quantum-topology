import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ComparedProducts
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.ComparedTurns
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.MergedActions

/-!
# Colours in turn one of which changes nothing

Two colours act on the module in turn.  Let one of them be the unit on a part of the chains where
the other one is seen, and let their product be the tensor product there.  Comparisons of the other
colour are then determined by their product with the identity of the unit.

## Main results

* `SatakeTheory.MainEquivalence.letter_eq_of_second`, `SatakeTheory.MainEquivalence.letter_eq_of_first`:
  the second or the first colour cancels.
* `SatakeTheory.MainEquivalence.ColourComparison.IsProduct.eq_of_second`,
  `SatakeTheory.MainEquivalence.ColourComparison.IsProduct.eq_of_first`: for sheaves with the same
  labels.
-/

universe v₂ u₂ u

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry InfinityCat DerivedGeometry
  LanglandsStatement LanglandsSpectral LanglandsStatement.HeckeActionOperad LanglandsTheory
  SatakeTheory.CoarseFunctor
open InfinityCat.Operators (IsUniversalArrow)
open SatakeTheory.ModuleFibre (mapOperation colourAction relabelModule elimLabels
  elimLabels_comp_leftLabel)
open _root_.MainEquivalence (toJointAction)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- Labels of two colours that are the same. -/
theorem surjective_elimLabels_id (n : ℕ) :
    Function.Surjective (elimLabels (id : Fin (n + 1) → Fin (n + 1)) id) :=
  fun i => ⟨_, congrFun (elimLabels_comp_leftLabel id id) i⟩

/-- Both colours of a pair go to their join. -/
private theorem index_pairJoin {n r m : ℕ} (c : Fin (n + r + 1 + 1) → Fin (m + 1))
    (hc : Function.Surjective c) (x : Fin 2) : (pairJoin.{u} c hc).index x = some (0 : Fin 1) :=
  match x with
  | 0 => rfl
  | 1 => rfl

/-- Both colours of a pair act. -/
theorem isSome_act_joinedAction {n r m : ℕ} (c : Fin (n + r + 1 + 1) → Fin (m + 1))
    (hc : Function.Surjective c) (x : Fin 2) :
    ((joinedAction (pairJoin.{u} c hc)).hom.act x).isSome :=
  (congrArg Option.isSome (compAct_of_index
    (PlainOperator.toHecke.map (PlainOperator.besideModule.map (pairJoin c hc))) (heckeMap m)
      (a := x) (b := (0 : Fin 1)) (index_pairJoin c hc x))).trans rfl

section Letters

variable {k : Type u} [Field k] [CharZero k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳₁ 𝒳₂ : Type*} [Category* 𝒳₁] [Category* 𝒳₂] {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}}
  {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}} {R₁ : ColourReadings hlift hfac P₁}
  {R₂ : ColourReadings hlift hfac P₂} (hR₁ : R₁.IsRead) (hR₂ : R₂.IsRead)
  {n r m : ℕ} {c : Fin (n + r + 1 + 1) → Fin (m + 1)} {hc : Function.Surjective c}
  {T₁ K₁ V₁ D₁ : 𝒳₁} {T₂ K₂ V₂ D₂ : 𝒳₂} {hT₁ : P₁.obj T₁ = (pairObject.{u + 1} n r).points}
  {hT₂ : P₂.obj T₂ = (pairObject.{u + 1} n r).points} {hK₁ : P₁.obj K₁ = (heckeObject n).points}
  {hK₂ : P₂.obj K₂ = (heckeObject n).points} {hV₁ : P₁.obj V₁ = (heckeObject r).points}
  {hV₂ : P₂.obj V₂ = (heckeObject r).points} (hD₁ : P₁.obj D₁ = (heckeObject m).points)
  {hD₂ : P₂.obj D₂ = (heckeObject m).points} {a₁ : T₁ ⟶ K₁} {a₂ : T₂ ⟶ K₂}
  (ha₁ : P₁.IsStronglyCocartesian (keepFirst n r) a₁)
  (ha₂ : P₂.IsStronglyCocartesian (keepFirst n r) a₂) {b₁ : T₁ ⟶ V₁} {b₂ : T₂ ⟶ V₂}
  (hb₁ : P₁.IsStronglyCocartesian (actFirstMap n r).points b₁)
  (hb₂ : P₂.IsStronglyCocartesian (actFirstMap n r).points b₂) {d₁ : T₁ ⟶ D₁} {d₂ : T₂ ⟶ D₂}
  (hd₁ : P₁.IsHomLift (pairJoin c hc) d₁) {hd₂ : P₂.IsHomLift (pairJoin c hc) d₂}
  {p p' : ColourComparison R₁ R₂ T₁ T₂} {κ κ' : ColourComparison R₁ R₂ K₁ K₂}
  {ν ν' : ColourComparison R₁ R₂ V₁ V₂} {μ : ColourComparison R₁ R₂ D₁ D₂}
  (h : p.Commutes μ d₁ d₂) (h' : p'.Commutes μ d₁ d₂) {U : ClassicalPrestack k}

include hR₁ hR₂ hD₁ ha₁ ha₂ hb₁ hb₂ hd₁ h h'

/-- **The second colour cancels** if it is the unit on a part of the chains where the first one is
seen. -/
theorem letter_eq_of_second (h₁ : p.Commutes κ a₁ a₂) (h₁' : p'.Commutes κ' a₁ a₂)
    (h₂ : p.Commutes ν b₁ b₂) (h₂' : p'.Commutes ν b₁ b₂)
    (hν : IsIso (ν.acting (A := ⟨_, m + 1⟩) (colourAction r (id ∘ c ∘ rightLabel n r))
      (i := (0 : Fin 1)) rfl hV₁ hV₂))
    {j : (imagedPrestack q hlift hfac (mapOperation (heckeMap n)).toOperationObj).toBasedCategory ⥤ᵇ
      (imagedPrestack q hlift hfac (joinedAction (pairJoin c hc)).toOperationObj).toBasedCategory}
    (hj : IsUniversalArrow (valuePositions _) ((restrictImaged j).map (R₂.joined hT₂ hD₂ hd₂)))
    {ξ : (imagedPrestack q hlift hfac (mapOperation (heckeMap n)).toOperationObj).toBasedCategory ⥤ᵇ
      (imagedPrestack q hlift hfac (jointAction (keepFirst n r)
        (id ∘ c ∘ leftLabel n r)).toOperationObj).toBasedCategory}
    (δ : ξ.comp (imagedAlong (ModuleOperation.toOperation.map (forgetKept r _))) ⟶
      (j.comp (imagedAlong (ModuleOperation.toOperation.map (toJointAction
        (pairJoin c hc))))).comp (imagedAlong (ModuleOperation.toOperation.map
          (keptOfPair c hc id))))
    {o : mapOperation (heckeMap n) ⟶ mapOperation (colourAction n (id ∘ c ∘ leftLabel n r))}
    (ho : o.pre = relabelModule _ Fin.elim0)
    (δ' : ξ.comp (imagedAlong (ModuleOperation.toOperation.map (toJoinAction (keepFirst n r) _))) ⟶
      imagedAlong (ModuleOperation.toOperation.map o))
    {Φ : (imagedPrestack q hlift hfac (mapOperation
      (heckeMap n)).toOperationObj).toBasedCategory ⥤ᵇ U.toBasedCategory}
    (hΦ : IsClassOf Φ ((restrictImaged j).obj (R₁.acting (A := ⟨(pairObject n r).points, 0⟩)
      (joinedAction (pairJoin c hc)).hom (i := (1 : Fin 2)) (isSome_act_joinedAction c hc _)
        hT₁)) 1) : κ.letter hK₁ hK₂ = κ'.letter hK₁ hK₂ := by
  have w := mapsCorrespond_actsSecond hR₁ hR₂ hT₁ hT₂
    (fun x : {x : ColourComparison R₁ R₂ T₁ T₂ // x.Commutes ν b₁ b₂} => x.2) (hK₁ := hV₁)
      (hK₂ := hV₂) hb₁ hb₂ (j := j) (𝟙 _) (isSome_act_joinedAction c hc _)
  have hC (x : Fin 2) : x = 0 ∨ x = 1 := by omega
  have e := ColourComparison.restrict_acting_eq (C := (pairObject n r).points) (s := pairJoin c hc)
    (index_pairJoin c hc) (i := (0 : Fin 2)) (j := (1 : Fin 2)) Fin.zero_ne_one hC (J := j) h h' hT₁
      hT₂ hD₁ hD₂ hd₁ hd₂ hj (hi := isSome_act_joinedAction c hc _)
        (hj := isSome_act_joinedAction c hc _) hR₁.keepsSelections hR₂.keepsSelections
          ((w.eq_iff ⟨p, h₂⟩ ⟨p', h₂'⟩).2 rfl) (w.isIso ⟨p, h₂⟩) hΦ
  have w' := mapsCorrespond_first hR₁ hR₂ hT₁ hT₂ (fun x : {x : ColourComparison R₁ R₂ T₁ T₂ ×
    ColourComparison R₁ R₂ K₁ K₂ // x.1.Commutes x.2 a₁ a₂} => x.2) (hK₁ := hK₁) (hK₂ := hK₂)
      ha₁ ha₂ ho δ δ' (isSome_act_joinedAction c hc _)
  exact (w'.eq_iff ⟨⟨p, κ⟩, h₁⟩ ⟨⟨p', κ'⟩, h₁'⟩).1 e

/-- **The first colour cancels** if it is the unit on a part of the chains where the second one is
seen. -/
theorem letter_eq_of_first (h₁ : p.Commutes κ a₁ a₂) (h₁' : p'.Commutes κ a₁ a₂)
    (h₂ : p.Commutes ν b₁ b₂) (h₂' : p'.Commutes ν' b₁ b₂)
    (hκ : IsIso (κ.acting (A := ⟨_, m + 1⟩) (colourAction n (id ∘ c ∘ leftLabel n r))
      (i := (0 : Fin 1)) rfl hK₁ hK₂))
    {j : (imagedPrestack q hlift hfac (mapOperation (heckeMap r)).toOperationObj).toBasedCategory ⥤ᵇ
      (imagedPrestack q hlift hfac (joinedAction (pairJoin c hc)).toOperationObj).toBasedCategory}
    (hj : IsUniversalArrow (valuePositions _) ((restrictImaged j).map (R₂.joined hT₂ hD₂ hd₂)))
    {ξ : (imagedPrestack q hlift hfac (mapOperation (heckeMap r)).toOperationObj).toBasedCategory ⥤ᵇ
      (imagedPrestack q hlift hfac (jointAction (keepFirst n r)
        (id ∘ c ∘ leftLabel n r)).toOperationObj).toBasedCategory}
    (δ : ξ.comp (imagedAlong (ModuleOperation.toOperation.map (forgetKept r _))) ⟶
      (j.comp (imagedAlong (ModuleOperation.toOperation.map (toJointAction
        (pairJoin c hc))))).comp (imagedAlong (ModuleOperation.toOperation.map
          (keptOfPair c hc id))))
    {o : mapOperation (heckeMap r) ⟶ mapOperation (colourAction r (id ∘ c ∘ rightLabel n r))}
    (ho : o.pre = relabelModule _ Fin.elim0)
    (δ' : (j.comp (imagedAlong (ModuleOperation.toOperation.map (toJointAction
      (pairJoin c hc))))).comp (imagedAlong (ModuleOperation.toOperation.map
        (secondOfPair c hc id))) ⟶ imagedAlong (ModuleOperation.toOperation.map o))
    {Φ : (imagedPrestack q hlift hfac (mapOperation
      (heckeMap r)).toOperationObj).toBasedCategory ⥤ᵇ U.toBasedCategory}
    (hΦ : IsClassOf Φ ((restrictImaged j).obj (R₁.acting (A := ⟨(pairObject n r).points, 0⟩)
      (joinedAction (pairJoin c hc)).hom (i := (0 : Fin 2)) (isSome_act_joinedAction c hc _)
        hT₁)) 1) : ν.letter hV₁ hV₂ = ν'.letter hV₁ hV₂ := by
  have w := mapsCorrespond_actsFirst hR₁ hR₂ hT₁ hT₂
    (fun x : {x : ColourComparison R₁ R₂ T₁ T₂ // x.Commutes κ a₁ a₂} => x.2) (hK₁ := hK₁)
      (hK₂ := hK₂) ha₁ ha₂ (j := j) δ (𝟙 _) (isSome_act_joinedAction c hc _)
  have hC (x : Fin 2) : x = 1 ∨ x = 0 := by omega
  have e := ColourComparison.restrict_acting_eq (C := (pairObject n r).points) (s := pairJoin c hc)
    (index_pairJoin c hc) (i := (1 : Fin 2)) (j := (0 : Fin 2)) Fin.zero_ne_one.symm hC (J := j) h
      h' hT₁ hT₂ hD₁ hD₂ hd₁ hd₂ hj (hi := isSome_act_joinedAction c hc _)
        (hj := isSome_act_joinedAction c hc _) hR₁.keepsSelections hR₂.keepsSelections
          ((w.eq_iff ⟨p, h₁⟩ ⟨p', h₁'⟩).2 rfl) (w.isIso ⟨p, h₁⟩) hΦ
  have w' := mapsCorrespond_second hR₁ hR₂ hT₁ hT₂ (fun x : {x : ColourComparison R₁ R₂ T₁ T₂ ×
    ColourComparison R₁ R₂ V₁ V₂ // x.1.Commutes x.2 b₁ b₂} => x.2) (hK₁ := hV₁) (hK₂ := hV₂)
      hb₁ hb₂ ho δ' (isSome_act_joinedAction c hc _)
  exact (w'.eq_iff ⟨⟨p, ν⟩, h₂⟩ ⟨⟨p', ν'⟩, h₂'⟩).1 e

end Letters

namespace ColourComparison

variable {k : Type u} [Field k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {R : ColourReadings hlift hfac P}

/-- The comparison of a colour with itself is invertible where it acts. -/
theorem isIso_acting_ofHom_id {K : 𝒳} {f : K ⟶ K} {C} (hf : P.IsHomLift (𝟙 C) f) (h : f = 𝟙 K)
    {A : PlainOperator.{u + 1}} {Z : HeckeActionOperad.{u + 1}} (p : A.operator ⟶ Z)
    {i : Fin A.points.index.card} (hi : (p.act i).isSome) (h₁ h₂ : P.obj K = A.points) :
    IsIso ((ofHom (R₁ := R) f hf).acting p hi h₁ h₂) := by
  subst h
  have e : (ofHom (R₁ := R) (𝟙 K) hf).acting p hi h₁ h₂ = 𝟙 _ :=
    (congrArg (R.read _).map (Functor.BaseChange.Hom.ext rfl rfl)).trans ((R.read _).map_id _)
  rw [e]
  infer_instance

variable [CharZero k] (hE : ∀ {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ), IsNodeBijective o →
    (pullImaged (hlift := hlift) (hfac := hfac)
      (ModuleOperation.toOperation.map o)).IsEquivalence)
  (hR : R.IsRead) (hP : SplitsColours P)
  {X : Over (Spec (CommRingCat.of k))} {W : Prestack k} {𝒜 : Prestack k → Type u₂}
  [∀ A, Category.{v₂} (𝒜 A)] [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)]
  {F : TensorPullback 𝒜}
  {K : SheafColours P F (labelledSpreads X W) (firstLabels X W) (secondLabels X W)} {n : ℕ}
  {A B : 𝒜 ((labelledSpreads X W).obj (op ⟨n, Fin.elim0⟩))} {c d : SheafComparison R R K K A B}
  {U : ClassicalPrestack k}

include hE in
/-- Comparisons of sheaves are determined by their letters. -/
theorem eq_of_letter_eq (hR : R.IsRead)
    (h : c.letter (K.obj_colour A) (K.obj_colour B) = d.letter (K.obj_colour A) (K.obj_colour B)) :
    c = d :=
  (existsUnique_of_letter hE hR hR (K.obj_colour A) (K.obj_colour B)
    ((d.app (X := ⟨_, 0⟩) (K.obj_colour A) (K.obj_colour B)).isHomLift
      (ρ := (mapOperation (heckeMap n)).toOperationObj) rfl (RootTuple.single (toActingColour
        (heckeMap n) (i := (0 : Fin 1)) rfl)) rfl rfl)).unique h rfl

variable
  {j : (imagedPrestack q hlift hfac (mapOperation (heckeMap n)).toOperationObj).toBasedCategory ⥤ᵇ
    (imagedPrestack q hlift hfac (joinedAction (pairJoin (elimLabels id id)
      (surjective_elimLabels_id n))).toOperationObj).toBasedCategory}
  {ξ : (imagedPrestack q hlift hfac (mapOperation (heckeMap n)).toOperationObj).toBasedCategory ⥤ᵇ
    (imagedPrestack q hlift hfac (jointAction (keepFirst n n)
      (id ∘ elimLabels id id ∘ leftLabel n n)).toOperationObj).toBasedCategory}
  (δ : ξ.comp (imagedAlong (ModuleOperation.toOperation.map (forgetKept n _))) ⟶
    (j.comp (imagedAlong (ModuleOperation.toOperation.map (toJointAction _)))).comp
      (imagedAlong (ModuleOperation.toOperation.map (keptOfPair _ _ id))))
  {Φ : (imagedPrestack q hlift hfac (mapOperation
    (heckeMap n)).toOperationObj).toBasedCategory ⥤ᵇ U.toBasedCategory}

include hE hR hP δ

/-- **The second colour cancels** if it is the unit on a part of the chains where the first one is
seen. -/
theorem IsProduct.eq_of_second {e} (hc : IsProduct c (ofMap _ (𝟙 (𝟙_ _))) e)
    (hd : IsProduct d (ofMap _ (𝟙 (𝟙_ _))) e)
    (hj : ∀ {T : 𝒳} {a : T ⟶ (K.colour ⟨n, Fin.elim0⟩).obj B}
      {b : T ⟶ (K.colour ⟨n, Fin.elim0⟩).obj (𝟙_ _)} (_ : P.IsStronglyCocartesian (keepFirst n n) a)
      (_ : P.IsStronglyCocartesian (actFirstMap n n).points b) {E : 𝒳} {f : T ⟶ E}
      (hf : P.IsStronglyCocartesian (pairJoin (elimLabels id id) (surjective_elimLabels_id n)) f)
      (hT hE), IsUniversalArrow (valuePositions _)
        ((restrictImaged j).map (R.joined hT hE hf.toIsHomLift)))
    {o : mapOperation (heckeMap n) ⟶
      mapOperation (colourAction n (id ∘ elimLabels id id ∘ leftLabel n n))}
    (ho : o.pre = relabelModule _ Fin.elim0)
    (δ' : ξ.comp (imagedAlong (ModuleOperation.toOperation.map (toJoinAction (keepFirst n n) _))) ⟶
      imagedAlong (ModuleOperation.toOperation.map o))
    (hΦ : ∀ {T : 𝒳} {b : T ⟶ (K.colour ⟨n, Fin.elim0⟩).obj (𝟙_ _)}
      (_ : P.IsStronglyCocartesian (actFirstMap n n).points b)
      (hT : P.obj T = (pairObject.{u + 1} n n).points),
        IsClassOf Φ ((restrictImaged j).obj (R.acting (A := ⟨(pairObject n n).points, 0⟩)
          (joinedAction (pairJoin _ _)).hom (i := (1 : Fin 2)) (isSome_act_joinedAction _ _ _)
            hT)) 1) : c = d := by
  obtain ⟨T₁, a₁, b₁, ha₁, hb₁⟩ := hP.exists_parts (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)
    (K.obj_colour A) (K.obj_colour (𝟙_ _))
  obtain ⟨T₂, a₂, b₂, ha₂, hb₂⟩ := hP.exists_parts (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)
    (K.obj_colour B) (K.obj_colour (𝟙_ _))
  obtain ⟨p, ⟨h₁, h₂⟩, -⟩ := existsUnique_pair ha₁ hb₁ ha₂ hb₂ c (ofMap K (𝟙 (𝟙_ _))) hE hR hR
  obtain ⟨p', ⟨h₁', h₂'⟩, -⟩ := existsUnique_pair ha₁ hb₁ ha₂ hb₂ d (ofMap K (𝟙 (𝟙_ _))) hE hR hR
  have hT₁ : P.obj T₁ = (pairObject.{u + 1} n n).points :=
    @IsHomLift.domain_eq _ _ _ _ P _ _ _ _ _ _ ha₁.toIsHomLift
  have hT₂ : P.obj T₂ = (pairObject.{u + 1} n n).points :=
    @IsHomLift.domain_eq _ _ _ _ P _ _ _ _ _ _ ha₂.toIsHomLift
  exact eq_of_letter_eq hE hR (letter_eq_of_second hR hR (c := elimLabels id id)
    (hc := surjective_elimLabels_id n) (hT₁ := hT₁) (hT₂ := hT₂) (hV₁ := K.obj_colour (𝟙_ _))
    (hV₂ := K.obj_colour (𝟙_ _)) (K.obj_colour _) (hD₂ := K.obj_colour _) ha₁ ha₂ hb₁ hb₂
    (K.isStronglyCocartesian_inTurn ha₁ hb₁).toIsHomLift
    (hd₂ := (K.isStronglyCocartesian_inTurn ha₂ hb₂).toIsHomLift) (hc ha₁ hb₁ ha₂ hb₂ h₁ h₂)
    (hd ha₁ hb₁ ha₂ hb₂ h₁' h₂') h₁ h₁' h₂ h₂'
    (isIso_acting_ofHom_id (K.isHomLift_map _) ((K.colour _).map_id _) _ _ _ _)
    (hj ha₂ hb₂ (K.isStronglyCocartesian_inTurn ha₂ hb₂) _ _) δ ho δ' (hΦ hb₁ _))

/-- **The first colour cancels** if it is the unit on a part of the chains where the second one is
seen. -/
theorem IsProduct.eq_of_first {e} (hc : IsProduct (ofMap _ (𝟙 (𝟙_ _))) c e)
    (hd : IsProduct (ofMap _ (𝟙 (𝟙_ _))) d e)
    (hj : ∀ {T : 𝒳} {a : T ⟶ (K.colour ⟨n, Fin.elim0⟩).obj (𝟙_ _)}
      {b : T ⟶ (K.colour ⟨n, Fin.elim0⟩).obj B} (_ : P.IsStronglyCocartesian (keepFirst n n) a)
      (_ : P.IsStronglyCocartesian (actFirstMap n n).points b) {E : 𝒳} {f : T ⟶ E}
      (hf : P.IsStronglyCocartesian (pairJoin (elimLabels id id) (surjective_elimLabels_id n)) f)
      (hT hE), IsUniversalArrow (valuePositions _)
        ((restrictImaged j).map (R.joined hT hE hf.toIsHomLift)))
    {o : mapOperation (heckeMap n) ⟶
      mapOperation (colourAction n (id ∘ elimLabels id id ∘ rightLabel n n))}
    (ho : o.pre = relabelModule _ Fin.elim0)
    (δ' : (j.comp (imagedAlong (ModuleOperation.toOperation.map (toJointAction _)))).comp
      (imagedAlong (ModuleOperation.toOperation.map (secondOfPair _ _ id))) ⟶
        imagedAlong (ModuleOperation.toOperation.map o))
    (hΦ : ∀ {T : 𝒳} {a : T ⟶ (K.colour ⟨n, Fin.elim0⟩).obj (𝟙_ _)}
      (_ : P.IsStronglyCocartesian (keepFirst n n) a)
      (hT : P.obj T = (pairObject.{u + 1} n n).points),
        IsClassOf Φ ((restrictImaged j).obj (R.acting (A := ⟨(pairObject n n).points, 0⟩)
          (joinedAction (pairJoin _ _)).hom (i := (0 : Fin 2)) (isSome_act_joinedAction _ _ _)
            hT)) 1) : c = d := by
  obtain ⟨T₁, a₁, b₁, ha₁, hb₁⟩ := hP.exists_parts (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)
    (K.obj_colour (𝟙_ _)) (K.obj_colour A)
  obtain ⟨T₂, a₂, b₂, ha₂, hb₂⟩ := hP.exists_parts (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)
    (K.obj_colour (𝟙_ _)) (K.obj_colour B)
  obtain ⟨p, ⟨h₁, h₂⟩, -⟩ := existsUnique_pair ha₁ hb₁ ha₂ hb₂ (ofMap K (𝟙 (𝟙_ _))) c hE hR hR
  obtain ⟨p', ⟨h₁', h₂'⟩, -⟩ := existsUnique_pair ha₁ hb₁ ha₂ hb₂ (ofMap K (𝟙 (𝟙_ _))) d hE hR hR
  have hT₁ : P.obj T₁ = (pairObject.{u + 1} n n).points :=
    @IsHomLift.domain_eq _ _ _ _ P _ _ _ _ _ _ ha₁.toIsHomLift
  have hT₂ : P.obj T₂ = (pairObject.{u + 1} n n).points :=
    @IsHomLift.domain_eq _ _ _ _ P _ _ _ _ _ _ ha₂.toIsHomLift
  exact eq_of_letter_eq hE hR (letter_eq_of_first hR hR (c := elimLabels id id)
    (hc := surjective_elimLabels_id n) (hT₁ := hT₁) (hT₂ := hT₂) (hK₁ := K.obj_colour (𝟙_ _))
    (hK₂ := K.obj_colour (𝟙_ _)) (K.obj_colour _) (hD₂ := K.obj_colour _) ha₁ ha₂ hb₁ hb₂
    (K.isStronglyCocartesian_inTurn ha₁ hb₁).toIsHomLift
    (hd₂ := (K.isStronglyCocartesian_inTurn ha₂ hb₂).toIsHomLift) (hc ha₁ hb₁ ha₂ hb₂ h₁ h₂)
    (hd ha₁ hb₁ ha₂ hb₂ h₁' h₂') h₁ h₁' h₂ h₂'
    (isIso_acting_ofHom_id (K.isHomLift_map _) ((K.colour _).map_id _) _ _ _ _)
    (hj ha₂ hb₂ (K.isStronglyCocartesian_inTurn ha₂ hb₂) _ _) δ ho δ' (hΦ ha₁ _))

end ColourComparison

end SatakeTheory.MainEquivalence

end
