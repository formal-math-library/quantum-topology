import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ActingClasses
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LosingSteps

/-!
# Classes of two colours that act in turn

Two colours act on the module in turn.  Each is read at its own chains; the class of their tensor
product is the product of the inverse images of the two classes.

## Main results

* `SatakeTheory.MainEquivalence.isClassOf_first`, `SatakeTheory.MainEquivalence.isClassOf_second`: each
  of the two colours, read at the chains of the pair.
* `SatakeTheory.MainEquivalence.toSkeleton_pair`: their tensor product.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry LanglandsStatement LanglandsSpectral
  LanglandsStatement.HeckeActionOperad SatakeTheory.CoarseFunctor LanglandsTheory
open CategoryTheory.Functor (BaseChange)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (SheafClasses pullbackClass)
open InfinityCat.Operators (IsUniversalArrow)
open LanglandsTheory.HeckeSteps (IsKeptColour)
open SatakeTheory.ModuleFibre (mapOperation colourAction)
open SatakeTheory.Tori (pullbackClass_deRhamMap_comp pullbackClass_eq_of_natTrans)
open _root_.MainEquivalence (toJointAction)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- Nothing changes the colours. -/
theorem isKeptColour_id {A : PlainOperator.{u}} (j : Fin A.points.index.card) :
    IsKeptColour (𝟙 A) j :=
  ⟨j, fun _ => ⟨fun h => Option.some_injective _ h, fun h => congrArg some h⟩, rfl, rfl,
    Function.bijective_id, fun _ _ h => h⟩

/-- The first of two colours is kept. -/
theorem keepsLetter_keepFirst (n r : ℕ) : KeepsLetter (keepFirst.{u} n r) (0 : Fin 2) where
  index_eq_some (j : Fin 2) := match j with
    | 0 => ⟨fun _ => rfl, fun _ => rfl⟩
    | 1 => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  bijective _ := Function.bijective_id

/-- The second of two colours is kept. -/
theorem keepsLetter_actFirstMap (n r : ℕ) :
    KeepsLetter (actFirstMap.{u} n r).points (1 : Fin 2) where
  index_eq_some (j : Fin 2) := match j with
    | 0 => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
    | 1 => ⟨fun _ => rfl, fun _ => rfl⟩
  bijective _ := Function.bijective_id

variable {k : Type u} [Field k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {R : ColourReadings hlift hfac P}
  (hR : R.IsRead) [CharZero k] {U : ModuleOperation.{u + 1} → ClassicalPrestack k}
  (Φ : ∀ ρ : ModuleOperation.{u + 1}, (imagedPrestack q hlift hfac
    (ModuleOperation.toOperation.obj ρ)).toBasedCategory ⥤ᵇ (U ρ).toBasedCategory)
  (t : ∀ {ρ σ : ModuleOperation.{u + 1}} (_ : ρ ⟶ σ),
    (U ρ).toBasedCategory ⥤ᵇ (U σ).toBasedCategory)
  (α : ∀ {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ), Nonempty ((Φ ρ).comp (t o) ⟶
    (imagedAlong (ModuleOperation.toOperation.map o)).comp (Φ σ)))
variable {n r m s : ℕ} (c : Fin (n + r + 1 + 1) → Fin (m + 1)) (hc : Function.Surjective c)
  (e : Fin (m + 1) → Fin s) {T K₁ K₂ : 𝒳} (hT : P.obj T = (pairObject.{u + 1} n r).points)
  (hK₁ : P.obj K₁ = (heckeObject n).points) (hK₂ : P.obj K₂ = (heckeObject r).points)
  {a₁ : T ⟶ K₁} (ha₁ : P.IsStronglyCocartesian (keepFirst n r) a₁)
  {a₂ : T ⟶ K₂} (ha₂ : P.IsStronglyCocartesian (actFirstMap n r).points a₂)

include α hR ha₂ in
/-- **The second colour** acts at its own chains. -/
theorem isClassOf_second {f : SheafClasses (U (mapOperation
      (colourAction r (e ∘ c ∘ rightLabel n r)))).deRham}
    (h : IsClassOf (Φ _) (R.acting (A := ⟨_, s⟩) (colourAction r (e ∘ c ∘ rightLabel n r))
      (i := (0 : Fin 1)) rfl hK₂) f) (hi) :
    IsClassOf (Φ (jointAction (pairJoin c hc) e)) (R.acting (A := ⟨(pairObject n r).points, s⟩)
      (joinBeside (pairJoin c hc) s ≫ colourAction m e) (i := (1 : Fin 2)) hi hT)
        (pullbackClass (deRhamMap (t (secondOfPair c hc e))) f) :=
  isClassOf_acting hR (secondOfPair c hc e) (A := ⟨(pairObject n r).points, s⟩)
    (A' := ⟨(heckeObject r).points, s⟩) (g := actBeside r (e ∘ c ∘ leftLabel n r))
    rfl (KeepsLetter.isKeptColour (keepsLetter_actFirstMap n r)) rfl hi rfl hT hK₂ ha₂ Φ t α h

variable (hΦ : ∀ ρ, IsPointEquivalence (Φ ρ))

section First

variable {F : (U (jointAction (pairJoin c hc) e)).toBasedCategory ⥤ᵇ
    (U (jointAction (keepFirst n r) (e ∘ c ∘ leftLabel n r))).toBasedCategory}
  (β : F.comp (t (forgetKept r (e ∘ c ∘ leftLabel n r))) ⟶ t (keptOfPair c hc e))

include α hR hΦ β ha₁ in
/-- **The first colour** acts at its own chains. -/
theorem isClassOf_first {f : SheafClasses (U (mapOperation
      (colourAction n (e ∘ c ∘ leftLabel n r)))).deRham}
    (h : IsClassOf (Φ _) (R.acting (A := ⟨_, s⟩) (colourAction n (e ∘ c ∘ leftLabel n r))
      (i := (0 : Fin 1)) rfl hK₁) f) (hi) :
    IsClassOf (Φ (jointAction (pairJoin c hc) e)) (R.acting (A := ⟨(pairObject n r).points, s⟩)
      (joinBeside (pairJoin c hc) s ≫ colourAction m e) (i := (0 : Fin 2)) hi hT)
        (pullbackClass (deRhamMap (F.comp (t (toJoinAction (keepFirst n r) _)))) f) := by
  let l := e ∘ c ∘ leftLabel n r
  let A : PlainOperator.{u + 1} := ⟨(pairObject n r).points, s⟩
  have hT' : P.IsStronglyCocartesian (PlainOperator.colours.map (𝟙 A)) (𝟙 T) :=
    @Functor.IsStronglyCocartesian.of_isIso _ _ _ _ P _ _ _ _ _ (𝟙 T)
      ((PlainOperator.colours.map_id A).symm ▸ IsHomLift.id hT) inferInstance
  have hi' : ((joinBeside (keepFirst.{u + 1} n r) s ≫ colourAction n l).act (0 : Fin 2)).isSome :=
    (congrArg Option.isSome (compAct_of_index (joinBeside (keepFirst n r) s) (colourAction n l)
      (a := (0 : Fin 2)) (b := (0 : Fin 1)) rfl)).trans rfl
  obtain ⟨g, hg⟩ := exists_isClassOf (hΦ (mapOperation (actBeside r l)))
    (R.acting_index (A := A) (actBeside r l) (i := (0 : Fin 2)) rfl hT)
  have hk : IsKeptColour (𝟙 A) (0 : Fin 2) := isKeptColour_id _
  have h₁ := isClassOf_acting hR (forgetKept r l) (A := A) (A' := A) (g := 𝟙 A) (i := (0 : Fin 2))
    (j := (0 : Fin 2)) rfl hk rfl hi' rfl hT hT hT' Φ t α hg
  have h₂ := isClassOf_acting hR (toJoinAction (keepFirst n r) l) (A := A)
    (A' := ⟨(heckeObject n).points, s⟩) (g := (PlainOperator.besideLabels s).map (keepFirst n r))
    (i := (0 : Fin 2)) (j := (0 : Fin 1)) rfl (KeepsLetter.isKeptColour (keepsLetter_keepFirst n r))
    rfl hi' rfl hT hK₁ ha₁ Φ t α h
  have h₃ := isClassOf_acting hR (keptOfPair c hc e) (A := A) (A' := A) (g := 𝟙 A)
    (i := (0 : Fin 2)) (j := (0 : Fin 2)) rfl hk rfl hi rfl hT hT hT' Φ t α hg
  have e₁ := h₁.unique (hΦ _) h₂
  rw [pullbackClass_deRhamMap_comp, ← e₁, ← pullbackClass_deRhamMap_comp,
    pullbackClass_eq_of_natTrans β]
  exact h₃

end First

variable {F : (U (jointAction (pairJoin c hc) id)).toBasedCategory ⥤ᵇ
    (U (jointAction (keepFirst n r) (id ∘ c ∘ leftLabel n r))).toBasedCategory}
  (β : F.comp (t (forgetKept r (id ∘ c ∘ leftLabel n r))) ⟶ t (keptOfPair c hc id))

include hR α hΦ β ha₁ ha₂ in
/-- **Two colours that act in turn** have the product of their classes. -/
theorem toSkeleton_pair {f : SheafClasses (U (mapOperation
      (colourAction n (id ∘ c ∘ leftLabel n r)))).deRham}
    (h : IsClassOf (Φ _) (R.acting (A := ⟨_, m + 1⟩) (colourAction n (id ∘ c ∘ leftLabel n r))
      (i := (0 : Fin 1)) rfl hK₁) f)
    {f' : SheafClasses (U (mapOperation (colourAction r (id ∘ c ∘ rightLabel n r)))).deRham}
    (h' : IsClassOf (Φ _) (R.acting (A := ⟨_, m + 1⟩) (colourAction r (id ∘ c ∘ rightLabel n r))
      (i := (0 : Fin 1)) rfl hK₂) f')
    {M : sheafColours (imagedPrestack q hlift hfac
      (joinedAction (pairJoin c hc)).toOperationObj).deRham}
    {x : R.letters hT (pairJoin c hc) ⟶ ((valueColours _).obj M).1}
    (hx : IsUniversalArrow (valuePositions _) x)
    (hx' : (valuePositions _).IsHomLift ((RootTuple.part _).map
      ((RootTuple.along (toJoined (pairJoin c hc))).map
        (RootTuple.operation (joinedColours (pairJoin c hc))))) x) :
    toSkeleton M = pullbackClass (deRhamMap (Φ (joinedAction (pairJoin c hc))))
      (pullbackClass (deRhamMap (t (toJointAction (pairJoin c hc))))
        (pullbackClass (deRhamMap (F.comp (t (toJoinAction (keepFirst n r) _)))) f *
          pullbackClass (deRhamMap (t (secondOfPair c hc id))) f')) := by
  let s := pairJoin.{u} c hc
  let A : PlainOperator.{u + 1} := ⟨(pairObject n r).points, 0⟩
  let A' : PlainOperator.{u + 1} := ⟨(pairObject n r).points, m + 1⟩
  let g : A ⟶ A' := ModuleFibre.relabelModule (pairObject n r).points Fin.elim0
  have hs (i : Fin 2) : s.index i = some (0 : Fin 1) := match i with
    | 0 => rfl
    | 1 => rfl
  have hT' : P.IsStronglyCocartesian (PlainOperator.colours.map g) (𝟙 T) :=
    @Functor.IsStronglyCocartesian.of_isIso _ _ _ _ P _ _ _ _ _ (𝟙 T) (IsHomLift.id hT)
      inferInstance
  have hg (i : Fin 2) : IsKeptColour g i :=
    isKeptColour_relabelModule (P := (pairObject.{u + 1} n r).points) Fin.elim0 i
  have hi (i : Fin 2) : ((joinedAction s).hom.act i).isSome :=
    (congrArg Option.isSome (compAct_of_index
      (PlainOperator.toHecke.map (PlainOperator.besideModule.map s)) (heckeMap m) (a := i)
      (b := (0 : Fin 1)) (hs i))).trans rfl
  have hj (i : Fin 2) : ((joinBeside s (m + 1) ≫ colourAction m id).act i).isSome :=
    (congrArg Option.isSome (compAct_of_index (joinBeside s (m + 1)) (colourAction m id) (a := i)
      (b := (0 : Fin 1)) (hs i))).trans rfl
  have h₀ := isClassOf_acting hR (toJointAction s) (A := A) (A' := A') (g := g) (i := (0 : Fin 2))
    (j := (0 : Fin 2)) rfl (hg 0) rfl (hi 0) (hj 0) hT hT hT' Φ t α
      (isClassOf_first hR Φ t α c hc id hT hK₁ ha₁ hΦ β h _)
  have h₁ := isClassOf_acting hR (toJointAction s) (A := A) (A' := A') (g := g) (i := (1 : Fin 2))
    (j := (1 : Fin 2)) rfl (hg 1) rfl (hi 1) (hj 1) hT hT hT' Φ t α
      (isClassOf_second hR Φ t α c hc id hT hK₂ ha₂ h' _)
  have hC (i : Fin 2) : i = 0 ∨ i = 1 := by omega
  rw [map_mul]
  exact toSkeleton_letters (s := s) hR.keepsSelections hs (i := (0 : Fin 2)) (j := (1 : Fin 2))
    Fin.zero_ne_one hC hT h₀ h₁ hx hx'

end SatakeTheory.MainEquivalence

end
