import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ComparedProducts
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LosingTurns

/-!
# Products of comparisons on the chains that lose given degrees

Two colours act in turn, and comparisons of them are isomorphisms where each one loses a given
degree.  If the product of the colours is universal there, the comparison of the products is an
isomorphism on the chains that lose the sum of the degrees.

## Main definitions and results

* `SatakeTheory.MainEquivalence.ColourReadings.IsUniversalLosing`: products that are universal where
  given degrees are lost.
* `SatakeTheory.MainEquivalence.ColourComparison.isIsoLosing_of_turn`: two colours that act in turn.
* `SatakeTheory.MainEquivalence.ColourComparison.IsProduct.isIsoLosing`: products of comparisons of
  sheaves with the same labels.
-/

noncomputable section

universe v₂ u₂ u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra DerivedGeometry
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory Opposite
  SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre SatakeTheory.Tori SatakeTheory.MainEquivalence
  SatakeTheory.CoarseFunctor LanglandsStatement.HeckeActionOperad InfinityCat MonoidalCategory

namespace SatakeTheory.MainEquivalence

open NewLabels _root_.MainEquivalence

/-- Two colours with the same labels have these labels together. -/
abbrev sameLabels (n : ℕ) (i : Fin (n + n + 1 + 1)) : Fin (n + 1) :=
  Sum.elim id id ((unionLabels n n).symm i)

/-- All labels are there. -/
theorem surjective_sameLabels (n : ℕ) : Function.Surjective (sameLabels n) := fun i =>
  ⟨unionLabels n n (.inr i), congrArg (Sum.elim id id) (Equiv.symm_apply_apply _ (.inr i))⟩

/-- Colours with as many labels. -/
theorem eq_of_heckeObject_eq {n m : ℕ}
    (h : (heckeObject.{u} n).points = (heckeObject m).points) : n = m := by
  have key : ∀ {C D : FactorisationOperad.{u}} (_ : C = D) (a : Fin C.index.card)
      (b : Fin D.index.card), C.index.card = 1 →
        (C.colour a).size = (D.colour b).size := by
    rintro C _ rfl a b hc
    have : Subsingleton (Fin C.index.card) := hc ▸ inferInstance
    rw [Subsingleton.elim a b]
  exact key h (0 : Fin 1) (0 : Fin 1) rfl

namespace ColourComparison

section General

variable {k : Type u} [Field k] [CharZero k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳₁ 𝒳₂ : Type*} [Category* 𝒳₁] [Category* 𝒳₂] {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}}
  {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}} {R₁ : ColourReadings hlift hfac P₁}
  {R₂ : ColourReadings hlift hfac P₂} {C : FactorisationOperad.{u + 1}} {n : ℕ}
  {s : C ⟶ (heckeObject n).points} {T₁ K₁ : 𝒳₁} {T₂ K₂ : 𝒳₂} {U V : ClassicalPrestack k}
  {j : U.toBasedCategory ⥤ᵇ
    (imagedPrestack q hlift hfac (joinedAction s).toOperationObj).toBasedCategory}
  {t : V.toBasedCategory ⥤ᵇ
    (imagedPrestack q hlift hfac (mapOperation (heckeMap n)).toOperationObj).toBasedCategory}
  {r : U.toBasedCategory ⥤ᵇ V.toBasedCategory}
  {w : j.comp (imagedAlong (ModuleOperation.toOperation.map (toOneStep s))) = r.comp t}

/-- **Products of comparisons on a part.**  Let products of colours be universal on a part of the
chains.  Comparisons whose sheaves are isomorphisms there have products that are so, too. -/
theorem Commutes.isIso_restrict_letter {c : ColourComparison R₁ R₂ T₁ T₂}
    {d : ColourComparison R₁ R₂ K₁ K₂} {a₁ : T₁ ⟶ K₁} {a₂ : T₂ ⟶ K₂} (h : c.Commutes d a₁ a₂)
    {h₁ : P₁.obj T₁ = C} {h₂ : P₂.obj T₂ = C} {h₁' : P₁.obj K₁ = (heckeObject n).points}
    {h₂' : P₂.obj K₂ = (heckeObject n).points} {e₁ : P₁.IsHomLift s a₁} {e₂ : P₂.IsHomLift s a₂}
    (u₁ : IsUniversalOn w ((RootTuple.part _).map ((RootTuple.along (toJoined s)).map
      (RootTuple.operation (joinedColours s)))) (R₁.joined h₁ h₁' e₁))
    (u₂ : IsUniversalOn w ((RootTuple.part _).map ((RootTuple.along (toJoined s)).map
      (RootTuple.operation (joinedColours s)))) (R₂.joined h₂ h₂' e₂))
    (hc : IsIso ((restrictImaged j).map (c.letters s h₁ h₂))) :
    IsIso ((restrictImaged t).map (d.letter h₁' h₂')) := by
  have l := (c.app (X := ⟨_, 0⟩) h₁ h₂).isHomLift (ρ := (joinedAction s).toOperationObj) rfl
    ((RootTuple.along (toJoined s)).obj (RootTuple.inputs (joinedColours s))) rfl rfl
  have l' := (d.app (X := ⟨_, 0⟩) h₁' h₂').isHomLift
    (ρ := (mapOperation (heckeMap n)).toOperationObj) rfl
      (RootTuple.single (toActingColour (heckeMap n) (i := (0 : Fin 1)) rfl)) rfl rfl
  exact u₁.isIso_restrict u₂ (R₁.isHomLift_joined h₁ h₁' e₁) (R₂.isHomLift_joined h₂ h₂' e₂) l hc l'
    (h.joined_comp_map h₁ h₂ h₁' h₂' e₁ e₂)

end General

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
    (InducedPair.existsUnique_factor (i := i) hG hM) P₂}
  (hE : ∀ {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ), IsNodeBijective o →
    (pullImaged (hlift := InducedPair.exists_isHomLift (i := i) hG hM)
      (hfac := InducedPair.existsUnique_factor (i := i) hG hM)
        (ModuleOperation.toOperation.map o)).IsEquivalence)
  (hR₁ : R₁.IsRead) (hR₂ : R₂.IsRead) (hP₁ : SplitsColours P₁) (hP₂ : SplitsColours P₂)
  {W₁ W₂ : Prestack k} {𝒜 : Prestack k → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}
  {K₁ : SheafColours P₁ F (labelledSpreads X W₁) (firstLabels X W₁) (secondLabels X W₁)}
  {K₂ : SheafColours P₂ F (labelledSpreads X W₂) (firstLabels X W₂) (secondLabels X W₂)} {n : ℕ}
  {A₁ B₁ : 𝒜 ((labelledSpreads X W₁).obj (op ⟨n, Fin.elim0⟩))}
  {A₂ B₂ : 𝒜 ((labelledSpreads X W₂).obj (op ⟨n, Fin.elim0⟩))}
  {c : SheafComparison R₁ R₂ K₁ K₂ A₁ A₂} {c' : SheafComparison R₁ R₂ K₁ K₂ B₁ B₂} {d}
  {W : FDComod.{u, u} k H₁} {v w : ℤ}


/-- **The product of two colours is universal where given degrees are lost.** -/
abbrev _root_.SatakeTheory.MainEquivalence.ColourReadings.IsUniversalLosing {𝒳 : Type*} [Category* 𝒳]
    {P : 𝒳 ⥤ FactorisationOperad.{u + 1}}
    (R : ColourReadings (InducedPair.exists_isHomLift (i := i) hG hM)
      (InducedPair.existsUnique_factor (i := i) hG hM) P) {n r t : ℕ}
    (q : Fin (n + r + 1 + 1) → Fin (t + 1)) (hq : Function.Surjective q) (W : FDComod.{u, u} k H₁)
    (v w : ℤ) {T K : 𝒳} (hT : P.obj T = (pairObject n r).points)
    (hK : P.obj K = (heckeObject t).points) {a : T ⟶ K} (ha : P.IsHomLift (pairJoin q hq) a) :
    Prop :=
  IsUniversalOn (restrictPairsOverι_comp i hG hM (toOneStep (pairJoin q hq))
      (losesTurn L q hq W v w) losesTurn.of_hom (losesStep L t W (v + w)) losesStep.of_hom)
    ((RootTuple.part _).map ((RootTuple.along (toJoined (pairJoin q hq))).map
      (RootTuple.operation (joinedColours (pairJoin q hq))))) (R.joined hT hK ha)

section Turns

variable {T₁ K₁ S₁ J₁ : 𝒳₁} {T₂ K₂ S₂ J₂ : 𝒳₂} {n r t : ℕ} {q : Fin (n + r + 1 + 1) → Fin (t + 1)}
  {hq : Function.Surjective q} {p : ColourComparison R₁ R₂ T₁ T₂} {κ : ColourComparison R₁ R₂ K₁ K₂}
  {ν : ColourComparison R₁ R₂ S₁ S₂} {δ : ColourComparison R₁ R₂ J₁ J₂}

include hR₁ hR₂ in
/-- **Comparisons of colours that act in turn.**  If the comparisons of the colours are isomorphisms
where given degrees are lost, that of their product is one where the sum of the degrees is lost. -/
theorem isIsoLosing_of_turn {a₁ : T₁ ⟶ K₁} {a₂ : T₂ ⟶ K₂} {b₁ : T₁ ⟶ S₁} {b₂ : T₂ ⟶ S₂}
    {j₁ : T₁ ⟶ J₁} {j₂ : T₂ ⟶ J₂} (h : p.Commutes κ a₁ a₂) (h' : p.Commutes ν b₁ b₂)
    (hδ : p.Commutes δ j₁ j₂) (ha₁ : P₁.IsStronglyCocartesian (keepFirst n r) a₁)
    (ha₂ : P₂.IsStronglyCocartesian (keepFirst n r) a₂)
    (hb₁ : P₁.IsStronglyCocartesian (actFirstMap n r).points b₁)
    (hb₂ : P₂.IsStronglyCocartesian (actFirstMap n r).points b₂)
    (hκ : κ.IsIsoLosing hG hM W v) (hν : ν.IsIsoLosing hG hM W w) {h₁ h₂ k₁ k₂}
    {e₁ : P₁.IsHomLift (pairJoin q hq) j₁} {e₂ : P₂.IsHomLift (pairJoin q hq) j₂}
    (u₁ : R₁.IsUniversalLosing hG hM q hq W v w h₁ k₁ e₁)
    (u₂ : R₂.IsUniversalLosing hG hM q hq W v w h₂ k₂ e₂) : δ.IsIsoLosing hG hM W (v + w) := by
  have key := Commutes.isIso_restrict_letter (fun {_ _} => hδ) u₁ u₂
    (isIso_restrict_letters hG hM hR₁ hR₂ q hq h h' ha₁ ha₂ hb₁ hb₂ hκ hν h₁ h₂)
  intro m k₁' k₂'
  have e := eq_of_heckeObject_eq (k₁.symm.trans k₁')
  subst e
  exact key

end Turns

include hE hR₁ hR₂ hP₁ hP₂

/-- **Products of comparisons that are isomorphisms where given degrees are lost** are isomorphisms
where the sum of the degrees is lost. -/
theorem IsProduct.isIsoLosing (h : IsProduct c c' d) (hc : c.IsIsoLosing hG hM W v)
    (hc' : c'.IsIsoLosing hG hM W w)
    (u₁ : ∀ {T} {a : T ⟶ (K₁.colour ⟨n, Fin.elim0⟩).obj A₁}
      {b : T ⟶ (K₁.colour ⟨n, Fin.elim0⟩).obj B₁} {t : T ⟶ (K₁.colour _).obj (A₁ ⊗ B₁)} (hT hK)
      (_ : P₁.IsStronglyCocartesian (keepFirst n n) a)
      (_ : P₁.IsStronglyCocartesian (actFirstMap n n).points b)
      (ht : P₁.IsStronglyCocartesian (pairJoin (sameLabels n) (surjective_sameLabels n)) t),
      R₁.IsUniversalLosing hG hM _ (surjective_sameLabels n) W v w hT hK ht.toIsHomLift)
    (u₂ : ∀ {T} {a : T ⟶ (K₂.colour ⟨n, Fin.elim0⟩).obj A₂}
      {b : T ⟶ (K₂.colour ⟨n, Fin.elim0⟩).obj B₂} {t : T ⟶ (K₂.colour _).obj (A₂ ⊗ B₂)} (hT hK)
      (_ : P₂.IsStronglyCocartesian (keepFirst n n) a)
      (_ : P₂.IsStronglyCocartesian (actFirstMap n n).points b)
      (ht : P₂.IsStronglyCocartesian (pairJoin (sameLabels n) (surjective_sameLabels n)) t),
      R₂.IsUniversalLosing hG hM _ (surjective_sameLabels n) W v w hT hK ht.toIsHomLift) :
    d.IsIsoLosing hG hM W (v + w) := by
  obtain ⟨T₁, a₁, b₁, ha₁, hb₁⟩ := hP₁.exists_parts (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)
    (K₁.obj_colour A₁) (K₁.obj_colour B₁)
  obtain ⟨T₂, a₂, b₂, ha₂, hb₂⟩ := hP₂.exists_parts (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)
    (K₂.obj_colour A₂) (K₂.obj_colour B₂)
  obtain ⟨p, ⟨hp, hp'⟩, -⟩ := existsUnique_pair ha₁ hb₁ ha₂ hb₂ c c' hE hR₁ hR₂
  have h₁ : P₁.obj T₁ = (pairObject n n).points :=
    @IsHomLift.domain_eq _ _ _ _ P₁ _ _ _ _ _ _ ha₁.toIsHomLift
  have h₂ : P₂.obj T₂ = (pairObject n n).points :=
    @IsHomLift.domain_eq _ _ _ _ P₂ _ _ _ _ _ _ ha₂.toIsHomLift
  have e₁ : P₁.IsStronglyCocartesian (pairJoin (sameLabels n) (surjective_sameLabels n))
    (K₁.inTurn ha₁ hb₁) := K₁.isStronglyCocartesian_inTurn ha₁ hb₁
  have e₂ : P₂.IsStronglyCocartesian (pairJoin (sameLabels n) (surjective_sameLabels n))
    (K₂.inTurn ha₂ hb₂) := K₂.isStronglyCocartesian_inTurn ha₂ hb₂
  exact fun {_} => isIsoLosing_of_turn hG hM hR₁ hR₂ hp hp'
    (fun {_ _} => h ha₁ hb₁ ha₂ hb₂ hp hp') ha₁ ha₂ hb₁ hb₂ hc hc'
      (u₁ h₁ (K₁.obj_colour _) ha₁ hb₁ e₁) (u₂ h₂ (K₂.obj_colour _) ha₂ hb₂ e₂)

end ColourComparison

end SatakeTheory.MainEquivalence

end
