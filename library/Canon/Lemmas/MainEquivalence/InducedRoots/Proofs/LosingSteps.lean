import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ColourComparisons
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.ChainDegrees
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.ImagedCurves
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PairChains
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.StrictParts

/-!
# Induced chains of one and of two colours that lose given degrees

Let `M → G` be a map of groups.  The chains for `M` by which one colour acts, together with the
chains that they induce for `G`, have parts on which a given degree is lost.  If two colours act in
turn, the chains for which each of them loses a given degree go to the chains for which their join
loses the sum.

## Main definitions

* `MainEquivalence.toWholeAction`, `MainEquivalence.toJointAction`: colours act at all labels of the
  module.
* `MainEquivalence.losesStep`, `MainEquivalence.losesTurn`: the chains of one and of two colours on
  the curve that lose given degrees.
* `MainEquivalence.restrictPairs`: the induced pairs whose chain for `M` lies in a given part.
* `MainEquivalence.restrictPairsOver`: the same, with a part of the operation in another one, with
  `MainEquivalence.restrictPairsPart`, this part.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra DerivedGeometry
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory
  SatakeTheory.ModuleFibre SatakeTheory.Tori SatakeTheory.MainEquivalence SatakeTheory.CoarseFunctor
  LanglandsStatement.HeckeActionOperad
open DerivedGeometry.ClassicalPrestack (restrictPoints restrictPointsι)

namespace MainEquivalence

section Operations

variable {C : FactorisationOperad.{u + 1}} {n : ℕ}

variable (n) in
/-- The Hecke map as the action of a colour at all labels of the module. -/
def toWholeAction : mapOperation (heckeMap.{u + 1} n) ⟶ mapOperation (colourAction n id) :=
  partOfFac (relabelModule _ Fin.elim0) (colourAction n id) (𝟙 _)
    ((congrArg (relabelModule _ Fin.elim0 ≫ ·) (Category.comp_id _)).trans
      (relabelModule_comp_colourAction n))

/-- Changes of labels and maps of colours commute. -/
theorem relabelModule_comp_ofPoints {P Q : FactorisationOperad.{u}} (f : P ⟶ Q) {s t : ℕ}
    (l : Fin s → Fin t) :
    relabelModule P l ≫ ofPoints f id = ofPoints f id ≫ relabelModule Q l := by
  have h (a) : (ofPoints f id ≫ relabelModule Q l).act a = none := by
    refine Option.not_isSome_iff_eq_none.1 fun ha => ?_
    rcases (isSome_compAct (ofPoints f id) (relabelModule Q l) a).1 ha with h | ⟨_, -, h⟩
    · exact nomatch h
    · exact nomatch h
  refine SatakeTheory.action_hom_ext ((Category.id_comp f).trans (Category.comp_id f).symm)
    (funext fun i => Fin.elim0 i) (fun a => Eq.trans ?_ (h a).symm) rfl
    fun a _ ha => nomatch (congrArg Option.isSome (h a)).symm.trans ha.1
  refine Option.not_isSome_iff_eq_none.1 fun ha => ?_
  rcases (isSome_compAct (relabelModule P l) (ofPoints f id) a).1 ha with h | ⟨_, -, h⟩
  · exact nomatch h
  · exact nomatch h

variable (s : C ⟶ (heckeObject n).points)

/-- Joined colours act at all labels of the module. -/
def toJointAction : joinedAction s ⟶ jointAction s id :=
  partOfFac (relabelModule _ Fin.elim0) (joinBeside s (n + 1) ≫ colourAction n id) (𝟙 _)
    ((congrArg (relabelModule _ Fin.elim0 ≫ ·) (Category.comp_id _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ colourAction n id)
        (relabelModule_comp_ofPoints s Fin.elim0)).trans ((Category.assoc _ _ _).trans
          (congrArg (ofPoints s id ≫ ·) (relabelModule_comp_colourAction n))))))

end Operations

section Step

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (L : StackLine (bunStack X (hopfGroup k H))) (n : ℕ) (W : FDComod.{u, u} k H) (w : ℤ)

/-- The chains of one colour that lose a given degree. -/
abbrev losesStep : ObjectProperty (rootedCurveFibre L (mapOperation (heckeMap n))).obj :=
  (losesDegree L id W w).inverseImage (rootedCurveTransport L (toWholeAction n)).toFunctor

variable {L n W w} in
/-- These chains are closed under maps. -/
theorem losesStep.of_hom {x y : (rootedCurveFibre L (mapOperation (heckeMap n))).obj} (f : x ⟶ y)
    (h : losesStep L n W w x) : losesStep L n W w y :=
  losesDegree.of_hom L id W w ((rootedCurveTransport L (toWholeAction n)).map f) h

end Step

section Turn

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (L : StackLine (bunStack X (hopfGroup k H))) {n r t : ℕ} (q : Fin (n + r + 1 + 1) → Fin (t + 1))
  (hq : Function.Surjective q) (W : FDComod.{u, u} k H) (w₁ w₂ : ℤ)

/-- The chain by which two colours act in turn, at all labels of the module. -/
abbrev turnTransport : (rootedCurveFibre L (joinedAction (pairJoin q hq))).toBasedCategory ⥤ᵇ
    (pairFibre L q hq id).toBasedCategory :=
  rootedCurveTransport L (toJointAction (pairJoin q hq))

/-- The chains of two colours that lose given degrees in turn. -/
abbrev losesTurn : ObjectProperty (rootedCurveFibre L (joinedAction (pairJoin q hq))).obj :=
  fun z => losesDegree L _ W w₁ ((firstOfPair L q hq id).obj ((turnTransport L q hq).obj z)) ∧
    losesDegree L _ W w₂ ((laterOfPair L q hq id).obj ((turnTransport L q hq).obj z))

variable {L q hq W w₁ w₂} in
/-- These chains are closed under maps. -/
theorem losesTurn.of_hom {x y : (rootedCurveFibre L (joinedAction (pairJoin q hq))).obj} (f : x ⟶ y)
    (h : losesTurn L q hq W w₁ w₂ x) : losesTurn L q hq W w₁ w₂ y :=
  ⟨losesDegree.of_hom L _ W w₁ ((firstOfPair L q hq id).map ((turnTransport L q hq).map f)) h.1,
    losesDegree.of_hom L _ W w₂ ((laterOfPair L q hq id).map ((turnTransport L q hq).map f)) h.2⟩

end Turn

section Pairs

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁]
  [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L R : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso (L.tensor (R.tensor R)) (L₂.pullback (bunHopfMap X φ)))
  {χ : RatioFamily.{u, u + 1} L₂} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L}
  {hχ' : IsDetRatio χ'} (hG : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))) {ρ σ : ModuleOperation.{u + 1}}

section In

variable (B : ObjectProperty (rootedCurveFibre L σ).obj)
  (hB : ∀ {x y : (rootedCurveFibre L σ).obj}, (x ⟶ y) → B x → B y)

/-- The induced pairs whose chain for the first group lies in a part of the chains on the curve. -/
abbrev restrictPairs : ClassicalPrestack k :=
  restrictPoints (imagedPairs i hG hM σ) (B.inverseImage (imagedCurve i hG hM σ).toFunctor)
    fun m => hB ((imagedCurve i hG hM σ).map m)

/-- **Their inclusion.** -/
abbrev restrictPairsι :
    (restrictPairs i hG hM B hB).toBasedCategory ⥤ᵇ (imagedPairs i hG hM σ).toBasedCategory :=
  restrictPointsι (imagedPairs i hG hM σ) _ fun m => hB ((imagedCurve i hG hM σ).map m)

end In

variable (o : ρ ⟶ σ) (A : ObjectProperty (rootedCurveFibre L ρ).obj)
  (hA : ∀ {x y : (rootedCurveFibre L ρ).obj}, (x ⟶ y) → A x → A y)
  (B : ObjectProperty (rootedCurveFibre L σ).obj)
  (hB : ∀ {x y : (rootedCurveFibre L σ).obj}, (x ⟶ y) → B x → B y)

/-- Parts of induced pairs. -/
abbrev imagedPairsPart :
    (imagedPairs i hG hM ρ).toBasedCategory ⥤ᵇ (imagedPairs i hG hM σ).toBasedCategory :=
  imagedAlong (hlift := InducedPair.exists_isHomLift hG hM)
    (hfac := InducedPair.existsUnique_factor hG hM) (ModuleOperation.toOperation.map o)

/-- The induced pairs whose chain for the first group lies in a part, and whose part in another
one. -/
abbrev inducedOver : ObjectProperty (imagedPairs i hG hM ρ).obj := fun z =>
  A ((imagedCurve i hG hM ρ).obj z) ∧
    B ((imagedCurve i hG hM σ).obj ((imagedPairsPart i hG hM o).obj z))

include hA hB in
variable {i hG hM o A B} in
/-- These pairs are closed under maps. -/
theorem inducedOver.of_hom {x y} (m : x ⟶ y) (h : inducedOver i hG hM o A B x) :
    inducedOver i hG hM o A B y :=
  ⟨hA ((imagedCurve i hG hM ρ).map m) h.1,
    hB ((imagedCurve i hG hM σ).map ((imagedPairsPart i hG hM o).map m)) h.2⟩

/-- The prestack of these pairs. -/
abbrev restrictPairsOver : ClassicalPrestack k :=
  restrictPoints (imagedPairs i hG hM ρ) (inducedOver i hG hM o A B) (inducedOver.of_hom hA hB)

/-- **Their inclusion.** -/
abbrev restrictPairsOverι : (restrictPairsOver i hG hM o A hA B hB).toBasedCategory ⥤ᵇ
    (imagedPairs i hG hM ρ).toBasedCategory :=
  restrictPointsι (imagedPairs i hG hM ρ) (inducedOver i hG hM o A B) (inducedOver.of_hom hA hB)

/-- **Their parts.** -/
abbrev restrictPairsPart : (restrictPairsOver i hG hM o A hA B hB).toBasedCategory ⥤ᵇ
    (restrictPairs i hG hM B hB).toBasedCategory :=
  restrictedMap (q := imagedPairsPart i hG hM o) (hS := inducedOver.of_hom hA hB)
    (hT := fun m => hB ((imagedCurve i hG hM σ).map m)) fun _ h => h.2

/-- The square of these parts. -/
theorem restrictPairsOverι_comp :
    (restrictPairsOverι i hG hM o A hA B hB).comp (imagedPairsPart i hG hM o) =
      (restrictPairsPart i hG hM o A hA B hB).comp (restrictPairsι i hG hM B hB) :=
  rfl

end Pairs

end MainEquivalence

end
