import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ActingFirst
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.ImagedTransports
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.RelabelledLifts
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.TrivialChainPairs

/-!
# Induced pairs one of whose two steps is trivial

Let `M → G` be a map of groups.  Two Hecke colours act on the module in turn.  The pairs of a chain
for `M` by which one of them acts, and of the chain for `G` that it induces, are pairs by which both
colours act and whose other step is a trivial modification.

## Main definitions

* `MainEquivalence.toOwnAction`: a colour acts at its own labels.

## Main results

* `MainEquivalence.isPointEquivalence_toJointAction`: colours act at all labels of the module.
* `MainEquivalence.exists_pairsBesideUnit`: the second step is trivial.
* `MainEquivalence.exists_pairsAfterUnit`: the first step is trivial.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra DerivedGeometry
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory
  SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre SatakeTheory.Tori SatakeTheory.MainEquivalence
  SatakeTheory.CoarseFunctor LanglandsStatement.HeckeActionOperad

namespace MainEquivalence

section Labels

variable {n : ℕ} {l : Fin (n + 1) → Fin (n + 1)} (hl : l = id)

/-- The Hecke map as the action of a colour at its own labels. -/
def toOwnAction : mapOperation (heckeMap.{u + 1} n) ⟶ mapOperation (colourAction n l) :=
  partOfFac (relabelModule _ Fin.elim0) (colourAction n l) (𝟙 _)
    ((congrArg (relabelModule _ Fin.elim0 ≫ ·) (Category.comp_id _)).trans
      (hl ▸ relabelModule_comp_colourAction n))

end Labels

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CommRing H₁] [HopfAlgebra k H₁]
  [Algebra.FiniteType k H₁] [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]
  {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L R : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso (L.tensor (R.tensor R)) (L₂.pullback (bunHopfMap X φ)))
  {χ : RatioFamily.{u, u + 1} L₂} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L}
  {hχ' : IsDetRatio χ'} (hG : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))) {n r : ℕ}

omit [IsAlgClosed k] in
/-- **Induced pairs correspond** when joined colours act at all labels of the module. -/
theorem isPointEquivalence_toJointAction {C : FactorisationOperad.{u + 1}}
    (s : C ⟶ (heckeObject n).points) :
    IsPointEquivalence (imagedPairsPart i hG hM (toJointAction s)) :=
  isPointEquivalence_imagedPairsPart i hG hM (isPointEquivalence_of_isNodeBijective L
    (isNodeBijective_of_kept _ rfl (fun _ => rfl) fun x _ =>
      isKeptColour_relabelModule (P := C) Fin.elim0 x))

omit [IsAlgClosed k] in
/-- The induced pairs of chains on the curve, at all labels of the module. -/
private theorem exists_pairsOver {t : ℕ} {q : Fin (n + r + 1 + 1) → Fin (t + 1)}
    (hq : Function.Surjective q) {S : ClassicalPrestack k}
    (F : S.toBasedCategory ⥤ᵇ (pairFibre L q hq id).toBasedCategory) :
    ∃ j : S.toBasedCategory ⥤ᵇ (imagedPairs i hG hM (joinedAction (pairJoin q hq))).toBasedCategory,
      Nonempty ((j.comp (imagedPairsPart i hG hM (toJointAction (pairJoin q hq)))).comp
        (imagedCurve i hG hM _) ⟶ F) :=
  ((isPointEquivalence_toJointAction i hG hM _).comp
    (isPointEquivalence_imagedCurve i hG hM _)).exists_lift F

section First

variable {q : Fin (n + r + 1 + 1) → Fin (n + 1)} (hq : Function.Surjective q)
  (hl : id ∘ q ∘ leftLabel n r = id)
  {T : (labelsActionFibre L (id ∘ q ∘ leftLabel n r)).toBasedCategory ⥤ᵇ
    (pairFibre L q hq id).toBasedCategory} (α : T.comp (firstOfPair L q hq id) ⟶ BasedFunctor.id _)

include α in
/-- Induced pairs whose chain is given by its first step. -/
private theorem exists_pairsOverFirst :
    ∃ (j : (imagedPairs i hG hM (mapOperation (heckeMap n))).toBasedCategory ⥤ᵇ
        (imagedPairs i hG hM (joinedAction (pairJoin q hq))).toBasedCategory)
      (ξ : (imagedPairs i hG hM (mapOperation (heckeMap n))).toBasedCategory ⥤ᵇ
        (imagedPairs i hG hM (jointAction (keepFirst n r) _)).toBasedCategory),
      Nonempty ((j.comp (imagedPairsPart i hG hM (toJointAction (pairJoin q hq)))).comp
        (imagedCurve i hG hM _) ⟶
          ((imagedCurve i hG hM _).comp (rootedCurveTransport L (toOwnAction hl))).comp T) ∧
      Nonempty (ξ.comp (imagedPairsPart i hG hM (forgetKept r (id ∘ q ∘ leftLabel n r))) ⟶
        (j.comp (imagedPairsPart i hG hM (toJointAction (pairJoin q hq)))).comp
          (imagedPairsPart i hG hM (keptOfPair q hq id))) ∧
      Nonempty (ξ.comp (imagedPairsPart i hG hM (toJoinAction (keepFirst n r)
        (id ∘ q ∘ leftLabel n r))) ⟶ imagedPairsPart i hG hM (toOwnAction hl)) := by
  let o := toOwnAction hl
  let l := id ∘ q ∘ leftLabel n r
  let c := imagedCurve i hG hM (mapOperation (heckeMap n))
  have hc (ρ) := isPointEquivalence_imagedCurve i hG hM ρ
  obtain ⟨j, ⟨a⟩⟩ := exists_pairsOver i hG hM hq ((c.comp (rootedCurveTransport L o)).comp T)
  obtain ⟨ξ, ⟨b⟩⟩ := (isPointEquivalence_imagedPairsPart i hG hM
    (isPointEquivalence_keepFirst (r := r) L l)).exists_lift (imagedPairsPart i hG hM o)
  refine ⟨j, ξ, ⟨a⟩, ?_, ⟨b⟩⟩
  obtain ⟨N₁⟩ := nonempty_imagedCurve_transport i hG hM (toJoinAction (keepFirst n r) l)
  obtain ⟨N₂⟩ := nonempty_imagedCurve_transport i hG hM o
  obtain ⟨N₃⟩ := nonempty_imagedCurve_transport i hG hM (forgetKept r l)
  obtain ⟨N₄⟩ := nonempty_imagedCurve_transport i hG hM (keptOfPair q hq id)
  have h : Nonempty (ξ.comp (imagedCurve i hG hM _) ⟶
      ((c.comp (rootedCurveTransport L o)).comp T).comp (firstAlone L q hq id)) :=
    (isPointEquivalence_keepFirst (r := r) L l).nonempty_hom_of_comp
      (BasedCategory.whiskerLeft ξ N₁ ≫ BasedCategory.whiskerRight b (imagedCurve i hG hM _) ≫
        invTransformation N₂ ≫
        invTransformation (BasedCategory.whiskerLeft (c.comp (rootedCurveTransport L o)) α))
  obtain ⟨d⟩ := h
  exact (hc _).nonempty_hom_of_comp (BasedCategory.whiskerLeft ξ (invTransformation N₃) ≫
    BasedCategory.whiskerRight d (rootedCurveTransport L (forgetKept r l)) ≫
      BasedCategory.whiskerLeft ((c.comp (rootedCurveTransport L o)).comp T)
        (firstAloneHom L q hq id) ≫
          BasedCategory.whiskerRight (invTransformation a)
            (rootedCurveTransport L (keptOfPair q hq id)) ≫ BasedCategory.whiskerLeft _ N₄)

/-- **Induced pairs whose second step is trivial.** -/
theorem exists_pairsBesideUnit :
    ∃ (j : (imagedPairs i hG hM (mapOperation (heckeMap n))).toBasedCategory ⥤ᵇ
        (imagedPairs i hG hM (joinedAction (pairJoin q hq))).toBasedCategory)
      (ξ : (imagedPairs i hG hM (mapOperation (heckeMap n))).toBasedCategory ⥤ᵇ
        (imagedPairs i hG hM (jointAction (keepFirst n r) _)).toBasedCategory)
      (V : (imagedPairs i hG hM (mapOperation (heckeMap n))).toBasedCategory ⥤ᵇ
        (droppedPairs L r (id ∘ q ∘ rightLabel n r)).toBasedCategory),
      Nonempty (((j.comp (imagedCurve i hG hM _)).comp (turnTransport L q hq)).comp
        (laterOfPair L q hq id) ⟶ V.comp (colouredSection L r _)) ∧
      Nonempty (ξ.comp (imagedPairsPart i hG hM (forgetKept r (id ∘ q ∘ leftLabel n r))) ⟶
        (j.comp (imagedPairsPart i hG hM (toJointAction (pairJoin q hq)))).comp
          (imagedPairsPart i hG hM (keptOfPair q hq id))) ∧
      Nonempty (ξ.comp (imagedPairsPart i hG hM (toJoinAction (keepFirst n r)
        (id ∘ q ∘ leftLabel n r))) ⟶ imagedPairsPart i hG hM (toOwnAction hl)) := by
  obtain ⟨T, W, ⟨α⟩, ⟨γ⟩⟩ := exists_pairsWithTrivialLater L q hq id
  obtain ⟨j, ξ, ⟨a⟩, h, h'⟩ := exists_pairsOverFirst i hG hM hq hl α
  obtain ⟨N⟩ := nonempty_imagedCurve_transport i hG hM (toJointAction (pairJoin q hq))
  let c := (imagedCurve i hG hM _).comp (rootedCurveTransport L (toOwnAction hl))
  exact ⟨j, ξ, c.comp W, ⟨BasedCategory.whiskerRight (BasedCategory.whiskerLeft j N ≫ a)
    (laterOfPair L q hq id) ≫ BasedCategory.whiskerLeft c γ⟩, h, h'⟩

end First

section Later

variable {q : Fin (n + r + 1 + 1) → Fin (r + 1)} (hq : Function.Surjective q)
  (hl : id ∘ q ∘ rightLabel n r = id)
  {T : (labelsActionFibre L (id ∘ q ∘ rightLabel n r)).toBasedCategory ⥤ᵇ
    (pairFibre L q hq id).toBasedCategory} (α : T.comp (laterOfPair L q hq id) ⟶ BasedFunctor.id _)

omit [IsAlgClosed k] in
include α in
/-- Induced pairs whose chain is given by its second step. -/
private theorem exists_pairsOverLater :
    ∃ j : (imagedPairs i hG hM (mapOperation (heckeMap r))).toBasedCategory ⥤ᵇ
        (imagedPairs i hG hM (joinedAction (pairJoin q hq))).toBasedCategory,
      Nonempty ((j.comp (imagedPairsPart i hG hM (toJointAction (pairJoin q hq)))).comp
        (imagedCurve i hG hM _) ⟶
          ((imagedCurve i hG hM _).comp (rootedCurveTransport L (toOwnAction hl))).comp T) ∧
      Nonempty ((j.comp (imagedPairsPart i hG hM (toJointAction (pairJoin q hq)))).comp
        (imagedPairsPart i hG hM (secondOfPair q hq id)) ⟶
          imagedPairsPart i hG hM (toOwnAction hl)) := by
  let o := toOwnAction hl
  let c := imagedCurve i hG hM (mapOperation (heckeMap r))
  obtain ⟨j, ⟨a⟩⟩ := exists_pairsOver i hG hM hq ((c.comp (rootedCurveTransport L o)).comp T)
  refine ⟨j, ⟨a⟩, ?_⟩
  obtain ⟨N⟩ := nonempty_imagedCurve_transport i hG hM o
  obtain ⟨N'⟩ := nonempty_imagedCurve_transport i hG hM (secondOfPair q hq id)
  exact (isPointEquivalence_imagedCurve i hG hM _).nonempty_hom_of_comp
    (BasedCategory.whiskerLeft (j.comp (imagedPairsPart i hG hM (toJointAction (pairJoin q hq))))
        (invTransformation N') ≫
      BasedCategory.whiskerRight a (laterOfPair L q hq id) ≫
        BasedCategory.whiskerLeft (c.comp (rootedCurveTransport L o)) α ≫ N)

/-- **Induced pairs whose first step is trivial.** -/
theorem exists_pairsAfterUnit :
    ∃ (j : (imagedPairs i hG hM (mapOperation (heckeMap r))).toBasedCategory ⥤ᵇ
        (imagedPairs i hG hM (joinedAction (pairJoin q hq))).toBasedCategory)
      (V : (imagedPairs i hG hM (mapOperation (heckeMap r))).toBasedCategory ⥤ᵇ
        (droppedPairs L n (id ∘ q ∘ leftLabel n r)).toBasedCategory),
      Nonempty (((j.comp (imagedCurve i hG hM _)).comp (turnTransport L q hq)).comp
        (firstOfPair L q hq id) ⟶ V.comp (colouredSection L n _)) ∧
      Nonempty ((j.comp (imagedPairsPart i hG hM (toJointAction (pairJoin q hq)))).comp
        (imagedPairsPart i hG hM (secondOfPair q hq id)) ⟶
          imagedPairsPart i hG hM (toOwnAction hl)) := by
  obtain ⟨T, W, ⟨α⟩, ⟨γ⟩⟩ := exists_pairsWithTrivialFirst L q hq id
  obtain ⟨j, ⟨a⟩, h⟩ := exists_pairsOverLater i hG hM hq hl α
  obtain ⟨N⟩ := nonempty_imagedCurve_transport i hG hM (toJointAction (pairJoin q hq))
  let c := (imagedCurve i hG hM _).comp (rootedCurveTransport L (toOwnAction hl))
  exact ⟨j, c.comp W, ⟨BasedCategory.whiskerRight (BasedCategory.whiskerLeft j N ≫ a)
    (firstOfPair L q hq id) ≫ BasedCategory.whiskerLeft c γ⟩, h⟩

end Later

end MainEquivalence

end
