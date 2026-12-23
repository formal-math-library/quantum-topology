import Canon.Lemmas.MainEquivalence.Families.Proofs.CoverActions
import Canon.Lemmas.MainEquivalence.Families.Proofs.CoverBundles

/-!
# Modules at pairs of bundles over a cover

A Hecke colour acts on a module at pairs of bundles over a cover with labelled points.  The module
beside the colour is read at the first bundles of the pairs with the points of the cover, the module
on which the colour acts at the second ones.

## Main results

* `SatakeTheory.MainEquivalence.isReadAt_startMarks`: the module beside the colour.
* `SatakeTheory.MainEquivalence.isReadAt_finishMarks`: the module on which the colour acts.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
  SSet InfinityCat ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory
  SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel
open DerivedGeometry.ClassicalPrestack (fiberProduct deRhamMap)
open LanglandsStatement.HeckeActionOperad (toFinPtd)

namespace SatakeTheory.MainEquivalence

variable {n : ℕ}

variable (n) in
/-- The operations of the module of an operator, with the permutations of the labels. -/
@[reducible] def moduleOperations (x : Ends.{u + 1}) :=
  let F := Ends.arrow (colourAction.{u + 1} n id)
  let ι := Deck.actedPositions (π := toFinPtd) (partsAction n) (partPositions F toFinPtd)
    fun σ e => map_labelsAction σ e.whole
  KeptOperation.along ι (Deck.atOperator (Deck.Marks.modulePart F x)) ⋙
    KeptOperation.toWhole ι ⋙ Operation.along
      ((𝟭 (Deck.{u + 1} (Equiv.Perm (Fin (n + 1))))).prod (Deck.Marks.parts F))
        (Deck.functor (labelsAction n) ⋙ toFinPtd)

/-- Its labels. -/
@[reducible] def permutedLabels {x : Ends.{u + 1}} (e : Deck.Marks (labelsAction.{u + 1} n) x) :=
  (ModuleSlots.labels (n + 1)).along
    (KeptOperation.along (ModuleSlots.position.{u} (Fin (n + 1))) e.functor)

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S R : CommAlgCat.{u} k} {U U' : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {w : U ⟶ X} [Mono (lift w p)]
  {φ : (affineBase R).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
  {p' : U' ⟶ (algSpec (.of k)).obj (op R)} {q : U' ⟶ U}
  {hq : IsPullback q p' p ((algSpec (.of k)).map (affineMap φ).op)}
  {z : Fin (n + 1) → ((algSpec (.of k)).obj (op R) ⟶ X)}
  {d : graphsComplement (fun i : ULift.{u} (Fin (n + 1)) => z i.down) ⟶ U'}
  {hd : d ≫ lift (q ≫ w) p' = graphsComplementι _}
  {b : Equiv.Perm (Fin (n + 1)) →
    ((affineBase R).toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory)}
  {hb : ∀ σ τ, (b σ).comp (b τ) = b (σ * τ)} {hφ : ∀ σ, (b σ).comp φ = φ}
  {hz : ∀ σ j, (algSpec (.of k)).map (affineMap (b σ)).op ≫ z j = z (σ j)}
  {hp : ∀ {a b : HeckeChain χ hχ} (φ : a ⟶ b),
    (HeckeChain.toBase χ hχ).IsStronglyCocartesian ((HeckeChain.toBase χ hχ).map φ) φ}
  {E : Deck.BaseImages (coverChains χ hχ hq d hd hb hφ hz)}

/-- **Modules are read at bundles** if the images of the chains over their operations are chains of
these bundles. -/
theorem isReadAt_of_chains {x : Ends.{u + 1}} {e : Deck.Marks (labelsAction.{u + 1} n) x}
    {Y : (fiberProduct φ (pairsToBase (p := p) (v := w) L)).toBasedCategory ⥤ᵇ
      ((squareRootGerbe L).prod (pointsStack X (ULift.{u} (Fin (n + 1))))).toBasedCategory}
    (h : (moduleOperations n x).prod (𝟭 _) ⋙
        E.acted.functor hp (coverChains χ hχ hq d hd hb hφ hz).chain_comp =
      (𝟭 _).prod Y.toFunctor ⋙ (permutedLabels e).chains χ hχ) :
    e.IsReadAt (coverAction hp E) (deRhamMap Y) := by
  let K := KeptOperation.along (ModuleSlots.position.{u} (Fin (n + 1))) e.functor
  have h₂ := Deck.along_actedPoints (comp_moduleOf (Γ := moduleOperations n x ⋙
    Operation.along (Deck.functor (labelsAction n)) toFinPtd) fun _ => rfl) h
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (comp_whiskerRight _ _ _).symm).trans (h₂.trans ?_))
  refine (congrArg (_ ≫ ·) ((ModuleSlots.labels (n + 1)).along_points χ hχ K).symm).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (MonoidalCategory.tensorHom_def' (nerveMap K) _).symm)

/-- **The module beside a colour** is read at the first bundles of the pairs. -/
theorem isReadAt_startMarks
    (h₀ : ∀ {I : Type (u + 1)} [Category.{0} I]
        (T : I ⥤ Operation (Deck.functor (labelsAction n) ⋙ toFinPtd))
        (hT : ∀ i, IsPlaced Ends.isInitial Ends.isTerminal positionMap_labelsAction
          (GlobalCut.start _) (Deck.toBase (T.obj i))),
        T.prod (𝟭 _) ⋙ E.acted.functor hp (coverChains χ hχ hq d hd hb hφ hz).chain_comp =
          (𝟭 I).prod ((coverFirst L φ).comp (coverTuple L φ z)).toFunctor ⋙
            (IdleLabels.ofCone (fun i => (hT i).isIdle)
              (placedCone (labelsAction n) Ends.isInitial Ends.isTerminal
                positionMap_labelsAction T)).chains χ hχ) :
    (startMarks n).IsReadAt (coverAction hp E)
      (deRhamMap ((coverFirst L φ).comp (coverTuple L φ z))) :=
  isReadAt_of_chains (h₀ _ fun _ => isPlaced_start rfl rfl)

/-- **The module on which a colour acts** is read at the second bundles of the pairs. -/
theorem isReadAt_finishMarks
    (h₁ : ∀ {I : Type (u + 1)} [Category.{0} I]
        (T : I ⥤ Operation (Deck.functor (labelsAction n) ⋙ toFinPtd))
        (hT : ∀ i, IsPlaced Ends.isInitial Ends.isTerminal positionMap_labelsAction
          (finish _) (Deck.toBase (T.obj i))),
        T.prod (𝟭 _) ⋙ E.acted.functor hp (coverChains χ hχ hq d hd hb hφ hz).chain_comp =
          (𝟭 I).prod ((coverSecond L φ).comp (coverTuple L φ z)).toFunctor ⋙
            (IdleLabels.ofCone (fun i => (hT i).isIdle)
              (placedCone (labelsAction n) Ends.isInitial Ends.isTerminal
                positionMap_labelsAction T)).chains χ hχ) :
    (finishMarks n).IsReadAt (coverAction hp E)
      (deRhamMap ((coverSecond L φ).comp (coverTuple L φ z))) :=
  isReadAt_of_chains (h₁ _ fun _ => isPlaced_finish rfl)

end SatakeTheory.MainEquivalence

end
