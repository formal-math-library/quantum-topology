import Canon.Lemmas.MainEquivalence.Families.Proofs.CoverActions
import Canon.Lemmas.MainEquivalence.Families.Proofs.CoverBundles
import Canon.Lemmas.MainEquivalence.Families.Proofs.CoverReadings
import Canon.Lemmas.MainEquivalence.Families.Proofs.WholeReadings

/-!
# Universal actions of colours over a cover

A Hecke colour acts on a module.  At the pairs of bundles over a cover this is a map from the module
and the colour, as crystals on the pairs, to the inverse image of a crystal on the second bundles
with the points of the cover.  It is universal for inverse images along the second bundle.

## Main results

* `SatakeTheory.MainEquivalence.exists_finishReading`: the crystal on the second bundles.
* `SatakeTheory.MainEquivalence.isUniversalOver_coverAction`
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral LanglandsTheory AlgebraicGeometry ClassicalLanglands
  LanglandsStatement SatakeTheory.ModuleFibre
open DerivedGeometry.ClassicalPrestack (fiberProduct deRhamMap)
open SatakeTheory.HeckeKernel (finish)
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo)
open LanglandsStatement.HeckeActionOperad (toFinPtd)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Finish

variable (n : ℕ)

/-- The permutations, at the module on which the colour acts. -/
@[reducible] def atFinish : Deck.{u + 1} (Equiv.Perm (Fin (n + 1))) ⥤
    Deck.{u + 1} (Equiv.Perm (Fin (n + 1))) × Ends.{u + 1} :=
  Deck.atOperator ⟨1⟩

/-- The operations between them. -/
@[reducible]
def finishOperations : Operation ((atFinish.{u} n ⋙ Deck.functor (labelsAction n)) ⋙ toFinPtd) ⥤
    Operation (Deck.functor (labelsAction.{u + 1} n) ⋙ toFinPtd) :=
  Operation.along (atFinish n) (Deck.functor (labelsAction n) ⋙ toFinPtd)

theorem isPlaced_finishOperations (i) : IsPlaced Ends.isInitial Ends.isTerminal
    positionMap_labelsAction (finish _) (Deck.toBase ((finishOperations.{u} n).obj i)) :=
  isPlaced_finish rfl

/-- Their labels. -/
@[reducible]
def finishLabels := IdleLabels.ofCone (fun i => (isPlaced_finishOperations.{u} n i).isIdle)
  (placedCone (labelsAction n) Ends.isInitial Ends.isTerminal positionMap_labelsAction
    (finishOperations n))

/-- They are the labels of the module. -/
theorem toWhole_finishLabels : (finishLabels.{u} n).along (KeptOperation.toWhole
      ((ModuleSlots.position (Fin (n + 1))).along (finishMarks n).functor)) =
    (ModuleSlots.labels (n + 1)).along (KeptOperation.along (ModuleSlots.position (Fin (n + 1)))
      (finishMarks n).functor) :=
  rfl

end Finish

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {n : ℕ} {S R : CommAlgCat.{u} k}
  {φ : (affineBase R).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
  {z : Fin (n + 1) → ((algSpec (.of k)).obj (op R) ⟶ X)}

variable (χ hχ φ z) in
/-- The bundles with the points of the cover are chains of these operations. -/
theorem finishChains_comp : ((𝟭 _).prod (coverTuple L φ z).toFunctor ⋙
    (finishLabels n).chains χ hχ) ⋙ HeckeChain.toBase χ hχ =
      (finishOperations n ⋙ Operation.along (Deck.functor (labelsAction n)) toFinPtd).prod
        (fiberProduct φ (rootBase L S)).p :=
  comp_chains_comp χ hχ (comp_moduleOf fun i => (isPlaced_finishOperations n i).root)

/-- **Their points** are those at the module of bundles with points. -/
theorem toWhole_finishPoints : nerveMap (KeptOperation.toWhole
      ((ModuleSlots.position (Fin (n + 1))).along (finishMarks n).functor)) ▷ _ ≫
        chainPoints (isPullback_globalChains χ hχ) (finishChains_comp χ hχ φ z) =
    (nerveMap (KeptOperation.along (ModuleSlots.position (Fin (n + 1))) (finishMarks n).functor) ⊗ₘ
      Prestack.dgPointsMap (deRhamMap (coverTuple L φ z))) ≫
        (ModuleSlots.labels (n + 1)).points χ hχ := by
  have h₁ := map_chainPoints (isPullback_globalChains χ hχ) ((finishLabels n).chains_comp χ hχ)
    (𝟭 _) (coverTuple L φ z) (finishChains_comp χ hχ φ z)
      (comp_moduleOf fun i => (isPlaced_finishOperations n i).root) rfl
  have h₂ := ((finishLabels n).along_points χ hχ (KeptOperation.toWhole
    ((ModuleSlots.position (Fin (n + 1))).along (finishMarks n).functor))).trans
      ((congrArg (fun Λ => Λ.points χ hχ) (toWhole_finishLabels n)).trans
        ((ModuleSlots.labels (n + 1)).along_points χ hχ _).symm)
  refine (congrArg (_ ≫ ·) h₁.symm).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (whisker_exchange _ _).symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans ?_))))
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (MonoidalCategory.tensorHom_def' _ _).symm)

variable [CharZero k] {𝒳 : SSet.{u + 1}} {α : 𝒳 ⟶ nerve HeckeActionOperad.{u + 1}}
  {A : Deck.ActedOver (indexFunctor α) fun σ : Equiv.Perm (Fin (n + 1)) =>
    permuteBeside.{u + 1} σ⁻¹}
  {B : Deck.ActedOver (indexFunctor α) fun σ : Equiv.Perm (Fin (n + 1)) =>
    permuteModule.{u + 1} σ⁻¹}
  {j : 𝒳 ⟶ correspondenceFamily (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k)}
  (hj : j ≫ correspondenceFamily.proj _ _ (moduleFamilyProj k) = α)
  (hα : IsCoCartesianFibration α)

variable (φ z) in
/-- **The reading of the module** at the bundles with the points of the cover. -/
theorem exists_finishReading {c : 𝒳 _⦋0⦌} (hc : B.obj = HomotopyCategory.mk c) :
    ∃ P : (pullback (nerveMap (atFinish.{u} n ⋙ Deck.functor (labelsAction n)))
        (globalProjection χ hχ) : SSet.{u + 1}) _⦋0⦌,
      (pullback.fst _ (globalProjection χ hχ)).app _ P = ComposableArrows.mk₀ ⟨1⟩ ∧
      (pullback.snd _ (globalProjection χ hχ)).app _ P = j.app _ c ∧
      (mapHo (pullValues (deRhamMap (coverTuple L φ z)))).obj
          (ModuleSlots.tuple hj hα (finishMarks n).permuted B).obj =
        HomotopyCategory.mk ((chainReading (isPullback_globalChains χ hχ)
          (finishChains_comp χ hχ φ z)).app _ P) := by
  let G := Deck.{u + 1} (Equiv.Perm (Fin (n + 1)))
  let κ : G ⥤ _ := atFinish.{u} n ⋙ Deck.functor (labelsAction n)
  let ι := (ModuleSlots.position.{u} (Fin (n + 1))).along (finishMarks n).functor
  let x : BaseChange (𝟭 G ⋙ κ) (indexFunctor α) := ⟨⟨1⟩, B.obj, B.obj_eq⟩
  let a := chainPoints (isPullback_globalChains χ hχ) (finishChains_comp (n := n) χ hχ φ z)
  let t := nerveMap (KeptOperation.toWhole ι) ▷ (Prestack.dgPoints
    (fiberProduct φ (rootBase L S)).deRham : SSet.{u + 1}) ≫ a
  have hω : t ≫ globalOperations χ hχ =
      fst _ _ ≫ nerveMap (KeptOperation.toWhole ι ⋙ Operation.along (𝟭 G ⋙ κ) toFinPtd) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (chainPoints_operation _ _)).trans
      (whiskerRight_fst_assoc _ _ _))
  have hβ : t ≫ globalAlgebras χ hχ = snd _ _ ≫ Prestack.dgPoints.algebra _ :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (chainPoints_algebra _ _)).trans
      (whiskerRight_snd_assoc _ _ _))
  have h : Function.Surjective (ι.toFun ⟨1⟩) :=
    fun i => ⟨(0 : Fin 1), Subsingleton.elim (α := Fin 1) _ _⟩
  have key : ∀ {y : ((truncation 2).obj 𝒳).HomotopyCategory} (_ : y = HomotopyCategory.mk c),
      𝟙 y ≍ HomotopyCategory.homMk (Edge.id c).toTruncated := by
    rintro _ rfl
    exact heq_of_eq (HomotopyCategory.homMk_id _).symm
  obtain ⟨P, _, K, hK₁, hK₂, hP, -, -⟩ := exists_readPositions_map (κ := κ) (π := toFinPtd) hj
    (a := a) (chainPoints_operation _ _) (chainPoints_algebra _ _) (𝟭 G) ι hω hβ hα (𝟙 x) h h
    (Edge.id c) hc hc (key hc)
  refine ⟨P, ?_, ?_, Eq.trans ?_ hP⟩
  · rw [← K.src_eq, δ_naturality_apply, hK₁]
    exact nerveEquiv.injective rfl
  · rw [← K.src_eq, δ_naturality_apply, hK₂, ← δ_naturality_apply, (Edge.id c).src_eq]
  · exact (Functor.congr_obj (readPositions_along hj (ModuleSlots.position.{u} (Fin (n + 1)))
      (a := (ModuleSlots.labels (n + 1)).points χ hχ) (chainPoints_operation _ _)
      (chainPoints_algebra _ _) hα (finishMarks n).functor (t := deRhamMap (coverTuple L φ z)) hω hβ
      toWhole_finishPoints) x).symm

variable [IsAlgClosed k] {U U' : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {w : U ⟶ X} [Mono (lift w p)]
  {p' : U' ⟶ (algSpec (.of k)).obj (op R)} {q : U' ⟶ U}
  {hq : IsPullback q p' p ((algSpec (.of k)).map (affineMap φ).op)}
  {d : graphsComplement (fun i : ULift.{u} (Fin (n + 1)) => z i.down) ≅ U'}
  {hd : d.hom ≫ lift (q ≫ w) p' = graphsComplementι _}
  {b : Equiv.Perm (Fin (n + 1)) →
    ((affineBase R).toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory)}
  {hb : ∀ σ τ, (b σ).comp (b τ) = b (σ * τ)} {hφ : ∀ σ, (b σ).comp φ = φ}
  {hz : ∀ σ j, (algSpec (.of k)).map (affineMap (b σ)).op ≫ z j = z (σ j)}
  {hp : ∀ {a b : HeckeChain χ hχ} (φ : a ⟶ b),
    (HeckeChain.toBase χ hχ).IsStronglyCocartesian ((HeckeChain.toBase χ hχ).map φ) φ}
  {E : Deck.BaseImages (coverChains χ hχ hq d.hom hd hb hφ hz)}

/-- **The action of a colour on a module is universal** for inverse images along the second
bundles. -/
theorem isUniversalOver_coverAction [ConnectedSpace (PrimeSpectrum H)]
    (hH : HopfAlgebra.IsReductive k H) (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (hu : ∀ e, IsCoCartesianEdge α e → IsUniversalGlobalEdge χ hχ (j.app _ e))
    (h₁ : ∀ {I : Type (u + 1)} [Category.{0} I]
        (T : I ⥤ Operation (Deck.functor (labelsAction n) ⋙ toFinPtd))
        (hT : ∀ i, IsPlaced Ends.isInitial Ends.isTerminal positionMap_labelsAction
          (finish _) (Deck.toBase (T.obj i))),
        T.prod (𝟭 _) ⋙ E.acted.functor hp (coverChains χ hχ hq d.hom hd hb hφ hz).chain_comp =
          (𝟭 I).prod ((coverSecond L φ).comp (coverTuple L φ z)).toFunctor ⋙
            (IdleLabels.ofCone (fun i => (hT i).isIdle)
              (placedCone (labelsAction n) Ends.isInitial Ends.isTerminal
                positionMap_labelsAction T)).chains χ hχ)
    {f : A.obj ⟶ B.obj} (hf : (indexFunctor α).IsStronglyCocartesian (colourAction n id) f)
    (hf' : (indexFunctor α).IsHomLift (colourAction n id) f)
    (e : ((coverAction hp E).read hj hα).obj
        (Deck.ActedOver.lift (h := partsAction n) (e := LabelParts.finish n) B).obj =
      (mapHo (pullValues (deRhamMap (coverSecond L φ)))).obj
        ((mapHo (pullValues (deRhamMap (coverTuple L φ z)))).obj
          (ModuleSlots.tuple hj hα (finishMarks n).permuted B).obj)) :
    LanglandsSpectral.IsUniversalOver
      (valuePositions (fiberProduct φ (pairsToBase (p := p) (v := w) L)).deRham)
      (valuePositions (fiberProduct φ (rootBase L S)).deRham)
      (mapHo (pullValues (deRhamMap (coverSecond L φ)))) (toFinPtd.map (colourAction.{u + 1} n id))
      (𝟙 _) (((coverAction hp E).read hj hα).map (LabelParts.toFinish hf') ≫ eqToHom e) := by
  obtain ⟨c, c', m, hm, hc, hc', hfm⟩ := exists_isCoCartesianEdge_homMk hα hf
  obtain ⟨P, Q, K, hK₁, hK₂, hP, hQ, hK⟩ := exists_readPositions_map
    (κ := Deck.functor (labelsAction.{u + 1} n)) (π := toFinPtd) hj
    (a := Deck.actedPoints (isPullback_globalChains χ hχ) hp E) (chainPoints_operation _ _)
    (chainPoints_algebra _ _) ((𝟭 (Deck (Equiv.Perm (Fin (n + 1))))).prod (Deck.Marks.parts _))
    (Deck.actedPositions (π := toFinPtd) (partsAction n)
      (partPositions (Ends.arrow (colourAction n id)) toFinPtd) (coverAction hp E).act_positions)
    (coverAction hp E).points_operation (coverAction hp E).points_base hα
    (LabelParts.toFinish hf') (fun i => ⟨i, rfl⟩)
    (fun i => ⟨(0 : Fin 1), Subsingleton.elim (α := Fin 1) _ _⟩) m hc hc' hfm
  obtain ⟨W, hW₁, hW₂, hW⟩ := exists_finishReading φ z hj hα hc'
  have hw : (alongOperators _ _ (atFinish.{u} n)).app _ W = Q := by
    have L₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ _ :
      alongOperators _ _ (atFinish.{u} n) ≫ pullback.fst _ (globalProjection χ hχ) = _) (op ⦋0⦌)) W
    have L₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _ _ :
      alongOperators _ _ (atFinish.{u} n) ≫ pullback.snd _ (globalProjection χ hχ) = _) (op ⦋0⦌)) W
    refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) (L₁.trans ?_) (L₂.trans ?_)
    · refine (congrArg ((nerveMap (atFinish.{u} n)).app (op ⦋0⦌)) hW₁).trans ?_
      rw [← K.tgt_eq, δ_naturality_apply, hK₁]
      exact nerveEquiv.injective rfl
    · rw [← K.tgt_eq, δ_naturality_apply, hK₂, ← δ_naturality_apply, m.tgt_eq]
      exact hW₂
  have e₁ : (𝟭 (Operation ((atFinish.{u} n ⋙ Deck.functor (labelsAction n)) ⋙ toFinPtd))).prod
        ((coverSecond L φ (p := p) (v := w)).comp (coverTuple L φ z)).toFunctor =
      (𝟭 _).prod (coverSecond L φ).toFunctor ⋙ (𝟭 _).prod (coverTuple L φ z).toFunctor := rfl
  have h₂ := (h₁ (finishOperations n) (isPlaced_finishOperations n)).trans
    ((congrArg (· ⋙ (finishLabels n).chains χ hχ) e₁).trans (CategoryTheory.Functor.assoc _ _ _))
  exact isUniversalOver_coverReading hH hG hp E (T := atFinish n) (finishChains_comp χ hχ φ z) h₂ K
    hK₁ (hK₂ ▸ hu _ hm) hw hP hW ((CategoryTheory.comp_eqToHom_heq _ _).trans hK)

end SatakeTheory.MainEquivalence

end
