import Canon.Lemmas.MainEquivalence.Action.Proofs.PointEmbeddings
import Canon.Lemmas.MainEquivalence.StepActions.Proofs.LinearLabels
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.LanglandsFunctors

/-!
# Langlands functors are linear over sheaves at a point

Sheaves on the spread of the classifying stack act at a point of the curve on half-twisted crystals
on the stack of bundles.  A Langlands functor takes this action to the tensor product with their
restriction to the local systems, compatibly with products and duals of sheaves.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.CoarseFunctor.exists_linearFunctor`: linearity with a label.
* `SatakeTheory.CoarseFunctor.exists_isLinearOver_actionAtPoint`: linearity at a point.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands LanglandsTheory
  LanglandsSpectral DerivedGeometry.Prestack SatakeTheory.ModuleFibre SatakeTheory.Tori
  LanglandsSpectral.RankOne SatakeTheory.MainEquivalence
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open LanglandsTheory.ModuleLabels (isEquivalence_fromTupleSheaves)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hG : HopfAlgebra.IsReductive k H) (hS : IsSatakeMap P Pd η S)
  (hLS : (localSystems X BG).IsPerfectArtinStack)
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  (hc : HasLanglandsLaws η S coeff c) {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hC : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {O : ColoursQCoh hm (spreadPrestack X BG (Labels.{u} 0)) →
    (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
  (hO : ∀ V, (toColours hm _).obj (hoObj (O V)) = V)

include hG hLS hc hO in
/-- **Langlands functors with a label are linear** over sheaves. -/
theorem exists_linearFunctor
    {a : ColoursQCoh hm (spreadPrestack X BG (Labels.{u} 0)) →
      ((halfTwistedProd L (pointsStack X (Labels.{u} 0)) : SSet.{u + 1}) ⟶
        halfTwistedProd L (pointsStack X (Labels.{u} 0)))}
    (ha : ∀ V, IsSheafAction hS.1 hC (O V) (a V)) :
    ∃ c₁ : (halfTwistedProd L (pointsStack X (Labels.{u} 0)) : SSet.{u + 1}) ⟶
        QCoh (localSystemsWithTuples X BG (Labels.{u} 0)), IsLabelledFunctor hS.1 hC c c₁ ∧
      ∃ w : ∀ V, StableHomotopy.map (isStableCategory_halfTwistedProd L _) _ (a V) ⋙
          StableHomotopy.map _ (isStableCategory_qcoh _) c₁ ⋙ toColours hm _ ≅
        (StableHomotopy.map (isStableCategory_halfTwistedProd L _) (isStableCategory_qcoh _) c₁ ⋙
          toColours hm _) ⋙
            tensorLeft ((pullbackColourMap hm (restrictToTuple X BG (Labels.{u} 0))).obj V),
        IsLinearOver (pullbackColourMap hm (restrictToTuple X BG (Labels.{u} 0)))
          (StableHomotopy.map _ _ c₁ ⋙ toColours hm _) w := by
  obtain ⟨j, -, hj⟩ := exists_moduleSheaves (isEquivalence_fromTupleSheaves X BG)
  rw [← fromSheaves_eq] at hj
  obtain ⟨-, χ', hχ', i, hi, Φ, hΦ, hcc, hcolim, hcol, hF⟩ :=
    exists_plainMap_of_hasLanglandsLaws hG hS hLS hc hj
  obtain ⟨hL, hC'⟩ := leftFibrations_chains (X := X) hG
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  obtain ⟨D, c₁, hD, hDa, hc₁, -, h⟩ := exists_labelledFunctor_of_plainMap hG hS.1 hj hi hΦ hcc
    hcolim hcol hF hL hC (hC' L χ' hχ') hA
    (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ' hχ') 0
  obtain ⟨x₀⟩ := nonempty_curvePoint X
  refine ⟨c₁, h, exists_isLinearOver_labels hG hS.1 (hC' L χ' hχ') x₀ hΦ hcc hcol
    (isStableCategory_halfTwistedProd L _) hD hc₁ hO (fun V => ?_) ?_⟩
  · exact (congrArg (IsAction _ _ _ _ · _) (Category.id_comp _)).mp
      (hDa ((congrArg (IsAction _ _ _ _ · _) (Category.id_comp _)).mpr (ha V)))
  · obtain ⟨i⟩ := nonempty_action_iso_id hG
      (fun e _ hO N => isAction_of_sheafClass_eq_one hC hL hG hS hA e N hO)
      (congrArg toSkeleton (hO (𝟙_ _))) (ha (𝟙_ _))
    exact Functor.isEquivalence_of_iso i.symm

include hG hLS hc hO in
/-- **Langlands functors are linear** over the sheaves that act at a point of the curve. -/
theorem exists_isLinearOver_actionAtPoint
    {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
    (hb : IsColourValue hS.1 hC b) {x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)}
    {z : point k ⟶ tuplesDeRham X (Labels.{u} 0)}
    (hz : deRhamMap (withConstant x (squareRootGerbe L)) ≫ Tori.tuplePart (squareRootGerbe L) _ =
      toPoint _ ≫ z) {s : localSystems X BG ⟶ localSystemsWithTuples X BG (Labels.{u} 0)}
    (hs : s ≫ forgetTuple X BG _ = 𝟙 _) (hs' : s ≫ prod.snd _ _ = toPoint _ ≫ z) :
    ∃ w : ∀ V, hoActionAtPoint b x (O V) ⋙ StableHomotopy.map _ (isStableCategory_qcoh _) c ⋙
        toColours hm _ ≅ (StableHomotopy.map (isStableCategory_halfTwisted L)
          (isStableCategory_qcoh _) c ⋙ toColours hm _) ⋙
            tensorLeft ((pullbackColourMap hm (restrictToTuple X BG (Labels.{u} 0)) ⋙
              pullbackColourMap hm s).obj V),
      IsLinearOver (pullbackColourMap hm (restrictToTuple X BG (Labels.{u} 0)) ⋙
        pullbackColourMap hm s) (StableHomotopy.map _ _ c ⋙ toColours hm _) w := by
  have hL := (leftFibrations_chains (X := X) hG).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  choose a ha using fun V => exists_isSheafAction hS.1 hC hL hA (O V)
  obtain ⟨_, h, _, hw⟩ := exists_linearFunctor hG hS hLS hc hC hO ha
  exact h.exists_isLinearOver_point hG (hS := hS) hb hz hs hs' ha hw

end SatakeTheory.CoarseFunctor

end
