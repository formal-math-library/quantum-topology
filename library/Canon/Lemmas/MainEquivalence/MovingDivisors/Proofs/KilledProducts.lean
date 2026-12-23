import Canon.Lemmas.MainEquivalence.CurveClasses.Proofs.AffineSpaceCoefficients
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.CrystalArrow
import Canon.Lemmas.MainEquivalence.MovingDivisors.ProductArrows
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PairArrows
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.SignlessValues
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.SatakeColours

/-!
# Coefficients do not see the classes of lines in Hecke colours

Coefficients of the values of Hecke colours on a crystal are coefficients of products with the
crystals of the colours.  If these are taken at an affine space over an affine open part of the
curve, maps of colours that are multiplication with the class of a line on crystals are zero there.

## Main results

* `SatakeTheory.MainEquivalence.map_pointsTo_eq_zero_of_lineOperator`: classes at affine spaces.
* `SatakeTheory.MainEquivalence.exists_fixed_colourProduct`: products with crystals of colours.
* `SatakeTheory.MainEquivalence.map_action_eq_zero`: coefficients of the action on a crystal.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory CartesianMonoidalCategory
  Opposite DerivedGeometry InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke LanglandsStatement.HeckeActionOperad SatakeTheory.HeckeKernel
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberProductFst fiberProductSnd)
open SatakeTheory.ModuleFibre SatakeTheory.Tori
open LanglandsTheory.RanTuples (wholeObj)
open BunUnipotent (IsFreeExtension)

namespace SatakeTheory.MainEquivalence

attribute [local instance] additiveColours RK1.hasShift_hoSheaves quasicategory_dgAlgebra

section Classes

open DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})}
  {c : LanglandsSpectral.unitSheaf (linePrestack k).deRham ⟶
    (LanglandsSpectral.hoPullback (toPoint (linePrestack k).deRham)).obj L}
  {Y Z : ClassicalPrestack k} {F : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory} {M : StackLine Z}
  {A : sheafColours Z.deRham} {B B' : sheafColours Y.deRham} {r : B ⟶ B'}
  (e : Arrow.mk r ≅ Arrow.mk ((colourPullback (deRhamMap F)).map ((M.lineOperator c).app A)))

include e

/-- The target of multiplication with a class is a tensor product with constant coefficients. -/
theorem nonempty_iso_tensor_lineTwist {V : ClassicalPrestack k}
    (q : Y.toBasedCategory ⥤ᵇ V.toBasedCategory) :
    Nonempty (B' ≅ B ⊗ (colourPullback (deRhamMap q)).obj (StackLine.lineTwist L V.deRham)) := by
  let P := colourPullback (deRhamMap F)
  let b : B ≅ P.obj A := Arrow.leftFunc.mapIso e
  let b' : B' ≅ P.obj (A ⊗ StackLine.lineTwist L Z.deRham) := Arrow.rightFunc.mapIso e
  exact ⟨b' ≪≫ (Functor.Monoidal.μIso P _ _).symm ≪≫ (b.symm ⊗ᵢ
    ((StackLine.lineTwistIso L (deRhamMap F)).symm ≪≫ StackLine.lineTwistIso L (deRhamMap q)))⟩

/-- **Multiplication with a class vanishes at affine spaces** over an affine open part of a
curve. -/
theorem map_pointsTo_eq_zero_of_lineOperator [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {S : CommAlgCat.{u} k} {y : Y.obj}
    (s : (algSpec (.of k)).obj (op S) ⟶ X) [IsOpenImmersion s.left] {j : S ⟶ Y.p.obj y} {n : ℕ}
    {x : Fin n → Y.p.obj y} (hx : IsFreeExtension j x)
    (i : L ≅ (LanglandsSpectral.unitSheaf (point k))⟦(2 : ℤ)⟧) :
    (colourPullback (deRhamMap (pointsTo y))).map r = 0 := by
  refine (Functor.map_eq_zero_iff_of_arrowIso _ e).2 ?_
  have h := map_lineOperator_eq_zero s hx i c ((pointsTo y).comp F) M A
  rw [colourPullback_deRhamMap_comp] at h
  exact h

end Classes

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  (hU : ∀ (σ : ComposableArrows HeckeActionOperad.{u + 1} 1)
    (c : Fin (HeckeActionOperad.toFinPtd.obj (σ.obj 1)).card),
    Prestack.IsUniversallyLeftAdjointable (deRhamMap
      (operationTransport (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
        (existsUnique_factor_of_leftFibrations hG) ((SubOperation.toOperation σ).map (pushHom c)))))
  {S : CommAlgCat.{u} k} {U : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X} {s : ℕ} {e : Fin 1 → Fin s}

include hL hA hU in
/-- **Products with the crystals of colours do not see the sign** of the root of the first
bundle. -/
theorem exists_fixed_colourProduct
    {N : heckeColours k H X 0 ⟶ halfTwistedProd L (pointsStack X (ULift.{u} (Fin s)))}
    {y : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1}) _⦋0⦌}
    (hN : ModuleFibre.IsAction χ hχ e (𝟙 _) (SSet.const y ≫ crystalsToFibre hG s)
      (N ≫ crystalsToFibre hG s))
    {κ : heckeColours k H X 0 ⟶ (Prestack.QCoh (labelsActionFibre L e).deRham : SSet.{u + 1})}
    (hκ : ∀ {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
          automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
        (hv₀ : IsCorrespondenceSection
          (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
            automorphicPoints.toOperation k H X)
          (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
          (colourChain.{u} 0) v₀) {c₀ : (heckeColours k H X 0) _⦋0⦌}, c₀.1.1 = ⟨_, v₀, hv₀⟩ →
        Nonempty (hoObj (κ.app _ c₀) ≅ hoObj (labelsChainSheaf hG e hv₀)))
    {z : Fin s → ((algSpec (.of k)).obj (op S) ⟶ X)}
    {d : graphsComplement (fun i => z (actionLabels.{u} e i)) ≅ U}
    (hd : d.hom ≫ lift v p = graphsComplementι fun i => z (actionLabels.{u} e i))
    {c : (rootedPairsOff L p v).toBasedCategory ⥤ᵇ (labelsActionFibre L e).toBasedCategory}
    (α : labelledPairs L d.hom hd ⟶ c.comp (chainRoots L (isStep_colourAction.{u} e)))
    (c₀ : (heckeColours k H X 0) _⦋0⦌) :
    ∃ P : Prestack.qcohHo.obj (op (rootedPairsOff L p v).deRham),
      (have := Prestack.quasicategory_qcoh (rootedPairsOff L p v).deRham;
        ((rootedPairsOff L p v).hoCentre (pairSign L p v)).app P = 𝟙 P) ∧
      Nonempty ((toSheafColours _).obj P ≅ (colourPullback (deRhamMap (fiberProductFst _ _))).obj
        ((colourPullback (deRhamMap (overTuples L z))).obj ((tupleColours L s).obj
          (hoObj ((SSet.const y : heckeColours k H X 0 ⟶ _).app _ c₀)))) ⊗
            (colourPullback (deRhamMap c)).obj ((toSheafColours _).obj (hoObj (κ.app _ c₀)))) := by
  rw [InfinityCat.const_app_zero]
  obtain ⟨v₀, hv₀, h₀⟩ := Tori.exists_colourSection c₀
  have h₁ : (SSet.const c₀ : Δ[0] ⟶ _) ≫ SSet.const y ≫ crystalsToFibre hG s =
      SSet.const y ≫ crystalsToFibre hG s :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ crystalsToFibre hG s) (SSet.comp_const _ _))
  have h₂ : (SSet.const c₀ : Δ[0] ⟶ _) ≫ N ≫ crystalsToFibre hG s =
      SSet.const (N.app _ c₀) ≫ crystalsToFibre hG s :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ crystalsToFibre hG s) (SSet.const_comp _ _))
  have h := hasProductArrow_of_isAction hG hv₀ hL hA hU h₀
    ((congrArg₂ (fun m a => ModuleFibre.IsAction χ hχ e (SSet.const c₀ : Δ[0] ⟶ _) m a) h₁ h₂).mp
      (hN.precomp (SSet.const c₀)))
  obtain ⟨P, hP, ⟨i⟩⟩ := exists_fixed_pairValue hG hv₀ h hd α
  obtain ⟨j⟩ := hκ hv₀ h₀
  exact ⟨P, hP, ⟨i ≪≫ whiskerLeftIso _ ((colourPullback (deRhamMap c)).mapIso
    ((toSheafColours _).mapIso j)).symm⟩⟩

include hA hU in
/-- **Coefficients do not see the classes of lines in Hecke colours.**  A functor `Φ` that is read
at an affine space over an affine open part of the curve vanishes on the maps of the values of
colours on a crystal that come from multiplication with a class. -/
theorem map_action_eq_zero [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
    [InnerFibration (automorphicFamily.proj k H X)]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {N : heckeColours k H X 0 ⟶ halfTwistedProd L (pointsStack X (ULift.{u} (Fin 1)))}
    {y : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin 1))) : SSet.{u + 1}) _⦋0⦌}
    (hN : ModuleFibre.IsAction χ hχ (id : Fin 1 → Fin 1) (𝟙 _)
      (SSet.const y ≫ crystalsToFibre hG 1) (N ≫ crystalsToFibre hG 1))
    {a b : HoHeckeColours (X := X) hH 0} {r : a ⟶ b}
    {T : hoFunctor.obj (Prestack.QCoh (Prestack.point k) : SSet.{u + 1})}
    (i : T ≅ (LanglandsSpectral.unitSheaf (Prestack.point k))⟦(2 : ℤ)⟧)
    {l : LanglandsSpectral.unitSheaf (linePrestack k).deRham ⟶
      (LanglandsSpectral.hoPullback (Prestack.toPoint (linePrestack k).deRham)).obj T} {B}
    (hr : Nonempty (Arrow.mk ((hoToFiber X hH 0 ⋙ colourCrystals hL hH (wholeObj.{u} 0)
      (0 : Fin 1)).map r) ≅ Arrow.mk (((stepLine hL hH).lineOperator l).app B)))
    {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
    {hv₀ : IsCorrespondenceSection
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
      (colourChain.{u} 0) v₀} (ha : a.as.as.1.1 = ⟨_, v₀, hv₀⟩)
    {z : Fin 1 → ((algSpec (.of k)).obj (op S) ⟶ X)} [IsOpenImmersion (z 0).left]
    {d : graphsComplement (fun i => z (actionLabels.{u} (id : Fin 1 → Fin 1) i)) ≅ U}
    (hd : d.hom ≫ lift v p =
      graphsComplementι fun i => z (actionLabels.{u} (id : Fin 1 → Fin 1) i))
    {c : (rootedPairsOff L p v).toBasedCategory ⥤ᵇ
      (labelsActionFibre L (id : Fin 1 → Fin 1)).toBasedCategory}
    (α : labelledPairs L d.hom hd ⟶ c.comp (chainRoots L (isStep_colourAction.{u} id)))
    [Algebra.Smooth k S] {σ : (rootedPairsOff L p v).obj}
    [Algebra.Smooth k ((rootedPairsOff L p v).p.obj σ)] {g j : S ⟶ (rootedPairsOff L p v).p.obj σ}
    {ψ : (rootedPairsOff L p v).p.obj σ} {m : ℕ} {x : Fin m → (rootedPairsOff L p v).p.obj σ}
    (hx : IsFreeExtension j x) {C : Type*} [Category* C] [Preadditive C]
    {Φ : sheafColours (squareRootGerbe (lineOver L S)).deRham ⥤ C}
    {Ξ : DerivedCategory (ModuleCat.{u} (differentialOperators k S)) ⥤ C}
    [Ξ.PreservesZeroMorphisms]
    (hJ : ∀ {G : Fin 2 ⥤ sheafColours (rootedPairsOff L p v).deRham}
      {Ψ : Fin 2 ⥤ sheafColours (squareRootGerbe (lineOver L S)).deRham}
      (η : G ⟶ Ψ ⋙ colourPullback (deRhamMap (fiberProductSnd _ _))),
      (∀ j, (∃ A, Nonempty (G.obj j ≅ (colourPullback (deRhamMap (fiberProductFst _ _)) ⋙
          tensorRight ((colourPullback (deRhamMap c)).obj ((toSheafColours _).obj
            (hoObj (labelsChainSheaf hG id hv₀))))).obj A)) ∧
        ∃ M : Prestack.qcohHo.obj (op (rootedPairsOff L p v).deRham),
          (have := Prestack.quasicategory_qcoh (rootedPairsOff L p v).deRham;
            ((rootedPairsOff L p v).hoCentre (pairSign L p v)).app M = 𝟙 M) ∧
              Nonempty ((toSheafColours _).obj M ≅ G.obj j)) →
      (∀ j, (colourPullback (deRhamMap (fiberProductSnd _ _))).IsUniversalArrowTo (η.app j)) →
      Nonempty (Ψ ⋙ Φ ≅ G ⋙ colourCoefficient σ g ψ ⋙ Ξ)) :
    Φ.map ((colourPullback (deRhamMap (overTuples L z))).map
      ((tupleColours L 1).map ((hoFunctor.map N).toFunctor.map r))) = 0 := by
  have : Quasicategory (fibre (automorphicFamily.proj k H X)
      (nerveEquiv.symm (heckeObject.{u + 1} 0).points) : SSet.{u + 1}) :=
    quasicategory_fibre (automorphicFamily.proj k H X) _
  obtain ⟨κ, ⟨θ⟩, hκ, H₁⟩ := exists_naturalArrow_of_crystals hG (id : Fin 1 → Fin 1) hL hH hA hU
  obtain ⟨η, hη⟩ := H₁ hN
  let K : HoHeckeColours (X := X) hH 0 ⥤ sheafColours (labelsActionFibre L id).deRham :=
    (hoFunctor.map (𝟙 _ ≫ κ)).toFunctor ⋙ toSheafColours _
  let θ' : K ≅ hoToFiber X hH 0 ⋙ colourCrystals hL hH (wholeObj.{u} 0) (0 : Fin 1) ⋙
      colourPullback (deRhamMap (actionDisc hG hL id)) :=
    eqToIso (congrArg (fun f => (hoFunctor.map f).toFunctor ⋙ toSheafColours _)
      (Category.id_comp κ)) ≪≫ θ
  obtain ⟨η', hη'⟩ := exists_pairArrow (p := p) (v := v) hG hU (e := id) (z := z)
    (M := (hoFunctor.map (SSet.const y : heckeColours k H X 0 ⟶ _)).toFunctor ⋙ tupleColours L 1)
    (N := (hoFunctor.map N).toFunctor ⋙ tupleColours L 1) (K := K) (η := η) hη (d := d) hd
    (c := c) α
  obtain ⟨e⟩ := nonempty_arrow_iso
    (Q := hoToFiber X hH 0 ⋙ colourCrystals hL hH (wholeObj.{u} 0) (0 : Fin 1))
    (P := colourPullback (deRhamMap (actionDisc hG hL id))) θ' (R := colourPullback (deRhamMap c))
    (P' := colourPullback (deRhamMap (c.comp (actionDisc hG hL id))))
    (colourPullback_deRhamMap_comp _ _) hr
  have := monoidalPreadditive_colours (affineBase ((rootedPairsOff L p v).p.obj σ)).deRham
  let K₀ := (colourPullback (deRhamMap c)).obj
    ((toSheafColours _).obj (hoObj (labelsChainSheaf hG id hv₀)))
  have h₀ : Nonempty ((K ⋙ colourPullback (deRhamMap c)).obj a ≅ K₀) :=
    (hκ hv₀ ha).map fun i => (colourPullback (deRhamMap c)).mapIso ((toSheafColours _).mapIso i)
  exact map_eq_zero_of_products (W := colourPullback (deRhamMap (pointsTo σ)))
    (Θ := colourCoefficient σ g ψ ⋙ Ξ) (Φ := Φ) (K₀ := K₀)
    (Z := fun G => ∃ M : Prestack.qcohHo.obj (op (rootedPairsOff L p v).deRham),
      (have := Prestack.quasicategory_qcoh (rootedPairsOff L p v).deRham;
        ((rootedPairsOff L p v).hoCentre (pairSign L p v)).app M = 𝟙 M) ∧
          Nonempty ((toSheafColours _).obj M ≅ G))
    (fun {A B r} h => (congrArg Ξ.map (colourCoefficient_map_eq_zero g ψ h)).trans (Ξ.map_zero _ _))
    hJ hη' (fun j => exists_fixed_colourProduct hG hL hA hU hN hκ hd α j.as.as)
    (nonempty_iso_tensor_lineTwist e (fiberProductFst (restrictRoots L p v) (restrictRoots L p v)))
    h₀ (map_pointsTo_eq_zero_of_lineOperator (y := σ) e (z 0) hx i)

end SatakeTheory.MainEquivalence

end
