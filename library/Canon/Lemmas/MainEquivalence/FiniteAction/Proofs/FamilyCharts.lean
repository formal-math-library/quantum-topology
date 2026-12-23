import Canon.Lemmas.LanglandsSatake.Convolution.LiftLinear
import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.TruncatedCharts
import Canon.Lemmas.MainEquivalence.Families.NoetherianOperators
import Canon.Lemmas.MainEquivalence.FiniteAction.Proofs.FamilyValues
import Canon.Lemmas.MainEquivalence.FiniteAction.Proofs.FiniteCharts
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.BundleDegrees

/-!
# Crystals of families that are perfect in a larger stack

Let `W` be a perfect stack that is affine over a perfect stack `Y`, with a connective ideal that has
a dual, and `e` a functor from sheaves on `W` to half-twisted crystals that is right exact up to a
shift and has a right adjoint that preserves coproducts. Let `S` be the affine scheme of an algebra
`R` of finite type and `N` a sheaf on `S × W` whose direct image in `S × Y` is connective and has a
dual. Then the crystal `e N` is finite on charts, as a module over `R` and the differential
operators.

## Main results

* `CategoryTheory.Functor.finite_tensorModule`: finite values of a functor.
* `SatakeTheory.MainEquivalence.hasFiniteCharts_of_exactPairing`: the theorem.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne MonoidalCategory
  AlgebraicGeometry LanglandsStatement ClassicalLanglands SatakeTheory.CoarseFunctor
  SatakeTheory.CoarseFunctor.Joint TensorProduct
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

/-- **A value of a functor** is a finite module over `R ⊗ Λ` for an action that comes from one on
the source, if the value of the family of modules is. -/
theorem CategoryTheory.Functor.finite_tensorModule {k R Λ : Type u} [Field k] [CommRing R]
    [Algebra k R] [Ring Λ] [Algebra k Λ] {C : Type*} [Category* C] [Preadditive C]
    [CategoryTheory.Linear k C] [HasShift C ℤ] (φ : R →ₐ[k] CatCenter C) (T : C ⥤ ModuleCat.{u} Λ)
    [T.Additive] [T.Linear k] {X : C}
    (h : Module.Finite (R ⊗[k] Λ) ((T.familyModule φ).obj (X⟦(0 : ℤ)⟧)))
    {β : R →ₐ[k] End (T.obj X)} (hβ : ∀ r, β r = T.map ((φ r).app X)) :
    letI := ModuleCat.tensorModule β
    Module.Finite (R ⊗[k] Λ) (T.obj X) := by
  obtain rfl : β = T.valueAction φ X := AlgHom.ext hβ
  have h' := Module.Finite.equiv
    ((T.familyModule φ).mapIso ((shiftFunctorZero C ℤ).app X)).toLinearEquiv
  exact h'

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  (hG : HopfAlgebra.IsReductive k H) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap
  linearColours hasCoproductsColours

variable [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {S W Y : Prestack k}
  {R : Type u} [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
  {y : (dgPoints S : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y)
  (hO : ∀ n : ℤ, n ≠ 0 → Subsingleton ((𝟙_ (ColoursQCoh hm S))⟦n⟧ ⟶ 𝟙_ (ColoursQCoh hm S)))
  {ρ : R →ₐ[k] End (𝟙_ (ColoursQCoh hm S))} (hρ : Function.Surjective ρ)
  {G : ColoursQCoh hm (prod S W) ⥤ ColoursQCoh hm W}
  (adj : pullbackColourMap hm (prod.snd S W) ⊣ G)

include hy hO hρ adj hG

/-- **Crystals of families that are perfect in a larger stack** are finite on charts. -/
theorem hasFiniteCharts_of_exactPairing (hY : IsPerfectArtinStack Y)
    (hW : IsPerfectArtinStack W) {i : W ⟶ Y} (hi : IsAffineMorphism (Hom.points i))
    {Q : ColoursQCoh hm Y} (hQ : IsUnitFibre (pullbackColourMap hm i) Q)
    (hQc : isConnective hm Y Q) (hQd : ∃ Q', Nonempty (ExactPairing Q Q'))
    {e : StableHomotopy (isStableCategory_qcoh W) ⥤ StableHomotopy (isStableCategory_halfTwisted L)}
    {c : StableHomotopy (isStableCategory_halfTwisted L) ⥤ StableHomotopy (isStableCategory_qcoh W)}
    (adjc : e ⊣ c) [∀ J : Type u, PreservesColimitsOfShape (Discrete J) c] [c.CommShift ℤ]
    [c.IsTriangulated] [e.Additive] [(e ⋙ ofHalfTwisted L).Linear k] {d : ℤ}
    (hd : ∀ E, connectiveHo W E → (halfTwistedTStructure hG L).le d (e.obj E))
    {I : ColoursQCoh hm (prod S W) ⥤ ColoursQCoh hm (prod S Y)}
    (adjI : pullbackColourMap hm (prod.map (𝟙 S) i) ⊣ I) {N : ColoursQCoh hm (prod S W)}
    (hN : isConnective hm _ (I.obj N)) (hN' : ∃ E, Nonempty (ExactPairing (I.obj N) E))
    (β : R →ₐ[k] End ((ofHalfTwisted L).obj (e.obj ((toColours hm _).inv.obj (G.obj N)))))
    (hβ : ∀ a, β a = (ofHalfTwisted L).map
      (e.map ((toColours hm _).inv.map (G.map ((fstAction ρ _ a).app N))))) :
    HasFiniteCharts β := by
  intro w _ n cw j hw
  have := adj.right_adjoint_additive
  have := linear_pullbackColourMap hm (prod.snd S W)
  have : G.Linear k := adj.linear_rightAdjoint
  have : IsNoetherianRing (R ⊗[k] differentialOperators k ((squareRootGerbe L).p.obj w)) := by
    have := Algebra.FiniteType.isNoetherianRing k R
    have := Algebra.FiniteType.isNoetherianRing R (R ⊗[k] (squareRootGerbe L).p.obj w)
    exact cw.isNoetherianRing_tensor
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh W)) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_qcoh _)
  -- the functor of the modules on the chart
  let E := toColours hm W
  let : E.CommShift ℤ := (chosenColours hm W).commShift
  have : E.IsTriangulated := (chosenColours hm W).isTriangulated
  let a : E ⊣ E.inv := E.asEquivalence.toAdjunction
  let : E.inv.CommShift ℤ := a.rightAdjointCommShift ℤ
  have := a.commShift_of_leftAdjoint ℤ
  have : E.inv.IsTriangulated := a.isTriangulated_rightAdjoint
  have : E.inv.Linear k := a.linear_rightAdjoint
  let : e.CommShift ℤ := adjc.leftAdjointCommShift ℤ
  have := adjc.commShift_of_rightAdjoint ℤ
  have : e.IsTriangulated := adjc.isTriangulated_leftAdjoint
  let J := ofHalfTwisted L
  let C := shiftFunctor (StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham)) j ⋙
    chartModule w
  have : C.IsHomological := isHomological_shift _ j
  let V := E.inv ⋙ (e ⋙ J) ⋙ C
  have : V.Linear k := inferInstance
  have : V.IsHomological := inferInstance
  have (A : Type u) : PreservesColimitsOfShape (Discrete A) V := by
    have := adjc.leftAdjoint_preservesColimits
    infer_instance
  have hJ (F : ColoursQCoh hm W) (m : ℤ) : Nonempty (V.obj (F⟦m⟧) ≅
      (chartModule w).obj ((J.obj (e.obj (E.inv.obj F)))⟦m + j⟧)) :=
    ⟨(C.mapIso (((E.inv ⋙ e ⋙ J).commShiftIso m).app F)) ≪≫ (chartModule w).mapIso
      ((shiftFunctorAdd _ m j).symm.app _)⟩
  have hH (F) (hF : factorsFiniteSums.{u} (ColoursQCoh hm Y) F) :
      Module.Finite (differentialOperators k ((squareRootGerbe L).p.obj w))
        (V.obj ((pullbackColourMap hm i).obj F)) := by
    obtain ⟨F', ⟨_⟩⟩ := exists_exactPairing_of_factorsFiniteSums hY hF
    let _ := Functor.Monoidal.mapExactPairing (pullbackColourMap hm i) F F'
    have h₁ := factorsFiniteSums_of_exactPairing hW ((pullbackColourMap hm i).obj F)
      ((pullbackColourMap hm i).obj F')
    have a' : E.inv ⊣ E := E.asEquivalence.symm.toAdjunction
    have h₂ := Triangulated.factorsFiniteSums_obj a' h₁
    have h₃ := Triangulated.factorsFiniteSums_obj adjc h₂
    exact (finite_chartModule w cw (factorsFiniteSums_chartRestriction hG ⟨w, ‹_›, hw⟩ h₃)).1 j
  have hd' (F) (hF : isConnective hm W F) (m : ℤ) (hm' : d - j < m) :
      Subsingleton (V.obj (F⟦m⟧)) := by
    obtain ⟨r⟩ := hJ F m
    have h₁ := ((isReadOn_halfTwistedTStructure hG L).le_iff d _).1 (hd _ hF) ⟨w, ‹_›, hw⟩ (m + j)
      (sub_lt_iff_lt_add.1 hm')
    have h₂ := ((isZero_chartHomology_iff w hw _).1 h₁).of_iso
      (r ≪≫ (chartModule w).mapIso ((J.commShiftIso (m + j)).app _).symm)
    exact ModuleCat.subsingleton_of_isZero h₂
  exact Functor.finite_tensorModule (fstAction ρ W) (G ⋙ V) (finite_familyModule_of_exactPairing hy
    hO hρ adj V hY hW hi hQ hQc hQd hH hd' adjI hN hN' 0) fun a => congrArg C.map (hβ a)

end SatakeTheory.MainEquivalence
