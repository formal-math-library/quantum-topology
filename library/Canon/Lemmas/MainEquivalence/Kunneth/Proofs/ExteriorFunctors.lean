import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.GerbeBunPresentable
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.ExteriorCoefficients
import Canon.Lemmas.MainEquivalence.VacuumUnique.Proofs.MapsAlong
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.RepresentedMaps

/-!
# Coefficients in the two factors of a product

Let `c` and `c'` be the coefficients of half-twisted crystals for two lines that sheaves on charts
give.  On the half-twisted crystals for the product of the lines the two sheaves give coefficients
`κ` and `κ'` with values in half-twisted crystals for the other factor.  The exterior product with
the crystal that corepresents `c'` is left adjoint to `κ`, and `κ'` takes its values to products of
this crystal with the values of `c`.

## Main results

* `MainEquivalence.isUniversalArrowTo_of_adjunction`: universal arrows from an adjunction.
* `SatakeTheory.MainEquivalence.hasCompactUnits_deRhamSpec`: charts that are affine spaces.
* `SatakeTheory.MainEquivalence.exists_reduced_squareRootPoint`: roots of lines on stacks of bundles.
* `SatakeTheory.MainEquivalence.exists_adjunction_of_isMapsAlong`: the left adjoint of a corepresented
  coefficient.
* `SatakeTheory.MainEquivalence.exists_exteriorFunctors`: the exterior product.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory SSet InfinityCat InfinityCat.Operators
  DerivedGeometry LanglandsSpectral LanglandsStatement LanglandsTheory.Hecke LanglandsSpectral.RankOne
  AlgebraicGeometry ClassicalLanglands
open DerivedGeometry.Prestack hiding deRhamMap
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open InfinityCat.SymmetricMonoidalInfinityCategory
open SatakeTheory.CoarseFunctor
open SatakeTheory.OneLabel (mapTimes)
open _root_.MainEquivalence.VacuumUnique (IsMapsAlong)

namespace MainEquivalence

/-- **Universal arrows from an adjunction**: let `c` be right adjoint to `w`, and to `T` on the
values of `Q`.  Then the values of `T` have universal arrows to those of `w`. -/
theorem isUniversalArrowTo_of_adjunction {V H C : Type*} [Category* V] [Category* H] [Category* C]
    {w : V ⥤ H} {c : H ⥤ V} (adj : w ⊣ c) {T : V ⥤ C} {Q : H ⥤ C} (ε : c ⋙ T ⟶ Q)
    (hε : ∀ v z, Function.Bijective fun g : v ⟶ c.obj z => T.map g ≫ ε.app z) (o : V) :
    Q.IsUniversalArrowTo (T.map (adj.unit.app o) ≫ ε.app (w.obj o)) := fun N => by
  refine (congrArg Function.Bijective (funext fun f => ?_)).mpr
    ((hε o N).comp (adj.homEquiv o N).bijective)
  have h := ε.naturality f
  dsimp at h
  simp [adj.homEquiv_unit, h]

end MainEquivalence

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- The structure sheaf of the de Rham prestack of an affine space is compact over every algebra. -/
theorem hasCompactUnits_deRhamSpec [Quasicategory (DGAlgebra k)] {A : CommAlgCat.{u} k} {n : ℕ}
    (i : CommAlgCat.of k (MvPolynomial (Fin n) k) ≅ A) :
    HasCompactUnits (isModuleFamily_moduleFamilyProj k) (𝟙 (DGAlgebra k))
      (dgPoints.algebra ((deRhamSpec k).obj (op A))) := by
  refine Vanishing.hasCompactUnits_algebra (Vanishing.hasCompactUnit_of_retract
    (r := dgPointsMap ((deRhamSpec k).map i.inv.op))
    (s := dgPointsMap ((deRhamSpec k).map i.hom.op)) ?_ ?_)
  · rw [← dgPointsMap_comp, ← Functor.map_comp, ← op_comp, i.inv_hom_id]
    exact (congrArg dgPointsMap ((deRhamSpec k).map_id _)).trans (dgPointsMap_id _)
  · exact (dgPointsMap_algebra ((deRhamSpec k).map i.inv.op)).symm ▸
      Vanishing.hasCompactUnit_affineSpace n

/-- Points over reduced algebras of the gerbe of square roots of a line on the stack of bundles
receive morphisms from points over reduced algebras of finite type. -/
theorem exists_reduced_squareRootPoint [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
    {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]
    {L : StackLine (bunStack C (hopfGroup k H))} (x : (squareRootGerbe L).obj)
    (hx : IsReduced ((squareRootGerbe L).p.obj x)) :
    ∃ w : (squareRootGerbe L).obj, Nonempty (w ⟶ x) ∧
      Algebra.FiniteType k ((squareRootGerbe L).p.obj w) ∧
        IsReduced ((squareRootGerbe L).p.obj w) := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.mp ‹_›
  have : IsReduced ((bunStack C (hopfGroup k H)).p.obj x.point) := hx
  obtain ⟨w, f, hw, hf⟩ := x.exists_descended (BunG.exists_descend_bunStack C hH x.point)
  exact ⟨w, ⟨f⟩, hw, isReduced_of_injective ((squareRootGerbe L).p.map f).hom hf⟩

/-- **The left adjoint of a corepresented coefficient** is the product with the half-twisted crystal
`y` that has a universal arrow from the sheaf `ε`. -/
theorem exists_adjunction_of_isMapsAlong {Y Z : ClassicalPrestack k} {M : StackLine Y}
    {ρ : Z.toBasedCategory ⥤ᵇ (squareRootGerbe M).toBasedCategory}
    {ε : (QCoh Z.deRham : SSet.{u + 1}) _⦋0⦌}
    {c : (halfTwisted M : SSet.{u + 1}) ⟶ QCoh (point k)} (hc : IsCompactlyCorepresented c)
    (h : IsMapsAlong (toPoint _) ε ((halfTwisted M).ι ≫ underlyingPullback (deRhamMap ρ)) c)
    {y : (QCoh (squareRootGerbe M).deRham : SSet.{u + 1}) _⦋0⦌}
    (hy : y ∈ (halfTwisted M).obj (op ⦋0⦌))
    {η : hoObj ε ⟶ (sheafPullback (deRhamMap ρ)).obj (hoObj y)}
    (hη : ∀ N ∈ (halfTwisted M).obj (op ⦋0⦌), Function.Bijective
      fun f : hoObj y ⟶ hoObj N => η ≫ (sheafPullback (deRhamMap ρ)).map f) :
    ∃ v : (QCoh (point k) : SSet.{u + 1}) ⟶ halfTwisted M,
      IsTensorWith y (underlyingPullback (toPoint _)) (v ≫ (halfTwisted M).ι) ∧
        Nonempty (StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_halfTwisted M) v ⊣
          StableHomotopy.map _ _ c) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hH := isStableCategory_halfTwisted M
  have := hH.quasicategory
  have hP := isStableCategory_qcoh (point k)
  have := hP.quasicategory
  have := quasicategory_qcoh Z.deRham
  have := quasicategory_qcoh (squareRootGerbe M).deRham
  obtain ⟨A, v, -, hv, hR⟩ := hc
  obtain ⟨Ψ, hΨ, hκ⟩ := h
  let P₀ : SSet.QCat.{u + 1} := ⟨(QCoh (point k) : SSet.{u + 1}), hP.quasicategory⟩
  let H₀ : SSet.QCat.{u + 1} := ⟨(halfTwisted M : SSet.{u + 1}), hH.quasicategory⟩
  obtain ⟨adj⟩ := nonempty_adjunction_of_isRightAdjointOn (C := P₀) (D := H₀)
    (Ψ := ObjectProperty.homMk v) (c := ObjectProperty.homMk c) hR
  let adj' : StableHomotopy.map hP hH v ⊣ StableHomotopy.map hH hP c :=
    adj.homotopyCategoryAdjunction
  refine ⟨v, ?_, ⟨adj'⟩⟩
  have h' := exists_bijective_map_of_isRightAdjointOn hH hP (isStableCategory_qcoh _) hκ
  rw [StableHomotopy.map_comp (hD := isStableCategory_qcoh _) (halfTwisted M).ι] at h'
  obtain ⟨ε₀, hε₀⟩ := h'
  have hu := _root_.MainEquivalence.isUniversalArrowTo_of_adjunction adj' ε₀ hε₀
    (unitObject (point k))
  have hη' : (ofHalfTwisted M ⋙ hoPull (deRhamMap ρ)).IsUniversalArrowTo
      (N := (hoObj (⟨y, hy⟩ : (halfTwisted M : SSet.{u + 1}) _⦋0⦌) :
        hoFunctor.obj (halfTwisted M : SSet.{u + 1}))) η := fun N => by
    obtain ⟨N, rfl⟩ : ∃ x : (halfTwisted M : SSet.{u + 1}) _⦋0⦌, hoObj x = N := ⟨N.as.as, rfl⟩
    exact (hη N.1 N.2).comp ((Functor.FullyFaithful.ofFullyFaithful (ofHalfTwisted M)).map_bijective
      (hoObj (⟨y, hy⟩ : (halfTwisted M : SSet.{u + 1}) _⦋0⦌)) (hoObj N))
  obtain ⟨e, he⟩ := exists_invertibleEdge_of_isTensorWith hΨ
  obtain ⟨a, ha⟩ := exists_invertibleEdge_of_isTensorWith hv
  have he' := (isInvertibleEdge_iff_isIso_class e).1 he
  have ha' := (isInvertibleEdge_iff_isIso_class a).1 ha
  let i₁ : (StableHomotopy.map hP (isStableCategory_qcoh _) Ψ).obj (unitObject (point k)) ≅
      (hoObj ε : hoFunctor.obj (QCoh Z.deRham : SSet.{u + 1})) := @asIso _ _ _ _ _ he'
  let i₂ : (ofHalfTwisted M).obj ((StableHomotopy.map hP hH v).obj (unitObject (point k))) ≅
      (hoObj A.1 : hoFunctor.obj (QCoh (squareRootGerbe M).deRham : SSet.{u + 1})) :=
    @asIso _ _ _ _ _ ha'
  obtain ⟨j⟩ := nonempty_iso_of_isUniversalArrowTo
    (R := ofHalfTwisted M ⋙ hoPull (deRhamMap ρ)) i₁ hu hη'
  let i₃ : (hoObj A.1 : hoFunctor.obj (QCoh (squareRootGerbe M).deRham : SSet.{u + 1})) ≅ hoObj y :=
    i₂.symm ≪≫ (ofHalfTwisted M).mapIso j
  obtain ⟨b, hb⟩ := exists_isInvertibleEdge_of_iso i₃
  exact hv.congr (isSymmetricMonoidal_qcohProj hm _) (areNaturallyEquivalent_refl _)
    (FoundationalLemmas.MonoidalTensor.areNaturallyEquivalent_const_of_isInvertibleEdge hb)
    (areNaturallyEquivalent_refl _)

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {X Y W Z Z' : ClassicalPrestack k} {L : StackLine X} {M : StackLine Y} {L₀ : StackLine W}
  {x : ((squareRootGerbe L).prod (squareRootGerbe M)).toBasedCategory ⥤ᵇ
    (squareRootGerbe L₀).toBasedCategory} (h : IsRootProduct hm x)
  {ρ : Z.toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory}
  {ε : (QCoh Z.deRham : SSet.{u + 1}) _⦋0⦌} (hε : IsDualisable (qcohProj Z.deRham) ε)
  {ρ' : Z'.toBasedCategory ⥤ᵇ (squareRootGerbe M).toBasedCategory}
  {ε' : (QCoh Z'.deRham : SSet.{u + 1}) _⦋0⦌}

include h hε

/-- **Coefficients in the two factors of a product.**  The left adjoint `l` of the coefficient `κ`
in the second factor is the exterior product with the crystal that corepresents `c'`, so the
coefficient `κ'` in the first factor takes its values to products of this crystal. -/
theorem exists_exteriorFunctors
    (hZ : HasCompactUnits (isModuleFamily_moduleFamilyProj k) (𝟙 (DGAlgebra k))
      (dgPoints.algebra Z.deRham))
    {B : (QCoh (squareRootGerbe M).deRham : SSet.{u + 1}) _⦋0⦌}
    {η : hoObj ε' ⟶ (sheafPullback (deRhamMap ρ')).obj (hoObj B)}
    (hη : (sheafPullback (deRhamMap ρ')).IsUniversalArrowTo η)
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
    (hc : IsMapsAlong (toPoint _) ε ((halfTwisted L).ι ≫ underlyingPullback (deRhamMap ρ)) c)
    {c' : (halfTwisted M : SSet.{u + 1}) ⟶ QCoh (point k)} (hM : IsCompactlyCorepresented c')
    (hc' : IsMapsAlong (toPoint _) ε' ((halfTwisted M).ι ≫ underlyingPullback (deRhamMap ρ')) c')
    {κ : (halfTwisted L₀ : SSet.{u + 1}) ⟶ halfTwisted L}
    (hκ : IsMapsAlong (deRhamMap (prodFst (squareRootGerbe L) Z'))
      ((underlyingPullback (deRhamMap (prodSnd (squareRootGerbe L) Z'))).app _ ε')
      ((halfTwisted L₀).ι ≫ underlyingPullback
        (deRhamMap ((mapTimes (squareRootGerbe L) ρ').comp x))) (κ ≫ (halfTwisted L).ι))
    {κ' : (halfTwisted L₀ : SSet.{u + 1}) ⟶ halfTwisted M}
    (hκ' : IsMapsAlong (deRhamMap (prodSnd Z (squareRootGerbe M)))
      ((underlyingPullback (deRhamMap (prodFst Z (squareRootGerbe M)))).app _ ε)
      ((halfTwisted L₀).ι ≫ underlyingPullback
        (deRhamMap ((timesMap ρ (squareRootGerbe M)).comp x))) (κ' ≫ (halfTwisted M).ι)) :
    ∃ (l : StableHomotopy (isStableCategory_halfTwisted L) ⥤
        StableHomotopy (isStableCategory_halfTwisted L₀))
      (w : StableHomotopy (isStableCategory_qcoh (point k)) ⥤
        StableHomotopy (isStableCategory_halfTwisted M)),
      Nonempty (l ⊣ StableHomotopy.map _ _ κ) ∧ Nonempty (w ⊣ StableHomotopy.map _ _ c') ∧
        Nonempty (l ⋙ StableHomotopy.map _ _ κ' ≅ StableHomotopy.map _ _ c ⋙ w) := by
  obtain ⟨Ψ, hΨ, hκ⟩ := hκ
  obtain ⟨Ψ', hΨ', hκ'⟩ := hκ'
  obtain ⟨Ψ₁, hΨ₁, hc⟩ := hc
  obtain ⟨y, hy, ⟨η', hη'⟩, l, hl, ⟨i⟩⟩ := exists_leftAdjoint_factorCoefficient hm h hη hΨ
    hκ
  obtain ⟨v, hv, hw⟩ := exists_adjunction_of_isMapsAlong hM hc' hy hη'
  exact ⟨l, _, hl, hw, nonempty_comp_factorCoefficient_iso hm hZ hε hΨ' hκ' hΨ₁ hc hv i⟩

end SatakeTheory.MainEquivalence

end
