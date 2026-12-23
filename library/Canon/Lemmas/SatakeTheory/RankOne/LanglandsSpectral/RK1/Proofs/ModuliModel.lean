import Canon.Lemmas.DerivedGeometry.Postnikov.DiscreteFibres
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.OpenLocus.Proofs.FiniteType
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.ModuliPoints

/-!
# The model in degree zero of the rigidified local systems of rank one

For a smooth projective curve the stack of the scheme carrying the terminal rigidified line with
connection maps to the local systems of rank one rigidified at the point, by a weak equivalence
on the points over discrete algebras, and its points there have points as loops.

See more: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, p. 13.

## Main results

* `LanglandsSpectral.exists_isWeakEquivalence_fibre_of_discrete`
* `LanglandsSpectral.exists_moduliModel`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry ClassicalLanglands DerivedGeometry SatakeTheory.RankOne.DerivedGeometry
  InfinityCat InfinityCat.mappingFibration SatakeTheory.RankOne.InfinityCat.mappingFibration
open CommDGAlgCat LanglandsStatement SatakeTheory.RankOne.LanglandsStatement DeRhamCrystal HopfAlgebra
  HopfAlgebra.AffineTorsor
open SatakeTheory.RankOne.LanglandsStatement.PointedPoints (vertex)
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd)
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open SSet (overFibreMap leftFibrations)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

/-- **The fibre over a discrete dg algebra is one over an ordinary algebra**, up to weak
equivalence. -/
theorem exists_isWeakEquivalence_fibre_of_discrete {k : Type u} [CommRing k] [Algebra ℚ k]
    {W : Over (animatedAlgebras k : SSet.{u + 1})} (hW : leftFibrations W.hom)
    {B : CommDGAlgCat.{u} k} (hB : ∀ i ≠ 0, B.obj.deg i = ⊥) :
    ∃ (R : CommAlgCat.{u} k)
      (φ : pullback W.hom (SSet.const (X := Δ[0])
          ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm R))) ⟶
        algebraFibre W B), HigherCat.IsWeakEquivalence φ := by
  have := animatedAlgebras.quasicategory k
  have hmem : ∀ x : B.obj.carrier, x ∈ zeroCycles B := by
    intro x
    have hx : x ∈ B.obj.deg 0 := by
      classical
      rw [← DirectSum.sum_support_decompose B.obj.deg x]
      refine sum_mem fun i _ => ?_
      by_cases hi : i = 0
      · subst hi
        exact Submodule.coe_mem _
      · rw [(Submodule.eq_bot_iff _).1 (hB i hi) _ (Submodule.coe_mem _)]
        exact zero_mem _
    exact ⟨hx, (Submodule.eq_bot_iff _).1 (hB (0 - 1) (by decide)) _ (B.obj.d_mem hx)⟩
  let R := CommAlgCat.of k (zeroCycles B)
  let A := ofAlgebra k (zeroCycles B)
  let g : A ⟶ B := ofZeroCyclesHom (AlgHom.id k (zeroCycles B))
  have hA : ∀ i : ℤ, i < 0 → A.obj.deg i = ⊥ := fun i hi =>
    (Submodule.eq_bot_iff _).2 fun a ha => eq_zero_of_mem_degreeZeroDeg hi.ne ha
  have hres : ∀ {C : CommDGAlgCat.{u} k}, (∀ i : ℤ, i < 0 → C.obj.deg i = ⊥) →
      IsHomologyBijective (DerivedGeometry.resolutionProj C) := fun {C} hC =>
    isHomologyBijective_of_surjective _
      (surjective_resolutionProj C fun i hi a ha => (Submodule.mem_bot k).1 (hC i hi ▸ ha))
      (resolutionProj_exists_primitive C)
  have hg : IsHomologyBijective (resolutionMap g) := by
    refine (hres fun i hi => hB i hi.ne).of_trans ?_
    rw [resolutionMap_proj]
    exact (hres hA).trans (isHomologyBijective_of_surjective g (fun x => ⟨⟨x, hmem x⟩, rfl⟩)
      fun a ha _ => ⟨0, map_zero _, (map_zero _).trans (Subtype.ext ha).symm⟩)
  obtain ⟨ψ, hψ⟩ := SSet.exists_isWeakEquivalence_fibre hW
    ((DerivedGeometry.edgeOfHom (resolvedAlgebra A) (resolvedAlgebra B)
      (homOfMap (resolutionMap g))).map
      (toAnimated k))
    (InfinityCat.IsInvertibleEdge.map hg.isInvertibleEdge (toAnimated k))
  obtain ⟨e, he⟩ := (areNaturallyEquivalent_resolvedPoints_toAnimated k).symm.exists_edge
    (nerveEquiv.symm R)
  obtain ⟨φ, hφ⟩ := SSet.exists_isWeakEquivalence_fibre hW e he
  have hv : (resolvedPoints k ≫ toAnimated k).app (op ⦋0⦌) (nerveEquiv.symm R) =
      resolvedPoint A :=
    congrArg (fun v => (toAnimated k).app _ ((CoherentNerve.ofNerve _).app _ v))
      (ComposableArrows.ext₀ rfl)
  refine ⟨R, φ ≫ eqToHom (congrArg (fun v => pullback W.hom (SSet.const (X := Δ[0]) v)) hv) ≫ ψ,
    hφ.comp ((HigherCat.isWeakEquivalence_of_isIso _).comp hψ)⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {S : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor (multiplicativeGroup k) (X ⊗ S)} {c : P.ConnectionAlongFst} {σ : S ⟶ P.tot}

/-- **The stack of the moduli is a model of the rigidified local systems in degree zero.** -/
theorem exists_moduliModel (hσ : σ ≫ P.proj = sectionAlong p S)
    (hterm : ∀ (T : Over (Spec (CommRingCat.of k)))
      (Q : SchemeTorsor (multiplicativeGroup k) (X ⊗ T))
      (c' : Q.ConnectionAlongFst) (σ' : T ⟶ Q.tot), σ' ≫ Q.proj = sectionAlong p T →
      ∃! h : T ⟶ S, ∃! m : SchemeTorsor.MapOver (X ◁ h) Q P,
        m.Commutes (firstOver X ◁ h) (whisker_exchange (firstSnd X) h)
          (whisker_exchange (firstFst X) h) c'.iso c.iso ∧ σ' ≫ m.hom = h ≫ σ)
    {Z : Prestack k} {η : classifyingPoints k (LaurentPolynomial k) ⟶ Z.obj}
    (hη : IsClassifyingStack k (LaurentPolynomial k) η)
    (e : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ Z.obj)
    (he : e.left.app (op ⦋0⦌) ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (nerveEquiv.symm (CommAlgCat.of k k))) =
        η.left.app (op ⦋0⦌) (trivialTorsor k (LaurentPolynomial k)))
    {Q : Over (animatedAlgebras k : SSet.{u + 1})} {ι : (schemeOrdinaryPoints k).obj S ⟶ Q}
    (hι : SSet.IsUniversalMapTo IsDerivedStack ι) :
    ∃ (ψ : (ClassicalPrestack.torsors k (LaurentPolynomial k)).animatedPoints ⟶ Z.obj)
      (ρ : SSet.ArrowRetraction.arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶
        (schemeDeRham X).obj.left)
      (hρ : ρ ≫ (schemeDeRham X).obj.hom =
        SSet.ArrowRetraction.arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _))
      (f : (schemeOrdinaryPoints k).obj S ⟶ (localSystems X Z).obj)
      (a : Q ⟶ pathFibreProduct (evalSection (LanglandsStatement.pointSection p) Z.obj) e),
      AreNaturallyEquivalentOver Z.obj.hom
          (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k (LaurentPolynomial k)) ≫
            ψ).left η.left ∧
        (∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence (torsorValue A ψ)) ∧
        SSet.ArrowRetraction.constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρ =
          pullback.fst (schemeDeRham X).obj.hom (𝟙 _) ∧
        IsClassifyingFamily (CategoryOfElements.π
          ((Scheme.schemePoints (CommRingCat.of k)).obj S)) (ReductionPoint.forget X) ψ ρ hρ
          (LanglandsStatement.classicalPointsMap X) (familyTorsors P c) f ∧
        AreNaturallyEquivalentOver (localSystems X Z).obj.hom
          (ι ≫ a ≫ pathFibreProduct.fst (evalSection (LanglandsStatement.pointSection p) Z.obj)
            e).left f.left ∧
        (∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
          HigherCat.IsWeakEquivalence (overFibreMap a (resolvedPoint B))) ∧
        ∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
          ∀ z : Δ[0] ⟶ algebraFibre Q B,
            HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback z z)) := by
  have := animatedAlgebras.quasicategory k
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 _
  have hT := isEquivalence_toAnimated k
  obtain ⟨ψ, hψη, hψ⟩ := exists_torsorsMap_fibrewise hT hη
    (fun R => isInitialOver_torsorArrows_of_finiteType hη R)
  obtain ⟨ρ, hρ, hρc⟩ := InfinityCat.mappingFibration.exists_transport
    (schemeDeRham X).property
  let B₀ : ObjectProperty (LocalSystemPoint X (multiplicativeGroup k)) := fun _ => True
  obtain ⟨g, hg, hgR⟩ := exists_classifyingFamily_connectionTorsors B₀ ψ hψ ρ hρ hρc
  let F : SchemePoint S ⥤ B₀.FullSubcategory := B₀.lift (pullbackPoints P c) fun _ => _root_.trivial
  let f : (schemeOrdinaryPoints k).obj S ⟶ (localSystems X Z).obj :=
    restrictionMap (propertyAlgebras B₀) F ≫ g
  have hf : IsClassifyingFamily (CategoryOfElements.π
      ((Scheme.schemePoints (CommRingCat.of k)).obj S)) (ReductionPoint.forget X) ψ ρ hρ
      (LanglandsStatement.classicalPointsMap X) (familyTorsors P c) f :=
    isClassifyingFamily_comp hg F
  obtain ⟨a, ha⟩ := exists_moduliMap p P c hσ e hη.2.1 hρc hψη he hf hι
  have hS : leftFibrations (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))).hom :=
    MorphismProperty.id_mem SSet.leftHornInclusions.{u + 1}.rlp _
  have hR := pathFibreProduct.leftFibrations_hom
    (evalSection (LanglandsStatement.pointSection p) Z.obj) e
    (localSystems X Z).property hS Z.property
  refine ⟨ψ, ρ, hρ, f, a, hψη, hψ, hρc, hf, ha, fun B hB => ?_, fun B hB z => ?_⟩
  · exact isWeakEquivalence_fibre_resolvedPoint_of_discrete hι.1 hR a
      (fun R => isWeakEquivalence_overFibreMap_moduliMap p hσ hterm e (B := B₀)
        (fun _ => _root_.trivial) hρc hψη hψ he hg (fun R => hgR R fun _ _ => _root_.trivial) hι ha
        R) hB
  · obtain ⟨R, φ, hφ⟩ := exists_isWeakEquivalence_fibre_of_discrete hι.1 hB
    have := kanComplex_fibre_of_leftFibration hι.1 (vertex R)
    have := kanComplex_fibre_of_leftFibration hι.1 (resolvedPoint B)
    have hπ : leftFibrations (nerveMap (CategoryOfElements.π
        ((Scheme.schemePoints (CommRingCat.of k)).obj S))) :=
      (ClassicalPrestack.ofFunctor
        ((Scheme.schemePoints (CommRingCat.of k)).obj S)).leftFibrations_pointsProjection
    have : SSet.KanComplex (pullback (Over.mk (nerveMap (CategoryOfElements.π
        ((Scheme.schemePoints (CommRingCat.of k)).obj S)))).hom
        (SSet.const (X := Δ[0]) (nerveEquiv.symm R))) :=
      kanComplex_fibre_of_leftFibration hπ _
    exact HigherCat.isWeakEquivalence_toUnit_loops_of_isWeakEquivalence' hφ
      (HigherCat.isWeakEquivalence_toUnit_loops_of_isWeakEquivalence'
        (isWeakEquivalence_fibrePushforward_schemePoints hι R)
        (isWeakEquivalence_toUnit_loops_schemePoints R)) z

end SatakeTheory.RankOne.LanglandsSpectral
