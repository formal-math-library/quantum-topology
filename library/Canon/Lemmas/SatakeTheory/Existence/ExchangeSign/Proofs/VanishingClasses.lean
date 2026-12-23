import Canon.Lemmas.LanglandsTheory.Hecke.CrossRoots.Fibrations
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.GenericTranslation
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.TranslationClass
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Exchange.ConvolvedValues
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Proofs.GrassmannianClasses
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Proofs.LeafBounds

/-!
# Classes above the bound at convolutions

A sheaf bounded by positions has no classes above `-⟨2ρ, l⟩` at the output of a convolution whose
steps are the translations by cocharacters with the dominant sum `l`.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main results

* `SatakeTheory.eq_of_isClassAt`: the classes at points of the Grassmannian.
* `SatakeTheory.exists_grassmannianPoint_of_hom`: outputs of translation chains as such points.
* `SatakeTheory.SignDiagram.eq_of_hasPositionBound`: the classes at the output of a sign diagram.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet AlgebraicGeometry InfinityCat CommDGAlgCat
  DerivedGeometry DerivedGeometry.Koszul ClassicalLanglands LanglandsStatement
  FactorisationOperation LanglandsTheory LanglandsTheory.UnitAssociative LanglandsSpectral
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open LanglandsTheory.Hecke (outputPart toOutputPart chainBase_existsUnique_factor)
open LanglandsTheory.Translations (stepsOperation translationPoint translationChain translationHom)

namespace SatakeTheory

/-- Classes in a degree without homology agree. -/
theorem ClassTuple.eq_of_homologyVanishes {k : Type u} [CommRing k] {ξ η : ClassTuple k} {n : ℤ}
    (h : ξ.vertex = η.vertex) (hn : ∀ q, ((vertexTuple ξ.vertex).obj q).HomologyVanishes n)
    (hξ : ∀ q, (ξ.cls q).1 = n) (hη : ∀ q, (η.cls q).1 = n) : ξ = η := by
  obtain ⟨v, x⟩ := ξ
  obtain ⟨w, y⟩ := η
  obtain rfl : v = w := h
  refine congrArg _ (funext fun q => ?_)
  have key : ∀ c : VertexClass v q, c.1 = n → c = ⟨n, 0⟩ := by
    rintro ⟨_, c⟩ rfl
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
    exact congrArg (Sigma.mk _) ((QuotientAddGroup.eq_zero_iff _).2
      (AddSubgroup.mem_addSubgroupOf.2 (hn q z.2)))
  exact (key _ (hξ q)).trans (key _ (hη q)).symm

/-- The map of operations of an identification of chains. -/
theorem operation_eqToHom_chain {k : Type u} [Field k] {X G : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] [GrpObj G] {C C' : ChainPoint.{u, u + 1} X G} (h : C = C') :
    ChainPoint.Hom.operation (eqToHom h) = eqToHom (congrArg ChainPoint.operation h) := by
  subst h
  rfl

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {T : HopfAlgebra.BorelTorus k H Λ} {l : Λ →+ ℤ}

section Classes

variable {P : OperationTest (ReducedTest.operation (RootedChainPoint.toBase k H X)) ⥤
    RootedChainPoint.{u, u + 1} k H X}
  (m : Comma.fst (ReducedTest.operation (RootedChainPoint.toBase k H X)) (𝟭 _) ⋙
    Comma.fst _ _ ⟶ P)
  {G : (nerve (OperationTest (ReducedTest.operation (RootedChainPoint.toBase k H X))) :
    SSet.{u + 1}) ⟶ dgPointsOver (automorphicPoints.toAlgebras k H X)}
  (hG : G ≫ spaceOperations k H X = smallNerveMap (Comma.snd _ _))
  (hα : G ≫ spaceAlgebras k H X =
    nerveMap (Comma.fst (ReducedTest.operation (RootedChainPoint.toBase k H X)) (𝟭 _)) ≫
      ReducedTest.algebras (RootedChainPoint.toBase k H X))
  (hP : G ≫ pullback.fst _ _ ≫ automorphicPoints.toChains k H X = nerveMap P)
  (hm : ∀ z, ∃ h : ((RootedChainPoint.toBase k H X).obj (P.obj z)).1 = z.right,
    ((RootedChainPoint.toBase k H X).map (m.app z)).1 = z.hom ≫ eqToHom h.symm)

include m hα hP hm in
/-- **Classes of a sheaf bounded by positions above the bound** at a point of the Grassmannian over
a field agree. -/
theorem eq_of_isClassAt (hH : HopfAlgebra.IsReductive k H)
    {A : SheafHo (spaceOperations k H X) (spaceAlgebras k H X)}
    {hA : (A.as.as : (localHeckeSheaves k H X) _⦋0⦌).1 =
      ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))}
    (hbound : HasPositionBound T (A.as.as : (localHeckeSheaves k H X) _⦋0⦌) hA)
    {L : CommAlgCat.{u} k} (hL : IsField L) {B : (grassmannianGerbe k H X 0).obj}
    (hB : (RootedChainPoint.toBase k H X).obj B.obj.point =
      (operationAt (𝟙 (steps.{u + 1} 1)) (0 : Fin 1), L)) (hl : T.IsDominant l)
    (hs : HasPositionShape B.obj T l) {n : ℤ} (hn : -(l T.twoRho) < n) {ξ ξ' : ClassTuple k}
    (hξ : IsClassAt hG A (ReducedTest.mark hB) ξ) (hξ' : IsClassAt hG A (ReducedTest.mark hB) ξ')
    (h : ∀ q, (ξ.cls q).1 = n) (h' : ∀ q, (ξ'.cls q).1 = n) : ξ = ξ' := by
  obtain ⟨R, y, χ, v, hR, hy, hv, hvn⟩ := exists_grassmannianValue m hG hα hP hm
    (leftFibrations_chains (X := X) hH).1 hA hL hB
  obtain rfl := (hv ξ).1 hξ
  exact ClassTuple.eq_of_homologyVanishes ((hv ξ').1 hξ').symm
    (fun q => (hvn n q).2 (hbound hR hy (𝟙 _) (isField_classicalPointAt hR hy) hl
      (hasPositionShape_of_hom χ.hom hs) hn)) h h'

end Classes

section Outputs

variable [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X}

/-- **A chain with roots under a translation point is that of a point of the Grassmannian** of the
shape of the cocharacter, where units have square roots. -/
theorem exists_grassmannianPoint_of_hom (hH : HopfAlgebra.IsReductive k H) (hR : IsField R)
    {v : (functionsFunctor.obj ((Translations.offNode (Translations.isHecke_outputPart.{u} 0)).disc
      fun _ => x) : Type u)ˣ} (hv : Translations.IsCoordinate v)
    {C : RootedChainPoint.{u, u + 1} k H X} [IsLocalRing C.chain.algebra]
    (hsq : ∀ c : C.chain.algebra, IsUnit c → IsSquare c)
    (hC : C.chain.operation = identity (FactorisationColour.whole 0 true))
    (f : (translationPoint (p := 0) T v l).1 ⟶ C.chain)
    (hf : ChainPoint.Hom.operation f = eqToHom hC.symm) :
    ∃ B : (grassmannianGerbe k H X 0).obj, B.obj.point = C ∧ HasPositionShape B.obj T l := by
  obtain ⟨ϖ, hϖ, hv⟩ := hv
  obtain ⟨A, hA, hs, hRA, -⟩ :=
    exists_translationGrassmannianPoint (P := T) (l := l) hH hR hϖ hv
  have : IsLocalRing A.point.chain.algebra := by
    let _ : Field R := hR.toField
    exact hRA ▸ (inferInstance : IsLocalRing R)
  let g : A.point.chain ⟶ C.chain := eqToHom hA ≫ f
  obtain ⟨φ, hφ⟩ := exists_rootedHom_of_not_isSplit (A := A.point) (B := C) g
    (fun D => by
      have := A.point.invertible D
      exact Module.Invertible.free_iff_linearEquiv.1 inferInstance)
    (fun _ _ _ => Grassmannian.not_isSplit_identity A.operation_eq) hsq
    fun h => exists_runPushMap hH g h
  obtain ⟨B, ψ, rfl, -⟩ := Grassmannian.exists_point_hom A φ hC
    ((congrArg ChainPoint.Hom.operation hφ).trans
      ((congrArg₂ (· ≫ ·) (operation_eqToHom_chain hA) hf).trans (eqToHom_trans _ _)))
  exact ⟨⟨B, Grassmannian.hasBaseChanges_point hH B⟩, rfl, hasPositionShape_of_hom ψ hs⟩

variable {P : OperationTest (ReducedTest.operation (RootedChainPoint.toBase k H X)) ⥤
    RootedChainPoint.{u, u + 1} k H X}
  (m : Comma.fst (ReducedTest.operation (RootedChainPoint.toBase k H X)) (𝟭 _) ⋙
    Comma.fst _ _ ⟶ P)
  {G : (nerve (OperationTest (ReducedTest.operation (RootedChainPoint.toBase k H X))) :
    SSet.{u + 1}) ⟶ dgPointsOver (automorphicPoints.toAlgebras k H X)}
  (hG : G ≫ spaceOperations k H X = smallNerveMap (Comma.snd _ _))
  (hα : G ≫ spaceAlgebras k H X =
    nerveMap (Comma.fst (ReducedTest.operation (RootedChainPoint.toBase k H X)) (𝟭 _)) ≫
      ReducedTest.algebras (RootedChainPoint.toBase k H X))
  (hP : G ≫ pullback.fst _ _ ≫ automorphicPoints.toChains k H X = nerveMap P)
  (hm : ∀ z, ∃ h : ((RootedChainPoint.toBase k H X).obj (P.obj z)).1 = z.right,
    ((RootedChainPoint.toBase k H X).map (m.app z)).1 = z.hom ≫ eqToHom h.symm)

include m hα hP hm in
/-- **Classes above the bound at the output of a sign diagram** agree. -/
theorem SignDiagram.eq_of_hasPositionBound (hH : HopfAlgebra.IsReductive k H)
    {A : SheafHo (spaceOperations k H X) (spaceAlgebras k H X)}
    {hA : (A.as.as : (localHeckeSheaves k H X) _⦋0⦌).1 =
      ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))}
    (hbound : HasPositionBound T (A.as.as : (localHeckeSheaves k H X) _⦋0⦌) hA) {d : ℤ}
    (D : SignDiagram k H X d) {L : Type u} [Field L] [Algebra k L] [IsAlgClosed L]
    {x : testScheme (CommAlgCat.of k L) ⟶ X}
    {v : (functionsFunctor.obj ((Translations.offNode (Translations.isHecke_outputPart 1)).disc
      fun _ => x) : Type u)ˣ} (hv : Translations.IsCoordinate v) {l : Fin 2 → (Λ →+ ℤ)}
    (hl : T.IsDominant (∑ a, l a)) (hD : D.convolved.chain = (translationChain T v l).1) {n : ℤ}
    (hn : -((∑ a, l a) T.twoRho) < n) {η η' : ClassTuple k}
    (hη : IsClassAt hG A (ReducedTest.mark (D.obj_one 0)) η)
    (hη' : IsClassAt hG A (ReducedTest.mark (D.obj_one 0)) η') (h : ∀ q, (η.cls q).1 = n)
    (h' : ∀ q, (η'.cls q).1 = n) : η = η' := by
  have hN := ReducedTest.isHomLift_comp (D.isMapOver_convolvedToMerged 0) D.isMapOver_mergedToOne
  let N : D.convolved ⟶ D.one := D.convolvedToMerged 0 ≫ D.mergedToOne
  have hC : D.one.chain.operation = outputPart (stepsOperation 1) := congrArg Prod.fst (D.obj_one 0)
  let f : (translationChain T v l).1 ⟶ D.one.chain := eqToHom hD.symm ≫ N.chain
  have hf : ChainPoint.Hom.operation f = toOutputPart (stepsOperation 1) ≫ eqToHom hC.symm := by
    have h₀ : convolveToMerge 0 ≫ mergeToOne = toOutputPart (stepsOperation.{u} 1) :=
      Operation.Hom.ext ((Category.assoc _ _ _).trans (reorder_join_mergeLabels 0))
        (Category.comp_id _)
    have h₁ : ChainPoint.Hom.operation N.chain ≫ eqToHom hC =
        eqToHom (congrArg Prod.fst D.obj_convolved) ≫ toOutputPart (stepsOperation 1) :=
      h₀ ▸ ReducedTest.map_mark hN D.obj_convolved (D.obj_one 0)
    refine (cancel_mono (eqToHom hC)).1 ((Category.assoc _ _ _).trans
      ((congrArg₂ (· ≫ ·) (operation_eqToHom_chain hD.symm) h₁).trans
        ((Category.assoc _ _ _).symm.trans ?_)))
    refine ((congrArg (· ≫ toOutputPart (stepsOperation 1)) (eqToHom_trans _ _)).trans
      (Category.id_comp _)).trans ?_
    exact ((Category.assoc _ _ _).trans ((congrArg _ (eqToHom_trans _ _)).trans
      (Category.comp_id _))).symm
  let a : CommAlgCat.of k L ⟶ D.one.chain.algebra := ChainPoint.Hom.map f
  obtain ⟨χ, ⟨hχ, -⟩, -⟩ := chainBase_existsUnique_factor (translationHom T v l rfl) f
    (Prod.mkHom (eqToHom hC.symm) a) (Prod.ext hf.symm (Category.id_comp a))
  have e : D.one.chain.algebra = CommAlgCat.of k L :=
    ((congrArg Prod.snd (D.obj_one 0)).trans (congrArg Prod.snd D.obj_convolved).symm).trans
      (congrArg ChainPoint.algebra hD)
  have : IsLocalRing D.one.chain.algebra := e ▸ (inferInstance : IsLocalRing L)
  have hsq : ∀ c : D.one.chain.algebra, IsUnit c → IsSquare c :=
    e ▸ fun c _ => IsAlgClosed.exists_eq_mul_self c
  obtain ⟨B, hB, hs⟩ := exists_grassmannianPoint_of_hom (T := T) hH (Field.toIsField L) hv hsq hC χ
    (congrArg Prod.fst hχ)
  have key : ∀ {C : RootedChainPoint.{u, u + 1} k H X} (_ : B.obj.point = C)
      (hC : (RootedChainPoint.toBase k H X).obj C =
        (operationAt (𝟙 (steps.{u + 1} 1)) (0 : Fin 1), D.point)),
      IsClassAt hG A (ReducedTest.mark hC) η → IsClassAt hG A (ReducedTest.mark hC) η' →
        η = η' := by
    rintro _ rfl hC hη hη'
    exact eq_of_isClassAt m hG hα hP hm hH hbound D.isField_point hC hl hs hn hη hη' h h'
  exact key hB _ hη hη'

end Outputs

end SatakeTheory
