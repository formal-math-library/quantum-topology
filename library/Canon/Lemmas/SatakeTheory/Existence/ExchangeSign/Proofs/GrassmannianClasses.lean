import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.DetectChart
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.LeafValues
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.TensorValues
import Canon.Lemmas.SatakeTheory.Existence.ClassValues.MarkedTests

/-!
# Classes at points of the Grassmannian

A point of the Grassmannian of one point over a field is a chain with roots, at which a sheaf on the
local Hecke space has classes.  They are the classes of the value of its restriction to the
Grassmannian at a dg point over a field under the given point.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main results

* `SatakeTheory.exists_grassmannianValue`: the two values have homology in the same degrees.
* `SatakeTheory.exists_isClassAt_of_grassmannianPoint`: classes that are not zero.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  AlgebraicGeometry InfinityCat CommDGAlgCat DerivedGeometry DerivedGeometry.Koszul
  ClassicalLanglands LanglandsStatement LanglandsStatement.FactorisationOperation LanglandsTheory
  LanglandsTheory.UnitAssociative LanglandsSpectral

namespace SatakeTheory

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {P : OperationTest (ReducedTest.operation (RootedChainPoint.toBase k H X)) ⥤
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

/-- A module whose homology does not vanish in a degree has a class there that is not zero. -/
theorem exists_homology_ne_zero {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}
    {M : DGModule R.obj} {n : ℤ} (h : ¬ M.HomologyVanishes n) : ∃ ζ : M.homology n, ζ ≠ 0 := by
  obtain ⟨x, hx, hx'⟩ := SetLike.not_le_iff_exists.1 h
  exact ⟨QuotientAddGroup.mk ⟨x, hx⟩, fun e => hx' (AddSubgroup.mem_addSubgroupOf.1
    ((QuotientAddGroup.eq_zero_iff _).1 e))⟩

/-- Identifications compose to the identification. -/
theorem eqToHom_comp_comp {C : Type*} [Category* C] {a b c d : C} (h₁ : a = b) (h₂ : b = c)
    (h₃ : c = d) (h₄ : a = d) : (eqToHom h₁ ≫ eqToHom h₂) ≫ eqToHom h₃ = eqToHom h₄ := by
  subst h₁ h₂ h₃
  simp

include hP in
/-- The chain of a test point. -/
theorem chainsOf_test (d : OperationTest (ReducedTest.operation (RootedChainPoint.toBase k H X))) :
    chainsOf (G.app (op ⦋0⦌) (nerveEquiv.symm d)) = ComposableArrows.mk₀ (P.obj d) := by
  refine Eq.trans ?_ (ComposableArrows.ext₀ rfl :
    (nerveMap P).app (op ⦋0⦌) (nerveEquiv.symm d) = ComposableArrows.mk₀ (P.obj d))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hP (op ⦋0⦌)) (nerveEquiv.symm d)

include hα in
/-- The algebra of a test point. -/
theorem algebrasOf_test
    (d : OperationTest (ReducedTest.operation (RootedChainPoint.toBase k H X))) :
    algebrasOf (G.app (op ⦋0⦌) (nerveEquiv.symm d)) =
      algebraVertex (resolvedObj k d.left.right) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app hα (op ⦋0⦌)) (nerveEquiv.symm d)).trans ?_
  refine Eq.trans ?_ (algebraVertex_algebraOf
    ((resolvedPoints k).app (op ⦋0⦌) (nerveEquiv.symm d.left.right))).symm
  exact congrArg ((resolvedPoints k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

include m hα hP hm in
/-- **The classes of a sheaf at a point of the Grassmannian** over a field are in the same degrees
as the value of its restriction at a dg point over a field under this point. -/
theorem exists_grassmannianValue
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
    {A : SheafHo (spaceOperations k H X) (spaceAlgebras k H X)}
    (hA : (A.as.as : (localHeckeSheaves k H X) _⦋0⦌).1 =
      ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)))
    {L : CommAlgCat.{u} k} (hLf : IsField L) {B : (grassmannianGerbe k H X 0).obj}
    (hB : (RootedChainPoint.toBase k H X).obj B.obj.point =
      (operationAt (𝟙 (steps.{u + 1} 1)) (0 : Fin 1), L)) :
    ∃ (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
        SSet.{u + 1}) _⦋0⦌) (_ : B ⟶ ClassicalPrestack.classicalPointAt y)
      (v : (moduleFamily k) _⦋0⦌),
      IsFieldAlgebra R ∧ (Prestack.dgPoints.algebra _).app _ y = algebraVertex R ∧
        (∀ ξ, IsClassAt hG A (ReducedTest.mark hB) ξ ↔ ξ.vertex = v) ∧
        ∀ n q, ((vertexTuple v).obj q).HomologyVanishes n ↔
          ∀ i, ((Prestack.valueTuple _ (grassmannianRestriction A.as.as hA) y).obj i
            ).toDGModule.HomologyVanishes n := by
  obtain rfl : B.obj.point.chain.algebra = L := congrArg Prod.snd hB
  let o := ReducedTest.operation (RootedChainPoint.toBase k H X)
  let σ : ComposableArrows FactorisationOperad.{u + 1} 0 := ComposableArrows.mk₀ (steps 1)
  let z := (ReducedTest.ofObject (RootedChainPoint.toBase k H X)).obj B.obj.point
  let c : PartTest o σ :=
    ⟨z, levelPart σ 0 (0 : Fin 1), ReducedTest.mark hB⟩
  let d : OperationTest o := (PartTest.toOperationTest o σ).obj c
  obtain ⟨s, hs, hAs⟩ := exists_vertexSection (A := A) (R := steps 1)
    (congrArg (fun c : ComposableArrows _ 0 => c.obj 0) hA)
  let Q := testPart hG c
  -- the algebra and the chain of the test point
  let R : (DGAlgebra k) _⦋0⦌ := algebraVertex (resolvedObj k B.obj.point.chain.algebra)
  have hQ : Q.val = G.app (op ⦋0⦌) (nerveEquiv.symm d) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (testPoints_snd hG
      σ) (op ⦋0⦌)) (nerveEquiv.symm c)).trans
        (congrArg (G.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  have hQR : algebrasOf Q.val = R := (congrArg algebrasOf hQ).trans (algebrasOf_test hα d)
  have hQc : chainsOf Q.val = ComposableArrows.mk₀ (P.obj d) :=
    (congrArg chainsOf hQ).trans (chainsOf_test hP d)
  -- a point of the Grassmannian over this algebra
  obtain ⟨Y, hY, hYR, -⟩ := exists_chain_of_spacePoint Q.val
  obtain rfl : Y = P.obj d := congrArg (fun c : ComposableArrows _ 0 => c.obj 0) (hY.symm.trans hQc)
  rw [hQR] at hYR
  let μ : B.obj.point ⟶ P.obj d := m.app d
  obtain ⟨B', χ, hχ⟩ := (grassmannianGerbe k H X 0).exists_lift B
    (RootedChainPoint.Hom.chain μ).map
  have hB' : B'.obj.point.chain.algebra = (P.obj d).chain.algebra :=
    @IsHomLift.codomain_eq _ _ _ _ (grassmannianGerbe k H X 0).p _ _ _ _ _ χ hχ
  obtain ⟨y, hyR, hyB, hy⟩ := exists_grassmannianPoint X R B' (hB'.trans hYR)
  have hField : IsFieldAlgebra (resolvedObj k B.obj.point.chain.algebra) := by
    let _ : Field B.obj.point.chain.algebra := hLf.toField
    exact isFieldAlgebra_resolvedAlgebra (k := k) B.obj.point.chain.algebra
  -- the two points are joined over the algebra
  obtain ⟨h₀, hμ⟩ := hm d
  have h₁ : (P.obj d).chain.operation = B'.obj.point.chain.operation :=
    Eq.trans h₀ B'.obj.operation_eq.symm
  have hχm : (RootedChainPoint.Hom.chain χ.hom.hom).map =
      (RootedChainPoint.Hom.chain μ).map ≫ eqToHom hB'.symm :=
    (@IsHomLift.fac' _ _ _ _ (grassmannianGerbe k H X 0).p _ _ _ _ _ χ hχ).trans
      (Category.id_comp _)
  obtain ⟨g, ⟨hg, -⟩, -⟩ := existsUnique_factor_of_leftFibrations hL μ χ.hom.hom
    (Prod.mkHom (eqToHom h₁) (eqToHom hB'.symm)) (Prod.ext (by
      refine Eq.trans (congrArg (· ≫ eqToHom h₁) hμ) (Eq.trans ?_ χ.hom.operation_eq.symm)
      exact eqToHom_comp_comp (congrArg Prod.fst hB) _ _ _) hχm.symm)
  obtain ⟨hvG, hvGR⟩ := chainsOf_grassmannianParts y
  let PG : PartPoint (spaceOperations k H X) σ
      (singlePart (heckeColour 0)) :=
    ⟨(grassmannianParts k H X 0).app _ y, by
      have h : grassmannianParts k H X 0 ≫ pullback.fst _ _ =
          SSet.const (ComposableArrows.mk₀ (singlePart (heckeColour 0))) := by
        rw [grassmannianParts]
        exact pullback.lift_fst _ _ _
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) y).trans
        (const_app_zero _ _)⟩
  obtain ⟨r, -, hrR, hrω⟩ := exists_spaceEdge R hYR (hB'.trans hYR) g (congrArg Prod.snd hg)
    hQc hQR (hvG.trans (congrArg (fun G => ComposableArrows.mk₀ G.obj.point) hyB)) (hvGR.trans hyR)
  let f : c.right ⟶ singlePart (heckeColour 0) := 𝟙 _
  obtain ⟨e, he, her⟩ := exists_edge (ω := spaceOperations k H X) f r.edge
    (hrω.trans ((congrArg ComposableArrows.mk₁ (congrArg Prod.fst hg)).trans (by
      have hf : (SubOperation.toOperation σ).map f = 𝟙 _ :=
        CategoryTheory.Functor.map_id _ _
      rw [hf]
      exact ComposableArrows.ext₁ h₀ B'.obj.operation_eq ((eqToHom_trans _ _).symm.trans
        (congrArg (eqToHom _ ≫ ·) (Category.id_comp _).symm))))) Q PG r.src_eq r.tgt_eq
  have hval : Prestack.sectionValue _ (grassmannianRestriction A.as.as hA) y =
      s.app _ PG.point := by
    have key : ∀ (N : (localHeckeSheaves k H X) _⦋0⦌) (hN : N.1 = σ),
        N = ⟨σ, s, hs⟩ →
          Prestack.sectionValue _ (grassmannianRestriction N hN) y = s.app _ PG.point := by
      rintro N hN rfl
      exact sectionValue_grassmannianRestriction hs y
    exact key _ hA hAs
  have hone : ∀ a : Fin (singlePart (heckeColour.{u} 0)).leaves.card, (a : ℕ) = 0 := fun a => by
    have h := leaves_singlePart (heckeColour.{u} 0)
    omega
  have hiff : ∀ n a b,
      ((vertexTuple (s.app _ Q.point)).obj (leafPosition hs Q a)).HomologyVanishes n ↔
        ((vertexTuple (s.app _ PG.point)).obj (leafPosition hs PG b)).HomologyVanishes n :=
      fun n a b =>
    iff_of_levelEdge hs (Pr := fun v a => ((vertexTuple v).obj a).HomologyVanishes n)
      (fun e _ _ hi hq _ => homologyVanishes_iff_of_isQuasiIsoAt (levelEdgeMap e) hi hq n) he rfl
      (by rw [her]; exact hrR.trans (congrArg _ hQR.symm))
      (leaves_single_of_eq f (congrArg _ (Fin.ext ((hone a).trans (hone b).symm))))
  refine ⟨_, y, χ ≫ eqToHom hy.symm, s.app _ Q.point, hField, hyR, fun ξ => ⟨?_, fun h =>
    ⟨s, hs, hAs, h⟩⟩, fun n q => ?_⟩
  · rintro ⟨s', hs', hAs', h'⟩
    have := hAs.symm.trans hAs'
    cases this
    exact h'
  obtain ⟨a, rfl⟩ := (leafPosition hs Q).surjective q
  rw [← tupleOf_sectionValue, hval]
  refine ⟨fun h i => ?_, fun h => ?_⟩
  · obtain ⟨b, rfl⟩ := (leafPosition hs PG).surjective i
    exact homologyVanishes_level_iff.1 ((hiff n a b).1 h)
  · exact (hiff n a a).2 (homologyVanishes_level_iff.2 (h _))

include m hα hP hm in
/-- **Values on the Grassmannian are classes**: if the values at the dg points under a point of the
Grassmannian over a field have homology in a degree, there is a class there that is not zero. -/
theorem exists_isClassAt_of_grassmannianPoint
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
    {A : SheafHo (spaceOperations k H X) (spaceAlgebras k H X)}
    (hA : (A.as.as : (localHeckeSheaves k H X) _⦋0⦌).1 =
      ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)))
    {L : CommAlgCat.{u} k} (hLf : IsField L) {B : (grassmannianGerbe k H X 0).obj}
    (hB : (RootedChainPoint.toBase k H X).obj B.obj.point =
      (operationAt (𝟙 (steps.{u + 1} 1)) (0 : Fin 1), L)) {n : ℤ}
    (h : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}), IsFieldAlgebra R →
      ∀ (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
        SSet.{u + 1}) _⦋0⦌), (Prestack.dgPoints.algebra _).app _ y = algebraVertex R →
        ∀ _ : B ⟶ ClassicalPrestack.classicalPointAt y,
          ¬ ∀ i, ((Prestack.valueTuple _ (grassmannianRestriction A.as.as hA) y).obj i
            ).toDGModule.HomologyVanishes n) :
    ∃ ξ : ClassTuple k, IsClassAt hG A (ReducedTest.mark hB) ξ ∧
      ∀ q, (ξ.cls q).1 = n ∧ (ξ.cls q).2 ≠ 0 := by
  obtain ⟨R, y, χ, v, hR, hy, hv, hvn⟩ := exists_grassmannianValue m hG hα hP hm hL hA hLf hB
  choose ζ hζ using fun q => exists_homology_ne_zero fun hq => h R hR y hy χ ((hvn n q).1 hq)
  exact ⟨⟨v, fun q => ⟨n, ζ q⟩⟩, (hv _).2 rfl, fun q => ⟨rfl, hζ q⟩⟩

end SatakeTheory
