import Canon.Lemmas.LanglandsSpectral.RK1.InitialObjectUnique
import Canon.Lemmas.LanglandsSpectral.RK1.PullbackPoints
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.MappingPrestack.Proofs.FirstClauses
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.ClassifyingEvaluation
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.ClassifyingRestriction
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.PointValue
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.FieldPoints.Proofs.FieldPointsEquivalence

/-!
# The map of a family with a point over the section into the rigidified local systems

A torsor on `X × S` with a connection along `X` has a classifying map from the points of `S` to
the local systems.  A point of the torsor over the section along a rational point `p` makes the
value at `p` of this map the trivial torsor, so the map extends to the stack of `S` and lifts to
the local systems rigidified at `p`.

## Main results

* `LanglandsSpectral.exists_moduliMap`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry ClassicalLanglands DerivedGeometry SatakeTheory.RankOne.DerivedGeometry
  InfinityCat InfinityCat.mappingFibration SatakeTheory.RankOne.InfinityCat.mappingFibration
open LanglandsStatement SatakeTheory.RankOne.LanglandsStatement DeRhamCrystal
  SatakeTheory.RankOne.DeRhamCrystal HopfAlgebra HopfAlgebra.AffineTorsor
open SatakeTheory.RankOne.LanglandsStatement.CentralTwistFixtures (ofAlgebraFunctor_reducedPiZero)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom] (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
  {S : Over (Spec (CommRingCat.of k))}
  (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ S)) (c : P.ConnectionAlongFst)
  {σ : S ⟶ P.tot} (hσ : σ ≫ P.proj = sectionAlong p S)

/-- The torsors of the bundles of a family at the classical points. -/
abbrev familyTorsors : SchemePoint S × ReductionPoint X ⥤ LocallyTrivialTorsor k H :=
  (pullbackPoints P c).prod (𝟭 _) ⋙ connectionTorsors k H X

include hσ in
/-- **The trivial torsors map to the torsors of the family at the rational point.** -/
theorem exists_trivialTorsors_hom :
    ∃ θ : CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj S) ⋙
        trivialTorsorsFunctor k H ⟶
          Prod.sectL (SchemePoint S) (rationalPoint p) ⋙ familyTorsors P c,
      ∀ a, HEq ((LocallyTrivialTorsor.forget k H).map (θ.app a))
        ((DerivedGeometry.tensorLeft k).app (a.1, (rationalPoint p).1.obj)) := by
  have hsec : ∀ a : SchemePoint S,
      (LanglandsSpectral.pointMap a ≫ σ) ≫ P.proj = sectionAlong p (parameters a.1) ≫
      X ◁ LanglandsSpectral.pointMap a := by
    intro a
    rw [Category.assoc, hσ]
    exact (Over.OverMorphism.ext (sectionAlong_naturality p (LanglandsSpectral.pointMap a))).symm
  let τ : ∀ a : SchemePoint S,
      parameters (pullbackPoint P c a).toBunPoint.algebra ⟶
        (pullbackPoint P c a).toBunPoint.torsor.tot := fun a =>
    (pullbackPointToFamily P a).isPullback.lift (LanglandsSpectral.pointMap a ≫ σ)
      (sectionAlong p (parameters a.1)) (hsec a)
  choose E hE using fun a => exists_trivialisation_of_point p (pullbackPoint P c a) (σ := τ a)
    (IsPullback.lift_snd _ _ _ _)
  have hτ : ∀ {a b : SchemePoint S} (f : a ⟶ b),
      τ b ≫ (pullbackPointBunHom P c f).torsor.hom =
        (algSpec (CommRingCat.of k)).map (pullbackPointBunHom P c f).map.op ≫ τ a := by
    intro a b f
    refine (pullbackPointToFamily P a).isPullback.hom_ext ?_ ?_
    · refine ((Category.assoc _ _ _).trans ((congrArg (τ b ≫ ·)
        (pullbackPointBunHom_hom P c f)).trans (IsPullback.lift_fst _ _ _ _))).trans ?_
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (IsPullback.lift_fst _ _ _ _))).symm
      exact (congrArg (· ≫ σ) f.2.symm).trans (Category.assoc _ _ _)
    · refine ((Category.assoc _ _ _).trans ((congrArg (τ b ≫ ·)
        (pullbackPointBunHom P c f).torsor.isPullback.w).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ X ◁ (algSpec (CommRingCat.of k)).map f.1.op)
            (IsPullback.lift_snd _ _ _ _))))).trans ?_
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (IsPullback.lift_snd _ _ _ _))).symm
      exact Over.OverMorphism.ext (sectionAlong_naturality p _)
  refine ⟨{ app := fun a =>
      (⟨CommAlgCat.ofHom (groundInclusion a.1), E a⟩ : (_ : LocallyTrivialTorsor k H) ⟶ _)
            naturality := fun a b f => ?_ }, fun _ => HEq.rfl⟩
  refine LocallyTrivialTorsor.Hom.ext (CommAlgCat.hom_ext ?_) ?_
  · exact (Algebra.TensorProduct.map_comp_includeLeft f.1.hom
      (𝟙 (rationalPoint p) : rationalPoint p ⟶ rationalPoint p).1.hom.hom).symm
  · have key : ∀ m : pullbackPoint P c a ⟶ pullbackPoint P c b,
        m.toBunHom = pullbackPointBunHom P c f → τ b ≫ m.toBunHom.torsor.hom =
          (algSpec (CommRingCat.of k)).map m.toBunHom.map.op ≫ τ a :=
      fun m hm => by rw [hm]; exact hτ f
    exact (carriesPoint_naturality p (A := pullbackPoint P c a) (A' := pullbackPoint P c b)
      ((pullbackPoints P c).map f) (key _ rfl) (hE a) (hE b)).symm

variable (X) in
omit [CharZero k] [IsAlgClosed k] [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] in
/-- The classical points generate with the section's value at the rational point. -/
theorem classicalPointsMap_rationalPoint :
    (LanglandsStatement.classicalPointsMap X).left.app (op ⦋0⦌) (nerveEquiv.symm (rationalPoint p))
    =
      (LanglandsStatement.pointSection p).left.app (op ⦋0⦌)
      ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (nerveEquiv.symm ((ReductionPoint.forget X).obj (rationalPoint p)))) := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · refine ComposableArrows.ext₀ ?_
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (ofAlgebraFunctor_reducedPiZero k) (op ⦋0⦌))
      (nerveEquiv.symm (CommAlgCat.of k k))
    refine Eq.trans ?_ (congrArg (pointElements p).obj (Functor.congr_obj h 0)).symm
    refine congrArg (Sigma.mk _) ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) (Over.mkIdTerminal.hom_ext _ _))
  · exact congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌))
      (ComposableArrows.ext₀ rfl)

variable {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}
  {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ Z.obj}
  (e : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ Z.obj)

omit [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- A section with the trivial torsor at the ground field is that of the trivial torsors over
ordinary algebras. -/
theorem areNaturallyEquivalentOver_trivialTorsors
    (hψη : AreNaturallyEquivalentOver Z.obj.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
    (he : e.left.app (op ⦋0⦌) ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (nerveEquiv.symm (CommAlgCat.of k k))) = η.left.app (op ⦋0⦌) (trivialTorsor k H)) :
    AreNaturallyEquivalentOver Z.obj.hom (nerveMap (trivialTorsorsFunctor k H) ≫ ψ.left)
      (animatedAlgebras.ofAlgebraFunctor k ≫ e.left) := by
  have := animatedAlgebras.quasicategory k
  have hψ : ψ.left ≫ Z.obj.hom = nerveMap (LocallyTrivialTorsor.forget k H) ≫
      animatedAlgebras.ofAlgebraFunctor k := Over.w ψ
  refine areNaturallyEquivalentOver_of_initial Z.property CommAlgCat.isInitialSelf ?_ ?_
  · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w e)).trans
      (Category.comp_id _))).trans ?_
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hψ).trans
      ((Category.assoc _ _ _).symm.trans (Category.id_comp _)))).symm
  · have key := CatTransfer.areNaturallyEquivalentOver_comp_left
      (SSet.const (X := Δ[0]) (trivialTorsor k H)) hψη
    convert key using 1
    · refine (SSet.const_comp _ _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
      exact congrArg SSet.const (congrArg (ψ.left.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
    · refine (SSet.const_comp _ _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
      exact congrArg SSet.const he

variable {ρ : SSet.ArrowRetraction.arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶
    (schemeDeRham X).obj.left}
  {hρ : ρ ≫ (schemeDeRham X).obj.hom =
    SSet.ArrowRetraction.arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)}

include hσ in
/-- **The classifying map of a family with a point over the section has the trivial torsor as
value at the rational point.** -/
theorem areNaturallyEquivalentOver_evalSection_family
    (hρc : SSet.ArrowRetraction.constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρ =
      pullback.fst (schemeDeRham X).obj.hom (𝟙 _))
    (hψη : AreNaturallyEquivalentOver Z.obj.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
    (he : e.left.app (op ⦋0⦌) ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (nerveEquiv.symm (CommAlgCat.of k k))) = η.left.app (op ⦋0⦌) (trivialTorsor k H))
    {f : Over.mk (nerveMap (CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj S))
      ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X Z).obj}
    (hf : IsClassifyingFamily _ (ReductionPoint.forget X) ψ ρ hρ
      (LanglandsStatement.classicalPointsMap X)
      (familyTorsors P c) f) :
    AreNaturallyEquivalentOver Z.obj.hom (f ≫
      evalSection (LanglandsStatement.pointSection p) Z.obj).left
      ((nerveMap (CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj S)) ≫
        animatedAlgebras.ofAlgebraFunctor k) ≫ e.left) := by
  have := animatedAlgebras.quasicategory k
  have hq := Z.property.isCoCartesianFibration
  obtain ⟨θ, hθ⟩ := exists_trivialTorsors_hom p P c hσ
  refine CatTransfer.areNaturallyEquivalentOver_trans hq
    (areNaturallyEquivalentOver_evalSection_classifying ψ hρc hf (LanglandsStatement.pointSection p)
      (rationalPoint p)
      (classicalPointsMap_rationalPoint X p) rfl rfl θ hθ fun a => ?_) ?_
  · exact (CommAlgCat.isoMk (AlgEquiv.ofBijective _ (bijective_groundInclusion a.1))).isIso_hom
  · have h := CatTransfer.areNaturallyEquivalentOver_comp_left
      (nerveMap (CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj S)))
      (areNaturallyEquivalentOver_trivialTorsors e hψη he)
    refine (congrArg₂ (AreNaturallyEquivalentOver Z.obj.hom) ?_ ?_).mp h
    exacts [(Category.assoc _ _ _).symm, (Category.assoc _ _ _).symm]

include hσ in
/-- **The map to the rigidified local systems**: the classifying map of a family with a point
over the section extends to the stack of its parameters and lifts. -/
theorem exists_moduliMap (hZ : IsDerivedStack Z.obj)
    (hρc : SSet.ArrowRetraction.constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρ =
      pullback.fst (schemeDeRham X).obj.hom (𝟙 _))
    (hψη : AreNaturallyEquivalentOver Z.obj.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
    (he : e.left.app (op ⦋0⦌) ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (nerveEquiv.symm (CommAlgCat.of k k))) = η.left.app (op ⦋0⦌) (trivialTorsor k H))
    {f : (schemeOrdinaryPoints k).obj S ⟶ (localSystems X Z).obj}
    (hf : IsClassifyingFamily (CategoryOfElements.π
      ((Scheme.schemePoints (CommRingCat.of k)).obj S)) (ReductionPoint.forget X) ψ ρ hρ
      (LanglandsStatement.classicalPointsMap X) (familyTorsors P c) f)
    {Q : Over (animatedAlgebras k : SSet.{u + 1})} {ι : (schemeOrdinaryPoints k).obj S ⟶ Q}
    (hι : SSet.IsUniversalMapTo IsDerivedStack ι) :
    ∃ a : Q ⟶ pathFibreProduct (evalSection (LanglandsStatement.pointSection p) Z.obj) e,
      AreNaturallyEquivalentOver (localSystems X Z).obj.hom
        (ι ≫ a ≫ pathFibreProduct.fst (evalSection (LanglandsStatement.pointSection p) Z.obj)
          e).left f.left := by
  have := animatedAlgebras.quasicategory k
  have hL := (localSystems X Z).property
  obtain ⟨a₀, ha₀⟩ := (hι.2.2 _ hL (isDerivedStack_mappingPrestack (schemeDeRham X) Z
    hZ)).exists_comp_areNaturallyEquivalentOver hL f
  let g : Q ⟶ Z.obj := Over.homMk (Q.hom ≫ e.left)
    ((Category.assoc _ _ _).trans ((congrArg (Q.hom ≫ ·) (Over.w e)).trans (Category.comp_id _)))
  have h₁ : AreNaturallyEquivalentOver Z.obj.hom (a₀ ≫
    evalSection (LanglandsStatement.pointSection p) Z.obj).left
      g.left := by
    refine (hι.2.2 Z.obj Z.property hZ).areNaturallyEquivalentOver Z.property
      (f := a₀ ≫ evalSection (LanglandsStatement.pointSection p) Z.obj) (f' := g) ?_
    have := Z.property.innerFibration
    let ev := evalSection (LanglandsStatement.pointSection p) Z.obj
    have e₁ : AreNaturallyEquivalentOver Z.obj.hom ((ι ≫ a₀).left ≫ ev.left) (f.left ≫ ev.left) :=
      CatTransfer.areNaturallyEquivalentOver_comp_right (r := Z.obj.hom) ev.left (Over.w ev) ha₀
    have e₂ : AreNaturallyEquivalentOver Z.obj.hom (f.left ≫ ev.left)
        (((schemeOrdinaryPoints k).obj S).hom ≫ e.left) :=
      areNaturallyEquivalentOver_evalSection_family p P c hσ e hρc hψη he hf
    have e₃ := CatTransfer.areNaturallyEquivalentOver_trans Z.property.isCoCartesianFibration e₁ e₂
    refine (congrArg₂ (AreNaturallyEquivalentOver Z.obj.hom) ?_ ?_).mp e₃
    · exact Category.assoc _ _ _
    · exact (congrArg (· ≫ e.left) (Over.w ι)).symm.trans (Category.assoc _ _ _)
  obtain ⟨-, G, hG₀, hG₁, hG, -⟩ := h₁
  refine ⟨pathFibreProduct.ofPath a₀ (Over.homMk Q.hom (Category.comp_id _)) G
    (hG.trans (congrArg (_ ≫ ·) (Over.w (a₀ ≫
      evalSection (LanglandsStatement.pointSection p) Z.obj))))
    hG₀ hG₁, ?_⟩
  refine (congrArg (fun m : Q ⟶ _ => AreNaturallyEquivalentOver (localSystems X Z).obj.hom
    (ι ≫ m).left f.left) ?_).mpr ha₀
  exact pathFibreProduct.ofPath_fst _ _ _ _ _ _

end SatakeTheory.RankOne.LanglandsSpectral
