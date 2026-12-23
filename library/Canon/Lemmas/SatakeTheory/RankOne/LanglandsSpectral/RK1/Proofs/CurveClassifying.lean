import Canon.Lemmas.LanglandsSpectral.RK1.SectionsUncurry
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.ICN.Proofs.DiagramFamilies
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.CurvePairs
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.ModuliFamily
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.TransportedBundle
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.RigidifiedFamilies

/-!
# The bundle of a formal section along a curve is the bundle of the classifying map

Let `f : X ⟶ A` be a curve in an abelian variety and let a connection on the inverse image of a
torsor on `A × V` be that of a formal section.  Then the map `V̂ × X_dR ⟶ pt/𝔾ₘ` obtained from
the transported torsors along `f` is that of any map from `V̂` to the local systems on `X` that
classifies the connection.

See more: Laumon, *Transformation de Fourier généralisée*, §2.

## Main results

* `LanglandsSpectral.areNaturallyEquivalentOver_of_isClassifyingFamily`: classifying maps are
  unique.
* `LanglandsSpectral.exists_isClassifyingFamily_curveFamily`,
  `LanglandsSpectral.areNaturallyEquivalentOver_uncurry_curveFamily`: the comparison.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry DerivedGeometry SatakeTheory.RankOne.DerivedGeometry InfinityCat
  SatakeTheory.RankOne.InfinityCat InfinityCat.mappingFibration
  SatakeTheory.RankOne.InfinityCat.mappingFibration DeRhamCrystal
open InfinityCat.LeftLocalization SSet.ArrowRetraction
open LanglandsStatement SatakeTheory.RankOne.LanglandsStatement
  SatakeTheory.RankOne.LanglandsStatement.RankOne
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open SatakeTheory.RankOne.LanglandsStatement.CentralTwistFixtures
open scoped MonObj TensorProduct

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k]

/-- A homotopy of a transformation that lies over that of the arrows into tensor products. -/
theorem nerveHomotopy_comp_eq_toHomotopy_tensorArrows {C J D : Type (u + 1)} [Category.{u} C]
    [Category.{u} J] [Category.{u} D] (r : C ⥤ CommAlgCat.{u} k) (q : J ⥤ CommAlgCat.{u} k)
    {F' : CommAlgCat.{u} k × CommAlgCat.{u} k ⥤ CommAlgCat.{u} k}
    (ν : F' ⟶ MonoidalCategory.tensor (CommAlgCat.{u} k)) {F G : C × J ⥤ D} (a : F ⟶ G)
    (P : D ⥤ CommAlgCat.{u} k) (hF : F ⋙ P = r.prod q ⋙ F')
    (hG : G ⋙ P = r.prod q ⋙ MonoidalCategory.tensor (CommAlgCat.{u} k))
    (ha : ∀ c, HEq (P.map (a.app c)) (ν.app ((r.prod q).obj c)))
    {E : SSet.{u + 1}} (ξ : nerve D ⟶ E) (π : E ⟶ animatedAlgebras k)
    (hξ : ξ ≫ π = nerveMap P ≫ animatedAlgebras.ofAlgebraFunctor k) :
    ((nerveProdIso C J).inv ▷ Δ[1] ≫ nerveHomotopy a ≫ ξ) ≫ π =
      toHomotopy (tensorArrows (nerveMap r) q ν) := by
  have h : valuePairs (nerveMap r) q = (nerveProdIso C J).inv ≫ nerveMap (r.prod q) :=
    tensorHom_nerveMap_inv r q
  rw [tensorArrows, toHomotopy_comp, transformationArrows, toHomotopy_toArrows, h,
    MonoidalCategory.comp_whiskerRight, Category.assoc, Category.assoc, Category.assoc, hξ]
  refine congrArg ((nerveProdIso C J).inv ▷ Δ[1] ≫ ·) ?_
  rw [← Category.assoc, nerveHomotopy_whiskerRight, ← Category.assoc (nerveMap _ ▷ _),
    nerveMap_whiskerRight_nerveHomotopy]
  exact congrArg (· ≫ animatedAlgebras.ofAlgebraFunctor k) (nerveHomotopy_congr hF hG ha)

/-- A map into a nerve continued along a composite of three functors. -/
theorem comp_nerveMap_comp₃ {K E : SSet.{u + 1}} {A B C D : Type (u + 1)} [Category.{u} A]
    [Category.{u} B] [Category.{u} C] [Category.{u} D] {i : K ⟶ nerve A} {F : A ⥤ B}
    {j : K ⟶ nerve B} (h : i ≫ nerveMap F = j) (G : B ⥤ C) (H : C ⥤ D) (τ : nerve D ⟶ E) :
    i ≫ nerveMap (F ⋙ G ⋙ H) ≫ τ = j ≫ nerveMap G ≫ nerveMap H ≫ τ := by
  subst h
  rfl

/-- A map into a nerve continued along a square. -/
theorem comp_nerveMap_comp_of_square {K E E' : SSet.{u + 1}} {A B C : Type (u + 1)}
    [Category.{u} A] [Category.{u} B] [Category.{u} C] (i : K ⟶ nerve A) (F : A ⥤ B) {G : B ⥤ C}
    {p : nerve B ⟶ E} {p' : nerve C ⟶ E'} {t : E ⟶ E'} (h : p ≫ t = nerveMap G ≫ p') :
    (i ≫ nerveMap (F ⋙ G)) ≫ p' = (i ≫ nerveMap F ≫ p) ≫ t := by
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (i ≫ ·) (Category.assoc _ _ _))).symm
  rw [h]
  rfl

/-- A square of maps over a base continued by a map of prestacks. -/
theorem left_comp_of_square {A A' : Over (animatedAlgebras k : SSet.{u + 1})} {U V W : Prestack k}
    {n : A'.left ⟶ A.left} {p : A ⟶ V.obj} {p' : A' ⟶ U.obj} {m : U ⟶ V}
    (h : p'.left ≫ m.hom.left = n ≫ p.left) (t : V ⟶ W) :
    p'.left ≫ (m ≫ t).hom.left = n ≫ (p ≫ t.hom).left := by
  refine Eq.trans ?_ ((congrArg (· ≫ t.hom.left) h).trans (Category.assoc _ _ _))
  exact (Category.assoc _ _ _).symm

/-- The inclusion of the second factor of a tensor product of algebras is natural. -/
theorem comp_includeRight {A A' B B' : CommAlgCat.{u} k} (f : A ⟶ A') (g : B ⟶ B') :
    g ≫ CommAlgCat.ofHom (Algebra.TensorProduct.includeRight : B' →ₐ[k] A' ⊗[k] B') =
      CommAlgCat.ofHom (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B) ≫
        CommAlgCat.ofHom (Algebra.TensorProduct.map f.hom g.hom) :=
  CommAlgCat.hom_ext (Algebra.TensorProduct.map_comp_includeRight f.hom g.hom).symm

variable [CharZero k] {X : Over (Spec (CommRingCat.of k))}

/-- **Classifying maps of a family over the classical points are unique** up to homotopy. -/
theorem areNaturallyEquivalentOver_of_isClassifyingFamily [LocallyOfFiniteType X.hom]
    [IsSeparated X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H] {BG : Prestack k}
    {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
    {C : Type (u + 1)} [Category.{u} C] {r : C ⥤ CommAlgCat.{u} k}
    {Φ : C × ReductionPoint X ⥤ LocallyTrivialTorsor k H}
    (hΦ : Φ ⋙ LocallyTrivialTorsor.forget k H =
      r.prod (ReductionPoint.forget X) ⋙ MonoidalCategory.tensor (CommAlgCat.{u} k))
    {ρ : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left}
    {hρ : ρ ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)}
    (hρc : constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρ =
      pullback.fst (schemeDeRham X).obj.hom (𝟙 _))
    {f f' : Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      mappingFibration (schemeDeRham X).obj BG.obj}
    (hf : IsClassifyingFamily r (ReductionPoint.forget X) ψ ρ hρ
      (LanglandsStatement.classicalPointsMap X) Φ f)
    (hf' : IsClassifyingFamily r (ReductionPoint.forget X) ψ ρ hρ
      (LanglandsStatement.classicalPointsMap X) Φ f') :
    AreNaturallyEquivalentOver (mappingFibration (schemeDeRham X).obj BG.obj).hom
      f.left f'.left := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨K, h₀, h₁, hK⟩ := exists_homotopy_of_isClassifyingFamily (fun _ => inferInstance)
    (schemeDeRham X).property hρc
    (fun _ => isLocalAlong_classicalPointsMap X (leftFibrations_hom BG.property)) hΦ hΦ rfl hf hf'
  exact SSet.areNaturallyEquivalentOver_of_overHomotopy
    (T := Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k))
    (leftFibrations_hom BG.property) K h₀ h₁ hK

variable [IsAlgClosed k] [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {A V : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsAbelianVariety A] [IsCommMonObj A]
  [Smooth A.hom]
  {E : SchemeTorsor (multiplicativeGroup k) (A ⊗ V)} {e₀ : V ⟶ E.tot} {Φ : E.Addition e₀}
  {S : Φ.FormalSection} (he₀ : e₀ ≫ E.proj = lift 1 (𝟙 V))
  {f : X ⟶ A} {P : SchemeTorsor (multiplicativeGroup k) (X ⊗ V)}
  {m : SchemeTorsor.MapOver (f ▷ V) P E} {c : P.ConnectionAlongFst}
  {Q Z : Prestack k} {θ : (schemeOrdinaryPoints k).obj V ⟶ Q.obj}
  {ψ : (ClassicalPrestack.torsors k (LaurentPolynomial k)).animatedPoints ⟶ Z.obj}
  {fT : Prestack.prod Q (schemeDeRham A) ⟶ Z}
  {ρ : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left}
  {hρ : ρ ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)}

variable (V X) in
omit [CharZero k] [IsAlgClosed k] [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] in
/-- The paths from a point of `V` and a classical point to their tensor pair. -/
theorem exists_paths_tensorPairs (θ : (schemeOrdinaryPoints k).obj V ⟶ Q.obj) :
    ∃ (x : (nerve (SchemePoint V) ⊗ nerve (ReductionPoint X)) ⊗ Δ[1] ⟶ Q.obj.left)
      (y : (nerve (SchemePoint V) ⊗ nerve (ReductionPoint X)) ⊗ Δ[1] ⟶ (schemeDeRham X).obj.left)
      (h : (SSet.ι₁ ≫ x) ≫ Q.obj.hom = (SSet.ι₁ ≫ y) ≫ (schemeDeRham X).obj.hom),
      (SSet.ι₀ ≫ x = fst _ _ ≫ θ.left ∧ x ≫ Q.obj.hom = toHomotopy (tensorArrows
        (nerveMap (CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj V)))
        (ReductionPoint.forget X) (DerivedGeometry.tensorLeft k))) ∧
      (SSet.ι₀ ≫ y = snd _ _ ≫ (LanglandsStatement.classicalPointsMap X).left ∧
        y ≫ (schemeDeRham X).obj.hom = toHomotopy (tensorArrows
        (nerveMap (CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj V)))
        (ReductionPoint.forget X) (DerivedGeometry.tensorRight k))) ∧
      pullback.lift (SSet.ι₁ ≫ x) (SSet.ι₁ ≫ y) h =
        (nerveProdIso _ _).inv ≫ nerveMap (tensorPairs V X) ≫ (pairPointsMap θ).left := by
  let C := SchemePoint V
  let J := ReductionPoint X
  let a : CategoryTheory.Prod.fst C J ⟶ tensorPairs V X ⋙ PairPoints.fstPoint :=
    { app := fun s => ⟨CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft :
          s.1.1 →ₐ[k] s.1.1 ⊗[k] s.2.1.obj), rfl⟩
      naturality := fun _ _ φ => CategoryOfElements.ext _ _ _ (CommAlgCat.hom_ext
        (Algebra.TensorProduct.map_comp_includeLeft φ.1.1.hom φ.2.1.hom.hom).symm) }
  let b : CategoryTheory.Prod.snd C J ⋙ toFinitePoints X ⋙ PointedPoints.incl ⟶
      tensorPairs V X ⋙ PairPoints.sndPoint :=
    { app := fun s => ⟨CommAlgCat.ofHom (Algebra.TensorProduct.includeRight :
          s.2.1.obj →ₐ[k] s.1.1 ⊗[k] s.2.1.obj), rfl⟩
      naturality := fun _ _ φ => CategoryOfElements.ext _ _ _
        (comp_includeRight φ.1.1 φ.2.1.hom) }
  let τ : nerve (PointedPoints.Points (discreteReduction k) X) ⟶ (schemeDeRham X).obj.left :=
    PointedPoints.toDeRham (ofAlgebraFunctor_reducedPiZero k)
  let x := (nerveProdIso C J).inv ▷ Δ[1] ≫ nerveHomotopy a ≫ θ.left
  let y := (nerveProdIso C J).inv ▷ Δ[1] ≫ nerveHomotopy b ≫ τ
  have hfst : (nerveProdIso C J).inv ≫ nerveMap (CategoryTheory.Prod.fst C J) = fst _ _ :=
    (Iso.inv_comp_eq _).2 rfl
  have hsnd : (nerveProdIso C J).inv ≫ nerveMap (CategoryTheory.Prod.snd C J) = snd _ _ :=
    (Iso.inv_comp_eq _).2 rfl
  have hx := nerveHomotopy_comp_eq_toHomotopy_tensorArrows
    (CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj V))
    (ReductionPoint.forget X) (DerivedGeometry.tensorLeft k) a (CategoryOfElements.π _) rfl rfl
    (fun _ => HEq.rfl) θ.left Q.obj.hom (Over.w θ)
  have hy := nerveHomotopy_comp_eq_toHomotopy_tensorArrows
    (CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj V))
    (ReductionPoint.forget X) (DerivedGeometry.tensorRight k) b PointedPoints.alg rfl rfl
    (fun _ => HEq.rfl) τ (schemeDeRham X).obj.hom
    (PointedPoints.toDeRham_hom (ofAlgebraFunctor_reducedPiZero k))
  refine ⟨x, y, ?_, ⟨?_, hx⟩, ⟨?_, hy⟩, ?_⟩
  · exact ((Category.assoc _ _ _).trans ((congrArg (SSet.ι₁ ≫ ·) hx).trans
      (comp_target _).symm)).trans ((tensorArrows_common_target _ _).symm.trans
        ((comp_target _).trans ((congrArg (SSet.ι₁ ≫ ·) hy).symm.trans
            (Category.assoc _ _ _).symm)))
  · rw [SSet.ι₀_comp_assoc, ι₀_nerveHomotopy_assoc, ← Category.assoc, hfst]
    rfl
  · rw [SSet.ι₀_comp_assoc, ι₀_nerveHomotopy_assoc]
    exact comp_nerveMap_comp₃ hsnd (toFinitePoints X) PointedPoints.incl τ
  · refine pullback.hom_ext ?_ ?_
    · rw [pullback.lift_fst, SSet.ι₁_comp_assoc, ι₁_nerveHomotopy_assoc]
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
      refine congrArg (_ ≫ ·) (Eq.trans ?_ (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).symm)
      exact nerveMap_comp_comp _ _ _
    · rw [pullback.lift_snd, SSet.ι₁_comp_assoc, ι₁_nerveHomotopy_assoc]
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
      refine congrArg (_ ≫ ·) (Eq.trans ?_ (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).symm)
      exact nerveMap_comp_comp _ _ _

include he₀ in
/-- **The transported family along a curve classifies the bundles of the connection.** -/
theorem exists_isClassifyingFamily_curveFamily (hc : IsCurveConnection S m c)
    (hρc : constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρ =
      pullback.fst (schemeDeRham X).obj.hom (𝟙 _))
    (hfT : AreNaturallyEquivalentOver Z.obj.hom (pairPointsMap (A := A) θ ≫ fT.hom).left
      (pairTorsorsMap S he₀ ≫ ψ).left) :
    ∃ e : Q.obj ⟶ mappingFibration (schemeDeRham X).obj Z.obj,
      uncurry e = (prodDeRhamMap Q f ≫ fT).hom ∧
        IsClassifyingFamily (CategoryOfElements.π
          ((Scheme.schemePoints (CommRingCat.of k)).obj V)) (ReductionPoint.forget X) ψ ρ hρ
          (LanglandsStatement.classicalPointsMap X) (familyTorsors P c) (θ ≫ e) := by
  have := animatedAlgebras.quasicategory k
  have hq := Z.property.isCoCartesianFibration
  obtain ⟨e, he⟩ := exists_uncurry_eq Q.property (prodDeRhamMap Q f ≫ fT).hom
  refine ⟨e, he, ?_⟩
  obtain ⟨x, y, h, ⟨hx₀, hx⟩, ⟨hy₀, hy⟩, hlift⟩ := exists_paths_tensorPairs (V := V) (X := X) θ
  let r := CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj V)
  let i := (nerveProdIso (SchemePoint V) (ReductionPoint X)).inv
  let G := tensorPairs V X ⋙ pairMap f
  have e₁ := areNaturallyEquivalentOver_sectionsAdjunct_comp
    (T := Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k)) ρ hρ
    (LanglandsStatement.classicalPointsMap X)
    (tensorArrows (nerveMap r) (ReductionPoint.forget X) (DerivedGeometry.tensorLeft k))
    (tensorArrows (nerveMap r) (ReductionPoint.forget X) (DerivedGeometry.tensorRight k))
    (tensorArrows_left_source _ _) (tensorArrows_right_source _ _)
    (tensorArrows_common_target _ _) Z.property hρc θ e x hx₀ hx y hy₀ hy h
  rw [hlift, he] at e₁
  have e₂ : AreNaturallyEquivalentOver Z.obj.hom
      ((i ≫ nerveMap (tensorPairs V X) ≫ (pairPointsMap θ).left) ≫
        (prodDeRhamMap Q f ≫ fT).hom.left)
      (i ≫ nerveMap (G ⋙ pairTorsors S he₀) ≫ ψ.left) := by
    have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_left (i ≫ nerveMap G) hfT
    refine (congrArg₂ (AreNaturallyEquivalentOver Z.obj.hom) ?_ ?_).mp h₁
    · exact comp_nerveMap_comp_of_square i (tensorPairs V X)
        (left_comp_of_square (pairPointsMap_prodMap θ f) fT)
    · exact (Category.assoc _ _ _).trans rfl
  obtain ⟨α, hα⟩ := exists_natTrans_pairTorsors he₀ hc
  have hG : (G ⋙ pairTorsors S he₀) ⋙ LocallyTrivialTorsor.forget k (LaurentPolynomial k) =
      r.prod (ReductionPoint.forget X) ⋙ MonoidalCategory.tensor (CommAlgCat.{u} k) :=
    tensorPairs_alg V X
  have hP : familyTorsors P c ⋙ LocallyTrivialTorsor.forget k (LaurentPolynomial k) =
      r.prod (ReductionPoint.forget X) ⋙ MonoidalCategory.tensor (CommAlgCat.{u} k) := rfl
  have e₃ := CatTransfer.areNaturallyEquivalentOver_comp_left i
    (ProjectiveLine.areNaturallyEquivalentOver_of_natTrans (LocallyTrivialTorsor.forget k
        (LaurentPolynomial k))
      Z.property ψ (F := G ⋙ pairTorsors S he₀) (G := familyTorsors P c) α hG hP
      (NatTrans.ext (funext fun a => by rw [eqToHom_app]; exact hα a)))
  obtain ⟨-, K, h₀, h₁, hK, -⟩ := CatTransfer.areNaturallyEquivalentOver_trans hq e₁
    (CatTransfer.areNaturallyEquivalentOver_trans hq e₂ e₃)
  refine ⟨K, h₀, h₁, hK.trans (congrArg (fst _ _ ≫ ·) ?_)⟩
  exact (sectionsAdjunct_hom ρ hρ (LanglandsStatement.classicalPointsMap X) _ _ _ _ _ (θ ≫ e)).trans
    (tensorArrows_target _ _ _)

include he₀ in
/-- **The bundle of a formal section along a curve is that of the classifying map**: a map from
`V̂` that on the points classifies the bundles of the connection has the transported family along
the curve as its map of pairs. -/
theorem areNaturallyEquivalentOver_uncurry_curveFamily (hc : IsCurveConnection S m c)
    (hρc : constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρ =
      pullback.fst (schemeDeRham X).obj.hom (𝟙 _))
    (hθ : SSet.IsUniversalMapTo IsDerivedStack θ) (hZ : IsDerivedStack Z.obj)
    (hfT : AreNaturallyEquivalentOver Z.obj.hom (pairPointsMap (A := A) θ ≫ fT.hom).left
      (pairTorsorsMap S he₀ ≫ ψ).left)
    {f₁ : (schemeOrdinaryPoints k).obj V ⟶ (localSystems X Z).obj}
    (hf₁ : IsClassifyingFamily (CategoryOfElements.π
      ((Scheme.schemePoints (CommRingCat.of k)).obj V)) (ReductionPoint.forget X) ψ ρ hρ
      (LanglandsStatement.classicalPointsMap X) (familyTorsors P c) f₁)
    {a : Q.obj ⟶ (localSystems X Z).obj}
    (ha : AreNaturallyEquivalentOver (localSystems X Z).obj.hom (θ ≫ a).left f₁.left) :
    AreNaturallyEquivalentOver Z.obj.hom (uncurry a).left
      (prodDeRhamMap Q f ≫ fT).hom.left := by
  have := animatedAlgebras.quasicategory k
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have hL := (localSystems X Z).property
  obtain ⟨e, he, hcl⟩ := exists_isClassifyingFamily_curveFamily (ρ := ρ) (hρ := hρ) he₀ hc hρc hfT
  have h₁ := CatTransfer.areNaturallyEquivalentOver_trans hL.isCoCartesianFibration ha
    (areNaturallyEquivalentOver_of_isClassifyingFamily rfl hρc hf₁ hcl)
  have h₂ := (hθ.2.2 _ hL (isDerivedStack_mappingPrestack (schemeDeRham X) Z hZ)
    ).areNaturallyEquivalentOver hL (f := a) (f' := e) h₁
  rw [← he]
  exact areNaturallyEquivalentOver_uncurry (schemeDeRham X).property Z.property h₂

end SatakeTheory.RankOne.LanglandsSpectral

end
