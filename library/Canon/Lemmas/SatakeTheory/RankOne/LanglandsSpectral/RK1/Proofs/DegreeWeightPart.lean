import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Component.Proofs.ProductCharts
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Component.Proofs.UniversalExtensionGeometry
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.AtlasWeight
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.StackForgetful

/-!
# The weight of a Poincaré bundle on each degree of the Picard stack of a curve

Every part of fixed degree of the Picard stack of a curve has the Jacobian as atlas, and the stack
of the Jacobian maps to it by a map with conservative pullback.  So on every degree `d` a Poincaré
bundle is `g ^ d` times a line bundle on the models and the stack of the Jacobian.

See more: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, p. 13.

## Main results

* `LanglandsSpectral.RK1.isTrivialTorsorPoint_homMk`: the point of a trivialised model.
* `LanglandsSpectral.RK1.exists_weight_shape_degreePiece`: the shape on every degree.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open AlgebraicGeometry DerivedGeometry SatakeTheory.RankOne.DerivedGeometry InfinityCat
  LanglandsStatement
open DerivedGeometry.PerfectStacks SatakeTheory.RankOne.DerivedGeometry.PerfectStacks
open SatakeTheory.RankOne.DerivedGeometry.Prestack (sheafClass pullbackClass)
open ClassicalLanglands ClassicalLanglands.Picard SatakeTheory.RankOne.LanglandsStatement.RankOne

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

open SatakeTheory.RankOne

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {Z : Prestack k}
  {ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}

/-- A section with the trivial torsor over the ground field is a point of the trivial torsor. -/
theorem isTrivialTorsorPoint_homMk
    {e : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ Z.obj}
    (hv : e.left.app (op ⦋0⦌) ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (nerveEquiv.symm (CommAlgCat.of k k))) =
      ζ.left.app (op ⦋0⦌) (trivialTorsor k (AddMonoidAlgebra k ℤ))) :
    IsTrivialTorsorPoint k (AddMonoidAlgebra k ℤ) ζ
      (ObjectProperty.homMk e : Prestack.point k ⟶ Z) := by
  obtain ⟨d⟩ := (isStronglyInitial_ofAlgebraFunctor_self
    (isEquivalence_toAnimated k)).nonempty_edge ((toAnimated k).app _
      (algebraVertex (groundSemifree k)))
  exact ⟨(d.map e.left).ofEq ((congrArg (fun o => e.left.app (op ⦋0⦌)
    ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) o)) (ComposableArrows.ext₀ rfl)).trans hv)
      rfl⟩

variable [IsAlgClosed k] [Quasicategory (DGAlgebra k)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **On every degree a Poincaré bundle has the weight of the degree.** -/
theorem exists_weight_shape_degreePiece (hq : IsCoCartesianFamily (moduleFamilyProj k))
    (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ)
    {e : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ Z.obj}
    (hv : e.left.app (op ⦋0⦌) ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (nerveEquiv.symm (CommAlgCat.of k k))) =
      ζ.left.app (op ⦋0⦌) (trivialTorsor k (AddMonoidAlgebra k ℤ)))
    {p : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X} (C : TwoChartCover X.hom)
    {A : Over (Spec (CommRingCat.of k))} (r : (picardDegreeFunctor p 0).RepresentableBy A)
    (hA : smoothSeparatedFiniteType k A)
    {F : Over (Spec (CommRingCat.of k)) ⥤ Prestack k}
    {θ : schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _}
    (hθ : ∀ Y, IsUniversalMapTo IsDerivedStack (θ.app Y))
    {J O : Prestack k} (hJ : Prestack.IsPerfectArtinStack J) (hO : Prestack.IsPerfectArtinStack O)
    (hJc : ∃ (n : ℕ) (y : Fin n → (Prestack.dgPoints J : SSet.{u + 1}) _⦋0⦌),
      (∀ i, Prestack.IsAffineOpenPoint J (y i).1.1) ∧
      (∀ x, IsField (pointRing (animatedAlgebras.piZero k) J.proj x) →
        ∃ i, Nonempty (Edge (y i).1.1 x)) ∧
      ∀ i, Algebra.FiniteType k (schemeRing (y i)))
    (hOc : ∃ (n : ℕ) (y : Fin n → (Prestack.dgPoints O : SSet.{u + 1}) _⦋0⦌),
      (∀ i, Prestack.IsAffineOpenPoint O (y i).1.1) ∧
      (∀ x, IsField (pointRing (animatedAlgebras.piZero k) O.proj x) →
        ∃ i, Nonempty (Edge (y i).1.1 x)) ∧
      ∀ i, Algebra.FiniteType k (schemeRing (y i)))
    {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌} (hL : Prestack.IsGeneratingLineBundle Z L)
    {g : (Prestack.SheafClasses Z)ˣ} (hg : Units.val g = sheafClass L)
    (uJ : J ⟶ LanglandsStatement.localSystems X Z) (uO : O ⟶ LanglandsStatement.localSystems X Z)
    (Ψ : Prestack.prod (Prestack.prod J O) Z ⟶ LanglandsStatement.localSystems X Z)
    (hU : pullbackClass (Prestack.prod.map Ψ (𝟙 (schemeDeRham X)))
        (sheafClass (universalBundle L)) =
      pullbackClass (Prestack.prod.map (Prestack.prod.fst (Prestack.prod J O) Z ≫
          Prestack.prod.fst J O ≫ uJ) (𝟙 (schemeDeRham X))) (sheafClass (universalBundle L)) *
        pullbackClass (Prestack.prod.map (Prestack.prod.fst (Prestack.prod J O) Z ≫
          Prestack.prod.snd J O ≫ uO) (𝟙 (schemeDeRham X))) (sheafClass (universalBundle L)) *
        pullbackClass (Prestack.prod.fst (Prestack.prod (Prestack.prod J O) Z) (schemeDeRham X) ≫
          Prestack.prod.snd (Prestack.prod J O) Z) (sheafClass L))
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (ha : HasPointValues a)
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : HasTensorValues m)
    {P : (Prestack.QCoh (Prestack.prod (LanglandsStatement.localSystems X Z)
       (picardPrestack X).deRham) :
      SSet.{u + 1}) _⦋0⦌} (hP : HasPoincareLaws L a m P) (d : ℤ) :
    ∃ (A' : Prestack k) (c : A' ⟶ (degreePiece X d).deRham),
      IsConservative (Prestack.underlyingPullback c) ∧
      ∃ K₁ : (Prestack.QCoh (Prestack.prod (Prestack.prod J O) A') : SSet.{u + 1}) _⦋0⦌,
        Prestack.IsLineBundle _ K₁ ∧
        pullbackClass (Prestack.prod.map
            (Prestack.prod.lift (Prestack.prod.snd Z (Prestack.prod J O))
              (Prestack.prod.fst Z (Prestack.prod J O)) ≫ Ψ)
            (c ≫ ClassicalPrestack.deRhamMap (degreePieceι X d))) (sheafClass P) =
          pullbackClass (Prestack.prod.fst (Prestack.prod Z (Prestack.prod J O)) A' ≫
              Prestack.prod.fst Z (Prestack.prod J O)) (Units.val (g ^ d)) *
            pullbackClass (Prestack.prod.map (Prestack.prod.snd Z (Prestack.prod J O))
              (𝟙 A')) (sheafClass K₁) := by
  obtain ⟨i⟩ := C.nonempty_picardDegreeFunctor_iso p 0 d
  obtain ⟨Lu, hLu⟩ := exists_isUniversal (r.ofIso i)
  obtain ⟨c₀, hc₀⟩ := exists_isConservative_schemeStack_deRham hθ hA
  have : Smooth A.hom := hA.1
  have : IsSeparated A.hom := hA.2.1
  have : QuasiCompact A.hom := hA.2.2
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  obtain ⟨hFA, -, -, hFc⟩ := exists_finite_charts_schemeStack (hθ A)
  obtain ⟨n, y, hy, hcov, hft⟩ := exists_finite_charts_prod (exists_finite_charts_prod hJc hOc) hFc
  exact exists_weight_shape_degreeAtlas hq hζ hL hg (isTrivialTorsorPoint_homMk hv) uJ uO Ψ hU ha
    hm hP hLu c₀ hc₀
    (isPerfectArtinStack_prod_of_perfect (isPerfectArtinStack_prod_of_perfect hJ hO) hFA)
    hy hcov hft

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
