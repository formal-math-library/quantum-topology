import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.DiagramFamilies
import Canon.Lemmas.LanglandsSpectral.RK1.SectionsUncurry
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartExtension
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.EigenClass

/-!
# Values of a family of local systems at tensor products

Let `S` be a prestack with a point `w` over an algebra `R`.  Over the tensor products of `R` with
the classical points of `X_dR`, the point `w` and the classical points move to a pair of points.  A
family of local systems on `X` over `S` with value at `w` classified by a connection torsor `A` over
`R` has at these pairs the values of `A` at the classical points.

## Main results

* `SatakeTheory.CoarseFunctor.exists_tensorPaths`: the pair of points, with its two paths.
* `SatakeTheory.CoarseFunctor.areNaturallyEquivalentOver_systemValues`: the values of the family.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry DerivedGeometry InfinityCat InfinityCat.mappingFibration
open LanglandsStatement LanglandsSpectral SatakeTheory.Tori SSet.ArrowRetraction
open ClassicalLanglands (LocalSystemPoint)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} (R : CommAlgCat.{u} k)

variable (X) in
/-- The algebra `R` at every classical point. -/
abbrev constantAlgebra : ReductionPoint X ⥤ CommAlgCat.{u} k :=
  (Functor.const _).obj R

variable {R} {S : Prestack k} {w : S.points _⦋0⦌}

/-- A point over `R` and the classical points of `X_dR` move along the two inclusions into the
tensor products. -/
theorem exists_tensorPaths
    (hw : S.proj.app _ w =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm R)) :
    ∃ (x : (nerve (ReductionPoint X) ⊗ nerve (ReductionPoint X)) ⊗ Δ[1] ⟶ S.points)
      (y : (nerve (ReductionPoint X) ⊗ nerve (ReductionPoint X)) ⊗ Δ[1] ⟶ (schemeDeRham X).points)
      (_ : (SSet.ι₁ ≫ x) ≫ S.proj = (SSet.ι₁ ≫ y) ≫ (schemeDeRham X).proj),
      (SSet.ι₀ ≫ x = SSet.const w ∧ x ≫ S.proj = toHomotopy (tensorArrows
        (nerveMap (constantAlgebra X R)) (ReductionPoint.forget X) (tensorLeft k))) ∧
      SSet.ι₀ ≫ y = snd _ _ ≫ (classicalPointsMap X).left ∧ y ≫ (schemeDeRham X).proj =
        toHomotopy (tensorArrows (nerveMap (constantAlgebra X R)) (ReductionPoint.forget X)
          (tensorRight k)) := by
  have hc : nerveMap (constantAlgebra X R) = SSet.const (nerveEquiv.symm R) :=
    nerveMap_const R
  obtain ⟨x, hx, hx₀⟩ := S.property.exists_homotopy_lift₀ (toHomotopy (tensorArrows
      (nerveMap (constantAlgebra X R)) (ReductionPoint.forget X) (tensorLeft k)))
    (SSet.const w) (by
      rw [← comp_source]
      refine Eq.trans ?_ (tensorArrows_left_source _ _).symm
      rw [hc]
      refine (SSet.const_comp _ _).trans ((congrArg SSet.const hw).trans ?_)
      refine ((SSet.comp_const _ _).symm.trans (congrArg (fst _ _ ≫ ·)
        (SSet.const_comp _ _).symm)))
  obtain ⟨y, hy, hy₀⟩ := (schemeDeRham X).property.exists_homotopy_lift₀ (toHomotopy (tensorArrows
      (nerveMap (constantAlgebra X R)) (ReductionPoint.forget X) (tensorRight k)))
    (snd _ _ ≫ (classicalPointsMap X).left) (by
      rw [← comp_source]
      refine Eq.trans ?_ (tensorArrows_right_source _ _).symm
      exact (Category.assoc _ _ _).trans (congrArg (snd _ _ ≫ ·) (Over.w (classicalPointsMap X))))
  refine ⟨x, y, ?_, ⟨hx₀, hx⟩, hy₀, hy⟩
  rw [Category.assoc, Category.assoc, hx, hy, ← comp_target, ← comp_target,
    tensorArrows_common_target]

/-- A family with the value of the connection torsor `A` at `w` has at the tensor products the
values of `A` at the classical points. -/
theorem areNaturallyEquivalentOver_systemValues [CharZero k] [IsAlgClosed k] [IsSeparated X.hom]
    [SmoothOfRelativeDimension 1 X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] {BG : Prestack k}
    {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
    {ρ : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left}
    {hρ : ρ ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)}
    (hρc : constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρ =
      pullback.fst (schemeDeRham X).obj.hom (𝟙 _))
    {P : ObjectProperty (LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))}
    {φ : Over.mk (nerveMap (propertyAlgebras P) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
        (localSystems X BG).obj}
    (hφ : IsClassifyingFamily (propertyAlgebras P) (ReductionPoint.forget X) ψ ρ hρ
      (classicalPointsMap X) (propertyTorsors P) φ) (A : P.FullSubcategory)
    (x : (nerve (ReductionPoint X) ⊗ nerve (ReductionPoint X)) ⊗ Δ[1] ⟶ S.points)
    (y : (nerve (ReductionPoint X) ⊗ nerve (ReductionPoint X)) ⊗ Δ[1] ⟶ (schemeDeRham X).points)
    (h : (SSet.ι₁ ≫ x) ≫ S.proj = (SSet.ι₁ ≫ y) ≫ (schemeDeRham X).proj)
    (hx₀ : SSet.ι₀ ≫ x = SSet.const w)
    (hx : x ≫ S.proj = toHomotopy (tensorArrows
      (nerveMap (constantAlgebra X ((propertyAlgebras P).obj A))) (ReductionPoint.forget X)
      (tensorLeft k)))
    (hy₀ : SSet.ι₀ ≫ y = snd _ _ ≫ (classicalPointsMap X).left)
    (hy : y ≫ (schemeDeRham X).proj = toHomotopy (tensorArrows
      (nerveMap (constantAlgebra X ((propertyAlgebras P).obj A))) (ReductionPoint.forget X)
      (tensorRight k)))
    (f : S ⟶ localSystems X BG)
    (hf : (Prestack.Hom.points f).app _ w = φ.left.app (op ⦋0⦌) (nerveEquiv.symm A)) :
    AreNaturallyEquivalentOver BG.obj.hom
      (pullback.lift (SSet.ι₁ ≫ x) (SSet.ι₁ ≫ y) h ≫
        Prestack.Hom.points (Prestack.prod.map f (𝟙 _) ≫ universalMap X BG))
      (snd _ _ ≫ nerveMap (Prod.sectR A _ ⋙ propertyTorsors P) ≫ ψ.left) := by
  have := animatedAlgebras.quasicategory k
  let J := ReductionPoint X
  let R := (propertyAlgebras P).obj A
  let F : J ⥤ P.FullSubcategory := (Functor.const _).obj A
  have hF : F ⋙ propertyAlgebras P = constantAlgebra X R :=
    CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => by
      refine ((propertyAlgebras P).map_id A).trans ?_
      exact ((Category.id_comp _).trans (Category.id_comp _)).symm
  have hf' := isClassifyingFamily_comp_index (propertyTorsors_forget P) F hF hφ
  have hθ : nerveMap F ≫ φ.left = SSet.const w ≫ Prestack.Hom.points f := by
    rw [SSet.const_comp, hf]
    exact (congrArg (· ≫ φ.left) (nerveMap_const A)).trans (SSet.const_comp _ _)
  let T := Over.mk (nerveMap (constantAlgebra X R) ≫ animatedAlgebras.ofAlgebraFunctor k)
  let θ : T ⟶ S.obj := Over.homMk (SSet.const w) (by
    refine (congrArg (SSet.const w ≫ ·) (Prestack.Hom.points_proj f)).symm.trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hθ.symm).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (nerveMap F ≫ ·) (Over.w φ)).trans ?_)
    exact TorsorValues.nerveMap_index_comp F hF)
  have hθ' : θ ≫ f.hom = Over.homMk (nerveMap F) (TorsorValues.nerveMap_index_comp F hF) ≫ φ :=
    Over.OverMorphism.ext hθ.symm
  have e₁ := areNaturallyEquivalentOver_sectionsAdjunct_comp (T := T) ρ hρ (classicalPointsMap X)
    (tensorArrows (nerveMap (constantAlgebra X R)) (ReductionPoint.forget X)
      (DerivedGeometry.tensorLeft k))
    (tensorArrows (nerveMap (constantAlgebra X R)) (ReductionPoint.forget X)
      (DerivedGeometry.tensorRight k))
    (tensorArrows_left_source _ _) (tensorArrows_right_source _ _)
    (tensorArrows_common_target _ _) BG.property hρc θ f.hom x
    (hx₀.trans (SSet.comp_const _ _).symm) hx y hy₀ hy h
  have hu : (uncurry f.hom).left =
      Prestack.Hom.points (Prestack.prod.map f (𝟙 _) ≫ universalMap X BG) := by
    refine (LanglandsTheory.uncurry_eq_pullback_universalLocalSystem f.hom).trans
      (congrArg (· ≫ (universalLocalSystem X BG).left) (pullback.hom_ext ?_ ?_))
    · exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
    · exact (pullback.lift_snd _ _ _).trans ((Category.comp_id _).symm.trans
        (pullback.lift_snd _ _ _).symm)
  obtain ⟨K, h₀, h₁, hK⟩ := hf'
  have e₂ := SSet.areNaturallyEquivalentOver_of_overHomotopy
    (T := Over.mk (tensorValuesMap (nerveMap (constantAlgebra X R)) (ReductionPoint.forget X)))
    BG.property K (h₀.trans (congrArg (sectionsAdjunct ρ hρ (classicalPointsMap X) _ _ _ _ _)
      hθ'.symm)) h₁ hK
  have e₃ : torsorPoints ψ (F.prod (𝟭 J) ⋙ propertyTorsors P) =
      snd _ _ ≫ nerveMap (Prod.sectR A _ ⋙ propertyTorsors P) ≫ ψ.left := by
    refine (Iso.inv_comp_eq _).2 ?_
    rfl
  refine (congrArg₂ (fun m m' => AreNaturallyEquivalentOver BG.obj.hom
    (pullback.lift (SSet.ι₁ ≫ x) (SSet.ι₁ ≫ y) h ≫ m) m') hu e₃).mp ?_
  exact CatTransfer.areNaturallyEquivalentOver_trans BG.property.isCoCartesianFibration
    (CatTransfer.areNaturallyEquivalentOver_symm BG.property.isCoCartesianFibration e₁) e₂

end SatakeTheory.CoarseFunctor
