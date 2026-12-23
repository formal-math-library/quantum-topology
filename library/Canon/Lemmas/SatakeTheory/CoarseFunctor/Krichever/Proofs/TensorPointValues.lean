import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ResolvedPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.SystemValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.TensorPoints
import Canon.Lemmas.SatakeTheory.Unique.ResolvedLiftProducts

/-!
# A family of local systems at dg points over tensor products

Let `S` be the affine prestack of an algebra `R`, and `A` a torsor with connection on a curve `X`
over `R`.  There is a family of local systems over `S` whose values at the dg points of `S × X_dR`
over the tensor products of `R` with the classical points are the values of `A` there.

## Main result

* `SatakeTheory.CoarseFunctor.exists_tensorPoints`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet Limits
open AlgebraicGeometry DerivedGeometry InfinityCat DerivedGeometry.Prestack
open LanglandsStatement LanglandsSpectral SatakeTheory.Tori SSet.ArrowRetraction
open ClassicalLanglands (LocalSystemPoint)
open LanglandsTheory.CrystalPoint (finiteTypePoints)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {S : Prestack k}

omit [CharZero k] in
/-- On the diagonal the arrows into the tensor products are those of a transformation. -/
theorem toHomotopy_tensorArrows_diagonal (R : CommAlgCat.{u} k)
    {F : CommAlgCat.{u} k × CommAlgCat.{u} k ⥤ CommAlgCat.{u} k}
    (η : F ⟶ MonoidalCategory.tensor (CommAlgCat.{u} k)) :
    lift (𝟙 (nerve (ReductionPoint X) : SSet.{u + 1})) (𝟙 _) ▷ Δ[1] ≫
        toHomotopy (tensorArrows (nerveMap (constantAlgebra X R)) (ReductionPoint.forget X) η) =
      InfinityCat.nerveHomotopy (Functor.whiskerLeft
        (((Functor.const _).obj R).prod' (ReductionPoint.forget X)) η) ≫
          animatedAlgebras.ofAlgebraFunctor k := by
  rw [← toHomotopy_comp]
  have h : lift (𝟙 (nerve (ReductionPoint X) : SSet.{u + 1})) (𝟙 _) ≫
      valuePairs (nerveMap (constantAlgebra X R)) (ReductionPoint.forget X) =
        nerveMap (((Functor.const _).obj R).prod' (ReductionPoint.forget X)) := rfl
  rw [← Category.assoc, h, toHomotopy_comp, InfinityCat.mappingFibration.transformationArrows,
    toHomotopy_toArrows, ← Category.assoc, nerveMap_whiskerRight_nerveHomotopy]

/-- **A family of local systems with the values of a connection torsor** over the tensor products
with the classical points. -/
theorem exists_tensorPoints [IsAlgClosed k] [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] {BG : Prestack k}
    {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (Limits.pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    {s : nerve (LocallyTrivialTorsor k H) ⟶ (dgPoints BG : SSet.{u + 1})}
    (hs : IsResolvedLift (nerveMap (LocallyTrivialTorsor.forget k H)) ψ.left s)
    (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) {w : S.points _⦋0⦌}
    (hw : IsStronglyInitial w) (hw' : S.proj.app _ w =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm A.toBunPoint.algebra)) :
    ∃ P : nerve (ReductionPoint X) ⟶ (dgPoints (prod S (schemeDeRham X)) : SSet.{u + 1}),
      IsTensorPoints A.toBunPoint.algebra P ∧ ∃ f : S ⟶ localSystems X BG,
        AreNaturallyEquivalentOver (dgPoints.algebra BG)
          (P ≫ dgPointsMap (prod.map f (𝟙 _) ≫ universalMap X BG))
          (nerveMap (Prod.sectR A _ ⋙ connectionTorsors k H X) ≫ s) := by
  obtain ⟨ρ, hρ, hρc⟩ := mappingFibration.exists_transport (schemeDeRham X).property
  obtain ⟨φ, hφ, -⟩ := exists_classifyingFamily_connectionTorsors (H := H) (X := X) ⊤ ψ hψ ρ hρ hρc
  let A' : (⊤ : ObjectProperty
    (LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))).FullSubcategory := ⟨A, trivial⟩
  obtain ⟨f₀, hf₀, hf⟩ := (localSystems X BG).property.exists_map_of_isStronglyInitial S.proj hw
    (φ.left.app (op ⦋0⦌) (nerveEquiv.symm A'))
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w φ) (op ⦋0⦌)) _).trans hw'.symm)
  let f : S ⟶ localSystems X BG := ObjectProperty.homMk (Over.homMk f₀ hf₀)
  obtain ⟨x, y, h, ⟨hx₀, hx⟩, hy₀, hy⟩ := exists_tensorPaths (X := X) hw'
  have key := areNaturallyEquivalentOver_systemValues hρc hφ A' x y h hx₀ hx hy₀ hy f hf
  let R := A.toBunPoint.algebra
  let δ : (nerve (ReductionPoint X) : SSet.{u + 1}) ⟶ nerve (ReductionPoint X) ⊗
    nerve (ReductionPoint X) := lift (𝟙 _) (𝟙 _)
  have hx' : (δ ▷ Δ[1] ≫ x) ≫ S.proj =
      InfinityCat.nerveHomotopy (includeLeft X R) ≫ animatedAlgebras.ofAlgebraFunctor k := by
    rw [Category.assoc, hx]
    exact toHomotopy_tensorArrows_diagonal R (DerivedGeometry.tensorLeft k)
  have hy' : (δ ▷ Δ[1] ≫ y) ≫ (schemeDeRham X).proj =
      InfinityCat.nerveHomotopy (includeRight X R) ≫ animatedAlgebras.ofAlgebraFunctor k := by
    rw [Category.assoc, hy]
    exact toHomotopy_tensorArrows_diagonal R (DerivedGeometry.tensorRight k)
  have hx₀' : ι₀ ≫ δ ▷ Δ[1] ≫ x = SSet.const w := by
    rw [ι₀_comp_assoc, hx₀, SSet.comp_const]
  have hy₀' : ι₀ ≫ δ ▷ Δ[1] ≫ y = (classicalPointsMap X).left := by
    rw [ι₀_comp_assoc, hy₀]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (lift_snd _ _)).trans (Category.id_comp _))
  have : Mono (ι₀ : (nerve (ReductionPoint X) : SSet.{u + 1}) ⟶ nerve (ReductionPoint X) ⊗ Δ[1]) :=
    mono_of_mono_fac (ι₀_fst _)
  obtain ⟨xd, hxd⟩ := exists_isResolvedLift hx'
  obtain ⟨yd, hyd, hyd₀⟩ := exists_isResolvedLift_extending ι₀ hy' (s₀ := finiteTypePoints X) (by
    rw [hy₀', ι₀_nerveHomotopy]
    exact isResolvedLift_finiteTypePoints X)
  have hT : InfinityCat.IsEquivalence (toAnimated k) := isEquivalence_toAnimated k
  have hxe := hxd.comp_left ι₁
  have hye := hyd.comp_left ι₁
  rw [ι₁_nerveHomotopy] at hxe hye
  have h' : (ι₁ ≫ δ ▷ Δ[1] ≫ x) ≫ S.proj = (ι₁ ≫ δ ▷ Δ[1] ≫ y) ≫ (schemeDeRham X).proj := by
    rw [ι₁_comp_assoc, ι₁_comp_assoc, Category.assoc, Category.assoc]
    exact congrArg (δ ≫ ·) h
  obtain ⟨P, hP₁, hP₂, hP⟩ := hxe.exists_prod hye h'
  refine ⟨P, ⟨⟨xd, fun q => ?_, hP₁.symm, hxd.1⟩, ⟨yd, hyd₀, hP₂.symm, hyd.1⟩⟩, f, ?_⟩
  · refine hxd.isStronglyInitial hT (v := ι₀.app (op ⦋0⦌) (nerveEquiv.symm q)) ?_
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app hx₀' (op ⦋0⦌)) (nerveEquiv.symm q)
    exact (e.trans (SSet.const_app_vertex w _)) ▸ hw
  · have hP' := hP.comp_right (prod.map f (𝟙 _) ≫ universalMap X BG)
    have hs' := hs.comp_left (nerveMap (Prod.sectR A _ ⋙ connectionTorsors k H X))
    have hD : nerveMap (Prod.sectR A _ ⋙ connectionTorsors k H X) ≫
        nerveMap (LocallyTrivialTorsor.forget k H) = nerveMap (tensorAlgebra X R) := rfl
    rw [hD] at hs'
    refine (hP'.areNaturallyEquivalentOver_iff hs').1 ?_
    have e₁ : δ ≫ pullback.lift (ι₁ ≫ x) (ι₁ ≫ y) h =
        pullback.lift (ι₁ ≫ δ ▷ Δ[1] ≫ x) (ι₁ ≫ δ ▷ Δ[1] ≫ y) h' := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ι₁_comp_assoc]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ι₁_comp_assoc]
    refine (congrArg₂ (AreNaturallyEquivalentOver BG.obj.hom) ?_ ?_).mp
      (CatTransfer.areNaturallyEquivalentOver_comp_left δ key)
    · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e₁)
    · exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (lift_snd _ _)).trans (Category.id_comp _))

end SatakeTheory.CoarseFunctor
