import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ChartColumns

/-!
# Tensor points that serve all groups

Let `S` be the affine prestack of an algebra `R`.  There is one choice of dg points of `S × X_dR`
over the tensor products of `R` with the classical points of the curve `X` such that, for every
group and every family of local systems over `S`, the values of the family at these points are the
values of the torsor with connection that the family classifies.

## Main result

* `SatakeTheory.MainEquivalence.exists_tensorPoints_values`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet
open AlgebraicGeometry DerivedGeometry InfinityCat DerivedGeometry.Prestack
open LanglandsStatement LanglandsSpectral SatakeTheory.Tori SatakeTheory.CoarseFunctor
open SSet.ArrowRetraction
open ClassicalLanglands (LocalSystemPoint)
open LanglandsTheory.CrystalPoint (finiteTypePoints)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] {S : Prestack k}

/-- **Tensor points that serve all groups**: there are tensor points of `S × X_dR` at which every
family of local systems over the affine prestack `S`, for any group, has the values of the torsor
with connection that it classifies. -/
theorem exists_tensorPoints_values {w : S.points _⦋0⦌} (hw : IsStronglyInitial w)
    {R : CommAlgCat.{u} k}
    (hw' : S.proj.app (op ⦋0⦌) w =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm R)) :
    ∃ P : nerve (ReductionPoint X) ⟶ (dgPoints (prod S (schemeDeRham X)) : SSet.{u + 1}),
      IsTensorPoints R P ∧
      ∀ {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] {BG : Prestack k}
        {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
        {s : nerve (LocallyTrivialTorsor k H) ⟶ (dgPoints BG : SSet.{u + 1})}
        (_ : IsResolvedLift (nerveMap (LocallyTrivialTorsor.forget k H)) ψ.left s)
        {ρ : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left}
        {hρ : ρ ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)}
        (_ : constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρ =
          pullback.fst (schemeDeRham X).obj.hom (𝟙 _))
        {Pr : ObjectProperty (LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))}
        {φ : Over.mk (nerveMap (propertyAlgebras Pr) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
          (localSystems X BG).obj}
        (_ : IsClassifyingFamily (propertyAlgebras Pr) (ReductionPoint.forget X) ψ ρ hρ
          (classicalPointsMap X) (propertyTorsors Pr) φ)
        (Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
          (X ⊗ (algSpec (CommRingCat.of k)).obj (op R)))
        (C : Q.ConnectionAlongFst) (hA : Pr ⟨⟨R, Q⟩, C⟩) {f : S ⟶ localSystems X BG}
        (_ : (Hom.points f).app (op ⦋0⦌) w =
          φ.left.app (op ⦋0⦌) (nerveEquiv.symm (⟨⟨⟨R, Q⟩, C⟩, hA⟩ : Pr.FullSubcategory))),
        AreNaturallyEquivalentOver (dgPoints.algebra BG) (systemPoints P f)
          (nerveMap (Prod.sectR (⟨⟨R, Q⟩, C⟩ : LocalSystemPoint X
            ((Spec (.of H)).asOver (Spec (.of k)))) _ ⋙ connectionTorsors k H X) ≫ s) := by
  obtain ⟨x, y, h, ⟨hx₀, hx⟩, hy₀, hy⟩ := exists_tensorPaths (X := X) hw'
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
  refine ⟨P, ⟨⟨xd, fun q => ?_, hP₁.symm, hxd.1⟩, ⟨yd, hyd₀, hP₂.symm, hyd.1⟩⟩, ?_⟩
  · refine hxd.isStronglyInitial hT (v := ι₀.app (op ⦋0⦌) (nerveEquiv.symm q)) ?_
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app hx₀' (op ⦋0⦌)) (nerveEquiv.symm q)
    exact (e.trans (SSet.const_app_vertex w _)) ▸ hw
  · intro H _ _ _ BG ψ s hs ρ hρ hρc Pr φ hφ Q C hA f hf
    have key := areNaturallyEquivalentOver_systemValues hρc hφ ⟨⟨⟨R, Q⟩, C⟩, hA⟩ x y h hx₀ hx
      hy₀ hy f hf
    have hP' := hP.comp_right (prod.map f (𝟙 _) ≫ universalMap X BG)
    have hs' := hs.comp_left (nerveMap (Prod.sectR (⟨⟨R, Q⟩, C⟩ : LocalSystemPoint X
      ((Spec (.of H)).asOver (Spec (.of k)))) _ ⋙ connectionTorsors k H X))
    have hD : nerveMap (Prod.sectR (⟨⟨R, Q⟩, C⟩ : LocalSystemPoint X
        ((Spec (.of H)).asOver (Spec (.of k)))) _ ⋙ connectionTorsors k H X) ≫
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

end SatakeTheory.MainEquivalence

end
