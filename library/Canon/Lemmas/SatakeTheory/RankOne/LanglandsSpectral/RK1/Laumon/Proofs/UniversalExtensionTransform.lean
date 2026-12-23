import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SchemeStackCover.Proofs.Cover
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.ConnectionModuliFunctions
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.Proofs.LaumonSchemeDeRham

/-!
# Laumon's transform of the universal extension

Let `D` be dual to the abelian variety `A` and `W` the moduli of line bundles with connection on
`A`, affine over `D`.  The line classes of schemes go to classes of sheaves on their stacks so
that a line bundle on the stack of `W` times `A_dR` has an equivalence as its functor as soon as
it restricts on `A × W` to the pullback of the Poincaré bundle or to its inverse.

See more: Laumon, *Transformation de Fourier généralisée*, Theorem 3.2.1.

## Main results

* `LanglandsSpectral.RankOne.exists_lineClasses_isEquivalence_kernel`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack MonObj GrpObj ClassicalLanglands
  SatakeTheory.RankOne.ClassicalLanglands InfinityCat.SymmetricMonoidalInfinityCategory
  LanglandsStatement SatakeTheory.RankOne.LanglandsStatement
  SatakeTheory.RankOne.LanglandsStatement.CentralTwistFixtures

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

set_option synthInstance.maxHeartbeats 100000

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

open SatakeTheory.RankOne

attribute [local instance] Scheme.quasicompactSeparatedGrpObj DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Quasicategory (DGAlgebra k)]

-- the products of schemes are slow to unify

set_option maxHeartbeats 1000000 in
-- the products of schemes are slow to unify
/-- **Laumon's transform of the universal extension is an equivalence**, for classes given up to
inversion. -/
theorem exists_lineClasses_isEquivalence_kernel (hM : IsCoCartesianFamily (moduleFamilyProj k))
    (F : Over (AlgebraicGeometry.Spec (CommRingCat.of k)) ⥤ Prestack k)
    (θ : schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _)
    (hθ : ∀ X, IsUniversalMapTo IsDerivedStack (θ.app X))
    {A D : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} [GrpObj A] [IsAbelianVariety A]
    [IsCommMonObj A]
    [Smooth A.hom] [GrpObj D] [IsAbelianVariety D]
    {Pd : RigidifiedLineBundle η[A] D} (hPd : IsDualAbelianVariety A D Pd)
    (hlaw : Pd.IsTensorLaw) {Fr : InvariantFrame A} (hdim : topologicalKrullDim A.left = Fr.rank)
    {V : Over D.left} [GrpObj ((Over.map D.hom).obj V)]
    [IsAffineHom (ClassicalLanglands.point V).left]
    [Flat (ClassicalLanglands.point V).left] [IsMonHom (ClassicalLanglands.point V)]
    [Smooth ((Over.map D.hom).obj V).hom]
    [IsSeparated ((Over.map D.hom).obj V).hom] [CompactSpace ((Over.map D.hom).obj V).left]
    (P : ConnectionLineBundle A ((Over.map D.hom).obj V))
    (e : (connectionFunctor Fr Pd.bundle.2).RepresentableBy V)
    (φ₀ : (Scheme.Modules.pullback (A ◁ ClassicalLanglands.point V).left).obj Pd.bundle.1 ≅ P.obj)
    (hpoint : (FrameDerivative.ofConnection P.connection).congrIso φ₀ = e.homEquiv (𝟙 V)) :
    ∃ ψ : ∀ X : (qcsSchemes k).FullSubcategory,
        X.obj.left.LineClass →* SheafClasses (F.obj X.obj),
      (∀ X, Function.Injective (ψ X)) ∧
      (∀ (X : (qcsSchemes k).FullSubcategory) (N : (QCoh (F.obj X.obj) : SSet.{u + 1}) _⦋0⦌),
        IsLineBundle (F.obj X.obj) N → ∃ a, ψ X a = sheafClass N) ∧
      (∀ (X Y : (qcsSchemes k).FullSubcategory) (f : Y ⟶ X) (a : X.obj.left.LineClass),
        ψ Y (Scheme.LineClass.along f.hom a) = pullbackClass (F.map f.hom) (ψ X a)) ∧
      ∀ (hA : qcsSchemes k A) (hW : qcsSchemes k ((Over.map D.hom).obj V))
        {K : (QCoh (Prestack.prod (F.obj ((Over.map D.hom).obj V)) (schemeDeRham A)) :
          SSet.{u + 1}) _⦋0⦌},
      IsLineBundle (Prestack.prod (F.obj ((Over.map D.hom).obj V)) (schemeDeRham A)) K →
      (let A₀ : (qcsSchemes k).FullSubcategory := ⟨A, hA⟩
        let Y : (qcsSchemes k).FullSubcategory := ⟨_, hW⟩
        let c : (A₀ ⊗ Y).obj.left.LineClass :=
          Scheme.LineClass.along (A ◁ ClassicalLanglands.point V) Pd.lineClass
        (∀ g : F.obj A ⟶ schemeDeRham A,
          (θ.app A).left ≫ Hom.points g = nerveMap (reduceElements A) ≫
            PointedPoints.toDeRham (ofAlgebraFunctor_reducedPiZero k) →
          pullbackClass (prod.lift (F.map (snd A₀ Y).hom) (F.map (fst A₀ Y).hom ≫ g))
            (sheafClass K) = ψ (A₀ ⊗ Y) c) ∨
        ∀ g : F.obj A ⟶ schemeDeRham A,
          (θ.app A).left ≫ Hom.points g = nerveMap (reduceElements A) ≫
            PointedPoints.toDeRham (ofAlgebraFunctor_reducedPiZero k) →
          pullbackClass (prod.lift (F.map (snd A₀ Y).hom) (F.map (fst A₀ Y).hom ≫ g))
            (sheafClass K) = ψ (A₀ ⊗ Y) c⁻¹) →
      ∀ {S : underlyingQCat
            (qcohMonoidal hM (Prestack.prod (F.obj ((Over.map D.hom).obj V)) (schemeDeRham A))) ⟶
          underlyingQCat (qcohMonoidal hM (schemeDeRham A))}
        (_ : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hM (schemeDeRham A))
          (D := qcohMonoidal hM (Prestack.prod (F.obj ((Over.map D.hom).obj V)) (schemeDeRham A)))
          (isSymMonFunctor_pullback hM
            (prod.snd (F.obj ((Over.map D.hom).obj V)) (schemeDeRham A)))) S)
        {T : (QCoh (Prestack.prod (F.obj ((Over.map D.hom).obj V)) (schemeDeRham A)) : SSet.{u + 1})
           ⊗
            (QCoh (Prestack.prod (F.obj ((Over.map D.hom).obj V)) (schemeDeRham A)) : SSet.{u + 1})
            ⟶
          (QCoh (Prestack.prod (F.obj ((Over.map D.hom).obj V)) (schemeDeRham A)) : SSet.{u + 1})}
        (_ : (qcohMonoidal hM (Prestack.prod (F.obj ((Over.map D.hom).obj V))
          (schemeDeRham A))).IsTensorProduct T),
        InfinityCat.IsEquivalence (X := (QCoh (F.obj ((Over.map D.hom).obj V)) : SSet.{u + 1}))
          (Y := (QCoh (schemeDeRham A) : SSet.{u + 1}))
          (underlyingPullback (prod.fst (F.obj ((Over.map D.hom).obj V)) (schemeDeRham A)) ≫
            (lift (𝟙 _) (SSet.const K) ≫ T) ≫ S.hom) := by
  obtain ⟨D₀⟩ := DiscreteHomotopy.nonempty k
  obtain ⟨E, L, q, h, u', Φ, ⟨hΦ, hn, huc⟩, hu, hup, hut, hsingle⟩ :=
    exists_schemeStackEquivalences_single hM F θ hθ D₀
  obtain ⟨ψ, hψi, hψs, hψn, hψu⟩ := exists_lineClasses_schemeStack hM F θ hθ h hΦ hn huc
  refine ⟨ψ, hψi, hψs, hψn, fun hA hW K hKl hK S adjS T hT => ?_⟩
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  have : CompactSpace D.left := QuasiCompact.compactSpace_of_compactSpace D.hom
  have : A.left.IsSeparated := ⟨by rw [← Limits.terminal.comp_from A.hom]; infer_instance⟩
  have : D.left.IsSeparated := ⟨by rw [← Limits.terminal.comp_from D.hom]; infer_instance⟩
  have : ((Over.map D.hom).obj V).left.IsSeparated :=
    ⟨by rw [← Limits.terminal.comp_from ((Over.map D.hom).obj V).hom]; infer_instance⟩
  have := IsAbelianVariety.smooth D
  have hT' := isEquivalence_toAnimated k
  have hpW := isPerfectArtinStack_of_schemeOnClassicalPoints (hθ ((Over.map D.hom).obj V))
    (isEquivalence_schemeOnClassicalPoints hT' _ (hθ _))
  have hpD := isPerfectArtinStack_of_schemeOnClassicalPoints (hθ D)
    (isEquivalence_schemeOnClassicalPoints hT' _ (hθ _))
  let A₀ : (qcsSchemes k).FullSubcategory := ⟨A, hA⟩
  let D₁ : (qcsSchemes k).FullSubcategory := ⟨D, by constructor <;> infer_instance⟩
  let Y : (qcsSchemes k).FullSubcategory := ⟨_, hW⟩
  let c : (A₀ ⊗ Y).obj.left.LineClass := Scheme.LineClass.along (A ◁ ClassicalLanglands.point V)
    Pd.lineClass
  have hC1 := fun (K' : (QCoh (Prestack.prod (F.obj ((Over.map D.hom).obj V)) (schemeDeRham A)) :
      SSet.{u + 1}) _⦋0⦌) hKl' hK' =>
    isEquivalence_kernel_schemeDeRham (A := A₀) (B := D₁) hM F θ hθ D₀ h hu hup hut hsingle
      hψn hψu hPd hlaw Fr hdim P e φ₀ hpoint hW
        (surjective_appTop_connectionModuli hPd hlaw Fr e)
      hpW hpD (K := K') hKl' hK' adjS hT
  rcases hK with hK | hK
  · exact hC1 K hKl hK
  -- the inversion of the moduli exchanges the two classes
  let W := (Over.map D.hom).obj V
  let i : Y ⟶ Y := ObjectProperty.homMk ι[W]
  have hii : F.map ι[W] ≫ F.map ι[W] = 𝟙 (F.obj W) := by
    rw [← F.map_comp, show ι[W] ≫ ι[W] = 𝟙 W by simp, F.map_id]
  have hi : InfinityCat.IsEquivalence (underlyingPullback (F.map ι[W])) := by
    have : IsIso (underlyingPullback (F.map ι[W])) := ⟨underlyingPullback (F.map ι[W]),
      by rw [← underlyingPullback_comp, hii, underlyingPullback_id],
      by rw [← underlyingPullback_comp, hii, underlyingPullback_id]⟩
    have := (underlyingQCat (qcohMonoidal hM (F.obj W))).property
    exact isEquivalence_of_isIso _
  let u₀ := prod.map (F.map ι[W]) (𝟙 (schemeDeRham A))
  let K' := (underlyingPullback u₀).app (op ⦋0⦌) K
  have hcl : sheafClass K' = pullbackClass u₀ (sheafClass K) :=
    (pullbackClass_sheafClass _ _).symm
  have hl := hC1 K' (hKl.pullback _) fun g hg => by
    have e₁ : prod.lift (F.map (snd A₀ Y).hom) (F.map (fst A₀ Y).hom ≫ g) ≫ u₀ =
        F.map (A₀ ◁ i).hom ≫
          prod.lift (F.map (snd A₀ Y).hom) (F.map (fst A₀ Y).hom ≫ g) := by
      refine prod.hom_ext ?_ ?_
      · rw [Category.assoc, prod.map_fst, ← Category.assoc, prod.lift_fst, Category.assoc,
          prod.lift_fst, ← F.map_comp, ← F.map_comp]
        exact congrArg F.map (congrArg (fun m => m.hom) (whiskerLeft_snd A₀ i).symm)
      · rw [Category.assoc, prod.map_snd, Category.comp_id, prod.lift_snd, Category.assoc,
          prod.lift_snd, ← Category.assoc, ← F.map_comp]
        exact congrArg (F.map · ≫ g) (congrArg (fun m => m.hom) (whiskerLeft_fst A₀ i).symm)
    change pullbackClass (prod.lift (F.map (snd A₀ Y).hom) (F.map (fst A₀ Y).hom ≫ g))
      (sheafClass K') = ψ (A₀ ⊗ Y) c
    rw [hcl, pullbackClass_pullbackClass, e₁, ← pullbackClass_pullbackClass, hK g hg, ← hψn]
    refine congrArg (ψ (A₀ ⊗ Y)) ?_
    change Scheme.LineClass.along (A ◁ ι[W]) c⁻¹ =
      Scheme.LineClass.along (A ◁ ClassicalLanglands.point V) Pd.lineClass
    rw [Scheme.LineClass.along, map_inv, ← Scheme.LineClass.along, Scheme.LineClass.along_along,
      ← whiskerLeft_comp,
      show ι[W] ≫ ClassicalLanglands.point V =
        (ClassicalLanglands.point V)⁻¹ by rw [GrpObj.inv_hom, Hom.inv_def],
      hlaw.along_whiskerLeft_inv, _root_.inv_inv]
  have hr := RK1.areNaturallyEquivalent_kernel_restrict hM hpW hpW (𝟙 (schemeDeRham A))
    (F.map ι[W]) hi adjS adjS hT hT hKl K' hcl
  rw [underlyingPullback_id, Category.comp_id] at hr
  have := (underlyingQCat (qcohMonoidal hM (schemeDeRham A))).property
  exact (hi.comp hl).of_areNaturallyEquivalent hr.symm

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
