import Canon.Lemmas.AlgebraicGeometry.SmoothGeometricallyReduced
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Component.Proofs.AtlasTranslation

/-!
# A multiplicative bundle along the atlas of degree zero

Along the atlas of the part of degree zero of the Picard stack by the universal bundle on the
Jacobian a multiplicative line bundle becomes one that is multiplicative for the addition of the
Jacobian: the bundle of a sum of points is the product of their bundles.

See more: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, p. 13.

## Main results

* `LanglandsSpectral.RK1.classAt_atlas_mul`: the bundles of a sum of points;
* `LanglandsSpectral.RK1.pullbackClass_degreeAtlas_mul`: multiplicativity along the atlas.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  SatakeTheory.RankOne.AlgebraicGeometry Opposite
open Simplicial SSet DerivedGeometry SatakeTheory.RankOne.DerivedGeometry ClassicalLanglands
  SatakeTheory.RankOne.LanglandsStatement.RankOne
open AlgebraicGeometry.Scheme.LineClass (along along_mul along_along)
open SatakeTheory.RankOne.DerivedGeometry.Prestack (sheafClass pullbackClass)
open ClassicalLanglands.Picard (TwoChartCover)
open scoped MonObj

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X}
  {A : Over (Spec (CommRingCat.of k))}

/-- The morphism to the Picard stack of a family of degree zero at the points moved by `f`. -/
abbrev movedAtlas (L : (X ⊗ A).left.LineBundle) (hL : HasFibreDegree L.1 0)
    {V : Over (Spec (CommRingCat.of k))} (f : V ⟶ A) :
    (schemePrestack V).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory :=
  (schemePrestackMap f).comp ((degreeAtlas L hL).comp (degreePieceι X 0))

/-- The point of `A` at a point moved by `f`. -/
abbrev movedPoint {V : Over (Spec (CommRingCat.of k))} (f : V ⟶ A)
    (z : (schemePrestack V).obj) :
    (algSpec (CommRingCat.of k)).obj (op ((schemePrestack V).p.obj z)) ⟶ A :=
  (show (algSpec (CommRingCat.of k)).obj (op ((schemePrestack V).p.obj z)) ⟶ V from z.2) ≫ f

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The class at a point is that of the family at the moved point. -/
theorem classAt_movedAtlas (L : (X ⊗ A).left.LineBundle) (hL : HasFibreDegree L.1 0)
    {V : Over (Spec (CommRingCat.of k))} (f : V ⟶ A) (z : (schemePrestack V).obj) :
    LanglandsStatement.RankOne.classAt (movedAtlas L hL f) z =
      along (X ◁ movedPoint f z) (Scheme.LineClass.mk L.1 L.2) :=
  ((classAt_comp _ _ z).trans
    (congrArg (along _) (classAt_degreeAtlas_comp L hL ((schemePrestackMap f).obj z)))).trans
      ((along_along _ _ _).trans (congrArg (fun t => along t _)
        ((MonoidalCategory.whiskerLeft_comp X _ _).symm.trans
          (congrArg (X ◁ ·) ((congrArg (· ≫ movedPoint f z)
            ((algSpec (CommRingCat.of k)).map_id _)).trans (Category.id_comp _))))))

/-- **The class at a sum of points is the product of the classes.** -/
theorem classAt_atlas_mul (C : TwoChartCover X.hom)
    {r : (picardDegreeFunctor x 0).RepresentableBy A} {L : (X ⊗ A).left.LineBundle}
    (hL : IsUniversal r L) (z : (schemePrestack (A ⊗ A)).obj) :
    letI := jacobianGrpObj C x r
    LanglandsStatement.RankOne.classAt (movedAtlas L hL.hasFibreDegree μ[A]) z =
      LanglandsStatement.RankOne.classAt (movedAtlas L hL.hasFibreDegree (fst A A)) z *
        LanglandsStatement.RankOne.classAt (movedAtlas L hL.hasFibreDegree (snd A A)) z := by
  let := jacobianGrpObj C x r
  let U : RigidifiedLineBundle x A := ⟨⟨L.1, L.2⟩, hL.trivial_along.some⟩
  have hU : (r.homEquiv (𝟙 A)).1 = Quotient.mk'' U :=
    hL.classOf_eq.symm.trans (classOf_bundle x (surjective_app_snd_left x) U)
  obtain ⟨e⟩ := nonempty_pullback_mul_iso C x r hU _ (movedPoint (fst A A) z)
    (movedPoint (snd A A) z)
  have hz : movedPoint (fst A A) z * movedPoint (snd A A) z = movedPoint μ[A] z := by
    rw [Hom.mul_def, ← comp_lift, lift_fst_snd, Category.comp_id]
  rw [classAt_movedAtlas, classAt_movedAtlas, classAt_movedAtlas, ← hz]
  exact Scheme.LineClass.mk_eq_mk_iff.2 ⟨e⟩

variable [CharZero k]

/-- **A multiplicative bundle is multiplicative along the atlas of degree zero.** -/
theorem pullbackClass_degreeAtlas_mul (C : TwoChartCover X.hom)
    (r : (picardDegreeFunctor x 0).RepresentableBy A) :
    letI := jacobianGrpObj C x r
    ∀ [IsAbelianVariety A]
      {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
      (_ : HasTensorValues m) {L : (X ⊗ A).left.LineBundle} (hL : IsUniversal r L) {Q : Prestack k}
      {T : (Prestack.QCoh (Prestack.prod Q (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌}
      (_ : IsMultiplicativeBundle m T),
      let c := pullbackClass (Prestack.prod.map (𝟙 Q)
        ((ClassicalPrestack.deRhamMap (degreeAtlas L hL.hasFibreDegree) :
          pointsDeRham A ⟶ _) ≫ ClassicalPrestack.deRhamMap (degreePieceι X 0))) (sheafClass T)
      pullbackClass (Prestack.prod.map (𝟙 Q) (pointsDeRhamMap μ[A])) c =
        pullbackClass (Prestack.prod.map (𝟙 Q) (pointsDeRhamMap (fst A A))) c *
          pullbackClass (Prestack.prod.map (𝟙 Q) (pointsDeRhamMap (snd A A))) c := by
  let := jacobianGrpObj C x r
  intro _ m hm L hL Q T hT c
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  have : Smooth (A ⊗ A).hom := by
    rw [Over.tensorObj_hom]
    have := IsAbelianVariety.smooth A
    infer_instance
  have : IsSeparated (A ⊗ A).hom := by
    rw [Over.tensorObj_hom]
    infer_instance
  have : QuasiCompact (A ⊗ A).hom := by
    rw [Over.tensorObj_hom]
    infer_instance
  have : CompactSpace (A ⊗ A).left := QuasiCompact.compactSpace_of_compactSpace (A ⊗ A).hom
  have : AlgebraicGeometry.IsReduced (A ⊗ A).left := isReduced_of_smooth (A ⊗ A).hom
  let α := fun f : A ⊗ A ⟶ A => movedAtlas L hL.hasFibreDegree f
  have hc : ∀ f : A ⊗ A ⟶ A,
      pullbackClass (Prestack.prod.map (𝟙 Q) (pointsDeRhamMap f)) c =
        pullbackClass (Prestack.prod.map (𝟙 Q) (ClassicalPrestack.deRhamMap (α f)))
          (sheafClass T) := fun f => by
    refine (Prestack.pullbackClass_pullbackClass _ _ _).trans
      (congrArg (fun t => pullbackClass t (sheafClass T))
        ((Prestack.prod.map_map _ _ _ _).trans ?_))
    have e : pointsDeRhamMap f ≫
        (ClassicalPrestack.deRhamMap (degreeAtlas L hL.hasFibreDegree) :
          pointsDeRham A ⟶ _) ≫ ClassicalPrestack.deRhamMap (degreePieceι X 0) =
        ClassicalPrestack.deRhamMap (α f) :=
      (congrArg (pointsDeRhamMap f ≫ ·) (ClassicalPrestack.deRhamMap_comp _ _).symm).trans
        (ClassicalPrestack.deRhamMap_comp (schemePrestackMap f) _).symm
    exact congrArg₂ Prestack.prod.map (Category.id_comp _) e
  let B : (schemePrestack (A ⊗ A)).toBasedCategory ⥤ᵇ (picardSquare X).toBasedCategory :=
    ClassicalPrestack.prodLift (α (fst A A)) (α (snd A A))
  have hB : ∀ F : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory,
      pullbackClass (Prestack.prod.map (𝟙 Q) (ClassicalPrestack.deRhamMap B))
          (sheafClass (pullAlong F T)) =
        pullbackClass (Prestack.prod.map (𝟙 Q) (ClassicalPrestack.deRhamMap (B.comp F)))
          (sheafClass T) := fun F => by
    refine (congrArg _ (Prestack.pullbackClass_sheafClass _ _).symm).trans
      ((Prestack.pullbackClass_pullbackClass _ _ _).trans
        (congrArg (fun t => pullbackClass t (sheafClass T))
          ((Prestack.prod.map_map _ _ _ _).trans ?_)))
    exact congrArg₂ Prestack.prod.map (Category.id_comp _)
      (ClassicalPrestack.deRhamMap_comp B F).symm
  have hmul := congrArg
    (pullbackClass (Prestack.prod.map (𝟙 Q) (ClassicalPrestack.deRhamMap B)))
    (Prestack.sheafClass_eq_mul_iff.2
      ((isMultiplicativeBundle_iff (Prestack.isSymmetricMonoidal_qcoh _)).1 hT))
  have hfs := (hB m).symm.trans (hmul.trans ((map_mul _ _ _).trans
    (congrArg₂ (· * ·) (hB (picardSquareFst X)) (hB (picardSquareSnd X)))))
  have e₁ : B.comp (picardSquareFst X) = α (fst A A) :=
    ClassicalPrestack.prodLift_comp_fiberProductFst _ _
  have e₂ : B.comp (picardSquareSnd X) = α (snd A A) :=
    ClassicalPrestack.prodLift_comp_fiberProductSnd _ _
  rw [e₁, e₂] at hfs
  refine (hc μ[A]).trans (Eq.trans ?_
    (hfs.trans (congrArg₂ (· * ·) (hc (fst A A)).symm (hc (snd A A)).symm)))
  refine (pullbackClass_eq_of_classAt_eq (G := B.comp m) (G' := α μ[A]) (fun z _ => ?_)
    (fun z => isTrivialised_degreeAtlas_comp hL.hasFibreDegree hL.trivial_along.some
      ((schemePrestackMap μ[A]).obj z)) _).symm
  rw [classAt_atlas_mul C hL z, classAt_comp, classAt_tensor hm, along_mul,
    ← classAt_comp, ← classAt_comp, e₁, e₂]

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
