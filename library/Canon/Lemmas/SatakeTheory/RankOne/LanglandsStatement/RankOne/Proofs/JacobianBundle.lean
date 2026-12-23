import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.JacobianPieces
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.PiecewiseBundle

/-!
# Multiplicative bundles on the Picard stack from bundles on the Jacobian

A line bundle `T` on `S × J_dR` that is multiplicative for the addition of the Jacobian `J` of a
pointed curve gives a multiplicative line bundle on `S × Pic_dR`, on the part of degree `d` the
pullback of `T` along `L ↦ L(-d x)`.  Along an Abel–Jacobi map it is the pullback of `T` along
`y ↦ O(y - x)`.

See more: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, p. 13.

## Main results

* `LanglandsStatement.RankOne.exists_multiplicativeBundle_of_jacobian`.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry
  DerivedGeometry SatakeTheory.RankOne.DerivedGeometry InfinityCat ClassicalLanglands MonoidalCategory
  CartesianMonoidalCategory MonObj
open ClassicalLanglands.Picard (TwoChartCover)
open scoped MonObj

namespace SatakeTheory.RankOne.LanglandsStatement.RankOne

open SatakeTheory.RankOne _root_.LanglandsStatement
open _root_.DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X J : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} {S : Prestack k}

/-- The map on de Rham prestacks of a morphism of schemes, as one of prestacks in sets. -/
abbrev schemePrestackMap {J' : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} (f : J' ⟶ J) :
    (schemePrestack J').toBasedCategory ⥤ᵇ (schemePrestack J).toBasedCategory :=
  ClassicalPrestack.ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map f)

omit [IsAlgClosed k] [CharZero k] in
/-- The point at a point of a morphism followed by one of schemes. -/
theorem pointAt_comp_schemePrestackMap {W : ClassicalPrestack k}
    {J' : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    (H : W.toBasedCategory ⥤ᵇ (schemePrestack J').toBasedCategory) (f : J' ⟶ J) (z : W.obj) :
    pointAt (H.comp (schemePrestackMap f)) z = pointAt H z ≫ f := by
  change (algSpec (CommRingCat.of k)).map (eqToHom (H.w_obj z)).op ≫
      ((show (algSpec (CommRingCat.of k)).obj (op (H.obj z).1) ⟶ J' from (H.obj z).2) ≫ f) = _
  exact (Category.assoc _ _ _).symm

omit [IsAlgClosed k] [CharZero k] in
/-- The points of a morphism to the prestack of a scheme are natural. -/
theorem comp_pointAt {W : ClassicalPrestack k}
    (H : W.toBasedCategory ⥤ᵇ (schemePrestack J).toBasedCategory) {z z' : W.obj} (φ : z ⟶ z') :
    (algSpec (CommRingCat.of k)).map (W.p.map φ).op ≫ pointAt H z = pointAt H z' :=
  ClassicalPrestack.valueAt_naturality (F := (Scheme.schemePoints (CommRingCat.of k)).obj J) H φ

omit [IsAlgClosed k] [CharZero k] in
/-- A natural family of points is a morphism to the prestack of the scheme. -/
theorem exists_pointAt_eq {W : ClassicalPrestack k}
    (f : ∀ z, (algSpec (CommRingCat.of k)).obj (op (W.p.obj z)) ⟶ J)
    (hf : ∀ {z z' : W.obj} (φ : z ⟶ z'),
      (algSpec (CommRingCat.of k)).map (W.p.map φ).op ≫ f z = f z') :
    ∃ H : W.toBasedCategory ⥤ᵇ (schemePrestack J).toBasedCategory, ∀ z, pointAt H z = f z :=
  ⟨ClassicalPrestack.toFunctor (F := (Scheme.schemePoints (CommRingCat.of k)).obj J) f hf,
    fun _ => Functor.map_id_apply ((Scheme.schemePoints (CommRingCat.of k)).obj J) _ _⟩

omit [IsAlgClosed k] in
/-- A multiplicative class turns sums of families of points into products. -/
theorem pullbackClass_of_pointAt_mul [GrpObj J]
    {T : SheafClasses (Prestack.prod S (schemePrestack J).deRham)}
    (hT : pullbackClass (prod.map (𝟙 S) (ClassicalPrestack.deRhamMap (schemePrestackMap μ[J]))) T =
      pullbackClass (prod.map (𝟙 S) (ClassicalPrestack.deRhamMap (schemePrestackMap (fst J J)))) T *
        pullbackClass (prod.map (𝟙 S) (ClassicalPrestack.deRhamMap (schemePrestackMap (snd J J))))
          T)
    {W : ClassicalPrestack k} {a b c : W.toBasedCategory ⥤ᵇ (schemePrestack J).toBasedCategory}
    (h : ∀ z, pointAt c z = pointAt a z * pointAt b z) :
    pullbackClass (prod.map (𝟙 S) (ClassicalPrestack.deRhamMap c)) T =
      pullbackClass (prod.map (𝟙 S) (ClassicalPrestack.deRhamMap a)) T *
        pullbackClass (prod.map (𝟙 S) (ClassicalPrestack.deRhamMap b)) T := by
  obtain ⟨H, hH⟩ := exists_pointAt_eq (fun z => lift (pointAt a z) (pointAt b z))
    fun {z z'} φ => by rw [comp_lift, comp_pointAt, comp_pointAt]
  have key : ∀ (f : J ⊗ J ⟶ J) (g : W.toBasedCategory ⥤ᵇ (schemePrestack J).toBasedCategory),
      (∀ z, lift (pointAt a z) (pointAt b z) ≫ f = pointAt g z) →
      pullbackClass (prod.map (𝟙 S) (ClassicalPrestack.deRhamMap H))
          (pullbackClass (prod.map (𝟙 S) (ClassicalPrestack.deRhamMap (schemePrestackMap f))) T) =
        pullbackClass (prod.map (𝟙 S) (ClassicalPrestack.deRhamMap g)) T := fun f g hg => by
    rw [pullbackClass_pullbackClass, prod.map_map, Category.id_comp,
      ← ClassicalPrestack.deRhamMap_comp]
    rw [show H.comp (schemePrestackMap f) = g from
      ClassicalPrestack.ext_of_valueAt (F := (Scheme.schemePoints (CommRingCat.of k)).obj J)
        fun z => (pointAt_comp_schemePrestackMap H f z).trans ((congrArg (· ≫ f) (hH z)).trans
          (hg z))]
  have h' := congrArg (pullbackClass (prod.map (𝟙 S) (ClassicalPrestack.deRhamMap H))) hT
  rwa [map_mul, key μ[J] c fun z => (h z).symm, key (fst J J) a fun z => lift_fst _ _,
    key (snd J J) b fun z => lift_snd _ _] at h'

variable [IsSmoothProjectiveCurve X.hom]

/-- **A multiplicative bundle on the Picard stack from one on the Jacobian.** -/
theorem exists_multiplicativeBundle_of_jacobian (C : TwoChartCover X.hom)
    {x : 𝟙_ (Over (AlgebraicGeometry.Spec (CommRingCat.of k))) ⟶ X}
    (r : (picardDegreeFunctor x 0).RepresentableBy J)
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : HasTensorValues m) {T : (QCoh (Prestack.prod S (schemeDeRham J)) : SSet.{u + 1}) _⦋0⦌}
    (hT : IsLineBundle _ T)
    (hTm : letI := jacobianGrpObj C x r
      pullbackClass (prod.map (𝟙 S) (ClassicalPrestack.deRhamMap (schemePrestackMap μ[J]) :
          (schemePrestack (J ⊗ J)).deRham ⟶ schemeDeRham J)) (sheafClass T) =
        pullbackClass (prod.map (𝟙 S) (ClassicalPrestack.deRhamMap (schemePrestackMap (fst J J)) :
            (schemePrestack (J ⊗ J)).deRham ⟶ schemeDeRham J)) (sheafClass T) *
          pullbackClass (prod.map (𝟙 S) (ClassicalPrestack.deRhamMap (schemePrestackMap (snd J J)) :
            (schemePrestack (J ⊗ J)).deRham ⟶ schemeDeRham J)) (sheafClass T)) :
    ∃ R, IsLineBundle _ R ∧ IsMultiplicativeBundle m R ∧
      ∀ a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory,
        HasPointValues a →
          pullbackClass (Y := Prestack.prod S (schemeDeRham X)) (prod.map (𝟙 S)
              (ClassicalPrestack.deRhamMap a : schemeDeRham X ⟶ _)) (sheafClass R) =
            pullbackClass (prod.map (𝟙 S) (ClassicalPrestack.deRhamMap (schemePrestackMap
              (Autoduality.curveMap r)) : schemeDeRham X ⟶ schemeDeRham J)) (sheafClass T) := by
  let := jacobianGrpObj C x r
  have hι : ∀ d z, HasDegree d ((degreePieceι X d).obj z) := fun d z => z.fiber.property
  let T' : SheafClasses (Prestack.prod S (schemePrestack J).deRham) := sheafClass T
  let c : ∀ d, SheafClasses (Prestack.prod S (degreePiece X d).deRham) := fun d =>
    pullbackClass (prod.map (𝟙 S) (ClassicalPrestack.deRhamMap
      (jacobianPiece (degreePieceι X d) r (hι d)))) T'
  have key : ∀ {W : ClassicalPrestack k}
      (G : W.toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory) {d : ℤ}
      (hG : ∀ z, HasDegree d (G.obj z)),
      pullbackClass (prod.map (𝟙 S) (ClassicalPrestack.deRhamMap (degreePieceLift G hG))) (c d) =
        pullbackClass (prod.map (𝟙 S) (ClassicalPrestack.deRhamMap (jacobianPiece G r hG))) T' := by
    intro W G d hG
    have h : (degreePieceLift G hG).comp (jacobianPiece (degreePieceι X d) r (hι d)) =
        jacobianPiece G r hG := by
      rw [jacobianPiece_comp (degreePieceι X d) r _ _ fun z => hι d ((degreePieceLift G hG).obj z)]
      congr 1
      exact degreePieceLift_comp G hG
    rw [pullbackClass_pullbackClass, prod.map_map, Category.id_comp,
      ← ClassicalPrestack.deRhamMap_comp, h]
  obtain ⟨R, hR, hRm, hRp⟩ := exists_multiplicativeBundle_of_pieces hm (c := c)
    (fun d => (show IsLineClass T' from ⟨T, hT, rfl⟩).pullback _) fun de => by
      refine (key _ _).trans (Eq.trans ?_ (congrArg₂ (· * ·) (key _ _).symm (key _ _).symm))
      exact pullbackClass_of_pointAt_mul hTm fun z =>
        pointAt_jacobianPiece_tensor r C hm (bidegreePieceι X de) (fun z => z.property.1)
          (fun z => z.property.2) (fun z => hm.hasDegree_add z.property) z
  refine ⟨R, hR, hRm, fun a ha => ?_⟩
  refine (pullbackClass_of_hasDegree _ a ha.hasFibreDegree_one).trans ?_
  rw [hRp]
  refine (key a ha.hasFibreDegree_one).trans ?_
  rw [jacobianPiece_abelJacobi r ha]
  rfl

end SatakeTheory.RankOne.LanglandsStatement.RankOne

end
