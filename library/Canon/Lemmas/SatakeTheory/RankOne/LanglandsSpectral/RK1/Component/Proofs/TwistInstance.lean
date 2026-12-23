import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Component.Proofs.ComponentNonSplit
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.SliceTwist
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.WeightShape
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.TensorMap.DegreeAtlas
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.DegreeWeight
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.JacobianBundle

/-!
# A test map on which the kernel of a degree is not pulled back

For a point `p` of the curve and a degree `d`, the map `y ↦ O(y + (d - 1) p)` from `X_dR` to the
part of degree `d` of the Picard stack carries a Poincaré bundle to the universal bundle times
a bundle from the family of local systems.  So on the slice `O × X_dR` over a point of the model in
degree zero it is the bundle of the deformation times bundles of the two factors, and is not pulled
back from `X_dR` when the class of the deformation is non-zero.

See more: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, p. 13.

## Main results

* `LanglandsSpectral.RK1.exists_testMap`: the map and the class along it.
* `LanglandsSpectral.RK1.exists_twist_ne`: the class along it is nowhere pulled back;
  `LanglandsSpectral.RK1.twist_ne_pointProduct`: the same on the product over the point.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry InfinityCat InfinityFoundations LanglandsStatement
  SatakeTheory.RankOne.LanglandsStatement
open SatakeTheory.RankOne.DerivedGeometry.Prestack (sheafClass pullbackClass SheafClasses toPoint_ext)
open ClassicalLanglands SatakeTheory.RankOne.ClassicalLanglands
  SatakeTheory.RankOne.LanglandsStatement.RankOne LanglandsSpectral.RankOne
  SatakeTheory.RankOne.LanglandsSpectral.RankOne
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

open SatakeTheory.RankOne

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours preadditive_hoSheaves

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))}

omit [IsAlgClosed k] [CharZero k] in
/-- The de Rham prestack of the point has one map into it. -/
theorem schemeDeRham_point_hom_ext {W : Prestack k}
    (f g : W ⟶ schemeDeRham (Over.mk (𝟙 (Spec (CommRingCat.of k))))) : f = g := by
  have := LanglandsSpectral.isIso_proj_schemeDeRham_point k
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  exact (cancel_mono (schemeDeRham (Over.mk (𝟙 (Spec (CommRingCat.of k))))).proj).1
    ((Prestack.Hom.points_proj f).trans (Prestack.Hom.points_proj g).symm)

variable [IsSmoothProjectiveCurve X.hom]
  {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}

omit [CharZero k] in
/-- A multiple of a point is the value of a map of `Spec k` of that degree. -/
theorem exists_constantDegree (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (n : ℤ) :
    ∃ F : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
      (picardPrestack X).toBasedCategory, ∀ z, HasDegree n (F.obj z) := by
  obtain ⟨L, hL, -, hd⟩ := (Autoduality.isDegreeClass_graphIdealClass p).zpow (-n)
  rw [neg_mul_neg, mul_one] at hd
  exact ⟨familyAtlas ⟨L, hL⟩, fun z => hasDegree_familyAtlas hd z⟩

/-- **The test map**: it carries a Poincaré bundle on a family of local systems to the universal
bundle times a line bundle of the family. -/
theorem exists_testMap (ha : HasPointValues a) (hm : HasTensorValues m)
    (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (d : ℤ) :
    ∃ t : schemeDeRham X ⟶ (degreePiece X d).deRham,
      ∀ {Z : Prestack k} {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
        {P : (Prestack.QCoh (Prestack.prod (LanglandsStatement.localSystems X Z)
           (picardPrestack X).deRham) :
          SSet.{u + 1}) _⦋0⦌}, HasPoincareLaws L a m P →
      ∀ {S : Prestack k} (h : S ⟶ LanglandsStatement.localSystems X Z), ∃ v, IsUnit v ∧
        pullbackClass (Prestack.prod.map h
            (t ≫ ClassicalPrestack.deRhamMap (degreePieceι X d))) (sheafClass P) =
          pullbackClass (Prestack.prod.map h (𝟙 (schemeDeRham X)))
              (sheafClass (universalBundle L)) *
            pullbackClass (Prestack.prod.fst S (schemeDeRham X)) v := by
  obtain ⟨F, hF⟩ := exists_constantDegree p (d - 1)
  let Ω : (schemePrestack X).toBasedCategory ⥤ᵇ
      (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory :=
    schemePrestackMap (Over.homMk X.hom (Category.comp_id _))
  let H := ClassicalPrestack.prodLift a (Ω.comp F)
  let G := H.comp m
  have hG : ∀ z, HasDegree d (G.obj z) := fun z => by
    have := HasTensorValues.hasDegree_add hm (de := ((1 : ℤ), d - 1)) (p := H.obj z)
      ⟨ha.hasFibreDegree_one z, hF (Ω.obj z)⟩
    rwa [add_sub_cancel] at this
  refine ⟨ClassicalPrestack.deRhamMap (degreePieceLift G hG), fun {Z L P} hP {S} h => ?_⟩
  let α : schemeDeRham X ⟶ (picardPrestack X).deRham := ClassicalPrestack.deRhamMap a
  let q : Prestack.point k ⟶ (picardPrestack X).deRham :=
    BasePoint.baseSection k ≫ ClassicalPrestack.deRhamMap F
  refine ⟨pullbackClass (Prestack.prod.lift h (Prestack.toPoint S ≫ q)) (sheafClass P),
    (isUnit_sheafClass hP.1).map _, ?_⟩
  let W := Prestack.prod S (schemeDeRham X)
  let h' : W ⟶ LanglandsStatement.localSystems X Z := Prestack.prod.fst S (schemeDeRham X) ≫ h
  let x : W ⟶ schemeDeRham X := Prestack.prod.snd S (schemeDeRham X)
  have hmul := hP.toSkeleton_familyValue_mul (Prestack.isSymmetricMonoidal_qcoh W) h'
    (x ≫ ClassicalPrestack.deRhamMap H)
  have hc : ∀ y : W ⟶ (picardPrestack X).deRham,
      familyClass (Prestack.isSymmetricMonoidal_qcoh W) h' P y =
        pullbackClass (Prestack.prod.lift h' y) (sheafClass P) :=
    fun y => (Prestack.pullbackClass_sheafClass _ _).symm
  have hcomp : ∀ G' : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory,
      familyClass (Prestack.isSymmetricMonoidal_qcoh W) h' P
          ((x ≫ ClassicalPrestack.deRhamMap H) ≫ ClassicalPrestack.deRhamMap G') =
        pullbackClass (Prestack.prod.lift h'
          (x ≫ (ClassicalPrestack.deRhamMap (H.comp G') : schemeDeRham X ⟶ _))) (sheafClass P) :=
    fun G' => (hc _).trans (congrArg
      (fun g => pullbackClass (Prestack.prod.lift h' g) (sheafClass P))
      ((Category.assoc _ _ _).trans
        (congrArg (x ≫ ·) (ClassicalPrestack.deRhamMap_comp H G').symm)))
  have hmul' := (hcomp m).symm.trans (hmul.trans
    (congrArg₂ (· * ·) (hcomp (picardSquareFst X)) (hcomp (picardSquareSnd X))))
  rw [show H.comp (picardSquareFst X) = a from ClassicalPrestack.prodLift_comp_fiberProductFst _ _,
    show H.comp (picardSquareSnd X) = Ω.comp F from
      ClassicalPrestack.prodLift_comp_fiberProductSnd _ _] at hmul'
  have hU : pullbackClass (Prestack.prod.map (𝟙 (LanglandsStatement.localSystems X Z)) α)
    (sheafClass P) =
      sheafClass (universalBundle L) :=
    (Prestack.pullbackClass_sheafClass _ _).trans (Prestack.sheafClass_eq_iff.2 hP.2.1)
  refine (congrArg (fun g => pullbackClass (Prestack.prod.map h g) (sheafClass P))
    (((ClassicalPrestack.deRhamMap_comp (degreePieceLift G hG) (degreePieceι X d)).symm.trans
      (congrArg ClassicalPrestack.deRhamMap (degreePieceLift_comp G hG))) :
        _ = (ClassicalPrestack.deRhamMap G : schemeDeRham X ⟶ _))).trans ?_
  rw [← hU,
    Prestack.pullbackClass_pullbackClass, Prestack.prod.map_map, Category.comp_id,
    Category.id_comp, Prestack.pullbackClass_pullbackClass,
    show Prestack.prod.fst S (schemeDeRham X) ≫ Prestack.prod.lift h (Prestack.toPoint S ≫ q) =
      Prestack.prod.lift h' (x ≫ ClassicalPrestack.deRhamMap (Ω.comp F)) by
      refine Prestack.prod.hom_ext ?_ ?_
      · rw [Category.assoc, Prestack.prod.lift_fst, Prestack.prod.lift_fst]
      · rw [Category.assoc, Prestack.prod.lift_snd, Prestack.prod.lift_snd]
        refine Eq.trans ?_ ((Category.assoc _ _ _).trans
          (congrArg (x ≫ ·) (ClassicalPrestack.deRhamMap_comp Ω F).symm))
        refine Eq.trans ?_ (congrArg (· ≫ ClassicalPrestack.deRhamMap F)
          (schemeDeRham_point_hom_ext ((Prestack.prod.fst S (schemeDeRham X) ≫ Prestack.toPoint S) ≫
            BasePoint.baseSection k) _))
        exact ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm]
  exact hmul'

variable {Z J O : Prestack k} {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}

/-- **The slice identity and the twist**: along the test map, over every point of `J`, a Poincaré
bundle is not pulled back from `X_dR` when the bundle of the map of `O` is that of a non-zero
class. -/
theorem exists_twist_ne [Quasicategory (DGAlgebra k)] (ha : HasPointValues a)
    (hm : HasTensorValues m) (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (d : ℤ) :
    ∃ t : schemeDeRham X ⟶ (degreePiece X d).deRham,
      ∀ (uJ : J ⟶ LanglandsStatement.localSystems X Z) (uO : O ⟶
        LanglandsStatement.localSystems X Z)
        (Ψ : Prestack.prod (Prestack.prod J O) Z ⟶ LanglandsStatement.localSystems X Z),
        pullbackClass (Prestack.prod.map Ψ (𝟙 (schemeDeRham X))) (sheafClass (universalBundle L)) =
          pullbackClass (Prestack.prod.map (Prestack.prod.fst (Prestack.prod J O) Z ≫
              Prestack.prod.fst J O ≫ uJ) (𝟙 (schemeDeRham X))) (sheafClass (universalBundle L)) *
            pullbackClass (Prestack.prod.map (Prestack.prod.fst (Prestack.prod J O) Z ≫
              Prestack.prod.snd J O ≫ uO) (𝟙 (schemeDeRham X))) (sheafClass (universalBundle L)) *
            pullbackClass (Prestack.prod.fst (Prestack.prod (Prestack.prod J O) Z)
              (schemeDeRham X) ≫ Prestack.prod.snd (Prestack.prod J O) Z) (sheafClass L) →
      Prestack.IsLineBundle Z L →
      ∀ {P : (Prestack.QCoh (Prestack.prod (LanglandsStatement.localSystems X Z)
           (picardPrestack X).deRham) :
          SSet.{u + 1}) _⦋0⦌}, HasPoincareLaws L a m P →
      ∀ {hq : IsCoCartesianFamily (moduleFamilyProj k)} {D : DerivedPoint hq O}
        {M : hoFunctor.obj (Prestack.QCoh (Prestack.point k) : SSet.{u + 1})}
        {δ : colourFromPoint hq D.base M ≅ D.baseTriangle.degree}
        (_ : letI := RK1.hasShift_hoSheaves (Prestack.point k);
          M ≅ (unitSheaf (Prestack.point k))⟦(2 : ℤ)⟧)
        {c : unitSheaf (schemeDeRham X) ⟶
          (hoPullback (Prestack.toPoint (schemeDeRham X))).obj M}, c ≠ 0 →
        D.IsBundleOfClass δ (Prestack.prod.fst O (schemeDeRham X))
          (Prestack.prod.snd O (schemeDeRham X)) c
          (pullbackClass (Prestack.prod.map uO (𝟙 (schemeDeRham X)))
            (sheafClass (universalBundle L))) →
      ∀ (π : Prestack.point k ⟶ Z) (σ : Prestack.point k ⟶ J) (w : SheafClasses (schemeDeRham X)),
        pullbackClass (Prestack.prod.map (Prestack.prod.lift (Prestack.toPoint O ≫ σ) (𝟙 O)) t)
            (pullbackClass (Prestack.prod.map
              (Prestack.prod.lift (𝟙 (Prestack.prod J O))
                (Prestack.toPoint (Prestack.prod J O) ≫ π) ≫ Ψ)
              (ClassicalPrestack.deRhamMap (degreePieceι X d))) (sheafClass P)) ≠
          pullbackClass (Prestack.prod.snd O (schemeDeRham X)) w := by
  obtain ⟨t, ht⟩ := exists_testMap ha hm p d
  refine ⟨t, fun uJ uO Ψ hU hL {P} hP {hq D M δ} i {c} hc hcB π σ w => ?_⟩
  let j : O ⟶ Prestack.prod J O := Prestack.prod.lift (Prestack.toPoint O ≫ σ) (𝟙 O)
  let s : O ⟶ Prestack.prod (Prestack.prod J O) Z := Prestack.prod.lift j (Prestack.toPoint O ≫ π)
  have hs : j ≫ Prestack.prod.lift (𝟙 (Prestack.prod J O))
      (Prestack.toPoint (Prestack.prod J O) ≫ π) = s := by
    refine Prestack.prod.hom_ext ?_ ?_
    · rw [Category.assoc, Prestack.prod.lift_fst, Category.comp_id, Prestack.prod.lift_fst]
    · rw [Category.assoc, Prestack.prod.lift_snd, Prestack.prod.lift_snd, ← Category.assoc,
        toPoint_ext (j ≫ Prestack.toPoint _) (Prestack.toPoint O)]
  obtain ⟨v, hv, hv'⟩ := ht hP (s ≫ Ψ)
  let U := sheafClass (universalBundle (X := X) L)
  let u := pullbackClass (Prestack.prod.lift (Prestack.toPoint (schemeDeRham X) ≫ σ ≫ uJ)
    (𝟙 (schemeDeRham X))) U
  have hu : IsUnit u := (isUnit_sheafClass (hL.pullback _)).map _
  let y : Prestack.point k ⟶ schemeDeRham X :=
    BasePoint.baseSection k ≫ ClassicalPrestack.deRhamMap (schemePrestackMap p)
  have hsU : pullbackClass (Prestack.prod.map (s ≫ Ψ) (𝟙 (schemeDeRham X))) U =
      pullbackClass (Prestack.prod.map uO (𝟙 (schemeDeRham X))) U *
        pullbackClass (Prestack.prod.snd O (schemeDeRham X)) u := by
    have hm' : ∀ {Y Y' : Prestack k} (g : O ⟶ Y) (f : Y ⟶ Y'),
        Prestack.prod.map g (𝟙 (schemeDeRham X)) ≫ Prestack.prod.map f (𝟙 (schemeDeRham X)) =
          Prestack.prod.map (g ≫ f) (𝟙 (schemeDeRham X)) := fun g f => by
      rw [Prestack.prod.map_map, Category.id_comp]
    have e := congrArg (pullbackClass (Prestack.prod.map s (𝟙 (schemeDeRham X)))) hU
    rw [map_mul, map_mul, Prestack.pullbackClass_pullbackClass,
      Prestack.pullbackClass_pullbackClass, Prestack.pullbackClass_pullbackClass,
      Prestack.pullbackClass_pullbackClass, hm', hm', hm'] at e
    refine e.trans ?_
    have h₁ : s ≫ Prestack.prod.fst (Prestack.prod J O) Z ≫ Prestack.prod.fst J O ≫ uJ =
        Prestack.toPoint O ≫ σ ≫ uJ := by
      rw [← Category.assoc, Prestack.prod.lift_fst, ← Category.assoc, Prestack.prod.lift_fst,
        Category.assoc]
    have h₂ : s ≫ Prestack.prod.fst (Prestack.prod J O) Z ≫ Prestack.prod.snd J O ≫ uO = uO := by
      rw [← Category.assoc, Prestack.prod.lift_fst, ← Category.assoc, Prestack.prod.lift_snd,
        Category.id_comp]
    have h₃ : Prestack.prod.map s (𝟙 (schemeDeRham X)) ≫
        Prestack.prod.fst (Prestack.prod (Prestack.prod J O) Z) (schemeDeRham X) ≫
          Prestack.prod.snd (Prestack.prod J O) Z =
        (Prestack.prod.fst O (schemeDeRham X) ≫ Prestack.toPoint O) ≫ π := by
      rw [← Category.assoc, Prestack.prod.map_fst, Category.assoc, Prestack.prod.lift_snd,
        Category.assoc]
    rw [h₁, h₂, h₃, ← Prestack.pullbackClass_pullbackClass _ π, pullbackClass_point_eq_one hL,
      map_one, mul_one, mul_comm, Prestack.pullbackClass_pullbackClass]
    congr 1
    refine congrArg (fun g => pullbackClass g U) (Prestack.prod.hom_ext ?_ ?_)
    · rw [Prestack.prod.map_fst, Category.assoc, Prestack.prod.lift_fst]
      simp only [← Category.assoc]
      exact congrArg (fun z => (z ≫ σ) ≫ uJ) (toPoint_ext _ _)
    · rw [Prestack.prod.map_snd, Category.assoc, Prestack.prod.lift_snd]
  rw [Prestack.pullbackClass_pullbackClass, Prestack.prod.map_map, ← Category.assoc, hs, hv', hsU,
    mul_right_comm]
  exact hcB.twist_ne i hc y hv hu w

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The condition on the slices of the product over the point, from that on the product. -/
theorem twist_ne_pointProduct {A E : Prestack k} {t : A ⟶ E} 
    {ψ : Prestack.prod J O ⟶ Prestack.pointProduct J O} [IsIso ψ]
    (h₁ : ψ ≫ Prestack.strictPullback.fst (Prestack.toPoint J) (Prestack.toPoint O) O.2 =
      Prestack.prod.fst J O)
    (h₂ : ψ ≫ Prestack.strictPullback.snd (Prestack.toPoint J) (Prestack.toPoint O) O.2 =
      Prestack.prod.snd J O)
    {K : SheafClasses (Prestack.prod (Prestack.pointProduct J O) E)}
    {K₀ : SheafClasses (Prestack.prod (Prestack.prod J O) E)}
    (hK : pullbackClass (Prestack.prod.map ψ (𝟙 E)) K = K₀)
    (h : ∀ (σ : Prestack.point k ⟶ J) w, pullbackClass (Prestack.prod.map
      (Prestack.prod.lift (Prestack.toPoint O ≫ σ) (𝟙 O)) t) K₀ ≠
        pullbackClass (Prestack.prod.snd O A) w)
    (σ : Prestack.point k ⟶ J) (j : O ⟶ Prestack.pointProduct J O)
    (hj₁ : j ≫ Prestack.strictPullback.fst (Prestack.toPoint J) (Prestack.toPoint O) O.2 =
      Prestack.toPoint O ≫ σ)
    (hj₂ : j ≫ Prestack.strictPullback.snd (Prestack.toPoint J) (Prestack.toPoint O) O.2 = 𝟙 O)
    (w : SheafClasses A) :
    pullbackClass (Prestack.prod.map j t) K ≠ pullbackClass (Prestack.prod.snd O A) w := by
  have hj : Prestack.prod.lift (Prestack.toPoint O ≫ σ) (𝟙 O) ≫ ψ = j := by
    rw [← IsIso.eq_comp_inv]
    refine Prestack.prod.hom_ext ?_ ?_
    · rw [Prestack.prod.lift_fst, Category.assoc, ← hj₁, ← h₁, IsIso.inv_hom_id_assoc]
    · rw [Prestack.prod.lift_snd, Category.assoc, ← hj₂, ← h₂, IsIso.inv_hom_id_assoc]
  rw [← hj, show Prestack.prod.map (Prestack.prod.lift (Prestack.toPoint O ≫ σ) (𝟙 O) ≫ ψ) t =
    Prestack.prod.map (Prestack.prod.lift (Prestack.toPoint O ≫ σ) (𝟙 O)) t ≫
      Prestack.prod.map ψ (𝟙 E) by rw [Prestack.prod.map_map, Category.comp_id],
    ← Prestack.pullbackClass_pullbackClass, hK]
  exact h σ w

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
