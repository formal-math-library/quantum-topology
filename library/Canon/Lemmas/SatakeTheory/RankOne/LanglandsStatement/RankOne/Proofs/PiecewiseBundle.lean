import Canon.Lemmas.ClassicalLanglands.Picard.MapValues
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClopenCoverConnective
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.BidegreePieces
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.SheafClass

/-!
# Multiplicative line bundles from their restrictions to the parts of fixed degree

A line bundle on each `S × (Pic^d)_dR`, such that on pairs of line bundles of degrees `d` and `e`
the pullback along the tensor product of the one in degree `d + e` is the product of the pullbacks
of those in degrees `d` and `e`, gives a multiplicative line bundle on `S × Pic_dR`.

## Main results

* `LanglandsStatement.RankOne.exists_multiplicativeBundle_of_pieces`;
* `LanglandsStatement.RankOne.pullbackClass_of_hasDegree`.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry
  DerivedGeometry SatakeTheory.RankOne.DerivedGeometry InfinityCat ClassicalLanglands MonoidalCategory

namespace SatakeTheory.RankOne.DerivedGeometry

open SatakeTheory.RankOne

/-- The map on de Rham prestacks of a composite is the composite of the maps. -/
theorem ClassicalPrestack.deRhamMap_comp {k : Type u} [CommRing k] {A B C : ClassicalPrestack k}
    (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory) (G : B.toBasedCategory ⥤ᵇ C.toBasedCategory) :
    ClassicalPrestack.deRhamMap (F.comp G) = ClassicalPrestack.deRhamMap F ≫
      ClassicalPrestack.deRhamMap G :=
  rfl

namespace Prestack

open _root_.DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y Y' : Prestack k}

/-- A class of sheaves is that of a line bundle. -/
def IsLineClass (c : SheafClasses Y) : Prop :=
  ∃ M, IsLineBundle Y M ∧ sheafClass M = c

/-- Pullbacks of classes of line bundles are such classes. -/
theorem IsLineClass.pullback {c : SheafClasses Y'} (h : IsLineClass c) (f : Y ⟶ Y') :
    IsLineClass (pullbackClass f c) := by
  obtain ⟨M, hM, rfl⟩ := h
  exact ⟨_, hM.pullback f, (pullbackClass_sheafClass f M).symm⟩

/-- The class of a line bundle has an inverse that is one. -/
theorem IsLineClass.exists_mul_eq_one {c : SheafClasses Y} (h : IsLineClass c) :
    ∃ c', IsLineClass c' ∧ c * c' = 1 := by
  obtain ⟨M, hM, rfl⟩ := h
  obtain ⟨g, hg, hpow⟩ := hM.exists_sheafClass_zpow
  refine ⟨_, hpow (-1), ?_⟩
  rw [← hg, zpow_neg_one, Units.mul_inv]

end Prestack

end SatakeTheory.RankOne.DerivedGeometry

namespace SatakeTheory.RankOne.ClassicalLanglands.HasTensorValues

open SatakeTheory.RankOne
open SatakeTheory.RankOne.LanglandsStatement.RankOne

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}

/-- **A tensor product map adds degrees.** -/
theorem hasDegree_add (hm : HasTensorValues m) {de : ℤ × ℤ} {p : (picardSquare X).obj}
    (h : HasBidegree X de p) : HasDegree (de.1 + de.2) (m.obj p) := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨e⟩ := hm p
  exact (HasFibreDegree.tensorObj C (h.1.pullback _) (h.2.pullback _)
    (((picardSquareFst X).obj p : Pseudofunctor.Grothendieck
      (picardPoints X)).fiber.of.property.pullback _)
    (((picardSquareSnd X).obj p :
      Pseudofunctor.Grothendieck (picardPoints X)).fiber.of.property.pullback _)).of_iso e.symm

end SatakeTheory.RankOne.ClassicalLanglands.HasTensorValues

namespace SatakeTheory.RankOne.LanglandsStatement.RankOne

open SatakeTheory.RankOne
open _root_.DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {S : Prestack k}

omit [IsAlgClosed k] [CharZero k] [IsSmoothProjectiveCurve X.hom] in
/-- The first projection of a product of maps with an identity. -/
theorem prod_map_id_fst {Y Y' : Prestack k} (f : Y ⟶ Y') :
    prod.map (𝟙 S) f ≫ prod.fst S Y' = prod.fst S Y :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    ((Limits.pullback.lift_fst _ _ _).trans (Category.comp_id _)))

omit [IsSmoothProjectiveCurve X.hom] [IsAlgClosed k] in
/-- Classes of sheaves on `S × Pic_dR` restrict to families of one degree as to the part of that
degree. -/
theorem pullbackClass_of_hasDegree (P : SheafClasses (Prestack.prod S (picardPrestack X).deRham))
    {W : ClassicalPrestack k} (G : W.toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory)
    {d : ℤ} (hG : ∀ z, HasDegree d (G.obj z)) :
    pullbackClass (prod.map (𝟙 S) (ClassicalPrestack.deRhamMap G)) P =
      pullbackClass (prod.map (𝟙 S) (ClassicalPrestack.deRhamMap (degreePieceLift G hG)))
        (pullbackClass (prod.map (𝟙 S) (ClassicalPrestack.deRhamMap (degreePieceι X d))) P) := by
  rw [pullbackClass_pullbackClass, prod.map_map, Category.id_comp,
    ← ClassicalPrestack.deRhamMap_comp, degreePieceLift_comp]

/-- Classes of sheaves on `S × Pic_dR` are determined on the parts of fixed degree. -/
theorem sheafClasses_ext {P P' : SheafClasses (Prestack.prod S (picardPrestack X).deRham)}
    (h : ∀ d, pullbackClass (prod.map (𝟙 S) (ClassicalPrestack.deRhamMap (degreePieceι X d))) P =
      pullbackClass (prod.map (𝟙 S) (ClassicalPrestack.deRhamMap (degreePieceι X d))) P') :
    P = P' := by
  obtain ⟨x, rfl⟩ := exists_sheafClass_eq P
  obtain ⟨y, rfl⟩ := exists_sheafClass_eq P'
  simp only [pullbackClass_sheafClass] at h
  exact sheafClass_eq_iff.2
    (nonempty_iso_of_pieceRestriction S X fun d => sheafClass_eq_iff.1 (h d))

/-- A sheaf on `S × Pic_dR` is connective if its restrictions to the parts of fixed degree have
the classes of line bundles. -/
theorem isConnectiveSheaf_of_pieces
    (P : (QCoh (Prestack.prod S (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌)
    (h : ∀ d, IsLineClass (pullbackClass
      (prod.map (𝟙 S) (ClassicalPrestack.deRhamMap (degreePieceι X d))) (sheafClass P))) :
    IsConnectiveSheaf _ P := by
  refine ClassicalPrestack.isConnectiveSheaf_of_forall_pieces S
    (fun d : ℤ => degreePieceι X d) (fun a _ => ?_) P fun d => ?_
  · obtain ⟨n, e, he, hd⟩ := exists_degree_cover a
    exact ⟨n, e, he, fun l b φ _ hl => hd l b φ hl⟩
  · obtain ⟨M, hM, hM'⟩ := h d
    rw [pullbackClass_sheafClass, sheafClass_eq_iff] at hM'
    obtain ⟨i⟩ := hM'
    exact mem_connectiveSheaves_of_iso i.symm hM.1

/-- Classes on the parts of fixed degree come from a class on the Picard stack. -/
theorem exists_sheafClass_pieces
    (c : ∀ d, SheafClasses (Prestack.prod S (degreePiece X d).deRham)) :
    ∃ P, ∀ d, pullbackClass (prod.map (𝟙 S) (ClassicalPrestack.deRhamMap (degreePieceι X d)))
      (sheafClass P) = c d := by
  choose Q hQ using fun d => exists_sheafClass_eq (c d)
  obtain ⟨P, hP⟩ := exists_iso_pieceRestriction S X Q
  exact ⟨P, fun d => (pullbackClass_sheafClass _ _).trans
    ((sheafClass_eq_iff.2 (hP d)).trans (hQ d))⟩

/-- **A multiplicative line bundle from its restrictions to the parts of fixed degree.** -/
theorem exists_multiplicativeBundle_of_pieces
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : HasTensorValues m) {c : ∀ d, SheafClasses (Prestack.prod S (degreePiece X d).deRham)}
    (hc : ∀ d, IsLineClass (c d))
    (hadd : ∀ de : ℤ × ℤ,
      pullbackClass (prod.map (𝟙 S) (ClassicalPrestack.deRhamMap (degreePieceLift
        ((bidegreePieceι X de).comp m) fun z => hm.hasDegree_add z.property))) (c (de.1 + de.2)) =
      pullbackClass (prod.map (𝟙 S) (ClassicalPrestack.deRhamMap (degreePieceLift
          ((bidegreePieceι X de).comp (picardSquareFst X)) fun z => z.property.1))) (c de.1) *
        pullbackClass (prod.map (𝟙 S) (ClassicalPrestack.deRhamMap (degreePieceLift
          ((bidegreePieceι X de).comp (picardSquareSnd X)) fun z => z.property.2))) (c de.2)) :
    ∃ P, IsLineBundle _ P ∧ IsMultiplicativeBundle m P ∧
      ∀ d, pullbackClass (prod.map (𝟙 S) (ClassicalPrestack.deRhamMap (degreePieceι X d)))
        (sheafClass P) = c d := by
  choose c' hc' hcc' using fun d => (hc d).exists_mul_eq_one
  obtain ⟨P, hP⟩ := exists_sheafClass_pieces c
  obtain ⟨P', hP'⟩ := exists_sheafClass_pieces c'
  refine ⟨P, isLineBundle_iff_sheafClass.2
    ⟨isConnectiveSheaf_of_pieces P fun d => (hP d).symm ▸ hc d, P',
      isConnectiveSheaf_of_pieces P' fun d => (hP' d).symm ▸ hc' d,
      sheafClasses_ext fun d => ?_⟩, ?_, hP⟩
  · rw [map_mul, map_one, hP d, hP' d, hcc']
  · refine (isMultiplicativeBundle_iff (isSymmetricMonoidal_qcoh _)).2
      (sheafClass_eq_mul_iff.1 ?_)
    obtain ⟨t, ht⟩ := exists_sheafClass_eq (sheafClass (pullAlong (picardSquareFst X) P) *
      sheafClass (pullAlong (picardSquareSnd X) P))
    refine (sheafClass_eq_iff.2 (nonempty_iso_of_bidegreePiece S fun de => ?_)).trans ht
    refine sheafClass_eq_iff.1 (((pullbackClass_sheafClass _ _).symm.trans ?_).trans
      (pullbackClass_sheafClass _ _))
    rw [ht, map_mul]
    have key : ∀ (F : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory)
        {d : ℤ} (h : ∀ z, HasDegree d (((bidegreePieceι X de).comp F).obj z)),
        pullbackClass (prod.map (𝟙 S) (ClassicalPrestack.deRhamMap (bidegreePieceι X de)))
            (sheafClass (pullAlong F P)) =
          pullbackClass (prod.map (𝟙 S) (ClassicalPrestack.deRhamMap
            (degreePieceLift ((bidegreePieceι X de).comp F) h))) (c d) := fun F {d} h => by
      rw [← pullbackClass_sheafClass, pullbackClass_pullbackClass,
        prod.map_map, Category.id_comp, ← ClassicalPrestack.deRhamMap_comp,
        pullbackClass_of_hasDegree _ _ h, hP]
    rw [key m fun z => hm.hasDegree_add z.property, key (picardSquareFst X) fun z => z.property.1,
      key (picardSquareSnd X) fun z => z.property.2]
    exact hadd de

end SatakeTheory.RankOne.LanglandsStatement.RankOne

end
