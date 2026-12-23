import Canon.ClassicalLanglands.Curve
import Canon.Lemmas.LanglandsSpectral.RK1.Component.Proofs.BasePoint
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.DeformationModel
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.DerivedPointModel
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.PointSlices
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.TopAssembly
import Canon.Lemmas.MainEquivalence.LeviWeights.Proofs.FamilyMaps
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.StandardLine
import Canon.Lemmas.SatakeTheory.Unique.Proofs.RepresentationClass

/-!
# A rank one family with a given class

A class of degree two on the curve over the point is the class of a line bundle on the product of
the curve with a derived point.  This bundle is the pullback of the line bundle of weight one along
a family of local systems of rank one, which is trivial over the closed point.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Proposition
3.10; Gaitsgory and Raskin, *Proof of the geometric Langlands conjecture I*, p. 13.

## Main results

* `SatakeTheory.MainEquivalence.areNaturallyEquivalentOver_familyOfMap`: homotopic maps to local
  systems have homotopic families.
* `SatakeTheory.MainEquivalence.exists_pointFamily`: the family of a class.
-/

universe u

open CategoryTheory MonoidalCategory SSet AlgebraicGeometry InfinityCat DerivedGeometry
  LanglandsSpectral LanglandsSpectral.RankOne DerivedGeometry.Prestack ClassicalLanglands
  LanglandsStatement Simplicial Opposite DerivedGeometry.ComoduleComplex
open SatakeTheory.Tori (universalMap exists_standardLine)

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours RK1.hasShift_hoSheaves

variable {k : Type u} [Field k]

/-- **Homotopic maps have homotopic families.** -/
theorem areNaturallyEquivalentOver_familyOfMap {X : Over (Spec (CommRingCat.of k))}
    {W Z : Prestack k} {f g : W ⟶ localSystems X Z}
    (h : AreNaturallyEquivalentOver (localSystems X Z).proj (Hom.points f) (Hom.points g)) :
    AreNaturallyEquivalentOver Z.proj (Hom.points (familyOfMap f))
      (Hom.points (familyOfMap g)) := by
  have := animatedAlgebras.quasicategory k
  have := (schemeDeRham X).property.innerFibration
  have := Z.property.innerFibration
  refine CatTransfer.areNaturallyEquivalentOver_comp_right (Hom.points (universalMap X Z))
    (Hom.points_proj _) ?_
  refine areNaturallyEquivalentOver_pairs (localSystems X Z).property (schemeDeRham X).property
    ?_ ?_
  · refine (congrArg₂ (AreNaturallyEquivalentOver (localSystems X Z).proj) ?_ ?_).mp
        (CatTransfer.areNaturallyEquivalentOver_comp_left (Hom.points (prod.fst W _)) h) <;>
      exact (Limits.pullback.lift_fst _ _ _).symm
  · refine (congrArg₂ (AreNaturallyEquivalentOver (schemeDeRham X).proj) ?_ ?_).mp
        (CatTransfer.areNaturallyEquivalentOver_rfl
          (Hom.points (prod.snd W (schemeDeRham X) ≫ 𝟙 _))) <;>
      exact (Limits.pullback.lift_snd _ _ _).symm

variable [CharZero k] {X : Over (Spec (CommRingCat.of k))} {Z : Prestack k}
  (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)

omit [CharZero k] in
/-- The family of a constant map is constant. -/
theorem familyOfMap_constantFamilyMap (o : point k ⟶ Z) (O : Prestack k) :
    familyOfMap (constantFamilyMap p o.hom O) = toPoint (prod O (schemeDeRham X)) ≫ o := by
  have h : rigidifiedUnit p o.hom ≫ pathFibreProduct.fst _ o.hom =
      mappingFibration.constantsSection (schemeDeRham X).obj o.hom :=
    (pathFibreProduct.ofPath_fst _ _ _ _ _ _).trans (congrArg _ (Category.id_comp _))
  exact ObjectProperty.hom_ext _ ((familyOfMap_hom _).trans
    ((congrArg mappingFibration.uncurry ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h))).trans
      (uncurry_constantsSection (T := O.obj) (N := (schemeDeRham X).obj) o.hom)))

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {O : Prestack k} (D : DerivedPoint hm O)

/-- The closed point of a derived point has a point over the resolution of the ground field. -/
theorem exists_initial_base : ∃ c : (algebraFibre D.base.obj (CommDGAlgCat.ofAlgebra k k)) _⦋0⦌,
    IsStronglyInitial ((Limits.pullback.fst _ _ : _ ⟶ D.base.obj.left).app _ c) := by
  obtain ⟨s, -⟩ := D.exists_point_base
  have hs : D.base.proj.app _ ((Hom.points s).app _ (resolvedPoint (.ofAlgebra k k))) =
      resolvedPoint (.ofAlgebra k k) :=
    congrArg (fun f => f.app (op ⦋0⦌) (resolvedPoint (.ofAlgebra k k))) (Over.w s.hom)
  obtain ⟨c, hc⟩ := exists_fibre_point (W := D.base.obj) _ hs
  refine ⟨c, IsStronglyInitial.of_trivialFibrations D.rlp_monomorphisms_base_proj ?_⟩
  rw [hc]
  exact hs.symm ▸ RK1.isStronglyInitial_resolvedPoint_ground k

variable {e : point k ⟶ Z}
  {b : O.obj ⟶ pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) e.hom}

/-- A map to the rigidified local systems that is constant at the ground field is constant on the
closed point of a derived point. -/
theorem areNaturallyEquivalentOver_baseIncl
    (hb : ∀ s, SSet.mapπ₀ (overFibreMap b (resolvedPoint (CommDGAlgCat.ofAlgebra k k))) s =
      SSet.π₀.mk (sectionValue (rigidifiedUnit p e.hom) _)) :
    AreNaturallyEquivalentOver Z.proj
      (Hom.points (prod.map D.baseIncl (𝟙 (schemeDeRham X)) ≫ familyOfMap
        (ObjectProperty.homMk (b ≫ pathFibreProduct.fst _ e.hom) : O ⟶ localSystems X Z)))
      (Hom.points (toPoint (prod D.base (schemeDeRham X)) ≫ e)) := by
  have := animatedAlgebras.quasicategory k
  have := (localSystems X Z).property.innerFibration
  rw [← familyOfMap_comp, ← familyOfMap_constantFamilyMap p e D.base]
  refine areNaturallyEquivalentOver_familyOfMap ?_
  change AreNaturallyEquivalentOver _ (D.baseIncl.hom ≫ b ≫ pathFibreProduct.fst _ e.hom).left _
  rw [← Category.assoc]
  refine CatTransfer.areNaturallyEquivalentOver_comp_right (r := (localSystems X Z).obj.hom)
    (pathFibreProduct.fst (mappingFibration.evalSection (pointSection p) Z.obj) e.hom).left
    (Over.w _) ?_
  obtain ⟨c, hc⟩ := exists_initial_base D
  refine areNaturallyEquivalentOver_of_mapπ₀_eq (pathFibreProduct.leftFibrations_hom _ e.hom
    (localSystems X Z).property (leftFibrations_id _) Z.property) hc ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  refine Eq.trans ?_ ((hb (SSet.π₀.mk ((overFibreMap D.baseIncl.hom _).app _ c))).trans
    (congrArg SSet.π₀.mk (overFibreMap_toBase_comp_app (O := D.base.obj)
      (rigidifiedUnit p e.hom) c).symm))
  rw [SSet.mapπ₀_mk]
  exact congrArg SSet.π₀.mk
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pathFibreProduct.overFibreMap_comp_eq _ _) _)
        c)

section Signs

/-- The opposite identification has the opposite pullbacks. -/
theorem compMap_neg {P B₀ A : Type*} [Category* P] [Category* B₀] [Category* A] [Preadditive B₀]
    [Preadditive A] {FA : P ⥤ A} {F₀ : P ⥤ B₀} {T : B₀ ⥤ A} [T.Additive] (c : FA ≅ F₀ ⋙ T) {Λ : P}
    {deg : B₀} (d : F₀.obj Λ ≅ deg) : compMap c (-d) = -compMap c d := by
  simp [compMap]

variable {W Y : Prestack k} {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})}
  {d : colourFromPoint hm D.base L ≅ D.baseTriangle.degree} {v : W ⟶ O} {j : W ⟶ Y}
  {e : unitSheaf Y ⟶ (hoPullback (toPoint Y)).obj L} {c : SheafClasses W}

attribute [local instance] commShiftPullback isTriangulated_pullbackColourMap
  RK1.preadditive_hoSheaves

/-- The bundles of the opposite classes for the opposite identification of degrees. -/
theorem isBundleOfClass_neg (h : D.IsBundleOfClass d v j e c) :
    D.IsBundleOfClass (-d) v j (-e) c := by
  obtain ⟨x, t, hc, hx, ht⟩ := h
  refine ⟨x, t, hc, hx, ht.trans ?_⟩
  have h₁ (e : unitSheaf Y ⟶ (hoPullback (toPoint Y)).obj L) :
      D.productClass (-d) v j e = -D.productClass d v j e := by
    have h₃ : degreeMap hm (-d) (D.toBase v) = -degreeMap hm d (D.toBase v) := compMap_neg _ d
    rw [DerivedPoint.productClass, DerivedPoint.productClass, h₃, Preadditive.comp_neg]
  have h₂ : D.productClass d v j (-e) = -D.productClass d v j e := by
    rw [eq_neg_iff_add_eq_zero, ← D.productClass_add, neg_add_cancel, D.productClass_zero]
  rw [h₁, h₂, neg_neg]

/-- The inverse of the bundle of a class is its bundle for the opposite identification of
degrees. -/
theorem isBundleOfClass_of_mul_eq_one (h : D.IsBundleOfClass d v j e c) {c' : SheafClasses W}
    (hc : c' * c = 1) : D.IsBundleOfClass (-d) v j e c' := by
  obtain ⟨c₁, h₁⟩ := D.exists_isBundleOfClass d v j (-e)
  have h₂ := h.mul h₁
  rw [add_neg_cancel] at h₂
  obtain rfl : c' = c₁ :=
    left_inv_eq_right_inv hc (h₂.unique (DerivedPoint.isBundleOfClass_zero d v j))
  simpa using isBundleOfClass_neg D h₁

end Signs

/-- **A rank one family of local systems with a given class**, over a derived point.  It is trivial
over the closed point. -/
theorem exists_pointFamily [IsAlgClosed k] (hm : IsCoCartesianFamily (moduleFamilyProj k))
    {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {Z : Prestack k} {η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
    (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η) {o : point k ⟶ Z}
    (ho : (Hom.points o).app (op ⦋0⦌) ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (nerveEquiv.symm (CommAlgCat.of k k))) = η.left.app (op ⦋0⦌) (trivialTorsor k _))
    {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})}
    (i : L ≅ (unitSheaf (point k))⟦(2 : ℤ)⟧)
    (e : unitSheaf (schemeDeRham X) ⟶ (hoPullback (toPoint (schemeDeRham X))).obj L) :
    ∃ (O : Prestack k) (D : DerivedPoint hm O)
      (d : colourFromPoint hm D.base L ≅ D.baseTriangle.degree)
      (φ : prod O (schemeDeRham X) ⟶ Z),
      AreNaturallyEquivalentOver Z.proj (Hom.points (prod.map D.baseIncl (𝟙 (schemeDeRham X)) ≫ φ))
        (Hom.points (toPoint _ ≫ o)) ∧
        ∀ l : SheafClasses Z, (∀ M : ComoduleComplex k (AddMonoidAlgebra k ℤ),
          M.IsWeightLine 1 → IsRepresentationClass η M l) →
            D.IsBundleOfClass d (prod.fst O (schemeDeRham X)) (prod.snd O (schemeDeRham X)) e
              (pullbackClass φ l) := by
  obtain ⟨p⟩ := RK1.nonempty_rationalPoint X
  obtain ⟨V, hV, x, o', hx, hxB, -⟩ := exists_deformationModel k
  obtain ⟨D⟩ := nonempty_derivedPoint_pointSelfIntersection hm hV o' hx hxB
  obtain ⟨d⟩ := D.nonempty_colourFromPoint_iso_degree i
  obtain ⟨c, hc⟩ := D.exists_isBundleOfClass d (prod.fst _ (schemeDeRham X)) (prod.snd _ _) e
  obtain ⟨z, hz⟩ := D.exists_point_eq_one (d := d)
  obtain ⟨b, hbk, hb⟩ := LineBundleMaps.exists_classMap_pointSelfIntersection p o.hom ho hη hV hx
    hxB o' c hc.pullback_spec_eq_one (RK1.pullbackClass_section_eq_one i hc _) ⟨z, hz _ _ c hc⟩
  obtain ⟨M, hM, hw⟩ := exists_standardLine hη
  have hl {l : SheafClasses Z} (h : ∀ M : ComoduleComplex k (AddMonoidAlgebra k ℤ),
      M.IsWeightLine 1 → IsRepresentationClass η M l) : l = sheafClass M := by
    obtain ⟨N, hN⟩ := exists_isWeightLine (k := k) (1 : ℤ)
    exact IsRepresentationClass.unique hη (h N hN) (hw N hN)
  have hφ := areNaturallyEquivalentOver_baseIncl p D hbk
  have hM' : pullbackClass (familyOfMap (ObjectProperty.homMk (b ≫ pathFibreProduct.fst _ o.hom) :
      pointSelfIntersection hV o' ⟶ localSystems X Z)) (sheafClass M) =
      pullbackClass (prod.map (ObjectProperty.homMk (b ≫ pathFibreProduct.fst _ o.hom) :
        pointSelfIntersection hV o' ⟶ localSystems X Z) (𝟙 (schemeDeRham X)))
          (sheafClass (universalBundle M)) := by
    rw [universalBundle, ← pullbackClass_sheafClass, pullbackClass_pullbackClass]
    rfl
  obtain h | h := hb M hM
  · exact ⟨_, D, d, _, hφ, fun l h' => (congrArg (D.IsBundleOfClass d _ _ e)
      ((congrArg (pullbackClass _) (hl h')).trans (hM'.trans h))).mpr hc⟩
  · exact ⟨_, D, -d, _, hφ, fun l h' => isBundleOfClass_of_mul_eq_one D hc
      ((congrArg (· * c) ((congrArg (pullbackClass _) (hl h')).trans hM')).trans h)⟩

end SatakeTheory.MainEquivalence
