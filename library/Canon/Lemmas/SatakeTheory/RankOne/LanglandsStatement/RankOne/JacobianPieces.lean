import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ToFunctor
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.BidegreePieces
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.DegreeClassPoint

/-!
# Families of line bundles of one degree mapped to the Jacobian

For a pointed curve `(X, x)` a morphism to the Picard stack whose values have degree `d` gives a
morphism to the Jacobian, `L ↦ L(-d x)`.  A tensor product map becomes the addition of the Jacobian
and an Abel–Jacobi map becomes `y ↦ O(y - x)`.

See more: Milne, Jacobian Varieties, §1–2.

## Main definitions and results

* `LanglandsStatement.RankOne.jacobianPiece`, `jacobianPiece_comp`;
* `LanglandsStatement.RankOne.pointAt_jacobianPiece_tensor`;
* `LanglandsStatement.RankOne.jacobianPiece_abelJacobi`.
-/

universe u

open CategoryTheory AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry Opposite DerivedGeometry
  ClassicalLanglands MonoidalCategory CartesianMonoidalCategory MonObj
  SatakeTheory.RankOne.AlgebraicGeometry.Autoduality
open AlgebraicGeometry.Scheme.LineClass (along along_along along_mul)
open ClassicalLanglands.Picard (TwoChartCover)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsStatement.RankOne

open SatakeTheory.RankOne

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  {W V : ClassicalPrestack k}
  (G : W.toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory)

/-- The class of the line bundle of a point of the Picard stack. -/
def pointClass (b : (picardPrestack X).obj) :
    (X ⊗ (algSpec (CommRingCat.of k)).obj (op ((picardPrestack X).p.obj b))).left.LineClass :=
  Scheme.LineClass.mk (bundleAt b)
    (b : Pseudofunctor.Grothendieck (picardPoints X)).fiber.of.property

/-- The class of the line bundle of a family at a point, on the spectrum of its algebra. -/
def classAt (z : W.obj) :
    (X ⊗ (algSpec (CommRingCat.of k)).obj (op (W.p.obj z))).left.LineClass :=
  along (X ◁ (algSpec (CommRingCat.of k)).map (eqToHom (G.w_obj z)).op) (pointClass (G.obj z))

omit [IsAlgClosed k] in
/-- Pullbacks of classes along maps of algebras compose. -/
theorem along_algSpec_along {A B C : CommAlgCat.{u} k} (f : A ⟶ B) (g : B ⟶ C)
    (c : (X ⊗ (algSpec (CommRingCat.of k)).obj (op A)).left.LineClass) :
    along (X ◁ (algSpec (CommRingCat.of k)).map g.op)
        (along (X ◁ (algSpec (CommRingCat.of k)).map f.op) c) =
      along (X ◁ (algSpec (CommRingCat.of k)).map (f ≫ g).op) c := by
  rw [along_along, ← MonoidalCategory.whiskerLeft_comp, ← Functor.map_comp, ← op_comp]

omit [IsAlgClosed k] in
/-- Pullbacks of classes along the sides of a commutative square agree. -/
theorem along_algSpec_square {A A' B B' : CommAlgCat.{u} k} {p : A ⟶ A'} {g : A' ⟶ B'}
    {g' : A ⟶ B} {q : B ⟶ B'} (h : p ≫ g = g' ≫ q)
    (c : (X ⊗ (algSpec (CommRingCat.of k)).obj (op A)).left.LineClass) :
    along (X ◁ (algSpec (CommRingCat.of k)).map g.op)
        (along (X ◁ (algSpec (CommRingCat.of k)).map p.op) c) =
      along (X ◁ (algSpec (CommRingCat.of k)).map q.op)
        (along (X ◁ (algSpec (CommRingCat.of k)).map g'.op) c) := by
  rw [along_algSpec_along, along_algSpec_along, h]

omit [IsAlgClosed k] in
/-- Classes are natural in the points of the Picard stack. -/
theorem pointClass_naturality {a b : (picardPrestack X).obj} (φ : a ⟶ b) :
    along (X ◁ (algSpec (CommRingCat.of k)).map ((picardPrestack X).p.map φ).op) (pointClass a) =
      pointClass b :=
  Scheme.LineClass.mk_eq_mk_iff.2 ⟨(ObjectProperty.ι _).mapIso
    (φ : Pseudofunctor.Grothendieck.Hom (F := picardPoints X) _ _).fiber.iso⟩

omit [IsAlgClosed k] in
/-- Classes of a family are natural in its points. -/
theorem classAt_naturality {z z' : W.obj} (φ : z ⟶ z') :
    along (X ◁ (algSpec (CommRingCat.of k)).map (W.p.map φ).op) (classAt G z) = classAt G z' := by
  have key : ∀ {A B A' B' : CommAlgCat.{u} k} (g : A' ⟶ B') (g' : A ⟶ B) (p : A = A')
      (q : B' = B) (q' : B = B'), g' = eqToHom p ≫ g ≫ eqToHom q →
        eqToHom p ≫ g = g' ≫ eqToHom q' := by
    rintro A B _ _ g g' rfl q rfl h
    simpa using h.symm
  have hh := key (W.p.map φ) ((picardPrestack X).p.map (G.map φ)) (G.w_obj z) (G.w_obj z').symm
    (G.w_obj z') (Functor.congr_hom G.w φ)
  have e₁ := along_algSpec_square (X := X) hh (pointClass (G.obj z))
  rw [pointClass_naturality (G.map φ)] at e₁
  exact e₁

omit [IsAlgClosed k] in
/-- Classes of a pulled back family are those of the family, transported. -/
theorem classAt_comp (F : V.toBasedCategory ⥤ᵇ W.toBasedCategory) (z : V.obj) :
    classAt (F.comp G) z = along (X ◁ (algSpec (CommRingCat.of k)).map
      (eqToHom (F.w_obj z)).op) (classAt G (F.obj z)) := by
  have e := along_algSpec_along (X := X) (eqToHom (G.w_obj (F.obj z))) (eqToHom (F.w_obj z))
    (pointClass (G.obj (F.obj z)))
  rw [eqToHom_trans] at e
  exact e.symm

omit [IsAlgClosed k] in
/-- The class of a family of degree `d` has degree `d`. -/
theorem isDegreeClass_classAt {d : ℤ} {z : W.obj} (h : HasDegree d (G.obj z)) :
    IsDegreeClass (classAt G z) d :=
  (show IsDegreeClass (pointClass (G.obj z)) d from ⟨_, _, rfl, h⟩).along _

omit [IsAlgClosed k] in
/-- The class of the value of a tensor product map is the product of the classes. -/
theorem classAt_tensor {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : HasTensorValues m) (P : (picardSquare X).obj) :
    classAt m P = classAt (picardSquareFst X) P * classAt (picardSquareSnd X) P := by
  obtain ⟨e⟩ := hm P
  have h₁ := ((picardSquareFst X).obj P :
    Pseudofunctor.Grothendieck (picardPoints X)).fiber.of.property
  have h₂ := ((picardSquareSnd X).obj P :
    Pseudofunctor.Grothendieck (picardPoints X)).fiber.of.property
  have key : pointClass (m.obj P) =
      along (X ◁ (algSpec (CommRingCat.of k)).map (eqToHom
        (((picardSquareFst X).w_obj P).trans (m.w_obj P).symm)).op)
          (pointClass ((picardSquareFst X).obj P)) *
      along (X ◁ (algSpec (CommRingCat.of k)).map (eqToHom
        (((picardSquareSnd X).w_obj P).trans (m.w_obj P).symm)).op)
          (pointClass ((picardSquareSnd X).obj P)) :=
    (Scheme.LineClass.mk_eq_mk_iff (hM := (h₁.pullback _).tensorObj (h₂.pullback _))).2 ⟨e⟩
  have e₁ := along_algSpec_along (X := X)
    (eqToHom (((picardSquareFst X).w_obj P).trans (m.w_obj P).symm)) (eqToHom (m.w_obj P))
    (pointClass ((picardSquareFst X).obj P))
  have e₂ := along_algSpec_along (X := X)
    (eqToHom (((picardSquareSnd X).w_obj P).trans (m.w_obj P).symm)) (eqToHom (m.w_obj P))
    (pointClass ((picardSquareSnd X).obj P))
  rw [eqToHom_trans] at e₁ e₂
  rw [classAt, classAt, classAt, key, along_mul, e₁, e₂]

/-- The point of `J` of a morphism to its prestack, at a point of the source. -/
abbrev pointAt {J : Over (Spec (CommRingCat.of k))}
    (H : W.toBasedCategory ⥤ᵇ (schemePrestack J).toBasedCategory) (z : W.obj) :
    (algSpec (CommRingCat.of k)).obj (op (W.p.obj z)) ⟶ J :=
  ClassicalPrestack.valueAt (F := (Scheme.schemePoints (CommRingCat.of k)).obj J) H z

omit [IsAlgClosed k] in
/-- The point at a point of a composite. -/
theorem pointAt_comp {J : Over (Spec (CommRingCat.of k))}
    (F : V.toBasedCategory ⥤ᵇ W.toBasedCategory)
    (H : W.toBasedCategory ⥤ᵇ (schemePrestack J).toBasedCategory) (z : V.obj) :
    pointAt (F.comp H) z =
      (algSpec (CommRingCat.of k)).map (eqToHom (F.w_obj z)).op ≫ pointAt H (F.obj z) :=
  ClassicalPrestack.valueAt_comp (F := (Scheme.schemePoints (CommRingCat.of k)).obj J) F H z

variable [IsSmoothProjectiveCurve X.hom] {x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X}
  {J : Over (Spec (CommRingCat.of k))} (r : (picardDegreeFunctor x 0).RepresentableBy J)
  {d : ℤ} (hG : ∀ z, HasDegree d (G.obj z))

/-- A family of degree `d` mapped to the Jacobian. -/
def jacobianPiece : W.toBasedCategory ⥤ᵇ (schemePrestack J).toBasedCategory :=
  ClassicalPrestack.toFunctor (F := (Scheme.schemePoints (CommRingCat.of k)).obj J)
    (fun z => degreePoint r (classAt G z) (isDegreeClass_classAt G (hG z))) fun {z z'} φ => by
      refine (comp_degreePoint r ((algSpec (CommRingCat.of k)).map (W.p.map φ).op)
        (classAt G z) (isDegreeClass_classAt G (hG z))).trans ?_
      congr 1
      exact classAt_naturality G φ

theorem pointAt_jacobianPiece (z : W.obj) :
    pointAt (jacobianPiece G r hG) z =
      degreePoint r (classAt G z) (isDegreeClass_classAt G (hG z)) :=
  Functor.map_id_apply ((Scheme.schemePoints (CommRingCat.of k)).obj J) _ _

/-- The map to the Jacobian commutes with pullback of families. -/
theorem jacobianPiece_comp (F : V.toBasedCategory ⥤ᵇ W.toBasedCategory)
    (hFG : ∀ z, HasDegree d ((F.comp G).obj z)) :
    F.comp (jacobianPiece G r hG) = jacobianPiece (F.comp G) r hFG := by
  refine ClassicalPrestack.ext_of_valueAt
    (F := (Scheme.schemePoints (CommRingCat.of k)).obj J) fun z => ?_
  refine (pointAt_comp F _ z).trans (Eq.trans ?_ (pointAt_jacobianPiece _ r hFG z).symm)
  rw [pointAt_jacobianPiece, comp_degreePoint]
  congr 1
  exact (classAt_comp G F z).symm

/-- **A tensor product map becomes addition.** -/
theorem pointAt_jacobianPiece_tensor (C : TwoChartCover X.hom)
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : HasTensorValues m) (F : W.toBasedCategory ⥤ᵇ (picardSquare X).toBasedCategory) {d e : ℤ}
    (hd : ∀ z, HasDegree d ((F.comp (picardSquareFst X)).obj z))
    (he : ∀ z, HasDegree e ((F.comp (picardSquareSnd X)).obj z))
    (hde : ∀ z, HasDegree (d + e) ((F.comp m).obj z)) (z : W.obj) :
    letI := jacobianGrpObj C x r
    pointAt (jacobianPiece (F.comp m) r hde) z =
      pointAt (jacobianPiece (F.comp (picardSquareFst X)) r hd) z *
        pointAt (jacobianPiece (F.comp (picardSquareSnd X)) r he) z := by
  let := jacobianGrpObj C x r
  rw [pointAt_jacobianPiece, pointAt_jacobianPiece, pointAt_jacobianPiece]
  refine Eq.trans ?_ (degreePoint_mul r C _ _)
  congr 1
  rw [classAt_comp, classAt_comp, classAt_comp, classAt_tensor hm]
  exact along_mul _ _ _

/-- **An Abel–Jacobi map becomes `y ↦ O(y - x)`.** -/
theorem jacobianPiece_abelJacobi
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (ha : HasPointValues a) :
    jacobianPiece a r ha.hasFibreDegree_one =
      ClassicalPrestack.ofFunctorMap
        ((Scheme.schemePoints (CommRingCat.of k)).map (curveMap r)) := by
  refine ClassicalPrestack.ext_of_valueAt
    (F := (Scheme.schemePoints (CommRingCat.of k)).obj J) fun p => ?_
  let y : (algSpec (CommRingCat.of k)).obj (op ((schemePrestack X).p.obj p)) ⟶ X :=
    (p : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements).2
  have h : pointClass (a.obj p) * graphIdealClass
      ((algSpec (CommRingCat.of k)).map (eqToHom (a.w_obj p).symm).op ≫ y) = 1 :=
    Scheme.LineClass.mk_eq_mk_iff.2 ⟨(ha p).some⟩
  have h' := congrArg (along (X ◁ (algSpec (CommRingCat.of k)).map (eqToHom (a.w_obj p)).op)) h
  rw [along_mul, along_graphIdealClass, Scheme.LineClass.along_one, ← Category.assoc,
    ← Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
      CategoryTheory.Functor.map_id,
    Category.id_comp] at h'
  refine (pointAt_jacobianPiece a r ha.hasFibreDegree_one p).trans
    ((degreePoint_eq_comp_curveMap r y _ h').trans ?_)
  exact (Functor.map_id_apply ((Scheme.schemePoints (CommRingCat.of k)).obj J) _
    (show ((Scheme.schemePoints (CommRingCat.of k)).obj J).obj _ from y ≫ curveMap r)).symm

end SatakeTheory.RankOne.LanglandsStatement.RankOne
