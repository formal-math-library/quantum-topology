import Canon.Lemmas.ClassicalLanglands.Picard.MapValues
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.PointBundleClass

/-!
# The classes of points of the curve and of tensor products

At the ground field an Abel–Jacobi map takes a point of the curve to the inverse of the class of
its ideal and a tensor product map multiplies classes.

## Main results

* `LanglandsStatement.RankOne.exists_pointBundleClass_abelJacobi`.
* `LanglandsStatement.RankOne.pointBundleClass_tensor`.
* `LanglandsStatement.RankOne.value_eq_zpow`: multiplicative values at points of the Picard stack.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  SatakeTheory.RankOne.AlgebraicGeometry
open DerivedGeometry ClassicalLanglands SatakeTheory.RankOne.ClassicalLanglands
open AlgebraicGeometry.Scheme.LineClass (along along_along along_mul)

namespace SatakeTheory.RankOne.LanglandsStatement.RankOne

open SatakeTheory.RankOne

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- A point of the curve over the ground field as a map from the points of `Spec k`. -/
theorem exists_pointMap (y : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)) ⟶ X) :
    ∃ G : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
        (schemePrestack X).toBasedCategory,
      G.obj (groundObject k) = Functor.elementsMk _ (CommAlgCat.of k k) y := by
  let Q := (Scheme.schemePoints (CommRingCat.of k)).obj X
  refine ⟨{ obj := fun p => Functor.elementsMk Q p.1
              ((algSpec (CommRingCat.of k)).map (ConstantPicardMap.fromGround p.1).op ≫ y)
            map := fun {p q} φ => CategoryOfElements.homMk _ _ φ.1 ?_
            map_id := fun _ => CategoryOfElements.ext _ _ _ rfl
            map_comp := fun _ _ => CategoryOfElements.ext _ _ _ rfl
            w := rfl }, ?_⟩
  · change (algSpec (CommRingCat.of k)).map φ.1.op ≫ _ ≫ y = _
    rw [← Category.assoc, ← Functor.map_comp, ← op_comp, ConstantPicardMap.fromGround_comp]
  · refine congrArg (Functor.elementsMk Q (CommAlgCat.of k k)) ?_
    exact ((congrArg (fun g : CommAlgCat.of k k ⟶ CommAlgCat.of k k =>
      (algSpec (CommRingCat.of k)).map g.op ≫ y)
        (CommAlgCat.hom_ext (Subsingleton.elim _ _) :
          ConstantPicardMap.fromGround (CommAlgCat.of k k) = 𝟙 _)).trans
      ((congrArg (· ≫ y) ((algSpec (CommRingCat.of k)).map_id _)).trans (Category.id_comp y)))

/-- A point moved along identifications of its algebra. -/
theorem map_eqToHom_comp_map_eqToHom {p : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements}
    {y : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)) ⟶ X}
    (hp : p = Functor.elementsMk _ (CommAlgCat.of k k) y) {R : CommAlgCat.{u} k}
    (h₁ : R = CommAlgCat.of k k) (h₂ : p.1 = R) :
    (algSpec (CommRingCat.of k)).map (eqToHom h₁).op ≫
      (show (algSpec (CommRingCat.of k)).obj (op R) ⟶ X from
        ((Scheme.schemePoints (CommRingCat.of k)).obj X).map (eqToHom h₂) p.2) = y := by
  subst hp
  subst h₁
  exact (congrArg (· ≫ _) ((algSpec (CommRingCat.of k)).map_id _)).trans
    ((Category.id_comp _).trans (Functor.map_id_apply _ _ _))

/-- Successive transports of classes along identifications of algebras. -/
theorem along_eqToHom_along {R S T : CommAlgCat.{u} k} (h : R = S) (h' : S = T)
    (c : (X ⊗ (algSpec (CommRingCat.of k)).obj (op R)).left.LineClass) :
    along (X ◁ (algSpec (CommRingCat.of k)).map (eqToHom h').op)
        (along (X ◁ (algSpec (CommRingCat.of k)).map (eqToHom h).op) c) =
      along (X ◁ (algSpec (CommRingCat.of k)).map (eqToHom (h.trans h')).op) c := by
  rw [along_along, ← MonoidalCategory.whiskerLeft_comp, ← Functor.map_comp, ← op_comp,
    eqToHom_trans]

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]

/-- **An Abel–Jacobi map sends a point to the inverse of the class of its ideal.** -/
theorem exists_pointBundleClass_abelJacobi
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (ha : HasPointValues a)
    (y : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)) ⟶ X) :
    ∃ G : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
        (schemePrestack X).toBasedCategory,
      pointBundleClass ((G.comp a).obj (groundObject k)) ((G.comp a).w_obj _) =
        (Autoduality.graphIdealClass y)⁻¹ := by
  obtain ⟨G, hG⟩ := exists_pointMap y
  refine ⟨G, eq_inv_of_mul_eq_one_left ?_⟩
  let φ := (algSpec (CommRingCat.of k)).map (eqToHom ((G.comp a).w_obj (groundObject k))).op
  let z : (algSpec (CommRingCat.of k)).obj
      (op ((picardPrestack X).p.obj (a.obj (G.obj (groundObject k))))) ⟶ X :=
    ((Scheme.schemePoints (CommRingCat.of k)).obj X).map
      (eqToHom (a.w_obj (G.obj (groundObject k))).symm) (G.obj (groundObject k)).2
  have hz : φ ≫ z = y := map_eqToHom_comp_map_eqToHom hG _ _
  obtain ⟨e⟩ := ha (G.obj (groundObject k))
  have h₁ : Scheme.LineClass.mk (bundleAt (a.obj (G.obj (groundObject k))))
      ((a.obj (G.obj (groundObject k)) : Pseudofunctor.Grothendieck
        (picardPoints X)).fiber.of.property) *
      Autoduality.graphIdealClass z = 1 := Scheme.LineClass.mk_eq_mk_iff.2 ⟨e⟩
  have h₂ := congrArg (along (X ◁ φ)) h₁
  refine Eq.trans ?_ ((map_mul (Scheme.LineClass.pullback _) _ _).symm.trans
    (h₂.trans (map_one _)))
  exact congrArg (_ * ·) ((congrArg Autoduality.graphIdealClass hz).symm.trans
    (Autoduality.along_graphIdealClass φ z).symm)

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- **A tensor product map multiplies classes.** -/
theorem pointBundleClass_tensor
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : HasTensorValues m) (P : (picardSquare X).obj)
    (h : (picardSquare X).p.obj P = CommAlgCat.of k k) :
    pointBundleClass (m.obj P) ((m.w_obj P).trans h) =
      pointBundleClass ((picardSquareFst X).obj P) (((picardSquareFst X).w_obj P).trans h) *
        pointBundleClass ((picardSquareSnd X).obj P)
          (((picardSquareSnd X).w_obj P).trans h) := by
  obtain ⟨e⟩ := hm P
  let φ := X ◁ (algSpec (CommRingCat.of k)).map (eqToHom ((m.w_obj P).trans h)).op
  let c₁ := along (X ◁ (algSpec (CommRingCat.of k)).map
      (eqToHom (((picardSquareFst X).w_obj P).trans (m.w_obj P).symm) :
        (picardPrestack X).p.obj ((picardSquareFst X).obj P) ⟶
          (picardPrestack X).p.obj (m.obj P)).op)
    (Scheme.LineClass.mk (bundleAt ((picardSquareFst X).obj P))
      ((picardSquareFst X).obj P : Pseudofunctor.Grothendieck (picardPoints X)).fiber.of.property)
  let c₂ := along (X ◁ (algSpec (CommRingCat.of k)).map
      (eqToHom (((picardSquareSnd X).w_obj P).trans (m.w_obj P).symm) :
        (picardPrestack X).p.obj ((picardSquareSnd X).obj P) ⟶
          (picardPrestack X).p.obj (m.obj P)).op)
    (Scheme.LineClass.mk (bundleAt ((picardSquareSnd X).obj P))
      ((picardSquareSnd X).obj P : Pseudofunctor.Grothendieck (picardPoints X)).fiber.of.property)
  have h₁ : Scheme.LineClass.mk (bundleAt (m.obj P))
      (m.obj P : Pseudofunctor.Grothendieck (picardPoints X)).fiber.of.property = c₁ * c₂ :=
    Scheme.LineClass.mk_eq_mk_iff.2 ⟨e⟩
  change along φ (Scheme.LineClass.mk (bundleAt (m.obj P)) _) = _
  rw [h₁, along_mul]
  exact congrArg₂ (· * ·) (along_eqToHom_along _ _ _) (along_eqToHom_along _ _ _)

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- A tensor product map multiplies the classes of two maps of `Spec k`. -/
theorem pointBundleClass_prodLift
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : HasTensorValues m)
    (F G : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
      (picardPrestack X).toBasedCategory) :
    pointBundleClass ((BasedFunctor.comp (ClassicalPrestack.prodLift F G) m).obj (groundObject k))
        ((BasedFunctor.comp (ClassicalPrestack.prodLift F G) m).w_obj _) =
      pointBundleClass (F.obj (groundObject k)) (F.w_obj _) *
        pointBundleClass (G.obj (groundObject k)) (G.w_obj _) :=
  pointBundleClass_tensor hm ((ClassicalPrestack.prodLift F G).obj (groundObject k)) (F.w_obj _)

/-- **A multiplicative value at the points of the Picard stack is a power of the degree**: if it
depends on the class alone and has one value `c` at all points of the curve, at a bundle of degree
`d` it has the value `c ^ d`. -/
theorem value_eq_zpow {R : Type*} [CommMonoid R]
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (ha : HasPointValues a)
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : HasTensorValues m)
    (v : ((schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
      (picardPrestack X).toBasedCategory) → R)
    (hu : ∀ F, IsUnit (v F))
    (hcongr : ∀ F G, pointBundleClass (F.obj (groundObject k)) (F.w_obj _) =
      pointBundleClass (G.obj (groundObject k)) (G.w_obj _) → v F = v G)
    (hmul : ∀ F G, v ((ClassicalPrestack.prodLift F G).comp m) = v F * v G) {c : R}
    (hc : ∀ Y : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
      (schemePrestack X).toBasedCategory, v (Y.comp a) = c)
    (F : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
      (picardPrestack X).toBasedCategory)
    {M : (X ⊗ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))).left.Modules}
    (hM : M.IsInvertible)
    (hF : pointBundleClass (F.obj (groundObject k)) (F.w_obj _) = Scheme.LineClass.mk M hM) {d : ℤ}
    (hd : M.HasLineDegree
      (snd X ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)))).left d) :
    ∃ g : Rˣ, Units.val g = c ∧ v F = Units.val (g ^ d) := by
  choose G hG using exists_pointBundleClass_eq (X := X) (k := k)
  let φ := MonoidHom.mk' (fun b => (hu (G b)).unit) fun b b' => Units.ext <| by
    have e : pointBundleClass ((BasedFunctor.comp (ClassicalPrestack.prodLift (G b) (G b')) m).obj
        (groundObject k)) ((BasedFunctor.comp (ClassicalPrestack.prodLift (G b) (G b')) m).w_obj _)
        =
        b * b' :=
      (pointBundleClass_prodLift hm (G b) (G b')).trans (congrArg₂ (· * ·) (hG b) (hG b'))
    exact (hcongr _ _ ((hG _).trans e.symm)).trans (hmul (G b) (G b'))
  have hpt : ∀ y, ((φ (Autoduality.graphIdealClass y)⁻¹ : Rˣ) : R) = c := fun y => by
    obtain ⟨Y, hY⟩ := exists_pointBundleClass_abelJacobi ha y
    exact (hcongr _ _ ((hG _).trans hY.symm)).trans (hc Y)
  obtain ⟨y⟩ : Nonempty ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)) ⟶ X) := by
    obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
    obtain ⟨g₀⟩ : Nonempty (C.toTwoChartCurve.A →ₐ[k] k) :=
      have := C.toTwoChartCurve.infinite_point
      inferInstance
    exact ⟨(C.exists_rationalPoint_ofPoint_eq
      (Sum.inl (g₀.comp C.toTwoChartCurve.i₁))).choose⟩
  refine ⟨φ (Autoduality.graphIdealClass y)⁻¹, hpt y, ?_⟩
  rw [← Picard.lineClassHom_eq_zpow φ _ (fun z => Units.ext ((hpt z).trans (hpt y).symm)) hM hd]
  exact hcongr F (G _) (hF.trans (hG _).symm)

end SatakeTheory.RankOne.LanglandsStatement.RankOne

end
