import Canon.Lemmas.LanglandsSpectral.SL.Proofs.LeftAdjointColours
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PowersOrthogonal
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.PointValues
import Canon.Lemmas.MainEquivalence.Reducible.LabelMaps
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LabelWords

/-!
# Integrals of labels

The integral over the curve of the value of the universal local system in a label, with a crystal,
is an oplax monoidal functor of the label and the crystal.  The value at a point `x` maps to the
integral without a crystal.

## Main definitions

* `SatakeTheory.MainEquivalence.labelIntegrals`: the integrals of labels with crystals.
* `SatakeTheory.MainEquivalence.insertLabels`: labels at `x` that begin to move.
* `SatakeTheory.MainEquivalence.IsLabelProduct`: products of values at `x` and of integrals.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory SatakeTheory SatakeTheory.CoarseFunctor Functor.LaxMonoidal
  Functor.OplaxMonoidal _root_.MainEquivalence

open SatakeTheory.Tori (universalMap)

namespace SatakeTheory.MainEquivalence

private theorem comp_whiskerLeft_comp {𝒬 : Type*} [Category* 𝒬] [MonoidalCategory 𝒬]
    {A B S Z : 𝒬} (f : A ⟶ B) (e : 𝟙_ 𝒬 ⟶ S) (u : B ⊗ S ⟶ Z) :
    f ≫ (ρ_ B).inv ≫ B ◁ e ≫ u = (ρ_ A).inv ≫ A ◁ e ≫ f ▷ S ≫ u := by
  rw [whisker_exchange_assoc, rightUnitor_inv_naturality_assoc]

/-- The unit of an adjunction, for products with the unit object. -/
def productUnit {𝒲 𝒮 𝒬 𝒞 : Type*} [Category* 𝒲] [Category* 𝒮] [MonoidalCategory 𝒮] [Category* 𝒬]
    [MonoidalCategory 𝒬] [Category* 𝒞] (F : 𝒲 ⥤ 𝒬) (P : 𝒮 ⥤ 𝒬) [P.LaxMonoidal] {L : 𝒬 ⥤ 𝒞}
    {R : 𝒞 ⥤ 𝒬} (a : L ⊣ R) :
    F ⟶ (Prod.sectL 𝒲 (𝟙_ 𝒮) ⋙ F.prod P ⋙ tensor 𝒬 ⋙ L) ⋙ R where
  app W := (ρ_ _).inv ≫ F.obj W ◁ ε P ≫ a.unit.app _
  naturality W W' f := by
    have h := a.unit.naturality (F.map f ▷ P.obj (𝟙_ 𝒮))
    have h₁ : (F.prod P ⋙ tensor 𝒬 ⋙ L).map (Prod.mkHom f (𝟙 (𝟙_ 𝒮))) =
        L.map (F.map f ▷ P.obj (𝟙_ 𝒮)) :=
      congrArg L.map ((congrArg (F.map f ⊗ₘ ·) (P.map_id _)).trans (tensorHom_id _ _))
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg ((ρ_ _).inv ≫ ·)
      ((Category.assoc _ _ _).trans (congrArg (F.obj W ◁ ε P ≫ a.unit.app _ ≫ ·)
        (congrArg R.map h₁))))).symm
    refine Eq.trans ?_ (congrArg (fun t => (ρ_ _).inv ≫ F.obj W ◁ ε P ≫ t) h)
    exact comp_whiskerLeft_comp _ _ _

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

instance isRightAdjoint_prodFst_schemeDeRham {T : Prestack k} :
    (colourPullback (prod.fst T (schemeDeRham X))).IsRightAdjoint :=
  have := quasicategory_dgAlgebra k
  isRightAdjoint_colourPullback (isCoCartesianFamily_moduleFamilyProj k)
    (isUniversallyLeftAdjointable_prodFst_algebraPoints X T)

variable (X) in
/-- **Integrals over the curve.** -/
def integrateCurve (T : Prestack k) : sheafColours (prod T (schemeDeRham X)) ⥤ sheafColours T :=
  (colourPullback (prod.fst T (schemeDeRham X))).leftAdjoint

variable (X) in
/-- Integrals over the curve are left adjoint to pullback. -/
def integrateCurveAdjunction (T : Prestack k) :
    integrateCurve X T ⊣ colourPullback (prod.fst T (schemeDeRham X)) :=
  .ofIsRightAdjoint _

instance {T : Prestack k} : (integrateCurve X T).OplaxMonoidal :=
  (integrateCurveAdjunction X T).leftAdjointOplaxMonoidal

variable (x : point k ⟶ schemeDeRham X) {B : Prestack k} {𝒱 𝒲 : Type*} [Category* 𝒱] [Category* 𝒲]
  (V : 𝒱 ⥤ sheafColours B) (E : 𝒲 ⥤ 𝒱)

/-- **Integrals of labels** with crystals. -/
abbrev labelIntegrals :
    𝒲 × sheafColours (schemeDeRham X) ⥤ sheafColours (localSystems X B) :=
  (E ⋙ V ⋙ colourPullback (universalMap X B)).prod (colourPullback (prod.snd _ _)) ⋙
    MonoidalCategory.tensor _ ⋙ integrateCurve X _

/-- The value in a label, with a crystal, maps to the pullback of its integral. -/
def toIntegral (W : 𝒲) (Q : sheafColours (schemeDeRham X)) :
    (colourPullback (universalMap X B)).obj (V.obj (E.obj W)) ⊗
      (colourPullback (prod.snd _ _)).obj Q ⟶
        (colourPullback (prod.fst _ _)).obj ((labelIntegrals V E).obj (W, Q)) :=
  (integrateCurveAdjunction X (localSystems X B)).unit.app _

variable (X) in
/-- The value in a label maps to the pullback of its integral. -/
abbrev integralUnit : E ⋙ V ⋙ colourPullback (universalMap X B) ⟶
    (Prod.sectL 𝒲 (𝟙_ _) ⋙ labelIntegrals V E) ⋙
      colourPullback (prod.fst (localSystems X B) (schemeDeRham X)) :=
  productUnit _ _ (integrateCurveAdjunction X (localSystems X B))

omit [IsProper X.hom] in
variable {x} in
/-- A sheaf at `x` in the integral over the curve, naturally. -/
theorem map_comp_insertSheaf {N N' : sheafColours B} {C C' : sheafColours (localSystems X B)}
    {η : (colourPullback (universalMap X B)).obj N ⟶ (colourPullback (prod.fst _ _)).obj C}
    {η' : (colourPullback (universalMap X B)).obj N' ⟶ (colourPullback (prod.fst _ _)).obj C'}
    {g : N ⟶ N'} {h : C ⟶ C'} (w : (colourPullback (universalMap X B)).map g ≫ η' =
      η ≫ (colourPullback (prod.fst _ _)).map h) :
    (colourPullback (evaluationAt x B)).map g ≫ insertSheaf x η' = insertSheaf x η ≫ h := by
  have h₁ := Functor.congr_hom (colourPullback_of_comp (constantPoint_universalMap x B)).symm g
  have h₂ := congrArg (colourPullback (constantPoint (localSystems X B) x)).map w
  obtain ⟨e, -, he⟩ := exists_colourPullback_id (prod.lift_fst (𝟙 (localSystems X B))
    (toPoint _ ≫ x))
  have h₃ := e.hom.naturality h
  rw [he, he] at h₃
  rw [Functor.map_comp, Functor.map_comp] at h₂
  rw [insertSheaf, insertSheaf, insertPoint, insertPoint, h₁]
  simp only [Functor.comp_map, Functor.id_map] at h₃ ⊢
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  refine congrArg (eqToHom _ ≫ ·) ?_
  rw [reassoc_of% h₂]
  exact congrArg (_ ≫ ·) h₃

/-- **Labels at `x` begin to move.** -/
def insertLabels : E ⋙ V ⋙ colourPullback (evaluationAt x B) ⟶
    Prod.sectL 𝒲 (𝟙_ _) ⋙ labelIntegrals V E where
  app W := insertSheaf x ((integralUnit X V E).app W)
  naturality _ _ f := map_comp_insertSheaf ((integralUnit X V E).naturality f)

/-- **Products of labels**: products of values at `x` and of integrals, each of one label. -/
def IsLabelProduct : ObjectProperty (sheafColours (localSystems X B)) := fun N =>
  ∃ s : FreeMonoidalCategory (𝒱 ⊕ 𝒱 × sheafColours (schemeDeRham X)), Nonempty (N ≅
    labelProduct (V ⋙ colourPullback (evaluationAt x B)) (labelIntegrals V (𝟭 𝒱)) s)

end SatakeTheory.MainEquivalence

end
