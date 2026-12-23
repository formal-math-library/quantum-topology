import Canon.Lemmas.SharedLemmasB.Proofs.SlicedExpression
import Canon.Lemmas.Links3.Proofs.Category.LinearExtensionLift
import Canon.Lemmas.Links3.Proofs.RibbonGraph.CouponPlaces
import Canon.Lemmas.FurtherNotions.RibbonIsotopy.Category
import Canon.Lemmas.RibbonGraph.Pushdown.Drawn
import Canon.Lemmas.RibbonGraph.PointInduction
import Canon.Other.Proofs.QuantumInvariant.RibbonGraph

/-!
# Two categories of coloured ribbon graphs

Let `V` be a ribbon category.  The official category `RibbonGraphB.RibbonCat` has as morphisms the
linear combinations of coloured ribbon graphs in the cube up to motions of space, which forget the
parameters of the coupons.  The category `Canon.RibbonGraphCategory` has as morphisms the linear
combinations of sliced diagrams up to diagrammatic isotopy, in which ribbons may slide along the
bases of the coupons.

The second category is, as a linear ribbon category, the quotient of the first by the deformations
of graphs through graphs.  There are graphs with one coupon and one ribbon that give one morphism of
the second category and that are not related by motions of space that carry the squares of coupons
along point by point.

## Main results

* `Published3.Links.RibbonGraphCategory.exists_full_functor`: the comparison.
* `Published3.Links.RibbonGraphCategory.isEquivalence_comparison`,
  `Published3.Links.RibbonGraphCategory.isRibbonFunctor_comparison`: sliced diagrams are ribbon
  graphs up to deformation.
-/

open CategoryTheory MonoidalCategory RibbonGraphB FurtherNotions FurtherNotions.RibbonIsotopy
open RibbonDiagramB RibbonDiagramB.OtherBridge SharedLemmasB
open Canon Canon.SlicedTangle Canon.SlicedTangle.DiagramCategory

universe w v u

noncomputable section

namespace Published3.Links.RibbonGraphCategory

attribute [local instance] RibbonCat.monoidalCategory RibbonCat.braidedCategory
  RibbonCat.rightRigidCategory Quotient.monoidalCategory Quotient.functorMonoidal
  Quotient.braidedCategory Quotient.functorBraided QuotientRibbon.rightRigid classRibbonCategory

variable (k : Type w) [CommRing k] (V : Type u) [Category.{v} V] [MonoidalCategory V]
  [RightRigidCategory V]

/-- The category of ribbon graphs up to isotopy as a ribbon category. -/
@[instance_reducible]
def isotopyRibbonCategory : RibbonCategory (IsotopyCat k V) :=
  TensorCat.toOtherRibbonCategory (FurtherNotions.RibbonIsotopy.twist k V)
    (isRibbonFunctor_functor k V).2.1

attribute [local instance] isotopyRibbonCategory

/-- Juxtaposition of isotopy classes is additive. -/
instance monoidalPreadditive : MonoidalPreadditive (IsotopyCat k V) where
  whiskerLeft_zero {X Y Z} := congrArg (Quotient.functor (homRel k V)).map
    (RibbonCat.tensorHom k (RibbonCat.idHom k X.as)).map_zero
  zero_whiskerRight {X Y Z} := congrArg (Quotient.functor (homRel k V)).map
    (LinearMap.map_zero₂ (RibbonCat.tensorHom k) (RibbonCat.idHom k X.as))
  whiskerLeft_add {X Y Z} := by
    rintro ⟨f⟩ ⟨g⟩
    exact congrArg (Quotient.functor (homRel k V)).map
      ((RibbonCat.tensorHom k (RibbonCat.idHom k X.as)).map_add f g)
  add_whiskerRight {X Y Z} := by
    rintro ⟨f⟩ ⟨g⟩
    exact congrArg (Quotient.functor (homRel k V)).map
      (LinearMap.map_add₂ (RibbonCat.tensorHom k) f g (RibbonCat.idHom k X.as))

/-- Juxtaposition of isotopy classes is linear. -/
instance monoidalLinear : MonoidalLinear k (IsotopyCat k V) where
  whiskerLeft_smul X Y Z r := by
    rintro ⟨f⟩
    exact congrArg (Quotient.functor (homRel k V)).map
      ((RibbonCat.tensorHom k (RibbonCat.idHom k X.as)).map_smul r f)
  smul_whiskerRight r Y Z := by
    rintro ⟨f⟩ X
    exact congrArg (Quotient.functor (homRel k V)).map
      (LinearMap.map_smul₂ (RibbonCat.tensorHom k) r f (RibbonCat.idHom k X.as))

/-- The isotopy class of a diagram. -/
abbrev quot : RibbonCat k V ⥤ IsotopyCat k V := Quotient.functor (homRel k V)

variable {V}

/-- The object of the centre point of a signed colour. -/
abbrev pointClass (a : V × Bool) : IsotopyCat k V := (quot k V).obj (pointObject k a)

/-- The objects of a row. -/
abbrev rowClassIso (X : FreeMonoidalCategory (V × Bool)) :
    (quot k V).obj ((FreeMonoidalCategory.project (pointObject k)).obj X) ≅
      (FreeMonoidalCategory.project (pointClass k)).obj X :=
  projectIso (quot k V) (pointObject k) (pointClass k) (fun _ => Iso.refl _) X

/-- The class of a morphism into a product whose second factor is renamed. -/
theorem quot_map_comp_eqToHom {A B D D' : RibbonCat k V} (a : A ⟶ B ⊗ D) (h : D = D') :
    (quot k V).map a ≫ (𝟙 ((quot k V).obj B) ⊗ₘ eqToHom (congrArg (quot k V).obj h)) =
      (quot k V).map (a ≫ (𝟙 B ⊗ₘ eqToHom h)) := by
  subst h
  exact ((congrArg (_ ≫ ·) (id_tensorHom_id _ _)).trans (Category.comp_id _)).trans
    (congrArg (quot k V).map ((congrArg (a ≫ ·) (id_tensorHom_id _ _)).trans
      (Category.comp_id _))).symm

/-- The class of a morphism from a product whose first factor is renamed. -/
theorem quot_map_eqToHom_comp {A B D D' : RibbonCat k V} (a : D' ⊗ B ⟶ A) (h : D = D') :
    (eqToHom (congrArg (quot k V).obj h) ⊗ₘ 𝟙 ((quot k V).obj B)) ≫ (quot k V).map a =
      (quot k V).map ((eqToHom h ⊗ₘ 𝟙 B) ≫ a) := by
  subst h
  exact ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _)).trans
    (congrArg (quot k V).map ((congrArg (· ≫ a) (id_tensorHom_id _ _)).trans
      (Category.id_comp _))).symm

/-- The object of a downward end is the dual of that of the upward one. -/
theorem endObject_eq_pointClass :
    ∀ a : V × Bool, endObject (fun W => pointClass k (W, true)) a = pointClass k a
  | (_, true) => rfl
  | (W, false) => congrArg (quot k V).obj (endObject_eq_pointObject k (W, false))

/-- The reading of expressions by the isotopy classes of their drawings. -/
def isotopyReading : RibbonReading V (IsotopyCat k V) where
  point := pointClass k
  twist A := (FurtherNotions.RibbonIsotopy.twist k V).app A
  cup W := (quot k V).map ((classReading k).cup W)
  cap W := (quot k V).map ((classReading k).cap W)
  coupon X Y f := (rowClassIso k X).inv ≫ (quot k V).map ((classReading k).coupon X Y f) ≫
    (rowClassIso k Y).hom
  endObject_eq := endObject_eq_pointClass k
  twist_eq _ := rfl
  coevaluation_eq W := (quot_map_comp_eqToHom k _ (endObject_eq_pointObject k (W, false))).trans
    (congrArg (quot k V).map (coevaluation_eq_cup k W))
  evaluation_eq W := (congrArg (quot k V).map (evaluation_eq_cap k W)).trans
    (quot_map_eqToHom_comp k _ (endObject_eq_pointObject k (W, false))).symm

/-- The object of a row is the object of its boundary. -/
def rowBoundaryIso (X : FreeMonoidalCategory (V × Bool)) :
    (isotopyReading k).row X ≅ isotopyObj k (boundary X) :=
  (rowClassIso k X).symm ≪≫ (quot k V).mapIso (rowEq k X)

/-- The value of an expression is the isotopy class of every diagram that draws it. -/
theorem value_comp_rowBoundaryIso {X Y : FreeMonoidalCategory (V × Bool)} (T : RibbonDiagramB V X Y)
    {D : Diagram (boundary X) (boundary Y)} (hD : D.figure = T.figure) :
    (isotopyReading k).value T ≫ (rowBoundaryIso k Y).hom =
      (rowBoundaryIso k X).hom ≫ isotopyHom k D := by
  have h := Interpretation.map_value (quot k V) (classReading k) (isotopyReading k).toInterpretation
    (fun _ => Iso.refl _) (fun a b => (Category.id_comp _).trans (Category.comp_id _).symm)
    (fun A => rfl) (fun f => (FurtherNotions.RibbonIsotopy.twist k V).hom.naturality f)
    (fun W => (congrArg (_ ≫ ·) ((Category.id_comp _).trans (id_tensorHom_id _ _))).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm))
    (fun W => (Category.comp_id _).trans ((congrArg (· ≫ _) ((Category.id_comp _).trans
      (id_tensorHom_id _ _))).trans (Category.id_comp _)).symm)
    (fun X Y f => ((rowClassIso k X).hom_inv_id_assoc _).symm) T
  have e : (quot k V).map ((classReading k).value T) ≫ (quot k V).map (rowEq k Y).hom =
      (quot k V).map (rowEq k X).hom ≫ isotopyHom k D :=
    ((quot k V).map_comp _ _).symm.trans ((congrArg (quot k V).map (value_comp_rowEq k T hD)).trans
      ((quot k V).map_comp _ _))
  exact (comp_square (inv_square (rowClassIso k X) (rowClassIso k Y) h.symm) e.symm rfl).symm

/-- Expressions that are related by the moves have one value. -/
theorem value_eq_of_isotopicB {X Y : FreeMonoidalCategory (V × Bool)} {T T' : RibbonDiagramB V X Y}
    (h : IsotopicB T T') : (isotopyReading k).value T = (isotopyReading k).value T' := by
  obtain ⟨D, hD⟩ := isDrawn T
  obtain ⟨D', hD'⟩ := isDrawn T'
  refine (cancel_mono (rowBoundaryIso k Y).hom).1 ?_
  rw [value_comp_rowBoundaryIso k T hD, value_comp_rowBoundaryIso k T' hD']
  exact congrArg (_ ≫ ·) ((Quotient.functor_map_eq_iff (homRel k V) _ _).2
    (homRel_hom k (RibbonPresentation.isDeformableTo_of_isotopicB h hD hD')))

/-- Coupons of the category up to isotopy do not see the bracketing of their legs. -/
theorem isPlain_isotopyReading : PlainReading.IsPlain (isotopyReading k (V := V)) := by
  intro X X' Y Y' s f t
  exact (value_eq_of_isotopicB k (IsotopicB.coupon_struct s f t)).symm

variable [BraidedCategory V] [RibbonCategory V]

/-- The isotopy class of a sliced diagram. -/
abbrev classFunctor : DiagramCategory V (CouponColour V) ⥤ IsotopyCat k V :=
  PlainReading.functor (isotopyReading k)

/-- The object of the line of a row is that of its boundary. -/
def lineBoundaryIso (X : FreeMonoidalCategory (V × Bool)) :
    (classFunctor k).obj (line X) ≅ isotopyObj k (boundary X) :=
  PlainReading.lineObjIso (isotopyReading k) X ≪≫ rowBoundaryIso k X

/-- The class of the sliced diagram of an expression is the isotopy class of its drawings. -/
theorem classFunctor_map_sliced {X Y : FreeMonoidalCategory (V × Bool)} (T : RibbonDiagramB V X Y)
    {D : Diagram (boundary X) (boundary Y)} (hD : D.figure = T.figure) :
    (classFunctor k).map (sliced T) ≫ (lineBoundaryIso k Y).hom =
      (lineBoundaryIso k X).hom ≫ isotopyHom k D := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (PlainReading.map_sliced (isPlain_isotopyReading k) T)).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (value_comp_rowBoundaryIso k T hD)).trans (Category.assoc _ _ _).symm)))

/-- Surjections with the same fibres have the same target. -/
theorem exists_equiv_of_surjective {α β γ : Type*} {p : α → β} {q : α → γ} (hp : p.Surjective)
    (hq : q.Surjective) (h : ∀ a b, p a = p b ↔ q a = q b) : ∃ e : β ≃ γ, ∀ a, e (p a) = q a :=
  ⟨Equiv.ofBijective (fun b => q (Function.surjInv hp b))
    ⟨fun b c hbc => by
      have := (h _ _).2 hbc
      rwa [Function.surjInv_eq hp, Function.surjInv_eq hp] at this, fun c => by
      obtain ⟨a, rfl⟩ := hq c
      exact ⟨p a, (h _ _).1 (Function.surjInv_eq hp (p a))⟩⟩,
    fun a => (h _ _).1 (Function.surjInv_eq hp (p a))⟩

/-- Every sliced diagram between nested rows is that of an expression. -/
theorem sliced_surjective (s t : List (TangleEnd V)) :
    Function.Surjective (sliced (C := V) (X := nest s) (Y := nest t)) := by
  intro f
  obtain ⟨T, hT⟩ := Quotient.exists_rep
    (eqToHom (line_nest s).symm ≫ f ≫ eqToHom (line_nest t) :
      (⟨s⟩ : DiagramCategory V (CouponColour V)) ⟶ ⟨t⟩)
  refine ⟨wordExpression T.slices T.isPath, (sliced_wordExpression _ _).trans ?_⟩
  have h : homMk (X := ⟨s⟩) (Y := ⟨t⟩) ⟨T.slices, T.isPath⟩ =
      eqToHom (line_nest s).symm ≫ f ≫ eqToHom (line_nest t) := hT
  rw [h]
  simp

/-- The sliced diagrams between nested rows are the isotopy classes of diagrams. -/
theorem exists_classEquiv (s t : List (TangleEnd V)) :
    ∃ e : (line (nest s) ⟶ line (nest t)) ≃ IsotopyClass (boundary (nest s)) (boundary (nest t)),
      ∀ (T : RibbonDiagramB V (nest s) (nest t)) (D : Diagram (boundary (nest s))
        (boundary (nest t))), D.figure = T.figure → e (sliced T) = Quot.mk _ D := by
  obtain ⟨e, he⟩ := exists_equiv_of_surjective (sliced_surjective s t)
    (q := fun T => (Quot.mk _ (isDrawn T).choose : IsotopyClass _ _)) (by
      rintro ⟨D⟩
      obtain ⟨T, E, hE, h⟩ := D.exists_isDeformableTo_drawn
      exact ⟨T, Quot.sound ((Diagram.isDeformableTo_of_figure_eq
        ((isDrawn T).choose_spec.trans hE.symm)).trans h.symm)⟩)
    fun T T' => (sliced_eq_iff.trans (RibbonPresentation.isotopicB_iff_isDeformableTo
      (isDrawn T).choose_spec (isDrawn T').choose_spec)).trans ⟨fun h => Quot.sound h,
        isDeformableTo_of_mk_eq⟩
  exact ⟨e, fun T D hD => (he T).trans (Quot.sound (Diagram.isDeformableTo_of_figure_eq
    ((isDrawn T).choose_spec.trans hD.symm)))⟩

/-- The functor that reads linear combinations of sliced diagrams as linear combinations of isotopy
classes of ribbon graphs. -/
def comparison : RibbonGraphCategory V k ⥤ IsotopyCat k V :=
  LinearExtension.lift k (classFunctor k)

/-- Between nested rows, linear combinations of sliced diagrams are linear combinations of isotopy
classes. -/
theorem bijective_comparison_nest (s t : List (TangleEnd V)) :
    Function.Bijective ((comparison k).map : ((⟨line (nest s)⟩ : RibbonGraphCategory V k) ⟶
      ⟨line (nest t)⟩) → _) := by
  obtain ⟨e, he⟩ := exists_classEquiv s t
  have key : LinearExtension.mapHom k (classFunctor k) ⟨line (nest s)⟩ ⟨line (nest t)⟩ =
      ((Finsupp.domLCongr e).trans ((homEquiv k (boundary (nest s)) (boundary (nest t))).trans
        (Linear.homCongr k (lineBoundaryIso k (nest s)).symm
          (lineBoundaryIso k (nest t)).symm))).toLinearMap := by
    refine Finsupp.lhom_ext' fun f => LinearMap.ext_ring ?_
    obtain ⟨T, rfl⟩ := sliced_surjective s t f
    obtain ⟨D, hD⟩ := isDrawn T
    have h₁ : homEquiv k (boundary (nest s)) (boundary (nest t))
        (Finsupp.domLCongr (R := k) e (Finsupp.single (sliced T) 1)) = isotopyHom k D := by
      rw [Finsupp.domLCongr_single, he T D hD]
      exact (Finsupp.linearCombination_single k 1 _).trans (one_smul k _)
    refine (LinearExtension.mapHom_ofHom (classFunctor k) (sliced T)).trans (Eq.symm ?_)
    refine (congrArg (Linear.homCongr k (lineBoundaryIso k (nest s)).symm
      (lineBoundaryIso k (nest t)).symm) h₁).trans ((Linear.homCongr_apply _ _ _ _).trans ?_)
    exact (Iso.comp_inv_eq _).2 (classFunctor_map_sliced k T hD).symm
  have h : Function.Bijective (LinearExtension.mapHom k (classFunctor k) ⟨line (nest s)⟩
      ⟨line (nest t)⟩) := by
    rw [key]
    exact LinearEquiv.bijective _
  exact h

omit [BraidedCategory V] [RibbonCategory V] in
/-- Every object of the category of ribbon graphs is the line of a nested row. -/
theorem exists_eq_line_nest (X : RibbonGraphCategory V k) :
    ∃ s : List (TangleEnd V), X = ⟨line (nest s)⟩ :=
  ⟨X.obj.ends, Canon.LinearExtension.ext (line_nest X.obj.ends).symm⟩

/-- Linear combinations of sliced diagrams are linear combinations of isotopy classes. -/
theorem bijective_comparison (X Y : RibbonGraphCategory V k) :
    Function.Bijective ((comparison k).map : (X ⟶ Y) → _) := by
  obtain ⟨s, rfl⟩ := exists_eq_line_nest k X
  obtain ⟨t, rfl⟩ := exists_eq_line_nest k Y
  exact bijective_comparison_nest k s t

/-- Every set of points is the image of a line of points. -/
theorem exists_iso_comparison (A : RibbonCat k V) :
    ∃ X : RibbonGraphCategory V k, Nonempty ((comparison k).obj X ≅ (quot k V).obj A) := by
  induction A using RibbonCat.induction_points k with
  | empty => exact ⟨⟨𝟙_ _⟩, ⟨(Functor.Monoidal.εIso (classFunctor k)).symm⟩⟩
  | tensor P B W d hP hB =>
    obtain ⟨X, ⟨i⟩⟩ := hB
    obtain rfl : P = boundary (.of (W, d)) := Boundary.eq_of_pts_eq hP
    exact ⟨⟨point (W, d) ⊗ X.obj⟩, ⟨(Functor.Monoidal.μIso (classFunctor k) _ _).symm ≪≫
      (lineBoundaryIso k (.of (W, d)) ⊗ᵢ i)⟩⟩
  | iso A B h hA =>
    obtain ⟨X, ⟨i⟩⟩ := hA
    obtain ⟨j⟩ := h
    exact ⟨X, ⟨i ≪≫ (quot k V).mapIso j⟩⟩

/-- **Sliced diagrams are ribbon graphs up to deformation**: the two linear categories are
equivalent. -/
instance isEquivalence_comparison : (comparison k (V := V)).IsEquivalence where
  faithful := ⟨fun {X Y} _ _ h => (bijective_comparison k X Y).1 h⟩
  full := ⟨fun {X Y} => (bijective_comparison k X Y).2⟩
  essSurj := ⟨fun Y => exists_iso_comparison k Y.as⟩

/-- The equivalence is linear. -/
instance comparison_linear : (comparison k (V := V)).Linear k :=
  LinearExtension.lift_linear k (classFunctor k)

/-- The equivalence is monoidal. -/
instance comparison_monoidal : (comparison k (V := V)).Monoidal :=
  LinearExtension.lift_monoidal k (classFunctor k)

/-- The equivalence respects products, braidings and twists. -/
theorem isRibbonFunctor_comparison : IsRibbonFunctor (comparison k (V := V)) :=
  LinearExtension.isRibbonFunctor_lift k
    (isRibbonFunctor_evaluation (respectsCouponMoves (isotopyReading k).up
      (PlainReading.boxMap (isotopyReading k))))

variable (V) in
/-- **The two categories of coloured ribbon graphs.** There is a full and essentially surjective
functor from the official category to the category of sliced diagrams.  Two graphs have the same
image exactly when they can be deformed into each other through ribbon graphs.  There are graphs
with the same image that are not related by motions of space that carry the squares of the coupons
along point by point.  Followed by the ribbon equivalence `comparison` the functor is the projection
of the official category to its quotient by deformations, which is a linear ribbon functor. -/
theorem exists_full_functor [Nontrivial k] :
    ∃ P : RibbonCat k V ⥤ RibbonGraphCategory V k, P.Full ∧ P.EssSurj ∧
      (∃ (A B : Boundary V) (D D' : Diagram A B),
        P.map (D.hom k) = P.map (D'.hom k) ∧ ¬ CouponPlaces.PointwiseIsomorphic D D') ∧
      Nonempty (P ⋙ comparison k ≅ quot k V) ∧ ∀ (A B : Boundary V) (D D' : Diagram A B),
        P.map (D.hom k) = P.map (D'.hom k) ↔ D.IsDeformableTo D' := by
  have h : ∀ (A B : Boundary V) (D D' : Diagram A B),
      (quot k V ⋙ (comparison k).inv).map (D.hom k) =
        (quot k V ⋙ (comparison k).inv).map (D'.hom k) ↔ D.IsDeformableTo D' := fun A B D D' =>
    (comparison k).inv.map_injective.eq_iff.trans (isotopyHom_eq_iff k)
  refine ⟨quot k V ⋙ (comparison k).inv, inferInstance, inferInstance, ?_,
    ⟨Functor.isoWhiskerLeft (quot k V) (comparison k).asEquivalence.counitIso ≪≫
      Functor.rightUnitor _⟩, h⟩
  obtain ⟨A, B, D, D', hd, hn⟩ := CouponPlaces.exists_isDeformableTo_not_isomorphic V
  exact ⟨A, B, D, D', (h A B D D').2 hd, hn⟩

end Published3.Links.RibbonGraphCategory
