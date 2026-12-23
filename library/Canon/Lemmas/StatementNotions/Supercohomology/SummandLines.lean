import Canon.Lemmas.StatementNotions.Supercohomology.KappaWords
import Canon.Lemmas.StatementNotions.Supercohomology.SummandWords
import Canon.Lemmas.StatementNotions.Supercohomology.Summands

/-!
# Lines of linear Gray categories of summands

The central functor, the half-braidings and the actions of lines of a linear Gray category have
those of its summands as their parts.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion

noncomputable section

namespace StatementNotions

open FurtherProofs Cells RelativeProduct
open FurtherProofs.EmergentFermions (FermionLines)
open FurtherProofs.GrayCategories (Summand)
open FurtherProofs.MultifusionClassification (summands summandsInclusion word_castEnd)
open UniversalMonoid (word)

variable {k : Type w} [Field k] {ι : Type} {i j l : ι}

section Central

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] {Y : CentralCat.{w, u} k ι E}

/-- The isomorphisms of the inclusion in the summands are identities. -/
theorem cell_compatIso_summands (i : ι) (e : E) :
    cell (compatIso (summandsInclusion.app Y) i e).hom = 1 := cell_id _

namespace IsPart

/-- 2-morphisms are parts of themselves. -/
theorem whole {D : LinearGrayCat.{w, u} k ι} {x y : D.hom i j} {f g : x ⟶ y} (η : f ⟶ g) :
    IsPart (B := D.hom i j) (Summand.Hom.whole f) (Summand.Hom.whole g)
      (mapFun (Summand.wholeFun (D.hom i j)) (cell η)) (cell η) :=
  ⟨(Summand.wholeFunctor x y).map η, η, Category.id_comp _, Category.comp_id _, rfl, rfl⟩

/-- The values of the central functor at morphisms. -/
theorem endo (i : ι) {e e' : E} (a : e ⟶ e') :
    IsPart (B := Y.toGrayCat.hom i i) (((summands.obj Y).central.fn i).obj e)
      (((summands.obj Y).central.fn i).obj e') (cell (((summands.obj Y).central.fn i).map a))
      (cell ((Y.central.fn i).map a)) :=
  whole ((Y.central.fn i).map a)

/-- The comparison of composites of values. -/
theorem mul (i : ι) (e e' : E) : IsPart (B := Y.toGrayCat.hom i i)
    (((summands.obj Y).central.fn i).obj e ≫ ((summands.obj Y).central.fn i).obj e')
    (((summands.obj Y).central.fn i).obj (MonoidalCategory.tensorObj e e'))
    (cell (mulIso (summands.obj Y).central i e e').hom) (cell (mulIso Y.central i e e').hom) := by
  have h := compatIso_mul (summandsInclusion.app Y) i e e'
  rw [cell_compatIso_summands, cell_compatIso_summands, cell_compatIso_summands, map_one, map_one,
    mul_one, mul_one, one_mul] at h
  have h' := whole (D := Y.toGrayCat) (mulIso Y.central i e e').hom
  refine (?_ : cell (mulIso (summands.obj Y).central i e e').hom = _) ▸
    h'.cast rfl rfl (heq_of_eq (Summand.Hom.whole_comp _ _)) HEq.rfl
  exact h.symm

/-- The comparison of the identity with the value at the unit. -/
theorem unit (i : ι) : IsPart (B := Y.toGrayCat.hom i i) (𝟙 ((summands.obj Y).toGrayCat.unit i))
    (((summands.obj Y).central.fn i).obj (MonoidalCategory.tensorUnit E))
    (cell (unitIso (summands.obj Y).central i).hom) (cell (unitIso Y.central i).hom) := by
  have h := compatIso_unit (summandsInclusion.app Y) i
  rw [cell_compatIso_summands, mul_one] at h
  have h' := whole (D := Y.toGrayCat) (unitIso Y.central i).hom
  exact h ▸ h'

/-- The half-braidings of objects. -/
theorem half_whole (e : E) (x : Y.toGrayCat.hom i j) :
    RelativeProduct.half (summands.obj Y) e (Summand.whole x) = mapFun (Summand.wholeFun _)
      (half Y e x) := by
  have h := compatIso_half (summandsInclusion.app Y) e x
  rw [cell_compatIso_summands, cell_compatIso_summands, map_one, map_one, mul_one, one_mul] at h
  exact h.symm

/-- The half-braidings of summands. -/
theorem half (e : E) (x : (summands.obj Y).toGrayCat.hom i j) : IsPart (B := Y.toGrayCat.hom i j)
    (((summands.obj Y).toGrayCat.actRight x).obj (((summands.obj Y).central.fn i).obj e))
    (((summands.obj Y).toGrayCat.actLeft x).obj (((summands.obj Y).central.fn j).obj e))
    (RelativeProduct.half (summands.obj Y) e x) (RelativeProduct.half Y e (underObj x)) := by
  let S := (summands.obj Y).toGrayCat
  let W : S.hom i j := Summand.whole (B := Y.toGrayCat.hom i j) (underObj x)
  let p : x ⟶ W := Summand.toWhole x
  let q : W ⟶ x := Summand.ofWhole x
  have hpq : p ≫ q = 𝟙 x := Summand.toWhole_comp_ofWhole x
  let zi := ((summands.obj Y).central.fn i).obj e
  let zj := ((summands.obj Y).central.fn j).obj e
  have h : right p (RelativeProduct.half (summands.obj Y) e x) * Cells.crossInv S p zj =
      Cells.cross S zi p * left p (RelativeProduct.half (summands.obj Y) e W) :=
    (centralCore (summands.obj Y).central).half_natural e p
  have h₀ : right q (Cells.cross S zi p * left p (RelativeProduct.half (summands.obj Y) e W) *
      Cells.cross S p zj) = RelativeProduct.half (summands.obj Y) e x := by
    rw [← h, mul_assoc, crossInv_mul_cross, mul_one, ← right_comp_apply, hpq]
    exact right_id_cell _
  have h₁ : IsPart (B := Y.toGrayCat.hom i j) ((S.actRight x).obj zi ≫ p)
      (p ≫ (S.actRight W).obj zi)
      (Cells.cross S zi p) (Cells.cross Y.toGrayCat ((Y.central.fn i).obj e) (underArrow p)) :=
    (cross (D := Y.toGrayCat) zi p).rename (S.unit_tensor x) (S.unit_tensor W)
      (word_comp_congr (word_castEnd _ _).symm (GrayWords.word_unit_left S p))
      (word_comp_congr (GrayWords.word_unit_left S p) (word_castEnd _ _).symm)
  have h₂ : IsPart (B := Y.toGrayCat.hom i j) (p ≫ (S.actRight W).obj zi)
      (p ≫ (S.actLeft W).obj zj) (left p (RelativeProduct.half (summands.obj Y) e W))
      (left (underArrow p) (RelativeProduct.half Y e (underObj x))) := by
    have h := (whole (D := Y.toGrayCat) (Y.central.halfBraiding e (underObj x)).hom).rename
      (f' := (S.actRight W).obj zi) (g' := (S.actLeft W).obj zj) rfl rfl
      (congrArg word (CategoryTheory.Functor.congr_obj
        ((Summand.inclusion.app Y.toGrayCat).actRight_comp_fn (underObj x)) _))
      (congrArg word (CategoryTheory.Functor.congr_obj
        ((Summand.inclusion.app Y.toGrayCat).actLeft_comp_fn (underObj x)) _))
    exact (h.congr (half_whole e (underObj x)).symm rfl).whiskerLeft p
  have h₃ : IsPart (B := Y.toGrayCat.hom i j) (p ≫ (S.actLeft W).obj zj) ((S.actLeft x).obj zj ≫ p)
      (Cells.cross S p zj) (Cells.cross Y.toGrayCat (underArrow p) ((Y.central.fn j).obj e)) :=
    (cross (D := Y.toGrayCat) p zj).rename (S.tensor_unit x) (S.tensor_unit W)
      (word_comp_congr (GrayWords.word_unit_right S p) (word_castEnd _ _).symm)
      (word_comp_congr (word_castEnd _ _).symm (GrayWords.word_unit_right S p))
  have h₅ {o o' : underObj x ⟶ underObj x} (ho : o = 𝟙 _) (ho' : o' = 𝟙 _) :
      right o' (Cells.cross Y.toGrayCat ((Y.central.fn i).obj e) o *
        left o (RelativeProduct.half Y e (underObj x)) *
        Cells.cross Y.toGrayCat o ((Y.central.fn j).obj e)) =
          RelativeProduct.half Y e (underObj x) := by
    subst ho ho'
    rw [cross_id_right, cross_id_left, one_mul, mul_one]
    exact (congrArg _ (left_id_cell _)).trans (right_id_cell _)
  have hw (f : x ⟶ x) : word ((f ≫ p) ≫ q) = word f := by
    rw [Bicategory.Strict.assoc, hpq, Bicategory.Strict.comp_id]
  exact ((((h₁.comp h₂).comp h₃).whiskerRight q).congr h₀ (h₅ (Summand.one_eq x)
    (Summand.one_eq x))).rename rfl rfl (hw _) (hw _)

end IsPart

end Central

section Lines

variable {E : Type u₁} [Category.{v₁} E]
  [Preadditive E] [Linear ℂ E] [MonoidalCategory E] [BraidedCategory E]
  {Y : CentralCat.{0, u} ℂ ι E} (F : FermionLines E)

/-- The 1-morphism of the action of a line. -/
theorem underArrow_lineAt (x : (summands.obj Y).toGrayCat.hom i j) (s : ZMod 2) :
    underArrow (lineAt (summands.obj Y) F x s) = lineAt Y F (underObj x) s :=
  underArrow_actLeft x _

namespace IsPart

variable {F} in
theorem actLeft (x : (summands.obj Y).toGrayCat.hom i j)
    {f g : (summands.obj Y).toGrayCat.EndUnit j} {u : Cells ((summands.obj Y).toGrayCat.hom j j)}
    {v : Cells (Y.toGrayCat.hom j j)} (h : IsPart (B := Y.toGrayCat.hom j j) f g u v) :
    IsPart (B := Y.toGrayCat.hom i j) (((summands.obj Y).toGrayCat.actLeft x).obj f)
      (((summands.obj Y).toGrayCat.actLeft x).obj g)
      (Cells.tensorLeft (summands.obj Y).toGrayCat x u)
      (Cells.tensorLeft Y.toGrayCat (underObj x) v) :=
  (h.tensorLeft (D := Y.toGrayCat) x).rename ((summands.obj Y).toGrayCat.tensor_unit x)
    ((summands.obj Y).toGrayCat.tensor_unit x) (word_castEnd _ _).symm (word_castEnd _ _).symm

/-- Multiples of the product of two lines. -/
theorem lineMul (x : (summands.obj Y).toGrayCat.hom i j) (r : ℂ) {a b c : ZMod 2} (h : a + b = c) :
    IsPart (B := Y.toGrayCat.hom i j)
      (lineAt (summands.obj Y) F x a ≫ lineAt (summands.obj Y) F x b)
      (lineAt (summands.obj Y) F x c) (cell (r • StatementNotions.lineMul (summands.obj Y) F x h))
      (cell (r • StatementNotions.lineMul Y F (underObj x) h)) :=
  ((((mul j (F.line a) (F.line b)).comp (endo j (r • (F.mul h).hom))).actLeft x).rename
    (f' := lineAt (summands.obj Y) F x a ≫ lineAt (summands.obj Y) F x b) rfl rfl
      (congrArg word ((summands.obj Y).toGrayCat.actLeft_comp x _ _)) rfl).congr
        (cell_smul_lineMul' F x r h).symm (cell_smul_lineMul' F (underObj x) r h).symm

/-- The unit and the line of zero. -/
theorem lineOne (x : (summands.obj Y).toGrayCat.hom i j) : IsPart (B := Y.toGrayCat.hom i j) (𝟙 x)
    (lineAt (summands.obj Y) F x 0) (cell (StatementNotions.lineOne (summands.obj Y) F x))
      (cell (StatementNotions.lineOne Y F (underObj x))) :=
  ((((unit j).comp (endo j F.unit.hom)).actLeft x).rename (f' := 𝟙 x) rfl rfl
    (congrArg word ((congrArg (LinearTwoCat.castEnd _).obj
      (((summands.obj Y).toGrayCat.left x).map_id _)).trans (LinearTwoCat.castEnd_id _))) rfl).congr
        (cell_lineOne' F x).symm (cell_lineOne' F (underObj x)).symm

/-- The passage of a line past a 1-morphism. -/
theorem linePass {x y : (summands.obj Y).toGrayCat.hom i j} (p : x ⟶ y) (s : ZMod 2) :
    IsPart (B := Y.toGrayCat.hom i j) (lineAt (summands.obj Y) F x s ≫ p)
      (p ≫ lineAt (summands.obj Y) F y s)
      (cell (StatementNotions.linePass (summands.obj Y) F p s).hom)
      (cell (StatementNotions.linePass Y F (underArrow p) s).hom) :=
  ((crossInv (D := Y.toGrayCat) p (((summands.obj Y).central.fn j).obj (F.line s))).rename
    ((summands.obj Y).toGrayCat.tensor_unit x) ((summands.obj Y).toGrayCat.tensor_unit y)
    (word_comp_congr (word_castEnd _ _).symm (GrayWords.word_unit_right _ p))
    (word_comp_congr (GrayWords.word_unit_right _ p) (word_castEnd _ _).symm)).congr
      (cell_linePass (summands.obj Y) F p s).symm (cell_linePass Y F (underArrow p) s).symm

/-- Multiples of an identity. -/
theorem smul_id {B : LinearTwoCat.{0, u} ℂ} {P Q : (Summand.core B).toTwoCat} (f : P ⟶ Q) (r : ℂ) :
    IsPart f f (cell (r • 𝟙 f)) (cell (r • 𝟙 (Summand.Hom.obj f))) :=
  ⟨r • 𝟙 f, r • 𝟙 _, (Linear.comp_smul _ _ _ _ _ _).trans (congrArg (r • ·) (Category.comp_id _)),
    (Linear.smul_comp _ _ _ _ _ _).trans (congrArg (r • ·) (Category.id_comp _)), rfl, rfl⟩

/-- Multiples of the passage of a line past an object. -/
theorem lineBraiding (x : (summands.obj Y).toGrayCat.hom i j)
    (y : (summands.obj Y).toGrayCat.hom j l) (s : ZMod 2) (r : ℂ) :
    IsPart (B := Y.toGrayCat.hom i l)
      ((((summands.obj Y).toGrayCat.right y).map x x).obj (lineAt (summands.obj Y) F x s))
      (lineAt (summands.obj Y) F ((summands.obj Y).toGrayCat.tensor x y) s)
      (cell (r • (StatementNotions.lineBraiding (summands.obj Y) F x y s).hom))
      (cell (r • (StatementNotions.lineBraiding Y F (underObj x) (underObj y) s).hom)) := by
  refine ((((half (F.line s) y).tensorLeft (D := Y.toGrayCat) x).rename rfl rfl
    (congrArg word ((summands.obj Y).toGrayCat.act_middle x y _).symm)
    (congrArg word (lineAt_tensor (summands.obj Y) F x y s).symm)).comp (smul_id _ r)).congr ?_ ?_
  · exact mul_smul_id (cell_lineBraiding (summands.obj Y) F x y s).symm r rfl
  · exact mul_smul_id (cell_lineBraiding Y F (underObj x) (underObj y) s).symm r
      (underArrow_lineAt F _ s)

end IsPart

end Lines

end StatementNotions
