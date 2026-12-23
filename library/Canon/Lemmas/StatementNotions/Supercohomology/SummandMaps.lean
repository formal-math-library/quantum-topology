import Canon.Lemmas.StatementNotions.Supercohomology.PassageMaps
import Canon.Lemmas.StatementNotions.Supercohomology.SummandPassage

/-!
# Morphisms of passages on summands

A morphism that keeps the passages of endomorphisms of order two keeps those of the linear Gray
categories of summands.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion

noncomputable section

namespace StatementNotions

open FurtherProofs Cells RelativeProduct
open FurtherProofs.EmergentFermions (FermionLines sign)
open FurtherProofs.GrayCategories (Summand)
open FurtherProofs.MultifusionClassification (summands summandsInclusion)
open UniversalMonoid (word)

variable {ι : Type} {i j l : ι}

section Images

variable {k : Type w} [Field k]

/-- Strict 2-functors respect parts of 2-morphisms. -/
theorem IsPart.image {B C : LinearTwoCat.{w, u} k} {G : B → C} (Φ : LinearTwoFun B C G)
    {P Q : Summand B} {f g : Summand.Hom P Q} {u : Cells (Summand.core B).toTwoCat} {v : Cells B}
    (h : IsPart (P := P) (Q := Q) f g u v) :
    IsPart (P := Summand.image Φ P) (Q := Summand.image Φ Q) (Summand.Hom.image Φ f)
      (Summand.Hom.image Φ g) (mapFun (Summand.twoFun Φ) u) (mapFun Φ v) := by
  obtain ⟨θ, η, e, e₁, rfl, rfl⟩ := h
  exact ⟨(Summand.imageFunctor Φ P Q).map θ, (Φ.map _ _).map η,
    ((Φ.map _ _).map_comp _ _).symm.trans (congrArg _ e),
    ((Φ.map _ _).map_comp _ _).symm.trans (congrArg _ e₁), mapFun_cell _ _, mapFun_cell _ _⟩

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] {X Y : CentralCat.{w, u} k ι E}

/-- The isomorphisms of a morphism on the summands. -/
theorem cell_compatIso_map (Φ : X ⟶ Y) (i : ι) (e : E) :
    cell (compatIso (summands.map Φ) i e).hom =
      mapFun (Summand.wholeFun _) (cell (compatIso Φ i e).hom) := by
  have h := congrArg (fun Ψ => cell (compatIso Ψ i e).hom) (summandsInclusion.naturality Φ)
  refine Eq.trans ?_ (h.symm.trans ?_)
  · refine Eq.trans ?_ (cell_compatIso_comp _ _ i e).symm
    rw [cell_compatIso_summands, map_one, one_mul]
  · refine (cell_compatIso_comp _ _ i e).trans ?_
    rw [cell_compatIso_summands, mul_one]
    rfl

/-- The images of endomorphisms of units, as summands of themselves. -/
theorem endMap_summands (Φ : X ⟶ Y) (i : ι) (z : X.toGrayCat.EndUnit i) :
    ((summands.map Φ).functor.endMap i).obj (Summand.Hom.whole z) =
      Summand.Hom.whole ((Φ.functor.endMap i).obj z) :=
  CategoryTheory.Functor.congr_obj
    (((Summand.inclusion.app X.toGrayCat).endMap_comp_eq (summands.map Φ).functor i).symm.trans
      ((congrArg (LinearGrayCat.Functor.endMap · i)
        (Summand.inclusion.naturality Φ.functor).symm).trans
          (Φ.functor.endMap_comp_eq (Summand.inclusion.app Y.toGrayCat) i))) z

end Images

section Lines

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [BraidedCategory E] {X Y : CentralCat.{0, u} ℂ ι E} (F : FermionLines E)

/-- Multiples of the comparison of the images of lines. -/
theorem IsPart.lineMap (Φ : X ⟶ Y) (x : (summands.obj X).toGrayCat.hom i j) (s : ZMod 2) (r : ℂ) :
    IsPart (B := Y.toGrayCat.hom i j)
      ((((summands.map Φ).functor.fn i j).map x x).obj (lineAt (summands.obj X) F x s))
      (lineAt (summands.obj Y) F ((summands.map Φ).functor.obj i j x) s)
      (cell (r • (KappaPassage.lineMap (summands.map Φ) F x s).hom))
      (cell (r • (KappaPassage.lineMap Φ F (underObj x) s).hom)) := by
  have h := ((whole (D := Y.toGrayCat) (compatIso Φ j (F.line s)).hom).congr
    (cell_compatIso_map Φ j (F.line s)).symm rfl).actLeft ((summands.map Φ).functor.obj i j x)
  have hw : ((summands.obj Y).toGrayCat.actLeft ((summands.map Φ).functor.obj i j x)).obj
      (Summand.Hom.whole ((Φ.functor.endMap j).obj ((X.central.fn j).obj (F.line s)))) =
        (((summands.map Φ).functor.fn i j).map x x).obj (lineAt (summands.obj X) F x s) :=
    (congrArg (((summands.obj Y).toGrayCat.actLeft _).obj ·) (endMap_summands Φ j _).symm).trans
      (CategoryTheory.Functor.congr_obj ((summands.map Φ).functor.actLeft_comp_fn x) _).symm
  refine ((h.rename (g' := lineAt (summands.obj Y) F ((summands.map Φ).functor.obj i j x) s) rfl rfl
    (congrArg word hw) rfl).comp (smul_id _ r)).congr ?_ ?_
  · exact mul_smul_id (KappaPassage.cell_lineMap (summands.map Φ) x s).symm r rfl
  · exact mul_smul_id (KappaPassage.cell_lineMap Φ (underObj x) s).symm r (underArrow_lineAt F _ s)

end Lines

section Passages

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [BraidedCategory E] {X Y : CentralCat.{0, u} ℂ ι E} {F : FermionLines E} {w : ℂ}
  {P : KappaPassage X F w} {Q : KappaPassage Y F w} {q : ι → ZMod 2} {Φ : X ⟶ Y}

/-- The morphism of summands keeps the passages. -/
theorem isMap_summands_map (h : P.IsMap q Q Φ) :
    P.summands.IsMap q Q.summands (summands.map Φ) := by
  have hk (i : ι) : (summands.map Φ).functor.obj i i (P.summandInvolutions.kappa i) =
      Q.summandInvolutions.kappa i :=
    (Summand.image_whole _ _).trans (congrArg Summand.whole (h.kappa i))
  refine ⟨hk, fun x => h.degree (underObj x), fun {i j x y} f => ?_⟩
  have h₁ := ((P.isPart_passSummand f).image (Φ.functor.fn i j))
  have h₂ := (IsPart.lineMap F Φ ((summands.obj X).toGrayCat.tensor
    (P.summandInvolutions.kappa i) y) (P.degree (underObj x) + P.degree (underObj y))
      (sign ((P.degree (underObj x) + P.degree (underObj y)) * q j))).whiskerLeft
        ((((summands.map Φ).functor.fn i j).map _ _).obj (P.summandInvolutions.before f))
  refine (Q.isPart_passSummand ((((summands.map Φ).functor.fn i j).map x y).obj f)).eq
    (((h₁.rename (g' := _ ≫ _) rfl rfl rfl
      (congrArg word (((summands.map Φ).functor.fn i j).map_comp _ _))).comp h₂).rename
        (Involutions.obj_tensor_kappa hk x) (Involutions.obj_tensor_kappa hk y)
        (Involutions.word_map_after hk f) (word_comp_congr (Involutions.word_map_before hk f)
          (word_lineAt_congr F (Involutions.obj_tensor_kappa hk y) ?_))) ?_
  · exact (h.degree_add _ _).symm
  · exact (h.pass (underArrow f)).trans (congrArg (fun p => _ * left
      (((Φ.functor.fn i j).map _ _).obj p) _) (P.underArrow_before f).symm)

end Passages

end StatementNotions
