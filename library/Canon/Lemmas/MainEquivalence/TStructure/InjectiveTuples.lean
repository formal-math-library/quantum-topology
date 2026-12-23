import Canon.Lemmas.DerivedGeometry.SmoothDescent.ElementTuples
import Mathlib.CategoryTheory.Widesubcategory

/-!
# Descent along the tuples of charts and their injective maps

Coverings are used in smooth descent through the tuples of their members.  Omitting members of a
tuple is a projection, repeating them is a diagonal.  Sections already descend along the tuples with
the injective maps of positions alone, so that only projections occur: prepending one member to all
tuples is injective.

## Main definitions and results

* `SatakeTheory.MainEquivalence.InjectiveSimplex Λ`, `injectiveTuples a r`.
* `SatakeTheory.MainEquivalence.descends_injectiveTuples`.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat Limits
open MonoidalCategory CartesianMonoidalCategory
open InfinityCat.MarkedPair (Descends)
open InfinityCat.MappingFamily (toBase)

namespace SatakeTheory.MainEquivalence

open DerivedGeometry

/-- The maps of labelled simplices that are injective on positions. -/
def injectiveMaps (Λ : Type (u + 1)) : MorphismProperty (LabelledSimplex Λ) :=
  fun _ _ g => Function.Injective (AsSmall.down.map g.1).toOrderHom

instance isMultiplicative_injectiveMaps (Λ : Type (u + 1)) :
    (injectiveMaps Λ).IsMultiplicative where
  id_mem _ := Function.injective_id
  comp_mem _ _ hf hg := hg.comp hf

/-- Labelled simplices with their injective maps. -/
abbrev InjectiveSimplex (Λ : Type (u + 1)) : Type (u + 1) := WideSubcategory (injectiveMaps Λ)

/-- A new position with a given label, before the others. -/
def shiftInjective {Λ : Type (u + 1)} (l : Λ) : InjectiveSimplex Λ ⥤ InjectiveSimplex Λ where
  obj j := ⟨(shiftLabel l).obj j.obj⟩
  map {j k} g := ⟨(shiftLabel l).map g.1, fun p q h => by
    induction p using Fin.cases with
    | zero =>
      induction q using Fin.cases with
      | zero => rfl
      | succ q => exact absurd h.symm (Fin.succ_ne_zero _)
    | succ p =>
      induction q using Fin.cases with
      | zero => exact absurd h (Fin.succ_ne_zero _)
      | succ q => exact congrArg Fin.succ (g.2 (Fin.succ_injective _ h))⟩
  map_id j := by ext1; exact (shiftLabel l).map_id j.obj
  map_comp f g := by ext1; exact (shiftLabel l).map_comp f.1 g.1

variable {B Λ : Type (u + 1)} [Category.{u} B] (a : Λ → B) {K X S : SSet.{u + 1}}
  (r : K ⟶ nerve B)

/-- The simplices of `K` with tuples of maps to their images, with the injective maps alone. -/
abbrev injectiveTuples : (InjectiveSimplex Λ)ᵒᵖ ⥤ SSet.{u + 1} :=
  (wideSubcategoryInclusion (injectiveMaps Λ)).op ⋙ tupleSlices a r

/-- The underlying simplices. -/
abbrev injectiveTuplesBase : injectiveTuples a r ⟶ (Functor.const _).obj K where
  app j := (tupleSlicesBase a r).app (op j.unop.obj)
  naturality _ _ g := (tupleSlicesBase a r).naturality g.unop.1.op

variable {a r} {l : Λ} {σ : K ⟶ (nerveElements r (elementTuplesAt a (singleLabel l))).left}
  (hσ : σ ≫ (nerveElements r (elementTuplesAt a (singleLabel l))).hom = 𝟙 K)

/-- Dropping the prepended map. -/
theorem prepend_comp_succ (j : (LabelledSimplex Λ)ᵒᵖ) :
    (prepend a r l σ hσ).app j ≫ (tupleSlices a r).map ((shiftLabelSucc l).app j.unop).op =
      𝟙 _ := by
  ext ⟨n⟩ z
  obtain ⟨s, x, rfl⟩ := exists_elementsOverMk r z
  obtain ⟨y, hy⟩ := exists_section_mk a r l σ hσ s
  exact (congrArg ((elementsOverMap r _).left.app (op n))
    (prependAt_mk a r l σ hσ j.unop s x y hy)).trans (elementsOverMap_mk r _ s _)

/-- Keeping only the prepended map. -/
theorem prepend_comp_zero (j : (LabelledSimplex Λ)ᵒᵖ) :
    (prepend a r l σ hσ).app j ≫ (tupleSlices a r).map ((shiftLabelZero l).app j.unop).op =
      (tupleSlicesBase a r).app j ≫ σ := by
  ext ⟨n⟩ z
  obtain ⟨s, x, rfl⟩ := exists_elementsOverMk r z
  obtain ⟨y, hy⟩ := exists_section_mk a r l σ hσ s
  refine (congrArg ((elementsOverMap r _).left.app (op n))
    (prependAt_mk a r l σ hσ j.unop s x y hy)).trans ((elementsOverMap_mk r _ s _).trans ?_)
  refine Eq.trans ?_ ((congrArg (σ.app (op n)) (fst_elementsOverMk r s x)).trans hy).symm
  refine congrArg (elementsOverMk r _ s) (Subtype.ext (funext fun p => ?_))
  obtain rfl : p = 0 := Fin.eq_zero p
  rfl

/-- Prepending does not change the underlying simplex. -/
theorem prepend_comp_base (j : (LabelledSimplex Λ)ᵒᵖ) :
    (prepend a r l σ hσ).app j ≫ (tupleSlicesBase a r).app ((shiftLabel l).op.obj j) =
      (tupleSlicesBase a r).app j := by
  refine (Category.assoc _ _ _).trans ((congrArg (pullback.lift _ _ _ ≫ ·)
    (elementsOverPair_hom r _ _ _)).trans ((Category.assoc _ _ _).symm.trans ?_))
  exact (congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans (Category.id_comp _)

variable [Quasicategory S] {q : X ⟶ S}

include hσ in
/-- With a section, sections descend along the tuples and their injective maps. -/
theorem descends_injectiveTuples_of_section (hq : InnerFibration q) (v : K ⟶ S) :
    Descends q v (replacement.desc (injectiveTuplesBase a r)) :=
  replacement.descends_of_shift hq v _ (shiftInjective l)
    { app := fun j => ⟨(shiftLabelSucc l).app j.obj, Fin.succ_injective _⟩
      naturality := fun _ _ g => by ext1; exact (shiftLabelSucc l).naturality g.1 }
    (j₀ := ⟨singleLabel l⟩)
    { app := fun j => ⟨(shiftLabelZero l).app j.obj, fun p q _ => by
        rw [Fin.eq_zero p, Fin.eq_zero q]⟩
      naturality := fun _ _ g => by ext1; exact (shiftLabelZero l).naturality g.1 }
    { app := fun j => (prepend a r l σ hσ).app (op j.unop.obj)
      naturality := fun _ _ g => (prepend a r l σ hσ).naturality g.unop.1.op }
    σ hσ (fun j => prepend_comp_succ hσ (op j.unop.obj))
    (fun j => prepend_comp_zero hσ (op j.unop.obj)) fun j => prepend_comp_base hσ (op j.unop.obj)

variable [Quasicategory K] (a r)

omit [Quasicategory K] in
/-- The underlying simplices of tuples are over receiving vertices. -/
theorem range_desc_injectiveTuples_le :
    Subcomplex.range (replacement.desc (injectiveTuplesBase a r)) ≤
      InfinityCat.fullSubcomplex K (receivingVertices a r) := by
  have h : replacement.map (wideSubcategoryInclusion (injectiveMaps Λ)) (𝟙 (injectiveTuples a r)) ≫
      replacement.desc (tupleSlicesBase a r) = replacement.desc (injectiveTuplesBase a r) :=
    replacement.map_desc _ _ _ _ fun _ => Category.id_comp _
  rw [← h]
  refine le_trans ?_ (range_desc_tupleSlices_le a r)
  rintro n _ ⟨t, rfl⟩
  exact ⟨_, rfl⟩

/-- **CoCartesian sections over the receiving vertices descend along the tuples and their injective
maps.** -/
theorem descends_lift_injectiveTuples (hq : IsCoCartesianFibration q)
    (v : (InfinityCat.fullSubcomplex K (receivingVertices a r) : SSet.{u + 1}) ⟶ S) :
    Descends q v (Subcomplex.lift (replacement.desc (injectiveTuplesBase a r))
      (range_desc_injectiveTuples_le a r)) := by
  let W := InfinityCat.fullSubcomplex K (receivingVertices a r)
  refine MarkedPair.descends_of_forall_slice hq _ fun z => descends_toBase_lift _ _ _ _ hq.1 _ ?_
  obtain ⟨i, ⟨f⟩⟩ : z.1 ∈ receivingVertices a r := by simpa using z.2 (𝟙 _)
  let p : altSlice (const z : Δ[0] ⟶ (W : SSet.{u + 1})) ⟶ K := altSlice.forget _ ≫ W.ι
  obtain ⟨x, hx⟩ : ∃ x : (nerveElements r (elementTuplesAt a (singleLabel i))).left _⦋0⦌,
      (nerveElements r (elementTuplesAt a (singleLabel i))).hom.app _ x = z.1 :=
    ⟨elementsOverMk r _ z.1 ⟨fun _ => ⟨i, f⟩, fun _ => rfl⟩, fst_elementsOverMk r _ _⟩
  obtain ⟨τ, hτ⟩ := exists_lift_of_isStronglyInitial (leftFibrations_elementsOver r _) p
    (HomInitial.isStronglyInitial_identity z) x
    (hx.trans (congrArg Subtype.val (SSet.yonedaEquiv_const z)).symm)
  refine replacement.descends_toBase (ε' := injectiveTuplesBase a (p ≫ r)) p hq.1 _
    (Functor.whiskerLeft (wideSubcategoryInclusion (injectiveMaps Λ)).op
      (tupleSlicesMap a r p (p ≫ r) rfl))
    (fun j => tupleSlicesMap_base a r p _ rfl (op j.unop.obj)) ?_ ?_ ?_
  · intro j n s t hs ht
    refine elementsOver_ext (p ≫ r) ht ?_
    have h := fun w => ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.lift_snd (pullback.fst (p ≫ r) (nerveMap (CategoryOfElements.π
        ((elementTuples a).obj (op j.unop.obj)))) ≫ p) (pullback.snd _ _)
        ((Category.assoc _ _ _).trans pullback.condition)) n) w
    exact (h s).symm.trans ((congrArg _ hs).trans (h t))
  · rintro j ⟨n⟩ w y hy
    obtain ⟨s, x, rfl⟩ := exists_elementsOverMk r w
    obtain rfl : s = p.app (op n) y := (fst_elementsOverMk r s x).symm.trans hy
    refine ⟨elementsOverMk (p ≫ r) _ y x, ?_, fst_elementsOverMk (p ≫ r) y x⟩
    refine elementsOver_ext r ?_ ?_
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst
        (pullback.fst (p ≫ r) (nerveMap (CategoryOfElements.π
          ((elementTuples a).obj (op j.unop.obj)))) ≫ p)
        (pullback.snd _ _) ((Category.assoc _ _ _).trans pullback.condition)) (op n))
        (elementsOverMk (p ≫ r) _ y x) :).trans ?_
      exact (congrArg (p.app (op n)) (fst_elementsOverMk (p ≫ r) y x)).trans
        (fst_elementsOverMk r _ _).symm
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd
        (pullback.fst (p ≫ r) (nerveMap (CategoryOfElements.π
          ((elementTuples a).obj (op j.unop.obj)))) ≫ p)
        (pullback.snd _ _) ((Category.assoc _ _ _).trans pullback.condition)) (op n))
        (elementsOverMk (p ≫ r) _ y x) :).trans ?_
      exact (snd_elementsOverMk (p ≫ r) y x).trans (snd_elementsOverMk r _ _).symm
  · refine descends_injectiveTuples_of_section (r := p ≫ r) (l := i)
      (σ := pullback.lift (𝟙 _) (τ ≫ pullback.snd _ _) ?_) (pullback.lift_fst _ _ _) hq.1 _
    refine (Category.id_comp _).trans ((congrArg (· ≫ r) hτ.symm).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (τ ≫ ·) pullback.condition).trans
      (Category.assoc _ _ _).symm)

/-- **Descent along the tuples and their injective maps** when sections descend from the receiving
vertices. -/
theorem descends_injectiveTuples (hq : IsCoCartesianFibration q) (v : K ⟶ S)
    (h : Descends q v (InfinityCat.fullSubcomplex K (receivingVertices a r)).ι) :
    Descends q v (replacement.desc (injectiveTuplesBase a r)) := by
  have h' := MarkedPair.Descends.comp h (descends_lift_injectiveTuples a r hq
    ((InfinityCat.fullSubcomplex K (receivingVertices a r)).ι ≫ v))
  rwa [Subcomplex.lift_ι] at h'

end SatakeTheory.MainEquivalence

end
