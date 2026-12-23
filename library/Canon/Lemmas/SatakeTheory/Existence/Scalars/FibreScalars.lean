import Canon.InfinityCat.CorrespondenceFibre
import Canon.Lemmas.InfinityCat.CorrespondenceSimplex
import Canon.Lemmas.SatakeTheory.Existence.Scalars.ScalarMaps
import Canon.Lemmas.SatakeTheory.Existence.Scalars.SectionScalars

/-!
# Multiplication by scalars over a tuple with one position

The sections of the family of modules along a space are objects of the family on correspondences
over a tuple with one position.  Multiples of sections give multiples of these objects.

## Main results

* `SatakeTheory.ofSections_scale`
-/

universe u

open CategoryTheory Opposite Limits Simplicial MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry SSet LanglandsSpectral
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {k : Type u} [CommRing k]
  {W K : SSet.{u + 1}} {X : O} {r : Fin (π.obj X).card} (hr : ∀ s, s = r)
  (ω : W ⟶ nerve (Operation π)) (β : W ⟶ DGAlgebra k) (a : K ⟶ DGAlgebra k)
  (j : pullback (SSet.const (nerveEquiv.symm (Operation.identity X r)) :
    Δ[0] ⟶ nerve (Operation π)) ω ⟶ K)
  (hj : j ≫ a = pullback.snd _ _ ≫ β)

section Sections

variable {a} {d : SimplexCategoryᵒᵖ}
  (x : (underlying (coCartesianSectionsProj (moduleFamilyProj k) (a ▷ NFin.{u + 1})) :
    SSet.{u + 1}).obj d) (G : ComposableArrows (ScaledSet.{u + 1} k) d.unop.len)

/-- The modules of a simplex of sections. -/
theorem whiskerLeft_sectionsEvaluation :
    K ◁ SSet.yonedaEquiv.symm x ≫ sectionsEvaluation (moduleFamilyProj k) a =
      moduleFamilyOf (SSet.yonedaEquiv.symm x.1) :=
  (moduleFamilyOf_comp _ (underlying (coCartesianSectionsProj _ _)).ι).symm.trans
    (congrArg moduleFamilyOf (SSet.yonedaEquiv_symm_comp _ _))

variable {x G}

/-- Scalars for a simplex of sections belong to the positions of its modules. -/
theorem sectionsEvaluation_toNFin (hG : G ⋙ ScaledSet.forget k =
    ((underlying _).ι ≫ coCartesianSectionsProj (moduleFamilyProj k) _).app d x) :
    (snd K _ ≫ SSet.yonedaEquiv.symm (show (nerve (ScaledSet.{u + 1} k) :
        SSet.{u + 1}).obj (op d.unop) from G)) ≫ ScaledSet.toNFin k =
      (K ◁ SSet.yonedaEquiv.symm x ≫ sectionsEvaluation (moduleFamilyProj k) a) ≫
        moduleFamilyToNFin k :=
  (moduleFamilyOf_toNFin _ _ (yonedaEquiv_symm_toNFin hG)).trans
    (congrArg (· ≫ moduleFamilyToNFin k) (whiskerLeft_sectionsEvaluation x).symm)

/-- The modules of a multiple of a simplex of sections. -/
theorem whiskerLeft_scale (hG) :
    K ◁ SSet.yonedaEquiv.symm (((sectionScaling a).onFibre (NFin.pt 1)).scale x G hG) ≫
        sectionsEvaluation (moduleFamilyProj k) a =
      scaledMap (K ◁ SSet.yonedaEquiv.symm x ≫ sectionsEvaluation (moduleFamilyProj k) a)
        (snd _ _ ≫ SSet.yonedaEquiv.symm _) (sectionsEvaluation_toNFin hG) := by
  refine (whiskerLeft_sectionsEvaluation _).trans
    ((congrArg moduleFamilyOf (SSet.yonedaEquiv.symm_apply_apply _)).trans
      ((moduleFamilyOf_scaledSections _ _ (yonedaEquiv_symm_toNFin hG)).trans ?_))
  exact scaledMap_congr _ _ _ (sectionsEvaluation_toNFin hG)
    (whiskerLeft_sectionsEvaluation x).symm rfl

end Sections

/-- A scalar at a single position, read at a single position. -/
theorem extendScalars_single {K : Type*} [CommMonoid K] {p q : ℕ} (hp : p = 1) (hq : q = 1)
    (c : Fin p → K) {f : Fin q → ℕ} (hf : ∀ b, f b = 0) :
    extendScalars c = extendScalars fun b => extendScalars c (f b) := by
  subst hp hq
  funext n
  by_cases h : n < 1
  · obtain rfl : n = 0 := Nat.lt_one_iff.1 h
    exact (congrArg (extendScalars c) (hf 0)).symm.trans
      (extendScalars_val (fun b => extendScalars c (f b)) (0 : Fin 1)).symm
  · rw [extendScalars, extendScalars, dif_neg h, dif_neg h]

/-- One scalar at as many positions. -/
theorem extendScalars_congr {K : Type*} [CommMonoid K] {p q : ℕ} (h : p = q) (c : K) :
    extendScalars (fun _ : Fin p => c) = extendScalars fun _ : Fin q => c := by
  subst h
  rfl

include hr in
/-- A tuple with one position. -/
theorem card_eq_one : (π.obj X).card = 1 :=
  le_antisymm (Fin.subsingleton_iff_le_one.1 ⟨fun s t => (hr s).trans (hr t).symm⟩) r.pos

/-- **Multiples of sections** are multiples of their objects. -/
theorem ofSections_scale {d : SimplexCategoryᵒᵖ}
    (x : (underlying (coCartesianSectionsProj (moduleFamilyProj k) (a ▷ NFin.{u + 1})) :
      SSet.{u + 1}).obj d) (G : ComposableArrows (ScaledSet.{u + 1} k) d.unop.len) (hG) (hG') :
    (correspondenceFamily.ofSections hr ω β (moduleFamilyProj k) a j hj).app d
        (((sectionScaling a).onFibre (NFin.pt 1)).scale x G hG) =
      (familyScaling ω β).scale
        ((correspondenceFamily.ofSections hr ω β (moduleFamilyProj k) a j hj).app d x) G hG' := by
  refine CorrespondenceSimplex.mk_congr ?_ _ _
  refine (congrArg (partPoints.toSpace hr ω j d.unop.len ≫ ·) (whiskerLeft_scale hG)).trans ?_
  refine (comp_scaledMap _ _ _ (partPoints.toSpace hr ω j d.unop.len)
    ((Category.assoc _ _ _).trans ((congrArg (partPoints.toSpace hr ω j d.unop.len ≫ ·)
      (sectionsEvaluation_toNFin hG)).trans (Category.assoc _ _ _).symm))).symm.trans ?_
  refine scaledMap_ext _ _ _ (leafScalarsMap_toNFin hG'
    (isCorrespondenceSection_sectionsToSimplex hr ω β _ a j hj x).1) fun {d'} e {i i'} hij => ?_
  let F : ComposableArrows (SubOperation π (constChain X d.unop.len)) d'.unop.len :=
    (pullback.fst _ ω).app d' e
  refine extendScalars_single (q := (F.obj i'.down).leaves.card) ?_ ?_
    (G.map (homOfLE (F.map (homOfLE (show i.down ≤ i'.down from hij))).level_le)).scalar
    (f := fun b => (F.obj i'.down).leaves.orderEmbOfFin rfl b) fun b => ?_
  · exact (congrArg (fun H : ComposableArrows FinPtd.{u + 1} d.unop.len =>
      (H.obj (F.obj i'.down).level).card) hG').trans (card_eq_one hr)
  · exact (congrArg Finset.card (SubOperation.leaves_constChain hr _)).trans
      (Finset.card_singleton r)
  · exact Nat.lt_one_iff.1 (((F.obj i'.down).leaves.orderEmbOfFin rfl b).2.trans_eq
      (card_eq_one hr))

/-- The positions of the objects of sections. -/
theorem ofSections_toNFin :
    correspondenceFamily.ofSections hr ω β (moduleFamilyProj k) a j hj ≫
        correspondenceFamily.proj ω β (moduleFamilyProj k) ≫ nerveMap π =
      (underlying (coCartesianSectionsProj (moduleFamilyProj k) (a ▷ NFin.{u + 1}))).ι ≫
        coCartesianSectionsProj (moduleFamilyProj k) _ := by
  have h : (ComposableArrows.mk₀ X ⋙ π : ComposableArrows FinPtd.{u + 1} 0) = NFin.pt 1 :=
    ComposableArrows.ext₀ (congrArg FinPtd.of (card_eq_one hr))
  refine Eq.trans ?_ (fibre_ι_comp _ _).symm
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  exact congrArg ((nerve FinPtd.{u + 1}).map (d.unop.const ⦋0⦌ 0).op) h

/-- **Multiplication of sections by a scalar** is that of their objects. -/
theorem map_ofSections_sectionScalar (M : ((truncation 2).obj (underlying (coCartesianSectionsProj
      (moduleFamilyProj k) (a ▷ NFin.{u + 1})) : SSet.{u + 1})).HomotopyCategory) (c : k) :
    (mapHomotopyCategory ((truncation 2).map (correspondenceFamily.ofSections hr ω β
      (moduleFamilyProj k) a j hj))).map (sectionScalar M c) =
        scalarMap ((mapHomotopyCategory ((truncation 2).map (correspondenceFamily.ofSections hr ω β
          (moduleFamilyProj k) a j hj))).obj M) fun _ => c :=
  Scaling.map_scalarMap _ (familyScaling ω β) (ofSections_toNFin hr ω β a j hj)
    (fun e G hG hG' => ofSections_scale hr ω β a j hj e G hG hG') M
    (extendScalars_congr (congrArg (fun f => FinPtd.card (nerveEquiv (f.app (op ⦋0⦌) M.as.as)))
      (ofSections_toNFin hr ω β a j hj).symm) c)

end SatakeTheory

end
