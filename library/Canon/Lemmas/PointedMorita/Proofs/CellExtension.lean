import Canon.Lemmas.PointedMorita.EuclideanAlgebras
import Canon.Lemmas.PointedMorita.Proofs.BasicOpens
import Canon.Lemmas.PointedMorita.Proofs.BoxAlgebras
import Canon.Lemmas.PointedMorita.Proofs.SameLabelMaps
import Canon.Lemmas.PointedMorita.StratifiedGrids

/-!
# Constructible factorization algebras from algebras on families of cells

Let `ℝⁿ` be stratified by hyperplanes perpendicular to the axes.  An algebra on the families of
basic cells gives values on the aligned families of basic boxes.  These extend to all tuples of
basic boxes, and from there to a factorization algebra on `ℝⁿ`, which is constructible.

## Main definitions

* `FactorizationHomology.boxPartIso`: families of open boxes as a part of the families of open
  subsets.

## Main results

* `FactorizationHomology.Stratification.exists_constructible_of_cells`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat Opposite TopologicalSpace Limits

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

/-- A box inside a basic box has the same labels if it meets the hyperplanes that the basic box
meets. -/
theorem RnBox.SameLabels.of_le {K : Fin n → SimplexCategory} {s : ∀ d, Fin (K d).len → ℝ}
    {b c : RnBox n} (hc : c.IsBasic s) (h : b ≤ c) (hbc : ∀ d i, s d i ∈ Set.Ioo (c.lo d) (c.hi d) →
      ∃ j, s d j ∈ Set.Ioo (b.lo d) (b.hi d)) : b.SameLabels s c := by
  have key (d i) (hi : s d i ∈ Set.Ioo (c.lo d) (c.hi d)) : s d i ∈ Set.Ioo (b.lo d) (b.hi d) := by
    obtain ⟨j, hj⟩ := hbc d i hi
    exact RnBox.isBasic_iff.1 hc d i j hi ⟨(h d).1.trans_lt hj.1, hj.2.trans_le (h d).2⟩ ▸ hj
  have hlt d := b.lo_lt_hi d
  refine fun d => ⟨Fin.ext (congrArg Finset.card (Finset.filter_congr (s := Finset.univ)
      (p := (s d · ≤ b.lo d)) (q := (s d · ≤ c.lo d)) fun i _ => ⟨fun hi => not_lt.1 fun hi' => ?_,
        fun hi => hi.trans (h d).1⟩)),
    Fin.ext (congrArg Finset.card (Finset.filter_congr (s := Finset.univ) (p := (s d · < b.hi d))
      (q := (s d · < c.hi d)) fun i _ => ⟨fun hi => hi.trans_le (h d).2,
        fun hi => not_le.1 fun hi' => ?_⟩))⟩
  · exact (key d i ⟨hi', (hi.trans_lt (hlt d)).trans_le (h d).2⟩).1.not_ge hi
  · exact (key d i ⟨(h d).1.trans_lt ((hlt d).trans_le hi'), hi⟩).2.not_ge hi'

namespace BoxTuple

/-- The boxes of a family of open boxes do not depend on the property that gives them. -/
theorem boxesOf_obj_eq {Q Q' : ObjectProperty (BoxTuple n)} {U : OpenFam (ULift.{u} (Fin n → ℝ))}
    (h : opensWith Q U) (h' : opensWith Q' U) :
    ((boxesOf Q).obj ⟨U, h⟩).obj = ((boxesOf Q').obj ⟨U, h'⟩).obj :=
  of_choose (Q' := (· = _)) h ⟨_, h'.choose_spec.1, rfl⟩

/-- Families of boxes with a property as families of open subsets. -/
def toOpensWith (Q : ObjectProperty (BoxTuple n)) :
    Q.FullSubcategory ⥤ (opensWith.{u} Q).FullSubcategory :=
  ObjectProperty.lift _ (Q.ι ⋙ toOpenFam n) fun T => ⟨T.obj.box, fun _ => rfl, T.property⟩

/-- A family of boxes is the family of boxes of its open subsets. -/
theorem boxesOf_toOpensWith {Q : ObjectProperty (BoxTuple n)} (T : Q.FullSubcategory) :
    (boxesOf.{u} Q).obj ((toOpensWith Q).obj T) = T :=
  ObjectProperty.FullSubcategory.ext (of_choose (Q' := (· = _)) _ ⟨T.obj.box, fun _ => rfl, rfl⟩)

end BoxTuple

/-- The nerve of the families of open boxes of `L` is the part of the nerve of the families of open
subsets on the families of boxes of `L`. -/
def boxPartIso (L : Set (RnBox n)) :
    nerve (BoxTuple.opensWith.{u} (BoxTuple.allIn L)).FullSubcategory ≅ boxPart.{u} L where
  hom := Subcomplex.lift (nerveMap (ObjectProperty.ι _)) (by
    rintro d _ ⟨x, rfl⟩ i
    let U := (x : ComposableArrows (BoxTuple.opensWith (BoxTuple.allIn L)).FullSubcategory _).obj i
    exact ⟨(BoxTuple.boxesOf _).obj U, ComposableArrows.ext₀
      (congrArg (OpenFam.mk U.obj.card) (funext U.property.choose_spec.1)).symm⟩)
  inv := {
    app d := ↾fun x => (ObjectProperty.lift _ (x.1 : ComposableArrows _ _) fun i => by
      obtain ⟨T, hT⟩ := x.2 i
      exact (congrArg (fun v : ComposableArrows _ 0 => BoxTuple.opensWith (BoxTuple.allIn L)
        (v.obj 0)) hT).mpr ((BoxTuple.toOpensWith _).obj T).property : ComposableArrows _ _) }

theorem boxPartIso_inv_selectionEdge {L : Set (RnBox n)} {U V : (BoxTuple.allIn L).FullSubcategory}
    (f : U ⟶ V) : (boxPartIso L).inv.app _ (selectionEdge.{u} f) =
      ComposableArrows.mk₁ ((BoxTuple.toOpensWith _).map f) :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

namespace Stratification

variable {m : ℕ} (X : Stratification n m) {𝒯 : Set (Set (Fin n))} (h𝒯 : ∀ d, {d} ∈ 𝒯)
  {C : SymmetricMonoidalInfinityCategory.{u + 1}} (hC : IsGood C.proj)
  {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {U : V ⟶ C.total} (h : IsPointedObjects C.proj q U)
  {M : nerve (CellFamily.IsBasic.{u + 1} (K := X.shape)).FullSubcategory ⟶ V}
  (hM : CellFamily.IsAlgebra q M)

include h𝒯 hC h hM

/-- **Algebras on the families of basic cells come from constructible factorization algebras**, also
with pointings. -/
theorem exists_constructible_of_cells :
    ∃ F : nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) ⟶ V, IsOperadMap (OpenFam.proj _) q F ∧
      X.IsEuclideanConstructible 𝒯 C (F ≫ U) ∧ AreNaturallyEquivalentOver q
        (nerveMap (BoxTuple.opensWith (BoxTuple.IsAligned ⊓ BoxTuple.IsBasic X.cut)).ι ≫ F)
        (nerveMap (basicCellsOfOpens X.cut) ≫ M) := by
  have := h.1
  let B := BoxTuple.allIn X.basicBoxes
  let A := BoxTuple.IsAligned ⊓ BoxTuple.IsBasic (K := X.shape) X.cut
  let e : (BoxTuple.opensWith.{u + 1} B).FullSubcategory ⥤ BoxTuple n := BoxTuple.boxesOf B ⋙ B.ι
  have he (T : B.FullSubcategory) : e.obj ((BoxTuple.toOpensWith B).obj T) = T.obj :=
    congrArg B.ι.obj (BoxTuple.boxesOf_toOpensWith T)
  have he' (T) (hT : BoxTuple.IsBasic (K := X.shape) X.cut T) : ∃ b, e.obj b = T := ⟨_, he ⟨T, hT⟩⟩
  have hb b : BoxTuple.IsBasic (K := X.shape) X.cut (e.obj b) :=
    ((BoxTuple.boxesOf B).obj b).property
  obtain ⟨F, hF, hFM⟩ := BoxTuple.exists_isOperadMap_of_aligned e hb he' hM
  -- maps that forget some boxes and keep the labels of the others
  have hl {W W' : B.FullSubcategory} (f : W ⟶ W') (hf : ∀ j, ∃! i, f.hom.1 i = some j)
      (hl : ∀ i j, f.hom.1 i = some j →
        (W.obj.box i).SameLabels (K := X.shape) X.cut (W'.obj.box j)) :
      IsCoCartesianEdge C.proj ((F ≫ U).app _ ((boxPartIso _).inv.app _ (selectionEdge f))) := by
    rw [boxPartIso_inv_selectionEdge]
    have hbox (T : B.FullSubcategory) (i) :
        (e.obj ((BoxTuple.toOpensWith B).obj T)).box i = T.obj.box i :=
      congrFun (eq_of_heq (Sigma.mk.inj (he T)).2) i
    refine h.2.1.2 _ (BoxTuple.isCoCartesianEdge_of_sameLabels hb he' hF hFM _ hf fun i j hij => ?_)
    rw [hbox, hbox]
    exact hl i j hij
  obtain ⟨F₀, hF₀, e₀⟩ := X.exists_constructible_of_boxes 𝒯 hC (boxPartIso _) (F ≫ U)
    ((Category.assoc _ _ _).trans ((congrArg (F ≫ ·) h.2.1.1).trans (hF.1.trans rfl)))
    (fun _ _ f hf => hl f hf.1 fun i j hij d => hf.2 i j hij ▸ ⟨rfl, rfl⟩) fun W W' f hf => by
      obtain ⟨⟨σ, hσ⟩, hf⟩ := hf
      refine hl f (fun j => ⟨σ.symm j, by simp [hσ], fun i hi =>
        σ.eq_symm_apply.2 (Option.some_injective _ ((hσ i).symm.trans hi))⟩) fun i j hij =>
          .of_le (W'.property j) (f.hom.2.1 i j hij) fun d i' hi' => ?_
      obtain ⟨t, ht, ht'⟩ := hf i j hij {d} (h𝒯 d) (fun d' hd' => by
        obtain rfl : d' = d := hd'
        exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i'), hi'⟩) d rfl
      obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 ht
      exact ⟨j', ht'⟩
  obtain ⟨F', hF', rfl, -⟩ := h.exists_isOperadMap_lift C.isSymmetricMonoidal hF₀.1.1
  -- the values on aligned families
  let ι' : (BoxTuple.opensWith.{u + 1} A).FullSubcategory ⥤
      (BoxTuple.opensWith B).FullSubcategory :=
    ObjectProperty.ιOfLE (BoxTuple.opensWith_mono inf_le_right)
  have key : nerveMap ι' ≫ F = nerveMap (basicCellsOfOpens X.cut) ≫ M := by
    have hA (W : (BoxTuple.opensWith A).FullSubcategory) :=
      BoxTuple.boxesOf_obj_eq (ι'.obj W).property (BoxTuple.opensWith_mono inf_le_left _ W.property)
    let j : (BoxTuple.opensWith A).FullSubcategory ⥤
        (BoxTuple.IsAligned.inverseImage e).FullSubcategory :=
      ObjectProperty.lift _ ι' fun W =>
        (congrArg BoxTuple.IsAligned (hA W)).mpr (ObjectProperty.FullSubcategory.property _)
    have hj : j ⋙ BoxTuple.alignedCells e hb = basicCellsOfOpens X.cut :=
      functor_eq_of_comp_eq (ObjectProperty.ι _ ⋙ CellFamily.index _) (fun W =>
        ObjectProperty.FullSubcategory.ext (congrArg (BoxTuple.toCellFamily X.cut).obj
          (ObjectProperty.FullSubcategory.ext (hA W)))) rfl
    rw [← hj]
    exact congrArg (nerveMap j ≫ ·) hFM
  refine ⟨F', hF', hF₀, h.areNaturallyEquivalentOver_of_forget C.isSymmetricMonoidal
    (IsInitial.isInitialOfObj (ObjectProperty.ι _) ⟨_, Fin.elim0, fun a => a.elim0,
      ⟨fun a => a.elim0, fun a => a.elim0⟩, fun a => a.elim0⟩ (openFamInitial _))
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hF'.1 _) _).trans rfl) ?_⟩
  have := e₀.precomp_of_quasicategory (nerveMap ι')
  rwa [← Category.assoc (nerveMap ι') F, key] at this

end Stratification

end FactorizationHomology
