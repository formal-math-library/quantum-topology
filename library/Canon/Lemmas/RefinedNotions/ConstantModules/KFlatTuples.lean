import Canon.Lemmas.RefinedNotions.ConstantModules.Constants
import Canon.Lemmas.RefinedNotions.ConstantModules.Operators
import Canon.Lemmas.RefinedNotions.ConstantModules.SingleComplexes
import Canon.Lemmas.RefinedNotions.ConstantModules.TensorMaps
import Canon.Lemmas.SatakeTheory.DeRhamLine.UniversalTensor
import Canon.Lemmas.SatakeTheory.ForgetfulFunctor.SemifreeComplex

/-!
# Tuples of semifree complexes as tuples of K-flat complexes

A semifree complex of modules over a commutative algebra is K-flat, and a multilinear map of
complexes is a map out of their tensor product.  So tuples of semifree complexes with multilinear
maps are tuples in the symmetric monoidal category of K-flat complexes.  Universal multilinear maps
are tensor products.

## Main definitions and results

* `RefinedNotions.ConstantModules.toKFlatTuples A`: the functor on tuples;
* `RefinedNotions.ConstantModules.isUniversalArrow_toKFlatTuples_map`: it keeps tensor products;
* `RefinedNotions.ConstantModules.toKFlatTuples_semifreeSingle`: on single complexes it is the
  inclusion.
-/

universe u

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.Operators DerivedGeometry DGModule
open ComplementaryLemmas ComplementaryLemmas.OperatorNerve ComplementaryLemmas.TensorComplexes SatakeTheory

noncomputable section

namespace RefinedNotions.ConstantModules

attribute [local instance] complexSymmetric

variable {k : Type u} [CommRing k]

section Positions

/-- The list of the positions over one position is increasing. -/
theorem pairwise_fibreList {n m : ℕ} (f : FinPointed.of n ⟶ FinPointed.of m) (j : Fin m) :
    (FinPointed.fibreList f j).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange n).filter _

/-- The set of the positions over one position consists of the members of the list. -/
theorem mem_fibre_iff {n m : FinPtd.{u}} (f : n ⟶ m) (j : Fin m.card) (a : Fin n.card) :
    a ∈ Koszul.fibre f j ↔ a ∈ FinPointed.fibreList (FinPtd.toFinPointed.map f) j :=
  Koszul.mem_fibre.trans (mem_fibreList (f := FinPtd.toFinPointed.map f)).symm

/-- Only the position itself lies over it along the identity. -/
theorem fibreList_id {n : ℕ} (j : Fin n) :
    FinPointed.fibreList (𝟙 (FinPointed.of n)) j = [j] :=
  List.perm_singleton.1 ((List.perm_ext_iff_of_nodup (nodup_fibreList _ _)
    (List.nodup_singleton j)).2 fun _ => (mem_fibreList (f := 𝟙 _)).trans
      (Option.some_inj.trans List.mem_singleton.symm))

end Positions

/-- A map of dg modules on the elements of the complexes of their pieces. -/
theorem onElements_degreeCochainMap {A : Type u} [CommRing A] [Algebra k A]
    {M N : DGModule (CommDGAlgCat.ofAlgebra k A).obj} (f : M ⟶ N) (z : M.carrier) :
    onElements (degreeCochainMap f) ((toElements M).toLinearMap z) =
      (toElements N).toLinearMap (f.toLinearMap z) :=
  (ofComplexMap_apply_eq_onElements _ _).symm.trans
    (congrArg (fun g : M ⟶ ofComplex k (degreeCochain N) => g.toLinearMap z)
      (comp_ofComplexIso_inv f).symm)

variable {A : CommAlgCat.{u} k} {X Y Z : SemifreeOperators (CommDGAlgCat.ofAlgebra k A)}

section Tuple

variable (X)

/-- A tuple of semifree complexes, as a tuple of K-flat complexes. -/
abbrev kFlatTuple : SymmetricOperators (kFlat A).FullSubcategory :=
  ⟨X.index.card, fun a => (semifreeToKFlat A).obj (X.obj a)⟩

/-- The tensor product of elements of the members of a tuple. -/
abbrev tensorElement (x : ∀ a, (X.toModuleTuple.obj a).Homog) (l : List (Fin X.index.card)) :
    Elements (listTensor (kFlatTuple X).obj l).obj :=
  pureAt (P := kFlat A) (fun a => ((kFlatTuple X).obj a).property) x l

end Tuple

/-- Maps out of a tuple are equal if they are on the tensor products of elements. -/
theorem hom_ext_of_tensorElement {T : SymmetricOperators (kFlat A).FullSubcategory}
    {f g : kFlatTuple X ⟶ T} (h : f.base = g.base)
    (h' : ∀ j x, onElements (f.comp j).hom (tensorElement X x (FinPointed.fibreList f.base j)) =
      onElements (g.comp j).hom (tensorElement X x (FinPointed.fibreList g.base j))) : f = g := by
  obtain ⟨b, u⟩ := f
  obtain ⟨b', v⟩ := g
  obtain rfl : b = b' := h
  refine SymmetricOperators.Hom.ext rfl (heq_of_eq (funext fun j => ObjectProperty.hom_ext _ ?_))
  refine (bijective_ofComplexMap (k := k)).1 (DGModule.hom_ext fun z => ?_)
  have h := hom_ext_pureAt (hM := fun a => ((kFlatTuple X).obj a).property) (nodup_fibreList b j)
    (h := onElements (u j).hom) (h' := onElements (v j).hom) (h' j)
  exact (ofComplexMap_apply_eq_onElements _ z).trans ((LinearMap.congr_fun h z).trans
    (ofComplexMap_apply_eq_onElements _ z).symm)

/-- The components of a map of tuples are maps out of the tensor products. -/
theorem exists_component (F : X ⟶ Y) (j : Fin Y.index.card) :
    ∃ u : fibreTensor (FinPtd.toFinPointed.map F.1.indexHom) (kFlatTuple X).obj j ⟶
      (kFlatTuple Y).obj j, ∀ x, onElements u.hom (tensorElement X x
        (FinPointed.fibreList (FinPtd.toFinPointed.map F.1.indexHom) j)) =
          (toElements (Y.toModuleTuple.obj j)).toLinearMap ((F.1.maps j).toFun x) := by
  obtain ⟨⟨φ, α, f⟩, hφ⟩ := F
  obtain rfl : φ = 𝟙 _ := hφ
  obtain ⟨h, hh, -⟩ := existsUnique_comp_pureMap (P := kFlat A)
    (hM := fun a => ((kFlatTuple X).obj a).property)
      (pairwise_fibreList (FinPtd.toFinPointed.map α) j) (mem_fibre_iff α j) (f j)
  obtain ⟨u, hu⟩ := (bijective_ofComplexMap (k := k)).2 (h ≫ toElements _)
  refine ⟨ObjectProperty.homMk u, fun x => (ofComplexMap_apply_eq_onElements u _).symm.trans ?_⟩
  exact (congrArg (fun g : ofComplex k _ ⟶ ofComplex k _ => g.toLinearMap _) hu).trans
    (congrArg (toElements _).toLinearMap (hh x))

/-- A map of tuples of semifree complexes, as a map of tuples of K-flat complexes. -/
def kFlatMap (F : X ⟶ Y) : kFlatTuple X ⟶ kFlatTuple Y :=
  ⟨FinPtd.toFinPointed.map F.1.indexHom, fun j => (exists_component F j).choose⟩

/-- Its values on the tensor products of elements are those of the multilinear maps. -/
theorem onElements_kFlatMap (F : X ⟶ Y) (j : Fin Y.index.card)
    (x : ∀ a, (X.toModuleTuple.obj a).Homog) : onElements ((kFlatMap F).comp j).hom
      (tensorElement X x (FinPointed.fibreList (kFlatMap F).base j)) =
        (toElements (Y.toModuleTuple.obj j)).toLinearMap ((F.1.maps j).toFun x) :=
  (exists_component F j).choose_spec x

variable (X) in
/-- The identity of a tuple. -/
theorem kFlatMap_id : kFlatMap (𝟙 X) = 𝟙 (kFlatTuple X) :=
  hom_ext_of_tensorElement (FinPtd.toFinPointed.map_id _) fun j x =>
    (onElements_kFlatMap (𝟙 X) j x).trans (onElements_listTensorSingletonHom
      (K := (kFlatTuple X).obj) (x := fun a => (toElements _).toLinearMap (x a).val)
        (fibreList_id j)).symm

/-- A composite of maps of tuples. -/
theorem kFlatMap_comp (F : X ⟶ Y) (G : Y ⟶ Z) : kFlatMap (F ≫ G) = kFlatMap F ≫ kFlatMap G := by
  refine hom_ext_of_tensorElement (FinPtd.toFinPointed.map_comp _ _) fun j x => ?_
  refine (onElements_kFlatMap (F ≫ G) j x).trans (Eq.symm ?_)
  have h₁ := onElements_regroup (kFlatMap F).base (kFlatMap G).base (K := (kFlatTuple X).obj)
    (d := fun a => (x a).degree) (fun a => (toElements (X.toModuleTuple.obj a)).map_mem (x a).mem) j
  have h₂ : pureTensor (kFlatTuple Y).obj (fun i => onElements ((kFlatMap F).comp i).hom
      (tensorElement X x (FinPointed.fibreList (kFlatMap F).base i))) = tensorElement Y
        (MultilinearMap.values F.1.maps x) :=
    congrArg _ (funext fun i => onElements_kFlatMap F i x)
  refine (onElements_comp _ _ _).trans ((congrArg _ h₁).trans ((onElements_comp _ _ _).trans ?_))
  rw [map_zsmul, map_zsmul]
  exact (congrArg _ ((congrArg _ ((onElements_listTensorMap _ _).trans (congrFun h₂ _))).trans
    (onElements_kFlatMap G j _))).trans (map_zsmul _ _ _).symm

variable (A) in
/-- Tuples of semifree complexes with multilinear maps, as tuples of K-flat complexes with maps out
of tensor products. -/
def toKFlatTuples : SemifreeOperators (CommDGAlgCat.ofAlgebra k A) ⥤
    SymmetricOperators (kFlat A).FullSubcategory where
  obj := kFlatTuple
  map := kFlatMap
  map_id := kFlatMap_id
  map_comp := kFlatMap_comp

variable (A) in
/-- The functor keeps the positions. -/
theorem toKFlatTuples_comp_positions : toKFlatTuples A ⋙ positions (kFlat A).FullSubcategory =
    SemifreeOperators.toFinPtd (CommDGAlgCat.ofAlgebra k A) :=
  rfl

/-- The components of a map through which all multilinear maps factor are invertible. -/
theorem isIso_comp_kFlatMap (F : X ⟶ Y) (hF : ModuleTuple.IsLevelLift F.1)
    (j : Fin Y.index.card) : IsIso ((kFlatMap F).comp j) := by
  let R := CommDGAlgCat.ofAlgebra k A
  let N : Fin Y.index.card → DGModule R.obj := fun j => (Y.obj j).toDGModule
  let T : Fin Y.index.card → DGModule R.obj := fun j =>
    ofComplex k (fibreTensor (kFlatMap F).base (kFlatTuple X).obj j).obj
  let τ : X.toModuleTuple ⟶ ⟨R, Y.index, T⟩ := ⟨𝟙 R, F.1.indexHom, fun j =>
    pureMap (P := kFlat A) (fun a => ((kFlatTuple X).obj a).property)
      (pairwise_fibreList (kFlatMap F).base j) (mem_fibre_iff F.1.indexHom j)⟩
  let L : ∀ j, T j ⟶ N j := fun j =>
    ofComplexMap k ((kFlatMap F).comp j).hom ≫ (ofComplexIso (N j)).hom
  have h₀ : ∀ j x, (L j).toLinearMap ((τ.maps j).toFun x) = (F.1.maps j).toFun x := fun j x =>
    (congrArg (ofComplexIso (N j)).hom.toLinearMap ((ofComplexMap_apply_eq_onElements _ _).trans
      (onElements_kFlatMap F j x))).trans (congrArg
        (fun h : N j ⟶ N j => h.toLinearMap ((F.1.maps j).toFun x)) (ofComplexIso (N j)).inv_hom_id)
  have h₁ : τ ≫ familyHom L = F.1 := ModuleTuple.Hom.ext (F.2.trans (Category.comp_id _).symm).symm
    (Category.comp_id _) fun j x => (comp_familyHom_maps τ L j x).trans (h₀ j x)
  obtain ⟨H, ⟨hA, hI, hH⟩, -⟩ := hF ⟨R, Y.index, T⟩ (𝟙 R) (𝟙 _) τ
    (F.2.symm.trans (Category.comp_id _).symm) (Category.comp_id _).symm
  obtain ⟨g, rfl⟩ := exists_eq_familyHom H hA hI
  have h₂ : (fun j => g j ≫ L j) = fun j => 𝟙 (N j) := familyHom_injective (by
    refine (familyHom_comp g L).symm.trans (Eq.trans ?_ familyHom_id.symm)
    exact (hF Y.toModuleTuple (𝟙 R) (𝟙 _) F.1 (Category.comp_id _).symm
      (Category.comp_id _).symm).unique ⟨Category.comp_id _, Category.comp_id _,
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ familyHom L) hH).trans h₁)⟩
          ⟨rfl, rfl, Category.comp_id _⟩)
  have h₃ : L j ≫ g j = 𝟙 (T j) := by
    refine (existsUnique_comp_pureMap (P := kFlat A) (pairwise_fibreList (kFlatMap F).base j)
      (mem_fibre_iff F.1.indexHom j) (τ.maps j)).unique (fun x => ?_) fun x => rfl
    exact (congrArg (g j).toLinearMap (h₀ j x)).trans ((comp_familyHom_maps F.1 g j x).symm.trans
      (congrArg (fun G : X.toModuleTuple ⟶ ⟨R, Y.index, T⟩ => (G.maps j).toFun x) hH))
  have h₄ : IsIso (L j) := ⟨g j, h₃, congrFun h₂ j⟩
  have h₅ : IsIso (ofComplexMap k ((kFlatMap F).comp j).hom) :=
    @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ (ofComplexIso (N j)).isIso_hom h₄
  have : IsIso ((kFlat A).ι.map ((kFlatMap F).comp j)) :=
    isIso_of_isIso_ofComplexMap k ((kFlatMap F).comp j).hom
  exact isIso_of_reflects_iso _ (kFlat A).ι

/-- **Tensor products of semifree complexes are tensor products of K-flat complexes.** -/
theorem isUniversalArrow_toKFlatTuples_map (F : X ⟶ Y)
    (hF : IsUniversalArrow (SemifreeOperators.toFinPtd _) F) :
    IsUniversalArrow (positions _) ((toKFlatTuples A).map F) :=
  have h := isIso_comp_kFlatMap F (isLevelLift_of_isUniversalArrow F hF)
  isUniversalArrow_of_isCocartesianOver (isCocartesianOver_of_iso
    (fun j => @asIso _ _ _ _ ((kFlatMap F).comp j) (h j)) fun _ => rfl)

/-- On single complexes the functor is the inclusion of the semifree complexes. -/
theorem toKFlatTuples_semifreeSingle {M N : SemifreeModuleCat (CommDGAlgCat.ofAlgebra k A).obj}
    (f : M ⟶ N) : (toKFlatTuples A).map ((semifreeSingle _).map f) =
      (singleTuple _).map ((semifreeToKFlat A).map f) := by
  refine hom_ext_of_tensorElement (FinPtd.toFinPointed.map_id _) fun j x => ?_
  refine (onElements_kFlatMap ((semifreeSingle _).map f) j x).trans (Eq.symm ?_)
  exact (onElements_comp _ _ _).trans ((congrArg _ (onElements_listTensorSingletonHom
    (fibreList_id j))).trans (onElements_degreeCochainMap f.hom (x j).val))

end RefinedNotions.ConstantModules

end
