/-
The erasure of a vertex of a cell decomposition, in terms of bundles of strands.
-/
import Canon.Lemmas.StringNet.BundleWord
import Mathlib.LinearAlgebra.PiTensorProduct.Dual

/-!
# The erasure of a vertex and bundles of strands

When a vertex of valency two is erased from a cell decomposition of a surface, the strands across
the two edges that met there are taken as one strand. This is the merging of a word of bundles, and
colours of the faces seen from the other side are merged in the same way.

## Main results

* `StringNet.merge_hom_eq_wordIso_hom`: the regrouping of the legs of a face.
* `StringNet.eraseVertexTensor_tprod`: the erasure on vertex colours.
* `StringNet.exists_dualDistrib_eraseVertexTensor`: the pairings with colours seen from the other
  side.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat Bundle

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D} {o : Orientation M}
  {o' : Orientation M'} {base : F → D} {base' : F' → D'} {X : E → C}

/-- The legs across a side of the map with a vertex erased, as a bundle. -/
theorem strand_eq_and_heq_legIso (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    {x : D'} {β : Bundle C}
    (hβ : β.strands = (sides M (isMerged M ι d x) (ι x)).map fun y => (o.1 y, X (M.edge y))) :
    β.strand = (o'.1 x, eraseVertexColour M ι d o' X (M'.edge x)) ∧
      HEq (legIso h ho X x).hom β.iso.hom := by
  by_cases hx : isMerged M ι d x = true
  · rw [hx] at hβ
    exact heq_legIso_bundle h ho hx hβ
  · rw [Bool.not_eq_true] at hx
    rw [hx] at hβ
    obtain rfl := Bundle.eq_single hβ
    have e := eraseVertexColour_edge_of_isMerged_eq_false (o' := o') h X hx
    refine ⟨Prod.ext (ho x).symm e.symm, ?_⟩
    have key : ∀ (a b : Bool) (ha : isMerged M ι d x = a) (hb : o'.1 x = b), a = false →
        HEq (legIsoAux h ho X x a b ha hb).hom (ρ_ (leg M o X (ι x))).hom := by
      rintro a b ha hb rfl
      have k : ∀ {A W : C} (c : A = W), HEq ((ρ_ A).hom ≫ eqToHom c) (ρ_ A).hom := by
        rintro A _ rfl
        simp
      exact k (by rw [e, leg, ← ho, hb])
    exact key _ _ rfl rfl hx

/-- The regrouping of the legs of a face when a vertex is erased, as the merging of bundles. -/
theorem merge_hom_eq_wordIso_hom (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f)) {δ : D' → Bundle C}
    (hδ : ∀ x, (δ x).strands =
      (sides M (isMerged M ι d x) (ι x)).map fun y => (o.1 y, X (M.edge y))) (f : F') (hA hB) :
    (merge ((walk M' (base' f)).map δ) hA hB).hom = (wordIso h ho hbase X f).hom := by
  have hcast : ∀ {S T : List D} (e : S = T) {Z : C} (f : listObj (leg M o X) T ⟶ Z),
      HEq ((castIso _ e).hom ≫ f) f := by
    rintro _ _ rfl Z f
    simp
  refine eq_of_heq ((heq_merge_hom _ hA hB).trans (HEq.trans ?_ (hcast _ _).symm))
  have hδ' := fun x => strand_eq_and_heq_legIso h ho (hδ x)
  refine HEq.trans ?_ (heq_of_eq (blockIso_hom _ (legIso h ho X) _).symm)
  exact heq_blockMap_map (A' := fun p : Bool × C => signed p.1 p.2)
    (B' := fun β : Bundle C => signed β.strand.1 β.strand.2) (fun y => (o.1 y, X (M.edge y))) δ
    strands (fun β => β.iso.hom) hδ (fun _ => rfl) (fun x => by rw [(hδ' x).1])
    (fun x => (hδ' x).2.symm) _

section Pairing

open scoped TensorProduct

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] [Finite F] [Finite F']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {X : E → C}

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C]
  [IsFusion k C] [Finite F] [Finite F'] in
/-- The erasure of a vertex on vertex colours. -/
theorem eraseVertexTensor_tprod (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hbase : ∀ f, base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f))
    (y : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 X f) :
    eraseVertexTensor k h ho hbase base'.2 X (PiTensorProduct.tprod k y) =
      PiTensorProduct.tprod k fun f =>
        y (M.face (ι (base'.1 f))) ≫ (wordIso h ho hbase X f).hom := by
  have hr := PiTensorProduct.reindex_tprod (R := k) (firstSideFace h base'.2).symm y
  refine (LinearMap.comp_apply _ _ _).trans ((congrArg _ hr).trans ?_)
  exact PiTensorProduct.map_tprod _ _

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **Pairings when a vertex is erased**: colours of the faces seen from the other side are merged
like the colours of the faces. -/
theorem exists_dualDistrib_eraseVertexTensor (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f))
    {δ : D' → Bundle C} (hδ : ∀ x, (δ x).strands =
      (sides M (isMerged M ι d x) (ι x)).map fun y => (o.1 y, X (M.edge y)))
    (φ : ∀ f, 𝟙_ C ⟶ boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 X f) :
    ∃ φ' : ∀ f, 𝟙_ C ⟶ boundaryWord M'.mirror (mirrorOrientation M' o') (mirrorBase M' base').1
        (eraseVertexColour M ι d o' X) f,
      (∀ f hA hB, φ' f = φ (M.face (ι (base'.1 f))) ≫
        (merge (((walk M' (base'.1 f)).map δ).reverse.map opposite) hA hB).hom) ∧
      ∀ y : ⨂[k] f, 𝟙_ C ⟶ boundaryWord M o base.1 X f,
        PiTensorProduct.dualDistrib (⨂ₜ[k] f, faceDuality M' o' k _ base' f (φ' f))
            (eraseVertexTensor k h ho hbase base'.2 X y) =
          PiTensorProduct.dualDistrib (⨂ₜ[k] f, faceDuality M o k X base f (φ f)) y := by
  have := Fintype.ofFinite F
  have := Fintype.ofFinite F'
  have hL (f : F') : faceLetters M o X base.1 (M.face (ι (base'.1 f))) =
      ((walk M' (base'.1 f)).map δ).flatMap strands := by
    rw [faceLetters, hbase, walk_eq_flatMap_sides h, List.map_flatMap, List.flatMap_map]
    exact congrArg (fun s => List.flatMap s _) (funext fun x => (hδ x).symm)
  have hL' (f : F') : faceLetters M' o' (eraseVertexColour M ι d o' X) base'.1 f =
      ((walk M' (base'.1 f)).map δ).map strand := by
    rw [faceLetters, List.map_map]
    exact List.map_congr_left fun x _ => (strand_eq_and_heq_legIso h ho (hδ x)).1.symm
  have hA (f : F') : boundaryWord M o base.1 X (M.face (ι (base'.1 f))) = listObj
      (fun p : Bool × C => signed p.1 p.2) (((walk M' (base'.1 f)).map δ).flatMap strands) := by
    rw [boundaryWord_eq_letters, hL]
  have hB (f : F') : listObj (fun p : Bool × C => signed p.1 p.2)
      (((walk M' (base'.1 f)).map δ).map strand) =
        boundaryWord M' o' base'.1 (eraseVertexColour M ι d o' X) f := by
    rw [boundaryWord_eq_letters, hL']
  have hA' (f : F') : boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 X
      (M.face (ι (base'.1 f))) = listObj (fun p : Bool × C => signed p.1 p.2)
        ((((walk M' (base'.1 f)).map δ).reverse.map opposite).flatMap strands) := by
    rw [boundaryWord_mirror_eq_letters, hL, flatMap_strands_opposite, listObj_map]
  have hB' (f : F') : listObj (fun p : Bool × C => signed p.1 p.2)
      ((((walk M' (base'.1 f)).map δ).reverse.map opposite).map strand) =
        boundaryWord M'.mirror (mirrorOrientation M' o') (mirrorBase M' base').1
          (eraseVertexColour M ι d o' X) f := by
    rw [boundaryWord_mirror_eq_letters, hL', map_strand_opposite, listObj_map]
  refine ⟨fun f => φ _ ≫ (merge _ (hA' f) (hB' f)).hom, fun _ _ _ => rfl, fun y => ?_⟩
  suffices hs : PiTensorProduct.dualDistrib (⨂ₜ[k] f, faceDuality M' o' k _ base' f
      (φ (M.face (ι (base'.1 f))) ≫ (merge _ (hA' f) (hB' f)).hom)) ∘ₗ
        eraseVertexTensor k h ho hbase base'.2 X =
          PiTensorProduct.dualDistrib (⨂ₜ[k] f, faceDuality M o k X base f (φ f)) from
    LinearMap.congr_fun hs y
  refine PiTensorProduct.ext (MultilinearMap.ext fun y => ?_)
  refine (LinearMap.compMultilinearMap_apply _ _ _).trans
    (Eq.trans ?_ (LinearMap.compMultilinearMap_apply _ _ _).symm)
  rw [LinearMap.comp_apply, eraseVertexTensor_tprod]
  refine (PiTensorProduct.dualDistrib_apply _ _).trans
    (Eq.trans ?_ (PiTensorProduct.dualDistrib_apply _ _).symm)
  rw [← (firstSideFace h base'.2).prod_comp]
  refine Finset.prod_congr rfl fun f _ => ?_
  rw [← merge_hom_eq_wordIso_hom h ho hbase hδ f (hA f) (hB f)]
  exact faceDuality_merge k _ (hL f) (hL' f) (hA f) (hB f) (hA' f) (hB' f) _ _

end Pairing

end StringNet
