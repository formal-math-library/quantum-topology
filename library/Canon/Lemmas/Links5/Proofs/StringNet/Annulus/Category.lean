/-
The category of boundary values on the circle, piecewise linear and topological.
-/
import Canon.Lemmas.CategoryTheory.KaroubiExtension
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.Comparison
import Canon.Lemmas.Published5.StringNet.CircleTube
import Canon.Other.Proofs.QuantumInvariant.StringNet.CircleCategory
import Canon.StringNet.BulkExcitation

/-!
# The two categories of boundary values on the circle

The boundary values on the circle are the objects of two categories, whose morphisms are the
topological and the piecewise-linear string nets of the annulus. They are equivalent, and the
completion of the first one is the category of excitations in the bulk of a Levin–Wen model.

## Main definitions and results

* `Links5.StringNet.circleFunctor`: the equivalence.
* `Links5.StringNet.boundaryFunctor`: the equivalence of the completions.
-/

open CategoryTheory MonoidalCategory Set TensorCat Idempotents
open Published5.StringNet

noncomputable section

namespace CategoryTheory

variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D] (F : C ⥤ D)
  [F.Additive]

/-- An additive functor applied to the entries of matrices, as `Functor.mapMat_` with morphisms in
two universes. -/
def matrixFunctor : Mat_ C ⥤ Mat_ D where
  obj M := ⟨M.ι, fun i => F.obj (M.X i)⟩
  map f i j := F.map (f i j)
  map_id M := funext fun i => funext fun j => by
    by_cases h : i = j
    · subst h
      rw [Mat_.id_apply_self, Mat_.id_apply_self, F.map_id]
    · exact (congrArg F.map (Mat_.id_apply_of_ne M i j h)).trans
        ((F.map_zero _ _).trans
          (Mat_.id_apply_of_ne (⟨M.ι, fun i => F.obj (M.X i)⟩ : Mat_ D) i j h).symm)
  map_comp f g := funext fun i => funext fun j => (F.map_sum _ _).trans
    (Finset.sum_congr rfl fun _ _ => F.map_comp _ _)

instance : (matrixFunctor F).Additive where
  map_add := funext fun _ => funext fun _ => F.map_add

open Limits in
/-- An equivalence of additive categories is one of the categories of matrices. -/
theorem isEquivalence_matrixFunctor [F.IsEquivalence] : (matrixFunctor F).IsEquivalence where
  faithful := ⟨fun h => funext fun i => funext fun j => F.map_injective (congrFun₂ h i j)⟩
  full := ⟨fun f => ⟨fun i j => F.preimage (f i j), funext fun i => funext fun j =>
    F.map_preimage (f i j)⟩⟩
  essSurj := ⟨fun M => ⟨⨁ fun i => (Mat_.embedding C).obj (F.objPreimage (M.X i)),
    ⟨(matrixFunctor F).mapBiproduct _ ≪≫ biproduct.mapIso (fun i => (Mat_.embedding D).mapIso
      (F.objObjPreimageIso (M.X i))) ≪≫ (Mat_.isoBiproductEmbedding M).symm⟩⟩⟩

end CategoryTheory

namespace Links5.StringNet

universe w v u

section Listed

variable {C : Type u}

/-- The coloured points of the unit circle can be listed. -/
theorem exists_isListed (B : Canon.StringNet.BoundaryValue Circle C) : ∃ V, IsListed B V := by
  have h : ∀ i, ∃ x ∈ Ico (0 : ℝ) 1, AddCircle.toCircle (x : AddCircle (1 : ℝ)) = B.point i :=
    fun i => by
      obtain ⟨y, hy⟩ := (AddCircle.homeomorphCircle (T := 1) one_ne_zero).surjective (B.point i)
      obtain ⟨x, hx, rfl⟩ := AddCircle.coe_image_Ico_eq (p := (1 : ℝ)) 0 ▸ mem_univ y
      exact ⟨x, by simpa using hx, by rw [← hy, AddCircle.homeomorphCircle_apply]⟩
  choose a ha hB using h
  have hi : Function.Injective a := fun i j h => B.point_injective (by rw [← hB, ← hB, h])
  refine ⟨⟨.ofFn fun i => (a (Tuple.sort a i), B.colour (Tuple.sort a i)),
    List.pairwise_ofFn.2 fun i j hij => ((Tuple.monotone_sort a).strictMono_of_injective
      (hi.comp (Tuple.sort a).injective)) hij, fun x hx => ?_⟩,
    (Tuple.sort a).symm.trans (finCongr (List.length_ofFn).symm), fun i => ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact ha _
  · simp [hB]

/-- Every list of coloured points gives some of the unit circle. -/
theorem exists_isListed' (V : CircleValue C) : ∃ B, IsListed B V := by
  refine ⟨⟨V.points.length, fun i => AddCircle.toCircle (V.points[i].1 : AddCircle (1 : ℝ)),
    fun i => V.points[i].2, fun i j h => ?_⟩, Equiv.refl _, fun i => ⟨rfl, rfl⟩⟩
  have key : ∀ i j : Fin V.points.length, i < j → V.points[i].1 ≠ V.points[j].1 := fun i j hij =>
    (List.pairwise_iff_getElem.1 V.pairwise i j i.2 j.2 hij).ne
  have h := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) (p := (1 : ℝ))
    (by simpa using V.mem _ (List.getElem_mem i.2))
      (by simpa using V.mem _ (List.getElem_mem j.2))).1
        (AddCircle.injective_toCircle one_ne_zero h)
  rcases lt_trichotomy i j with hij | hij | hij
  exacts [(key i j hij h).elim, hij, (key j i hij h.symm).elim]

end Listed

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsFusion k C]

attribute [local instance] PivotalCategoryB.toOther

/-- Topological string nets on the annulus as piecewise-linear ones. -/
def circleFunctor : Canon.StringNet.CircleObject k C ⥤ CircleCat k C where
  obj B := CircleCat.obj k (exists_isListed B.value).choose
  map {B B'} f := annulusEquiv k (isUnitCentral_of_isFusion k C)
    (exists_isListed B.value).choose_spec (exists_isListed B'.value).choose_spec f
  map_id _ := annulusMap_identityGraph k _ _
  map_comp f g := annulusMap_stackSpace k _ _ _ _ f g

instance : (circleFunctor k C).Additive where
  map_add {B B' f g} := map_add (annulusEquiv k (isUnitCentral_of_isFusion k C)
    (exists_isListed B.value).choose_spec (exists_isListed B'.value).choose_spec) f g

/-- **The two categories of boundary values on the circle are equivalent.** -/
instance isEquivalence_circleFunctor : (circleFunctor k C).IsEquivalence where
  faithful := ⟨fun {B B'} _ _ h => (annulusEquiv k (isUnitCentral_of_isFusion k C)
    (exists_isListed B.value).choose_spec (exists_isListed B'.value).choose_spec).injective h⟩
  full := ⟨fun {B B'} f => (annulusEquiv k (isUnitCentral_of_isFusion k C)
    (exists_isListed B.value).choose_spec (exists_isListed B'.value).choose_spec).surjective f⟩
  essSurj := ⟨fun V => by
    obtain ⟨B, hB⟩ := exists_isListed' V
    have hC := isUnitCentral_of_isFusion k C
    have h := (exists_isListed B).choose_spec
    have key := Canon.StringNet.stackSpace_identity_left k
      (Canon.StringNet.toSpace k _ _ _ (Canon.StringNet.identityGraph B))
    refine ⟨⟨B⟩, ⟨⟨annulusEquiv k hC h hB (Canon.StringNet.toSpace k _ _ _
      (Canon.StringNet.identityGraph B)), annulusEquiv k hC hB h (Canon.StringNet.toSpace k _ _ _
        (Canon.StringNet.identityGraph B)), ?_, ?_⟩⟩⟩
    · exact (annulusMap_stackSpace k hC h hB h _ _).symm.trans
        ((congrArg _ key).trans (annulusMap_identityGraph k hC h))
    · exact (annulusMap_stackSpace k hC hB h hB _ _).symm.trans
        ((congrArg _ key).trans (annulusMap_identityGraph k hC hB))⟩

section Spherical

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] (C : Type u) [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- The completed category of boundary values on the circle and the excitations in the bulk. -/
def boundaryFunctor : Canon.StringNet.BoundaryCategory k C ⥤ StringNet.BulkExcitation k C :=
  (functorExtension₂ _ _).obj (matrixFunctor (circleFunctor k C ⋙ cutCircle k C))

/-- **The completed category of boundary values on the circle** is the category of excitations. -/
instance isEquivalence_boundaryFunctor : (boundaryFunctor k C).IsEquivalence := by
  have := isEquivalence_matrixFunctor (circleFunctor k C ⋙ cutCircle k C)
  exact
    { faithful := functorExtension₂_obj_faithful _
      full := functorExtension₂_obj_full _
      essSurj := functorExtension₂_obj_essSurj _ fun M =>
        ⟨_, (Functor.objObjPreimageIso _ M).inv, (Functor.objObjPreimageIso _ M).hom,
          Iso.inv_hom_id _⟩ }

end Spherical

end Links5.StringNet

end
