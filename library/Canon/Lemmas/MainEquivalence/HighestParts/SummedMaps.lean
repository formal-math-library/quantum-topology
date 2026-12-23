import Canon.Lemmas.MainEquivalence.HighestParts.DegreeTransformations
import Canon.Lemmas.TensorCat.SplitSimple
import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# Maps of the values of contravariant functors on semisimple categories

Let `F` be an additive contravariant functor on a part of a semisimple category that contains the
summands of its objects, and let `r` be an additive functor on its values.  If the maps out of the
values at simple objects are the maps of their images under `r`, this holds for all values.  The
representations of one degree are an example.

## Main results

* `MainEquivalence.bijective_map_of_simple_op`, `MainEquivalence.bijective_map_of_degree`: maps out
  of the values.
* `MainEquivalence.injective_map_of_simple_op`, `MainEquivalence.injective_map_of_degree`: maps to
  the values.
-/

universe w v u

open CategoryTheory Opposite TensorCat HopfAlgebra

namespace MainEquivalence

section Simple

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [IsLocallyFinite k C] [IsSemisimple C] {P : ObjectProperty C}
  (hP : ∀ {V W : C} (i : W ⟶ V) (r : V ⟶ W), i ≫ r = 𝟙 W → P V → P W) {D E : Type*} [Category* D]
  [Preadditive D] [Category* E] {F : P.FullSubcategoryᵒᵖ ⥤ D} [F.Additive] (r : D ⥤ E) {Z : D}

include k hP

/-- The values are sums of values at simple objects. -/
theorem exists_sum_of_simple_op (U : P.FullSubcategory) : ∃ (n : ℕ) (V : Fin n → P.FullSubcategory)
    (i : ∀ j, F.obj (op (V j)) ⟶ F.obj (op U)) (p : ∀ j, F.obj (op U) ⟶ F.obj (op (V j))),
      (∀ j, Simple (V j).obj) ∧ ∑ j, p j ≫ i j = 𝟙 _ := by
  obtain ⟨d⟩ := nonempty_decomposition_out k U.obj
  let V (j) : P.FullSubcategory := ⟨(d.idx j).out, hP (d.ι j) (d.π j) (d.ι_π j) U.2⟩
  let i (j) : V j ⟶ U := P.homMk (d.ι j)
  let p (j) : U ⟶ V j := P.homMk (d.π j)
  have h : ∑ j, p j ≫ i j = 𝟙 U := P.ι.map_injective ((P.ι.map_sum _ _).trans d.total)
  refine ⟨d.n, V, fun j => F.map (p j).op, fun j => F.map (i j).op, fun j => inferInstance, ?_⟩
  have h' : ∑ j, (i j).op ≫ (p j).op = 𝟙 (op U) :=
    (op_sum _ _ _ _).symm.trans (congrArg Quiver.Hom.op h)
  exact (Finset.sum_congr rfl fun _ _ => (F.map_comp _ _).symm).trans
    ((F.map_sum _ _).symm.trans ((congrArg F.map h').trans (F.map_id _)))

/-- **Maps out of the values** are the maps of their images, if this holds at simple objects. -/
theorem bijective_map_of_simple_op [Preadditive E] [r.Additive]
    (h : ∀ V : P.FullSubcategory, Simple V.obj →
      Function.Bijective (r.map : (F.obj (op V) ⟶ Z) → _)) (U : P.FullSubcategory) :
    Function.Bijective (r.map : (F.obj (op U) ⟶ Z) → _) := by
  obtain ⟨n, V, i, p, hV, hs⟩ := exists_sum_of_simple_op (k := k) hP (F := F) U
  have key {Y : D} (f : F.obj (op U) ⟶ Y) : ∑ j, p j ≫ i j ≫ f = f := by
    simp only [← Category.assoc, ← Preadditive.sum_comp, hs, Category.id_comp]
  refine ⟨fun f g e => ?_, fun g => ?_⟩
  · rw [← key f, ← key g]
    refine Finset.sum_congr rfl fun j _ => congrArg (p j ≫ ·) ((h _ (hV j)).1 ?_)
    rw [r.map_comp, r.map_comp, e]
  · choose t ht using fun j => (h _ (hV j)).2 (r.map (i j) ≫ g)
    refine ⟨∑ j, p j ≫ t j, ?_⟩
    simp only [r.map_sum, r.map_comp, ht, ← Category.assoc, ← Preadditive.sum_comp]
    simp only [← r.map_comp, ← r.map_sum, hs, r.map_id, Category.id_comp]

/-- **Maps to the values** are determined by their images, if this holds at simple objects. -/
theorem injective_map_of_simple_op (h : ∀ V : P.FullSubcategory, Simple V.obj →
      Function.Injective (r.map : (Z ⟶ F.obj (op V)) → _)) (U : P.FullSubcategory) :
    Function.Injective (r.map : (Z ⟶ F.obj (op U)) → _) := fun f g e => by
  obtain ⟨n, V, i, p, hV, hs⟩ := exists_sum_of_simple_op (k := k) hP (F := F) U
  have key (f : Z ⟶ F.obj (op U)) : ∑ j, (f ≫ p j) ≫ i j = f := by
    simp only [Category.assoc, ← Preadditive.comp_sum, hs, Category.comp_id]
  rw [← key f, ← key g]
  refine Finset.sum_congr rfl fun j _ => congrArg (· ≫ i j) (h _ (hV j) ?_)
  rw [r.map_comp, r.map_comp, e]

end Simple

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A] {ψ : A →ₐc[k] AddMonoidAlgebra k ℤ}
  {w : ℕ}

/-- Summands of the representations of one degree. -/
theorem ofDegreeProperty_of_retract {V W : FDComod.{u, u} k A} (i : W ⟶ V) (r : V ⟶ W)
    (h : i ≫ r = 𝟙 W) (hV : ofDegreeProperty (boundedRepresentations ψ) w V) :
    ofDegreeProperty (boundedRepresentations ψ) w W := by
  let f : ((⟨w⟩, W) : Discrete ℕ × FDComod.{u, u} k A) ⟶ (⟨w⟩, V) := (𝟙 _, i)
  have hi : Function.Injective (FDComod.Hom.toLinearMap i) :=
    Function.LeftInverse.injective (g := FDComod.Hom.toLinearMap r) fun x =>
      LinearMap.congr_fun (congrArg FDComod.Hom.toLinearMap h) x
  exact levelRepresentations_of_injective ((ofDegrees k A).map f) hi hV

variable [IsLocallyFinite k (FDComod.{u, u} k A)] [IsSemisimple (FDComod.{u, u} k A)] {D E : Type*}
  [Category* D] [Preadditive D] [Category* E]
  {K : (levelRepresentations ψ).FullSubcategoryᵒᵖ ⥤ D} [K.Additive] (r : D ⥤ E) {Z : D}

/-- **Maps out of the values at representations of one degree** are the maps of their images, if
this holds at the irreducible ones. -/
theorem bijective_map_of_degree [Preadditive E] [r.Additive]
    (h : ∀ V : (ofDegreeProperty (boundedRepresentations ψ) w).FullSubcategory, Simple V.obj →
      Function.Bijective (r.map :
        (K.obj (op ((degreeInclusion _ w ⋙ ofBounded ψ).obj V)) ⟶ Z) → _))
    (U : (ofDegreeProperty (boundedRepresentations ψ) w).FullSubcategory) :
    Function.Bijective (r.map :
      (K.obj (op ((degreeInclusion _ w ⋙ ofBounded ψ).obj U)) ⟶ Z) → _) := by
  let E : (ofDegreeProperty (boundedRepresentations ψ) w).FullSubcategory ⥤
      (levelRepresentations ψ).FullSubcategory := degreeInclusion _ w ⋙ ofBounded ψ
  have : E.Additive := ⟨rfl⟩
  exact bijective_map_of_simple_op (k := k) (fun i r => ofDegreeProperty_of_retract i r)
    (F := E.op ⋙ K) r h U

/-- **Maps to the values at representations of one degree** are determined by their images, if this
holds at the irreducible ones. -/
theorem injective_map_of_degree
    (h : ∀ V : (ofDegreeProperty (boundedRepresentations ψ) w).FullSubcategory, Simple V.obj →
      Function.Injective (r.map :
        (Z ⟶ K.obj (op ((degreeInclusion _ w ⋙ ofBounded ψ).obj V))) → _))
    (U : (ofDegreeProperty (boundedRepresentations ψ) w).FullSubcategory) :
    Function.Injective (r.map :
      (Z ⟶ K.obj (op ((degreeInclusion _ w ⋙ ofBounded ψ).obj U))) → _) := by
  let E : (ofDegreeProperty (boundedRepresentations ψ) w).FullSubcategory ⥤
      (levelRepresentations ψ).FullSubcategory := degreeInclusion _ w ⋙ ofBounded ψ
  have : E.Additive := ⟨rfl⟩
  exact injective_map_of_simple_op (k := k) (fun i r => ofDegreeProperty_of_retract i r)
    (F := E.op ⋙ K) r h U

end MainEquivalence
