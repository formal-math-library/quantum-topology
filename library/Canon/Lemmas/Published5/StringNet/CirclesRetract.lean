import Canon.Lemmas.Published5.StringNet.CircleRetract
import Canon.Published5.StringNet.BoundarySpace

/-!
# Objects over boundary values on several circles

Every object of the completed category of boundary values on a nonempty family of circles is the
image of an idempotent string net on one boundary value.

## Main results

* `Published5.StringNet.CirclesCat.exists_sum`: boundary values on circles have direct sums.
* `Published5.StringNet.CirclesCat.exists_retract`: objects of the completion as images of
  idempotents.
-/

open CategoryTheory MonoidalCategory TensorCat Idempotents PiTensorProduct

universe w v u

namespace Published5.StringNet.CirclesCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsFusion k C] {A : Type} [Nonempty A]

/-- Boundary values on circles have direct sums. -/
theorem exists_sum {ι : Type} [Fintype ι] (V : ι → A → CircleValue C) : ∃ (W : A → CircleValue C)
    (i : ∀ j, obj k (V j) ⟶ obj k W) (r : ∀ j, obj k W ⟶ obj k (V j)),
    (∀ j, i j ≫ r j = 𝟙 _) ∧ ∀ j j', j ≠ j' → i j ≫ r j' = 0 := by
  choose W i r h h' using fun a => StringNet.exists_sum k fun j => V j a
  refine ⟨W, fun j => tprod k fun a => i a j, fun j => tprod k fun a => r a j, fun j => ?_,
    fun j j' hj => ?_⟩
  · exact (map₂_tprod_tprod ..).trans (congrArg _ (funext fun a => h a j))
  · exact (map₂_tprod_tprod ..).trans
      (MultilinearMap.map_coord_zero _ (Classical.arbitrary A) (h' _ j j' hj))

/-- **Every object of the completion** is the image of an idempotent string net. -/
theorem exists_retract (Y : Karoubi (Mat_ (CirclesCat k C A))) : ∃ (W : A → CircleValue C)
    (i : Y ⟶ (circlesEmbedding k C A).obj (obj k W))
    (r : (circlesEmbedding k C A).obj (obj k W) ⟶ Y), i ≫ r = 𝟙 Y :=
  Karoubi.exists_retract_of_sums (D := CirclesCat k C A) (fun _ _ V => exists_sum k V) Y

end Published5.StringNet.CirclesCat
