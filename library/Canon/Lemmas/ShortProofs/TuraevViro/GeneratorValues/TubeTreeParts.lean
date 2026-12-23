/-
The leaves of the parts of a union after a tube is inserted.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorEvaluation
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeNetMoves
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.UnionNetMoves

/-!
# The leaves away from the tube

A leaf of a part of a union whose disc is not one of the two discs of a tube has the same bent
vertex on the decomposition with the tube.

## Main results

* `face_tubeMap_inl`: the 2-cell of an old dart.
* `leg_tubeMap_part`, `pairTo_tubeMap_part`: legs and pairings of a part.
* `leafMate_tubeMap_part`: the bent vertex.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open ShortProofs.TuraevViro (CellEmbedding)
open TuraevViro.Excision (leftDualColours)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D₁ V₁ E₁ F₁ D V E F : Type t} [Finite D₁] [Finite D]
  {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {o₁ : Orientation M₁}
  {b₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}}
  {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {f g : F}

omit [Category.{v} C] [MonoidalCategory C] in
/-- The 2-cell of an old dart off the second disc. -/
theorem face_tubeMap_inl (h : f ≠ g) {x : D} (hx : M.face x ≠ g) :
    (tubeMap M base h).face (Sum.inl x) = ⟨M.face x, hx⟩ := by
  classical
  refine Subtype.ext ?_
  change (tubeFace M h (Sum.inl x) : F) = _
  simp [coe_tubeFace, hx]

variable [RigidCategory C] (ι : CellEmbedding M₁ o₁ b₁.1 M o base.1) (h : f ≠ g)
  {X₁ : E₁ → C} {X : E ⊕ PUnit.{t + 1} → C} (hX : ∀ e, X₁ e = X (Sum.inl (ι.edge e)))

include hX in
/-- The legs of a part. -/
theorem leg_tubeMap_part (x : D₁) :
    leg M₁ o₁ X₁ x =
      leg (tubeMap M base h) (tubeOrientation base o h) X (Sum.inl (ι.dart x)) :=
  leg_map (ι := fun x => Sum.inl (ι.dart x)) (o := tubeOrientation base o h) (o' := o₁)
    (fun x => ι.map_orientation x)
    (fun x => (hX _).trans (congrArg (fun e => X (Sum.inl e)) (ι.map_edge x))) x

variable [Preadditive C] [PivotalCategoryB C]

/-- The pairings of a part. -/
theorem pairTo_tubeMap_part (x y : D₁) :
    pairTo o₁ X₁ x y = eqToHom (congrArg₂ (fun P Q : C => P ⊗ Q) (leg_tubeMap_part ι h hX x)
        (leg_tubeMap_part ι h hX y)) ≫
      pairTo (tubeOrientation base o h) X (Sum.inl (ι.dart x)) (Sum.inl (ι.dart y)) :=
  pairTo_map (ι := fun x => Sum.inl (ι.dart x)) (o := tubeOrientation base o h) (o' := o₁)
    (Sum.inl_injective.comp ι.dart_injective) (fun x => congrArg Sum.inl (ι.map_flip x))
    (fun x => ι.map_orientation x)
    (fun x => (hX _).trans (congrArg (fun e => X (Sum.inl e)) (ι.map_edge x))) x y

variable [MonoidalPreadditive C] (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C]
  (Y : F → Option (Center C)) {Y₁ : F₁ → Option (Center C)} (hY : ∀ a, Y₁ a = Y (ι.face a))
  {z₁ z₂ : Center C} (hf : Y f = some z₁) (hg : Y g = some z₂) (π : z₂ ⊗ z₁ ⟶ 𝟙_ (Center C))

include hY in
omit [Preadditive C] [PivotalCategoryB C] [MonoidalPreadditive C] in
/-- The colour of the disc of a leaf away from the tube. -/
theorem colour_tubeMap_part {x : D₁} (hxf : ι.face (M₁.face x) ≠ f)
    (hxg : ι.face (M₁.face x) ≠ g) :
    leftDualColours Y₁ (M₁.face x) =
      leftDualColours (tubeColours f g Y) ((tubeMap M base h).face (Sum.inl (ι.dart x))) := by
  have hF := face_part_dart ι b₁.2 base.2 x
  have hxg' : M.face (ι.dart x) ≠ g := by rwa [hF]
  rw [face_tubeMap_inl h hxg']
  simp [leftDualColours, tubeColours, hF, hxf, hY]

/-- **The bent vertex of a leaf away from the tube.** -/
theorem leafMate_tubeMap_part
    (φ : ∀ a, discSource (leftDualColours Y a) ⟶
      boundaryWord M o base.1 (fun e => X (Sum.inl e)) a)
    (ψ₁ : ∀ a, discSource (leftDualColours Y₁ a) ⟶ boundaryWord M₁ o₁ b₁.1 X₁ a) {x : D₁}
    (hd : walk M₁ (b₁.1 (M₁.face (M₁.flip x))) = [M₁.flip x])
    (hxf : ι.face (M₁.face (M₁.flip x)) ≠ f) (hxg : ι.face (M₁.face (M₁.flip x)) ≠ g)
    (hφ : φ (ι.face (M₁.face (M₁.flip x))) = partVertex ι (ι.leg_eq (X := fun e => X (Sum.inl e))
      hX) (leftDualColours_part (ι₁ := ι) hY) _ (ψ₁ (M₁.face (M₁.flip x)))) :
    ∃ q, leafMate M₁ o₁ b₁.1 (leftDualColours Y₁) X₁ ψ₁ x =
      eqToHom (leg_tubeMap_part ι h hX x) ≫
        leafMate (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1
          (leftDualColours (tubeColours f g Y)) X (tubeVertices o h Y k hf hg π X φ)
          (Sum.inl (ι.dart x)) ≫ eqToHom q := by
  set F' := M₁.face (M₁.flip x) with hF'
  have hF : M.face (M.flip (ι.dart x)) = ι.face F' := by
    rw [← ι.map_flip, face_part_dart ι b₁.2 base.2]
  have hface : (tubeMap M base h).face ((tubeMap M base h).flip (Sum.inl (ι.dart x))) =
      ⟨ι.face F', hxg⟩ := by
    show (tubeMap M base h).face (Sum.inl (M.flip (ι.dart x))) = _
    rw [face_tubeMap_inl h (by rw [hF]; exact hxg)]
    exact Subtype.ext hF
  have hc := colour_tubeMap_part ι h Y hY (x := M₁.flip x) hxf hxg
  rw [ι.map_flip] at hc
  refine ⟨_, leafMate_map (ι := fun y => Sum.inl (ι.dart y))
    (Sum.inl_injective.comp ι.dart_injective) (fun y => congrArg Sum.inl (ι.map_flip y))
    (fun y => ι.map_orientation y)
    (fun y => (hX _).trans (congrArg (fun e => X (Sum.inl e)) (ι.map_edge y))) x hc hd ?_ ?_⟩
  · rw [hface]
    show _ = walk (tubeMap M base h) (Sum.inl (base.1 (ι.face F')))
    rw [walk_tubeMap_of_ne M base h hxf hxg, ← ι.walk_map, List.map_map]
    rfl
  · rw [vertex_congr (tubeVertices o h Y k hf hg π X φ) hface,
      tubeVertices_of_ne k o h Y hf hg π X φ (fun e => hxf (congrArg Subtype.val e)), hφ]
    simp [partVertex, F']

end ShortProofs.TuraevViroExtended
