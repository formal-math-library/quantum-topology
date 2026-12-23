/-
The mate of the vertex of a disc with one side at a tube.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.LeafColour
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeNetVertex
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeTreeAlgebra
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeTreeParts
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeTreeVertices

/-!
# The sides at the discs of a tube

The vertex of a disc with one side, turned and paired across the edge of this side, is the bent
vertex of the leaf carried to the colour of the disc.

## Main results

* `contractLeg_sideVertex`: the statement.
* `contractLeg_sideVertex_part`: the same for a leaf of a part, read across the tube.
* `sideVertex_part`: the vertex of a disc of a part, in the union.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open ShortProofs.TuraevViro (CellEmbedding)
open TuraevViro.Excision (leftDualColours)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [Preadditive C]
  [MonoidalPreadditive C] [PivotalCategoryB C] (k : Type w) [Field k] [Linear k C]
  [MonoidalLinear k C] {D₁ V₁ E₁ F₁ D V E F : Type t} [Finite D₁] [Finite D]
  {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {o₁ : Orientation M₁}
  {b₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}}
  {M : CombinatorialMapB D V E F} (o : Orientation M)
  {base : {b : F → D // ∀ f, M.face (b f) = f}} (Y : F → Option (Center C))

omit [Preadditive C] [MonoidalPreadditive C] [PivotalCategoryB C] in
/-- The colour of a leaf with a disc coloured `z`. -/
theorem treeColour_leftDualColours {a : F} {z : DrinfeldCenter C} (hz : Y a = some z) :
    treeColour (leftDualColours Y a) =
      treeColour (some (ᘁz : DrinfeldCenter C)) :=
  congrArg treeColour (congrArg (Option.map _) hz)

/-- **The mate of the vertex of a disc with one side.** -/
theorem contractLeg_sideVertex (X : E → C) {x : D} {z : DrinfeldCenter C}
    (hz : Y (M.face (M.flip x)) = some z)
    (φ : ∀ a, discSource (leftDualColours Y a) ⟶ boundaryWord M o base.1 X a) :
    contractLeg (pairTo o X x (M.flip x))
        (turnEquiv z.1 _ (sideVertex k o Y X hz (M.flip x) (φ (M.face (M.flip x))))) =
      leafMate M o base.1 (leftDualColours Y) X φ x ≫
        eqToHom (congrArg (·.1) (treeColour_leftDualColours Y hz)) ≫
          (DrinfeldCenter.forget C).map (leafColourIso z).hom := by
  have key : ∀ (y : Option (Center C)) (hy : y = some z)
      (ψ : discSource ((show Option (DrinfeldCenter C) from y).map
        fun Z => (ᘁZ : DrinfeldCenter C)) ⟶ listObj (leg M o X) (walk M (base.1 (M.face (M.flip x)))))
      (q : ((treeColour ((show Option (DrinfeldCenter C) from y).map
          fun Z => (ᘁZ : DrinfeldCenter C))).1 : C) =
        (treeColour (some (ᘁz : DrinfeldCenter C))).1),
      contractLeg (pairTo o X x (M.flip x)) (turnEquiv z.1 _ (stateVertex k y ψ ≫
          eqToHom (congrArg (discWord · _) hy) ≫ z.1 ◁ sideTo (leg M o X) (M.flip x) _)) =
        mateThrough (yd := (discSource ((show Option (DrinfeldCenter C) from y).map
            fun Z => (ᘁZ : DrinfeldCenter C)))ᘁ) (pairTo o X x (M.flip x))
            (ψ ≫ sideTo (leg M o X) (M.flip x) _) ≫
          eqToHom q ≫ (DrinfeldCenter.forget C).map
            (leafColourIso z).hom := by
    intro y hy ψ q
    subst hy
    refine Eq.trans ?_ ((contractLeg_turnEquiv_mate _ _ _).trans
      (congrArg (_ ≫ ·) (Category.id_comp _).symm))
    refine congrArg (fun v => contractLeg _ (turnEquiv z.1 _ v)) ?_
    refine (congrArg (stateVertex k (some z) ψ ≫ ·) (Category.id_comp _)).trans ?_
    refine (congrArg (· ≫ _) (stateVertex_some k z ψ)).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    rw [← id_tensorHom]
    exact (tensorHom_comp_tensorHom _ _ _ _).trans (congrArg (· ⊗ₘ _) (Category.comp_id _))
  exact key _ hz (φ (M.face (M.flip x))) _

variable {o} (ι : CellEmbedding M₁ o₁ b₁.1 M o base.1) {f g : F} (h : f ≠ g)
  {X₁ : E₁ → C} {X : E ⊕ PUnit.{t + 1} → C} (hX : ∀ e, X₁ e = X (Sum.inl (ι.edge e)))
  {Y₁ : F₁ → Option (Center C)} (hY : ∀ a, Y₁ a = Y (ι.face a))

include hX hY in
/-- **The side of a leaf of a part, read across the tube.** -/
theorem contractLeg_sideVertex_part
    (φ : ∀ a, discSource (leftDualColours Y a) ⟶
      boundaryWord M o base.1 (fun e => X (Sum.inl e)) a)
    (ψ₁ : ∀ a, discSource (leftDualColours Y₁ a) ⟶ boundaryWord M₁ o₁ b₁.1 X₁ a) {x : D₁}
    (hd : walk M₁ (b₁.1 (M₁.face (M₁.flip x))) = [M₁.flip x]) {a : F}
    (ha : ι.face (M₁.face (M₁.flip x)) = a) {z : DrinfeldCenter C} (hz : Y a = some z)
    (hφ : φ (ι.face (M₁.face (M₁.flip x))) = partVertex ι (ι.leg_eq (X := fun e => X (Sum.inl e))
      hX) (leftDualColours_part (ι₁ := ι) hY) _ (ψ₁ (M₁.face (M₁.flip x)))) :
    contractLeg (pairTo (tubeOrientation base o h) X (Sum.inl (ι.dart x))
          (Sum.inl (M.flip (ι.dart x))))
        (turnEquiv z.1 _ (sideVertex k o Y (fun e => X (Sum.inl e)) hz (M.flip (ι.dart x))
          (φ a))) =
      eqToHom (leg_tubeMap_part ι h hX x).symm ≫
        leafMate M₁ o₁ b₁.1 (leftDualColours Y₁) X₁ ψ₁ x ≫
          eqToHom (congrArg (·.1) (treeColour_leftDualColours Y₁
            ((hY _).trans ((congrArg Y ha).trans hz)))) ≫
            (DrinfeldCenter.forget C).map (leafColourIso z).hom := by
  have hF : M.face (M.flip (ι.dart x)) = ι.face (M₁.face (M₁.flip x)) := by
    rw [← ι.map_flip, face_part_dart ι b₁.2 base.2]
  obtain rfl : M.face (M.flip (ι.dart x)) = a := hF.trans ha
  have hp : pairTo o (fun e => X (Sum.inl e)) (ι.dart x) (M.flip (ι.dart x)) =
      pairTo (tubeOrientation base o h) X (Sum.inl (ι.dart x)) (Sum.inl (M.flip (ι.dart x))) :=
    (pairTo_map (ι := Sum.inl) (o := tubeOrientation base o h) (o' := o)
      (M := tubeMap M base h) (X := X) Sum.inl_injective (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) _ _).trans (Category.id_comp _)
  refine (congrArg (contractLeg · _) hp.symm).trans
    ((contractLeg_sideVertex k o Y (fun e => X (Sum.inl e)) hz φ).trans ?_)
  have hc : leftDualColours Y₁ (M₁.face (M₁.flip x)) =
      leftDualColours Y (M.face (M.flip (ι.dart x))) := by
    rw [hF]
    exact leftDualColours_part (ι₁ := ι) hY _
  rw [leafMate_map (ι := ι.dart) (M := M) (o := o) (base := base.1) (Y := leftDualColours Y)
    (X := fun e => X (Sum.inl e)) (ψ := φ) ι.dart_injective ι.map_flip ι.map_orientation
    (fun y => (hX _).trans (congrArg (fun e => X (Sum.inl e)) (ι.map_edge y))) x hc hd
    (by rw [hF, ι.walk_map]) (by
      rw [vertex_congr φ hF, hφ]
      simp [partVertex])]
  have k' : ∀ {P Q R S T : C} (f : P ⟶ Q) (g : S ⟶ T) (a : P = P) (b : Q = R) (c : R = S)
      (d : Q = S), f ≫ eqToHom d ≫ g = eqToHom a ≫ f ≫ eqToHom b ≫ eqToHom c ≫ g := by
    intro P Q R S T f g a b c d
    subst b c
    simp
  simp only [Category.assoc, eqToHom_trans_assoc]
  exact k' _ _ rfl _ _ _

omit h in
include hX hY in
/-- **The vertex of a disc of a part.** -/
theorem sideVertex_part
    (φ : ∀ a, discSource (leftDualColours Y a) ⟶
      boundaryWord M o base.1 (fun e => X (Sum.inl e)) a)
    (ψ₁ : ∀ a, discSource (leftDualColours Y₁ a) ⟶ boundaryWord M₁ o₁ b₁.1 X₁ a) {x : D₁}
    {a₁ : F₁} (hd : walk M₁ (b₁.1 a₁) = [x]) {a : F} (ha : ι.face a₁ = a) {z : DrinfeldCenter C}
    (hz₁ : Y₁ a₁ = some z) (hz : Y a = some z)
    (hφ : φ (ι.face a₁) = partVertex ι (ι.leg_eq (X := fun e => X (Sum.inl e)) hX)
      (leftDualColours_part (ι₁ := ι) hY) _ (ψ₁ a₁)) :
    sideVertex k o Y (fun e => X (Sum.inl e)) hz (ι.dart x) (φ a) =
      sideVertex k o₁ Y₁ X₁ hz₁ x (ψ₁ a₁) ≫
        z.1 ◁ eqToHom (ι.leg_eq (X := fun e => X (Sum.inl e)) hX x) := by
  subst ha
  have hside : ∀ (l : List D) (hl : l = [ι.dart x])
      (p : listObj (leg M₁ o₁ X₁) (walk M₁ (b₁.1 a₁)) =
        listObj (leg M o fun e => X (Sum.inl e)) l),
      eqToHom p ≫ sideTo (leg M o fun e => X (Sum.inl e)) (ι.dart x) l =
        sideTo (leg M₁ o₁ X₁) x (walk M₁ (b₁.1 a₁)) ≫
          eqToHom (ι.leg_eq (X := fun e => X (Sum.inl e)) hX x) := by
    intro l hl p
    subst hl
    have k₂ : ∀ (W : List D₁) (_ : W = [x]) (p : listObj (leg M₁ o₁ X₁) W =
        listObj (leg M o fun e => X (Sum.inl e)) [ι.dart x]),
        eqToHom p ≫ sideTo (leg M o fun e => X (Sum.inl e)) (ι.dart x) [ι.dart x] =
          sideTo (leg M₁ o₁ X₁) x W ≫ eqToHom (ι.leg_eq (X := fun e => X (Sum.inl e)) hX x) := by
      rintro _ rfl p
      have k₁ : ∀ {P Q : C} (e : P = Q) (p : P ⊗ 𝟙_ C = Q ⊗ 𝟙_ C),
          eqToHom p ≫ (ρ_ Q).hom = (ρ_ P).hom ≫ eqToHom e := by
        rintro P _ rfl p
        simp
      simp only [sideTo, dif_pos, eqToHom_refl, Category.id_comp]
      exact k₁ _ p
    exact k₂ _ hd p
  have hc := stateVertex_comp_congr k hz₁ hz (ψ₁ a₁)
    (eqToHom (listObj_eq_of_map (ι.leg_eq (X := fun e => X (Sum.inl e)) hX) (ι.walk_map a₁)))
    (congrArg discSource (leftDualColours_part (ι₁ := ι) hY a₁).symm)
  unfold sideVertex
  rw [hφ]
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hc)).trans ?_
  refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
    (Eq.trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
      ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm)))
  refine (MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans
    (Eq.trans (congrArg (z.1 ◁ ·) ?_) (MonoidalCategory.whiskerLeft_comp _ _ _))
  exact hside _ (by rw [← ι.walk_map, hd]; rfl) _

end ShortProofs.TuraevViroExtended
