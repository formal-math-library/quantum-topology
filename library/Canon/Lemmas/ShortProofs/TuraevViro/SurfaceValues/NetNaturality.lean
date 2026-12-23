/-
The comparison of states with coloured graphs and the moves, naturally in the boundary values.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.NetTransfer
import Canon.Lemmas.StringNet.ExtendedEdgeNet
import Canon.Lemmas.StringNet.ExtendedFunctorial
import Canon.Lemmas.StringNet.ExtendedReorient
import Canon.Lemmas.StringNet.LoopStrandSlide

/-!
# Coloured graphs and morphisms of boundary values

A morphism `g : X' ⟶ X` of the centre acts on a vertex of a string net in a disc with boundary
value `X` by composition in front, and its dual `gᘁ` acts on the leg of a vertex colour.  The
identification of states with coloured graphs carries the one action to the other, and the moves
of cell decompositions commute with the first.  So values of surfaces computed by these moves are
natural in the colours of the discs.

## Main results

* `ShortProofs.TuraevViroExtended.discAdjunct_comp_discWordMap`: one vertex.
* `ShortProofs.TuraevViroExtended.weightedMap_comp_stateSpaceMap`: the identification of states
  with coloured graphs is natural.
* `ShortProofs.TuraevViroExtended.extendedEraseEdgeNet_comp_extendedPrecomp`,
  `extendedRebase_comp_extendedPrecomp`, `extendedReorient_comp_extendedPrecomp`: so are the
  erasure of an edge, the changes of first sides and of orientations.
-/

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open scoped TensorProduct

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

section Vertex

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  [PivotalCategoryB C]

/-- The mate of a vertex colour carries the dual of a morphism of the centre on the leg of the
disc to the morphism in front of the vertex. -/
theorem discAdjunct_comp_discWordMap {Z Z' : DrinfeldCenter C} (g : Z' ⟶ Z) {W : C}
    (ψ : 𝟙_ C ⟶ discWord (Option.map (fun X => (Xᘁ : DrinfeldCenter C)) (some Z)) W) :
    discAdjunct (some Z') (ψ ≫ discWordMap
        (y := Option.map (fun X => (Xᘁ : DrinfeldCenter C)) (some Z))
        (y' := Option.map (fun X => (Xᘁ : DrinfeldCenter C)) (some Z')) (rightAdjointMate (C := DrinfeldCenter C) (X := Z') (Y := Z) g) W) =
      (DrinfeldCenter.forget C).map g ≫ discAdjunct (some Z) ψ := by
  refine (contractLeg_comp_whiskerRight (pivotalEvaluation ((DrinfeldCenter.forget C).obj Z')) ψ
    ((DrinfeldCenter.forget C).map (rightAdjointMate g))).trans ?_
  refine (congrArg (contractLeg · ψ) (Eq.trans
    (congrArg ((DrinfeldCenter.forget C).obj Z' ◁ · ≫ pivotalEvaluation _)
      (DrinfeldCenter.forget_map_rightAdjointMate g))
    (pivotalEvaluation_dinatural ((DrinfeldCenter.forget C).map g)).symm)).trans ?_
  exact contractLeg_whiskerRight_comp _ _ _

end Vertex

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]

section States

variable {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f}) {Y Y' : F → Option (DrinfeldCenter C)}
  (h : ∀ f, DiscHom ((Y f).map fun X => (Xᘁ : DrinfeldCenter C))
    ((Y' f).map fun X => (Xᘁ : DrinfeldCenter C)))
  (g : ∀ f, discSource (Y' f) ⟶ discSource (Y f))

/-- **The identification of states with coloured graphs is natural**: if on every 2-cell the mate
carries the action of `h` on the vertex colours to composition with `g` in front, the weighted
graph map carries the map of states of `h` to composition of the graphs with `g`. -/
theorem weightedMap_comp_stateSpaceMap (r : SimpleClass C → k)
    (hg : ∀ f (W : C) (ψ : 𝟙_ C ⟶ discWord ((Y f).map fun X => (Xᘁ : DrinfeldCenter C)) W),
      discAdjunct (Y' f) (ψ ≫ discWordMap (h f) W) = g f ≫ discAdjunct (Y f) ψ) :
    extendedWeightedDualGraphMap k M o base Y' r ∘ₗ extendedStateSpaceMap k M o base h =
      extendedPrecomp (o := o) (base := base.1) g ∘ₗ
        extendedWeightedDualGraphMap k M o base Y r := by
  refine discLabelIncl_hom_ext k M o base _ fun l x => ?_
  simp only [LinearMap.comp_apply, extendedStateSpaceMap_discLabelIncl,
    extendedWeightedDualGraphMap_discLabelIncl, map_smul]
  congr 1
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c ψ =>
    simp only [map_smul]
    refine congrArg (c • ·) ?_
    rw [discWordMapTensor, PiTensorProduct.map_tprod, discGraphClass_tprod, discGraphClass_tprod]
    exact (congrArg _ (funext fun f => hg f _ (ψ f))).trans (extendedPrecomp_mk g _ _).symm
  | add x y hx hy => simp only [map_add, hx, hy]

end States

section Moves

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- **The erasure of an edge between ordinary 2-cells is natural in the boundary values.** -/
theorem extendedEraseEdgeNet_comp_extendedPrecomp (hc : EraseCompatible M M' ι d o o' base base')
    {Y₁ Y₂ : F' → Option (Center C)} (h₁ : Y₁ (hc.1.faceMap (M.face d)) = none)
    (h₂ : Y₂ (hc.1.faceMap (M.face d)) = none)
    (g : ∀ f', discSource (Y₂ f') ⟶ discSource (Y₁ f'))
    (hg : ∀ f' (e₁ : Y₁ f' = none) (e₂ : Y₂ f' = none),
      g f' = eqToHom (congrArg discSource (e₂.trans e₁.symm))) :
    extendedEraseEdgeNet k hc h₂ ∘ₗ extendedPrecomp (fun f => g (hc.1.faceMap f)) =
      extendedPrecomp g ∘ₗ extendedEraseEdgeNet k hc h₁ := by
  refine extendedHom_ext fun X ψ => ?_
  simp only [LinearMap.comp_apply, extendedEraseEdgeNet_mk, extendedPrecomp_mk]
  refine congrArg _ (funext fun f' => ?_)
  by_cases hx : ι (base' f') = (M.rot⁻¹ * M.flip) d
  · simp only [extendedEraseVertex, dif_pos hx]
    have e₁ : Y₁ f' = none := by rw [hc.eq_faceMap_of_new f' hx, h₁]
    have e₂ : Y₂ f' = none := by rw [hc.eq_faceMap_of_new f' hx, h₂]
    have hhollow : ∀ f, hc.1.faceMap f = hc.1.faceMap (M.face d) →
        hollowVertex (fun f => Y₂ (hc.1.faceMap f)) (fun f => g (hc.1.faceMap f) ≫ ψ f) f =
          hollowVertex (fun f => Y₁ (hc.1.faceMap f)) ψ f := fun f hf => by
      have d₁ : Y₁ (hc.1.faceMap f) = none := by rw [hf, h₁]
      have d₂ : Y₂ (hc.1.faceMap f) = none := by rw [hf, h₂]
      simp only [hollowVertex, dif_pos d₁, dif_pos d₂, hg _ d₁ d₂, eqToHom_trans_assoc]
    rw [hg f' e₁ e₂, eqToHom_trans_assoc]
    exact congrArg (eqToHom _ ≫ ·) (eraseVertex_congr_of_new hc _ _ (hhollow _ rfl)
      (hhollow _ (hc.faceMap_face_flip)) hx)
  · simp only [extendedEraseVertex, dif_neg hx]
    have key : ∀ {a b : F'} (e : a = b) (e₁ : discSource (Y₁ b) = discSource (Y₁ a))
        (e₂ : discSource (Y₂ b) = discSource (Y₂ a)),
        eqToHom e₂ ≫ g a = g b ≫ eqToHom e₁ := by
      intro a b e e₁ e₂
      subst e
      simp
    simp only [← Category.assoc]
    rw [key (hc.faceMap_face_base' f')]

variable {base₁ : F → D} {o₁ : Orientation M}

/-- **Other first sides of the ordinary 2-cells are natural in the boundary values.** -/
theorem extendedRebase_comp_extendedPrecomp {Y₁ Y₂ : F → Option (Center C)}
    (h : ∀ f, M.face (base f) = M.face (base₁ f))
    (h₁ : ∀ f, Y₁ f ≠ none → base f = base₁ f) (h₂ : ∀ f, Y₂ f ≠ none → base f = base₁ f)
    (g : ∀ f, discSource (Y₂ f) ⟶ discSource (Y₁ f))
    (hg : ∀ f (e₁ : Y₁ f = none) (e₂ : Y₂ f = none),
      g f = eqToHom (congrArg discSource (e₂.trans e₁.symm)))
    (hnone : ∀ f, Y₁ f = none ↔ Y₂ f = none) :
    (extendedRebase k o h h₂).toLinearMap ∘ₗ extendedPrecomp g =
      extendedPrecomp g ∘ₗ (extendedRebase k o h h₁).toLinearMap := by
  refine extendedHom_ext fun X ψ => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, extendedRebase_mk, extendedPrecomp_mk]
  refine congrArg _ (funext fun f => ?_)
  have key : ∀ (y₁ y₂ : Option (Center C)) (γ : discSource y₂ ⟶ discSource y₁)
      (_ : ∀ (e₁ : y₁ = none) (e₂ : y₂ = none),
        γ = eqToHom (congrArg discSource (e₂.trans e₁.symm)))
      (_ : y₁ = none ↔ y₂ = none) {A : D → C} {d d' : D} (hd : M.face d = M.face d')
      (k₁ : y₁ ≠ none → d = d') (k₂ : y₂ ≠ none → d = d')
      (χ : discSource y₁ ⟶ listObj A (walk M d)),
      discTurn M A hd y₂ k₂ (γ ≫ χ) = γ ≫ discTurn M A hd y₁ k₁ χ := by
    intro y₁ y₂ γ hγ hn A d d' hd k₁ k₂ χ
    rcases y₁ with _ | y₁
    · obtain rfl := hn.1 rfl
      rw [hγ rfl rfl, eqToHom_refl, Category.id_comp, Category.id_comp]
    · rcases y₂ with _ | y₂
      · exact absurd (hn.2 rfl) (Option.some_ne_none y₁)
      · exact Category.assoc _ _ _
  exact key _ _ _ (hg f) (hnone f) _ _ _ _

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **Other orientations of the edges are natural in the boundary values.** -/
theorem extendedReorient_comp_extendedPrecomp {Y₁ Y₂ : F → Option (Center C)}
    (g : ∀ f, discSource (Y₂ f) ⟶ discSource (Y₁ f)) :
    (extendedReorient k M o o₁ base Y₂).toLinearMap ∘ₗ extendedPrecomp g =
      extendedPrecomp g ∘ₗ (extendedReorient k M o o₁ base Y₁).toLinearMap := by
  refine extendedHom_ext fun X ψ => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, extendedReorient_mk, extendedPrecomp_mk,
    Category.assoc]

end Moves

end ShortProofs.TuraevViroExtended
