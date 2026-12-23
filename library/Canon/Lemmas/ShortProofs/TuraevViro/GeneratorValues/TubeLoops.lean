/-
The two loops on a tube between two trees.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeTreeParts
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeNetMoves
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeTreeVertices
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SumMap
import Canon.Lemmas.StringNet.TransitionConnect

/-!
# Two loops beside a tube

Two decompositions each have a loop that bounds a disc with one side and the one ordinary 2-cell.
With a tube between the two discs the ordinary 2-cells are the two old ones and the tube, and the
two loops lie between them.

## Main results

* `walk_loop_tube`: the sides of the tube.
* `cells_loops_tube`: the three 2-cells at the two loops.
-/

universe v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory CombinatorialMapB StringNet
open TuraevViro.Excision (leftDualColours)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type t} [Finite D₁] [Finite D₂]
  {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {b₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}} {b₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}}
  {Y₁ : F₁ → Option (Center C)} {Y₂ : F₂ → Option (Center C)} {x₁ : D₁} {x₂ : D₂} {c₁ : F₁}
  {c₂ : F₂}

omit [Category.{v} C] [MonoidalCategory C] [RigidCategory C] in
/-- The tube runs along the two loops and twice along the new edge. -/
theorem walk_loop_tube (hc₁ : walk M₁ (b₁.1 c₁) = [M₁.flip x₁])
    (hc₂ : walk M₂ (b₂.1 c₂) = [M₂.flip x₂]) :
    walk (tubeMap (sumMap M₁ M₂) ⟨sumBase b₁.1 b₂.1, face_sumBase b₁.2 b₂.2⟩
        (Sum.inl_ne_inr (a := c₁) (b := c₂))) (Sum.inl (Sum.inl (M₁.flip x₁))) =
      [Sum.inl (Sum.inl (M₁.flip x₁)), Sum.inr false, Sum.inl (Sum.inr (M₂.flip x₂)),
        Sum.inr true] := by
  have h₁ : b₁.1 c₁ = M₁.flip x₁ := by
    have := (mem_walk_iff M₁ (b₁.1 c₁) (b₁.1 c₁)).2 rfl
    rwa [hc₁, List.mem_singleton] at this
  obtain ⟨⟨o₁⟩, -⟩ := nonempty_orientation_and_firstSides M₁
  obtain ⟨⟨o₂⟩, -⟩ := nonempty_orientation_and_firstSides M₂
  have hi := ((sumInl o₁ o₂ b₁.1 b₂.1).walk_map c₁).symm
  have hj := ((sumInr o₁ o₂ b₁.1 b₂.1).walk_map c₂).symm
  rw [hc₁] at hi
  rw [hc₂] at hj
  rw [← h₁]
  refine (walk_tubeMap_single (base := ⟨sumBase b₁.1 b₂.1, face_sumBase b₁.2 b₂.2⟩)
    (Sum.inl_ne_inr (a := c₁) (b := c₂)) hi hj).trans ?_
  rw [h₁]
  rfl

variable (hf₁ : M₁.face (M₁.flip x₁) = c₁) (hne₁ : M₁.face x₁ ≠ c₁)
  (hf₂ : M₂.face (M₂.flip x₂) = c₂) (hne₂ : M₂.face x₂ ≠ c₂) (hY₁ : Y₁ (M₁.face x₁) = none)
  (hone₁ : ∀ f, Y₁ f = none → f = M₁.face x₁) (hY₂ : Y₂ (M₂.face x₂) = none)
  (hone₂ : ∀ f, Y₂ f = none → f = M₂.face x₂)

include hf₁ hne₁ hf₂ hne₂ hY₁ hone₁ hY₂ hone₂ in
/-- **The three 2-cells at the two loops.** -/
theorem cells_loops_tube :
    let N := tubeMap (sumMap M₁ M₂) ⟨sumBase b₁.1 b₂.1, face_sumBase b₁.2 b₂.2⟩
      (Sum.inl_ne_inr (a := c₁) (b := c₂))
    let Z := leftDualColours (tubeColours (Sum.inl c₁) (Sum.inr c₂) (Sum.elim Y₁ Y₂))
    let e₁ : (D₁ ⊕ D₂) ⊕ Bool := Sum.inl (Sum.inl x₁)
    let e₂ : (D₁ ⊕ D₂) ⊕ Bool := Sum.inl (Sum.inr (M₂.flip x₂))
    N.face e₁ ≠ N.face (N.flip e₁) ∧ N.face e₂ = N.face (N.flip e₁) ∧
      N.face (N.flip e₂) ≠ N.face e₁ ∧ N.face (N.flip e₂) ≠ N.face (N.flip e₁) ∧
      Z (N.face e₁) = none ∧ Z (N.face (N.flip e₁)) = none ∧ Z (N.face (N.flip e₂)) = none ∧
      (N.face e₁).1 = Sum.inl (M₁.face x₁) ∧ (N.face (N.flip e₁)).1 = Sum.inl c₁ ∧
      (N.face (N.flip e₂)).1 = Sum.inr (M₂.face x₂) ∧
      ∀ z, Z (N.face z) = none → N.face z = N.face e₁ ∨ N.face z = N.face (N.flip e₁) ∨
        N.face z = N.face (N.flip e₂) := by
  classical
  intro N Z e₁ e₂
  have hval : ∀ z, (N.face (Sum.inl z)).1 =
      if (sumMap M₁ M₂).face z = Sum.inr c₂ then Sum.inl c₁ else (sumMap M₁ M₂).face z :=
    fun z => coe_tubeFace _ _ _
  have v₁ : (N.face e₁).1 = Sum.inl (M₁.face x₁) :=
    (hval (Sum.inl x₁)).trans (if_neg Sum.inl_ne_inr)
  have v₁' : (N.face (N.flip e₁)).1 = Sum.inl c₁ :=
    ((hval (Sum.inl (M₁.flip x₁))).trans (if_neg Sum.inl_ne_inr)).trans (congrArg Sum.inl hf₁)
  have v₂ : (N.face e₂).1 = Sum.inl c₁ := (hval _).trans (if_pos (congrArg Sum.inr hf₂))
  have v₂' : (N.face (N.flip e₂)).1 = Sum.inr (M₂.face x₂) := by
    show (N.face (Sum.inl (Sum.inr (M₂.flip (M₂.flip x₂))))).1 = _
    rw [M₂.flip_flip]
    exact (hval _).trans (if_neg fun e => hne₂ (Sum.inr_injective e))
  have hZ : ∀ a, Z a = none ↔ tubeColours (Sum.inl c₁) (Sum.inr c₂) (Sum.elim Y₁ Y₂) a = none :=
    fun a => by unfold Z; exact Option.map_eq_none_iff
  refine ⟨fun e => hne₁ (Sum.inl_injective (v₁.symm.trans ((congrArg Subtype.val e).trans v₁'))),
    Subtype.ext (v₂.trans v₁'.symm),
    fun e => Sum.inr_ne_inl (v₂'.symm.trans ((congrArg Subtype.val e).trans v₁)),
    fun e => Sum.inr_ne_inl (v₂'.symm.trans ((congrArg Subtype.val e).trans v₁')),
    (hZ _).2 ?_, (hZ _).2 ?_, (hZ _).2 ?_, v₁, v₁', v₂', fun z hz => ?_⟩
  · simp [tubeColours, v₁, hY₁]
  · simp [tubeColours, v₁']
  · simp [tubeColours, v₂', hY₂]
  have hz' := (hZ _).1 hz
  by_cases hc : (N.face z).1 = Sum.inl c₁
  · exact Or.inr (Or.inl (Subtype.ext (hc.trans v₁'.symm)))
  rw [tubeColours, if_neg hc] at hz'
  rcases ha : (N.face z).1 with a | a <;> rw [ha] at hz'
  · exact Or.inl (Subtype.ext (ha.trans ((congrArg Sum.inl (hone₁ a hz')).trans v₁.symm)))
  · exact Or.inr (Or.inr (Subtype.ext (ha.trans ((congrArg Sum.inr (hone₂ a hz')).trans v₂'.symm))))

end ShortProofs.TuraevViroExtended

end
