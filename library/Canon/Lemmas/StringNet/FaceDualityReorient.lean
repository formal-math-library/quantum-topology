/-
The duality of a face and the orientation of the edges.
-/
import Canon.Lemmas.StringNet.EdgeMoveChoices
import Canon.Lemmas.StringNet.LabelNatural

/-!
# The duality of a face is compatible with the orientation of the edges

When the colours of the two orientations of a face are read for another orientation of the edges,
their pairing does not change.

## Main results

* `StringNet.listMap_tensor_comp_wordEval`: morphisms that keep the pairings of the letters keep the
  nested caps of a word.
* `StringNet.faceDuality_reverseLeg`: the duality of a face for another orientation of the edges.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat

section Word

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {L : Type t} {g g' h h' : L → C}
  {p : ∀ x, ExactPairing (g x) (g' x)} {q : ∀ x, ExactPairing (h x) (h' x)}

/-- Morphisms that keep the pairings of the letters keep the nested caps of a word. -/
theorem listMap_tensor_comp_wordEval {a : ∀ x, g x ⟶ h x} {a' : ∀ x, g' x ⟶ h' x}
    (ha : ∀ x, (a' x ⊗ₘ a x) ≫ (q x).evaluation = (p x).evaluation) : ∀ w : List L,
      (listMap a' w.reverse ⊗ₘ listMap a w) ≫ wordEval h h' q w = wordEval g g' p w
  | [] => by
    change (𝟙 (𝟙_ C) ⊗ₘ 𝟙 (𝟙_ C)) ≫ _ = _
    rw [id_tensorHom_id]
    exact Category.id_comp _
  | x :: w => by
    rw [wordEval_cons, wordEval_cons, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
      listMap_reverseCons, Category.comp_id, listMap_cons, ← tensorHom_id]
    rw [← Category.id_comp (a x ⊗ₘ listMap a w), ← tensorHom_comp_tensorHom,
      Category.assoc, tensorHom_nestCap, ha, listMap_tensor_comp_wordEval ha w]

end Word

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)
  (o o' : Orientation M)

/-- The evaluation of the duality across an edge is the pairing of its two legs. -/
theorem legDuality_evaluation (X : E → C) (d : D) :
    (legDuality M o X d).evaluation = legPairing o X d := by
  have hs : ∀ (b : Bool) (Z : C), (signedDuality b Z).evaluation = signedPairing b Z := by
    rintro (_ | _) Z <;> rfl
  have key : ∀ {b b' : Bool} {Z Z' A : C} (h : b = b') (h' : Z = Z') (ε : signed b' Z' ⊗ A ⟶ 𝟙_ C),
      eqToHom (congrArg₂ signed h h') ▷ A ≫ ε =
        eqToHom (congrArg₂ (fun b Z => signed b Z ⊗ A) h h') ≫ ε := by
    rintro b _ Z _ A rfl rfl ε
    simp
  rw [legPairing, ← hs]
  exact key (o.2 d) (congrArg X (M.edge_flip_eq d)) _

/-- The evaluation of a face for another orientation of the edges. -/
theorem wordDuality_evaluation_reverseLeg (X : E → C)
    (base : {b : F → D // ∀ f, M.face (b f) = f}) (f : F) :
    (listMap (fun d => (reverseLegIso M.mirror (mirrorOrientation M o) (mirrorOrientation M o') X
          d).hom) (walk M.mirror ((mirrorBase M base).1 f)) ⊗ₘ
        listMap (fun d => (reverseLegIso M o o' X d).hom) (walk M (base.1 f))) ≫
          (wordDuality M o' (reverseColour M o o' X) base f).evaluation =
      (wordDuality M o X base f).evaluation := by
  have hev : ∀ (o : Orientation M) (X : E → C), (wordDuality M o X base f).evaluation =
      eqToHom (boundaryWord_mirror M o X base f) ▷ boundaryWord M o base.1 X f ≫
        wordEval (leg M o X) (fun d => leg M o X (M.flip d)) (legDuality M o X)
          (walk M (base.1 f)) := fun _ _ => rfl
  have key : ∀ {A B A' B' S T : C} (hA : A = A') (hB : B = B') {a : A ⟶ B} {a' : A' ⟶ B'}
      (_ : HEq a a') (c : S ⟶ T) (ε : B' ⊗ T ⟶ 𝟙_ C),
      (a ⊗ₘ c) ≫ eqToHom hB ▷ T ≫ ε = eqToHom hA ▷ S ≫ (a' ⊗ₘ c) ≫ ε := by
    rintro A B _ _ S T rfl rfl a a' ha c ε
    rw [eq_of_heq ha]
    simp
  have hw : walk M.mirror ((mirrorBase M base).1 f) = (walk M (base.1 f)).reverse.map M.flip :=
    walk_mirror_rot M (M' := M.mirror) rfl rfl _
  rw [hev, hev]
  refine (key (boundaryWord_mirror M o X base f) _
    ((congr_arg_heq (listMap _) hw).trans (heq_listMap_map M.flip _ _)) _ _).trans ?_
  refine congrArg (_ ≫ ·) (listMap_tensor_comp_wordEval (fun d => ?_) _)
  have h := reverseLegIso_tensor_comp_legPairing M o o' X d
  rw [← legDuality_evaluation, ← legDuality_evaluation] at h
  exact h

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [IsFusion k C]

/-- **The duality of a face for another orientation of the edges.** When the colours of the two
orientations of a face are read for another orientation of the edges, their pairing does not
change. -/
theorem faceDuality_reverseLeg (X : E → C) (base : {b : F → D // ∀ f, M.face (b f) = f}) (f : F)
    (χ : 𝟙_ C ⟶ boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 X f)
    (ψ : 𝟙_ C ⟶ boundaryWord M o base.1 X f) :
    faceDuality M o' k (reverseColour M o o' X) base f
        (χ ≫ listMap (fun d => (reverseLegIso M.mirror (mirrorOrientation M o)
          (mirrorOrientation M o') X d).hom) (walk M.mirror ((mirrorBase M base).1 f)))
        (ψ ≫ listMap (fun d => (reverseLegIso M o o' X d).hom) (walk M (base.1 f))) =
      faceDuality M o k X base f χ ψ := by
  refine smul_id_injective k
    (id_ne_zero_of_bijective_algebraMap (IsFusion.unit_end (k := k) (C := C))) ?_
  change _ • 𝟙 (𝟙_ C) = _ • 𝟙 (𝟙_ C)
  rw [← faceDuality_spec, ← faceDuality_spec, ← wordDuality_evaluation_reverseLeg M o o' X base f]
  exact congrArg _ (tensorHom_comp_tensorHom_assoc _ _ _ _ _).symm

end StringNet
