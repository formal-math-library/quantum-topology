/-
The drawing of a word with one more strand that begins inside.
-/
import Canon.Lemmas.RefinedNotions.InvariantStates.Rows
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.WordSphere

/-!
# A strand that begins inside

The unit added at the end of a word is the value of a drawing: the letters run straight up, and
behind them a strand with the colour of the unit begins at a coupon.

## Main definitions

* `RefinedNotions.InvariantStates.stub`: the drawing.

## Main results

* `RefinedNotions.InvariantStates.eval_stub`: its value.
-/

open BordismPresentation.ModularFunctor CategoryTheory DefectTQFT.RTDefect MonoidalCategory
  RibbonDiagramB TensorCat

noncomputable section

universe v u

namespace RefinedNotions.InvariantStates

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The unit added at the end of a word. -/
def wordUnit : ∀ L : List C, tensorWord L ⟶ tensorWord (L ++ [𝟙_ C])
  | [] => (λ_ (𝟙_ C)).inv
  | V :: L => V ◁ wordUnit L

instance isIso_wordUnit : ∀ L : List C, IsIso (wordUnit L)
  | [] => inferInstanceAs (IsIso (λ_ (𝟙_ C)).inv)
  | V :: L => have := isIso_wordUnit L; inferInstanceAs (IsIso (V ◁ wordUnit L))

theorem wordUnit_eq {L L' : List C} (h : L = L') :
    wordUnit L' = eqToHom (congrArg tensorWord h.symm) ≫ wordUnit L ≫
      eqToHom (congrArg (fun L => tensorWord (L ++ [𝟙_ C])) h) := by
  subst h
  simp

theorem orderedTensor_eq : ∀ {n : ℕ} (X : Fin n → C), orderedTensor X = tensorWord (List.ofFn X)
  | 0, X => by rw [List.ofFn_zero]; rfl
  | n + 1, X => by
    rw [List.ofFn_succ]
    exact congrArg (X 0 ⊗ ·) (orderedTensor_eq fun i => X i.succ)

theorem addUnit_hom : ∀ {n : ℕ} (X : Fin n → C),
    (addUnit X).hom = eqToHom (orderedTensor_eq X) ≫ wordUnit (List.ofFn X)
  | 0, X => by
    rw [wordUnit_eq (L := []) (List.ofFn_zero (f := X)).symm, eqToHom_trans_assoc]
    exact (Category.id_comp ((λ_ (𝟙_ C)).inv ≫ eqToHom _)).symm
  | n + 1, X => by
    rw [wordUnit_eq (List.ofFn_succ (f := X)).symm, eqToHom_trans_assoc]
    show X 0 ◁ (addUnit fun i => X i.succ).hom ≫ eqToHom (by rw [List.ofFn_succ]; rfl) = _
    rw [addUnit_hom fun i => X i.succ, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.whiskerLeft_eqToHom, Category.assoc]
    rfl

theorem rowIso_hom {n : ℕ} (X : Fin n → C) :
    (rowIso X).hom = eqToHom (orderedTensor_eq X) ≫ wordUnit (List.ofFn X) ≫
      eqToHom (congrArg tensorWord (rowWord_eq X).symm) := by
  simp only [rowIso, Iso.trans_hom, addUnit_hom, eqToIso.hom, Category.assoc]

variable [RightRigidCategory C]

/-- The drawing of the letters of a word with a strand that begins at the end. -/
def stub : ∀ L : List C, RibbonDiagramB C (wordRow L) (wordRow (L ++ [𝟙_ C]))
  | [] => .coupon .unit ((FreeMonoidalCategory.of (𝟙_ C, true)).tensor .unit) (λ_ (𝟙_ C)).inv
  | V :: L => (RibbonDiagramB.id (.of (V, true))).tensor (stub L)

theorem eval_stub [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) : ∀ L : List C, (stub L).eval θ =
    eqToHom (obj_wordRow L) ≫ wordUnit L ≫ eqToHom (obj_wordRow (L ++ [𝟙_ C])).symm
  | [] => by
    show (λ_ (𝟙_ C)).inv = _
    exact (Category.comp_id _).symm.trans (Category.id_comp _).symm
  | V :: L => by
    show 𝟙 V ⊗ₘ (stub L).eval θ = _
    rw [eval_stub θ L, id_tensorHom, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_eqToHom,
      MonoidalCategory.whiskerLeft_eqToHom]
    rfl

end RefinedNotions.InvariantStates
