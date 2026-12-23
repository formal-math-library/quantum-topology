/-
The invariant of a coloured closed braid depends on the braid alone.
-/
import Canon.DefectTQFT.HQFT.SurgeryInvariant
import Canon.Lemmas.Braid.Basic

/-!
# The braid relations for strands with colours in a crossed category

The morphisms of the crossings of coloured strands satisfy the relations of the braid group, so that
two words of one braid have the same morphism, and their closures have the same invariant.

## Main results

* `Supplements.crossHom_braid`, `Supplements.crossHom_comm`, `Supplements.crossHom_not`: the
  relation of three neighbouring strands, far commutativity and the cancellation of a crossing and
  its inverse.
* `Supplements.wordHom_eq_of_mk_eq`: words of one braid have the same morphism.
* `Supplements.colouredBraidTrace_eq_of_mk_eq`: their closures have the same invariant.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT
open Functor.OplaxMonoidal

universe w w' v u

noncomputable section

namespace Supplements

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C)

/-- **The crossed Yang–Baxter equation.** -/
theorem crossed_yangBaxter (g h : G) (X Y Z : C) (hX : S.grading.component g X)
    (hY : S.grading.component h Y) :
    (S.braiding g X hX Y).hom ▷ Z ≫ (α_ _ _ _).hom ≫
        (S.action.F g).obj Y ◁ (S.braiding g X hX Z).hom ≫ (α_ _ _ _).inv ≫
        ((S.braiding (g * h * g⁻¹) ((S.action.F g).obj Y) (S.map_component g h Y hY)
          ((S.action.F g).obj Z)).hom ≫
        ((S.action.γ (g * h * g⁻¹) g).hom.app Z ≫
          eqToHom (congrArg (fun m => (S.action.F m).obj Z) (inv_mul_cancel_right (g * h) g))) ▷
            (S.action.F g).obj Y) ▷ X =
      (α_ X Y Z).hom ≫ X ◁ (S.braiding h Y hY Z).hom ≫ (α_ _ _ _).inv ≫
        ((S.braiding g X hX ((S.action.F h).obj Z)).hom ≫ (S.action.γ g h).hom.app Z ▷ X) ▷ Y ≫
        (α_ _ _ _).hom ≫ (S.action.F (g * h)).obj Z ◁ (S.braiding g X hX Y).hom ≫
          (α_ _ _ _).inv := by
  have h1 := S.hexagon_forward g X hX Y Z
  have h2 := S.hexagon_forward g X hX ((S.action.F h).obj Z) Y
  have h3 := S.braiding_naturality_right g X hX (S.braiding h Y hY Z).hom
  have h4 := S.braiding_action g h Y hY Z
  rw [← reassoc_of% h1, Iso.hom_inv_id_assoc, ← comp_whiskerRight, ← h4]
  simp only [comp_whiskerRight]
  rw [← reassoc_of% h3]
  have h5 : (S.braiding g X hX ((S.action.F h).obj Z ⊗ Y)).hom ≫
      δ (S.action.F g) ((S.action.F h).obj Z) Y ▷ X = (α_ _ _ _).inv ≫
        (S.braiding g X hX ((S.action.F h).obj Z)).hom ▷ Y ≫ (α_ _ _ _).hom ≫
          (S.action.F g).obj ((S.action.F h).obj Z) ◁ (S.braiding g X hX Y).hom ≫
            (α_ _ _ _).inv := by
    rw [← reassoc_of% h2]
    simp
  rw [reassoc_of% h5]
  simp only [Category.assoc]
  rw [← associator_inv_naturality_left, whisker_exchange_assoc, associator_naturality_left_assoc]
  rfl

/-- The positive crossing of an object `X` of degree `g` over the object `U` moved by `b`. -/
def crossOver (g : G) (X : C) (hX : S.grading.component g X) (b : G) (U : C) :
    X ⊗ (S.action.F b).obj U ⟶ (S.action.F (g * b)).obj U ⊗ X :=
  (S.braiding g X hX ((S.action.F b).obj U)).hom ≫ (S.action.γ g b).hom.app U ▷ X

omit [Preadditive C] in
/-- Morphisms on the strand that ends on the left pass the crossing of the two others. -/
theorem whisker_past_crossing {A B B' X Y Y' Z : C} (c : X ⊗ Z ⟶ Y ⊗ X) (u : Y ⟶ Y') (p : A ⟶ B')
    (q : B' ⟶ B) :
    (α_ A X Z).hom ≫ A ◁ c ≫ (α_ A Y X).inv ≫ ((p ≫ q) ▷ Y ≫ B ◁ u) ▷ X =
      (p ▷ X) ▷ Z ≫ (α_ B' X Z).hom ≫ B' ◁ (c ≫ u ▷ X) ≫ (α_ B' Y' X).inv ≫ (q ▷ Y') ▷ X := by
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
  simp only [comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp,
    associator_inv_naturality_left_assoc, associator_inv_naturality_middle_assoc]
  simp only [← comp_whiskerRight, whisker_exchange]
  simp only [comp_whiskerRight, Category.assoc]

/-- **The braid relation for three strands.** -/
theorem crossOver_braid (g h : G) {m : G} (hm : m = g * h * g⁻¹) (X : C)
    (hX : S.grading.component g X) (b : G) (U : C)
    (hU : S.grading.component h ((S.action.F b).obj U))
    (hU' : S.grading.component m ((S.action.F (g * b)).obj U)) (c : G) (W : C) :
    crossOver S g X hX b U ▷ (S.action.F c).obj W ≫ (α_ _ _ _).hom ≫
        (S.action.F (g * b)).obj U ◁ crossOver S g X hX c W ≫ (α_ _ _ _).inv ≫
        crossOver S m ((S.action.F (g * b)).obj U) hU' (g * c) W ▷ X =
      (α_ _ _ _).hom ≫ X ◁ crossOver S h ((S.action.F b).obj U) hU c W ≫ (α_ _ _ _).inv ≫
        crossOver S g X hX (h * c) W ▷ (S.action.F b).obj U ≫ (α_ _ _ _).hom ≫
        (S.action.F (g * (h * c))).obj W ◁ crossOver S g X hX b U ≫ (α_ _ _ _).inv ≫
          (eqToHom (congrArg (fun m => (S.action.F m).obj W)
            (by subst hm; simp [mul_assoc] : g * (h * c) = m * (g * c))) ▷ _) ▷ _ := by
  subst hm
  have key := crossed_yangBaxter S g h X ((S.action.F b).obj U) ((S.action.F c).obj W) hX hU
  have claim1 : (S.action.γ g b).hom.app U ▷ (S.action.F g).obj ((S.action.F c).obj W) ≫
      (S.action.F (g * b)).obj U ◁ (S.action.γ g c).hom.app W ≫
        crossOver S (g * h * g⁻¹) ((S.action.F (g * b)).obj U) hU' (g * c) W =
      (S.braiding (g * h * g⁻¹) ((S.action.F g).obj ((S.action.F b).obj U))
        (S.map_component _ _ _ hU) ((S.action.F g).obj ((S.action.F c).obj W))).hom ≫
      ((S.action.γ (g * h * g⁻¹) g).hom.app ((S.action.F c).obj W) ≫
        eqToHom (congrArg (fun m => (S.action.F m).obj ((S.action.F c).obj W))
          (inv_mul_cancel_right (g * h) g))) ▷ _ ≫
      ((S.action.γ (g * h) c).hom.app W ≫
        eqToHom (congrArg (fun m => (S.action.F m).obj W)
          (by simp [mul_assoc] : g * h * c = g * h * g⁻¹ * (g * c)))) ▷ _ ≫
      _ ◁ (S.action.γ g b).hom.app U := by
    have h3 := S.braiding_naturality_right (g * h * g⁻¹) ((S.action.F (g * b)).obj U) hU'
      ((S.action.γ g c).hom.app W)
    have h4 := S.braiding_naturality_left (g * h * g⁻¹) (S.map_component _ _ _ hU) hU'
      ((S.action.γ g b).hom.app U) ((S.action.F g).obj ((S.action.F c).obj W))
    have h5 := S.action.assoc (g * h * g⁻¹) g c W
    have h6 : ∀ {m n : G} (e : m = n), eqToHom (congrArg
        (fun m => (S.action.F m).obj ((S.action.F c).obj W)) e) ≫ (S.action.γ n c).hom.app W =
          (S.action.γ m c).hom.app W ≫
            eqToHom (congrArg (fun m => (S.action.F (m * c)).obj W) e) := by
      rintro m _ rfl
      simp
    rw [crossOver]
    erw [reassoc_of% h3, reassoc_of% h4]
    simp only [← comp_whiskerRight_assoc, Category.assoc]
    rw [reassoc_of% h6 (inv_mul_cancel_right (g * h) g), reassoc_of% h5]
    simp only [eqToHom_trans, Category.comp_id, eqToHom_refl]
    rw [comp_whiskerRight_assoc, ← whisker_exchange, ← whisker_exchange_assoc]
    rfl
  have claim2 : X ◁ (S.action.γ h c).hom.app W ≫ crossOver S g X hX (h * c) W =
      (S.braiding g X hX ((S.action.F h).obj ((S.action.F c).obj W))).hom ≫
      ((S.action.γ g h).hom.app ((S.action.F c).obj W)) ▷ _ ≫
      ((S.action.γ (g * h) c).hom.app W ≫
        eqToHom (congrArg (fun m => (S.action.F m).obj W) (mul_assoc _ _ _))) ▷ _ := by
    have h3 := S.braiding_naturality_right g X hX ((S.action.γ h c).hom.app W)
    have h4 := S.action.assoc g h c W
    rw [crossOver]
    erw [reassoc_of% h3]
    rw [← comp_whiskerRight, ← comp_whiskerRight]
    congr 2
    rw [reassoc_of% h4]
    simp
  calc _ = (S.braiding g X hX ((S.action.F b).obj U)).hom ▷ (S.action.F c).obj W ≫
        (α_ _ _ _).hom ≫ (S.action.F g).obj ((S.action.F b).obj U) ◁
          (S.braiding g X hX ((S.action.F c).obj W)).hom ≫ (α_ _ _ _).inv ≫
        ((S.action.γ g b).hom.app U ▷ (S.action.F g).obj ((S.action.F c).obj W) ≫
          (S.action.F (g * b)).obj U ◁ (S.action.γ g c).hom.app W ≫
          crossOver S (g * h * g⁻¹) ((S.action.F (g * b)).obj U) hU' (g * c) W) ▷ X := by
        generalize crossOver S (g * h * g⁻¹) ((S.action.F (g * b)).obj U) hU' (g * c) W = f
        simp only [crossOver, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
        have e1 := associator_naturality_left ((S.action.γ g b).hom.app U) X ((S.action.F c).obj W)
        have e2 := whisker_exchange ((S.action.γ g b).hom.app U)
          (S.braiding g X hX ((S.action.F c).obj W)).hom
        have e3 := associator_inv_naturality_middle ((S.action.F (g * b)).obj U)
          ((S.action.γ g c).hom.app W) X
        have e4 := associator_inv_naturality_left ((S.action.γ g b).hom.app U)
          ((S.action.F g).obj ((S.action.F c).obj W)) X
        erw [reassoc_of% e1, ← reassoc_of% e2, reassoc_of% e3, reassoc_of% e4]
    _ = (α_ _ _ _).hom ≫ X ◁ (S.braiding h ((S.action.F b).obj U) hU
          ((S.action.F c).obj W)).hom ≫ (α_ _ _ _).inv ≫
        (X ◁ (S.action.γ h c).hom.app W ≫ crossOver S g X hX (h * c) W) ▷ (S.action.F b).obj U ≫
        (α_ _ _ _).hom ≫ (S.action.F (g * (h * c))).obj W ◁ crossOver S g X hX b U ≫
          (α_ _ _ _).inv ≫ (eqToHom (congrArg (fun m => (S.action.F m).obj W)
            (by simp [mul_assoc] : g * (h * c) = g * h * g⁻¹ * (g * c))) ▷ _) ▷ _ := by
        rw [claim1, claim2]
        rw [← Category.assoc (S.braiding (g * h * g⁻¹) _ _ _).hom, comp_whiskerRight _ _ X,
          ← Category.assoc (α_ _ _ _).inv, ← Category.assoc (_ ◁ _),
          ← Category.assoc (α_ _ _ _).hom, ← Category.assoc (_ ▷ (S.action.F c).obj W), key]
        have e1 := whisker_past_crossing (S.braiding g X hX ((S.action.F b).obj U)).hom
          ((S.action.γ g b).hom.app U) ((S.action.γ (g * h) c).hom.app W ≫
            eqToHom (congrArg (fun m => (S.action.F m).obj W) (mul_assoc g h c)))
          (eqToHom (congrArg (fun m => (S.action.F m).obj W)
            (by simp [mul_assoc] : g * (h * c) = g * h * g⁻¹ * (g * c))))
        simp only [crossOver, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
          at e1 ⊢
        refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
          (congrArg (_ ≫ ·) (Eq.trans ?_ e1)))))
        refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)))
        have e3 : ∀ {m n l : G} (e : m = n) (e' : n = l) (Y : C),
            eqToHom (congrArg (fun m => (S.action.F m).obj W) (e.trans e')) ▷ Y ▷ X =
              eqToHom (congrArg (fun m => (S.action.F m).obj W) e) ▷ Y ▷ X ≫
                eqToHom (congrArg (fun m => (S.action.F m).obj W) e') ▷ Y ▷ X := by
          rintro _ _ _ rfl rfl _
          simp
        rw [← reassoc_of% e3 (mul_assoc g h c)
          (by simp [mul_assoc] : g * (h * c) = g * h * g⁻¹ * (g * c))]
    _ = _ := by
        generalize crossOver S g X hX (h * c) W = f
        simp only [crossOver, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
        have e1 := associator_inv_naturality_middle X ((S.action.γ h c).hom.app W)
          ((S.action.F b).obj U)
        erw [reassoc_of% e1]

variable {ι : Type} (d : ι → G) (V : ι → C) (hV : ∀ c, S.grading.component (d c) (V c))

omit [Preadditive C] in
/-- The braid relation for three strands holds with further strands on the right. -/
theorem braid_whisker {A B Z R B₁ Z₁ Z₂ Z₃ Z₄ : C} {f : A ⊗ B ⟶ B₁ ⊗ A} {g : A ⊗ Z ⟶ Z₁ ⊗ A}
    {h : B₁ ⊗ Z₁ ⟶ Z₄ ⊗ B₁} {g' : B ⊗ Z ⟶ Z₂ ⊗ B} {h' : A ⊗ Z₂ ⟶ Z₃ ⊗ A} {e : Z₃ ⟶ Z₄}
    (H : f ▷ Z ≫ (α_ _ _ _).hom ≫ B₁ ◁ g ≫ (α_ _ _ _).inv ≫ h ▷ A =
      (α_ _ _ _).hom ≫ A ◁ g' ≫ (α_ _ _ _).inv ≫ h' ▷ B ≫ (α_ _ _ _).hom ≫ Z₃ ◁ f ≫
        (α_ _ _ _).inv ≫ (e ▷ B₁) ▷ A) :
    ((α_ _ _ _).inv ≫ f ▷ (Z ⊗ R) ≫ (α_ _ _ _).hom) ≫
        B₁ ◁ ((α_ _ _ _).inv ≫ g ▷ R ≫ (α_ _ _ _).hom) ≫
          ((α_ _ _ _).inv ≫ h ▷ (A ⊗ R) ≫ (α_ _ _ _).hom) =
      A ◁ ((α_ _ _ _).inv ≫ g' ▷ R ≫ (α_ _ _ _).hom) ≫
        ((α_ _ _ _).inv ≫ h' ▷ (B ⊗ R) ≫ (α_ _ _ _).hom) ≫
          Z₃ ◁ ((α_ _ _ _).inv ≫ f ▷ R ≫ (α_ _ _ _).hom) ≫ e ▷ (B₁ ⊗ A ⊗ R) := by
  have := congrArg (fun x => A ◁ (α_ B Z R).inv ≫ (α_ A (B ⊗ Z) R).inv ≫ (α_ A B Z).inv ▷ R ≫
    x ▷ R ≫ (α_ (Z₄ ⊗ B₁) A R).hom ≫ (α_ Z₄ B₁ (A ⊗ R)).hom) H
  refine Eq.trans ?_ (this.trans ?_)
  · monoidal
  · monoidal

/-- Equal rows have the same objects: only the first strand differs. -/
theorem eqToHom_rowObj_cons {a a' : G × ι} (h : a = a') (r : List (G × ι)) :
    eqToHom (congrArg (rowObj S V) (congrArg (· :: r) h)) =
      eqToHom (congrArg (fun a : G × ι => (S.action.F a.1).obj (V a.2)) h) ▷ rowObj S V r := by
  subst h
  exact (id_whiskerRight _ _).symm

/-- Equal rows have the same objects: behind a common strand. -/
theorem whiskerLeft_eqToHom_rowObj (a : G × ι) {r r' : List (G × ι)} (h : r = r') :
    (S.action.F a.1).obj (V a.2) ◁ eqToHom (congrArg (rowObj S V) h) =
      eqToHom (congrArg (rowObj S V) (congrArg (a :: ·) h)) := by
  subst h
  exact MonoidalCategory.whiskerLeft_id _ _

/-- The braid relation for rows. -/
theorem crossRow_braid : ∀ (i : ℕ) (r : List (G × ι)), i + 2 < r.length →
    crossRow d i true (crossRow d (i + 1) true (crossRow d i true r)) =
      crossRow d (i + 1) true (crossRow d i true (crossRow d (i + 1) true r))
  | 0, a :: b :: c :: r, _ => by simp [crossRow, strandDegree, mul_assoc]
  | i + 1, a :: r, h => congrArg (a :: ·) (crossRow_braid i r (Nat.lt_of_succ_lt_succ h))
  | 0, [], h => by simp at h
  | 0, [_], h => by simp at h
  | 0, [_, _], h => by simp at h
  | i + 1, [], h => by simp at h

/-- **The braid relation** for the morphisms of the crossings. -/
theorem crossHom_braid : ∀ (i : ℕ) (r : List (G × ι)) (h : i + 2 < r.length),
    crossHom S d V hV i true r ≫ crossHom S d V hV (i + 1) true (crossRow d i true r) ≫
        crossHom S d V hV i true (crossRow d (i + 1) true (crossRow d i true r)) =
      crossHom S d V hV (i + 1) true r ≫ crossHom S d V hV i true (crossRow d (i + 1) true r) ≫
        crossHom S d V hV (i + 1) true (crossRow d i true (crossRow d (i + 1) true r)) ≫
          eqToHom (congrArg (rowObj S V) (crossRow_braid d i r h).symm)
  | 0, a :: b :: c :: r, h => by
    have hm : strandDegree d (strandDegree d a * b.1, b.2) =
        strandDegree d a * strandDegree d b * (strandDegree d a)⁻¹ := by
      simp [strandDegree, mul_assoc]
    have key := crossOver_braid S (strandDegree d a) (strandDegree d b) hm
      ((S.action.F a.1).obj (V a.2)) (S.map_component a.1 (d a.2) _ (hV a.2)) b.1 (V b.2)
      (S.map_component b.1 (d b.2) _ (hV b.2))
      (S.map_component (strandDegree d a * b.1) (d b.2) _ (hV b.2)) c.1 (V c.2)
    have := braid_whisker (R := rowObj S V r) key
    have hrow : ((strandDegree d a * (strandDegree d b * c.1), c.2) : G × ι) =
        (strandDegree d (strandDegree d a * b.1, b.2) * (strandDegree d a * c.1), c.2) :=
      Prod.ext (by simp [strandDegree, mul_assoc]) rfl
    exact this.trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
      (eqToHom_rowObj_cons S V hrow ((strandDegree d a * b.1, b.2) :: a :: r)).symm)))
  | i + 1, a :: r, h => by
    have := congrArg ((S.action.F a.1).obj (V a.2) ◁ ·)
      (crossHom_braid i r (Nat.lt_of_succ_lt_succ h))
    simp only [MonoidalCategory.whiskerLeft_comp] at this
    exact this.trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
      (whiskerLeft_eqToHom_rowObj S V a
        (crossRow_braid d i r (Nat.lt_of_succ_lt_succ h)).symm))))
  | 0, [], h => by simp at h
  | 0, [_], h => by simp at h
  | 0, [_, _], h => by simp at h
  | i + 1, [], h => by simp at h

/-- Crossings of strands that are not neighbours commute, on rows. -/
theorem crossRow_comm (e e' : Bool) : ∀ (i j : ℕ) (_ : i + 2 ≤ j) (r : List (G × ι)),
    crossRow d i e (crossRow d j e' r) = crossRow d j e' (crossRow d i e r)
  | 0, 0, h, _ => by simp at h
  | 0, 1, h, _ => by simp at h
  | _ + 1, 0, h, _ => by simp at h
  | 0, _ + 2, _, [] => by cases e <;> rfl
  | 0, _ + 2, _, [_] => by cases e <;> rfl
  | 0, _ + 2, _, _ :: _ :: _ => by cases e <;> rfl
  | _ + 1, _ + 1, _, [] => rfl
  | i + 1, j + 1, h, a :: r => congrArg (a :: ·) (crossRow_comm e e' i j (by omega) r)

omit [Preadditive C] in
/-- Morphisms on different parts of a row commute. -/
theorem exchange_rows {A B A' B' R R' : C} (f : A ⊗ B ⟶ A' ⊗ B') (g : R ⟶ R') :
    ((α_ A B R).inv ≫ f ▷ R ≫ (α_ A' B' R).hom) ≫ A' ◁ B' ◁ g =
      A ◁ B ◁ g ≫ (α_ A B R').inv ≫ f ▷ R' ≫ (α_ A' B' R').hom := by
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  simp

/-- **Far commutativity** for the morphisms of the crossings. -/
theorem crossHom_comm (e e' : Bool) : ∀ (i j : ℕ) (h : i + 2 ≤ j) (r : List (G × ι)),
    crossHom S d V hV i e r ≫ crossHom S d V hV j e' (crossRow d i e r) =
      crossHom S d V hV j e' r ≫ crossHom S d V hV i e (crossRow d j e' r) ≫
        eqToHom (congrArg (rowObj S V) (crossRow_comm d e e' i j h r))
  | 0, 0, h, _ => by simp at h
  | 0, 1, h, _ => by simp at h
  | _ + 1, 0, h, _ => by simp at h
  | 0, _ + 2, _, [] => by cases e <;> simp [crossHom, crossRow]
  | 0, _ + 2, _, [_] => by cases e <;> simp [crossHom, crossRow] <;> rfl
  | 0, j + 2, _, a :: b :: r => by
    cases e
    · refine (exchange_rows _ (crossHom S d V hV j e' r)).trans ?_
      exact congrArg (_ ≫ ·) (Category.comp_id _).symm
    · refine (exchange_rows _ (crossHom S d V hV j e' r)).trans ?_
      exact congrArg (_ ≫ ·) (Category.comp_id _).symm
  | _ + 1, _ + 1, _, [] => by simp [crossHom, crossRow]
  | i + 1, j + 1, h, a :: r => by
    have := congrArg ((S.action.F a.1).obj (V a.2) ◁ ·)
      (crossHom_comm e e' i j (by omega) r)
    simp only [MonoidalCategory.whiskerLeft_comp] at this
    exact this.trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
      (whiskerLeft_eqToHom_rowObj S V a (crossRow_comm d e e' i j (by omega) r))))

/-- The crossings of a strand pair undo each other, on rows. -/
theorem crossRow_not : ∀ (i : ℕ) (e : Bool) (r : List (G × ι)),
    crossRow d i (!e) (crossRow d i e r) = r
  | 0, true, a :: _ :: r => congrArg (a :: · :: r) (Prod.ext (inv_mul_cancel_left _ _) rfl)
  | 0, false, _ :: b :: r => congrArg (· :: b :: r) (Prod.ext (mul_inv_cancel_left _ _) rfl)
  | i + 1, e, a :: r => congrArg (a :: ·) (crossRow_not i e r)
  | 0, true, [] => rfl
  | 0, true, [_] => rfl
  | 0, false, [] => rfl
  | 0, false, [_] => rfl
  | _ + 1, _, [] => rfl

/-- A negative crossing undoes the positive one below it. -/
theorem crossOver_comp_inv (g : G) (X : C) (hX : S.grading.component g X) (b m : G) (U : C)
    (hm : g * b = g * m) :
    crossOver S g X hX b U ≫ (eqToHom (congrArg (fun m => (S.action.F m).obj U) hm) ≫
        (S.action.γ g m).inv.app U) ▷ X ≫ (S.braiding g X hX ((S.action.F m).obj U)).inv =
      X ◁ eqToHom (congrArg (fun m => (S.action.F m).obj U) (mul_left_cancel hm)) := by
  obtain rfl := mul_left_cancel hm
  simp [crossOver]

/-- A positive crossing undoes the negative one below it. -/
theorem inv_comp_crossOver (g : G) (X : C) (hX : S.grading.component g X) (b m : G) (U : C)
    (hm : b = g * m) :
    ((eqToHom (congrArg (fun m => (S.action.F m).obj U) hm) ≫
        (S.action.γ g m).inv.app U) ▷ X ≫ (S.braiding g X hX ((S.action.F m).obj U)).inv) ≫
      crossOver S g X hX m U =
      eqToHom (congrArg (fun m => (S.action.F m).obj U) hm) ▷ X := by
  subst hm
  simp [crossOver]

omit [Preadditive C] in
/-- Two morphisms of the first two strands of a row. -/
theorem comp_rows {A B A' B' A'' B'' R : C} (f : A ⊗ B ⟶ A' ⊗ B') (g : A' ⊗ B' ⟶ A'' ⊗ B'') :
    ((α_ A B R).inv ≫ f ▷ R ≫ (α_ A' B' R).hom) ≫
        ((α_ A' B' R).inv ≫ g ▷ R ≫ (α_ A'' B'' R).hom) =
      (α_ A B R).inv ≫ (f ≫ g) ▷ R ≫ (α_ A'' B'' R).hom := by
  simp

omit [Preadditive C] in
/-- A morphism of the second strand of a row. -/
theorem second_of_row {A B B' R : C} (f : B ⟶ B') :
    (α_ A B R).inv ≫ (A ◁ f) ▷ R ≫ (α_ A B' R).hom = A ◁ f ▷ R := by
  simp

/-- **Cancellation** of the two crossings of a pair of strands. -/
theorem crossHom_not : ∀ (i : ℕ) (e : Bool) (r : List (G × ι)),
    crossHom S d V hV i e r ≫ crossHom S d V hV i (!e) (crossRow d i e r) =
      eqToHom (congrArg (rowObj S V) (crossRow_not d i e r).symm)
  | 0, true, a :: b :: r => by
    have := crossOver_comp_inv S (strandDegree d a) _ (S.map_component a.1 (d a.2) _ (hV a.2)) b.1
      ((strandDegree d a)⁻¹ * (strandDegree d a * b.1)) (V b.2) (mul_inv_cancel_left _ _).symm
    have hb : b = ((strandDegree d a)⁻¹ * (strandDegree d a * b.1), b.2) :=
      Prod.ext (inv_mul_cancel_left _ _).symm rfl
    refine (comp_rows _ _).trans ?_
    refine (congrArg (fun f => (α_ _ _ _).inv ≫ f ▷ rowObj S V r ≫ (α_ _ _ _).hom) this).trans ?_
    exact (second_of_row _).trans ((congrArg ((S.action.F a.1).obj (V a.2) ◁ ·)
      (eqToHom_rowObj_cons S V hb r)).symm.trans
        (whiskerLeft_eqToHom_rowObj S V a (congrArg (· :: r) hb)))
  | 0, false, a :: b :: r => by
    have := inv_comp_crossOver S (strandDegree d b) _ (S.map_component b.1 (d b.2) _ (hV b.2)) a.1
      ((strandDegree d b)⁻¹ * a.1) (V a.2) (mul_inv_cancel_left _ _).symm
    have ha : a = (strandDegree d b * ((strandDegree d b)⁻¹ * a.1), a.2) :=
      Prod.ext (mul_inv_cancel_left _ _).symm rfl
    refine (comp_rows _ _).trans ?_
    refine (congrArg (fun f => (α_ _ _ _).inv ≫ f ▷ rowObj S V r ≫ (α_ _ _ _).hom) this).trans ?_
    refine Eq.trans ?_ (eqToHom_rowObj_cons S V ha (b :: r)).symm
    simp [rowObj]
  | i + 1, e, a :: r => by
    have := congrArg ((S.action.F a.1).obj (V a.2) ◁ ·) (crossHom_not i e r)
    simp only [MonoidalCategory.whiskerLeft_comp] at this
    exact this.trans (whiskerLeft_eqToHom_rowObj S V a (crossRow_not d i e r).symm)
  | 0, true, [] => Category.comp_id _
  | 0, true, [_] => Category.comp_id _
  | 0, false, [] => Category.comp_id _
  | 0, false, [_] => Category.comp_id _
  | _ + 1, _, [] => Category.comp_id _

/-- A crossing keeps the number of strands. -/
theorem length_crossRow : ∀ (i : ℕ) (e : Bool) (r : List (G × ι)),
    (crossRow d i e r).length = r.length
  | 0, true, [] => rfl
  | 0, true, [_] => rfl
  | 0, true, _ :: _ :: _ => rfl
  | 0, false, [] => rfl
  | 0, false, [_] => rfl
  | 0, false, _ :: _ :: _ => rfl
  | _ + 1, _, [] => rfl
  | i + 1, e, _ :: r => congrArg (· + 1) (length_crossRow i e r)

/-- A row of `n` strands with a morphism from `Z` to its object. -/
abbrev Drawn (n : ℕ) (Z : C) :=
  Σ r : {r : List (G × ι) // r.length = n}, (Z ⟶ rowObj S V r.1)

variable {S V} in
/-- Drawings with the same row and the same morphism are equal. -/
theorem Drawn.ext {n : ℕ} {Z : C} {x y : Drawn S V n Z} (h : x.1.1 = y.1.1)
    (h' : x.2 ≫ eqToHom (congrArg (rowObj S V) h) = y.2) : x = y := by
  obtain ⟨⟨r, hr⟩, f⟩ := x
  obtain ⟨⟨r', hr'⟩, f'⟩ := y
  obtain rfl : r = r' := h
  obtain rfl : f = f' := by simpa using h'
  rfl

/-- A crossing at the end of a drawing. -/
def Drawn.cross {n : ℕ} {Z : C} (i : ℕ) (e : Bool) (x : Drawn S V n Z) : Drawn S V n Z :=
  ⟨⟨crossRow d i e x.1.1, (length_crossRow d i e _).trans x.1.2⟩,
    x.2 ≫ crossHom S d V hV i e x.1.1⟩

/-- A crossing and its inverse cancel at the end of a drawing. -/
theorem Drawn.cross_not {n : ℕ} {Z : C} (i : ℕ) (e : Bool) (x : Drawn S V n Z) :
    Drawn.cross S d V hV i (!e) (Drawn.cross S d V hV i e x) = x := by
  refine Drawn.ext (crossRow_not d i e x.1.1) ?_
  change ((x.2 ≫ crossHom S d V hV i e x.1.1) ≫ crossHom S d V hV i (!e) _) ≫
    eqToHom (congrArg (rowObj S V) (crossRow_not d i e x.1.1)) = x.2
  rw [Category.assoc x.2, crossHom_not, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id]

/-- The generators of the braid group act on drawings. -/
def Drawn.generator (n : ℕ) (Z : C) (i : ℕ) : Equiv.Perm (Drawn S V n Z) where
  toFun := Drawn.cross S d V hV i true
  invFun := Drawn.cross S d V hV i false
  left_inv := Drawn.cross_not S d V hV i true
  right_inv := Drawn.cross_not S d V hV i false

/-- **Braids act on drawings.** -/
def Drawn.action (n : ℕ) (Z : C) : Braid.BraidGroup n →* Equiv.Perm (Drawn S V n Z) :=
  Braid.BraidGroup.lift (fun i => Drawn.generator S d V hV n Z i.val)
    (fun i j h => Equiv.ext fun x => by
      refine Drawn.ext (crossRow_comm d true true i j h x.1.1) ?_
      change ((x.2 ≫ crossHom S d V hV j true x.1.1) ≫ crossHom S d V hV i true _) ≫
        eqToHom (congrArg (rowObj S V) (crossRow_comm d true true i j h x.1.1)) =
          (x.2 ≫ crossHom S d V hV i true x.1.1) ≫ crossHom S d V hV j true _
      simp only [Category.assoc]
      exact congrArg (x.2 ≫ ·) (crossHom_comm S d V hV true true i j h x.1.1).symm)
    (fun i j h => Equiv.ext fun x => by
      obtain ⟨i, hi⟩ := i
      obtain ⟨j, hj⟩ := j
      obtain rfl : i + 1 = j := h
      have hx : i + 2 < x.1.1.length := by rw [x.1.2]; omega
      refine Drawn.ext (crossRow_braid d i x.1.1 hx) ?_
      change (((x.2 ≫ crossHom S d V hV i true x.1.1) ≫ crossHom S d V hV (i + 1) true _) ≫
        crossHom S d V hV i true _) ≫
          eqToHom (congrArg (rowObj S V) (crossRow_braid d i x.1.1 hx)) =
          ((x.2 ≫ crossHom S d V hV (i + 1) true x.1.1) ≫ crossHom S d V hV i true _) ≫
            crossHom S d V hV (i + 1) true _
      have := crossHom_braid S d V hV i x.1.1 hx
      simp only [Category.assoc]
      rw [reassoc_of% this]
      simp)

/-- The row at the top of a word has as many strands as the row at its bottom. -/
theorem length_wordRow {n : ℕ} : ∀ (w : List (Fin (n - 1) × Bool)) (r : List (G × ι)),
    (wordRow d w r).length = r.length
  | [], _ => rfl
  | _ :: w, r => (length_crossRow d _ _ _).trans (length_wordRow w r)

/-- The braid of a word acts by the row and the morphism of the word. -/
theorem Drawn.action_mk {n : ℕ} {Z : C} (w : List (Fin (n - 1) × Bool)) (x : Drawn S V n Z) :
    Drawn.action S d V hV n Z (Braid.BraidGroup.mk n (FreeGroup.mk w)) x =
      ⟨⟨wordRow d w x.1.1, (length_wordRow d w _).trans x.1.2⟩,
        x.2 ≫ wordHom S d V hV w x.1.1⟩ := by
  induction w with
  | nil =>
    refine (congrArg (· x) (map_one (Drawn.action S d V hV n Z))).trans ?_
    exact Drawn.ext rfl ((congrArg (· ≫ _) (Category.comp_id _).symm).trans (Category.comp_id _))
  | cons a w ih =>
    have h1 : FreeGroup.mk (a :: w) = FreeGroup.mk [a] * FreeGroup.mk w := rfl
    have h2 : ∀ y, Drawn.action S d V hV n Z (Braid.BraidGroup.mk n (FreeGroup.mk [a])) y =
        Drawn.cross S d V hV a.1 a.2 y := by
      intro y
      obtain ⟨i, e⟩ := a
      cases e
      · have h : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
        rw [h, map_inv, map_inv, Braid.BraidGroup.mk_of, Drawn.action, Braid.BraidGroup.lift_σ]
        rfl
      · have h : FreeGroup.mk [(i, true)] = FreeGroup.of i := rfl
        rw [h, Braid.BraidGroup.mk_of, Drawn.action, Braid.BraidGroup.lift_σ]
        rfl
    rw [h1, map_mul, map_mul, Equiv.Perm.mul_apply, ih, h2]
    exact Drawn.ext rfl ((Category.comp_id _).trans (Category.assoc _ _ _))

/-- **Invariance under isotopy of braids.**  Words of the same braid have the same morphism. -/
theorem wordHom_eq_of_mk_eq {n : ℕ} {w w' : List (Fin (n - 1) × Bool)}
    (h : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk w'))
    (r : List (G × ι)) (hr : r.length = n) :
    ∃ e : wordRow d w r = wordRow d w' r,
      wordHom S d V hV w r ≫ eqToHom (congrArg (rowObj S V) e) = wordHom S d V hV w' r := by
  have h1 := (Drawn.action_mk S d V hV w ⟨⟨r, hr⟩, 𝟙 _⟩).symm.trans
    ((congrArg (fun b => Drawn.action S d V hV n _ b ⟨⟨r, hr⟩, 𝟙 _⟩) h).trans
      (Drawn.action_mk S d V hV w' ⟨⟨r, hr⟩, 𝟙 _⟩))
  have key : ∀ {x y : Drawn S V n (rowObj S V r)} (e : x = y),
      x.2 ≫ eqToHom (congrArg (fun z : Drawn S V n _ => rowObj S V z.1.1) e) = y.2 := by
    rintro x _ rfl
    simp
  refine ⟨congrArg (fun z : Drawn S V n _ => z.1.1) h1, ?_⟩
  have h2 := key h1
  simpa using h2

variable [RightRigidCategory C] [PivotalCategoryB C]

open ReshetikhinTuraev (Component)

/-- The trace of a closed braid whose strands are labelled by the cycles of a permutation `p`. -/
def cycleTrace {n : ℕ} (w : List (Fin (n - 1) × Bool)) (p : Equiv.Perm (Fin n)) (t : Fin n → G)
    (d : Quotient (Equiv.Perm.SameCycle.setoid p) → G)
    (V : Quotient (Equiv.Perm.SameCycle.setoid p) → C)
    (hV : ∀ c, S.grading.component (d c) (V c))
    (ht : wordRow d w (List.ofFn fun a => (t a, Quotient.mk _ a)) =
      List.ofFn fun a => (t a, Quotient.mk _ a)) : k :=
  PivotalCategoryB.scalarTrace k (wordHom S d V hV w (List.ofFn fun a => (t a, Quotient.mk _ a)) ≫
    eqToHom (congrArg (rowObj S V) ht))

/-- Words of the same braid close to the same trace. -/
theorem cycleTrace_eq_of_mk_eq {n : ℕ} {w w' : List (Fin (n - 1) × Bool)}
    (h : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk w'))
    {p q : Equiv.Perm (Fin n)} (hpq : p = q) (t : Fin n → G)
    {d : Quotient (Equiv.Perm.SameCycle.setoid p) → G}
    {V : Quotient (Equiv.Perm.SameCycle.setoid p) → C}
    (hV : ∀ c, S.grading.component (d c) (V c))
    {d' : Quotient (Equiv.Perm.SameCycle.setoid q) → G}
    {V' : Quotient (Equiv.Perm.SameCycle.setoid q) → C}
    (hV' : ∀ c, S.grading.component (d' c) (V' c))
    (hd : ∀ a, d (Quotient.mk _ a) = d' (Quotient.mk _ a))
    (hVV : ∀ a, V (Quotient.mk _ a) = V' (Quotient.mk _ a)) (ht ht') :
    cycleTrace S w p t d V hV ht = cycleTrace S w' q t d' V' hV' ht' := by
  subst hpq
  obtain rfl : d = d' := funext fun c => Quotient.inductionOn c hd
  obtain rfl : V = V' := funext fun c => Quotient.inductionOn c hVV
  obtain ⟨e, he⟩ := wordHom_eq_of_mk_eq S d V hV h (List.ofFn fun a => (t a, Quotient.mk _ a))
    (List.length_ofFn)
  rw [cycleTrace, cycleTrace, ← he, Category.assoc, eqToHom_trans]

/-- **Isotopic braids have closures with the same invariant.**  If two words represent the same
braid and their strands have the same labels and colours, then the traces agree. -/
theorem colouredBraidTrace_eq_of_mk_eq {n : ℕ} {w w' : List (Fin (n - 1) × Bool)}
    (h : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk w'))
    (t : Fin n → G) {d : Component w → G} {V : Component w → C}
    (hV : ∀ c, S.grading.component (d c) (V c)) {d' : Component w' → G} {V' : Component w' → C}
    (hV' : ∀ c, S.grading.component (d' c) (V' c))
    (hd : ∀ a, d (Component.mk w a) = d' (Component.mk w' a))
    (hVV : ∀ a, V (Component.mk w a) = V' (Component.mk w' a)) (ht ht') :
    colouredBraidTrace S w t d V hV ht = colouredBraidTrace S w' t d' V' hV' ht' :=
  cycleTrace_eq_of_mk_eq S h
    (by rw [Braid.strandPerm_eq_toPerm_inv, h, Braid.strandPerm_eq_toPerm_inv]) t hV hV' hd hVV
    ht ht'

end Supplements
