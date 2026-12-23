import Canon.StringNet.Loop
import Canon.Lemmas.StringNet.Space
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Threading strands between the legs of a vertex: naturality

The morphisms `StringNet.thread` and `StringNet.dressWord` are natural in the legs of the vertex
and in the strands that are laid between them, and additive and homogeneous in the colour of the
vertex.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι : Type t}

/-- A tensor product of morphisms followed by a morphism on the second factor. -/
theorem tensorHom_comp_whiskerLeft' {X₁ Y₁ X₂ Y₂ Z₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (h : Y₂ ⟶ Z₂) : (f ⊗ₘ g) ≫ Y₁ ◁ h = f ⊗ₘ (g ≫ h) := by
  rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]

/-- A morphism on the second factor followed by a tensor product of morphisms. -/
theorem whiskerLeft_comp_tensorHom' {X₁ Y₁ X₂ Y₂ Z₂ : C} (h : X₂ ⟶ Y₂) (f : X₁ ⟶ Y₁)
    (g : Y₂ ⟶ Z₂) : X₁ ◁ h ≫ (f ⊗ₘ g) = f ⊗ₘ (h ≫ g) := by
  rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]

/-- A tensor product of morphisms followed by a morphism on the first factor. -/
@[reassoc]
theorem tensorHom_comp_whiskerRight' {X₁ Y₁ Z₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (h : Y₁ ⟶ Z₁) : (f ⊗ₘ g) ≫ h ▷ Y₂ = (f ≫ h) ⊗ₘ g := by
  rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]

/-- A morphism on the first factor followed by a tensor product of morphisms. -/
@[reassoc]
theorem whiskerRight_comp_tensorHom' {X₁ Y₁ Z₁ X₂ Y₂ : C} (h : X₁ ⟶ Y₁) (f : Y₁ ⟶ Z₁)
    (g : X₂ ⟶ Y₂) : h ▷ X₂ ≫ (f ⊗ₘ g) = (h ≫ f) ⊗ₘ g := by
  rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]

/-- The inserted corner morphism is natural in the object it is inserted in front of. -/
@[reassoc]
theorem insertCorner_natural {S P' W V : C} (κ : 𝟙_ C ⟶ S ⊗ P') (w : W ⟶ V) :
    w ≫ insertCorner κ V = insertCorner κ W ≫ S ◁ P' ◁ w := by
  dsimp only [insertCorner]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, associator_naturality_right,
    Category.assoc, Category.assoc]

/-- Morphisms on the two strands of an inserted corner morphism may be absorbed in it. -/
theorem insertCorner_comp {S P' S₂ Q' : C} (κ : 𝟙_ C ⟶ S ⊗ P') (q : S ⟶ S₂) (p' : P' ⟶ Q')
    (W : C) : insertCorner κ W ≫ (q ⊗ₘ p' ▷ W) = insertCorner (κ ≫ (q ⊗ₘ p')) W := by
  dsimp only [insertCorner]
  rw [Category.assoc, Category.assoc, comp_whiskerRight, Category.assoc]
  congr 2
  rw [← tensorHom_id, ← tensorHom_id, associator_naturality]

/-- One step of threading is natural in the leg and in the remaining legs. -/
theorem threadStep_natural_leg {P A B S P' W V W' V' P'' : C} (κ : 𝟙_ C ⟶ S ⊗ P') (u : A ⟶ B)
    (w : W ⟶ V) (w' : W' ⟶ V') (tA : P' ⊗ W ⟶ W' ⊗ P'') (tB : P' ⊗ V ⟶ V' ⊗ P'')
    (h : P' ◁ w ≫ tB = tA ≫ w' ▷ P'') :
    P ◁ (u ⊗ₘ w) ≫ threadStep κ tB =
      threadStep κ tA ≫ (((P ◁ u) ▷ S ⊗ₘ w') ▷ P'') := by
  have sq1 : P ◁ (u ⊗ₘ w) ≫ (α_ P B V).inv = (α_ P A W).inv ≫ ((P ◁ u) ⊗ₘ w) := by
    rw [← id_tensorHom, associator_inv_naturality, id_tensorHom]
  have sq2 : ((P ◁ u) ⊗ₘ w) ≫ (P ⊗ B) ◁ insertCorner κ V =
      (P ⊗ A) ◁ insertCorner κ W ≫ ((P ◁ u) ⊗ₘ (S ◁ P' ◁ w)) := by
    rw [tensorHom_comp_whiskerLeft', whiskerLeft_comp_tensorHom', insertCorner_natural]
  have sq3 : ((P ◁ u) ⊗ₘ (S ◁ P' ◁ w)) ≫ (α_ (P ⊗ B) S (P' ⊗ V)).inv =
      (α_ (P ⊗ A) S (P' ⊗ W)).inv ≫ (((P ◁ u) ▷ S) ⊗ₘ (P' ◁ w)) := by
    rw [← id_tensorHom (X := S), associator_inv_naturality, tensorHom_id]
  have sq4 : (((P ◁ u) ▷ S) ⊗ₘ (P' ◁ w)) ≫ ((P ⊗ B) ⊗ S) ◁ tB =
      ((P ⊗ A) ⊗ S) ◁ tA ≫ (((P ◁ u) ▷ S) ⊗ₘ (w' ▷ P'')) := by
    rw [tensorHom_comp_whiskerLeft', whiskerLeft_comp_tensorHom', h]
  have sq5 : (((P ◁ u) ▷ S) ⊗ₘ (w' ▷ P'')) ≫ (α_ ((P ⊗ B) ⊗ S) V' P'').inv =
      (α_ ((P ⊗ A) ⊗ S) W' P'').inv ≫ ((((P ◁ u) ▷ S) ⊗ₘ w') ▷ P'') := by
    rw [← tensorHom_id w' P'', associator_inv_naturality, tensorHom_id]
  dsimp only [threadStep]
  rw [reassoc_of% sq1, reassoc_of% sq2, reassoc_of% sq3, reassoc_of% sq4, sq5]
  simp only [Category.assoc]

/-- One step of threading is natural in the strands. -/
theorem threadStep_natural_strand {P Q A S S₂ P' Q' W W' W₂' P'' Q'' : C} (κ : 𝟙_ C ⟶ S ⊗ P')
    (p : P ⟶ Q) (q : S ⟶ S₂) (p' : P' ⟶ Q') (w' : W' ⟶ W₂') (p'' : P'' ⟶ Q'')
    (t : P' ⊗ W ⟶ W' ⊗ P'') (t₂ : Q' ⊗ W ⟶ W₂' ⊗ Q'')
    (h : t ≫ (w' ⊗ₘ p'') = p' ▷ W ≫ t₂) :
    threadStep (A := A) κ t ≫ ((((p ▷ A) ⊗ₘ q) ⊗ₘ w') ⊗ₘ p'') =
      p ▷ (A ⊗ W) ≫ threadStep (κ ≫ (q ⊗ₘ p')) t₂ := by
  have sq5 : (α_ ((P ⊗ A) ⊗ S) W' P'').inv ≫ ((((p ▷ A) ⊗ₘ q) ⊗ₘ w') ⊗ₘ p'') =
      (((p ▷ A) ⊗ₘ q) ⊗ₘ (w' ⊗ₘ p'')) ≫ (α_ ((Q ⊗ A) ⊗ S₂) W₂' Q'').inv := by
    rw [associator_inv_naturality]
  have sq4 : ((P ⊗ A) ⊗ S) ◁ t ≫ (((p ▷ A) ⊗ₘ q) ⊗ₘ (w' ⊗ₘ p'')) =
      (((p ▷ A) ⊗ₘ q) ⊗ₘ (p' ▷ W)) ≫ ((Q ⊗ A) ⊗ S₂) ◁ t₂ := by
    rw [whiskerLeft_comp_tensorHom', tensorHom_comp_whiskerLeft', h]
  have sq3 : (α_ (P ⊗ A) S (P' ⊗ W)).inv ≫ (((p ▷ A) ⊗ₘ q) ⊗ₘ (p' ▷ W)) =
      ((p ▷ A) ⊗ₘ (q ⊗ₘ (p' ▷ W))) ≫ (α_ (Q ⊗ A) S₂ (Q' ⊗ W)).inv := by
    rw [associator_inv_naturality]
  have sq2 : (P ⊗ A) ◁ insertCorner κ W ≫ ((p ▷ A) ⊗ₘ (q ⊗ₘ (p' ▷ W))) =
      (p ▷ A) ▷ W ≫ (Q ⊗ A) ◁ insertCorner (κ ≫ (q ⊗ₘ p')) W := by
    rw [whiskerLeft_comp_tensorHom', insertCorner_comp, tensorHom_def]
  have sq1 : (α_ P A W).inv ≫ (p ▷ A) ▷ W = p ▷ (A ⊗ W) ≫ (α_ Q A W).inv := by
    rw [associator_inv_naturality_left]
  dsimp only [threadStep]
  simp only [Category.assoc]
  rw [sq5, reassoc_of% sq4, reassoc_of% sq3, reassoc_of% sq2, reassoc_of% sq1]

variable {A B P P₂ S S₂ : ι → C} (s : ι → ι)

/-- Threading is natural in the legs of the vertex. -/
theorem thread_natural_leg (κ : ∀ i, 𝟙_ C ⟶ S i ⊗ P (s i)) (u : ∀ i, A i ⟶ B i) (n : ℕ)
    (i : ι) :
    P i ◁ listMap u (List.iterate s i n) ≫ thread (A := B) s κ n i =
      thread (A := A) s κ n i ≫
        listMap (fun j => (P j ◁ u j) ▷ S j) (List.iterate s i n) ▷ P (s^[n] i) := by
  induction n generalizing i with
  | zero =>
    change P i ◁ 𝟙 (𝟙_ C) ≫ (ρ_ (P i)).hom ≫ (λ_ (P i)).inv =
      ((ρ_ (P i)).hom ≫ (λ_ (P i)).inv) ≫ 𝟙 (𝟙_ C) ▷ P i
    rw [whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
  | succ n ih =>
    exact threadStep_natural_leg (κ i) (u i) (listMap u (List.iterate s (s i) n))
      (listMap (fun j => (P j ◁ u j) ▷ S j) (List.iterate s (s i) n)) _ _ (ih (s i))

/-- Threading is natural in the strands between the legs. -/
theorem thread_natural_strand (κ : ∀ i, 𝟙_ C ⟶ S i ⊗ P (s i)) (p : ∀ i, P i ⟶ P₂ i)
    (q : ∀ i, S i ⟶ S₂ i) (n : ℕ) (i : ι) :
    thread (A := A) s κ n i ≫
        (listMap (fun j => (p j ▷ A j) ⊗ₘ q j) (List.iterate s i n) ⊗ₘ p (s^[n] i)) =
      p i ▷ listObj A (List.iterate s i n) ≫
        thread s (fun j => κ j ≫ (q j ⊗ₘ p (s j))) n i := by
  induction n generalizing i with
  | zero =>
    change ((ρ_ (P i)).hom ≫ (λ_ (P i)).inv) ≫ (𝟙 (𝟙_ C) ⊗ₘ p i) =
      p i ▷ 𝟙_ C ≫ (ρ_ (P₂ i)).hom ≫ (λ_ (P₂ i)).inv
    rw [id_tensorHom, Category.assoc, ← leftUnitor_inv_naturality, rightUnitor_naturality_assoc]
  | succ n ih =>
    exact threadStep_natural_strand (κ i) (p i) (q i) (p (s i))
      (listMap (fun j => (p j ▷ A j) ⊗ₘ q j) (List.iterate s (s i) n)) (p (s^[n] (s i))) _ _
      (ih (s i))

/-- A dressed vertex is natural in the legs of the vertex. -/
theorem dressWord_natural_leg (κ : ∀ i, 𝟙_ C ⟶ S i ⊗ P (s i)) (u : ∀ i, A i ⟶ B i) (n : ℕ)
    (i : ι) {Q : C} (cl : 𝟙_ C ⟶ P i ⊗ Q) (ev : P (s^[n] i) ⊗ Q ⟶ 𝟙_ C)
    (ψ : 𝟙_ C ⟶ listObj A (List.iterate s i n)) :
    dressWord s κ n i cl ev (ψ ≫ listMap u (List.iterate s i n)) =
      dressWord s κ n i cl ev ψ ≫
        listMap (fun j => (P j ◁ u j) ▷ S j) (List.iterate s i n) := by
  have hT : (ρ_ (P i)).inv ≫ P i ◁ (ψ ≫ listMap u (List.iterate s i n)) ≫
      thread (A := B) s κ n i =
      ((ρ_ (P i)).inv ≫ P i ◁ ψ ≫ thread (A := A) s κ n i) ≫
        listMap (fun j => (P j ◁ u j) ▷ S j) (List.iterate s i n) ▷ P (s^[n] i) := by
    rw [whiskerLeft_comp, Category.assoc, thread_natural_leg, Category.assoc, Category.assoc]
  dsimp only [dressWord]
  rw [hT, comp_whiskerRight, Category.assoc, associator_naturality_left_assoc,
    ← whisker_exchange_assoc, rightUnitor_naturality]
  simp only [Category.assoc]

/-- A dressed vertex is natural in the strands between the legs. -/
theorem dressWord_natural_strand (κ : ∀ i, 𝟙_ C ⟶ S i ⊗ P (s i)) (p : ∀ i, P i ⟶ P₂ i)
    (q : ∀ i, S i ⟶ S₂ i) (n : ℕ) (i : ι) {Q Q₂ : C} (r : Q ⟶ Q₂) (cl : 𝟙_ C ⟶ P i ⊗ Q)
    (ev : P (s^[n] i) ⊗ Q ⟶ 𝟙_ C) (cl' : 𝟙_ C ⟶ P₂ i ⊗ Q₂) (ev' : P₂ (s^[n] i) ⊗ Q₂ ⟶ 𝟙_ C)
    (hcl : cl ≫ (p i ⊗ₘ r) = cl') (hev : (p (s^[n] i) ⊗ₘ r) ≫ ev' = ev)
    (ψ : 𝟙_ C ⟶ listObj A (List.iterate s i n)) :
    dressWord s κ n i cl ev ψ ≫
        listMap (fun j => (p j ▷ A j) ⊗ₘ q j) (List.iterate s i n) =
      dressWord s (fun j => κ j ≫ (q j ⊗ₘ p (s j))) n i cl' ev' ψ := by
  have hT : ((ρ_ (P i)).inv ≫ P i ◁ ψ ≫ thread s κ n i) ≫
      (listMap (fun j => (p j ▷ A j) ⊗ₘ q j) (List.iterate s i n) ⊗ₘ p (s^[n] i)) =
      p i ≫ (ρ_ (P₂ i)).inv ≫ P₂ i ◁ ψ ≫ thread s (fun j => κ j ≫ (q j ⊗ₘ p (s j))) n i := by
    rw [Category.assoc, Category.assoc, thread_natural_strand s κ p q n i,
      whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]
  dsimp only [dressWord]
  simp only [Category.assoc]
  rw [← rightUnitor_naturality, whisker_exchange_assoc, ← hev, whiskerLeft_comp, Category.assoc,
    ← tensorHom_def_assoc, ← associator_naturality_assoc, whiskerRight_comp_tensorHom'_assoc, hT,
    ← tensorHom_comp_whiskerRight'_assoc, reassoc_of% hcl]

section Linear

variable [Preadditive C] [MonoidalPreadditive C]

/-- A dressed vertex is additive in the colour of the vertex. -/
theorem dressWord_add (κ : ∀ i, 𝟙_ C ⟶ S i ⊗ P (s i)) (n : ℕ) (i : ι) {Q : C}
    (cl : 𝟙_ C ⟶ P i ⊗ Q) (ev : P (s^[n] i) ⊗ Q ⟶ 𝟙_ C)
    (ψ₁ ψ₂ : 𝟙_ C ⟶ listObj A (List.iterate s i n)) :
    dressWord s κ n i cl ev (ψ₁ + ψ₂) =
      dressWord s κ n i cl ev ψ₁ + dressWord s κ n i cl ev ψ₂ := by
  dsimp only [dressWord]
  simp only [MonoidalPreadditive.whiskerLeft_add, MonoidalPreadditive.add_whiskerRight,
    Preadditive.add_comp, Preadditive.comp_add]

/-- A dressed vertex is homogeneous in the colour of the vertex. -/
theorem dressWord_smul (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C]
    (κ : ∀ i, 𝟙_ C ⟶ S i ⊗ P (s i)) (n : ℕ) (i : ι) {Q : C}
    (cl : 𝟙_ C ⟶ P i ⊗ Q) (ev : P (s^[n] i) ⊗ Q ⟶ 𝟙_ C) (c : k)
    (ψ : 𝟙_ C ⟶ listObj A (List.iterate s i n)) :
    dressWord s κ n i cl ev (c • ψ) = c • dressWord s κ n i cl ev ψ := by
  dsimp only [dressWord]
  simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp, Linear.comp_smul]

end Linear

end StringNet
