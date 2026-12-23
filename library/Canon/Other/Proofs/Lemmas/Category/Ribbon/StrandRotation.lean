import Canon.Other.Proofs.Lemmas.Category.Ribbon.TraceDualPair
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Turning strands of morphisms between products of two objects

For trace-compatible dual pairs, a morphism between products of two objects is rotated by one
click, or has its right or left strand reversed by a rotation and two crossings. These moves
respect composition and the trace pairing.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v u

namespace TraceDualPair

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

section Rotation

variable [PivotalCategory C] {P Q R nP nQ nR : C} (p : TraceDualPair P nP)
  (q : TraceDualPair Q nQ) (r : TraceDualPair R nR) {X Y X' Y' X₁ X₂ Y₁ Y₂ : C}

/-- A map `X ⊗ P ⟶ Q ⊗ Y` turned by one click. -/
def rotate (h : X ⊗ P ⟶ Q ⊗ Y) : nQ ⊗ X ⟶ Y ⊗ nP :=
  𝟙 _ ⊗≫ nQ ◁ X ◁ p.coev ⊗≫ nQ ◁ h ▷ nP ⊗≫ q.ev ▷ (Y ⊗ nP) ⊗≫ 𝟙 _

/-- The click backwards. -/
def unrotate (h : nQ ⊗ X ⟶ Y ⊗ nP) : X ⊗ P ⟶ Q ⊗ Y :=
  𝟙 _ ⊗≫ q.coev ▷ (X ⊗ P) ⊗≫ Q ◁ h ▷ P ⊗≫ (Q ⊗ Y) ◁ p.ev ⊗≫ 𝟙 _

@[simp]
theorem unrotate_rotate (h : X ⊗ P ⟶ Q ⊗ Y) : unrotate p q (rotate p q h) = h := by
  calc
    _ = 𝟙 _ ⊗≫ (q.coev ▷ (X ⊗ P) ≫ (Q ⊗ nQ) ◁
        (𝟙 (X ⊗ P) ⊗≫ X ◁ p.coev ▷ P ⊗≫ h ▷ (nP ⊗ P) ⊗≫ 𝟙 (Q ⊗ Y ⊗ nP ⊗ P)))
        ⊗≫ Q ◁ q.ev ▷ (Y ⊗ nP ⊗ P) ⊗≫ (Q ⊗ Y) ◁ p.ev ⊗≫ 𝟙 _ := by
      rw [unrotate, rotate]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ p.coev ▷ P ⊗≫ h ▷ (nP ⊗ P) ⊗≫
        (𝟙 Q ⊗≫ q.coev ▷ Q ⊗≫ Q ◁ q.ev ⊗≫ 𝟙 Q) ▷ (Y ⊗ nP ⊗ P) ⊗≫ (Q ⊗ Y) ◁ p.ev ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ p.coev ▷ P ⊗≫ (h ▷ (nP ⊗ P) ≫ (Q ⊗ Y) ◁ p.ev) ⊗≫ 𝟙 _ := by
      rw [q.zigzag]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (𝟙 P ⊗≫ p.coev ▷ P ⊗≫ P ◁ p.ev ⊗≫ 𝟙 P) ⊗≫ h ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = h := by rw [p.zigzag]; monoidal

@[simp]
theorem rotate_unrotate (h : nQ ⊗ X ⟶ Y ⊗ nP) : rotate p q (unrotate p q h) = h := by
  calc
    _ = 𝟙 _ ⊗≫ ((nQ ⊗ X) ◁ p.coev ≫ (𝟙 (nQ ⊗ X) ⊗≫ nQ ◁ q.coev ▷ X ⊗≫ 𝟙 (nQ ⊗ Q ⊗ nQ ⊗ X)) ▷
        (P ⊗ nP)) ⊗≫ nQ ◁ Q ◁ h ▷ (P ⊗ nP) ⊗≫
          ((nQ ⊗ Q) ◁ (Y ◁ p.ev ▷ nP) ≫ q.ev ▷ (Y ⊗ (𝟙_ C) ⊗ nP)) ⊗≫ 𝟙 _ := by
      rw [rotate, unrotate]; monoidal
    _ = 𝟙 _ ⊗≫ nQ ◁ q.coev ▷ X ⊗≫ nQ ◁ Q ◁ (nQ ⊗ X) ◁ p.coev ⊗≫
        ((nQ ⊗ Q) ◁ (h ▷ (P ⊗ nP)) ≫ q.ev ▷ ((Y ⊗ nP) ⊗ (P ⊗ nP))) ⊗≫
          Y ◁ p.ev ▷ nP ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, whisker_exchange q.ev]; monoidal
    _ = 𝟙 _ ⊗≫ nQ ◁ q.coev ▷ X ⊗≫ ((nQ ⊗ Q) ◁ ((nQ ⊗ X) ◁ p.coev) ≫
        q.ev ▷ ((nQ ⊗ X) ⊗ (P ⊗ nP))) ⊗≫ h ▷ (P ⊗ nP) ⊗≫ Y ◁ p.ev ▷ nP ⊗≫ 𝟙 _ := by
      rw [whisker_exchange q.ev (h ▷ (P ⊗ nP))]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙 nQ ⊗≫ nQ ◁ q.coev ⊗≫ q.ev ▷ nQ ⊗≫ 𝟙 nQ) ▷ X ⊗≫
        ((nQ ⊗ X) ◁ p.coev ≫ h ▷ (P ⊗ nP)) ⊗≫ Y ◁ p.ev ▷ nP ⊗≫ 𝟙 _ := by
      rw [whisker_exchange q.ev ((nQ ⊗ X) ◁ p.coev)]; monoidal
    _ = 𝟙 _ ⊗≫ h ⊗≫ Y ◁ (𝟙 nP ⊗≫ nP ◁ p.coev ⊗≫ p.ev ▷ nP ⊗≫ 𝟙 nP) ⊗≫ 𝟙 _ := by
      rw [q.zigzag_dual, whisker_exchange]; monoidal
    _ = h := by rw [p.zigzag_dual]; monoidal

theorem rotate_injective : Function.Injective (rotate p q (X := X) (Y := Y)) :=
  Function.LeftInverse.injective (unrotate_rotate p q)

/-- A click is natural in the lower free factor. -/
theorem rotate_whiskerRight_comp (f : X' ⟶ X) (h : X ⊗ P ⟶ Q ⊗ Y) :
    rotate p q (f ▷ P ≫ h) = nQ ◁ f ≫ rotate p q h := by
  calc
    _ = 𝟙 _ ⊗≫ nQ ◁ (X' ◁ p.coev ≫ f ▷ (P ⊗ nP)) ⊗≫ nQ ◁ h ▷ nP ⊗≫ q.ev ▷ (Y ⊗ nP) ⊗≫ 𝟙 _ := by
      rw [rotate]; monoidal
    _ = _ := by rw [whisker_exchange, rotate]; monoidal

/-- A click is natural in the upper free factor. -/
theorem rotate_comp_whiskerLeft (h : X ⊗ P ⟶ Q ⊗ Y) (f : Y ⟶ Y') :
    rotate p q (h ≫ Q ◁ f) = rotate p q h ≫ f ▷ nP := by
  calc
    _ = 𝟙 _ ⊗≫ nQ ◁ X ◁ p.coev ⊗≫ nQ ◁ h ▷ nP ⊗≫
        ((nQ ⊗ Q) ◁ (f ▷ nP) ≫ q.ev ▷ (Y' ⊗ nP)) ⊗≫ 𝟙 _ := by
      rw [rotate]; monoidal
    _ = _ := by rw [whisker_exchange, rotate]; monoidal

/-- A click of two maps in a row is the row of their clicks. -/
theorem rotate_row (h₁ : X₁ ⊗ P ⟶ Q ⊗ Y₁) (h₂ : X₂ ⊗ Q ⟶ R ⊗ Y₂) :
    rotate p r (𝟙 ((X₂ ⊗ X₁) ⊗ P) ⊗≫ X₂ ◁ h₁ ⊗≫ h₂ ▷ Y₁ ⊗≫ 𝟙 (R ⊗ Y₂ ⊗ Y₁)) =
      𝟙 (nR ⊗ X₂ ⊗ X₁) ⊗≫ rotate q r h₂ ▷ X₁ ⊗≫ Y₂ ◁ rotate p q h₁ ⊗≫ 𝟙 ((Y₂ ⊗ Y₁) ⊗ nP) := by
  symm
  set K : X₁ ⟶ Q ⊗ (Y₁ ⊗ nP) := 𝟙 X₁ ⊗≫ X₁ ◁ p.coev ⊗≫ h₁ ▷ nP ⊗≫ 𝟙 _
  have hK : rotate p q h₁ = 𝟙 _ ⊗≫ nQ ◁ K ⊗≫ q.ev ▷ (Y₁ ⊗ nP) ⊗≫ 𝟙 _ := by
    simp only [rotate, K]; monoidal
  calc
    _ = 𝟙 _ ⊗≫ (𝟙 (nR ⊗ X₂) ⊗≫ nR ◁ X₂ ◁ q.coev ⊗≫ nR ◁ h₂ ▷ nQ ⊗≫ r.ev ▷ (Y₂ ⊗ nQ) ⊗≫
          𝟙 (Y₂ ⊗ nQ)) ▷ X₁ ⊗≫ ((Y₂ ⊗ nQ) ◁ K) ⊗≫ Y₂ ◁ q.ev ▷ (Y₁ ⊗ nP) ⊗≫ 𝟙 _ := by
      rw [hK, rotate]; monoidal
    _ = 𝟙 _ ⊗≫ ((𝟙 (nR ⊗ X₂) ⊗≫ nR ◁ X₂ ◁ q.coev ⊗≫ nR ◁ h₂ ▷ nQ ⊗≫ r.ev ▷ (Y₂ ⊗ nQ) ⊗≫
          𝟙 (Y₂ ⊗ nQ)) ▷ X₁ ≫ (Y₂ ⊗ nQ) ◁ K) ⊗≫ Y₂ ◁ q.ev ▷ (Y₁ ⊗ nP) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (nR ⊗ X₂) ◁ K ⊗≫ nR ◁ X₂ ◁ q.coev ▷ (Q ⊗ (Y₁ ⊗ nP)) ⊗≫
          nR ◁ h₂ ▷ (nQ ⊗ Q ⊗ Y₁ ⊗ nP) ⊗≫
            (r.ev ▷ (Y₂ ⊗ (nQ ⊗ Q) ⊗ Y₁ ⊗ nP) ≫ 𝟙_ C ◁ (Y₂ ◁ q.ev ▷ (Y₁ ⊗ nP))) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (nR ⊗ X₂) ◁ K ⊗≫ nR ◁ X₂ ◁ q.coev ▷ (Q ⊗ (Y₁ ⊗ nP)) ⊗≫
          nR ◁ (h₂ ▷ (nQ ⊗ Q) ≫ (R ⊗ Y₂) ◁ q.ev) ▷ (Y₁ ⊗ nP) ⊗≫
            r.ev ▷ (Y₂ ⊗ Y₁ ⊗ nP) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (nR ⊗ X₂) ◁ K ⊗≫
          nR ◁ X₂ ◁ (𝟙 Q ⊗≫ q.coev ▷ Q ⊗≫ Q ◁ q.ev ⊗≫ 𝟙 Q) ▷ (Y₁ ⊗ nP) ⊗≫
            nR ◁ h₂ ▷ (Y₁ ⊗ nP) ⊗≫ r.ev ▷ (Y₂ ⊗ Y₁ ⊗ nP) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [q.zigzag, rotate]; simp only [K]; monoidal

/-- Clicks respect the trace pairing. -/
theorem catTrace_rotate_symm_comp (F : Y ⊗ nP ⟶ nQ ⊗ X) (h : X ⊗ P ⟶ Q ⊗ Y) :
    catTrace (rotate p.symm q.symm F ≫ h) = catTrace (F ≫ rotate p q h) := by
  set F₀ : Y ⟶ nQ ⊗ (X ⊗ P) := 𝟙 _ ⊗≫ Y ◁ p.coev' ⊗≫ F ▷ P ⊗≫ 𝟙 _
  set K : nQ ⊗ (X ⊗ P) ⟶ Y := 𝟙 _ ⊗≫ nQ ◁ h ⊗≫ q.ev ▷ Y ⊗≫ 𝟙 _
  have hF : rotate p.symm q.symm F = 𝟙 _ ⊗≫ Q ◁ F₀ ⊗≫ q.ev' ▷ (X ⊗ P) ⊗≫ 𝟙 _ := by
    simp only [rotate, symm, F₀]; monoidal
  rw [q.trace_left, p.trace_right' (L := F ≫ rotate p q h)]
  congr 1
  trans F₀ ≫ K
  · calc
      _ = 𝟙 _ ⊗≫ (q.coev' ▷ Y ≫ (nQ ⊗ Q) ◁ F₀) ⊗≫ nQ ◁ q.ev' ▷ (X ⊗ P) ⊗≫ nQ ◁ h ⊗≫
            q.ev ▷ Y ⊗≫ 𝟙 _ := by rw [hF]; monoidal
      _ = F₀ ⊗≫ (𝟙 nQ ⊗≫ q.coev' ▷ nQ ⊗≫ nQ ◁ q.ev' ⊗≫ 𝟙 nQ) ▷ (X ⊗ P) ⊗≫ nQ ◁ h ⊗≫
            q.ev ▷ Y ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
      _ = _ := by rw [q.zigzag']; simp only [K]; monoidal
  · symm
    calc
      _ = F₀ ⊗≫ nQ ◁ X ◁ p.coev ▷ P ⊗≫ nQ ◁ h ▷ nP ▷ P ⊗≫
            (q.ev ▷ (Y ⊗ nP ⊗ P) ≫ 𝟙_ C ◁ Y ◁ p.ev) ⊗≫ 𝟙 _ := by
        simp only [F₀, rotate]; monoidal
      _ = F₀ ⊗≫ nQ ◁ X ◁ p.coev ▷ P ⊗≫ nQ ◁ (h ▷ (nP ⊗ P) ≫ (Q ⊗ Y) ◁ p.ev) ⊗≫
            q.ev ▷ Y ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
      _ = F₀ ⊗≫ nQ ◁ X ◁ (𝟙 P ⊗≫ p.coev ▷ P ⊗≫ P ◁ p.ev ⊗≫ 𝟙 P) ⊗≫ nQ ◁ h ⊗≫
            q.ev ▷ Y ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
      _ = _ := by rw [p.zigzag]; simp only [K]; monoidal

/-- A click backwards is natural in the lower free factor. -/
theorem unrotate_whiskerLeft_comp (f : X' ⟶ X) (h : nQ ⊗ X ⟶ Y ⊗ nP) :
    unrotate p q (nQ ◁ f ≫ h) = f ▷ P ≫ unrotate p q h :=
  rotate_injective p q (by simp [rotate_whiskerRight_comp])

/-- A click backwards is natural in the upper free factor. -/
theorem unrotate_comp_whiskerRight (h : nQ ⊗ X ⟶ Y ⊗ nP) (f : Y ⟶ Y') :
    unrotate p q (h ≫ f ▷ nP) = unrotate p q h ≫ Q ◁ f :=
  rotate_injective p q (by simp [rotate_comp_whiskerLeft])

/-- A click backwards of a row is the row of the clicks backwards. -/
theorem unrotate_row (h₁ : nQ ⊗ X₁ ⟶ Y₁ ⊗ nP) (h₂ : nR ⊗ X₂ ⟶ Y₂ ⊗ nQ) :
    unrotate p r (𝟙 (nR ⊗ X₂ ⊗ X₁) ⊗≫ h₂ ▷ X₁ ⊗≫ Y₂ ◁ h₁ ⊗≫ 𝟙 ((Y₂ ⊗ Y₁) ⊗ nP)) =
      𝟙 ((X₂ ⊗ X₁) ⊗ P) ⊗≫ X₂ ◁ unrotate p q h₁ ⊗≫ unrotate q r h₂ ▷ Y₁ ⊗≫
        𝟙 (R ⊗ Y₂ ⊗ Y₁) :=
  rotate_injective p r (by simp [rotate_row p q r])

/-- Clicks backwards respect the trace pairing. -/
theorem catTrace_unrotate_comp (F : nP ⊗ Y ⟶ X ⊗ nQ) (h : P ⊗ X ⟶ Y ⊗ Q) :
    catTrace (unrotate q p F ≫ h) = catTrace (F ≫ unrotate q.symm p.symm h) := by
  conv_rhs => rw [← rotate_unrotate q p F]
  conv_lhs => rw [← rotate_unrotate q.symm p.symm h]
  rw [catTrace_comp_comm, catTrace_rotate_symm_comp, catTrace_comp_comm]

end Rotation

section Crossing

variable [BraidedCategory C] [RibbonCategory C] {P Q R nP nQ nR : C} (p : TraceDualPair P nP)
  (q : TraceDualPair Q nQ) (r : TraceDualPair R nR)
  {X Y Z X' Y' X₁ X₂ X₃ Y₁ Y₂ Y₃ : C}

/-- A crossing turned by one click is the other crossing with the dual strand. -/
theorem rotate_braiding (Z : C) :
    (β_ Z nP).hom ≫ rotate p p (β_ Z P).hom = 𝟙 (Z ⊗ nP) := by
  calc
    _ = 𝟙 _ ⊗≫ ((β_ Z nP).hom ▷ 𝟙_ C ≫ (nP ⊗ Z) ◁ p.coev) ⊗≫ nP ◁ (β_ Z P).hom ▷ nP ⊗≫
          p.ev ▷ (Z ⊗ nP) ⊗≫ 𝟙 _ := by rw [rotate]; monoidal
    _ = 𝟙 _ ⊗≫ (Z ⊗ nP) ◁ p.coev ⊗≫ ((β_ Z (nP ⊗ P)).hom ≫ p.ev ▷ Z) ▷ nP ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, BraidedCategory.braiding_tensor_right_hom]; monoidal
    _ = 𝟙 _ ⊗≫ Z ◁ (𝟙 nP ⊗≫ nP ◁ p.coev ⊗≫ p.ev ▷ nP ⊗≫ 𝟙 nP) ⊗≫ 𝟙 _ := by
      rw [← BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]; monoidal
    _ = _ := by rw [p.zigzag_dual]; monoidal

/-- A map `X ⊗ P ⟶ Y ⊗ Q` with the right strand reversed. -/
noncomputable def crossRight (g : X ⊗ P ⟶ Y ⊗ Q) : X ⊗ nQ ⟶ Y ⊗ nP :=
  (β_ X nQ).hom ≫ rotate p q (g ≫ (β_ Y Q).hom)

/-- The inverse of `crossRight` for the exchanged pairs. -/
noncomputable def crossRight' (g : X ⊗ P ⟶ Y ⊗ Q) : X ⊗ nQ ⟶ Y ⊗ nP :=
  unrotate q.symm p.symm ((β_ X P).inv ≫ g) ≫ (β_ Y nP).inv

/-- A map `P ⊗ X ⟶ Q ⊗ Y` with the left strand reversed. -/
noncomputable def crossLeft (g : P ⊗ X ⟶ Q ⊗ Y) : nQ ⊗ X ⟶ nP ⊗ Y :=
  (β_ X nQ).inv ≫ unrotate q.symm p.symm (g ≫ (β_ Y Q).inv)

/-- The inverse of `crossLeft` for the exchanged pairs. -/
noncomputable def crossLeft' (g : P ⊗ X ⟶ Q ⊗ Y) : nQ ⊗ X ⟶ nP ⊗ Y :=
  rotate p q ((β_ X P).hom ≫ g) ≫ (β_ Y nP).hom

@[simp]
theorem crossRight_crossRight' (g : X ⊗ P ⟶ Y ⊗ Q) :
    crossRight q.symm p.symm (crossRight' p q g) = g := by
  simp [crossRight, crossRight']

@[simp]
theorem crossRight'_crossRight (g : X ⊗ P ⟶ Y ⊗ Q) :
    crossRight' q.symm p.symm (crossRight p q g) = g := by
  simp [crossRight, crossRight']

@[simp]
theorem crossLeft_crossLeft' (g : P ⊗ X ⟶ Q ⊗ Y) :
    crossLeft q.symm p.symm (crossLeft' p q g) = g := by
  simp [crossLeft, crossLeft']

@[simp]
theorem crossLeft'_crossLeft (g : P ⊗ X ⟶ Q ⊗ Y) :
    crossLeft' q.symm p.symm (crossLeft p q g) = g := by
  simp [crossLeft, crossLeft']

/-- Right reversal respects the trace pairing. -/
theorem catTrace_crossRight_comp (F : Y ⊗ nP ⟶ X ⊗ nQ) (g : X ⊗ P ⟶ Y ⊗ Q) :
    catTrace (crossRight p.symm q.symm F ≫ g) = catTrace (F ≫ crossRight p q g) := by
  rw [crossRight, Category.assoc, catTrace_comp_comm, Category.assoc, catTrace_rotate_symm_comp,
    crossRight, Category.assoc]

/-- Left reversal respects the trace pairing. -/
theorem catTrace_crossLeft_comp (F : nP ⊗ Y ⟶ nQ ⊗ X) (g : P ⊗ X ⟶ Q ⊗ Y) :
    catTrace (crossLeft p.symm q.symm F ≫ g) = catTrace (F ≫ crossLeft p q g) := by
  rw [crossLeft, Category.assoc, catTrace_comp_comm, Category.assoc, symm_symm, symm_symm,
    catTrace_unrotate_comp, crossLeft, Category.assoc]

theorem crossRight_whiskerRight_comp (f : X' ⟶ X) (g : X ⊗ P ⟶ Y ⊗ Q) :
    crossRight p q (f ▷ P ≫ g) = f ▷ nQ ≫ crossRight p q g := by
  rw [crossRight, Category.assoc, rotate_whiskerRight_comp, crossRight,
    BraidedCategory.braiding_naturality_left_assoc]

theorem crossRight_comp_whiskerRight (g : X ⊗ P ⟶ Y ⊗ Q) (f : Y ⟶ Y') :
    crossRight p q (g ≫ f ▷ Q) = crossRight p q g ≫ f ▷ nP := by
  rw [crossRight, Category.assoc, BraidedCategory.braiding_naturality_left,
    ← Category.assoc g, rotate_comp_whiskerLeft, crossRight, Category.assoc]

theorem crossLeft_whiskerLeft_comp (f : X' ⟶ X) (g : P ⊗ X ⟶ Q ⊗ Y) :
    crossLeft p q (P ◁ f ≫ g) = nQ ◁ f ≫ crossLeft p q g := by
  rw [crossLeft, Category.assoc, unrotate_whiskerLeft_comp, crossLeft,
    BraidedCategory.braiding_inv_naturality_right_assoc]

theorem crossLeft_comp_whiskerLeft (g : P ⊗ X ⟶ Q ⊗ Y) (f : Y ⟶ Y') :
    crossLeft p q (g ≫ Q ◁ f) = crossLeft p q g ≫ nP ◁ f := by
  rw [crossLeft, Category.assoc, BraidedCategory.braiding_inv_naturality_right,
    ← Category.assoc g, unrotate_comp_whiskerRight, crossLeft, Category.assoc]

/-- A strand on the left of everything is not affected by reversal of the right strand. -/
theorem crossRight_whiskerLeft (Z : C) (g : X ⊗ P ⟶ Y ⊗ Q) :
    crossRight p q (𝟙 ((Z ⊗ X) ⊗ P) ⊗≫ Z ◁ g ⊗≫ 𝟙 ((Z ⊗ Y) ⊗ Q)) =
      𝟙 ((Z ⊗ X) ⊗ nQ) ⊗≫ Z ◁ crossRight p q g ⊗≫ 𝟙 ((Z ⊗ Y) ⊗ nP) := by
  have e : (𝟙 ((Z ⊗ X) ⊗ P) ⊗≫ Z ◁ g ⊗≫ 𝟙 ((Z ⊗ Y) ⊗ Q)) ≫ (β_ (Z ⊗ Y) Q).hom =
      𝟙 ((Z ⊗ X) ⊗ P) ⊗≫ Z ◁ (g ≫ (β_ Y Q).hom) ⊗≫ (β_ Z Q).hom ▷ Y ⊗≫ 𝟙 (Q ⊗ Z ⊗ Y) := by
    rw [BraidedCategory.braiding_tensor_left_hom]; monoidal
  rw [crossRight, e, rotate_row p q q]
  calc
    _ = 𝟙 _ ⊗≫ Z ◁ (β_ X nQ).hom ⊗≫ ((β_ Z nQ).hom ≫ rotate q q (β_ Z Q).hom) ▷ X ⊗≫
          Z ◁ rotate p q (g ≫ (β_ Y Q).hom) ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_tensor_left_hom]; monoidal
    _ = _ := by rw [rotate_braiding q, crossRight]; monoidal

/-- A strand on the right of everything is not affected by reversal of the left strand. -/
theorem crossLeft_whiskerRight (g : P ⊗ X ⟶ Q ⊗ Y) (Z : C) :
    crossLeft p q (𝟙 (P ⊗ X ⊗ Z) ⊗≫ g ▷ Z ⊗≫ 𝟙 (Q ⊗ Y ⊗ Z)) =
      𝟙 (nQ ⊗ X ⊗ Z) ⊗≫ crossLeft p q g ▷ Z ⊗≫ 𝟙 (nP ⊗ Y ⊗ Z) := by
  have e : (𝟙 (P ⊗ X ⊗ Z) ⊗≫ g ▷ Z ⊗≫ 𝟙 (Q ⊗ Y ⊗ Z)) ≫ (β_ (Y ⊗ Z) Q).inv =
      𝟙 (P ⊗ X ⊗ Z) ⊗≫ (g ≫ (β_ Y Q).inv) ▷ Z ⊗≫ Y ◁ (β_ Z Q).inv ⊗≫ 𝟙 ((Y ⊗ Z) ⊗ Q) := by
    rw [BraidedCategory.braiding_tensor_left_inv]; monoidal
  have hu : unrotate q.symm q.symm (β_ Z Q).inv = (β_ Z nQ).hom :=
      rotate_injective q.symm q.symm (by
    rw [rotate_unrotate, ← cancel_epi (β_ Z Q).hom, Iso.hom_inv_id, rotate_braiding q.symm])
  rw [crossLeft, e, unrotate_row q.symm q.symm p.symm, hu]
  calc
    _ = 𝟙 _ ⊗≫ (β_ X nQ).inv ▷ Z ⊗≫ X ◁ ((β_ Z nQ).inv ≫ (β_ Z nQ).hom) ⊗≫
          unrotate q.symm p.symm (g ≫ (β_ Y Q).inv) ▷ Z ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_tensor_left_inv]; monoidal
    _ = _ := by rw [Iso.inv_hom_id, crossLeft]; monoidal

/-- Right reversal of two maps that act one after the other on the right strand, their free
factors passing each other. -/
theorem crossRight_passage (g₂ : X₂ ⊗ P ⟶ Y₂ ⊗ Q) (g₁ : X₁ ⊗ Q ⟶ Y₁ ⊗ R) :
    crossRight p r (𝟙 ((X₂ ⊗ X₁) ⊗ P) ⊗≫ (β_ X₂ X₁).hom ▷ P ⊗≫ X₁ ◁ g₂ ⊗≫
        (β_ Y₂ X₁).inv ▷ Q ⊗≫ Y₂ ◁ g₁ ⊗≫ 𝟙 ((Y₂ ⊗ Y₁) ⊗ R)) =
      𝟙 ((X₂ ⊗ X₁) ⊗ nR) ⊗≫ X₂ ◁ crossRight q r g₁ ⊗≫ (β_ X₂ Y₁).hom ▷ nQ ⊗≫
        Y₁ ◁ crossRight p q g₂ ⊗≫ (β_ Y₂ Y₁).inv ▷ nP ⊗≫ 𝟙 ((Y₂ ⊗ Y₁) ⊗ nP) := by
  set h₂ := g₂ ≫ (β_ Y₂ Q).hom with hh₂
  set h₁ := g₁ ≫ (β_ Y₁ R).hom with hh₁
  have e : (𝟙 ((X₂ ⊗ X₁) ⊗ P) ⊗≫ (β_ X₂ X₁).hom ▷ P ⊗≫ X₁ ◁ g₂ ⊗≫ (β_ Y₂ X₁).inv ▷ Q ⊗≫
        Y₂ ◁ g₁ ⊗≫ 𝟙 ((Y₂ ⊗ Y₁) ⊗ R)) ≫ (β_ (Y₂ ⊗ Y₁) R).hom =
      (β_ X₂ X₁).hom ▷ P ≫ (𝟙 ((X₁ ⊗ X₂) ⊗ P) ⊗≫ X₁ ◁ h₂ ⊗≫ h₁ ▷ Y₂ ⊗≫
        𝟙 (R ⊗ Y₁ ⊗ Y₂)) ≫ R ◁ (β_ Y₂ Y₁).inv := by
    rw [← cancel_mono (R ◁ (β_ Y₂ Y₁).hom)]
    calc
      _ = 𝟙 _ ⊗≫ (β_ X₂ X₁).hom ▷ P ⊗≫ X₁ ◁ g₂ ⊗≫ (β_ Y₂ X₁).inv ▷ Q ⊗≫
            Y₂ ◁ g₁ ⊗≫ (Y₂ ◁ (β_ Y₁ R).hom ⊗≫ (β_ Y₂ R).hom ▷ Y₁ ⊗≫ R ◁ (β_ Y₂ Y₁).hom) ⊗≫
              𝟙 _ := by
        rw [BraidedCategory.braiding_tensor_left_hom]; monoidal
      _ = 𝟙 _ ⊗≫ (β_ X₂ X₁).hom ▷ P ⊗≫ X₁ ◁ g₂ ⊗≫ (β_ Y₂ X₁).inv ▷ Q ⊗≫
            (Y₂ ◁ h₁ ≫ (β_ Y₂ (R ⊗ Y₁)).hom) ⊗≫ 𝟙 _ := by
        rw [hh₁, BraidedCategory.braiding_tensor_right_hom]; monoidal
      _ = 𝟙 _ ⊗≫ (β_ X₂ X₁).hom ▷ P ⊗≫ X₁ ◁ g₂ ⊗≫
            ((β_ Y₂ X₁).inv ≫ (β_ Y₂ X₁).hom) ▷ Q ⊗≫ X₁ ◁ (β_ Y₂ Q).hom ⊗≫ h₁ ▷ Y₂ ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_naturality_right, BraidedCategory.braiding_tensor_right_hom]
        monoidal
      _ = _ := by
        rw [Iso.inv_hom_id, hh₂, Category.assoc, Category.assoc,
          whiskerLeft_inv_hom, Category.comp_id]
        monoidal
  rw [crossRight, e, rotate_whiskerRight_comp, rotate_comp_whiskerLeft, rotate_row p q r,
    ← BraidedCategory.braiding_naturality_left_assoc]
  calc
    _ = 𝟙 _ ⊗≫ ((β_ X₂ X₁).hom ▷ nR ⊗≫ X₁ ◁ (β_ X₂ nR).hom) ⊗≫
          (((β_ X₁ nR).hom ≫ rotate q r h₁) ▷ X₂) ⊗≫ Y₁ ◁ rotate p q h₂ ⊗≫
            (β_ Y₂ Y₁).inv ▷ nP ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_tensor_left_hom]; monoidal
    _ = 𝟙 _ ⊗≫ ((β_ X₂ (X₁ ⊗ nR)).hom ≫ crossRight q r g₁ ▷ X₂) ⊗≫ Y₁ ◁ rotate p q h₂ ⊗≫
            (β_ Y₂ Y₁).inv ▷ nP ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_tensor_right_hom, crossRight]; monoidal
    _ = _ := by
      rw [← BraidedCategory.braiding_naturality_right, BraidedCategory.braiding_tensor_right_hom,
        crossRight, show crossRight p q g₂ = (β_ X₂ nQ).hom ≫ rotate p q h₂ from rfl]
      monoidal

/-- Left reversal of two maps that act one after the other on the left strand, their free
factors passing each other. -/
theorem crossLeft_passage (g₂ : P ⊗ X₂ ⟶ Q ⊗ Y₂) (g₃ : Q ⊗ X₃ ⟶ R ⊗ Y₃) :
    crossLeft p r (𝟙 (P ⊗ X₃ ⊗ X₂) ⊗≫ (β_ P X₃).hom ▷ X₂ ⊗≫ X₃ ◁ g₂ ⊗≫
        (β_ Q X₃).inv ▷ Y₂ ⊗≫ g₃ ▷ Y₂ ⊗≫ 𝟙 (R ⊗ Y₃ ⊗ Y₂)) =
      𝟙 (nR ⊗ X₃ ⊗ X₂) ⊗≫ crossLeft q r g₃ ▷ X₂ ⊗≫ (β_ nQ Y₃).hom ▷ X₂ ⊗≫
        Y₃ ◁ crossLeft p q g₂ ⊗≫ (β_ nP Y₃).inv ▷ Y₂ ⊗≫ 𝟙 (nP ⊗ Y₃ ⊗ Y₂) := by
  set S₂ := unrotate q.symm p.symm (g₂ ≫ (β_ Y₂ Q).inv) with hS₂
  set S₃ := unrotate r.symm q.symm (g₃ ≫ (β_ Y₃ R).inv) with hS₃
  have hx : (β_ P X₃).hom ▷ X₂ = (α_ P X₃ X₂).hom ≫ P ◁ (β_ X₂ X₃).inv ≫
      (α_ P X₂ X₃).inv ≫ (β_ (P ⊗ X₂) X₃).hom ≫ (α_ X₃ P X₂).inv := by
    rw [BraidedCategory.braiding_tensor_left_hom]; simp
  have e : (𝟙 (P ⊗ X₃ ⊗ X₂) ⊗≫ (β_ P X₃).hom ▷ X₂ ⊗≫ X₃ ◁ g₂ ⊗≫
        (β_ Q X₃).inv ▷ Y₂ ⊗≫ g₃ ▷ Y₂ ⊗≫ 𝟙 (R ⊗ Y₃ ⊗ Y₂)) ≫ (β_ (Y₃ ⊗ Y₂) R).inv =
      P ◁ (β_ X₂ X₃).inv ≫ (𝟙 (P ⊗ X₂ ⊗ X₃) ⊗≫ (g₂ ≫ (β_ Y₂ Q).inv) ▷ X₃ ⊗≫
        Y₂ ◁ (g₃ ≫ (β_ Y₃ R).inv) ⊗≫ 𝟙 ((Y₂ ⊗ Y₃) ⊗ R)) ≫ (β_ Y₂ Y₃).hom ▷ R := by
    rw [Iso.comp_inv_eq]
    symm
    calc
      _ = P ◁ (β_ X₂ X₃).inv ⊗≫ g₂ ▷ X₃ ⊗≫ ((β_ Y₂ Q).inv ▷ X₃ ⊗≫
            Y₂ ◁ (g₃ ≫ (β_ Y₃ R).inv) ⊗≫ (β_ (Y₂) Y₃).hom ▷ R ⊗≫ (β_ (Y₃ ⊗ Y₂) R).hom) := by
        monoidal
      _ = P ◁ (β_ X₂ X₃).inv ⊗≫ g₂ ▷ X₃ ⊗≫ ((β_ Y₂ Q).inv ▷ X₃ ⊗≫
            Y₂ ◁ g₃ ⊗≫ (Y₂ ◁ (β_ Y₃ R).inv ⊗≫ (β_ Y₂ Y₃).hom ▷ R ⊗≫ Y₃ ◁ (β_ Y₂ R).hom) ⊗≫
              (β_ Y₃ R).hom ▷ Y₂) ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_tensor_left_hom]; monoidal
      _ = P ◁ (β_ X₂ X₃).inv ⊗≫ g₂ ▷ X₃ ⊗≫ ((β_ Y₂ Q).inv ▷ X₃ ⊗≫
            Y₂ ◁ g₃ ⊗≫ ((Y₂ ◁ (β_ Y₃ R).inv ≫ (β_ Y₂ (Y₃ ⊗ R)).hom) ≫
              (β_ Y₃ R).hom ▷ Y₂)) ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_tensor_right_hom]; monoidal
      _ = P ◁ (β_ X₂ X₃).inv ⊗≫ g₂ ▷ X₃ ⊗≫ ((β_ Y₂ Q).inv ▷ X₃ ⊗≫
            (Y₂ ◁ g₃ ≫ (β_ Y₂ (R ⊗ Y₃)).hom)) ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_naturality_right, Category.assoc, ← comp_whiskerRight,
          Iso.inv_hom_id, id_whiskerRight, Category.comp_id]
        monoidal
      _ = P ◁ (β_ X₂ X₃).inv ⊗≫ g₂ ▷ X₃ ⊗≫ ((β_ Y₂ Q).inv ≫ (β_ Y₂ Q).hom) ▷ X₃ ⊗≫
            Q ◁ (β_ Y₂ X₃).hom ⊗≫ g₃ ▷ Y₂ ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_naturality_right, BraidedCategory.braiding_tensor_right_hom]
        monoidal
      _ = P ◁ (β_ X₂ X₃).inv ⊗≫ (g₂ ▷ X₃ ≫ (β_ (Q ⊗ Y₂) X₃).hom) ⊗≫ (β_ Q X₃).inv ▷ Y₂ ⊗≫
            g₃ ▷ Y₂ ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id, BraidedCategory.braiding_tensor_left_hom]
        calc
          _ = P ◁ (β_ X₂ X₃).inv ⊗≫ g₂ ▷ X₃ ⊗≫ Q ◁ (β_ Y₂ X₃).hom ⊗≫
                ((β_ Q X₃).hom ≫ (β_ Q X₃).inv) ▷ Y₂ ⊗≫ g₃ ▷ Y₂ ⊗≫ 𝟙 _ := by
            rw [Iso.hom_inv_id]; monoidal
          _ = _ := by monoidal
      _ = _ := by
        rw [BraidedCategory.braiding_naturality_left, hx]; monoidal
  rw [crossLeft, e, unrotate_whiskerLeft_comp, unrotate_comp_whiskerRight,
    unrotate_row r.symm q.symm p.symm]
  calc
    _ = 𝟙 _ ⊗≫ ((β_ X₃ nR).inv ▷ X₂ ⊗≫ ((X₃ ◁ (β_ X₂ nR).inv ⊗≫ (β_ X₂ X₃).inv ▷ nR ⊗≫
          X₂ ◁ S₃))) ⊗≫ S₂ ▷ Y₃ ⊗≫ nP ◁ (β_ Y₂ Y₃).hom ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_tensor_left_inv]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ X₃ nR).inv ▷ X₂ ⊗≫ ((β_ X₂ (X₃ ⊗ nR)).inv ≫ X₂ ◁ S₃) ⊗≫
          S₂ ▷ Y₃ ⊗≫ nP ◁ (β_ Y₂ Y₃).hom ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_tensor_right_inv]; monoidal
    _ = 𝟙 _ ⊗≫ crossLeft q r g₃ ▷ X₂ ⊗≫ nQ ◁ (β_ X₂ Y₃).inv ⊗≫ ((β_ X₂ nQ).inv ≫ S₂) ▷ Y₃ ⊗≫
          nP ◁ (β_ Y₂ Y₃).hom ⊗≫ 𝟙 _ := by
      rw [← BraidedCategory.braiding_inv_naturality_left,
        BraidedCategory.braiding_tensor_right_inv, crossLeft, ← hS₃]
      monoidal
    _ = 𝟙 _ ⊗≫ crossLeft q r g₃ ▷ X₂ ⊗≫ nQ ◁ (β_ X₂ Y₃).inv ⊗≫
          (crossLeft p q g₂ ▷ Y₃ ≫ (β_ (nP ⊗ Y₂) Y₃).hom) ⊗≫ (β_ nP Y₃).inv ▷ Y₂ ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_tensor_left_hom,
          show crossLeft p q g₂ = (β_ X₂ nQ).inv ≫ S₂ from rfl]
      calc
        _ = 𝟙 _ ⊗≫ crossLeft q r g₃ ▷ X₂ ⊗≫ nQ ◁ (β_ X₂ Y₃).inv ⊗≫
              ((β_ X₂ nQ).inv ≫ S₂) ▷ Y₃ ⊗≫ nP ◁ (β_ Y₂ Y₃).hom ⊗≫
                ((β_ nP Y₃).hom ≫ (β_ nP Y₃).inv) ▷ Y₂ ⊗≫ 𝟙 _ := by
          rw [Iso.hom_inv_id]; monoidal
        _ = _ := by monoidal
    _ = 𝟙 _ ⊗≫ crossLeft q r g₃ ▷ X₂ ⊗≫ nQ ◁ ((β_ X₂ Y₃).inv ≫ (β_ X₂ Y₃).hom) ⊗≫
          (β_ nQ Y₃).hom ▷ X₂ ⊗≫ Y₃ ◁ crossLeft p q g₂ ⊗≫ (β_ nP Y₃).inv ▷ Y₂ ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_naturality_left, BraidedCategory.braiding_tensor_left_hom]
      monoidal
    _ = _ := by rw [Iso.inv_hom_id]; monoidal

end Crossing

end TraceDualPair

end Canon
