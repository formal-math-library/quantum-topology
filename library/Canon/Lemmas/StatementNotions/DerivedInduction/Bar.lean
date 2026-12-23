/-
The bar complex of two modules over an algebra.
-/
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# The bar complex

Let `A` be an algebra in an additive monoidal category, `P` a right and `M` a left module over it.
The bar complex of `P` and `M` has the terms `P ⊗ A ⊗ ⋯ ⊗ A ⊗ M`.  Its differential is the
alternating sum of the products of two neighbours.  For modules over a linear category see
`CategoryTheory.Linear.RightModule.bar`.

## Main definitions

* `StatementNotions.DerivedInduction.barLevel A M p`: the product of `p` copies of `A` and `M`.
* `StatementNotions.DerivedInduction.bar`: the bar complex.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj

noncomputable section

namespace StatementNotions.DerivedInduction

variable {𝒞 : Type*} [Category* 𝒞] [MonoidalCategory 𝒞]

section Products

variable {X Y Y' V V' W Z Z' : 𝒞}

/-- The product of the first two factors. -/
def firstProduct (f : X ⊗ Y ⟶ W) (Z : 𝒞) : X ⊗ Y ⊗ Z ⟶ W ⊗ Z :=
  (α_ X Y Z).inv ≫ f ▷ Z

theorem firstProduct_naturality (f : X ⊗ Y ⟶ W) (g : Z ⟶ Z') :
    X ◁ Y ◁ g ≫ firstProduct f Z' = firstProduct f Z ≫ W ◁ g := by
  simp [firstProduct, ← whisker_exchange]

theorem firstProduct_tensorHom {X₁ Y₁ W₁ Z₁ : 𝒞} {f : X ⊗ Y ⟶ W} {f₁ : X₁ ⊗ Y₁ ⟶ W₁} {x : X ⟶ X₁}
    {y : Y ⟶ Y₁} {w : W ⟶ W₁} (h : f ≫ w = (x ⊗ₘ y) ≫ f₁) (z : Z ⟶ Z₁) :
    firstProduct f Z ≫ (w ⊗ₘ z) = (x ⊗ₘ y ⊗ₘ z) ≫ firstProduct f₁ Z₁ := by
  rw [firstProduct, firstProduct, associator_inv_naturality_assoc, Category.assoc, ← tensorHom_id,
    ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h, Category.id_comp,
    Category.comp_id]

theorem firstProduct_assoc {f : X ⊗ Y ⟶ V} {g : V ⊗ Y' ⟶ W} {f' : Y ⊗ Y' ⟶ V'} {g' : X ⊗ V' ⟶ W}
    (h : f ▷ Y' ≫ g = (α_ X Y Y').hom ≫ X ◁ f' ≫ g') (Z : 𝒞) :
    X ◁ firstProduct f' Z ≫ firstProduct g' Z = firstProduct f (Y' ⊗ Z) ≫ firstProduct g Z := by
  have h := congr($h ▷ Z)
  simp only [comp_whiskerRight] at h
  simp only [firstProduct, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← cancel_epi (X ◁ (α_ Y Y' Z).hom), ← cancel_epi (α_ X (Y ⊗ Y') Z).hom]
  simp [h]

variable (A : 𝒞) [MonObj A]

/-- The element `1` of the algebra as a new first factor. -/
def unitFactor (Z : 𝒞) : Z ⟶ A ⊗ Z :=
  (λ_ Z).inv ≫ η[A] ▷ Z

theorem unitFactor_naturality (f : Z ⟶ Z') : unitFactor A Z ≫ A ◁ f = f ≫ unitFactor A Z' := by
  simp [unitFactor, ← whisker_exchange]

variable {A} in
theorem unitFactor_tensorHom {A₁ : 𝒞} [MonObj A₁] {φ : A ⟶ A₁} (h : η[A] ≫ φ = η[A₁])
    (f : Z ⟶ Z') : unitFactor A Z ≫ (φ ⊗ₘ f) = f ≫ unitFactor A₁ Z' := by
  rw [tensorHom_def', ← Category.assoc, unitFactor_naturality, Category.assoc, unitFactor,
    Category.assoc, ← comp_whiskerRight, h, unitFactor]

theorem unitFactor_firstProduct (Z : 𝒞) :
    unitFactor A (A ⊗ Z) ≫ firstProduct μ[A] Z = 𝟙 _ := by
  have h := congr($(MonObj.one_mul A) ▷ Z)
  simp only [comp_whiskerRight] at h
  simp [unitFactor, firstProduct, h]

theorem whiskerLeft_unitFactor_firstProduct (Z : 𝒞) :
    A ◁ unitFactor A Z ≫ firstProduct μ[A] Z = 𝟙 _ := by
  have h := congr($(MonObj.mul_one A) ▷ Z)
  rw [comp_whiskerRight] at h
  simp only [unitFactor, firstProduct, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, h]
  simp

variable {A} {B : 𝒞} {ι : B ⟶ A} {ρ : A ⊗ B ⟶ A} (hι : ρ = A ◁ ι ≫ μ[A])

include hι in
theorem unitFactor_firstProduct_right :
    unitFactor A (B ⊗ Z) ≫ firstProduct ρ Z = ι ▷ Z := by
  have h : firstProduct ρ Z = A ◁ ι ▷ Z ≫ firstProduct μ[A] Z := by simp [firstProduct, hι]
  rw [h, ← Category.assoc, unitFactor_naturality, Category.assoc, unitFactor_firstProduct,
    Category.comp_id]

end Products

section Levels

variable (A : 𝒞) {A₁ M M₁ : 𝒞}

/-- The product of `p` copies of `A` and one of `M`. -/
def barLevel (M : 𝒞) : ℕ → 𝒞
  | 0 => M
  | p + 1 => A ⊗ barLevel M p

variable {A}

/-- The map of the products given by maps of the factors. -/
def barLevelMap (α : A ⟶ A₁) (f : M ⟶ M₁) : ∀ p, barLevel A M p ⟶ barLevel A₁ M₁ p
  | 0 => f
  | p + 1 => α ⊗ₘ barLevelMap α f p

end Levels

variable [Preadditive 𝒞] {A P M : 𝒞} [MonObj A]

/-- The alternating sum of the products of neighbours in `A ⊗ ⋯ ⊗ A ⊗ M`. -/
def barFace (act : A ⊗ M ⟶ M) : ∀ p, A ⊗ barLevel A M p ⟶ barLevel A M p
  | 0 => act
  | p + 1 => firstProduct μ[A] (barLevel A M p) - A ◁ barFace act p

/-- The alternating sum of the products of neighbours in `P ⊗ A ⊗ ⋯ ⊗ A ⊗ M`. -/
def barD (ρ : P ⊗ A ⟶ P) (act : A ⊗ M ⟶ M) (p : ℕ) :
    P ⊗ A ⊗ barLevel A M p ⟶ P ⊗ barLevel A M p :=
  firstProduct ρ (barLevel A M p) - P ◁ barFace act p

theorem unitFactor_barD_right {A' Z : 𝒞} [MonObj A'] {ι : A ⟶ A'} {ρ : A' ⊗ A ⟶ A'}
    (hι : ρ = A' ◁ ι ≫ μ[A']) (act : A ⊗ M ⟶ M) (t : Z ⟶ A ⊗ M) :
    (t ≫ unitFactor A' (A ⊗ M)) ≫ barD ρ act 0 = t ≫ ι ▷ M - (t ≫ act) ≫ unitFactor A' M := by
  show (t ≫ unitFactor A' (A ⊗ M)) ≫ (firstProduct ρ M - A' ◁ act) = _
  rw [Preadditive.comp_sub, Category.assoc, Category.assoc, unitFactor_firstProduct_right hι,
    unitFactor_naturality, Category.assoc]

variable [MonoidalPreadditive 𝒞]

theorem whiskerLeft_sub (P : 𝒞) {X Y : 𝒞} (f g : X ⟶ Y) : P ◁ (f - g) = P ◁ f - P ◁ g :=
  (tensorLeft P).map_sub

/-- Two successive alternating sums cancel, one level up. -/
theorem barD_comp_aux {ρ : P ⊗ A ⟶ P} (hρ : ρ ▷ A ≫ ρ = (α_ P A A).hom ≫ P ◁ μ[A] ≫ ρ) {Z : 𝒞}
    {b : A ⊗ Z ⟶ Z} (h : (firstProduct μ[A] Z - A ◁ b) ≫ b = 0) :
    (firstProduct ρ (A ⊗ Z) - P ◁ (firstProduct μ[A] Z - A ◁ b)) ≫
      (firstProduct ρ Z - P ◁ b) = 0 := by
  rw [Preadditive.comp_sub, Preadditive.sub_comp, Preadditive.sub_comp,
    ← MonoidalCategory.whiskerLeft_comp, h, MonoidalPreadditive.whiskerLeft_zero,
    whiskerLeft_sub, Preadditive.sub_comp, firstProduct_assoc hρ, firstProduct_naturality]
  abel

theorem barFace_comp {act : A ⊗ M ⟶ M} (hact : μ[A] ▷ M ≫ act = (α_ A A M).hom ≫ A ◁ act ≫ act) :
    ∀ p, barFace act (p + 1) ≫ barFace act p = 0
  | 0 => by
    show (firstProduct μ[A] M - A ◁ act) ≫ act = 0
    rw [Preadditive.sub_comp, firstProduct, Category.assoc, hact, Iso.inv_hom_id_assoc, sub_self]
  | p + 1 => barD_comp_aux (MonObj.mul_assoc A) (barFace_comp hact p)

theorem barD_comp {ρ : P ⊗ A ⟶ P} (hρ : ρ ▷ A ≫ ρ = (α_ P A A).hom ≫ P ◁ μ[A] ≫ ρ)
    {act : A ⊗ M ⟶ M} (hact : μ[A] ▷ M ≫ act = (α_ A A M).hom ≫ A ◁ act ≫ act) (p : ℕ) :
    barD ρ act (p + 1) ≫ barD ρ act p = 0 :=
  barD_comp_aux hρ (barFace_comp hact p)

variable {ρ : P ⊗ A ⟶ P} (hρ : ρ ▷ A ≫ ρ = (α_ P A A).hom ≫ P ◁ μ[A] ≫ ρ) {act : A ⊗ M ⟶ M}
  (hact : μ[A] ▷ M ≫ act = (α_ A A M).hom ≫ A ◁ act ≫ act)

/-- The **bar complex** of a right module `P` and a left module `M`. -/
def bar : ChainComplex 𝒞 ℕ :=
  ChainComplex.of (fun p => P ⊗ barLevel A M p) (barD ρ act) (barD_comp hρ hact)

theorem bar_d (p : ℕ) : (bar hρ hact).d (p + 1) p = barD ρ act p :=
  ChainComplex.of_d (fun p => P ⊗ barLevel A M p) (barD ρ act) p

section Action

variable {Q : 𝒞} (l : Q ⊗ P ⟶ P)

/-- An action on `P` from the left gives one on the terms of the bar complex. -/
def barAct (p : ℕ) : Q ⊗ (bar hρ hact).X p ⟶ (bar hρ hact).X p :=
  firstProduct l (barLevel A M p)

theorem barAct_comp_d (h : l ▷ A ≫ ρ = (α_ Q P A).hom ≫ Q ◁ ρ ≫ l) (p : ℕ) :
    barAct hρ hact l (p + 1) ≫ (bar hρ hact).d (p + 1) p =
      Q ◁ (bar hρ hact).d (p + 1) p ≫ barAct hρ hact l p := by
  rw [bar_d]
  show firstProduct l _ ≫ barD ρ act p = Q ◁ barD ρ act p ≫ firstProduct l _
  rw [barD, whiskerLeft_sub, Preadditive.comp_sub, Preadditive.sub_comp, firstProduct_assoc h,
    firstProduct_naturality]

theorem barAct_assoc {m : Q ⊗ Q ⟶ Q} (h : m ▷ P ≫ l = (α_ Q Q P).hom ≫ Q ◁ l ≫ l) (p : ℕ) :
    m ▷ (bar hρ hact).X p ≫ barAct hρ hact l p =
      (α_ _ _ _).hom ≫ Q ◁ barAct hρ hact l p ≫ barAct hρ hact l p := by
  show m ▷ (P ⊗ barLevel A M p) ≫ firstProduct l _ =
    (α_ _ _ _).hom ≫ Q ◁ firstProduct l _ ≫ firstProduct l _
  rw [firstProduct_assoc h]
  simp [firstProduct]

end Action

section Maps

variable {A₁ P₁ M₁ : 𝒞} [MonObj A₁] {α : A ⟶ A₁} (hα : μ[A] ≫ α = (α ⊗ₘ α) ≫ μ[A₁]) {f : M ⟶ M₁}
  {act₁ : A₁ ⊗ M₁ ⟶ M₁} (hf : act ≫ f = (α ⊗ₘ f) ≫ act₁)

omit [MonoidalPreadditive 𝒞] in
include hα hf in
theorem barFace_naturality : ∀ p, barFace act p ≫ barLevelMap α f p =
    (α ⊗ₘ barLevelMap α f p) ≫ barFace act₁ p
  | 0 => hf
  | p + 1 => by
    show (firstProduct μ[A] (barLevel A M p) - A ◁ barFace act p) ≫ (α ⊗ₘ barLevelMap α f p) =
      (α ⊗ₘ α ⊗ₘ barLevelMap α f p) ≫
        (firstProduct μ[A₁] (barLevel A₁ M₁ p) - A₁ ◁ barFace act₁ p)
    rw [Preadditive.sub_comp, Preadditive.comp_sub, firstProduct_tensorHom hα, ← id_tensorHom,
      ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
      Category.comp_id, barFace_naturality p]

variable {ρ₁ : P₁ ⊗ A₁ ⟶ P₁} (hρ₁ : ρ₁ ▷ A₁ ≫ ρ₁ = (α_ P₁ A₁ A₁).hom ≫ P₁ ◁ μ[A₁] ≫ ρ₁)
  (hact₁ : μ[A₁] ▷ M₁ ≫ act₁ = (α_ A₁ A₁ M₁).hom ≫ A₁ ◁ act₁ ≫ act₁) {φ : P ⟶ P₁}
  (hφ : ρ ≫ φ = (φ ⊗ₘ α) ≫ ρ₁)

/-- The map of bar complexes given by maps of the algebras and modules. -/
def barMap : bar hρ hact ⟶ bar hρ₁ hact₁ :=
  ChainComplex.ofHom (fun p => φ ⊗ₘ barLevelMap α f p) fun p => by
    rw [bar_d, bar_d]
    show (φ ⊗ₘ α ⊗ₘ barLevelMap α f p) ≫ barD ρ₁ act₁ p = barD ρ act p ≫ (φ ⊗ₘ barLevelMap α f p)
    rw [barD, barD, Preadditive.sub_comp, Preadditive.comp_sub, firstProduct_tensorHom hφ,
      ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id, barFace_naturality hα hf]

theorem barAct_barMap {Q Q₁ : 𝒞} {l : Q ⊗ P ⟶ P} {l₁ : Q₁ ⊗ P₁ ⟶ P₁} {ψ : Q ⟶ Q₁}
    (h : l ≫ φ = (ψ ⊗ₘ φ) ≫ l₁) (p : ℕ) :
    barAct hρ hact l p ≫ (barMap hρ hact hα hf hρ₁ hact₁ hφ).f p =
      (ψ ⊗ₘ (barMap hρ hact hα hf hρ₁ hact₁ hφ).f p) ≫ barAct hρ₁ hact₁ l₁ p :=
  firstProduct_tensorHom h _

end Maps

section Contraction

omit [MonoidalPreadditive 𝒞] in
/-- The element `1` as a new first factor contracts the alternating sums. -/
theorem unitFactor_barD (act : A ⊗ M ⟶ M) (p : ℕ) : unitFactor A _ ≫ barD μ[A] act p +
    barFace act p ≫ unitFactor A _ = 𝟙 (A ⊗ barLevel A M p) := by
  rw [barD, Preadditive.comp_sub, unitFactor_naturality, sub_add_cancel, unitFactor_firstProduct]

/-- The contraction of the bar complex of the algebra itself. -/
def barContraction : ∀ p, (bar (MonObj.mul_assoc A) hact).X p ⟶
    (bar (MonObj.mul_assoc A) hact).X (p + 1)
  | 0 => (𝟙 (A ⊗ M) - act ≫ unitFactor A M) ≫ unitFactor A (A ⊗ M)
  | p + 1 => unitFactor A (A ⊗ barLevel A M (p + 1))

/-- The augmentation of the bar complex of the algebra itself. -/
def barε : (bar (MonObj.mul_assoc A) hact).X 0 ⟶ M := act

/-- The module in the bar complex of the algebra itself. -/
def barη : M ⟶ (bar (MonObj.mul_assoc A) hact).X 0 := unitFactor A M

variable (hunit : unitFactor A M ≫ act = 𝟙 M)

include hunit in
theorem barη_ε : barη hact ≫ barε hact = 𝟙 M := hunit

include hunit in
theorem barη_contraction : barη hact ≫ barContraction hact 0 = 0 := by
  show unitFactor A M ≫ (𝟙 (A ⊗ M) - act ≫ unitFactor A M) ≫ unitFactor A (A ⊗ M) = 0
  rw [← Category.assoc, Preadditive.comp_sub, reassoc_of% hunit, Category.comp_id, sub_self,
    Limits.zero_comp]

include hunit in
theorem barContraction_zero : barContraction hact 0 ≫ (bar (MonObj.mul_assoc A) hact).d 1 0 +
    barε hact ≫ barη hact = 𝟙 _ := by
  have key : ∀ d : A ⊗ A ⊗ M ⟶ A ⊗ M, unitFactor A (A ⊗ M) ≫ d + act ≫ unitFactor A M = 𝟙 _ →
      ((𝟙 (A ⊗ M) - act ≫ unitFactor A M) ≫ unitFactor A (A ⊗ M)) ≫ d + act ≫ unitFactor A M =
        𝟙 _ := fun d h => by
    rw [Category.assoc, eq_sub_of_add_eq h, Preadditive.sub_comp, Preadditive.comp_sub,
      Preadditive.comp_sub]
    simp [reassoc_of% hunit]
  exact (congrArg (barContraction hact 0 ≫ · + _) (bar_d _ hact 0)).trans
    (key _ (unitFactor_barD act 0))

theorem barContraction_succ (p : ℕ) :
    barContraction hact (p + 1) ≫ (bar (MonObj.mul_assoc A) hact).d (p + 2) (p + 1) +
      (bar (MonObj.mul_assoc A) hact).d (p + 1) p ≫ barContraction hact p = 𝟙 _ := by
  rw [bar_d, bar_d]
  refine .trans (congrArg (_ + ·) ?_) (unitFactor_barD act (p + 1))
  have key : ∀ {X : 𝒞} (d : X ⟶ A ⊗ M), d ≫ act = 0 →
      d ≫ (𝟙 (A ⊗ M) - act ≫ unitFactor A M) ≫ unitFactor A (A ⊗ M) = d ≫ unitFactor A _ :=
    fun d h => by
      rw [← Category.assoc, Preadditive.comp_sub, reassoc_of% h, Limits.zero_comp, sub_zero,
        Category.comp_id]
  rcases p with _ | p
  exacts [key _ (barFace_comp hact 0), rfl]

end Contraction

end StatementNotions.DerivedInduction
