import Canon.Lemmas.Pivotal.Linear
import Canon.Lemmas.TensorCat.GradingDual
import Canon.TensorCat.GCentre

/-!
# Anchors of the components of a graded category

An anchor of degree `g` is an object `V` of degree `g` with a two-sided dual `V'` and an
invertible loop.

* `Grading.Anchor.retract_mem`: the object `V' ⊗ W` for `W` of degree `g` has degree `1`;
  `Grading.Anchor.incl_proj` exhibits `W` as a direct summand of `V ⊗ (V' ⊗ W)`, naturally in
  `W`.
* `Grading.Anchor.eq_of_whiskerRight`: whiskering with `V` is faithful.
* `Grading.Anchor.eq_whiskerRight`: a family of morphisms `P ⊗ W ⟶ Q ⊗ W`, natural in `W` of
  degree `g` and commuting with tensoring by objects of degree `1` on the right, is the whiskering
  of one morphism `P ⟶ Q`.
* `Grading.Anchor.component_of_iso`: an object `B` with `V ⊗ A ≅ B ⊗ V`, for `A` of degree `h`,
  has degree `g * h * g⁻¹`.
-/

universe w w' v u

noncomputable section

namespace TensorCat.Grading

open CategoryTheory MonoidalCategory Pivotal

variable {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

variable (k : Type w) [Field k] [Linear k C] in
/-- An anchor of degree `g`: an object of degree `g` with a two-sided dual and an invertible
loop. -/
structure Anchor (γ : Grading G C) (g : G) where
  /-- The object. -/
  V : C
  /-- Its two-sided dual. -/
  V' : C
  /-- The object has degree `g`. -/
  mem : γ.component g V
  /-- The dual is a right dual. -/
  pair : ExactPairing V V'
  /-- The dual is a left dual. -/
  pair' : ExactPairing V' V
  /-- The value of the loop. -/
  d : k
  /-- The loop is invertible. -/
  d_ne_zero : d ≠ 0
  /-- The loop of the object is the scalar `d`. -/
  loop : rightTrace V V' (𝟙 V) = d • 𝟙 (𝟙_ C)

namespace Anchor

variable {k : Type w} [Field k] [Linear k C] {γ : Grading G C} {g : G} (a : Anchor k γ g)

attribute [local instance] Anchor.pair Anchor.pair'

/-- The inclusion of an object `W` in `V ⊗ (V' ⊗ W)`. -/
def incl (W : C) : W ⟶ a.V ⊗ (a.V' ⊗ W) :=
  (λ_ W).inv ≫ η_ a.V a.V' ▷ W ≫ (α_ a.V a.V' W).hom

/-- The projection from `V ⊗ (V' ⊗ W)` to `W`. -/
def proj (W : C) : a.V ⊗ (a.V' ⊗ W) ⟶ W :=
  (α_ a.V a.V' W).inv ≫ ε_ a.V' a.V ▷ W ≫ (λ_ W).hom

/-- The inclusion is natural. -/
@[reassoc]
theorem incl_naturality {W W' : C} (f : W ⟶ W') :
    f ≫ a.incl W' = a.incl W ≫ a.V ◁ a.V' ◁ f := by
  dsimp only [incl]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
  simp

/-- The projection is natural. -/
@[reassoc]
theorem proj_naturality {W W' : C} (f : W ⟶ W') :
    a.V ◁ a.V' ◁ f ≫ a.proj W' = a.proj W ≫ f := by
  dsimp only [proj]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]
  simp

/-- The inclusion at a tensor product. -/
theorem incl_tensor (W Y : C) :
    a.incl (W ⊗ Y) = a.incl W ▷ Y ≫ (α_ _ _ _).hom ≫ a.V ◁ (α_ _ _ _).hom := by
  dsimp only [incl]
  monoidal

/-- The projection at a tensor product. -/
theorem proj_tensor (W Y : C) :
    a.proj (W ⊗ Y) = a.V ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫ a.proj W ▷ Y := by
  dsimp only [proj]
  monoidal

/-- The dual of the anchor has degree `g⁻¹`. -/
theorem mem' [MonoidalPreadditive C] : γ.component g⁻¹ a.V' :=
  γ.of_exactPairing_right a.V a.V' a.mem

/-- For `W` of degree `g * h` the object `V' ⊗ W` has degree `h`. -/
theorem retract_mem_mul [MonoidalPreadditive C] {h : G} {W : C} (hW : γ.component (g * h) W) :
    γ.component h (a.V' ⊗ W) := by
  simpa using γ.tensor_mem a.mem' hW

/-- For `W` of degree `g` the object `V' ⊗ W` has degree `1`. -/
theorem retract_mem [MonoidalPreadditive C] {W : C} (hW : γ.component g W) :
    γ.component 1 (a.V' ⊗ W) := by
  simpa using γ.tensor_mem a.mem' hW

/-- `V ⊗ (V' ⊗ W)` has degree `g` for `W` of degree `g`. -/
theorem double_mem [MonoidalPreadditive C] {W : C} (hW : γ.component g W) :
    γ.component g (a.V ⊗ (a.V' ⊗ W)) := by
  simpa using γ.tensor_mem a.mem (a.retract_mem hW)

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The inclusion followed by the projection is the loop. -/
@[reassoc]
theorem incl_proj (W : C) : a.incl W ≫ a.proj W = a.d • 𝟙 W := by
  dsimp only [incl, proj]
  have h := a.loop
  simp only [rightTrace, id_whiskerRight, Category.id_comp] at h
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, h]
  simp

/-- The partial trace over `V` of a whiskered morphism is the loop times the morphism. -/
theorem rightPartialTrace_whiskerRight {P Q : C} (f : P ⟶ Q) :
    rightPartialTrace a.V a.V' (f ▷ a.V) = a.d • f := by
  have h := rightPartialTrace_tensorHom a.V a.V' f (𝟙 a.V)
  rw [tensorHom_id, a.loop] at h
  rw [h]
  simp

/-- Whiskering with the anchor is faithful. -/
theorem eq_of_whiskerRight {P Q : C} {f f' : P ⟶ Q} (h : f ▷ a.V = f' ▷ a.V) : f = f' := by
  have h' := congrArg (rightPartialTrace a.V a.V') h
  rw [a.rightPartialTrace_whiskerRight, a.rightPartialTrace_whiskerRight] at h'
  exact smul_right_injective _ a.d_ne_zero h'

/-- Whiskering with three anchors is faithful. -/
theorem eq_of_whiskerRight₃ {h l : G} (b : Anchor k γ h) (c : Anchor k γ l) {P Q : C}
    {f f' : P ⟶ Q} (H : f ▷ ((a.V ⊗ b.V) ⊗ c.V) = f' ▷ ((a.V ⊗ b.V) ⊗ c.V)) : f = f' := by
  refine a.eq_of_whiskerRight (b.eq_of_whiskerRight (c.eq_of_whiskerRight ?_))
  calc f ▷ a.V ▷ b.V ▷ c.V = 𝟙 _ ⊗≫ f ▷ ((a.V ⊗ b.V) ⊗ c.V) ⊗≫ 𝟙 _ := by monoidal
    _ = f' ▷ a.V ▷ b.V ▷ c.V := by rw [H]; monoidal

/-- The morphism that a natural family `φ W : P ⊗ W ⟶ Q ⊗ W` whiskers. -/
def restrict {P Q : C} (φ : ∀ W, γ.component g W → (P ⊗ W ⟶ Q ⊗ W)) : P ⟶ Q :=
  a.d⁻¹ • rightPartialTrace a.V a.V' (φ a.V a.mem)

/-- A family `φ W : P ⊗ W ⟶ Q ⊗ W`, natural in `W` of degree `g` and commuting with tensoring
by objects of degree `1` on the right, is the whiskering of `Anchor.restrict φ`. -/
theorem eq_whiskerRight {P Q : C} (φ : ∀ W, γ.component g W → (P ⊗ W ⟶ Q ⊗ W))
    (nat : ∀ {W W' : C} (hW : γ.component g W) (hW' : γ.component g W') (f : W ⟶ W'),
      P ◁ f ≫ φ W' hW' = φ W hW ≫ Q ◁ f)
    (tens : ∀ W Y (hW : γ.component g W), γ.component 1 Y → ∀ h : γ.component g (W ⊗ Y),
      φ (W ⊗ Y) h = (α_ P W Y).inv ≫ φ W hW ▷ Y ≫ (α_ Q W Y).hom)
    (W : C) (hW : γ.component g W) : φ W hW = a.restrict φ ▷ W := by
  have key : a.d • φ W hW = rightPartialTrace a.V a.V' (φ a.V a.mem) ▷ W := by
    calc a.d • φ W hW = φ W hW ≫ Q ◁ (a.incl W ≫ a.proj W) := by
          rw [a.incl_proj]
          simp
      _ = P ◁ a.incl W ≫ φ _ (a.double_mem hW) ≫ Q ◁ a.proj W := by
          rw [MonoidalCategory.whiskerLeft_comp, ← reassoc_of% nat hW (a.double_mem hW)]
      _ = _ := by
          rw [tens a.V _ a.mem (a.retract_mem hW)]
          dsimp only [incl, proj, rightPartialTrace]
          monoidal
  rw [restrict, MonoidalLinear.smul_whiskerRight, ← key, smul_smul,
    inv_mul_cancel₀ a.d_ne_zero, one_smul]

/-- If `V ⊗ A ≅ B ⊗ V` and `A` has degree `h`, then `B` has degree `g * h * g⁻¹`. -/
theorem component_of_iso {h : G} {A B : C} (hA : γ.component h A) (e : a.V ⊗ A ≅ B ⊗ a.V) :
    γ.component (g * h * g⁻¹) B := by
  refine γ.of_retract
    (i := a.d⁻¹ • ((ρ_ B).inv ≫ B ◁ η_ a.V a.V' ≫ (α_ B a.V a.V').inv))
    (r := (α_ B a.V a.V').hom ≫ B ◁ ε_ a.V' a.V ≫ (ρ_ B).hom) ?_
    (γ.tensor_mem (γ.of_iso e (γ.tensor_mem a.mem hA)) a.mem')
  have hl := a.loop
  simp only [rightTrace, id_whiskerRight, Category.id_comp] at hl
  simp only [Linear.smul_comp, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, hl]
  simp [smul_smul, inv_mul_cancel₀ a.d_ne_zero]

end Anchor

end TensorCat.Grading
