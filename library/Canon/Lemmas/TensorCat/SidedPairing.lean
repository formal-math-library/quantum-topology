/-
A pairing whose two maps from elements to functionals differ.
-/
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan

/-!
# A pairing that is bijective on one side only

In functors from the span shape `1 ← 0 → 2` to rational vector spaces, with the pointwise tensor
product, let `F` be `ℚ` at `0`, `ℚ²` at `1` and zero at `2`, the map to `ℚ²` being the first
inclusion, with the form `(a, b) ↦ a₁ b₂` at `1`.  Then `f ↦ ω ∘ (f ⊗ F)` is a bijection from
`Hom(𝟙, F)` onto `Hom(F, 𝟙)` and `f ↦ ω ∘ (F ⊗ f)` is zero.
-/

noncomputable section

namespace TensorCat

namespace SidedPairing

open CategoryTheory MonoidalCategory Limits
open scoped TensorProduct

/-- The category of spans of rational vector spaces. -/
abbrev Spans : Type 1 := WalkingSpan ⥤ ModuleCat.{0} ℚ

/-- The first inclusion of `ℚ` into `ℚ²`. -/
def firstInclusion : ℚ →ₗ[ℚ] ℚ × ℚ where
  toFun a := (a, 0)
  map_add' a b := by simp
  map_smul' c a := by simp

/-- The span `ℚ² ← ℚ → 0`. -/
def obj : Spans :=
  span (X := ModuleCat.of ℚ ℚ) (Y := ModuleCat.of ℚ (ℚ × ℚ)) (Z := ModuleCat.of ℚ PUnit.{1})
    (ModuleCat.ofHom firstInclusion) 0

/-- The bilinear form `(a, b) ↦ a₁ b₂`. -/
def form : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun a b => a.1 * b.2) (fun a a' b => add_mul a.1 a'.1 b.2)
    (fun c a b => mul_assoc c a.1 b.2) (fun a b b' => mul_add a.1 b.2 b'.2)
    (fun c a b => mul_left_comm a.1 c b.2)

/-- The pairing of the span with itself. -/
def pairing : obj ⊗ obj ⟶ 𝟙_ Spans where
  app j := match j with
    | WalkingSpan.zero => 0
    | WalkingSpan.left => ModuleCat.ofHom (TensorProduct.lift form)
    | WalkingSpan.right => 0
  naturality := by
    intro j j' f
    rcases f with _ | b
    · simp
    · cases b
      · apply ModuleCat.MonoidalCategory.tensor_ext
        intro x y
        change form (firstInclusion x) (firstInclusion y) = (0 : ℚ)
        exact mul_zero _
      · apply ModuleCat.MonoidalCategory.tensor_ext
        intro x y
        rfl

/-- The value of a morphism `𝟙 ⟶ F` at the apex. -/
def elem (f : 𝟙_ Spans ⟶ obj) : ℚ := (f.app WalkingSpan.zero).hom (1 : ℚ)

/-- A morphism `𝟙 ⟶ F` at the left foot is the inclusion of its value at the apex. -/
theorem app_left_elem (f : 𝟙_ Spans ⟶ obj) :
    (f.app WalkingSpan.left).hom (1 : ℚ) = (elem f, (0 : ℚ)) := by
  have h := congrArg (fun φ : (𝟙_ Spans).obj WalkingSpan.zero ⟶ obj.obj WalkingSpan.left =>
    φ.hom (1 : ℚ)) (f.naturality WalkingSpan.Hom.fst)
  exact h

/-- Two morphisms into the unit agree when they agree at the left foot. -/
theorem hom_unit_ext {φ ψ : obj ⟶ 𝟙_ Spans}
    (h : φ.app WalkingSpan.left = ψ.app WalkingSpan.left) : φ = ψ := by
  apply NatTrans.ext
  funext j
  rcases j with _ | _ | _
  · have e₁ := φ.naturality WalkingSpan.Hom.fst
    have e₂ := ψ.naturality WalkingSpan.Hom.fst
    rw [h] at e₁
    simpa using e₁.symm.trans e₂
  · exact h
  · apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => ?_
    have hx : x = (0 : PUnit.{1}) := rfl
    rw [hx]
    exact (map_zero _).trans (map_zero _).symm

/-- The map `f ↦ ω ∘ (f ⊗ F)` at the left foot is `b ↦ f₀ b₂`. -/
theorem left_app (f : 𝟙_ Spans ⟶ obj) (b : ℚ × ℚ) :
    (((λ_ obj).inv ≫ f ▷ obj ≫ pairing).app WalkingSpan.left).hom b = elem f * b.2 := by
  change form ((f.app WalkingSpan.left).hom (1 : ℚ)) b = _
  rw [app_left_elem]
  rfl

/-- The map `f ↦ ω ∘ (F ⊗ f)` is zero. -/
theorem right_eq_zero (f : 𝟙_ Spans ⟶ obj) : (ρ_ obj).inv ≫ obj ◁ f ≫ pairing = 0 := by
  refine hom_unit_ext (ModuleCat.hom_ext (LinearMap.ext fun b => ?_))
  change form b ((f.app WalkingSpan.left).hom (1 : ℚ)) = 0
  rw [app_left_elem]
  exact mul_zero _

/-- The generator of `Hom(𝟙, F)`, times a scalar. -/
def point (a : ℚ) : 𝟙_ Spans ⟶ obj where
  app j := match j with
    | WalkingSpan.zero => ModuleCat.ofHom (a • LinearMap.id)
    | WalkingSpan.left => ModuleCat.ofHom (a • firstInclusion)
    | WalkingSpan.right => 0
  naturality := by
    intro j j' f
    rcases f with _ | b
    · simp
    · cases b
      · apply ModuleCat.hom_ext
        refine LinearMap.ext fun x => ?_
        change a • firstInclusion x = firstInclusion (a • x)
        rw [map_smul]
      · apply ModuleCat.hom_ext
        refine LinearMap.ext fun x => ?_
        rfl

/-- The map `f ↦ ω ∘ (f ⊗ F)` is bijective. -/
theorem bijective_left :
    Function.Bijective fun f : 𝟙_ Spans ⟶ obj => (λ_ obj).inv ≫ f ▷ obj ≫ pairing := by
  constructor
  · intro f g h
    have e : elem f = elem g := by
      have := congrArg (fun φ : obj ⟶ 𝟙_ Spans => (φ.app WalkingSpan.left).hom ((0, 1) : ℚ × ℚ)) h
      simp only [left_app, mul_one] at this
      exact this
    apply NatTrans.ext
    funext j
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    rcases j with _ | _ | _
    · exact e
    · exact (app_left_elem f).trans ((congrArg (·, (0 : ℚ)) e).trans (app_left_elem g).symm)
    · rfl
  · intro φ
    refine ⟨point ((φ.app WalkingSpan.left).hom ((0, 1) : ℚ × ℚ)),
      hom_unit_ext (ModuleCat.hom_ext (LinearMap.ext fun b => ?_))⟩
    refine (left_app _ b).trans ?_
    have h₀ : (φ.app WalkingSpan.left).hom ((1, 0) : ℚ × ℚ) = (0 : ℚ) := by
      have e₁ := congrArg (fun ψ : obj.obj WalkingSpan.zero ⟶ (𝟙_ Spans).obj WalkingSpan.left =>
        ψ.hom (1 : ℚ)) (φ.naturality WalkingSpan.Hom.fst)
      have e₂ := congrArg (fun ψ : obj.obj WalkingSpan.zero ⟶ (𝟙_ Spans).obj WalkingSpan.right =>
        ψ.hom (1 : ℚ)) (φ.naturality WalkingSpan.Hom.snd)
      have z : (φ.app WalkingSpan.right).hom (0 : PUnit.{1}) = (0 : ℚ) := map_zero _
      exact e₁.trans (e₂.symm.trans z)
    let L : (ℚ × ℚ) →ₗ[ℚ] ℚ := (φ.app WalkingSpan.left).hom
    obtain ⟨b₁, b₂⟩ := (b : ℚ × ℚ)
    change L (0, 1) * (1 : ℚ) * b₂ = L (b₁, b₂)
    have hb : ((b₁, b₂) : ℚ × ℚ) = b₁ • ((1, 0) : ℚ × ℚ) + b₂ • ((0, 1) : ℚ × ℚ) := by
      ext <;> simp
    rw [hb, map_add, map_smul, map_smul, show L (1, 0) = 0 from h₀, smul_zero, zero_add, mul_one]
    exact mul_comm _ _

/-- The map `f ↦ ω ∘ (F ⊗ f)` is not injective. -/
theorem not_injective_right :
    ¬ Function.Injective fun f : 𝟙_ Spans ⟶ obj => (ρ_ obj).inv ≫ obj ◁ f ≫ pairing := by
  intro h
  have e := h (a₁ := point 1) (a₂ := point 0) ((right_eq_zero _).trans (right_eq_zero _).symm)
  have h1 := congrArg elem e
  change (1 : ℚ) * 1 = 0 * 1 at h1
  norm_num at h1

end SidedPairing

end TensorCat
