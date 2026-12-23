/-
Formal linear combinations of the elements of a type, as functionals.
-/
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Formal linear combinations

A formal linear combination of the elements of `α` is taken as a functional on the functions
`α → k`, one in the span of the values at elements.  Operations extend linearly, and on elements
their extensions are the given operations by definition; for `α →₀ k`, the free module of Mathlib,
that would take a computation with sums.

## Main definitions

* `Supplements.FreeLinear.Combination k α`: the free module on `α`.
* `Supplements.FreeLinear.Combination.of`: the elements of `α`.
* `Supplements.FreeLinear.Combination.map`, `Supplements.FreeLinear.Combination.map₂`: linear
  and bilinear extensions.
-/

universe w u v x

namespace Supplements.FreeLinear

variable (k : Type w) [Field k]

/-- Formal `k`-linear combinations of the elements of `α`: the functionals on `α → k` in the span
of the values at elements. -/
def Combination (α : Type u) : Type (max w u) :=
  Submodule.span k (Set.range fun a : α => (LinearMap.proj a : (α → k) →ₗ[k] k))

namespace Combination

instance (α : Type u) : AddCommGroup (Combination k α) :=
  inferInstanceAs (AddCommGroup (Submodule.span k _))

instance (α : Type u) : Module k (Combination k α) :=
  inferInstanceAs (Module k (Submodule.span k _))

variable {k} {α : Type u} {β : Type v} {γ : Type x}

/-- The value of a combination at a function. -/
def eval (F : Combination k α) (φ : α → k) : k := F.1 φ

variable (k) in
/-- An element of `α` as a combination. -/
def of (a : α) : Combination k α := ⟨LinearMap.proj a, Submodule.subset_span ⟨a, rfl⟩⟩

/-- Combinations with the same values at all functions are equal. -/
@[ext]
theorem ext {F G : Combination k α} (h : ∀ φ, F.eval φ = G.eval φ) : F = G :=
  Subtype.ext (LinearMap.ext h)

/-- An element takes a function to its value. -/
theorem eval_of (a : α) (φ : α → k) : (of k a).eval φ = φ a := rfl

/-- Different elements are different combinations. -/
theorem of_injective : Function.Injective (of k : α → Combination k α) := fun a b h => by
  classical
  by_contra hab
  have := congrArg (fun F => F.eval fun c => if c = b then (1 : k) else 0) h
  simp [eval_of, hab] at this

/-- A property of all elements that is closed under linear combinations holds for all
combinations. -/
theorem induction {p : Combination k α → Prop} (F : Combination k α) (h : ∀ a, p (of k a))
    (h₀ : p 0) (h₁ : ∀ F G, p F → p G → p (F + G)) (h₂ : ∀ (r : k) F, p F → p (r • F)) : p F := by
  obtain ⟨F, hF⟩ := F
  induction hF using Submodule.span_induction with
  | mem _ hx => obtain ⟨a, rfl⟩ := hx; exact h a
  | zero => exact h₀
  | add F G hF hG h h' => exact h₁ ⟨F, hF⟩ ⟨G, hG⟩ h h'
  | smul r F hF h => exact h₂ r ⟨F, hF⟩ h

/-- Two combinations can be evaluated in either order. -/
theorem eval_comm (F : Combination k α) (G : Combination k β) (φ : α → β → k) :
    F.eval (fun a => G.eval (φ a)) = G.eval fun b => F.eval fun a => φ a b := by
  induction F using induction with
  | h a => rfl
  | h₀ => exact (map_zero G.1).symm
  | h₁ F F' h h' => exact (congrArg₂ (· + ·) h h').trans (map_add G.1 _ _).symm
  | h₂ r F h => exact (congrArg (r * ·) h).trans (map_smul G.1 r _).symm

/-- The linear extension of a map of types. -/
def map (f : α → β) (F : Combination k α) : Combination k β :=
  ⟨{ toFun := fun φ => F.eval fun a => φ (f a)
     map_add' := fun _ _ => map_add F.1 _ _
     map_smul' := fun _ _ => map_smul F.1 _ _ }, by
    induction F using induction with
    | h a => exact Submodule.subset_span ⟨f a, rfl⟩
    | h₀ => exact Submodule.zero_mem _
    | h₁ F G h h' => exact Submodule.add_mem _ h h'
    | h₂ r F h => exact Submodule.smul_mem _ r h⟩

/-- The bilinear extension of an operation. -/
def map₂ (m : α → β → γ) (F : Combination k α) (G : Combination k β) : Combination k γ :=
  ⟨{ toFun := fun φ => F.eval fun a => G.eval fun b => φ (m a b)
     map_add' := fun _ _ => (congrArg F.1 (funext fun _ => map_add G.1 _ _)).trans (map_add F.1 _ _)
     map_smul' := fun _ _ =>
      (congrArg F.1 (funext fun _ => map_smul G.1 _ _)).trans (map_smul F.1 _ _) }, by
    induction F using induction with
    | h a => exact (map (m a) G).2
    | h₀ => exact Submodule.zero_mem _
    | h₁ F G h h' => exact Submodule.add_mem _ h h'
    | h₂ r F h => exact Submodule.smul_mem _ r h⟩

end Combination

end Supplements.FreeLinear
