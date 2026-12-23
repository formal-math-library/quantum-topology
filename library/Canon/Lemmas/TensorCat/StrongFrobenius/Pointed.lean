/-
Pointed fusion categories have the strong Frobenius property.
-/
import Canon.Lemmas.TensorCat.StrongFrobenius.Connected
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Pointed fusion categories have the strong Frobenius property

* `TensorCat.IsNormalizedFPdim.eq_of_simple_of_isPointed`: over a pointed fusion category, a
  normalised Frobenius–Perron dimension on an indecomposable semisimple module category takes
  one value on all simple objects.
* `TensorCat.hasStrongFrobeniusProperty_of_isPointed`: hence, if `M` has `r` classes of simple
  objects and `C` has `N`, the square of `FPdim(C) / d m` is the natural number `N * r`, and
  the quotient is an algebraic integer.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe w v₁ u₁ v₂ u₂

section Pointed

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- Over a pointed fusion category, a normalised Frobenius–Perron dimension on an
indecomposable semisimple module category has the same value at any two simple objects: one
is a summand of the product of the other with a simple, hence invertible, object of
dimension `1`. -/
theorem IsNormalizedFPdim.eq_of_simple_of_isPointed {M : Type u₂} [Category.{v₂} M]
    [Preadditive M] [Linear k M] [MonoidalLeftAction C M] [IsModuleCategory k C M]
    [IsSemisimple M] (hC : IsPointed C) (hM : IsIndecomposableAction C M) {d : M → ℝ}
    (h : IsNormalizedFPdim k C M d) (m n : M) [Simple m] [Simple n] : d m = d n := by
  have key : ∀ (m n : M) [Simple m] [Simple n], d n ≤ d m := by
    intro m n _ _
    obtain ⟨X, f, hf⟩ := hM.exists_hom_ne_zero k m n
    obtain ⟨S, hS, g, hg⟩ := exists_simple_hom_ne_zero k f hf
    have h1 := h.le_of_hom_ne_zero k g hg
    rwa [h.actionObj, (FrobeniusPerron.isPointed_iff_forall_simple_FPdim_eq_one k).1 hC S hS,
      one_mul] at h1
  exact le_antisymm (key n m) (key m n)

variable (k C) in
/-- **A pointed fusion category has the strong Frobenius property.** For an indecomposable
module category with `r` classes of simple objects over a pointed fusion category with `N`
classes of simple objects, every simple object has normalised dimension `√(N / r)`, and
`FPdim(C) / √(N / r)` has square `N * r`. -/
theorem hasStrongFrobeniusProperty_of_isPointed (hC : IsPointed C) :
    HasStrongFrobeniusProperty.{w, v₁, u₁} k C := by
  intro M _ _ _ _ _ _ _ hM d hd m hm
  classical
  have := Fintype.ofFinite (SimpleClass M)
  have hsum : (Fintype.card (SimpleClass M) : ℝ) * d m ^ 2 = FPdimCat k C := by
    rw [← hd.sum_sq_eq]
    have hconst : ∀ a ∈ (Finset.univ : Finset (SimpleClass M)), d a.out ^ 2 = d m ^ 2 :=
      fun a _ => by rw [hd.eq_of_simple_of_isPointed hC hM a.out m]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hN : FPdimCat k C = rank C := (FrobeniusPerron.isPointed_iff_FPdimCat_eq_rank k).1 hC
  have hdm : 0 < d m := hd.pos m hm
  have hsq : (FPdimCat k C / d m) ^ 2 = ((rank C * Fintype.card (SimpleClass M) : ℕ) : ℝ) := by
    rw [div_pow, div_eq_iff (pow_pos hdm 2).ne']
    push_cast
    rw [mul_assoc, hsum, ← hN]
    ring
  refine IsIntegral.of_pow (n := 2) two_pos ?_
  rw [hsq]
  have hint : IsIntegral ℤ (algebraMap ℤ ℝ ((rank C * Fintype.card (SimpleClass M) : ℕ) : ℤ)) :=
    isIntegral_algebraMap
  simpa using hint

end Pointed

end TensorCat
