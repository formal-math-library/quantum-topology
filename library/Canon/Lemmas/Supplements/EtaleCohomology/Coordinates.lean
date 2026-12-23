import Canon.Lemmas.Supplements.EtaleCohomology.LaurentClasses

/-!
# Finite cohomology of products with lines and punctured lines

Let `D` be an algebra over an algebraically closed field with finite cohomology of `N`-th roots of
unity. Then the cohomology of the products of `D` with finitely many lines and punctured lines is
finite.

## Main results

* `EtaleCohomology.exists_coordinates`: finiteness for these products, which are described by their
  universal property.
-/

universe u v w

open CategoryTheory MonoidalCategory LaurentPolynomial Polynomial TensorProduct
open Algebra.TensorProduct (includeLeft includeRight productMap productMap_left productMap_right
  productMap_left_apply productMap_right_apply)
open StatementNotions StatementNotions.EtaleCohomology StatementNotions.EtaleCohomology.FunctorComplex

namespace Supplements.EtaleCohomology

variable {k : Type u} [Field k] [IsAlgClosed k] {J : UnitsResolution.{u, v} k} {N : ℕ}
  (hN : (N : k) ≠ 0)

include hN

theorem HasFiniteClasses.tensor_polynomial {E : CommAlgCat.{u} k}
    (h : HasFiniteClasses (J.torsionComplex N) E) :
    HasFiniteClasses (J.torsionComplex N) (E ⊗ .of k k[X]) :=
  (IsEquiv.hasFiniteClasses_iff (f := CommAlgCat.ofHom includeLeft)
    (FlasqueComplex.isTorsionEquiv_iff.1 (J.isTorsionEquiv_includeLeft_polynomial hN E))).1 h

variable (J) in
/-- A coordinate that is arbitrary or invertible. -/
theorem exists_coordinate (p : Prop) :
    ∃ (K : CommAlgCat.{u} k) (t : K), (∀ E, HasFiniteClasses (J.torsionComplex N) E →
      HasFiniteClasses (J.torsionComplex N) (E ⊗ K)) ∧ (p → IsUnit t) ∧
      ∀ (B : CommAlgCat.{u} k) (b : B), (p → IsUnit b) → ∃! f : K →ₐ[k] B, f t = b := by
  by_cases hp : p
  · refine ⟨.of k k[T;T⁻¹], T 1, fun _ h ↦ h.tensor_laurent hN, fun _ ↦ isUnit_T 1, fun B b h ↦ ?_⟩
    obtain ⟨b, rfl⟩ := h hp
    exact ⟨laurentHom b, laurentHom_T b, fun f hf ↦
      laurentPolynomial_algHom_ext (hf.trans (laurentHom_T b).symm)⟩
  · exact ⟨.of k k[X], X, fun _ h ↦ h.tensor_polynomial hN, fun h ↦ (hp h).elim, fun B b _ ↦
      ⟨aeval b, aeval_X b, fun f hf ↦ Polynomial.algHom_ext (hf.trans (aeval_X b).symm)⟩⟩

/-- **Finiteness for products with lines and punctured lines**: the coordinates `x s` for `s ∈ S`
are invertible. -/
theorem exists_coordinates {D : CommAlgCat.{u} k} (hD : HasFiniteClasses (J.torsionComplex N) D)
    {σ : Type w} (S : Set σ) (t : Finset σ) :
    ∃ (E : CommAlgCat.{u} k) (i : D →ₐ[k] E) (x : σ → E), HasFiniteClasses (J.torsionComplex N) E ∧
      (∀ s ∈ t, s ∈ S → IsUnit (x s)) ∧ ∀ (B : CommAlgCat.{u} k) (f : D →ₐ[k] B) (y : σ → B),
        (∀ s ∈ t, s ∈ S → IsUnit (y s)) →
          ∃! g : E →ₐ[k] B, g.comp i = f ∧ ∀ s ∈ t, g (x s) = y s := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨D, .id k D, 0, hD, by simp, fun B f y _ ↦ ⟨f, by simp, by simp⟩⟩
  | insert a t ha ih =>
    obtain ⟨E, i, x, hE, hx, h⟩ := ih
    obtain ⟨K, c, hK, hc, h'⟩ := exists_coordinate J hN (a ∈ S)
    have hta {s} (hs : s ∈ t) : s ≠ a := fun h ↦ ha (h ▸ hs)
    refine ⟨E ⊗ K, includeLeft.comp i, Function.update (fun s ↦ x s ⊗ₜ 1) a (1 ⊗ₜ c), hK E hE, ?_,
      fun B f y hy ↦ ?_⟩
    · rw [Finset.forall_mem_insert, Function.update_self]
      refine ⟨fun h ↦ (hc h).map (includeRight : K →ₐ[k] E ⊗[k] K), fun s hs h ↦ ?_⟩
      rw [Function.update_of_ne (hta hs)]
      exact (hx s hs h).map (includeLeft : E →ₐ[k] E ⊗[k] K)
    · rw [Finset.forall_mem_insert] at hy
      obtain ⟨g, ⟨rfl, hg⟩, hg'⟩ := h B f y hy.2
      obtain ⟨e, he, he'⟩ := h' B (y a) hy.1
      refine ⟨productMap g e, ⟨?_, ?_⟩, fun u ⟨hu, hu'⟩ ↦ ?_⟩
      · rw [← AlgHom.comp_assoc, productMap_left]
      · rw [Finset.forall_mem_insert, Function.update_self]
        refine ⟨(productMap_right_apply g e c).trans he, fun s hs ↦ ?_⟩
        rw [Function.update_of_ne (hta hs)]
        exact (productMap_left_apply g e (x s)).trans (hg s hs)
      · rw [Finset.forall_mem_insert, Function.update_self] at hu'
        refine Algebra.TensorProduct.ext (.trans ?_ (productMap_left g e).symm)
          (.trans (he' _ hu'.1) (productMap_right g e).symm)
        refine hg' _ ⟨hu, fun s hs ↦ ?_⟩
        have := hu'.2 s hs
        rwa [Function.update_of_ne (hta hs)] at this

end Supplements.EtaleCohomology
