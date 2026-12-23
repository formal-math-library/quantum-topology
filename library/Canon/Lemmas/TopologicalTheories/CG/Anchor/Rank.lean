/-
Translations and spans in twisted homology.
-/
import Canon.Lemmas.TopologicalTheories.CG.Anchor.Germ

/-!
# Twisted classes from cycles upstairs

For an infinite cyclic covering with a cocycle of degree, the map to twisted chains carries a
translation to a power of `T`, and the class of a combination of cycles is the combination of
their classes.

## Main results

* `FarTopology.CG.Anchor.coverMap_deck`: translations.
* `FarTopology.CG.Anchor.mk_mem_span`: combinations.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Set CassonGordon
  CyclicCovering
open scoped LaurentPolynomial
open Knot.IsTwistedIntersectionMatrix (monomial monomial_add)
open Knot.CassonGordon (twistedBoundary multiplier coverMap pushTwisted_single IsCocycleCover
  twistedBoundary_coverMap mem_span_image_cycles exists_finset_cycles_of_isShiftFG)

noncomputable section

namespace FarTopology.CG.Anchor

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E] [AddAction ℤ E]
  {a : singularCochain X (ZMod 1 × ℤ) 1} {p : E → ↥(univ : Set X)}
  (hp : IsAddQuotientCoveringMap p ℤ) {b : E → ZMod 1 × ℤ}

/-- The map to twisted chains and a translation. -/
theorem coverMap_deck (hbt : ∀ (j : ℤ) (e : E), b (j +ᵥ e) = (0, j) + b e) {n : ℕ} (j : ℤ)
    (z : singularChain E n) :
    coverMap (coverProj hp) b n (singularChainPush n (deck hp j) z) =
      (LaurentPolynomial.T j : ℂ[T;T⁻¹]) • coverMap (coverProj hp) b n z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg, smul_add]
  | single τ k =>
    rw [singularChainPush_single, coverMap, pushTwisted_single, pushTwisted_single,
      smul_comm (LaurentPolynomial.T j : ℂ[T;T⁻¹]) k]
    congr 1
    refine Eq.trans ?_ (Finsupp.smul_single _ _ _).symm
    refine congrArg₂ Finsupp.single (ext_toMap fun t => ?_) ?_
    · simp only [toMap_singularSimplexMap]
      exact coverProj_vadd hp j _
    · rw [toMap_singularSimplexMap, ContinuousMap.comp_apply,
        show ∀ y : E, deck hp j y = j +ᵥ y from fun _ => rfl, hbt, monomial_add, smul_eq_mul]
      congr 1
      simp [monomial]

/-- The class of a combination of cycles is the combination of their classes. -/
theorem mk_mem_span {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] {Z B : Submodule R V}
    {A : Set V} (hA : ∀ x ∈ A, x ∈ Z) {c : V} (h : c ∈ Submodule.span R A) :
    ∀ hc : c ∈ Z, (Submodule.Subquotient.mk hc : Submodule.Subquotient Z B) ∈
      Submodule.span R (range fun x : A => Submodule.Subquotient.mk (hA x x.2)) := by
  induction h using Submodule.span_induction with
  | mem x hx => exact fun _ => Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
  | zero =>
    intro hc
    rw [show (Submodule.Subquotient.mk hc : Submodule.Subquotient Z B) = 0 from
      (Submodule.Subquotient.mk_eq_zero_iff hc).2 B.zero_mem]
    exact zero_mem _
  | add x y hx hy ihx ihy =>
    intro _
    have hxZ : x ∈ Z := Submodule.span_le.2 hA hx
    have hyZ : y ∈ Z := Submodule.span_le.2 hA hy
    rw [Submodule.Subquotient.mk_add hxZ hyZ]
    exact add_mem (ihx hxZ) (ihy hyZ)
  | smul r x hx ih =>
    intro _
    have hxZ : x ∈ Z := Submodule.span_le.2 hA hx
    rw [Submodule.Subquotient.mk_smul r hxZ]
    exact Submodule.smul_mem _ r (ih hxZ)

end FarTopology.CG.Anchor
