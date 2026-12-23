/-
The differentials of the factors are determined by the operator on products of states.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.UnionParts
import Canon.Lemmas.QuantisationTheory.BVBFV.Interpolation
import Canon.Lemmas.FieldTheory.BVBFV.Product
import Canon.FieldTheoryResults.BVBFV.VertexSum

/-!
# The differentials of the two factors are unique

An operator that acts on products of states of two complementary unions of components as the
differential of a tensor product determines the differentials of the two factors.  The image of the
constant one could only be divided in different ways by a functional of degree one that is seen on
both unions, and a functional seen on both unions is constant.

## Main results

* `QuantisationTheory.BVBFV.Union.eq_zero_of_isSeenOn_compl`
* `QuantisationTheory.BVBFV.Union.factor_differentials_unique`
-/

open scoped Manifold ContDiff
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.Union

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {aPart : Set N}

/-- **A functional seen on two complementary unions is constant**: it vanishes on every list with
an entry. -/
theorem eq_zero_of_isSeenOn_compl {R : Type} [CommRing R] [Algebra ℝ R]
    (s : TopologicalSpace.Clopens N) {F : List (boundarySpace n N ι aPart).Point → R}
    (hF : F ∈ formalFunctionals (boundarySpace n N ι aPart) R) (hs : IsSeenOn F (s : Set N))
    (hs' : IsSeenOn F (s : Set N)ᶜ) {l : List (boundarySpace n N ι aPart).Point} (hl : l ≠ []) :
    F l = 0 := by
  obtain ⟨x, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  obtain ⟨⟨_, _, r⟩ | c, α⟩ := x
  · exact r.elim
  · refine (hs.congr_entry hF [] l c (β := formPart s _ _ α)
      fun y hy => (formPart_apply_of_mem s _ _ α hy).symm).trans ?_
    exact hs' [] l c.1 c.2.1 c.2.2 _ fun y hy => formPart_apply_of_notMem s _ _ α hy

variable [T2Space N] [CompactSpace N] {oN : Manifold.Orientation (𝓡 n) N}

/-- **The differentials of the two factors are unique.**  If an operator sends each product `f g`
of homogeneous states of two complementary unions to `(T₁ f) g + (-1)^|f| f (T₂ g)`, where `T₁` and
`T₂` raise the degree of the constant one by one, then it determines `T₁` and `T₂` on homogeneous
states. -/
theorem factor_differentials_unique {s : Set N} (hs : IsClopen s)
    {T : (List (boundarySpace n N ι aPart).Point → StateRing) →
      List (boundarySpace n N ι aPart).Point → StateRing}
    {T₁ T₁' : supportedStates ι Empty aPart Empty.elim oN s →
      supportedStates ι Empty aPart Empty.elim oN s}
    {T₂ T₂' : supportedStates ι Empty aPart Empty.elim oN sᶜ →
      supportedStates ι Empty aPart Empty.elim oN sᶜ}
    (h₁ : ∀ f, HasDegree 0 f.1 → HasDegree 1 (T₁ f).1)
    (h₁' : ∀ f, HasDegree 0 f.1 → HasDegree 1 (T₁' f).1)
    (h : ∀ p q f g, HasDegree p f.1 → HasDegree q g.1 → IsFormalImage T (mul f.1 g.1)
      (mul (T₁ f).1 g.1 + ((p.negOnePow : ℤˣ) : ℤ) • mul f.1 (T₂ g).1))
    (h' : ∀ p q f g, HasDegree p f.1 → HasDegree q g.1 → IsFormalImage T (mul f.1 g.1)
      (mul (T₁' f).1 g.1 + ((p.negOnePow : ℤˣ) : ℤ) • mul f.1 (T₂' g).1)) :
    (∀ p f, HasDegree p f.1 → T₁ f = T₁' f) ∧ ∀ q g, HasDegree q g.1 → T₂ g = T₂' g := by
  have he : ∀ p q f g, HasDegree p f.1 → HasDegree q g.1 →
      mul (T₁ f).1 g.1 + ((p.negOnePow : ℤˣ) : ℤ) • mul f.1 (T₂ g).1 =
        mul (T₁' f).1 g.1 + ((p.negOnePow : ℤˣ) : ℤ) • mul f.1 (T₂' g).1 :=
    fun p q f g hf hg => funext fun l => HahnSeries.ext (funext fun e =>
      (h p q f g hf hg l e).2.trans (h' p q f g hf hg l e).2.symm)
  have ho : ∀ u : Set N, (one : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ) ∈
      supportedStates ι Empty aPart Empty.elim oN u := fun u =>
    ⟨one_mem_stateSpace, fun pre post inA I q α _ => by simp [one]⟩
  have ho₀ : HasDegree 0 (one : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ) :=
    fun l hl => if_neg fun e => hl (by
      simp [List.length_eq_zero_iff.1 e, GradedSpace.listDegree])
  -- the images of one agree
  have h1 := he 0 0 ⟨one, ho s⟩ ⟨one, ho sᶜ⟩ ho₀ ho₀
  simp only [Int.negOnePow_zero, Units.val_one, one_smul, mul_one', one_mul'] at h1
  set D := (T₁ ⟨one, ho s⟩ - T₁' ⟨one, ho s⟩ : supportedStates ι Empty aPart Empty.elim oN s)
    with hD
  have hD' : D.1 = ((T₂' ⟨one, ho sᶜ⟩ - T₂ ⟨one, ho sᶜ⟩ :
      supportedStates ι Empty aPart Empty.elim oN sᶜ)).1 := by
    rw [hD, Submodule.coe_sub, Submodule.coe_sub, sub_eq_sub_iff_add_eq_add, h1, add_comm]
  have hD₀ : D.1 = 0 := by
    funext l
    rcases eq_or_ne l [] with rfl | hl
    · have e₁ := h₁ ⟨one, ho s⟩ ho₀ [] (by simp [GradedSpace.listDegree])
      have e₂ := h₁' ⟨one, ho s⟩ ho₀ [] (by simp [GradedSpace.listDegree])
      rw [hD, Submodule.coe_sub, Pi.sub_apply, e₁, e₂, sub_zero, Pi.zero_apply]
    · refine eq_zero_of_isSeenOn_compl ⟨s, hs⟩ D.2.1.1 D.2.2 ?_ hl
      rw [hD']
      exact (T₂' ⟨one, ho sᶜ⟩ - T₂ ⟨one, ho sᶜ⟩ :
        supportedStates ι Empty aPart Empty.elim oN sᶜ).2.2
  have e₁ : (T₁ ⟨one, ho s⟩).1 = (T₁' ⟨one, ho s⟩).1 := by
    rwa [hD, Submodule.coe_sub, sub_eq_zero] at hD₀
  have e₂ : (T₂ ⟨one, ho sᶜ⟩).1 = (T₂' ⟨one, ho sᶜ⟩).1 := by
    rwa [hD', Submodule.coe_sub, sub_eq_zero, eq_comm] at hD₀
  refine ⟨fun p f hf => Subtype.ext ?_, fun q g hg => Subtype.ext ?_⟩
  · have h2 := he p 0 f ⟨one, ho sᶜ⟩ hf ho₀
    simp only [mul_one', e₂] at h2
    exact add_right_cancel h2
  · have h2 := he 0 q ⟨one, ho s⟩ g ho₀ hg
    simp only [Int.negOnePow_zero, Units.val_one, one_smul, one_mul', e₁] at h2
    exact add_left_cancel h2

end QuantisationTheory.BVBFV.Union
