/-
The induction on the number of crossings for the relative spanning.
-/
import Canon.Lemmas.Skein.RelFibred.Span.Defs

/-!
# Induction on the number of crossings

Let every good parametrisation of a relative framed link over a surface with a crossing of its
shadows be, in the relative skein module, the combination `A [L₀] + A⁻¹ [L₁]` of two good
parametrisations whose crossings are crossings of the given one other than the chosen one.
Then the class of every good parametrisation is a combination of classes of good
parametrisations without crossings.

## Main results

* `Skein.RelFibred.IsGenericParam.mk_mem_simpleSpan_of_forall`: the induction.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.RelFibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [T2Space W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation I W} {p : W → F} {s : F → W} {k : ℕ}
  {ξ : Fin k → ℝ → W} {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
  {R : Type*} [CommRing R] {A : Rˣ}

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- **Induction on the number of crossings.**  If every good parametrisation with a crossing
is the combination `A [L₀] + A⁻¹ [L₁]` of two good parametrisations whose crossings are among
its other crossings, then the class of every good parametrisation lies in the span of the
classes of the good parametrisations without crossings. -/
theorem IsGenericParam.mk_mem_simpleSpan_of_forall
    (hstep : ∀ (δ : ℝ) (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W),
      IsGenericParam o p s ξ χ δ b a → ∀ y ∈ shadowCrossings p (relCoreSet b a),
      ∃ (δ' : ℝ) (n₀ m₀ : ℕ) (b₀ : Fin n₀ → ℝ × ℝ → W) (a₀ : Fin m₀ → ℝ × ℝ → W)
        (n₁ m₁ : ℕ) (b₁ : Fin n₁ → ℝ × ℝ → W) (a₁ : Fin m₁ → ℝ × ℝ → W),
        IsGenericParam o p s ξ χ δ' b₀ a₀ ∧ IsGenericParam o p s ξ χ δ' b₁ a₁ ∧
        shadowCrossings p (relCoreSet b₀ a₀) ⊆ shadowCrossings p (relCoreSet b a) \ {y} ∧
        shadowCrossings p (relCoreSet b₁ a₁) ⊆ shadowCrossings p (relCoreSet b a) \ {y} ∧
        Directed.RelSkeinModule.mk o univ ξ R A (bandSet b ∪ arcSet a) =
          (A : R) • Directed.RelSkeinModule.mk o univ ξ R A (bandSet b₀ ∪ arcSet a₀) +
            ((A⁻¹ : Rˣ) : R) • Directed.RelSkeinModule.mk o univ ξ R A (bandSet b₁ ∪ arcSet a₁))
    {δ : ℝ} {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (h : IsGenericParam o p s ξ χ δ b a) :
    Directed.RelSkeinModule.mk o univ ξ R A (bandSet b ∪ arcSet a) ∈ simpleSpan o p s ξ χ R A := by
  suffices H : ∀ (N : ℕ) (δ : ℝ) (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W),
      IsGenericParam o p s ξ χ δ b a → (shadowCrossings p (relCoreSet b a)).ncard = N →
      Directed.RelSkeinModule.mk o univ ξ R A (bandSet b ∪ arcSet a) ∈ simpleSpan o p s ξ χ R A from
    H _ δ n m b a h rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro δ n m b a h hN
    rcases (shadowCrossings p (relCoreSet b a)).eq_empty_or_nonempty with h0 | ⟨y, hy⟩
    · exact Submodule.subset_span ⟨δ, n, m, b, a, h, h0, rfl⟩
    · obtain ⟨δ', n₀, m₀, b₀, a₀, n₁, m₁, b₁, a₁, h₀, h₁, hs₀, hs₁, hrel⟩ :=
        hstep δ n m b a h y hy
      have hlt : ∀ {S : Set F}, S ⊆ shadowCrossings p (relCoreSet b a) \ {y} →
          S.ncard < N := by
        intro S hS
        rw [← hN]
        refine ncard_lt_ncard ?_ h.finite
        exact ⟨hS.trans sdiff_subset, fun hsub => (hS (hsub hy)).2 rfl⟩
      rw [hrel]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (ih _ (hlt hs₀) δ' n₀ m₀ b₀ a₀ h₀ rfl))
        (Submodule.smul_mem _ _ (ih _ (hlt hs₁) δ' n₁ m₁ b₁ a₁ h₁ rfl))

end Skein.RelFibred
