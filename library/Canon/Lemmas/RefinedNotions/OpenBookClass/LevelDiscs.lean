/-
Lemmas only: discs of circles off the longitude of a frame.
-/
import Canon.Lemmas.FloerAnalysis.SURG.DiscLabel
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.LevelFamily

/-!
# Discs of level circles

Let a disc of the lower circles of a frame with an angle and of level circles lead from one
generator to another.  The number of points at negative angles changes by the jump of its domain
across the circle of the meridian.

## Main results

* `RefinedNotions.OpenBookClass.hasJump_lowerCount_sub`: the jump.
-/

open Set FloerAnalysis FloerAnalysis.Surgery HeegaardFloer Manifold3 FurtherProofs.ContactClass
open scoped Real

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {F : WindingFrame S d} {i₀ : Fin d} {A : C(S, Circle)} {k : ℝ → ℝ} {V : Fin d → Circle → S}
  {τ σ : Fin d → Circle}

/-- **The jump across the circle of the meridian** of the domain of a disc from a generator over `τ`
to one over `σ` is the loss of points at negative angles. -/
theorem hasJump_lowerCount_sub (h : IsFrameAngle F i₀ A)
    (hE : ∀ p, A p = Circle.exp F.s₀ → p ∈ range F.long) (hV : IsLevelFamily F A k V)
    (hτ : IsCrossingTuple (range ∘ F.lower) V τ) (hσ : IsCrossingTuple (range ∘ F.lower) V σ)
    {ψ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ V))
      (SymmetricProductSpace.mk fun j => V j (τ j)) (SymmetricProductSpace.mk fun j => V j (σ j))}
    {g : S → ℤ} (hg : IsDomain (range ∘ F.lower) (range ∘ V) ψ g) :
    HasJump g (V F.μ) F.s₀ (lowerCount F A V τ - lowerCount F A V σ) := by
  obtain ⟨φ, c, hφ, hL⟩ := h.exists_levelLifts hE
  obtain ⟨H, hH1, hH2, hH3⟩ := hL hV
  obtain ⟨hτμ, hτs⟩ := hV.sum_eq_sub_lowerCount hφ hτ
  obtain ⟨hσμ, hσs⟩ := hV.sum_eq_sub_lowerCount hφ hσ
  obtain ⟨-, -, s, t, -, -, -, -, -, hj⟩ :=
    exists_boundary_jumps F.isCurveFamily_lower hV.isCurveFamily hg
  have hoff : ∀ j, F.coreDegree j ≠ 0 → ∀ i, V j (Circle.exp F.s₀) ∉ range (F.lower i) :=
    fun j hj i hi => by
      obtain rfl : j = F.μ := by_contra fun hne => hj (if_neg hne)
      exact F.notMem_lower hV.height_lt (mem_iUnion.2 ⟨i, hV.self_exp ▸ hi⟩)
  have key := disc_label_identity F.isCurveFamily_lower hV.isCurveFamily hg F.map (Ha := fun _ => 0)
    (fun j => isCircleLift_zero (F.map_lower j)) hH1 (na := 0) (fun _ _ => by simp) hH2 0
    (fun _ => F.s₀) 0 (fun j => crossCount F.s₀ (s j) (t j)) (fun _ h => absurd rfl h) hoff
    (fun _ h => absurd rfl h) fun j hj' => hj j _ (hoff j hj')
  have hzero : ∀ z, pointSum F.lower (fun k => cutLift 0 ((0 : Fin d → ℤ) k)
      ((0 : Fin d → ℝ) k)) z = 0 := fun z => by
    simp only [pointSum, cutLift]
    split <;> simp
  rw [hzero, hzero, hH3 τ hτμ, hH3 σ hσμ, hτs, hσs] at key
  simp only [WindingFrame.coreDegree, Pi.zero_apply, zero_mul, ite_mul, one_mul, Int.cast_zero,
    zero_add, sub_self, Int.cast_ite, Finset.sum_ite_eq', Finset.mem_univ, if_true] at key
  have h1 : crossCount F.s₀ (s F.μ) (t F.μ) = lowerCount F A V τ - lowerCount F A V σ := by
    have h2 : ((crossCount F.s₀ (s F.μ) (t F.μ) : ℤ) : ℝ) =
        (lowerCount F A V τ - lowerCount F A V σ : ℤ) := by
      refine mul_right_cancel₀ Real.two_pi_pos.ne' ?_
      push_cast at key ⊢
      linarith
    exact_mod_cast h2
  exact h1 ▸ hj F.μ _ (hoff F.μ (by simp [WindingFrame.coreDegree]))

end RefinedNotions.OpenBookClass

end
