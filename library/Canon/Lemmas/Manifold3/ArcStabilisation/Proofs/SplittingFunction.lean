/-
A smooth function of a smooth Heegaard splitting.
-/
import Canon.Bridge.Proofs.Heegaard.Stabilise
import Canon.Lemmas.Manifold.CommonDirection

/-!
# The function of a smooth Heegaard splitting

The two pieces of a smooth Heegaard splitting of a closed oriented three-manifold are the two sides
of a smooth function with regular zeros.

## Main results

* `Manifold3.exists_splittingFunction`: the function.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

open Canon

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M] [CompactSpace M] {g : ℕ} {H₁ H₂ : Set M}

/-- **A smooth Heegaard splitting has a function.** -/
theorem exists_splittingFunction (o : Manifold.Orientation (𝓡 3) M)
    (h : IsSmoothHeegaardSplitting g H₁ H₂) :
    ∃ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x, f x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) ∧
      (∀ x, f x ≤ 0 ↔ x ∈ H₁) ∧ ∀ x, 0 ≤ f x ↔ x ∈ H₂ := by
  obtain ⟨P, ⟨Φ⟩⟩ := Bridge.exists_closedOrientedManifold_diffeomorph o
  have : ConnectedSpace P.carrier :=
    Φ.toHomeomorph.symm.surjective.connectedSpace Φ.toHomeomorph.symm.continuous
  obtain ⟨N, -, hcl, hcompl⟩ := Bridge.exists_node_of_isSmoothHeegaardSplitting (h.image Φ.symm)
  obtain ⟨f, -, ⟨X, u, hsplit, hlow⟩, -⟩ := N.middle.exists_isMorseFunction_isSplittingSet
  have hu := hsplit.cut.contMDiff
  have hu0 : ∀ x, u x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x ≠ 0 := fun x hx h0 =>
    (hsplit.cut.pos x hx).ne' (congrArg (fun L => L (X x)) h0)
  have hmem : ∀ {A : Set M} {x : M}, Φ.symm x ∈ Φ.symm '' A ↔ x ∈ A := fun {A x} =>
    Φ.symm.injective.mem_set_image
  refine ⟨u ∘ Φ.symm, hu.comp Φ.symm.contMDiff, fun x hx h0 => ?_, fun x => ?_, fun x => ?_⟩
  · obtain ⟨y, rfl⟩ : ∃ y, Φ y = x := ⟨Φ.symm x, Φ.apply_symm_apply x⟩
    obtain ⟨v, hv⟩ := Manifold.mfderiv_ne_zero_iff.1 (hu0 y (by simpa using hx))
    have h1 : ∀ k : P.carrier → ℝ, (u ∘ Φ.symm) ∘ Φ = k → Manifold.rate (𝓡 3) k y v = 0 := by
      rintro _ rfl
      rw [Manifold.rate, mfderiv_comp y ((hu.comp Φ.symm.contMDiff).mdifferentiableAt (by simp))
        (Φ.mdifferentiable (by simp) y), h0]
      rfl
    exact hv (h1 u (funext fun z => congrArg u (Φ.symm_apply_apply z)))
  · rw [← hmem, ← hcl, ← hlow, comp_apply]
    refine ⟨fun hx => ?_, fun hx => closure_lt_subset_le hu.continuous continuous_const hx⟩
    by_contra hcx
    have h1 : ∀ᶠ y in 𝓝 (Φ.symm x), -u y ≤ 0 ↔ (-1 : ℝ) ≤ 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcx] with y hy
      have h2 : ¬u y < 0 := fun h => hy (subset_closure h)
      exact iff_of_true (neg_nonpos.2 (not_lt.1 h2)) (by norm_num)
    have h2 : u (Φ.symm x) = 0 := le_antisymm hx (by simpa using h1.self_of_nhds)
    have hd := hu.mdifferentiableAt (x := Φ.symm x) (by simp)
    have h3 := Manifold.eq_zero_of_sign_eq (f := -u) hd.neg
      (continuousAt_const (y := (-1 : ℝ))) (by simp [h2]) (fun h => hu0 _ h2 ?_) h1
    · norm_num at h3
    · let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u (Φ.symm x)
      exact (neg_eq_zero (a := A)).1 (mfderiv_neg.symm.trans h)
  · rw [← hmem, ← hcompl, ← hlow, mem_compl_iff, mem_ofPred_eq, not_lt, comp_apply]

end Manifold3
