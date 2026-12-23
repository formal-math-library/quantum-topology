/-
The count of the lens of the diagram of the trefoil that holds the first basepoint.
-/
import Canon.Models.FurtherTheory.TrefoilDiagram.Count

/-!
# An odd count for the lens of the first basepoint

With the basepoint moved to the second lens the first one is free.  So for a generic path it too has
an odd number of discs.

## Main results

* `FurtherTheory.TrefoilDiagram.holdsForGenericPath_odd_pointedClass`: the odd count.
-/

noncomputable section

namespace FurtherTheory.TrefoilDiagram

open Complex Metric Set Filter Topology HeegaardFloer HeegaardFloer.ModelDisk
open HeegaardFloer.PlaneModel FloerAnalysis
open scoped Manifold ContDiff Real

/-- The class of the lens that holds the first basepoint. -/
abbrev pointedClass : WhitneyClass (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve))
    (gen 1).1 (gen 0).1 :=
  lensClass abs_one lens_one_I

variable {hz : zPoint ∈ offCurves (range ∘ lowerCurve) (range ∘ upperCurve)}

/-- Off the second basepoint the only non-negative domain of non-positive index is zero. -/
theorem hasNoFlatDomainsBelow_zPoint (f₀ : AngleTorus → ℤ) :
    Cells.HasNoFlatDomainsBelow (diagramAt zPoint hz) f₀ := by
  intro x y ψ g μ hg hw hpos _ hμ hμ0
  obtain ⟨i, hi⟩ := gen_bijective.2 x
  obtain ⟨j, hj⟩ := gen_bijective.2 y
  change gen i = x at hi
  change gen j = y at hj
  subst hi hj
  have hμ' : μ = height i - height j := by
    exact_mod_cast hμ.trans ((diagramAt zPoint hz).maslovIndex_eq_measures (gen i) (gen j)
      ((isMaslovIndex_iff ψ _).2 rfl) hg).symm
  obtain ⟨h1, h2, -⟩ := domain_markedPoints hg
  have h2' : g zPoint = 0 := hw 0
  have h1' := hpos wPoint (mem_offCurves_of_mem_markedPoints (Or.inl rfl))
  have hij : i = j := by
    fin_cases i <;> fin_cases j <;> simp_all [height]
  exact ⟨fun q hq => domain_eq_zero hg hij hq, by rw [hij]⟩

/-- **For a generic path the lens of the first basepoint has an odd number of discs**, for data of
the diagram pointed at the second. -/
theorem holdsForGenericPath_odd_pointedClass (A : AnalyticData (diagramAt zPoint hz)) :
    A.HoldsForGenericPath fun J =>
      (unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) J (torus (range ∘ lowerCurve))
        (torus (range ∘ upperCurve)) (gen 1).1 (gen 0).1 pointedClass).Finite ∧
      Odd (unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) J (torus (range ∘ lowerCurve))
        (torus (range ∘ upperCurve)) (gen 1).1 (gen 0).1 pointedClass).ncard := by
  have hs : |(1 : ℝ)| = 1 := abs_one
  obtain ⟨f₀, hf, hf₁, hf₀⟩ := exists_domain_lens hs lens_one_I
  obtain ⟨C, hp, hball⟩ := exists_lensChart hs
  have harc : ∀ {ξ : ℂ}, ‖ξ‖ = 1 → 0 ≤ ξ.re → ξ ∈ NICE.arc (-(π / 2)) (π / 2) := fun {ξ} h h' => by
    obtain ⟨t, ht, he⟩ := SineBigon.exists_circlePt_of_re_nonneg
      (z := ⟨ξ, mem_closedBall_zero_iff.2 h.le⟩) h h'
    exact ⟨t, ht, congrArg Subtype.val he⟩
  have harc' : ∀ {ξ : ℂ}, ‖ξ‖ = 1 → ξ.re ≤ 0 →
      ξ ∈ NICE.arc (π / 2) (-(π / 2) + 2 * π) := fun {ξ} h h' => by
    obtain ⟨t, ht, he⟩ := SineBigon.exists_circlePt_of_re_nonpos
      (z := ⟨ξ, mem_closedBall_zero_iff.2 h.le⟩) h h'
    exact ⟨t, by rw [show -(π / 2) + 2 * π = 3 * π / 2 by ring]; exact ht,
      congrArg Subtype.val he⟩
  obtain ⟨M, hM⟩ := NICE.exists_bigonModel (Cells.cellPair diagram) hp (x := (gen 1).1)
    (y := (gen 0).1) (gen 1).2 (gen 0).2 hf hf₁ hf₀ (t₀ := -(π / 2)) (t₁ := π / 2)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (R := 0) (by simp)
    (by rw [coe_gen, ← lens_neg_I 1, ← coe_circlePt_neg_pi_div_two]
        simp [SymmetricProductSpace.points_mk]
        rfl)
    (by rw [coe_gen, ← lens_one_I, ← coe_circlePt_pi_div_two]
        simp [SymmetricProductSpace.points_mk]
        rfl)
    (i := 0) (j := 0)
    (fun ζ ⟨t, ht, h⟩ => h ▸ lens_mem_lower hs (norm_circlePt t)
      (by rw [re_circlePt]; exact cos_nonneg_of_mem ht) 0)
    (fun ζ ⟨t, ht, h⟩ => h ▸ lens_mem_upper hs (norm_circlePt t)
      (by rw [re_circlePt]
          exact cos_nonpos_of_mem (show t ∈ Icc (π / 2) (3 * π / 2) from
            ⟨ht.1, by linarith [ht.2]⟩)) 0)
    (fun ζ _ => eventually_nhdsWithin_of_forall fun ξ hξ h => by
      obtain ⟨h1, h2⟩ := re_nonneg_of_lens_mem_lower hs (k := 0) (mem_closedBall_zero_iff.1 hξ) h
      exact harc h1 h2)
    (fun ζ _ => eventually_nhdsWithin_of_forall fun ξ hξ h => by
      obtain ⟨h1, h2⟩ := re_nonpos_of_lens_mem_upper hs (k := 0) (mem_closedBall_zero_iff.1 hξ) h
      exact harc' h1 h2)
  have := subsingleton_whitneyClass 1 0
  exact FloerCount.holdsForGenericPath_odd_of_bigonModel A (x := gen 1) (y := gen 0) hf
    (fun ψ _ => Subsingleton.elim ψ _) (fun q hq => by
      obtain ⟨h1, h2, h3⟩ := domain_markedPoints hf
      rcases exists_eq_markedPoint hf hq with h | h | h <;> rw [h] <;> simp [h1, h2, h3])
    (fun _ => by
      show f₀ zPoint = 0
      simpa using (domain_markedPoints hf).2.1)
    ((isMaslovIndex_iff _ _).2 rfl) (hasNoFlatDomainsBelow_zPoint f₀) M
    (fun q hq h => hf₁ q hq ((hM ▸ hball) ▸ h))
    (fun q hq h => hf₀ q hq ((hM ▸ hp.image_closedBall) ▸ h))

end FurtherTheory.TrefoilDiagram
