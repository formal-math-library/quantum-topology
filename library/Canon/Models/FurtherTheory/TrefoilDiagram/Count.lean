/-
The count of the free lens of the diagram of the trefoil.
-/
import Canon.Lemmas.FloerAnalysis.Grid.NearDiagonalData
import Canon.Lemmas.FloerAnalysis.IND.DiagramIndexFormula
import Canon.Lemmas.HeegaardFloer.AngleTorusMetric
import Canon.Models.FurtherTheory.FloerCount.OrbitCount
import Canon.Models.FurtherTheory.TrefoilDiagram.Domains
import Canon.Models.FurtherTheory.TrefoilDiagram.Index
import Canon.Models.FurtherTheory.TrefoilDiagram.LensChart

/-!
# An odd count for the lens off the first basepoint

The negative lens holds the second basepoint and not the first.  No domain below it has
non-positive index but the zero one, so for a generic path it has an odd number of discs.

## Main results

* `FurtherTheory.TrefoilDiagram.exists_analyticData`: data with the three marked points.
* `FurtherTheory.TrefoilDiagram.holdsForGenericPath_odd_lensClass`: the odd count.
-/

noncomputable section

namespace FurtherTheory.TrefoilDiagram

open Complex Metric Set Filter Topology HeegaardFloer HeegaardFloer.ModelDisk
open HeegaardFloer.PlaneModel FloerAnalysis
open scoped Manifold ContDiff Real

/-- **Data for nearly symmetric structures** with the three marked points. -/
theorem exists_analyticData : ∃ A : AnalyticData diagram, A.marked = markedPoints := by
  have hclosed := fun k => diagram.isClosed_circles k
  have hB : markedPoints.Finite := by simp [markedPoints]
  obtain ⟨V, hJ, hV⟩ := exists_isNearlySymmetric_disjoint_closure
    (a := range ∘ lowerCurve) (b := range ∘ upperCurve)
    (fun k => (hclosed k).1) (fun k => (hclosed k).2)
    (fun i j h => absurd (Subsingleton.elim i j) h) (fun i j h => absurd (Subsingleton.elim i j) h)
    hB (disjoint_iUnion_right.2 fun k => disjoint_union_right.2
      ⟨disjoint_left.2 fun q hq => (markedPoints_notMem hq k).1,
        disjoint_left.2 fun q hq => (markedPoints_notMem hq k).2⟩)
    AngleTorus.flatMetric AngleTorus.flatMetric_mul_I
  exact ⟨{ marked := markedPoints
           nearDiagonal := V
           metric := AngleTorus.flatMetric
           isData := hJ.elim fun _ h => h.1
           meetsEveryRegion := meetsEveryRegion
           w_mem := fun _ => Or.inl rfl
           disjoint_closure := hV }, rfl⟩

variable {i j : Fin 3}
  {φ : WhitneyClass (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve)) (gen i).1 (gen j).1}
  {f : AngleTorus → ℤ}

/-- The class of the lens that holds the second basepoint. -/
abbrev freeClass : WhitneyClass (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve))
    (gen 1).1 (gen 2).1 :=
  lensClass (s := -1) (by norm_num) lens_neg_one_I

/-- No domain of non-positive index is non-negative and avoids the first basepoint but the zero
one. -/
theorem hasNoFlatDomainsBelow {b : AngleTorus}
    (hb : b ∈ connectedComponentIn (offCurves (range ∘ lowerCurve) (range ∘ upperCurve)) wPoint)
    (f₀ : AngleTorus → ℤ) :
    Cells.HasNoFlatDomainsBelow (diagramAt b (connectedComponentIn_subset _ _ hb)) f₀ := by
  intro x y ψ g μ hg hw hpos _ hμ hμ0
  obtain ⟨i, hi⟩ := gen_bijective.2 x
  obtain ⟨j, hj⟩ := gen_bijective.2 y
  change gen i = x at hi
  change gen j = y at hj
  subst hi hj
  have hidx : IsMaslovIndex (range ∘ lowerCurve) (range ∘ upperCurve) ψ (height i - height j) :=
    (isMaslovIndex_iff ψ _).2 rfl
  have hμ' : μ = height i - height j := by
    exact_mod_cast hμ.trans ((diagramAt b _).maslovIndex_eq_measures (gen i) (gen j) hidx hg).symm
  obtain ⟨h1, h2, -⟩ := domain_markedPoints hg
  have h1' : g wPoint = 0 := (hg.eq_of_mem_connectedComponentIn
    (fun k => (diagram.isClosed_circles k).1) (fun k => (diagram.isClosed_circles k).2)
    (mem_offCurves_of_mem_markedPoints (Or.inl rfl)) hb).symm.trans (hw 0)
  have h2' := hpos zPoint (mem_offCurves_of_mem_markedPoints (Or.inr (Or.inl rfl)))
  have hij : i = j := by
    fin_cases i <;> fin_cases j <;> simp_all [height]
  exact ⟨fun q hq => domain_eq_zero hg hij hq, by rw [hij]⟩

/-- A bigon model from the middle to the last crossing on the free lens. -/
theorem exists_bigonModel {f₀ : AngleTorus → ℤ}
    (hf : IsDomain (range ∘ lowerCurve) (range ∘ upperCurve) freeClass f₀)
    (hf₁ : ∀ q ∈ offCurves (range ∘ lowerCurve) (range ∘ upperCurve),
      q ∈ lens (-1) '' ball 0 1 → f₀ q = 1)
    (hf₀ : ∀ q ∈ offCurves (range ∘ lowerCurve) (range ∘ upperCurve),
      q ∉ lens (-1) '' closedBall 0 1 → f₀ q = 0) :
    ∃ M : NICE.BigonModel ((Cells.cellPair diagram).circles false)
        ((Cells.cellPair diagram).circles true) (gen 1).1 (gen 2).1,
      M.chart.param '' ball 0 1 = lens (-1) '' ball 0 1 ∧
        M.chart.param '' closedBall 0 1 = lens (-1) '' closedBall 0 1 := by
  have hs : |(-1 : ℝ)| = 1 := by norm_num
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
    (y := (gen 2).1) (gen 1).2 (gen 2).2 hf hf₁ hf₀ (t₀ := -(π / 2)) (t₁ := π / 2)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (R := 0) (by simp)
    (by rw [coe_gen, ← lens_neg_I (-1), ← coe_circlePt_neg_pi_div_two]
        simp [SymmetricProductSpace.points_mk]
        rfl)
    (by rw [coe_gen, ← lens_neg_one_I, ← coe_circlePt_pi_div_two]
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
  exact ⟨M, hM ▸ hball, hM ▸ hp.image_closedBall⟩

/-- **For a generic path the free lens has an odd number of discs.** -/
theorem holdsForGenericPath_odd_lensClass {b : AngleTorus}
    (hb : b ∈ connectedComponentIn (offCurves (range ∘ lowerCurve) (range ∘ upperCurve)) wPoint)
    (A : AnalyticData (diagramAt b (connectedComponentIn_subset _ _ hb))) :
    A.HoldsForGenericPath fun J =>
      (unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) J (torus (range ∘ lowerCurve))
        (torus (range ∘ upperCurve)) (gen 1).1 (gen 2).1 freeClass).Finite ∧
      Odd (unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) J (torus (range ∘ lowerCurve))
        (torus (range ∘ upperCurve)) (gen 1).1 (gen 2).1 freeClass).ncard := by
  obtain ⟨f₀, hf, hf₁, hf₀⟩ := exists_domain_lens (s := -1) (by norm_num) lens_neg_one_I
  obtain ⟨M, hball, hclosed⟩ := exists_bigonModel hf hf₁ hf₀
  have := subsingleton_whitneyClass 1 2
  refine FloerCount.holdsForGenericPath_odd_of_bigonModel A (x := gen 1) (y := gen 2) hf
    (fun ψ _ => Subsingleton.elim ψ _) (fun q hq => ?_) (fun _ => ?_)
    ((isMaslovIndex_iff _ _).2 rfl) (hasNoFlatDomainsBelow hb f₀) M
    (fun q hq h => hf₁ q hq (hball ▸ h)) (fun q hq h => hf₀ q hq (hclosed ▸ h))
  · obtain ⟨h1, h2, h3⟩ := domain_markedPoints hf
    rcases exists_eq_markedPoint hf hq with h | h | h <;> rw [h] <;> simp [h1, h2, h3]
  · show f₀ b = 0
    rw [hf.eq_of_mem_connectedComponentIn (fun k => (diagram.isClosed_circles k).1)
      (fun k => (diagram.isClosed_circles k).2)
      (mem_offCurves_of_mem_markedPoints (Or.inl rfl)) hb]
    simpa using (domain_markedPoints hf).1

end FurtherTheory.TrefoilDiagram
