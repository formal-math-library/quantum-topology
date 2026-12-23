/-
The signed counts of the two lenses of the diagram of the trefoil.
-/
import Canon.Models.FurtherTheory.FloerCount.DiskSigns
import Canon.Models.FurtherTheory.TrefoilDiagram.PointedCount

/-!
# The signs of the lenses

On the diagram of the right-handed trefoil two lenses are the classes of index one.  For the complex
structure each has one disc up to translation, and in every coherent system of orientations it has
the sign `1` or `-1`.

## Main results

* `FurtherNotions.KnotFloer.exists_lensModel`: the bigon model of a lens.
* `FurtherNotions.KnotFloer.finsum_diskSign_lensClass`: its signed count.
-/

noncomputable section

namespace FurtherNotions.KnotFloer

open Complex Metric Set Filter Topology HeegaardFloer HeegaardFloer.ModelDisk
open HeegaardFloer.PlaneModel FloerAnalysis FurtherTheory FurtherTheory.TrefoilDiagram
open scoped Manifold ContDiff Real

/-- The bigon model of a lens, from the middle crossing to its upper corner. -/
theorem exists_lensModel {s : ℝ} (hs : |s| = 1) {j : Fin 3} (hj : lens s I = crossing j)
    {f : AngleTorus → ℤ}
    (hf : IsDomain (range ∘ lowerCurve) (range ∘ upperCurve) (lensClass hs hj) f)
    (hf₁ : ∀ q ∈ offCurves (range ∘ lowerCurve) (range ∘ upperCurve),
      q ∈ lens s '' ball 0 1 → f q = 1)
    (hf₀ : ∀ q ∈ offCurves (range ∘ lowerCurve) (range ∘ upperCurve),
      q ∉ lens s '' closedBall 0 1 → f q = 0) :
    ∃ M : NICE.BigonModel ((Cells.cellPair diagram).circles false)
        ((Cells.cellPair diagram).circles true) (gen 1).1 (gen j).1,
      M.chart.param '' ball 0 1 = lens s '' ball 0 1 ∧
        M.chart.param '' closedBall 0 1 = lens s '' closedBall 0 1 := by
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
    (y := (gen j).1) (gen 1).2 (gen j).2 hf hf₁ hf₀ (t₀ := -(π / 2)) (t₁ := π / 2)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (R := 0) (by simp)
    (by rw [coe_gen, ← lens_neg_I s, ← coe_circlePt_neg_pi_div_two]
        simp [SymmetricProductSpace.points_mk]
        rfl)
    (by rw [coe_gen, ← hj, ← coe_circlePt_pi_div_two]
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

/-- **The sign of a lens.**  For the complex structure the signed count of a lens is `1` or `-1`, in
every coherent system over a set that holds the paths of the data. -/
theorem finsum_diskSign_lensClass (A : AnalyticData diagram)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1))}
    (h𝒥 : ∀ K, A.IsPath K → K ∈ 𝒥)
    (o : CoherentOrientation 𝒥 (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve)))
    {s : ℝ} (hs : |s| = 1) {j : Fin 3} (hj : lens s I = crossing j) (hμ : height 1 - height j = 1) :
    let n := ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ)
        (complexStructurePath (d := 1) (SymmetricProductSpace AngleTorus 1))
        (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve)) (gen 1).1 (gen j).1
        (lensClass hs hj),
      o.diskSign (x := gen 1) (y := gen j)
        (complexStructurePath (d := 1) (SymmetricProductSpace AngleTorus 1)) (lensClass hs hj) O
    n = 1 ∨ n = -1 := by
  obtain ⟨f, hf, hf₁, hf₀⟩ := exists_domain_lens hs hj
  obtain ⟨M, hball, hclosed⟩ := exists_lensModel hs hj hf hf₁ hf₀
  have := subsingleton_whitneyClass 1 j
  exact FloerCount.finsum_diskSign_eq_one_or_of_bigonModel A (x := gen 1) (y := gen j) hf
    (fun ψ _ => Subsingleton.elim ψ _) ((isMaslovIndex_iff _ _).2 hμ.symm) M
    (fun q hq h => hf₁ q hq (hball ▸ h)) (fun q hq h => hf₀ q hq (hclosed ▸ h)) h𝒥 o

end FurtherNotions.KnotFloer
