/-
The signed counts of discs between the crossings of the diagram of the trefoil.
-/
import Canon.HeegaardFloer.IntegralHomology
import Canon.Lemmas.FloerAnalysis.Orientation.Coherent
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Nonempty
import Canon.Models.FurtherNotions.KnotFloer.LensSigns

/-!
# Signed counts between the crossings of the two waves

The two waves on the torus cross three times, and the only discs of index one are the lenses from
the middle crossing to the outer ones.  For the complex structure each counts `1` or `-1`, and a
change of the orientations at the generators gives every pair of signs.

## Main results

* `FurtherNotions.KnotFloer.exists_signedCount_waves`: the signed counts.
* `FurtherNotions.KnotFloer.isCounted_waves_iff`: the classes of index one off a marked point.
* `FurtherNotions.KnotFloer.signedCount_changeAtGenerators`: the change of orientations.
-/

noncomputable section

namespace FurtherNotions.KnotFloer

open Set HeegaardFloer FloerAnalysis FurtherTheory FurtherTheory.TrefoilDiagram
open scoped Manifold ContDiff

section Change

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Tα Tβ : Set X} (o : CoherentOrientation 𝒥 Tα Tβ) (f : ↥(Tα ∩ Tβ) → ℤˣ)
  (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)

/-- Changing the orientations at the generators multiplies the sign of a disc by the signs at its
two ends. -/
theorem diskSign_changeAtGenerators {x y : ↥(Tα ∩ Tβ)} (φ : WhitneyClass Tα Tβ (x : X) y)
    (O : Set C(Metric.closedBall (0 : ℂ) 1, X)) :
    (Orientation.changeAtGenerators o f).diskSign J φ O = (f x * f y : ℤˣ) * o.diskSign J φ O := by
  have h : ∀ ε : ℤ, (Orientation.changeAtGenerators o f).HasDiskSign J φ O ((f x * f y : ℤˣ) * ε) ↔
      o.HasDiskSign J φ O ε := fun ε => by
    refine and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun u => and_congr Iff.rfl
      (exists_congr fun r => exists_congr fun b => and_congr Iff.rfl (and_congr Iff.rfl
        (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
          (and_congr Iff.rfl ?_)))))))))
    change ((f x * f y : ℤˣ) : ℤ) * o.sign φ J r b = (f x * f y : ℤˣ) * ε ↔ _
    exact mul_right_inj' (Units.ne_zero _)
  have h₁ := h 1
  have h₂ := h (-1)
  have hu : ¬ (o.HasDiskSign J φ O 1 ∧ o.HasDiskSign J φ O (-1)) := fun h =>
    absurd (Orientation.hasDiskSign_unique o h.1 h.2) (by norm_num)
  rcases Int.units_eq_one_or (f x * f y) with e | e <;>
    simp only [e, Units.val_one, Units.val_neg, one_mul, neg_neg, mul_neg, mul_one] at h₁ h₂ ⊢ <;>
    by_cases p : o.HasDiskSign J φ O 1 <;> by_cases m : o.HasDiskSign J φ O (-1) <;>
    simp_all [CoherentOrientation.diskSign]

/-- Changing the orientations at the generators multiplies the signed counts by the signs at the two
ends. -/
theorem signedCount_changeAtGenerators (x y : ↥(Tα ∩ Tβ))
    (P : WhitneyClass Tα Tβ (x : X) y → Prop) :
    (Orientation.changeAtGenerators o f).signedCount J x y P =
      (f x * f y : ℤˣ) * o.signedCount J x y P := by
  classical
  rw [CoherentOrientation.signedCount, CoherentOrientation.signedCount, mul_finsum]
  refine finsum_congr fun φ => ?_
  split_ifs
  · rw [mul_finsum_mem]
    exact finsum_mem_congr rfl fun O _ => diskSign_changeAtGenerators o f J φ O
  · rw [mul_zero]

end Change

/-- The complex structure of the torus, as a constant path. -/
abbrev wavePath : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1) :=
  complexStructurePath (d := 1) (SymmetricProductSpace AngleTorus 1)

/-- The two waves have coherent systems of orientations. -/
theorem nonempty_orientation_waves (A : AnalyticData diagram) :
    Nonempty (CoherentOrientation {J | A.IsPath J} (torus (range ∘ lowerCurve))
      (torus (range ∘ upperCurve))) := by
  obtain ⟨F, hF⟩ := Orientation.exists_framedTori diagram.isCurveFamily_lower
    diagram.isCurveFamily_upper diagram.crosses diagram.contMDiff_lower diagram.contMDiff_upper
  exact Orientation.nonempty_coherentOrientation hF fun J hJ =>
    (FloerCount.isStraightJoining_const A.toNearlySymmetricData hJ 0).tamed 0

open Classical in
/-- **The signed counts of the waves.**  For the complex structure the class from the middle
crossing to the outer crossing `j` counts `ε j`, in every set of classes of index one that holds
it. -/
theorem exists_signedCount_waves (A : AnalyticData diagram)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1))}
    (h𝒥 : ∀ K, A.IsPath K → K ∈ 𝒥)
    (o : CoherentOrientation 𝒥 (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve))) :
    ∃ ε : Fin 3 → ℤˣ, ∀ (i j : Fin 3) (P : WhitneyClass (torus (range ∘ lowerCurve))
        (torus (range ∘ upperCurve)) (gen i).1 (gen j).1 → Prop),
      (∀ φ, P φ → height i - height j = 1) →
        o.signedCount wavePath (gen i) (gen j) P = if ∃ φ, P φ then (ε j : ℤ) else 0 := by
  have hunit : ∀ n : ℤ, n = 1 ∨ n = -1 → ∃ u : ℤˣ, (u : ℤ) = n := fun n h =>
    (Int.isUnit_iff.2 h).elim fun u hu => ⟨u, hu⟩
  obtain ⟨e₀, h₀⟩ := hunit _ (finsum_diskSign_lensClass A h𝒥 o abs_one lens_one_I (j := 0)
    (by simp [height]))
  obtain ⟨e₂, h₂⟩ := hunit _ (finsum_diskSign_lensClass A h𝒥 o (s := -1) (by norm_num)
    lens_neg_one_I (j := 2) (by simp [height]))
  refine ⟨![e₀, 1, e₂], fun i j P hP => ?_⟩
  have := subsingleton_whitneyClass i j
  by_cases h : ∃ φ, P φ
  · obtain ⟨φ, hφ⟩ := id h
    rw [if_pos h, CoherentOrientation.signedCount, finsum_eq_single _ φ fun ψ hψ =>
      absurd (Subsingleton.elim ψ φ) hψ, if_pos hφ]
    have hij := hP φ hφ
    fin_cases i <;> fin_cases j <;> simp [height] at hij
    · exact (Subsingleton.elim φ (lensClass abs_one lens_one_I)) ▸ h₀.symm
    · exact (Subsingleton.elim φ (lensClass (s := -1) (by norm_num) lens_neg_one_I)) ▸ h₂.symm
  · rw [if_neg h, CoherentOrientation.signedCount, finsum_eq_zero_of_forall_eq_zero fun φ =>
      if_neg fun hφ => h ⟨φ, hφ⟩]

/-- The three marked points are different. -/
theorem markedPoints_ne : wPoint ≠ zPoint ∧ wPoint ≠ outerPoint ∧ zPoint ≠ outerPoint :=
  ⟨fun h => zPoint_notMem_lens (h ▸ image_mono Metric.ball_subset_closedBall wPoint_mem_lens),
    fun h => outerPoint_notMem_lens abs_one
      (h ▸ image_mono Metric.ball_subset_closedBall wPoint_mem_lens),
    fun h => outerPoint_notMem_lens (s := -1) (by norm_num)
      (h ▸ image_mono Metric.ball_subset_closedBall zPoint_mem_lens)⟩

/-- **The counted classes.**  A class of index one between the crossings that avoids the marked
point `q` is one of the two lenses: that to the first crossing unless `q` is the first basepoint, or
that to the last crossing unless `q` is the second. -/
theorem isCounted_waves_iff {q : AngleTorus} (hq : q ∈ markedPoints) {i j : Fin 3}
    (φ : WhitneyClass (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve)) (gen i).1
      (gen j).1) :
    AnalyticDiagram.integralHomology.IsCounted SymmetricProductSpace.mk (range ∘ lowerCurve)
        (range ∘ upperCurve) q φ 0 ↔
      i = 1 ∧ (j = 0 ∧ q ≠ wPoint ∨ j = 2 ∧ q ≠ zPoint) := by
  have hμ : (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ lowerCurve)
      (range ∘ upperCurve) φ μ ↔ μ = 1) ↔ height i - height j = 1 :=
    ⟨fun h => ((isMaslovIndex_iff φ 1).1 ((h 1).2 rfl)).symm, fun h μ => h ▸ isMaslovIndex_iff φ μ⟩
  obtain ⟨hwz, hwo, hzo⟩ := markedPoints_ne
  refine (and_congr hμ Iff.rfl).trans ?_
  rcases hq with rfl | rfl | rfl
  · rw [forall_congr' fun k => iff_congr (multiplicity_wPoint_iff φ k) Iff.rfl]
    fin_cases i <;> fin_cases j <;> simp [height, hwz]
  · rw [forall_congr' fun k => iff_congr (multiplicity_zPoint_iff φ k) Iff.rfl]
    fin_cases i <;> fin_cases j <;> simp [height, hwz.symm]
  · rw [forall_congr' fun k => iff_congr (multiplicity_outerPoint_iff φ k) Iff.rfl]
    fin_cases i <;> fin_cases j <;> simp [height, hwo.symm, hzo.symm]

end FurtherNotions.KnotFloer

end
