/-
The sutured Floer groups of the crossed diagram of the shell.
-/
import Canon.Lemmas.FurtherNotions.SuturedPaths.Groups
import Canon.Lemmas.FurtherNotions.SuturedPaths.SignedDiscs
import Canon.Models.FloerTheory.SuturedShellSigns.RoundedHomology

/-!
# The groups of the crossed diagram at generic paths

The crossed diagram of the shell has two generators and two bigons from one to the other.  At the
rounded path each bigon has one disc, with a sign in every system of orientations, so this path is
regular on the cappings and has the groups of the generic paths.  One system of orientations gives
`ℤ ⊕ ℤ` and another `ℤ/2`, so for the latter the differential is not zero.

## Main results

* `FurtherNotions.ShellGroups.isHatRegular_of_rounded`: the rounded path is regular.
* `FurtherNotions.ShellGroups.exists_groups_twist`: the groups of a system and its twist.
* `FurtherNotions.ShellGroups.exists_groups`: the two groups.
-/

open scoped Manifold ContDiff
open Set Metric HeegaardFloer Sutured Sutured.Shell FloerAnalysis
open FloerTheory.SuturedShellCount FloerTheory.SuturedShellSigns
open FarFloer.Based FurtherNotions.SuturedPaths

noncomputable section

namespace FurtherNotions.ShellGroups

attribute [local instance] finrank_real_complex_fact'
attribute [local instance 50] FirstPower.chartedSpace
attribute [local instance] FirstPower.isManifold

variable {Φ : Equator ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Equator}
  (hdet : ∀ w : Equator, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ w : ℂ →L[ℝ] ℂ).det)
  (hcos : ∀ w : Equator, cosArg (Φ w : ℂ) = cosArg (w : ℂ))
  (hround : ∀ (w : Equator) (a : ℝ), a = 1 ∨ a = -1 →
    (logRadius (w : ℂ) = a * cosArg (w : ℂ) ↔ Complex.normSq ((Φ w : ℂ) - a) = 2))
  (hfix : ∀ w : Equator, 5 ≤ logRadius (w : ℂ) ^ 2 → Φ w = w)
  {T : SurfaceFloerData (range ∘ crossed.lower) (range ∘ crossed.upper)} {J : T.Path}
  (hJ : J.1 = PointPath.pullPath Φ)

include hdet hcos hround hfix hJ

/-- **The rounded path is regular** on every capping. -/
theorem isHatRegular_of_rounded {K : Set crossed.Surface} (C : crossed.Capping K)
    (hs : 0 < crossed.size) (hK : IsCompact K)
    (hV : ∀ x : crossed.SymProduct, (∃ a ∈ SymmetricProductSpace.points x, a ∉ K) →
      x ∈ T.nearDiagonal)
    (hout : ∀ p ∉ K, p ∉ Manifold3.circleSet crossed.lower ∪ Manifold3.circleSet crossed.upper →
      p ∈ crossed.outerRegions) (or : T.Orientations) :
    (cappedDiagram C hs).IsHatRegular 4 (C.pushPath J.1) := by
  obtain ⟨o', r, -, hw⟩ := exists_weightedSystem C hs hK hV hout or
  obtain ⟨A, hAp, -, -⟩ := exists_cappedData C hK hV hs
  obtain ⟨w, hlt⟩ := exists_weight_lt_of_disc A (hAp J)
    (isAdmissible_cappedDiagram C hs isAdmissible_crossed)
  have hcounted : ∀ φ : WhitneyClass (torus (range ∘ crossed.lower)) (torus (range ∘ crossed.upper))
      (startGenerator : crossed.SymProduct) finishGenerator,
      (∀ p ∈ crossed.outerRegions, ∀ n, HasClassMultiplicity SymmetricProductSpace.mk
        (range ∘ crossed.lower) (range ∘ crossed.upper) p φ n ↔ n = 0) →
      crossed.IsCounted startGenerator finishGenerator φ := fun φ h0 => by
    refine ⟨fun μ => (hasClassMaslovIndex_iff (by simp) (by simp) φ μ).trans ?_, h0⟩
    simp only [Real.sin_neg, Real.sin_pi_div_two]
    constructor
    · intro h
      exact_mod_cast (show (μ : ℝ) = 1 by linarith)
    · rintro rfl
      norm_num
  have hdown : w (C.generatorEquiv finishGenerator) < w (C.generatorEquiv startGenerator) := by
    have hO : {v | IsTranslate (RoundedDisks.bigonImage Φ false) v} ∈ bigonOrbits J startGenerator
        finishGenerator (centre false) 1 := by
      rw [show (1 : ℤ) = if false then 0 else 1 from rfl,
        RoundedHomology.bigonOrbits_eq hdet hcos hround hfix hJ false]
      rfl
    obtain ⟨φ, hc, -, hO⟩ := hO
    obtain ⟨φ', ⟨-, -, hfree⟩, v, hv, -⟩ := (C.bijOn_image_pushDisk hK hV hout J startGenerator
      finishGenerator).mapsTo ⟨φ, ⟨(hc.1 1).2 rfl, hc⟩, hO⟩
    refine hlt _ _ φ' hfree v hv ⟨⟨Complex.I, by simp⟩, fun h => startGenerator_ne ?_⟩
    exact C.generatorEquiv.injective (Subtype.ext (h.symm.trans (hv.2.1.2.1 _ rfl)))
  intro x y φ' hfree v hv hne
  obtain ⟨x, rfl⟩ := C.generatorEquiv.surjective x
  obtain ⟨y, rfl⟩ := C.generatorEquiv.surjective y
  obtain ⟨ψ, u, hu, rfl, h0⟩ := exists_disc_of_capped C hK hV J hfree hv
  have hxy := hlt _ _ φ' hfree _ hv hne
  obtain ⟨rfl, rfl⟩ : x = startGenerator ∧ y = finishGenerator := by
    rcases generator_eq_or x with rfl | rfl <;> rcases generator_eq_or y with rfl | rfl
    · exact absurd hxy (lt_irrefl _)
    · exact ⟨rfl, rfl⟩
    · exact absurd (hxy.trans hdown) (lt_irrefl _)
    · exact absurd hxy (lt_irrefl _)
  have hc := hcounted ψ h0
  have he := hw J _ _ ψ hc u hu φ' hv
  refine isRegularDisc_of_diskSign_ne_zero A (hAp J) FloerAnalysis.Orientation.two_lt_four
    FloerAnalysis.Orientation.four_ne_top o' (φ := φ') fun h => ?_
  rw [h, mul_zero] at he
  rcases RoundedHomology.diskSign_eq_one_or hdet hcos hround hfix hJ or ψ hc _ ⟨u, hu, rfl⟩
    with h | h <;> rw [h] at he <;> norm_num at he

omit hdet hcos hround hfix hJ

/-- **The groups of a system and its twist.**  All systems of orientations of the crossed diagram
have at generic paths the homology of one path.  There one of a system and its twist by the
multiplicity in a bigon has the group `ℤ ⊕ ℤ` and the other `ℤ/2`. -/
theorem exists_groups_twist :
    ∃ (T : SurfaceFloerData (range ∘ crossed.lower) (range ∘ crossed.upper)) (J : T.Path),
      (∀ or : T.Orientations, T.HoldsForGenericPath (HasHomologyOf or J)) ∧
      ∀ [PreconnectedSpace crossed.Surface] [T2Space crossed.SymProduct] (o₀ : T.Orientations),
        let o₁ : T.Orientations := FloerTheory.PointTwist.twist crossed.isCurveFamily_lower
          crossed.isCurveFamily_upper crossed.crosses (p := centre false) (q := outerPoint)
          (shape_mem_offCurves false (by simp))
          (mem_offCurves_of_ne abs_cosArg_outerPoint_lt.ne') o₀
        (Nonempty (T.homology J o₀ univ ≃+ ℤ × ℤ) ∧ Nonempty (T.homology J o₁ univ ≃+ ZMod 2)) ∨
          (Nonempty (T.homology J o₁ univ ≃+ ℤ × ℤ) ∧
            Nonempty (T.homology J o₀ univ ≃+ ZMod 2)) := by
  obtain ⟨Φ, T, J, hJ, hdet, hcos, hround, hfix⟩ := RoundedData.exists_roundedPath
  have hone : ∀ k : ℤ, k = 0 ∨ k = 1 →
      (bigonOrbits J startGenerator finishGenerator (centre false) k).ncard = 1 := by
    rintro k (rfl | rfl)
    · exact ncard_eq_one.2 ⟨_, RoundedHomology.bigonOrbits_eq hdet hcos hround hfix hJ true⟩
    · exact ncard_eq_one.2 ⟨_, RoundedHomology.bigonOrbits_eq hdet hcos hround hfix hJ false⟩
  obtain ⟨K, hK, hV, hout⟩ := crossed.exists_compact_inner T
  obtain ⟨C⟩ := crossed.exists_capping hK
  have hs : 0 < crossed.size := Nat.one_pos
  refine ⟨T, J, fun or => holdsForGenericPath_homology_equiv isAdmissible_crossed hs C hK hV hout or
    (isHatRegular_of_rounded hdet hcos hround hfix hJ C hs hK hV hout or), fun o₀ => ?_⟩
  exact nonempty_homology_twist startGenerator_ne generator_eq_or _ _
    (RoundedHomology.hasTwoBigonClasses J) hone o₀
    (RoundedHomology.diskSign_eq_one_or hdet hcos hround hfix hJ o₀)

/-- **The two groups at generic paths**: two systems of orientations of the crossed diagram, whose
generators have one `Spin^c` structure, have the homology of a path at which it is `ℤ ⊕ ℤ` for the
first and `ℤ/2` for the second. -/
theorem exists_groups :
    ∃ (T : SurfaceFloerData (range ∘ crossed.lower) (range ∘ crossed.upper)) (J : T.Path)
      (or or' : T.Orientations), T.HoldsForGenericPath (HasHomologyOf or J) ∧
        T.HoldsForGenericPath (HasHomologyOf or' J) ∧
        Nonempty (T.homology J or univ ≃+ ℤ × ℤ) ∧ Nonempty (T.homology J or' univ ≃+ ZMod 2) := by
  obtain ⟨T, J, key, h⟩ := exists_groups_twist
  obtain ⟨o₀⟩ := T.nonempty_orientations
  have : PreconnectedSpace crossed.Surface := Subtype.preconnectedSpace
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (0 : ℂ)).isPreconnected
  have : T2Space crossed.SymProduct := inferInstanceAs (T2Space (SymmetricProductSpace Equator 1))
  rcases h o₀ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> exact ⟨T, J, _, _, key _, key _, h, h'⟩

end FurtherNotions.ShellGroups
