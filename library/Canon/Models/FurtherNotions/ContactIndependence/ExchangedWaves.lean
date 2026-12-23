/-
The two waves of the trefoil with the families exchanged, as a diagram of the three-sphere.
-/
import Canon.HeegaardFloer.IntegralHomology
import Canon.Lemmas.FloerTheory.GenusOneExample.Transverse
import Canon.Lemmas.FloerAnalysis.Fix.PolynomialHomologyMap
import Canon.Lemmas.FloerAnalysis.ISO.DualDiagram
import Canon.Lemmas.HeegaardFloer.Conjugation.GenericPaths
import Canon.Lemmas.Supplements.ContactIndependence.ThreeStepChains
import Canon.Models.FurtherNotions.KnotFloer.WaveCounts
import Canon.Published2.RegularPath

/-!
# Three crossings on the torus

The two waves on the torus of two angles cross three times.  With the families exchanged a lens
leads from each outer crossing to the middle one, and that of the first crossing holds the
basepoint.  For the complex structure the two lenses are the only discs that are not constant, they
are regular, and each counts `1` or `-1`.  So over the pairs `[x, i]` with `i ≤ 0` the last crossing
`c` goes to `± [b, i]`, the first crossing `a` to `± [b, i - 1]`, and the middle crossing `b` is a
cycle.

## Main results

* `Supplements.ThreeCrossings.isRegular_wavePath`: the path at the complex structure is regular.
* `Supplements.ThreeCrossings.isTorsionGenerator`: the crossings are torsion.
* `Supplements.ThreeCrossings.areInOneSpinClass`: they are in one `Spin^c` structure.
* `Supplements.ThreeCrossings.isTorsionDegree_iff`: their degrees.
* `Supplements.ThreeCrossings.exists_isThreeStep`: the differential, for every system of
  orientations.
-/

noncomputable section

namespace Supplements.ThreeCrossings

open Complex Metric Set Filter HeegaardFloer HeegaardFloer.ModelDisk
open HeegaardFloer.PlaneModel FloerAnalysis FurtherTheory FurtherTheory.TrefoilDiagram
open AnalyticDiagram.integralHomology (count IsCounted)
open FurtherNotions.KnotFloer (wavePath)
open scoped Manifold ContDiff Real ENNReal

/-- The two waves with the families exchanged. -/
abbrev exchanged : PointedDiagram := Duality.dual diagram

/-- The three crossings. -/
def corner (i : Fin 3) : exchanged.Generator := (Duality.dualGenerator diagram).symm (gen i)

/-- They are all the generators. -/
theorem corner_bijective : Function.Bijective corner :=
  (Duality.dualGenerator diagram).symm.bijective.comp gen_bijective

/-! ### The classes of discs -/

/-- The classes of discs from one crossing to another. -/
abbrev Class (i j : Fin 3) : Type :=
  WhitneyClass (torus (range ∘ upperCurve)) (torus (range ∘ lowerCurve)) (corner i).1 (corner j).1

/-- The half turn of the disc exchanges the families and the ends. -/
abbrev turn (i j : Fin 3) : WhitneyClass (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve))
    (gen j).1 (gen i).1 ≃ Class i j := Duality.classEquiv

/-- There is at most one class between two crossings. -/
theorem subsingleton_class (i j : Fin 3) : Subsingleton (Class i j) :=
  have := subsingleton_whitneyClass j i
  (turn i j).symm.subsingleton

/-- There is a class between any two crossings. -/
theorem nonempty_class (i j : Fin 3) : Nonempty (Class i j) := by
  obtain ⟨φ⟩ := exists_class_from_middle j
  obtain ⟨ψ⟩ := exists_class_from_middle i
  obtain ⟨φ', -⟩ := exists_inverse_class diagram.isCurveFamily_lower diagram.isCurveFamily_upper
    diagram.crosses (gen 1).2 (gen j).2 φ
  exact ⟨turn i j (juxtapose φ' ψ)⟩

variable {i j : Fin 3}

/-- The index of a class. -/
theorem isMaslovIndex_iff (φ : Class i j) (μ : ℤ) :
    IsMaslovIndex (range ∘ upperCurve) (range ∘ lowerCurve) φ μ ↔ μ = height j - height i := by
  obtain ⟨ψ, rfl⟩ := (turn i j).surjective φ
  exact (Duality.hasClassMaslovIndex_classEquiv_iff
    (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p') diagram.isCurveFamily_lower
    diagram.isCurveFamily_upper diagram.crosses ψ μ).trans (TrefoilDiagram.isMaslovIndex_iff ψ μ)

/-- The multiplicity of a class at the basepoint. -/
theorem multiplicity_iff (φ : Class i j) (n : ℤ) :
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ upperCurve) (range ∘ lowerCurve)
      wPoint φ n ↔ n = (![1, 0, 0] : Fin 3 → ℤ) i - ![1, 0, 0] j := by
  obtain ⟨ψ, rfl⟩ := (turn i j).surjective φ
  exact (Duality.hasClassMultiplicity_classEquiv_iff ψ n).trans (multiplicity_wPoint_iff ψ n)

/-- The half turn keeps the domains. -/
theorem isDomain_turn_iff (φ : WhitneyClass (torus (range ∘ lowerCurve))
    (torus (range ∘ upperCurve)) (gen j).1 (gen i).1) (f : AngleTorus → ℤ) :
    IsDomain (range ∘ upperCurve) (range ∘ lowerCurve) (turn i j φ) f ↔
      IsDomain (range ∘ lowerCurve) (range ∘ upperCurve) φ f :=
  forall_congr' fun _ => imp_congr (offCurves_swap ▸ Iff.rfl) (forall_congr' fun n =>
    iff_congr (Duality.hasClassMultiplicity_classEquiv_iff φ n) Iff.rfl)

/-- A class with a domain that is not negative is constant or leads to the middle crossing. -/
theorem eq_or_of_isDomain_nonneg {φ : Class i j} {f : AngleTorus → ℤ}
    (hf : IsDomain (range ∘ upperCurve) (range ∘ lowerCurve) φ f)
    (h0 : ∀ q ∈ markedPoints, 0 ≤ f q) : i = j ∨ i ≠ 1 ∧ j = 1 := by
  obtain ⟨ψ, rfl⟩ := (turn i j).surjective φ
  obtain ⟨h1, h2, -⟩ := domain_markedPoints ((isDomain_turn_iff ψ f).1 hf)
  have hw := h0 wPoint (Or.inl rfl)
  have hz := h0 zPoint (Or.inr (Or.inl rfl))
  fin_cases i <;> fin_cases j <;> simp_all

/-- The class from an outer crossing to the middle one is an embedded bigon. -/
theorem exists_bigonModel (hi : i ≠ 1) (φ : Class i 1) :
    ∃ (f : AngleTorus → ℤ) (M : NICE.BigonModel ((Cells.cellPair exchanged).circles false)
      ((Cells.cellPair exchanged).circles true) (corner i).1 (corner 1).1),
      IsDomain (range ∘ upperCurve) (range ∘ lowerCurve) φ f ∧
      (∀ q ∈ (Cells.cellPair exchanged).off, q ∈ M.chart.param '' ball 0 1 → f q = 1) ∧
      ∀ q ∈ (Cells.cellPair exchanged).off, q ∉ M.chart.param '' closedBall 0 1 → f q = 0 := by
  obtain ⟨s, hs, hI⟩ : ∃ s : ℝ, |s| = 1 ∧ lens s I = crossing i := by
    fin_cases i
    exacts [⟨1, abs_one, lens_one_I⟩, absurd rfl hi, ⟨-1, by norm_num, lens_neg_one_I⟩]
  obtain ⟨f, hf, hf₁, hf₀⟩ := exists_domain_lens hs hI
  obtain ⟨C, hp, hball⟩ := exists_lensChart hs
  have := subsingleton_class i 1
  obtain rfl : turn i 1 (lensClass hs hI) = φ := Subsingleton.elim _ _
  have hmem : ∀ {ξ : ℂ}, ‖ξ‖ = 1 → ξ.re ≤ 0 → ξ ∈ NICE.arc (π / 2) (3 * π / 2) :=
    fun {ξ} h h' => by
    obtain ⟨t, ht, he⟩ := SineBigon.exists_circlePt_of_re_nonpos
      (z := ⟨ξ, mem_closedBall_zero_iff.2 h.le⟩) h h'
    exact ⟨t, ht, congrArg Subtype.val he⟩
  have hmem' : ∀ {ξ : ℂ}, ‖ξ‖ = 1 → 0 ≤ ξ.re → ξ ∈ NICE.arc (3 * π / 2) (π / 2 + 2 * π) :=
    fun {ξ} h h' => by
    obtain ⟨t, ht, he⟩ := SineBigon.exists_circlePt_of_re_nonneg
      (z := ⟨ξ, mem_closedBall_zero_iff.2 h.le⟩) h h'
    exact ⟨t + 2 * π, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      (NICE.circlePoint_add_two_pi t).trans (congrArg Subtype.val he)⟩
  have hre : ∀ {ζ : ℂ}, ζ ∈ NICE.arc (π / 2) (3 * π / 2) → ‖ζ‖ = 1 ∧ ζ.re ≤ 0 := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨norm_circlePt t, (re_circlePt t).trans_le (cos_nonpos_of_mem ht)⟩
  have hre' : ∀ {ζ : ℂ}, ζ ∈ NICE.arc (3 * π / 2) (π / 2 + 2 * π) → ‖ζ‖ = 1 ∧ 0 ≤ ζ.re := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨norm_circlePt t, (cos_nonneg_of_mem (t := t - 2 * π)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans_eq
        ((Real.cos_sub_two_pi t).trans (re_circlePt t).symm)⟩
  obtain ⟨M, rfl⟩ := NICE.exists_bigonModel (Cells.cellPair exchanged) hp (x := (corner i).1)
    (y := (corner 1).1) (corner i).2 (corner 1).2 ((isDomain_turn_iff _ _).2 hf)
    (fun q hq => hf₁ q (offCurves_swap ▸ hq)) (fun q hq => hf₀ q (offCurves_swap ▸ hq))
    (t₀ := π / 2) (t₁ := 3 * π / 2) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (R := 0) (by simp)
    (by rw [show (corner i).1 = single (lens s I) from (congrArg single hI).symm,
          ← coe_circlePt_pi_div_two]
        simp [SymmetricProductSpace.points_mk]
        rfl)
    (by rw [show (corner 1).1 = single (lens s (-I)) from (congrArg single (lens_neg_I s)).symm,
          ← coe_circlePt_three_pi_div_two]
        simp [SymmetricProductSpace.points_mk]
        rfl)
    (i := 0) (j := 0)
    (fun ζ h => lens_mem_upper hs (hre h).1 (hre h).2 0)
    (fun ζ h => lens_mem_lower hs (hre' h).1 (hre' h).2 0)
    (fun ζ _ => eventually_nhdsWithin_of_forall fun ξ hξ h => by
      obtain ⟨h1, h2⟩ := re_nonpos_of_lens_mem_upper hs (k := 0) (mem_closedBall_zero_iff.1 hξ) h
      exact hmem h1 h2)
    (fun ζ _ => eventually_nhdsWithin_of_forall fun ξ hξ h => by
      obtain ⟨h1, h2⟩ := re_nonneg_of_lens_mem_lower hs (k := 0) (mem_closedBall_zero_iff.1 hξ) h
      exact hmem' h1 h2)
  exact ⟨f, M, (isDomain_turn_iff _ _).2 hf, fun q hq h => hf₁ q (offCurves_swap ▸ hq) (hball ▸ h),
    fun q hq h => hf₀ q (offCurves_swap ▸ hq) (hp.image_closedBall ▸ h)⟩

/-! ### The complex structure -/

/-- There are data for nearly symmetric structures with the three marked points. -/
theorem exists_analyticData_exchanged : ∃ A : AnalyticData exchanged, A.marked = markedPoints :=
  have ⟨A, hA⟩ := exists_analyticData
  ⟨Duality.dualData A, hA⟩

/-- There are coherent systems of orientations. -/
theorem nonempty_orientation (A : AnalyticData exchanged) :
    Nonempty (CoherentOrientation {J | A.IsPath J} (torus (range ∘ upperCurve))
      (torus (range ∘ lowerCurve))) := by
  obtain ⟨F, hF⟩ := Orientation.exists_framedTori exchanged.isCurveFamily_lower
    exchanged.isCurveFamily_upper exchanged.crosses exchanged.contMDiff_lower
    exchanged.contMDiff_upper
  exact Orientation.nonempty_coherentOrientation hF fun J hJ =>
    (FloerCount.isStraightJoining_const A.toNearlySymmetricData hJ 0).tamed 0

/-- The discs between the crossings are transverse for the complex structure. -/
theorem isTransverse_wavePath (A : AnalyticData exchanged) :
    GenericPaths.IsTransverse SymmetricProductSpace.mk (range ∘ upperCurve) (range ∘ lowerCurve)
      wavePath := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hI : A.IsPath wavePath := A.isPath_complexStructurePath
  refine FloerTheory.GenusOneExample.isTransverse_of_smoothDiscs (FloerCount.hasSmoothDiscs A) hp
    ENNReal.ofNat_ne_top ⟨_, hI⟩ fun x y u hu hne => ?_
  obtain ⟨i, rfl⟩ := corner_bijective.2 x
  obtain ⟨j, rfl⟩ := corner_bijective.2 y
  obtain ⟨hw, hol⟩ := hu
  let φ : Class i j := Quot.mk _ ⟨u, hw⟩
  have hm : u ∈ moduliSpace 𝓘(ℝ, Fin 1 → ℂ) wavePath (torus (range ∘ upperCurve))
      (torus (range ∘ lowerCurve)) (corner i).1 (corner j).1 φ := ⟨hI.1, hw, rfl, hol⟩
  obtain ⟨G, hG⟩ := FloerCount.exists_metric_forall_domain_nonneg_and_energy_le exchanged
  obtain ⟨g, hg, hg0, hc⟩ := (hG A _ hI (corner i) (corner j) φ).1 u hm
  have hoff : ∀ q ∈ markedPoints, 0 ≤ g q := fun q hq =>
    hg0 q (show q ∈ offCurves (range ∘ upperCurve) (range ∘ lowerCurve) from
      offCurves_swap ▸ mem_offCurves_of_mem_markedPoints hq)
  rcases eq_or_of_isDomain_nonneg hg hoff with rfl | ⟨hi, rfl⟩
  · obtain ⟨z, z', h⟩ := hne
    obtain ⟨ψ, hψ⟩ := (turn i i).surjective φ
    have h0 := hc fun q (hq : q ∈ offCurves (range ∘ upperCurve) (range ∘ lowerCurve)) =>
      domain_eq_zero ((isDomain_turn_iff ψ g).1 (hψ ▸ hg)) rfl (offCurves_swap ▸ hq)
    exact absurd ((h0 z).trans (h0 z').symm) h
  · obtain ⟨f, M, hf, hf₁, hf₀⟩ := exists_bigonModel hi φ
    have := subsingleton_class i 1
    exact (FloerCount.exists_eq_singleton_of_bigonModel A hp ENNReal.ofNat_ne_top (x := corner i)
      (y := corner 1) hf (fun _ _ => Subsingleton.elim _ _) M hf₁ hf₀).2 u hm

/-- **The path at the complex structure is regular.** -/
theorem isRegular_wavePath (A : AnalyticData exchanged) :
    Published2.RegularPath.IsRegular (range ∘ upperCurve) (range ∘ lowerCurve) A.marked
      A.nearDiagonal A.metric wavePath :=
  ⟨⟨A.isPath_complexStructurePath, fun _ _ => ⟨A.isData, A.isPath_complexStructurePath⟩⟩,
    GenericPaths.isTransverseStripFamily_const_iff.2 (isTransverse_wavePath A)⟩

/-! ### The degrees -/

/-- The three crossings are torsion. -/
theorem isTorsionGenerator (y : exchanged.Generator) :
    IsTorsionGenerator (range ∘ upperCurve) (range ∘ lowerCurve) wPoint y := fun φ μ n hμ hn => by
  obtain ⟨i, rfl⟩ := corner_bijective.2 y
  rw [(isMaslovIndex_iff φ μ).1 hμ, (multiplicity_iff φ n).1 hn, sub_self, sub_self, mul_zero]

/-- They are in one `Spin^c` structure. -/
theorem areInOneSpinClass (y y' : exchanged.Generator) :
    AreInOneSpinClass (range ∘ upperCurve) (range ∘ lowerCurve) wPoint y y' := by
  obtain ⟨i, rfl⟩ := corner_bijective.2 y
  obtain ⟨j, rfl⟩ := corner_bijective.2 y'
  obtain ⟨φ⟩ := nonempty_class i j
  exact ⟨φ, _, _, (isMaslovIndex_iff φ _).2 rfl, (multiplicity_iff φ _).2 rfl⟩

/-- **The degrees**: the middle crossing lies one above the first and one below the last. -/
theorem isTorsionDegree_iff (M : exchanged.Generator → ℤ) :
    IsTorsionDegree (range ∘ upperCurve) (range ∘ lowerCurve) wPoint M ↔
      M (corner 0) = M (corner 1) - 1 ∧ M (corner 2) = M (corner 1) + 1 := by
  have key : ∀ i j, (∀ (φ : Class i j) (μ n : ℤ),
      IsMaslovIndex (range ∘ upperCurve) (range ∘ lowerCurve) φ μ →
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘ upperCurve) (range ∘ lowerCurve)
          wPoint φ n → M (corner i) - M (corner j) = μ - 2 * n) ↔
      M (corner i) - M (corner j) = height j - height i -
        2 * ((![1, 0, 0] : Fin 3 → ℤ) i - ![1, 0, 0] j) := fun i j => by
    obtain ⟨φ⟩ := nonempty_class i j
    refine ⟨fun h => h φ _ _ ((isMaslovIndex_iff φ _).2 rfl) ((multiplicity_iff φ _).2 rfl),
      fun h φ μ n hμ hn => ?_⟩
    rw [(isMaslovIndex_iff φ μ).1 hμ, (multiplicity_iff φ n).1 hn, h]
  refine ⟨fun h => ?_, fun h y y' _ _ => ?_⟩
  · have h1 := (key 0 1).1 (h _ _ (isTorsionGenerator _) (isTorsionGenerator _))
    have h2 := (key 2 1).1 (h _ _ (isTorsionGenerator _) (isTorsionGenerator _))
    simp [height] at h1 h2
    constructor <;> linarith
  · obtain ⟨i, rfl⟩ := corner_bijective.2 y
    obtain ⟨j, rfl⟩ := corner_bijective.2 y'
    refine (key i j).2 ?_
    fin_cases i <;> fin_cases j <;> simp [height, h.1, h.2]
    all_goals ring

/-! ### The differential -/

/-- The classes of index one lead from an outer crossing to the middle one. -/
theorem isCounted_iff (φ : Class i j) (n : ℤ) :
    IsCounted SymmetricProductSpace.mk (range ∘ upperCurve) (range ∘ lowerCurve) wPoint φ n ↔
      i ≠ 1 ∧ j = 1 ∧ n = (![1, 0, 0] : Fin 3 → ℤ) i := by
  have hμ : (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ upperCurve)
      (range ∘ lowerCurve) φ μ ↔ μ = 1) ↔ height j - height i = 1 :=
    ⟨fun h => ((isMaslovIndex_iff φ 1).1 ((h 1).2 rfl)).symm, fun h μ => h ▸ isMaslovIndex_iff φ μ⟩
  have hm : (∀ k, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ upperCurve)
      (range ∘ lowerCurve) wPoint φ k ↔ k = n) ↔ n = (![1, 0, 0] : Fin 3 → ℤ) i - ![1, 0, 0] j :=
    ⟨fun h => (multiplicity_iff φ n).1 ((h n).2 rfl), fun h k => h ▸ multiplicity_iff φ k⟩
  refine (and_congr hμ hm).trans ?_
  fin_cases i <;> fin_cases j <;> simp [height]

/-- The signed count of the discs from `x` to `y` of multiplicity `n` for the system `o`. -/
abbrev signedCount {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1))}
    (o : CoherentOrientation 𝒥 (torus (range ∘ upperCurve)) (torus (range ∘ lowerCurve)))
    (x y : exchanged.Generator) (n : ℤ) : ℤ :=
  count SymmetricProductSpace.mk (range ∘ upperCurve) (range ∘ lowerCurve) wPoint wavePath x.1 y.1
    (fun φ O => CoherentOrientation.diskSign o (x := x) (y := y) wavePath φ O) n

variable (A : AnalyticData exchanged)
  (o : CoherentOrientation {J | A.IsPath J} (torus (range ∘ upperCurve))
    (torus (range ∘ lowerCurve)))

/-- **The counts**: each outer crossing has one disc to the middle one, with a sign. -/
theorem exists_signedCount_eq : ∃ ε : Fin 3 → ℤˣ, ∀ i j n,
    signedCount o (corner i) (corner j) n =
      if i ≠ 1 ∧ j = 1 ∧ n = (![1, 0, 0] : Fin 3 → ℤ) i then (ε i : ℤ) else 0 := by
  have hex : ∀ i : Fin 3, ∃ ε : ℤˣ, i ≠ 1 → ∀ φ : Class i 1,
      ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) wavePath (torus (range ∘ upperCurve))
        (torus (range ∘ lowerCurve)) (corner i).1 (corner 1).1 φ,
        CoherentOrientation.diskSign o (x := corner i) (y := corner 1) wavePath φ O = ε :=
    fun i => by
    by_cases hi : i = 1
    · exact ⟨1, fun h => absurd hi h⟩
    obtain ⟨φ⟩ := nonempty_class i 1
    have := subsingleton_class i 1
    obtain ⟨f, M, hf, hf₁, hf₀⟩ := exists_bigonModel hi φ
    obtain ⟨u, hu⟩ := Int.isUnit_iff.2 (FloerCount.finsum_diskSign_eq_one_or_of_bigonModel A
      (x := corner i) (y := corner 1) hf (fun _ _ => Subsingleton.elim _ _)
      ((isMaslovIndex_iff φ 1).2 (by fin_cases i <;> simp_all [height])) M hf₁ hf₀
      (fun _ h => h) o)
    exact ⟨u, fun _ ψ => Subsingleton.elim φ ψ ▸ hu.symm⟩
  choose ε hε using hex
  refine ⟨ε, fun i j n => ?_⟩
  unfold signedCount count
  by_cases h : i ≠ 1 ∧ j = 1 ∧ n = (![1, 0, 0] : Fin 3 → ℤ) i
  · obtain ⟨hi, rfl, hn⟩ := id h
    obtain ⟨φ⟩ := nonempty_class i 1
    have := subsingleton_class i 1
    have hn0 : ¬ n < 0 := by fin_cases i <;> simp [hn]
    rw [if_pos h]
    exact (if_neg hn0).trans ((finsum_eq_single _ φ fun ψ hψ =>
      absurd (Subsingleton.elim ψ φ) hψ).trans ((if_pos ((isCounted_iff φ n).2 h)).trans
        (hε i hi φ)))
  · rw [if_neg h]
    split_ifs
    · rfl
    · exact finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun hφ => h ((isCounted_iff φ n).1 hφ)

/-- **The differential** of the levels `i ≤ 0`: up to sign the last crossing goes to the middle one
at its level and the first crossing to the middle one a level below. -/
theorem exists_isThreeStep : ∃ s t : ℤˣ,
    ThreeStepChains.IsThreeStep (levelDifferential (signedCount o) (Iic 0)) (corner 0) (corner 1)
      (corner 2) s t := by
  obtain ⟨ε, hε⟩ := exists_signedCount_eq A o
  have hinj := fun {i j} => corner_bijective.1.ne (a₁ := i) (a₂ := j)
  have hzero : ∀ (i : Fin 3) (y : exchanged.Generator) (n : ℤ),
      ¬ (i ≠ 1 ∧ y = corner 1 ∧ n = (![1, 0, 0] : Fin 3 → ℤ) i) →
        signedCount o (corner i) y n = 0 := by
    intro i y n h
    obtain ⟨j, rfl⟩ := corner_bijective.2 y
    exact (hε i j n).trans (if_neg fun h' => h ⟨h'.1, congrArg corner h'.2.1, h'.2.2⟩)
  refine ⟨ε 2, ε 0, fun x => ?_, hinj (by decide), hinj (by decide), hinj (by decide),
    fun i r => ?_, fun i r => levelDifferential_single_of_forall_eq_zero _ _ i r fun p =>
      hzero 1 p.1 _ fun h => h.1 rfl, fun i r => ?_⟩
  · obtain ⟨i, rfl⟩ := corner_bijective.2 x
    fin_cases i <;> simp
  · refine (levelDifferential_single_of_forall _ _ (corner 1) i (ThreeStepChains.below i) r
      fun p hp => hzero 0 p.1 _ fun h => hp (Prod.ext h.2.1 (Subtype.ext ?_))).trans
      (congrArg (fun n => Finsupp.single _ (r * n)) ((hε 0 1 _).trans
        (if_pos ⟨by decide, rfl, sub_sub_self _ _⟩)))
    have h1 : (i : ℤ) - p.2 = 1 := h.2.2
    rw [ThreeStepChains.coe_below]
    omega
  · exact (levelDifferential_single_of_forall _ _ (corner 1) i i r fun p hp => hzero 2 p.1 _
      fun h => hp (Prod.ext h.2.1 (Subtype.ext
        (sub_eq_zero.1 (h.2.2 : (i : ℤ) - p.2 = 0)).symm))).trans
      (congrArg (fun n => Finsupp.single _ (r * n)) ((hε 2 1 _).trans
        (if_pos ⟨by decide, rfl, sub_self _⟩)))

end Supplements.ThreeCrossings

end
