/-
Lemmas only: the integral homology of the crossed diagram at the rounded path.
-/
import Canon.Lemmas.FloerTheory.SuturedShellSigns.TwoClasses
import Canon.Models.FloerTheory.SuturedShellSigns.RoundedDisks
import Canon.Lemmas.Sutured.Orientations.Nonempty

/-!
# The integral homology at one explicit path

At the rounded path each bigon of the crossed diagram has one orbit of disks, no other counted
class has disks, and every system of orientations gives both orbits a sign `1` or `-1`.  So two
systems give the groups `ℤ ⊕ ℤ` and `ℤ/2`, and for the second the differential is not zero.

## Main results

* `FloerTheory.SuturedShellSigns.RoundedHomology.bigonOrbits_eq`: one orbit in each bigon.
* `FloerTheory.SuturedShellSigns.RoundedHomology.exists_homology_crossed`: the two groups.
* `FloerTheory.SuturedShellSigns.RoundedHomology.exists_signedCount_ne_zero`: the differential.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer Sutured Sutured.Shell
open FloerTheory.SuturedShellCount
open FloerTheory.SuturedShellSigns.RoundedRegions (closedBigon)
open FloerTheory.SuturedShellSigns.RoundedDisks (bigonImage)

noncomputable section

namespace FloerTheory.SuturedShellSigns.RoundedHomology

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

omit hdet hcos hround hfix hJ in
/-- The counted classes with disks go from `-i` to `i` with the multiplicities `0`, `1` at the
centre about `1` and `0` far out. -/
theorem hasTwoBigonClasses (J : T.Path) :
    HasTwoBigonClasses J startGenerator finishGenerator (centre false) outerPoint := by
  intro a b φ hc hne
  obtain ⟨f, hf⟩ := FloerAnalysis.exists_isDomain φ
  obtain ⟨hab, s, h₁, h₀, -⟩ := exists_domain_eq_indicator J hc hne hf
  refine ⟨hab, fun g hg => ?_⟩
  have hoff : outerPoint ∈ FloerAnalysis.offCurves lowerSet upperSet :=
    mem_offCurves_of_ne abs_cosArg_outerPoint_lt.ne'
  refine ⟨?_, (hc.2 outerPoint (mem_outerRegions_iff.2 abs_cosArg_outerPoint_lt) _).1
    ((hg _ hoff _).2 rfl)⟩
  rw [hg.eqOn hf (shape_mem_offCurves false (by simp))]
  cases s
  · exact Or.inr h₁
  · exact Or.inl h₀

include hdet hcos hround hfix hJ

/-- The disks of a counted class with multiplicity zero at the centre of the other bigon. -/
theorem isTranslate_of_counted {s : Bool}
    {φ : WhitneyClass (torus (range ∘ crossed.lower)) (torus (range ∘ crossed.upper))
      (startGenerator : crossed.SymProduct) finishGenerator}
    (hc : crossed.IsCounted startGenerator finishGenerator φ)
    {u : C(closedBall (0 : ℂ) 1, crossed.SymProduct)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin crossed.size → ℂ) J.1 (torus (range ∘ crossed.lower))
      (torus (range ∘ crossed.upper)) (startGenerator : crossed.SymProduct)
      (finishGenerator : crossed.SymProduct) φ)
    {f : crossed.Surface → ℤ}
    (hf : FloerAnalysis.IsDomain (range ∘ crossed.lower) (range ∘ crossed.upper) φ f)
    (hs : f (centre !s) = 0) : IsTranslate (bigonImage Φ s) u := by
  rw [hJ] at hu
  exact RoundedDisks.isTranslate_bigonImage hdet hcos hround hfix s hu hf
    (fun q hq => (hc.2 q (mem_outerRegions_iff.2 hq) _).1
      ((hf q (mem_offCurves_of_ne hq.ne') _).2 rfl)) hs

/-- **One orbit in each bigon.** -/
theorem bigonOrbits_eq (s : Bool) :
    bigonOrbits J startGenerator finishGenerator (centre false) (if s then 0 else 1) =
      {{v | IsTranslate (bigonImage Φ s) v}} := by
  ext O
  constructor
  · rintro ⟨φ, hc, ⟨f, hf, hfp⟩, hO⟩
    obtain ⟨-, t, h₁, h₀, -⟩ := exists_domain_eq_indicator J hc ⟨O, hO⟩ hf
    obtain rfl : t = s := by
      cases s <;> cases t <;> simp_all
    obtain ⟨u, hu, rfl⟩ := hO
    have h := isTranslate_of_counted hdet hcos hround hfix hJ hc hu hf h₀
    ext v
    exact ⟨fun hv => h.trans hv, fun hv => h.symm.trans hv⟩
  · rintro rfl
    obtain ⟨φ, hφ⟩ := RoundedDisks.bigonImage_mem hcos hround hfix s
    obtain ⟨-, hW, hcl, -⟩ := id hφ
    have houtside : ∀ p : Equator, p ∈ FloerAnalysis.offCurves lowerSet upperSet →
        p ∉ closedBigon s → ∀ n : ℤ,
        HasClassMultiplicity SymmetricProductSpace.mk lowerSet upperSet p φ n ↔ n = 0 := by
      intro p hp hps n
      have h₀ : HasClassMultiplicity SymmetricProductSpace.mk lowerSet upperSet p φ 0 :=
        ⟨bigonImage Φ s, hW, hcl,
          RoundedDisks.hasMultiplicity_bigonImage_zero hround hfix s hps⟩
      exact ⟨fun h => DiagramClasses.hasClassMultiplicity_unique
        (fun k hk => hp (Or.inl (mem_iUnion.2 ⟨k, hk⟩)))
        (fun k hk => hp (Or.inr (mem_iUnion.2 ⟨k, hk⟩))) h h₀, fun h => h ▸ h₀⟩
    have hc : crossed.IsCounted startGenerator finishGenerator φ := by
      refine ⟨fun μ => ?_, fun (p : Equator) hp n => ?_⟩
      · refine (hasClassMaslovIndex_iff (by simp) (by simp) φ μ).trans ?_
        simp only [Real.sin_neg, Real.sin_pi_div_two]
        constructor
        · intro h
          exact_mod_cast (show (μ : ℝ) = 1 by linarith)
        · rintro rfl
          norm_num
      · have hlt := mem_outerRegions_iff.1 hp
        refine houtside p (mem_offCurves_of_ne hlt.ne') (fun h => ?_) n
        refine absurd (le_trans (show |logRadius (p : ℂ)| ≤
          bigonSign s * cosArg (p : ℂ) from h) (le_abs_self _)) ?_
        rw [abs_mul, not_le]
        cases s <;> simpa [bigonSign] using hlt
    have hO : {v | IsTranslate (bigonImage Φ s) v} ∈
        unparametrizedModuli 𝓘(ℝ, Fin crossed.size → ℂ) J.1 (torus (range ∘ crossed.lower))
          (torus (range ∘ crossed.upper)) (startGenerator : crossed.SymProduct)
          (finishGenerator : crossed.SymProduct) φ := by
      rw [hJ]
      exact ⟨_, hφ, rfl⟩
    obtain ⟨f, hf⟩ := FloerAnalysis.exists_isDomain φ
    refine ⟨φ, hc, ⟨f, hf, ?_⟩, hO⟩
    obtain ⟨-, t, h₁, h₀, -⟩ := exists_domain_eq_indicator J hc ⟨_, hO⟩ hf
    have hoff : centre (!s) ∈ FloerAnalysis.offCurves lowerSet upperSet :=
      shape_mem_offCurves (!s) (by simp)
    have hns : f (centre !s) = 0 := by
      refine (houtside _ hoff (fun h => ?_) _).1 ((hf _ hoff _).2 rfl)
      have h' : |logRadius (centre (!s) : ℂ)| ≤ bigonSign s * cosArg (centre (!s) : ℂ) := h
      rw [(RoundedData.logRadius_centre _).1, (RoundedData.logRadius_centre _).2] at h'
      cases s <;> norm_num [bigonSign] at h'
    cases s <;> cases t <;> simp_all

/-- **Every system gives the counted orbits a sign `1` or `-1`.** -/
theorem diskSign_eq_one_or (o : T.Orientations)
    (φ : WhitneyClass (torus (range ∘ crossed.lower)) (torus (range ∘ crossed.upper))
      (startGenerator : crossed.SymProduct) finishGenerator)
    (hc : crossed.IsCounted startGenerator finishGenerator φ)
    (O : Set C(closedBall (0 : ℂ) 1, crossed.SymProduct))
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin crossed.size → ℂ) J.1 (torus (range ∘ crossed.lower))
      (torus (range ∘ crossed.upper)) (startGenerator : crossed.SymProduct)
      (finishGenerator : crossed.SymProduct) φ) :
    o.diskSign J.1 φ O = 1 ∨ o.diskSign J.1 φ O = -1 := by
  obtain ⟨f, hf⟩ := FloerAnalysis.exists_isDomain φ
  obtain ⟨-, s, -, h₀, -⟩ := exists_domain_eq_indicator J hc ⟨O, hO⟩ hf
  obtain ⟨u, hu, rfl⟩ := id hO
  have h := isTranslate_of_counted hdet hcos hround hfix hJ hc hu hf h₀
  have hmem : PointPath.pullPath Φ ∈ T.paths := hJ ▸ J.2
  rw [hJ] at hO ⊢
  exact RoundedDisks.diskSign_bigonImage hcos hround hfix s hmem o (x := startGenerator)
    (y := finishGenerator) rfl rfl hO h.symm

omit hdet hcos hround hfix hJ

/-- **The two groups at one explicit path**: data, a path that does not vary with `s` and two
systems of orientations of the crossed diagram give `ℤ ⊕ ℤ` and `ℤ/2`. -/
theorem exists_homology_crossed :
    ∃ (T : SurfaceFloerData (range ∘ crossed.lower) (range ∘ crossed.upper)) (J : T.Path)
      (or or' : T.Orientations), J.1 0 = J.1 1 ∧ Nonempty (T.homology J or univ ≃+ ℤ × ℤ) ∧
      Nonempty (T.homology J or' univ ≃+ ZMod 2) := by
  obtain ⟨Φ, T, J, hJ, hdet, hcos, hround, hfix⟩ := RoundedData.exists_roundedPath
  obtain ⟨o₀⟩ := T.nonempty_orientations
  have : PreconnectedSpace crossed.Surface := Subtype.preconnectedSpace
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (0 : ℂ)).isPreconnected
  have : T2Space crossed.SymProduct := inferInstanceAs (T2Space (SymmetricProductSpace Equator 1))
  have hone : ∀ k : ℤ, k = 0 ∨ k = 1 →
      (bigonOrbits J startGenerator finishGenerator (centre false) k).ncard = 1 := by
    rintro k (rfl | rfl)
    · exact ncard_eq_one.2 ⟨_, bigonOrbits_eq hdet hcos hround hfix hJ true⟩
    · exact ncard_eq_one.2 ⟨_, bigonOrbits_eq hdet hcos hround hfix hJ false⟩
  rcases nonempty_homology_twist startGenerator_ne generator_eq_or
    (shape_mem_offCurves false (by simp)) (mem_offCurves_of_ne abs_cosArg_outerPoint_lt.ne')
    (hasTwoBigonClasses J) hone o₀
    (diskSign_eq_one_or hdet hcos hround hfix hJ o₀) with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
  exact ⟨T, J, _, _, by rw [hJ]; rfl, h, h'⟩

/-- **The differential is not always zero.** -/
theorem exists_signedCount_ne_zero :
    ∃ (T : SurfaceFloerData (range ∘ crossed.lower) (range ∘ crossed.upper)) (J : T.Path)
      (or : T.Orientations), or.signedCount J.1 startGenerator finishGenerator
        (crossed.IsCounted startGenerator finishGenerator) ≠ 0 := by
  obtain ⟨T, J, -, or, -, -, ⟨e⟩⟩ := exists_homology_crossed
  refine ⟨T, J, or, fun hzero => ?_⟩
  obtain ⟨a⟩ := TwoPoints.nonempty_homology_equiv_prod (o := or) (J := J.1)
    (P := crossed.IsCounted) startGenerator_ne generator_eq_or
    (fun a b hab => signedCount_eq_zero or (hasTwoBigonClasses J) a b hab) hzero
  exact not_finite_iff_infinite.2 inferInstance
    (Finite.of_equiv (ZMod 2) (e.symm.trans a).toEquiv : Finite (ℤ × ℤ))

end FloerTheory.SuturedShellSigns.RoundedHomology
