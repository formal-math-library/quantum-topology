/-
Lemmas only: the disks of the crossed diagram of the shell at a rounded path, class by class.
-/
import Canon.Lemmas.FurtherNotions.SuturedCoefficients.SelfCount
import Canon.Models.FloerTheory.SuturedShellSigns.RoundedHomology

/-!
# The disks of the crossed diagram, class by class

At the rounded path the disk in each bigon of the crossed diagram has the class of that bigon, is
the only disk of this class up to translation, and no other counted class has a disk.

## Main results

* `FurtherNotions.SuturedCoefficients.bigonImage_mem_bigonClass`: the class of the disk.
* `FurtherNotions.SuturedCoefficients.unparametrizedModuli_bigonClass`: the disks of the class.
* `FurtherNotions.SuturedCoefficients.eq_bigonClass_of_isCounted`: there are no other classes.
* `FurtherNotions.SuturedCoefficients.exists_path_crossed`: data and a path with these disks.
* `FurtherNotions.SuturedCoefficients.signedCount_index_zero`: no signed disks of index zero.
* `FurtherNotions.SuturedCoefficients.signedCount_marked`: no disks that avoid all marked points.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric HeegaardFloer HeegaardFloer.ModelDisk Sutured Sutured.Shell
open FloerTheory.SuturedShellCount FloerTheory.SuturedShellSigns
open FloerTheory.SuturedShellSigns.RoundedRegions (closedBigon)
open FloerTheory.SuturedShellSigns.RoundedDisks (bigonImage)
open FloerTheory.SuturedShellSigns.PointPath (entry single entry_single mk_eq_single pullPath)

noncomputable section

namespace FurtherNotions.SuturedCoefficients

attribute [local instance] finrank_real_complex_fact'
attribute [local instance 50] FirstPower.chartedSpace
attribute [local instance] FirstPower.isManifold

/-- A connected set of angles on which the cosine keeps its sign, from `-π/2` to an angle of `i`,
ends at `π/2` or at `-3π/2`. -/
theorem end_eq_of_cos {A : Set ℝ} (hA : A.OrdConnected) {m : ℤ} (h₀ : -(π / 2) ∈ A)
    (h₁ : π / 2 + m * (2 * π) ∈ A) (s : Bool)
    (hcos : ∀ t ∈ A, 0 ≤ bigonSign s * Real.cos t) : m = if s then -1 else 0 := by
  have hpi := Real.pi_pos
  have up : ∀ k : ℤ, k ≤ m → π / 2 + k * (2 * π) ≤ π / 2 + m * (2 * π) := fun k hk => by
    have : (k : ℝ) ≤ m := by exact_mod_cast hk
    nlinarith
  have down : ∀ k : ℤ, m ≤ k → π / 2 + m * (2 * π) ≤ π / 2 + k * (2 * π) := fun k hk => by
    have : (m : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  cases s
  · rcases lt_trichotomy m 0 with hm | hm | hm
    · have h := hcos (-π) (hA.out h₁ h₀ ⟨(down (-1) (by omega)).trans (by push_cast; linarith),
        by linarith⟩)
      norm_num [bigonSign] at h
    · simpa using hm
    · have h := hcos π (hA.out h₀ h₁ ⟨by linarith,
        le_trans (by push_cast; linarith) (up 1 (by omega))⟩)
      norm_num [bigonSign] at h
  · rcases lt_trichotomy m (-1) with hm | hm | hm
    · have h := hcos (-(2 * π)) (hA.out h₁ h₀
        ⟨(down (-2) (by omega)).trans (by push_cast; linarith), by linarith⟩)
      norm_num [bigonSign] at h
    · simpa using hm
    · have h := hcos 0 (hA.out h₀ h₁ ⟨by linarith,
        le_trans (by push_cast; linarith) (up 0 (by omega))⟩)
      norm_num [bigonSign] at h

variable {Φ : Equator ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Equator}
  (hdet : ∀ w : Equator, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ w : ℂ →L[ℝ] ℂ).det)
  (hcos : ∀ w : Equator, cosArg (Φ w : ℂ) = cosArg (w : ℂ))
  (hround : ∀ (w : Equator) (a : ℝ), a = 1 ∨ a = -1 →
    (logRadius (w : ℂ) = a * cosArg (w : ℂ) ↔ Complex.normSq ((Φ w : ℂ) - a) = 2))
  (hfix : ∀ w : Equator, 5 ≤ logRadius (w : ℂ) ^ 2 → Φ w = w)

include hcos hround hfix in
/-- **The disk in a bigon has the class of the bigon.** -/
theorem bigonImage_mem_bigonClass (s : Bool) :
    bigonImage Φ s ∈ moduliSpace 𝓘(ℝ, Fin 1 → ℂ) (pullPath Φ) (torus lowerSet) (torus upperSet)
      startPoint finishPoint (bigonClass s) := by
  obtain ⟨φ, hφ⟩ := RoundedDisks.bigonImage_mem hcos hround hfix s
  obtain ⟨hac, hW, hcl, hol⟩ := hφ
  refine ⟨hac, hW, ?_, hol⟩
  obtain ⟨L, hL, hL₀⟩ := exists_lift (bigonImage Φ s) hW.1
  have hent : ∀ z, entry (bigonImage Φ s z) = expPoint (L z) := fun z => by
    rw [hL z]
    exact (congrArg entry (mk_eq_single _)).trans (entry_single _)
  have hsign : ∀ z, 0 ≤ bigonSign s * Real.cos (L z).im := fun z => by
    have h := RoundedDisks.mem_closedBigon_bigonImage hround hfix s z
    rw [hent] at h
    have h' : |logRadius (expPoint (L z) : ℂ)| ≤ bigonSign s * cosArg (expPoint (L z) : ℂ) := h
    rw [cosArg_expPoint] at h'
    exact (abs_nonneg _).trans h'
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
  have hA : (range fun z => (L z).im).OrdConnected :=
    (isPreconnected_range (Complex.continuous_im.comp L.continuous)).ordConnected
  set z₁ := circlePt (π / 2)
  have hz₁ : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = Complex.I → z = z₁ := fun z hz =>
    Subtype.ext (hz.trans coe_circlePt_pi_div_two.symm)
  obtain ⟨m, hm⟩ := point_eq_iff.1 ((hL z₁).symm.trans (hW.2.1 z₁ coe_circlePt_pi_div_two))
  have hm' : L z₁ = ((π / 2 + m * (2 * π) : ℝ) : ℂ) * Complex.I := by
    rw [hm]
    push_cast
    ring
  have hend := end_eq_of_cos hA (m := m)
    ⟨circlePt (-(π / 2)), by
      show (L (circlePt (-(π / 2)))).im = _
      rw [hL₀ _ coe_circlePt_neg_pi_div_two]
      simp⟩
    ⟨z₁, by
      show (L z₁).im = _
      rw [hm']
      simp⟩ s (by rintro _ ⟨z, rfl⟩; exact hsign z)
  refine mk_eq_mk_of_lift (L' := ⟨fun z : closedBall (0 : ℂ) 1 => turn s (planeShape z),
      (continuous_turn s).comp continuousOn_planeShape.domRestrict⟩)
    hW (isWhitneyDisk_bigonSym s) hL (fun _ => rfl)
    (fun z hz => (hL₀ z hz).trans (by simp [hz, (turn_planeShape_corners s).1]))
    (fun z hz => ?_)
  rw [hz₁ z hz, hm', hend]
  show _ = turn s (planeShape z₁)
  rw [coe_circlePt_pi_div_two, (turn_planeShape_corners s).2]
  cases s
  · simp
  · simp only [if_true]
    congr 2
    push_cast
    ring

variable {T : SurfaceFloerData (range ∘ crossed.lower) (range ∘ crossed.upper)} {J : T.Path}
  (hJ : J.1 = pullPath Φ)

include hdet hcos hround hfix hJ

/-- **One disk in the class of a bigon**, up to translation. -/
theorem unparametrizedModuli_bigonClass (s : Bool) :
    unparametrizedModuli 𝓘(ℝ, Fin crossed.size → ℂ) J.1 (torus (range ∘ crossed.lower))
      (torus (range ∘ crossed.upper)) (startGenerator : crossed.SymProduct)
      (finishGenerator : crossed.SymProduct) (bigonClass s) =
        {{v | IsTranslate (bigonImage Φ s) v}} := by
  obtain ⟨f, hf, -, hf₀⟩ := exists_domain s
  have h₀ : f (centre !s) = 0 := hf₀ _ (shape_mem_offCurves (!s) (by simp)) (by
    simpa using centre_notMem !s)
  refine Subset.antisymm ?_ ?_
  · rintro O ⟨u, hu, rfl⟩
    have h := RoundedHomology.isTranslate_of_counted hdet hcos hround hfix hJ
      (isCounted_bigonClass s) hu hf h₀
    exact Set.ext fun v => ⟨fun hv => h.trans hv, fun hv => h.symm.trans hv⟩
  · rintro O rfl
    rw [hJ]
    exact ⟨_, bigonImage_mem_bigonClass hcos hround hfix s, rfl⟩

/-- **No other classes**: a counted class with a disk is that of a bigon. -/
theorem eq_bigonClass_of_isCounted
    {φ : WhitneyClass (torus (range ∘ crossed.lower)) (torus (range ∘ crossed.upper))
      (startGenerator : crossed.SymProduct) finishGenerator}
    (hc : crossed.IsCounted startGenerator finishGenerator φ)
    (hne : (unparametrizedModuli 𝓘(ℝ, Fin crossed.size → ℂ) J.1 (torus (range ∘ crossed.lower))
      (torus (range ∘ crossed.upper)) (startGenerator : crossed.SymProduct)
      (finishGenerator : crossed.SymProduct) φ).Nonempty) : ∃ s, φ = bigonClass s := by
  obtain ⟨f, hf⟩ := FloerAnalysis.exists_isDomain φ
  obtain ⟨-, s, -, h₀, -⟩ := exists_domain_eq_indicator J hc hne hf
  obtain ⟨O, u, hu, rfl⟩ := hne
  have h := RoundedHomology.isTranslate_of_counted hdet hcos hround hfix hJ hc hu hf h₀
  refine ⟨s, FloerAnalysis.Stab.eq_of_mem_unparametrizedModuli (O := {v | IsTranslate u v})
    ⟨u, hu, rfl⟩ ?_⟩
  rw [unparametrizedModuli_bigonClass hdet hcos hround hfix hJ s]
  exact Set.ext fun v => ⟨fun hv => h.trans hv, fun hv => h.symm.trans hv⟩

/-- **The signed count is the sum of the signs of the two bigons.** -/
theorem signedCount_crossed (or : T.Orientations) :
    or.signedCount J.1 startGenerator finishGenerator
        (crossed.IsCounted startGenerator finishGenerator) =
      ∑ s : Bool, or.diskSign J.1 (x := startGenerator) (y := finishGenerator) (bigonClass s)
        {v | IsTranslate (bigonImage Φ s) v} := by
  classical
  unfold CoherentOrientation.signedCount
  refine (finsum_eq_sum_of_support_subset _ (s := {bigonClass true, bigonClass false})
    fun φ hφ => ?_).trans ((Finset.sum_pair bigonClass_ne.symm).trans ?_)
  · replace hφ := Function.mem_support.1 hφ
    by_cases hc : crossed.IsCounted startGenerator finishGenerator φ
    · rw [if_pos hc] at hφ
      obtain ⟨s, rfl⟩ := eq_bigonClass_of_isCounted hdet hcos hround hfix hJ hc
        (nonempty_iff_ne_empty.2 fun h => hφ (by rw [h]; exact finsum_mem_empty))
      cases s <;> simp
    · exact absurd (if_neg hc) hφ
  · have key : ∀ s, (if crossed.IsCounted startGenerator finishGenerator (bigonClass s) then
        ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin crossed.size → ℂ) J.1 (torus (range ∘ crossed.lower))
          (torus (range ∘ crossed.upper)) (startGenerator : crossed.SymProduct)
          (finishGenerator : crossed.SymProduct) (bigonClass s),
            or.diskSign J.1 (x := startGenerator) (y := finishGenerator) (bigonClass s) O
        else 0) = or.diskSign J.1 (x := startGenerator) (y := finishGenerator) (bigonClass s)
          {v | IsTranslate (bigonImage Φ s) v} := fun s => by
      rw [if_pos (isCounted_bigonClass s),
        unparametrizedModuli_bigonClass hdet hcos hround hfix hJ s]
      exact finsum_mem_singleton
    rw [Fintype.sum_bool]
    exact congrArg₂ (· + ·) (key true) (key false)

omit hdet hcos hround hfix hJ

/-- **Data and a path with two disks**: each of the two bigons has one disk, no other counted class
has one, and the signed count is the sum of two signs. -/
theorem exists_path_crossed :
    ∃ (T : SurfaceFloerData (range ∘ crossed.lower) (range ∘ crossed.upper)) (J : T.Path)
      (O : Bool → Set C(closedBall (0 : ℂ) 1, crossed.SymProduct)),
      (∀ s, unparametrizedModuli 𝓘(ℝ, Fin crossed.size → ℂ) J.1 (torus (range ∘ crossed.lower))
        (torus (range ∘ crossed.upper)) (startGenerator : crossed.SymProduct)
        (finishGenerator : crossed.SymProduct) (bigonClass s) = {O s}) ∧
      (∀ (x y : crossed.Generator)
        (φ : WhitneyClass (torus (range ∘ crossed.lower)) (torus (range ∘ crossed.upper))
          (x : crossed.SymProduct) y), crossed.IsCounted x y φ →
        (unparametrizedModuli 𝓘(ℝ, Fin crossed.size → ℂ) J.1 (torus (range ∘ crossed.lower))
          (torus (range ∘ crossed.upper)) (x : crossed.SymProduct) (y : crossed.SymProduct)
          φ).Nonempty → (x = startGenerator ∧ y = finishGenerator) ∧ ∃ s, φ ≍ bigonClass s) ∧
      ∀ or : T.Orientations,
        or.signedCount J.1 startGenerator finishGenerator
            (crossed.IsCounted startGenerator finishGenerator) =
          ∑ s : Bool, or.diskSign J.1 (x := startGenerator) (y := finishGenerator) (bigonClass s)
            (O s) ∧
        ∀ s, or.diskSign J.1 (x := startGenerator) (y := finishGenerator) (bigonClass s) (O s) = 1 ∨
          or.diskSign J.1 (x := startGenerator) (y := finishGenerator) (bigonClass s) (O s) =
            -1 := by
  obtain ⟨Φ, T, J, hJ, hdet, hcos, hround, hfix⟩ := RoundedData.exists_roundedPath
  have hmod := unparametrizedModuli_bigonClass hdet hcos hround hfix hJ
  refine ⟨T, J, fun s => {v | IsTranslate (bigonImage Φ s) v}, hmod, fun x y φ hc hne => ?_,
    fun or => ⟨signedCount_crossed hdet hcos hround hfix hJ or, fun s => ?_⟩⟩
  · obtain ⟨rfl, rfl⟩ := eq_of_isCounted hc
    obtain ⟨s, rfl⟩ := eq_bigonClass_of_isCounted hdet hcos hround hfix hJ hc hne
    exact ⟨⟨rfl, rfl⟩, s, HEq.rfl⟩
  · exact RoundedHomology.diskSign_eq_one_or hdet hcos hround hfix hJ or _ (isCounted_bigonClass s)
      _ (by rw [hmod s]; rfl)

/-! ### Other conditions on the classes -/

variable (T : SurfaceFloerData (range ∘ crossed.lower) (range ∘ crossed.upper)) (J : T.Path)
  (or : T.Orientations)

/-- The index of a class between two generators of the crossed diagram. -/
theorem eq_of_hasClassMaslovIndex {x y : crossed.Generator}
    {φ : WhitneyClass (torus (range ∘ crossed.lower)) (torus (range ∘ crossed.upper))
      (x : crossed.SymProduct) y} {μ : ℤ}
    (h : HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ crossed.lower)
      (range ∘ crossed.upper) φ μ) :
    (x = y ∧ μ = 0) ∨ (x = startGenerator ∧ y = finishGenerator ∧ μ = 1) ∨
      (x = finishGenerator ∧ y = startGenerator ∧ μ = -1) := by
  have key : ∀ {θ₀ θ₁ : ℝ}, Real.cos θ₀ = 0 → Real.cos θ₁ = 0 →
      ∀ ψ : WhitneyClass (torus lowerSet) (torus upperSet) (point (θ₀ * Complex.I))
        (point (θ₁ * Complex.I)),
      HasClassMaslovIndex SymmetricProductSpace.mk lowerSet upperSet ψ μ →
        2 * (μ : ℝ) = Real.sin θ₁ - Real.sin θ₀ := fun h₀ h₁ ψ => (hasClassMaslovIndex_iff h₀ h₁ ψ μ).1
  rcases generator_eq_or x with rfl | rfl <;> rcases generator_eq_or y with rfl | rfl
  · have := key (by simp) (by simp) φ h
    exact Or.inl ⟨rfl, by exact_mod_cast (show (μ : ℝ) = 0 by linarith)⟩
  · have := key (by simp) (by simp) φ h
    simp only [Real.sin_neg, Real.sin_pi_div_two] at this
    exact Or.inr (Or.inl ⟨rfl, rfl, by exact_mod_cast (show (μ : ℝ) = 1 by linarith)⟩)
  · have := key (by simp) (by simp) φ h
    simp only [Real.sin_neg, Real.sin_pi_div_two] at this
    exact Or.inr (Or.inr ⟨rfl, rfl, by exact_mod_cast (show (μ : ℝ) = -1 by linarith)⟩)
  · have := key (by simp) (by simp) φ h
    exact Or.inl ⟨rfl, by exact_mod_cast (show (μ : ℝ) = 0 by linarith)⟩

/-- **No signed disks of index zero**: their classes go from a generator to itself. -/
theorem signedCount_index_zero (x y : crossed.Generator) :
    or.signedCount J.1 x y (fun φ =>
      (∀ μ : ℤ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ crossed.lower)
        (range ∘ crossed.upper) φ μ ↔ μ = 0) ∧
      ∀ p ∈ crossed.outerRegions, ∀ n : ℤ, HasClassMultiplicity SymmetricProductSpace.mk
        (range ∘ crossed.lower) (range ∘ crossed.upper) p φ n ↔ n = 0) = 0 := by
  by_cases hxy : x = y
  · subst hxy
    have : NeZero crossed.size := ⟨one_ne_zero⟩
    exact signedCount_self J or x _
  · refine finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h => ?_
    rcases eq_of_hasClassMaslovIndex ((h.1 0).2 rfl) with h | h | h
    · exact hxy h.1
    · exact absurd h.2.2 (by decide)
    · exact absurd h.2.2 (by decide)

/-- **No disks of index one that avoid all marked points**: each bigon has a marked point. -/
theorem signedCount_marked (x y : crossed.Generator) :
    or.signedCount J.1 x y (fun φ =>
      (∀ μ : ℤ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ crossed.lower)
        (range ∘ crossed.upper) φ μ ↔ μ = 1) ∧
      ∀ p ∈ T.marked, ∀ n : ℤ, HasClassMultiplicity SymmetricProductSpace.mk
        (range ∘ crossed.lower) (range ∘ crossed.upper) p φ n ↔ n = 0) = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h => ?_
  obtain ⟨rfl, rfl⟩ : x = startGenerator ∧ y = finishGenerator := by
    rcases eq_of_hasClassMaslovIndex ((h.1 1).2 rfl) with h | h | h
    · exact absurd h.2 (by decide)
    · exact ⟨h.1, h.2.1⟩
    · exact absurd h.2.2 (by decide)
  obtain ⟨f, hf⟩ := FloerAnalysis.exists_isDomain φ
  have hl : ∀ k, IsClosed ((range ∘ crossed.lower) k) := fun _ => isClosed_circle _ _
  have hu : ∀ k, IsClosed ((range ∘ crossed.upper) k) := fun _ => isClosed_circle _ _
  have h₀ : ∀ q ∈ FloerAnalysis.offCurves (range ∘ crossed.lower) (range ∘ crossed.upper),
      f q = 0 := fun q hq => by
    have hq' := hq
    rw [FloerAnalysis.offCurves_eq] at hq'
    obtain ⟨z, hz, hzc⟩ := T.meetsEveryRegion q hq'
    rw [← FloerAnalysis.offCurves_eq] at hzc
    rw [← hf.eq_of_mem_connectedComponentIn hl hu hq hzc]
    exact (h.2 z hz _).1 ((hf z (connectedComponentIn_subset _ _ hzc) _).2 rfl)
  have hsum := add_centres_eq_one hf fun q hq => h₀ q (mem_offCurves_of_ne hq.ne')
  rw [h₀ _ (shape_mem_offCurves false (by simp)), h₀ _ (shape_mem_offCurves true (by simp))] at hsum
  exact absurd hsum (by decide)

end FurtherNotions.SuturedCoefficients
