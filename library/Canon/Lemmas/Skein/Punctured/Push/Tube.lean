/-
The tube of a lifted simple closed curve of the once-punctured torus.
-/
import Canon.Lemmas.Skein.Punctured.CrossTransverse

/-!
# The tube of a lifted curve

For a smooth periodic field `ν` transverse to a lifted simple closed curve `c`, the map
`(s, y) ↦ c s + y • ν s` is, for small `|y|`, an immersion which avoids the lattice and is
injective modulo the lattice and the period of the parameter: near each point by the inverse
function theorem, and globally because one turn of the curve is compact.

## Main results

* `Skein.Punctured.exists_injOn_isOpen_image_ball_tube`: the map `(s, y) ↦ c s + y • ν s` is
  injective and open near each point `(a, 0)`.
* `Skein.Punctured.IsPLoop.exists_tube_aux`: the tube misses the lattice and is injective modulo
  the lattice and the period.
* `Skein.Punctured.IsPLoop.exists_speed`: the curves `s ↦ c s + y • ν s` are immersed.
* `Skein.Punctured.IsPLoop.exists_tube`: the tube of a lifted simple closed curve.
-/

open scoped ContDiff Topology

open Set

noncomputable section

namespace Skein.Punctured

/-- The derivative of the map `(s, y) ↦ c s + y • ν s` at `(a, 0)` is the linear map
`(σ, υ) ↦ σ • c' a + υ • ν a`. -/
theorem hasStrictFDerivAt_tube {c ν : ℝ → ℝ × ℝ} (hc : ContDiff ℝ 1 c) (hν : ContDiff ℝ 1 ν)
    {a : ℝ} (hdet : (deriv c a).1 * (ν a).2 - (deriv c a).2 * (ν a).1 ≠ 0) :
    HasStrictFDerivAt (fun p : ℝ × ℝ => c p.1 + p.2 • ν p.1)
      (Surface.planeFrame (deriv c a) (ν a) hdet : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) ((a, 0) : ℝ × ℝ) := by
  have hca : HasStrictDerivAt c (deriv c a) a := hc.contDiffAt.hasStrictDerivAt one_ne_zero
  have hνa : HasStrictDerivAt ν (deriv ν a) a := hν.contDiffAt.hasStrictDerivAt one_ne_zero
  have h1 : HasStrictFDerivAt (fun p : ℝ × ℝ => c p.1)
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv c a)).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
      ((a, 0) : ℝ × ℝ) :=
    HasStrictFDerivAt.comp (f := Prod.fst) ((a, 0) : ℝ × ℝ) hca hasStrictFDerivAt_fst
  have h2 : HasStrictFDerivAt (fun p : ℝ × ℝ => ν p.1)
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv ν a)).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
      ((a, 0) : ℝ × ℝ) :=
    HasStrictFDerivAt.comp (f := Prod.fst) ((a, 0) : ℝ × ℝ) hνa hasStrictFDerivAt_fst
  have h3 := (hasStrictFDerivAt_snd (𝕜 := ℝ) (p := ((a, 0) : ℝ × ℝ))).smul h2
  have h4 := h1.add h3
  have heq : ((ContinuousLinearMap.toSpanSingleton ℝ (deriv c a)).comp
        (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (((a, 0) : ℝ × ℝ).2 • (ContinuousLinearMap.toSpanSingleton ℝ (deriv ν a)).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ν ((a, 0) : ℝ × ℝ).1))) =
      (Surface.planeFrame (deriv c a) (ν a) hdet : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
    ext <;> simp [Surface.planeFrame_apply]
  rw [← heq]
  exact h4

/-- Near `(a, 0)` the map `(s, y) ↦ c s + y • ν s` is injective and maps open sets to open
sets, when `ν a` is not tangent to `c` at `a`. -/
theorem exists_injOn_isOpen_image_ball_tube {c ν : ℝ → ℝ × ℝ} (hc : ContDiff ℝ 1 c)
    (hν : ContDiff ℝ 1 ν) {a : ℝ}
    (hdet : (deriv c a).1 * (ν a).2 - (deriv c a).2 * (ν a).1 ≠ 0) :
    ∃ r > 0, InjOn (fun p : ℝ × ℝ => c p.1 + p.2 • ν p.1) (Metric.ball ((a, 0) : ℝ × ℝ) r) ∧
      ∀ O : Set (ℝ × ℝ), IsOpen O → O ⊆ Metric.ball ((a, 0) : ℝ × ℝ) r →
        IsOpen ((fun p : ℝ × ℝ => c p.1 + p.2 • ν p.1) '' O) := by
  have hFd := hasStrictFDerivAt_tube hc hν hdet
  set F : ℝ × ℝ → ℝ × ℝ := fun p => c p.1 + p.2 • ν p.1 with hF
  set e := hFd.toOpenPartialHomeomorph F with he
  have he_coe : (e : ℝ × ℝ → ℝ × ℝ) = F := hFd.toOpenPartialHomeomorph_coe
  have h0src : ((a, 0) : ℝ × ℝ) ∈ e.source := hFd.mem_toOpenPartialHomeomorph_source
  obtain ⟨r, hr, hrsrc⟩ := Metric.mem_nhds_iff.1 (e.open_source.mem_nhds h0src)
  refine ⟨r, hr, fun p hp q hq hpq => ?_, fun O hO hOr => ?_⟩
  · exact e.injOn (hrsrc hp) (hrsrc hq) (by rw [he_coe]; exact hpq)
  · rw [← he_coe]
    exact e.isOpen_image_of_subset_source hO (hOr.trans hrsrc)

/-- The map `(s, y) ↦ c s + y • ν s` is injective near `(a, 0)` when `ν a` is not tangent to
`c` at `a`. -/
theorem exists_injOn_ball_tube {c ν : ℝ → ℝ × ℝ} (hc : ContDiff ℝ 1 c) (hν : ContDiff ℝ 1 ν)
    {a : ℝ} (hdet : (deriv c a).1 * (ν a).2 - (deriv c a).2 * (ν a).1 ≠ 0) :
    ∃ r > 0, InjOn (fun p : ℝ × ℝ => c p.1 + p.2 • ν p.1) (Metric.ball ((a, 0) : ℝ × ℝ) r) := by
  obtain ⟨r, hr, hinj, -⟩ := exists_injOn_isOpen_image_ball_tube hc hν hdet
  exact ⟨r, hr, hinj⟩

/-- The tube about a lifted simple closed curve misses the lattice, and two of its points differ
by a lattice vector only if they have the same `y` and parameters which differ by an integer.
Here the field `ν` need only be of class `C¹`. -/
theorem IsPLoop.exists_tube_aux {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w) {ν : ℝ → ℝ × ℝ}
    (hν : ContDiff ℝ 1 ν) (hper : ∀ s, ν (s + 1) = ν s)
    (hdet : ∀ s, (deriv c s).1 * (ν s).2 - (deriv c s).2 * (ν s).1 ≠ 0) :
    ∃ η₀ > (0 : ℝ), (∀ s y : ℝ, |y| < η₀ → c s + y • ν s ∉ lattice) ∧
      ∀ s s' y y' : ℝ, |y| < η₀ → |y'| < η₀ →
        c s + y • ν s - (c s' + y' • ν s') ∈ lattice → y' = y ∧ ∃ k : ℤ, s' = s + k := by
  have hc1 : ContDiff ℝ 1 c := hc.1.of_le (by simp)
  set F : ℝ × ℝ → ℝ × ℝ := fun p => c p.1 + p.2 • ν p.1 with hF
  have hFc : Continuous F :=
    (hc.1.continuous.comp continuous_fst).add
      (continuous_snd.smul (hν.continuous.comp continuous_fst))
  have hνk : ∀ (s : ℝ) (k : ℤ), ν (s + k) = ν s := fun s k => by
    have h := (Function.Periodic.int_mul hper k) s
    rwa [mul_one] at h
  have hFk : ∀ (s y : ℝ) (k : ℤ), F (s + k, y) = F (s, y) + (k : ℝ) • ((w.1 : ℝ), (w.2 : ℝ)) :=
    fun s y k => by
      change c (s + k) + y • ν (s + k) = c s + y • ν s + (k : ℝ) • ((w.1 : ℝ), (w.2 : ℝ))
      rw [hc.apply_add_intCast, hνk]
      abel
  -- the statement near a pair of parameters
  have hloc : ∀ a b : ℝ, ∃ r > 0, ∀ s s' y y', |s - a| < r → |s' - b| < r → |y| < r →
      |y'| < r → F (s, y) ∉ lattice ∧
        (F (s, y) - F (s', y') ∈ lattice → y' = y ∧ ∃ k : ℤ, s' = s + k) := by
    intro a b
    -- the tube misses the lattice near `(a, 0)`
    obtain ⟨r₁, hr₁, hoff⟩ : ∃ r₁ > 0, ∀ p ∈ Metric.ball ((a, 0) : ℝ × ℝ) r₁, F p ∉ lattice := by
      have h1 : F ⁻¹' (lattice : Set (ℝ × ℝ))ᶜ ∈ 𝓝 ((a, 0) : ℝ × ℝ) :=
        (StraightMove.isClosed_lattice.isOpen_compl.preimage hFc).mem_nhds (by
          change c a + (0 : ℝ) • ν a ∉ lattice
          rw [zero_smul, add_zero]
          exact hc.2.2.2.1 a)
      obtain ⟨r₁, hr₁, h2⟩ := Metric.mem_nhds_iff.1 h1
      exact ⟨r₁, hr₁, fun p hp => h2 hp⟩
    have hball2 : ∀ {s y a' r' : ℝ}, |s - a'| < r' → |y| < r' →
        ((s, y) : ℝ × ℝ) ∈ Metric.ball ((a', 0) : ℝ × ℝ) r' := fun {s y a' r'} h1 h2 => by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
      exact max_lt h1 h2
    by_cases hab : c a - c b ∈ lattice
    · obtain ⟨k, hk⟩ := hc.2.2.2.2 a b hab
      obtain ⟨r₂, hr₂, hinj⟩ := exists_injOn_ball_tube hc1 hν (hdet a)
      -- the difference of the two points of the tube, the second one moved back
      set G : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ := fun q => F (q.1, q.2.2.1) - F (q.2.1 - k, q.2.2.2) with hG
      have hGc : Continuous G := by
        refine (hFc.comp (continuous_fst.prodMk
          (continuous_fst.comp (continuous_snd.comp continuous_snd)))).sub (hFc.comp ?_)
        exact ((continuous_fst.comp continuous_snd).sub continuous_const).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_snd))
      have hG0 : G (a, b, 0, 0) = 0 := by
        change F (a, 0) - F (b - k, 0) = 0
        rw [hk, add_sub_cancel_right, sub_self]
      obtain ⟨r₃, hr₃, hG1⟩ : ∃ r₃ > 0, ∀ q ∈ Metric.ball ((a, b, 0, 0) : ℝ × ℝ × ℝ × ℝ) r₃,
          dist (G q) 0 < 1 := by
        have h1 : G ⁻¹' Metric.ball 0 1 ∈ 𝓝 ((a, b, 0, 0) : ℝ × ℝ × ℝ × ℝ) :=
          (Metric.isOpen_ball.preimage hGc).mem_nhds (by
            rw [mem_preimage, hG0]
            exact Metric.mem_ball_self one_pos)
        obtain ⟨r₃, hr₃, h2⟩ := Metric.mem_nhds_iff.1 h1
        exact ⟨r₃, hr₃, fun q hq => Metric.mem_ball.1 (h2 hq)⟩
      refine ⟨min r₁ (min r₂ r₃), lt_min hr₁ (lt_min hr₂ hr₃), fun s s' y y' hs hs' hy hy' => ?_⟩
      have hs1 := hs.trans_le (min_le_left _ _)
      have hy1 := hy.trans_le (min_le_left _ _)
      have hs2 := hs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hy2 := hy.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hs'2 := hs'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hy'2 := hy'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hs3 := hs.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hy3 := hy.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hs'3 := hs'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hy'3 := hy'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      refine ⟨hoff _ (hball2 hs1 hy1), fun hlat => ?_⟩
      have hq : ((s, s', y, y') : ℝ × ℝ × ℝ × ℝ) ∈
          Metric.ball ((a, b, 0, 0) : ℝ × ℝ × ℝ × ℝ) r₃ := by
        rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, Real.dist_eq,
          Real.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
        exact max_lt hs3 (max_lt hs'3 (max_lt hy3 hy'3))
      have hGlat : G (s, s', y, y') ∈ lattice := by
        have h1 : G (s, s', y, y') =
            F (s, y) - F (s', y') + (k : ℝ) • ((w.1 : ℝ), (w.2 : ℝ)) := by
          have h2 := hFk (s' - k) y' k
          rw [sub_add_cancel] at h2
          change F (s, y) - F (s' - k, y') = _
          rw [h2]
          abel
        rw [h1]
        exact add_mem hlat (intCast_smul_mem_lattice k w)
      have hGz : G (s, s', y, y') = 0 :=
        eq_of_mem_lattice_of_dist_lt_one hGlat (zero_mem _) (hG1 _ hq)
      have hFeq : F (s, y) = F (s' - k, y') := sub_eq_zero.1 hGz
      have hs'' : |s' - k - a| < r₂ := by
        have h1 : s' - k - a = s' - b := by rw [hk]; ring
        rw [h1]
        exact hs'2
      have h3 := hinj (hball2 hs2 hy2) (hball2 hs'' hy'2) hFeq
      have h4 : s = s' - k := congrArg Prod.fst h3
      have h5 : y = y' := congrArg Prod.snd h3
      exact ⟨h5.symm, k, by rw [h4]; ring⟩
    · set H : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ := fun q => F (q.1, q.2.2.1) - F (q.2.1, q.2.2.2) with hH
      have hHc : Continuous H := by
        refine (hFc.comp (continuous_fst.prodMk
          (continuous_fst.comp (continuous_snd.comp continuous_snd)))).sub (hFc.comp ?_)
        exact (continuous_fst.comp continuous_snd).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_snd))
      have hH0 : H (a, b, 0, 0) = c a - c b := by
        change c a + (0 : ℝ) • ν a - (c b + (0 : ℝ) • ν b) = c a - c b
        rw [zero_smul, zero_smul, add_zero, add_zero]
      obtain ⟨r₃, hr₃, hH1⟩ : ∃ r₃ > 0, ∀ q ∈ Metric.ball ((a, b, 0, 0) : ℝ × ℝ × ℝ × ℝ) r₃,
          H q ∉ lattice := by
        have h1 : H ⁻¹' (lattice : Set (ℝ × ℝ))ᶜ ∈ 𝓝 ((a, b, 0, 0) : ℝ × ℝ × ℝ × ℝ) :=
          (StraightMove.isClosed_lattice.isOpen_compl.preimage hHc).mem_nhds (by
            rw [mem_preimage, hH0]
            exact hab)
        obtain ⟨r₃, hr₃, h2⟩ := Metric.mem_nhds_iff.1 h1
        exact ⟨r₃, hr₃, fun q hq => h2 hq⟩
      refine ⟨min r₁ r₃, lt_min hr₁ hr₃, fun s s' y y' hs hs' hy hy' => ?_⟩
      have hs1 := hs.trans_le (min_le_left _ _)
      have hy1 := hy.trans_le (min_le_left _ _)
      have hs3 := hs.trans_le (min_le_right _ _)
      have hy3 := hy.trans_le (min_le_right _ _)
      have hs'3 := hs'.trans_le (min_le_right _ _)
      have hy'3 := hy'.trans_le (min_le_right _ _)
      refine ⟨hoff _ (hball2 hs1 hy1), fun hlat => ?_⟩
      have hq : ((s, s', y, y') : ℝ × ℝ × ℝ × ℝ) ∈
          Metric.ball ((a, b, 0, 0) : ℝ × ℝ × ℝ × ℝ) r₃ := by
        rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, Real.dist_eq,
          Real.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
        exact max_lt hs3 (max_lt hs'3 (max_lt hy3 hy'3))
      exact absurd hlat (hH1 _ hq)
  -- the statement for parameters in one turn, by compactness
  obtain ⟨η, hη, hK⟩ : ∃ η > 0, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ y y' : ℝ, |y| < η →
      |y'| < η → F (q.1, y) ∉ lattice ∧
        (F (q.1, y) - F (q.2, y') ∈ lattice → y' = y ∧ ∃ k : ℤ, q.2 = q.1 + k) := by
    refine (isCompact_Icc.prod isCompact_Icc).induction_on
      (p := fun S : Set (ℝ × ℝ) => ∃ η > 0, ∀ q ∈ S, ∀ y y' : ℝ, |y| < η → |y'| < η →
        F (q.1, y) ∉ lattice ∧
          (F (q.1, y) - F (q.2, y') ∈ lattice → y' = y ∧ ∃ k : ℤ, q.2 = q.1 + k))
      ⟨1, one_pos, fun q hq => absurd hq (notMem_empty q)⟩ ?_ ?_ ?_
    · rintro S T hST ⟨η, hη, h⟩
      exact ⟨η, hη, fun q hq => h q (hST hq)⟩
    · rintro S T ⟨η₁, hη₁, h₁⟩ ⟨η₂, hη₂, h₂⟩
      refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun q hq y y' hy hy' => ?_⟩
      rcases hq with hq | hq
      · exact h₁ q hq y y' (hy.trans_le (min_le_left _ _)) (hy'.trans_le (min_le_left _ _))
      · exact h₂ q hq y y' (hy.trans_le (min_le_right _ _)) (hy'.trans_le (min_le_right _ _))
    · rintro ⟨a, b⟩ -
      obtain ⟨r, hr, h⟩ := hloc a b
      refine ⟨Metric.ball ((a, b) : ℝ × ℝ) r,
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hr), r, hr, fun q hq y y' hy hy' => ?_⟩
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at hq
      exact h q.1 q.2 y y' hq.1 hq.2 hy hy'
  -- every parameter is an integer translate of a parameter of one turn
  have hfr : ∀ s : ℝ, ((Int.fract s, Int.fract s) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    fun s => ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
      ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩⟩
  have hFfr : ∀ s y : ℝ, F (s, y) =
      F (Int.fract s, y) + ((⌊s⌋ : ℤ) : ℝ) • ((w.1 : ℝ), (w.2 : ℝ)) := fun s y => by
    rw [← hFk, Int.fract_add_floor]
  refine ⟨η, hη, fun s y hy hlat => ?_, fun s s' y y' hy hy' hlat => ?_⟩
  · refine (hK _ (hfr s) y y hy hy).1 ?_
    have h1 : F (Int.fract s, y) = F (s, y) - ((⌊s⌋ : ℤ) : ℝ) • ((w.1 : ℝ), (w.2 : ℝ)) := by
      rw [hFfr s y, add_sub_cancel_right]
    rw [h1]
    exact sub_mem hlat (intCast_smul_mem_lattice _ w)
  · have hq : ((Int.fract s, Int.fract s') : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      ⟨(hfr s).1, (hfr s').2⟩
    have h1 : F (Int.fract s, y) - F (Int.fract s', y') =
        (F (s, y) - F (s', y')) - ((⌊s⌋ : ℤ) : ℝ) • ((w.1 : ℝ), (w.2 : ℝ)) +
          ((⌊s'⌋ : ℤ) : ℝ) • ((w.1 : ℝ), (w.2 : ℝ)) := by
      rw [hFfr s y, hFfr s' y']
      abel
    have h2 : F (Int.fract s, y) - F (Int.fract s', y') ∈ lattice := by
      rw [h1]
      exact add_mem (sub_mem hlat (intCast_smul_mem_lattice _ w)) (intCast_smul_mem_lattice _ w)
    obtain ⟨hyy, k, hk⟩ := (hK _ hq y y' hy hy').2 h2
    refine ⟨hyy, k + ⌊s'⌋ - ⌊s⌋, ?_⟩
    have h3 : Int.fract s' = Int.fract s + k := hk
    have h4 := Int.fract_add_floor s
    have h5 := Int.fract_add_floor s'
    push_cast
    linarith

/-- The curves `s ↦ c s + y • ν s` at a small distance `y` from a lifted simple closed curve
have non-vanishing velocity. -/
theorem IsPLoop.exists_speed {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w) {ν : ℝ → ℝ × ℝ}
    (hν : ContDiff ℝ 1 ν) (hper : ∀ s, ν (s + 1) = ν s) :
    ∃ ρ > (0 : ℝ), ∀ s y : ℝ, |y| < ρ → deriv c s + y • deriv ν s ≠ 0 := by
  have hcd : Continuous (deriv c) := hc.1.continuous_deriv (by simp)
  have hνd : Continuous (deriv ν) := hν.continuous_deriv le_rfl
  have hcper : Function.Periodic (deriv c) 1 := hc.deriv_add_one
  have hνper : Function.Periodic (deriv ν) 1 := fun s => by
    have h1 : (fun t => ν (t + 1)) = ν := funext hper
    have h2 := deriv_comp_add_const ν 1 s
    rw [h1] at h2
    exact h2.symm
  have hfr : ∀ s : ℝ, Int.fract s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  have hshift : ∀ (g : ℝ → ℝ × ℝ), Function.Periodic g 1 → ∀ s : ℝ, g s = g (Int.fract s) :=
    fun g hg s => by
      have h := (hg.int_mul ⌊s⌋) (Int.fract s)
      rw [mul_one, Int.fract_add_floor] at h
      exact h
  obtain ⟨s₀, -, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    (hcd.norm.continuousOn (s := Icc (0 : ℝ) 1))
  obtain ⟨s₁, -, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
    (hνd.norm.continuousOn (s := Icc (0 : ℝ) 1))
  have hm : 0 < ‖deriv c s₀‖ := norm_pos_iff.2 (hc.2.2.1 s₀)
  have hM : 0 ≤ ‖deriv ν s₁‖ := norm_nonneg _
  refine ⟨‖deriv c s₀‖ / (‖deriv ν s₁‖ + 1), by positivity, fun s y hy h0 => ?_⟩
  have h1 : ‖deriv c s₀‖ ≤ ‖deriv c s‖ := by
    rw [hshift _ hcper s]
    exact hmin (hfr s)
  have h2 : ‖deriv ν s‖ ≤ ‖deriv ν s₁‖ := by
    rw [hshift _ hνper s]
    exact hmax (hfr s)
  have h3 : ‖deriv c s‖ = |y| * ‖deriv ν s‖ := by
    rw [eq_neg_of_add_eq_zero_left h0, norm_neg, norm_smul, Real.norm_eq_abs]
  have h4 : |y| * (‖deriv ν s₁‖ + 1) < ‖deriv c s₀‖ := (lt_div_iff₀ (by positivity)).1 hy
  have h5 : |y| * ‖deriv ν s‖ ≤ |y| * (‖deriv ν s₁‖ + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg y)
  linarith

/-- **The tube of a lifted curve.**  Let `ν` be a smooth field along the lifted simple closed
curve `c` with `ν (s + 1) = ν s`, everywhere linearly independent of the velocity.  There is
`ρ > 0` such that for `|y| < ρ` the curves `s ↦ c s + y • ν s` have non-vanishing velocity and
avoid the lattice, and such that two points `c s + y • ν s`, `c s' + y' • ν s'` with
`|y|, |y'| < ρ` differ by a lattice vector only if `y = y'` and `s' - s` is an integer. -/
theorem IsPLoop.exists_tube {c ν : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w)
    (hν : ContDiff ℝ ∞ ν) (hper : ∀ s, ν (s + 1) = ν s)
    (hdet : ∀ s, (deriv c s).1 * (ν s).2 - (deriv c s).2 * (ν s).1 ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ (∀ s y, |y| < ρ → deriv c s + y • deriv ν s ≠ 0) ∧
      (∀ s y, |y| < ρ → c s + y • ν s ∉ lattice) ∧
      ∀ s s' y y', |y| < ρ → |y'| < ρ → c s + y • ν s - (c s' + y' • ν s') ∈ lattice →
        y = y' ∧ ∃ k : ℤ, s' = s + k := by
  have hν1 : ContDiff ℝ 1 ν := hν.of_le (by simp)
  obtain ⟨η₀, hη₀, hoff, hinj⟩ := hc.exists_tube_aux hν1 hper hdet
  obtain ⟨ρ₀, hρ₀, hspeed⟩ := hc.exists_speed hν1 hper
  refine ⟨min η₀ ρ₀, lt_min hη₀ hρ₀, fun s y hy => hspeed s y (hy.trans_le (min_le_right _ _)),
    fun s y hy => hoff s y (hy.trans_le (min_le_left _ _)), fun s s' y y' hy hy' h => ?_⟩
  obtain ⟨h1, h2⟩ := hinj s s' y y' (hy.trans_le (min_le_left _ _))
    (hy'.trans_le (min_le_left _ _)) h
  exact ⟨h1.symm, h2⟩

end Skein.Punctured
