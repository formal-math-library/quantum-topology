/-
Widening a flat strip of a family of bands inside a coordinate ball.
-/
import Canon.Skein.Module
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Skein.GridAnalysis
import Canon.Lemmas.Skein.WideStrip.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Widening a flat strip of a family of bands

A family of bands `b i : ℝ × ℝ → M` (`Skein.IsBandFamily`) is only constrained on the closed
strips `ℝ × [-1, 1]`, which sweep out the annuli of a framed link; off the strips the maps are
merely smooth and periodic.  When a piece of a band is the flat strip `(t, s) ↦ (t, s / 4, 0)` of
an oriented coordinate ball `φ` for `|s| ≤ 1`, nothing is known of the band for `|s| > 1`.  This
file shows that the maps can be changed off the strips so that the band is the flat strip on a
wider rectangle; this is what gluing another strip into the band needs, since the glued map has
to be smooth on the whole plane.

## Main results

* `Skein.IsBandFamily.of_eqOn_strip`: a family of smooth periodic maps which agrees with a
  family of bands on the closed strips is a family of bands.
* `Skein.exists_contMDiff_wide_strip`: the statement for one periodic map and a local
  diffeomorphism `φ` of `ℝ³` which is injective on the standard ball.
* `Skein.IsBandFamily.exists_wide_strip`: the statement for a family of bands and an oriented
  coordinate ball.

The proof inverts `φ` near the flat strip (`φ` is injective on a neighbourhood of the strip,
which is compact) and, in the coordinates of the ball, blends the band into the flat strip near
the two ends of the window `|t| ≤ 3`; the second variable of the band is clamped to a
neighbourhood of `[-1, 1]` on which the band stays in the image of that neighbourhood.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Strip

/-- The differential of a differentiable map of the plane at a point of the closed strip
`ℝ × [-1, 1]` is determined by the values of the map on the strip. -/
theorem mfderiv_eq_of_eqOn_strip {f g : ℝ × ℝ → M} (hf : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I f)
    (hg : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I g) (h : ∀ s t, |t| ≤ 1 → f (s, t) = g (s, t)) {s t : ℝ}
    (ht : |t| ≤ 1) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I f (s, t) = mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s, t) := by
  have hS : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (univ ×ˢ Icc (-1 : ℝ) 1) (s, t) := by
    rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
    exact (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (by norm_num))) _ ⟨mem_univ _, abs_le.1 ht⟩
  rw [← mfderivWithin_eq_mfderiv hS (hf _), ← mfderivWithin_eq_mfderiv hS (hg _)]
  exact mfderivWithin_congr (fun p hp => h p.1 p.2 (abs_le.2 hp.2)) (h s t ht)

/-- A family of smooth maps of the plane with period `1` in the first variable which agrees with
a family of bands on the closed strips `ℝ × [-1, 1]` is a family of bands. -/
theorem IsBandFamily.of_eqOn_strip {n : ℕ} {b b' : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b' i))
    (hper : ∀ i s t, b' i (s + 1, t) = b' i (s, t))
    (heq : ∀ i s t, |t| ≤ 1 → b' i (s, t) = b i (s, t)) : IsBandFamily I b' := by
  obtain ⟨h1, -, h3, h4, h5⟩ := hb
  refine ⟨hsm, hper, fun i s t ht => ?_, fun i j s t s' t' ht ht' h => ?_, fun i s t ht => ?_⟩
  · rw [mfderiv_eq_of_eqOn_strip ((hsm i).mdifferentiable (by simp))
      ((h1 i).mdifferentiable (by simp)) (heq i) ht]
    exact h3 i s t ht
  · rw [heq i s t ht, heq j s' t' ht'] at h
    exact h4 i j s t s' t' ht ht' h
  · rw [heq i s t ht]
    exact h5 i s t ht

end Strip

section Cutoff

/-- A smooth clamp: for `η > 0` there is a smooth function of a real variable which is the
identity on `[-1, 1]` and takes all its values in the open interval from `-(1 + η)` to
`1 + η`. -/
theorem exists_contDiff_stripClamp {η : ℝ} (hη : 0 < η) :
    ∃ κ : ℝ → ℝ, ContDiff ℝ ∞ κ ∧ (∀ s, |s| ≤ 1 → κ s = s) ∧ ∀ s, |κ s| < 1 + η := by
  have ha : 0 < (1 + η) ^ 2 - 1 := by nlinarith
  refine ⟨fun s => s * Real.smoothTransition (((1 + η) ^ 2 - s ^ 2) / ((1 + η) ^ 2 - 1)), ?_,
    fun s hs => ?_, fun s => ?_⟩
  · exact contDiff_id.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_id.pow 2)).div_const _))
  · have h1 : s ^ 2 ≤ 1 := by
      have := abs_le.1 hs
      nlinarith
    dsimp only
    rw [Real.smoothTransition.one_of_one_le ((one_le_div ha).2 (by linarith)), mul_one]
  · dsimp only
    rcases lt_or_ge |s| (1 + η) with h | h
    · rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      calc |s| * Real.smoothTransition _ ≤ |s| * 1 :=
            mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) (abs_nonneg s)
        _ < 1 + η := by rwa [mul_one]
    · have h1 : (1 + η) ^ 2 ≤ s ^ 2 := by
        rw [← sq_abs s]
        exact pow_le_pow_left₀ (by linarith) h 2
      rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le),
        mul_zero, abs_zero]
      linarith

/-- A smooth function of a real variable which vanishes on `[-5/2, 5/2]` and is `1` outside the
open interval from `-11/4` to `11/4`. -/
theorem exists_contDiff_windowCutoff :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t, |t| ≤ 5 / 2 → χ t = 0) ∧ ∀ t, 11 / 4 ≤ |t| → χ t = 1 := by
  refine ⟨fun t => Real.smoothTransition ((16 * t ^ 2 - 100) / 21), ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · exact Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const).div_const _)
  · have h1 : t ^ 2 ≤ 25 / 4 := by
      have := abs_le.1 ht
      nlinarith
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  · have h1 : 121 / 16 ≤ t ^ 2 := by
      rw [← sq_abs t]
      nlinarith
    exact Real.smoothTransition.one_of_one_le (by linarith)

end Cutoff

section Wide

/-- The flat strip `(t, s) ↦ (t, s / 4, 0)` of `ℝ³` is smooth. -/
theorem contDiff_flat :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => (!₂[p.1, p.2 / 4, 0] : EuclideanSpace ℝ (Fin 3)) := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · simpa using contDiff_fst
  · simpa using contDiff_snd.div_const (4 : ℝ)
  · simpa using contDiff_const

/-- The flat strip `(t, s) ↦ (t, s / 4, 0)` maps the rectangle `[-3, 3] × [-1, 1]` into the
standard ball. -/
theorem flat_mem_standardBall {t s : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3) (hs : s ∈ Icc (-1 : ℝ) 1) :
    (!₂[t, s / 4, 0] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := by
  intro k
  fin_cases k
  · simpa [abs_le] using ht
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2]
  · simp

/-- **Widening a flat strip of a periodic map.**  Let `φ` be a local diffeomorphism of `ℝ³` into
`M` which is injective on the standard ball, and let `β : ℝ × ℝ → M` be a smooth map with period
`1` in the first variable which, through `φ`, is the flat strip `(t, s) ↦ (t, s / 4, 0)` on the
rectangle `|t| ≤ 3`, `|s| ≤ 1`, up to an affine change `t ↦ t₀ + c t` and a sign `e` of the
variables.  Then `β` can be changed outside the closed strip `|s| ≤ 1` to a smooth map with
period `1` which is the flat strip for `|t| ≤ 5/2` and all `s`. -/
theorem exists_contMDiff_wide_strip [T2Space M] {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ) (hinj : InjOn φ standardBall)
    {β : ℝ × ℝ → M} (hβ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ β)
    (hper : ∀ τ s, β (τ + 1, s) = β (τ, s)) {t₀ c e : ℝ} (hc : c ≠ 0) (he : |e| = 1)
    (hs : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      β (t₀ + c * t, e * s) = φ !₂[t, s / 4, 0]) :
    ∃ β' : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ β' ∧ (∀ τ s, β' (τ + 1, s) = β' (τ, s)) ∧
      (∀ τ s, |s| ≤ 1 → β' (τ, s) = β (τ, s)) ∧
      ∀ t ∈ Icc (-5 / 2 : ℝ) (5 / 2), ∀ s : ℝ, β' (t₀ + c * t, e * s) = φ !₂[t, s / 4, 0] := by
  have hφc : Continuous φ := hφ.contMDiff.continuous
  have hee : e * e = 1 := by
    rcases (abs_eq zero_le_one).1 he with h | h <;> rw [h] <;> norm_num
  have hcpos : 0 < |c| := abs_pos.2 hc
  have hperZ : ∀ (k : ℤ) (τ s : ℝ), β (τ - k, s) = β (τ, s) := fun k τ s => by
    have h : Function.Periodic (fun τ : ℝ => β (τ, s)) 1 := fun τ => hper τ s
    simpa using h.sub_int_mul_eq k (x := τ)
  -- the window is shorter than a period
  have hc6 : 3 * |c| < 1 / 2 := by
    by_contra hcon
    have hcon' : 1 / 2 ≤ 3 * |c| := not_lt.1 hcon
    have hx : |1 / (2 * c)| ≤ 3 := by
      rw [abs_div, abs_one, abs_mul, abs_two, div_le_iff₀ (by positivity)]
      linarith
    have h1 : 1 / (2 * c) ∈ Icc (-3 : ℝ) 3 := abs_le.1 hx
    have h2 : -(1 / (2 * c)) ∈ Icc (-3 : ℝ) 3 := abs_le.1 (by rwa [abs_neg])
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
    have h3 := hs _ h1 0 h0
    have h4 := hs _ h2 0 h0
    have h5 : t₀ + c * (1 / (2 * c)) = t₀ + c * -(1 / (2 * c)) + 1 := by
      field_simp
      ring
    rw [h5, hper, h4] at h3
    have h6 := hinj (flat_mem_standardBall h2 h0) (flat_mem_standardBall h1 h0) h3
    have h7 : -(1 / (2 * c)) = 1 / (2 * c) := by
      have := congrFun (congrArg (WithLp.ofLp) h6) 0
      simpa using this
    have h8 : 1 / (2 * c) = 0 := by linarith
    have h9 : (1 : ℝ) / (2 * c) ≠ 0 := one_div_ne_zero (mul_ne_zero two_ne_zero hc)
    exact h9 h8
  -- a neighbourhood of the flat strip on which `φ` is injective, and the inverse of `φ` there
  have hflat : ContDiff ℝ ∞ fun p : ℝ × ℝ => (!₂[p.1, p.2 / 4, 0] : EuclideanSpace ℝ (Fin 3)) :=
    contDiff_flat
  obtain ⟨V, hVo, hKV, hVinj⟩ := (hinj.mono (s₁ := (fun p : ℝ × ℝ =>
      (!₂[p.1, p.2 / 4, 0] : EuclideanSpace ℝ (Fin 3))) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) (by
      rintro _ ⟨p, hp, rfl⟩
      exact flat_mem_standardBall hp.1 hp.2)).exists_isOpen_superset
    ((isCompact_Icc.prod isCompact_Icc).image hflat.continuous) (fun x _ => hφc.continuousAt)
    (fun x _ => by
      obtain ⟨Φ, hx, heq⟩ := hφ x
      exact ⟨Φ.source, Φ.open_source.mem_nhds hx, fun a ha b hb hab =>
        Φ.injOn ha hb (by rw [← heq ha, ← heq hb, hab])⟩)
  have hflatV : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      (!₂[t, s / 4, 0] : EuclideanSpace ℝ (Fin 3)) ∈ V := fun t ht s hs' =>
    hKV ⟨(t, s), ⟨ht, hs'⟩, rfl⟩
  have hϖl : ∀ x ∈ V, Function.invFunOn φ V (φ x) = x := fun x hx =>
    hVinj.leftInvOn_invFunOn hx
  have hϖr : ∀ y ∈ φ '' V, φ (Function.invFunOn φ V y) = y := fun y hy =>
    Function.invFunOn_eq hy
  have hϖsm : ∀ y ∈ φ '' V,
      ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (Function.invFunOn φ V) y := by
    rintro _ ⟨x, hx, rfl⟩
    exact contMDiffAt_invFunOn hVo hVinj hx (hφ x)
  have hφV : IsOpen (φ '' V) := hφ.isOpenMap V hVo
  -- the map `β` stays in the image of `V` near the window
  obtain ⟨η, hη, hηΩ⟩ := ((isCompact_Icc.prod isCompact_Icc).image
      (f := fun p : ℝ × ℝ => (t₀ + c * p.1, e * p.2)) (by fun_prop)).exists_thickening_subset_open
    (hφV.preimage hβ.continuous) (by
      rintro _ ⟨p, hp, rfl⟩
      show β _ ∈ φ '' V
      rw [hs p.1 hp.1 p.2 hp.2]
      exact mem_image_of_mem φ (hflatV _ hp.1 _ hp.2))
  have hΩ : ∀ τ s : ℝ, |τ - t₀| ≤ 3 * |c| → |s| < 1 + η → β (τ, s) ∈ φ '' V := by
    intro τ s hτ hs'
    obtain ⟨s', hs1, hs2⟩ : ∃ s', |s'| ≤ 1 ∧ |s - s'| < η := by
      rcases le_or_gt |s| 1 with h | h
      · exact ⟨s, h, by simpa using hη⟩
      · rcases le_or_gt 0 s with h0 | h0
        · rw [abs_of_nonneg h0] at h hs'
          exact ⟨1, by simp, by rw [abs_of_pos (by linarith)]; linarith⟩
        · rw [abs_of_neg h0] at h hs'
          exact ⟨-1, by simp, by rw [abs_of_neg (by linarith)]; linarith⟩
    apply hηΩ
    rw [Metric.mem_thickening_iff]
    refine ⟨(τ, s'), ⟨((τ - t₀) / c, e * s'), ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · show (τ - t₀) / c ∈ Icc (-3 : ℝ) 3
      rw [mem_Icc, ← abs_le, abs_div, div_le_iff₀ hcpos]
      exact hτ
    · show e * s' ∈ Icc (-1 : ℝ) 1
      rw [mem_Icc, ← abs_le, abs_mul, he, one_mul]
      exact hs1
    · refine Prod.ext ?_ ?_
      · show t₀ + c * ((τ - t₀) / c) = τ
        field_simp
        ring
      · show e * (e * s') = s'
        rw [← mul_assoc, hee, one_mul]
    · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
        max_eq_right (abs_nonneg _)]
      exact hs2
  obtain ⟨κ, hκsm, hκid, hκlt⟩ := exists_contDiff_stripClamp hη
  obtain ⟨χ, hχsm, hχ0, hχ1⟩ := exists_contDiff_windowCutoff
  -- the strip in the window, read in the coordinates of the ball: a blend of the flat strip
  -- and of `β`
  set P : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q =>
    (1 - χ ((q.1 - t₀) / c)) • (!₂[(q.1 - t₀) / c, e * q.2 / 4, 0] : EuclideanSpace ℝ (Fin 3)) +
      χ ((q.1 - t₀) / c) • Function.invFunOn φ V (β (q.1, κ q.2)) with hP
  have hPsm : ∀ q : ℝ × ℝ, |q.1 - t₀| ≤ 3 * |c| →
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun q => φ (P q)) q := by
    intro q hq
    have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Function.invFunOn φ V (β (q.1, κ q.2))) q := by
      have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (fun q : ℝ × ℝ => β (q.1, κ q.2)) :=
        hβ.comp (contDiff_fst.prodMk (hκsm.comp contDiff_snd)).contMDiff
      exact ((hϖsm _ (hΩ _ _ hq (hκlt _))).comp q h2.contMDiffAt).contDiffAt
    have h3 : ContDiff ℝ ∞ fun q : ℝ × ℝ => χ ((q.1 - t₀) / c) :=
      hχsm.comp ((contDiff_fst.sub contDiff_const).div_const c)
    have h4 : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
        (!₂[(q.1 - t₀) / c, e * q.2 / 4, 0] : EuclideanSpace ℝ (Fin 3)) :=
      hflat.comp (((contDiff_fst.sub contDiff_const).div_const c).prodMk
        (contDiff_const.mul contDiff_snd))
    have h5 : ContDiffAt ℝ ∞ P q :=
      ((contDiff_const.sub h3).smul h4).contDiffAt.add (h3.contDiffAt.smul h1)
    exact hφ.contMDiff.contMDiffAt.comp q h5.contMDiffAt
  -- where the blend is `β`
  have hP1 : ∀ τ s : ℝ, |τ - t₀| ≤ 3 * |c| → 11 / 4 * |c| ≤ |τ - t₀| →
      φ (P (τ, s)) = β (τ, κ s) := by
    intro τ s h1 h2
    have h3 : χ ((τ - t₀) / c) = 1 := by
      apply hχ1
      rw [abs_div, le_div_iff₀ hcpos]
      exact h2
    simp only [hP, h3, sub_self, zero_smul, one_smul, zero_add]
    exact hϖr _ (hΩ _ _ h1 (hκlt _))
  have hP2 : ∀ τ s : ℝ, |τ - t₀| ≤ 3 * |c| → |s| ≤ 1 → φ (P (τ, s)) = β (τ, s) := by
    intro τ s h1 h2
    have h3 : (τ - t₀) / c ∈ Icc (-3 : ℝ) 3 := by
      rw [mem_Icc, ← abs_le, abs_div, div_le_iff₀ hcpos]
      exact h1
    have h4 : e * s ∈ Icc (-1 : ℝ) 1 := by
      rw [mem_Icc, ← abs_le, abs_mul, he, one_mul]
      exact h2
    have h5 : β (τ, s) = φ !₂[(τ - t₀) / c, e * s / 4, 0] := by
      rw [← hs _ h3 _ h4]
      congr 2
      · field_simp
        ring
      · rw [← mul_assoc, hee, one_mul]
    simp only [hP, hκid s h2]
    rw [h5, hϖl _ (hflatV _ h3 _ h4), ← add_smul, sub_add_cancel, one_smul]
  have hP3 : ∀ t : ℝ, |t| ≤ 5 / 2 → ∀ s : ℝ,
      φ (P (t₀ + c * t, e * s)) = φ !₂[t, s / 4, 0] := by
    intro t ht s
    have h1 : (t₀ + c * t - t₀) / c = t := by
      field_simp
      ring
    have h2 : e * (e * s) = s := by rw [← mul_assoc, hee, one_mul]
    simp only [hP, h1, hχ0 t ht, h2, sub_zero, one_smul, zero_smul, add_zero]
  -- the new map: the blend over the window, repeated with period `1`, and `β` with its
  -- second variable clamped elsewhere
  refine ⟨fun q => if |q.1 - round (q.1 - t₀) - t₀| < 3 * |c| then
    φ (P (q.1 - round (q.1 - t₀), q.2)) else β (q.1, κ q.2), ?_, fun τ s => ?_,
    fun τ s hs' => ?_, fun t ht s => ?_⟩
  · intro q
    by_cases hq : |q.1 - round (q.1 - t₀) - t₀| < 3 * |c|
    · -- near a point over the window, the new map is a translate of the blend
      have hT : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
          (fun q' : ℝ × ℝ => (q'.1 - (round (q.1 - t₀) : ℝ), q'.2)) :=
        ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contMDiff
      have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞
          (fun q' : ℝ × ℝ => φ (P (q'.1 - round (q.1 - t₀), q'.2))) q :=
        ContMDiffAt.comp (g := fun q => φ (P q)) q
          (hPsm (q.1 - round (q.1 - t₀), q.2) hq.le) hT.contMDiffAt
      refine h1.congr_of_eventuallyEq ?_
      have h2 : ∀ᶠ q' : ℝ × ℝ in 𝓝 q, |q'.1 - round (q.1 - t₀) - t₀| < 3 * |c| :=
        (continuous_abs.comp ((continuous_fst.sub continuous_const).sub
          continuous_const)).continuousAt.eventually_lt continuousAt_const hq
      filter_upwards [h2] with q' hq'
      have h3 : round (q'.1 - t₀) = round (q.1 - t₀) := by
        apply round_eq_of_abs_sub_lt
        have : q'.1 - t₀ - (round (q.1 - t₀) : ℝ) = q'.1 - round (q.1 - t₀) - t₀ := by ring
        rw [this]
        linarith
      simp only [h3, hq', if_true]
    · -- away from the window, the new map is `β` with its second variable clamped
      have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun q' : ℝ × ℝ => β (q'.1, κ q'.2)) q :=
        (hβ.comp (contDiff_fst.prodMk (hκsm.comp contDiff_snd)).contMDiff).contMDiffAt
      refine h1.congr_of_eventuallyEq ?_
      have h2 : ∀ᶠ q' : ℝ × ℝ in 𝓝 q, |q'.1 - q.1| < |c| / 4 := by
        have h0 : |q.1 - q.1| < |c| / 4 := by
          rw [sub_self, abs_zero]
          positivity
        exact (continuous_abs.comp (continuous_fst.sub continuous_const)).continuousAt.eventually_lt
          continuousAt_const h0
      filter_upwards [h2] with q' hq'
      by_cases hq2 : |q'.1 - round (q'.1 - t₀) - t₀| < 3 * |c|
      · simp only [hq2, if_true]
        have h3 : 3 * |c| ≤ |q.1 - t₀ - round (q'.1 - t₀)| := by
          have h4 := round_le (q.1 - t₀) (round (q'.1 - t₀))
          have h5 : q.1 - t₀ - (round (q.1 - t₀) : ℝ) = q.1 - round (q.1 - t₀) - t₀ := by ring
          rw [h5] at h4
          exact (not_lt.1 hq).trans h4
        have h6 : 11 / 4 * |c| ≤ |q'.1 - round (q'.1 - t₀) - t₀| := by
          have h7 : q.1 - t₀ - (round (q'.1 - t₀) : ℝ) =
              (q'.1 - round (q'.1 - t₀) - t₀) - (q'.1 - q.1) := by ring
          rw [h7] at h3
          have h8 := abs_sub (q'.1 - round (q'.1 - t₀) - t₀) (q'.1 - q.1)
          linarith
        rw [hP1 _ _ hq2.le h6, hperZ]
      · simp only [hq2, if_false]
  · -- period `1`
    have h1 : τ + 1 - t₀ = τ - t₀ + 1 := by ring
    have h2 : τ + 1 - ((round (τ - t₀) + 1 : ℤ) : ℝ) = τ - round (τ - t₀) := by
      push_cast
      ring
    simp only [h1, round_add_one, h2, hper]
  · -- nothing changes on the closed strip
    by_cases hq : |τ - round (τ - t₀) - t₀| < 3 * |c|
    · simp only [hq, if_true]
      rw [hP2 _ _ hq.le hs', hperZ]
    · simp only [hq, if_false, hκid s hs']
  · -- the flat strip over the middle of the window
    have h1 : |c * t| ≤ 5 / 2 * |c| := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith [ht.1], ht.2⟩) (abs_nonneg c)
    have h2 : round (t₀ + c * t - t₀) = 0 := by
      apply round_eq_of_abs_sub_lt
      have : t₀ + c * t - t₀ - ((0 : ℤ) : ℝ) = c * t := by
        push_cast
        ring
      rw [this]
      linarith
    have h3 : t₀ + c * t - ((0 : ℤ) : ℝ) = t₀ + c * t := by
      push_cast
      ring
    have h4 : |t₀ + c * t - t₀| < 3 * |c| := by
      have : t₀ + c * t - t₀ = c * t := by ring
      rw [this]
      linarith
    simp only [h2, h3, h4, if_true]
    exact hP3 t (abs_le.2 ⟨by linarith [ht.1], ht.2⟩) s

variable [IsManifold I ∞ M]

/-- **Widening a flat cross strip of a family of bands.**  Let `φ` be an oriented coordinate ball
of `M` and `b` a family of bands of which a lengthwise piece of the band `b i₀` is, through `φ`,
the flat strip `(t, s) ↦ (t, s / 4, 0)`, `|t| ≤ 3`, `|s| ≤ 1`.  Then there is a family of bands
`b'` with the same values as `b` on the closed strips `|s| ≤ 1`, so sweeping out the same
annuli, for which this holds on the wider rectangle `|t| ≤ 5/2`, `|s| ≤ 2`: the maps `b i`
are changed only off the annuli, where a family of bands is not constrained. -/
theorem IsBandFamily.exists_wide_strip [T2Space M] {o : Manifold.Orientation I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOrientedBall o φ) {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) {i₀ : Fin n} {t₀ c e : ℝ} (hc : c ≠ 0)
    (he : |e| = 1)
    (hs : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₀ (t₀ + c * t, e * s) = φ !₂[t, s / 4, 0]) :
    ∃ b' : Fin n → ℝ × ℝ → M, IsBandFamily I b' ∧
      (∀ i τ s, |s| ≤ 1 → b' i (τ, s) = b i (τ, s)) ∧
      ∀ t ∈ Icc (-5 / 2 : ℝ) (5 / 2), ∀ s ∈ Icc (-2 : ℝ) 2,
        b' i₀ (t₀ + c * t, e * s) = φ !₂[t, s / 4, 0] := by
  obtain ⟨h1, h2, h3⟩ := hφ
  -- the differential of `φ` is invertible, so `M` has finite dimension and `φ` is a local
  -- diffeomorphism
  obtain ⟨B, -, -⟩ := h2 0
  have B' : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] E := B
  have : FiniteDimensional ℝ E := B'.finiteDimensional
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ := fun x => by
    obtain ⟨A, hA, -⟩ := h2 x
    have hbij : Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ x) := by
      have : ⇑(mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ x) = ⇑A := funext fun v => (hA v).symm
      rw [this]
      exact A.bijective
    exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => h1.contMDiffAt) hbij
  obtain ⟨β', hsm, hper, heq, hwide⟩ :=
    exists_contMDiff_wide_strip hloc h3 (hb.1 i₀) (hb.2.1 i₀) hc he hs
  refine ⟨Function.update b i₀ β', ?_, fun i τ s hs' => ?_, fun t ht s _ => ?_⟩
  · refine hb.of_eqOn_strip (fun i => ?_) (fun i τ s => ?_) fun i τ s hs' => ?_
    · rcases eq_or_ne i i₀ with rfl | hi
      · rw [Function.update_self]
        exact hsm
      · rw [Function.update_of_ne hi]
        exact hb.1 i
    · rcases eq_or_ne i i₀ with rfl | hi
      · rw [Function.update_self]
        exact hper τ s
      · rw [Function.update_of_ne hi]
        exact hb.2.1 i τ s
    · rcases eq_or_ne i i₀ with rfl | hi
      · rw [Function.update_self]
        exact heq τ s hs'
      · rw [Function.update_of_ne hi]
  · rcases eq_or_ne i i₀ with rfl | hi
    · rw [Function.update_self]
      exact heq τ s hs'
    · rw [Function.update_of_ne hi]
  · rw [Function.update_self]
    exact hwide t ht s

end Wide

end Skein
