/-
Straightening a band germ in windows along its core.
-/
import Canon.Lemmas.Skein.Transparency.WindowFill
import Canon.Lemmas.Skein.WideStrip
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Straightening a band in windows

Let a family `g z` of band germs have its core, in finitely many windows, on lines parallel to
the first axis of a chart `φ j ∘ L`, where `L : ℝ × ℂ ≃ E3` names the axis and the transverse
plane.  Then the germs can be deformed, keeping the cores and immersion along them, to germs
which in every window are the flat strips of width `1/4` in the real direction of the transverse
plane.  The transverse component of the velocity across the band is first made constant by
contracting the window to its centre and then turned to `1/4` by the exponential.

## Main definitions and results

* `Skein.KCF.zClamp`: the clamp of the time coordinate to `[-8, 8]`.
* `Skein.KCF.exists_straightBand`: the deformation.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter
open Skein.StripSurgery (coord clamp contDiff_clamp clamp_of_abs_le abs_clamp_le mul_coord)

noncomputable section

namespace Skein.KCF

/-- Euclidean space of three coordinates. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A smooth map of the line into `[-8, 8]` which is the identity on `[-6, 6]`. -/
def zClamp (z : ℝ) : ℝ := 4 * clamp (z / 4)

/-- The clamp is smooth. -/
theorem contDiff_zClamp : ContDiff ℝ ∞ zClamp :=
  contDiff_const.mul (contDiff_clamp.comp (contDiff_id.div_const _))

/-- The clamp takes values in `[-8, 8]`. -/
theorem abs_zClamp_le (z : ℝ) : |zClamp z| ≤ 8 := by
  rw [zClamp, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith [abs_clamp_le (z / 4)]

/-- The clamp is the identity on `[-6, 6]`. -/
theorem zClamp_of_abs_le {z : ℝ} (h : |z| ≤ 6) : zClamp z = z := by
  rw [zClamp, clamp_of_abs_le]
  · ring
  · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **Straightening a band in windows.** -/
theorem exists_straightBand [T2Space M] [FiniteDimensional ℝ E] {J : Type*} [Finite J]
    {g : ℝ → ℝ × ℝ → M}
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => g p.1 p.2)
    (hper : ∀ z τ t, g z (τ + 1, t) = g z (τ, t)) {φ : J → E3 → M}
    (hφ : ∀ j, ContMDiff 𝓘(ℝ, E3) I ∞ (φ j)) (hφinj : ∀ j, Injective (φ j))
    (hφb : ∀ j q, Bijective (mfderiv 𝓘(ℝ, E3) I (φ j) q)) {s c : J → ℝ}
    (hc : ∀ j, c j ≠ 0) (hsmall : ∀ j, 16 * |c j| < 1)
    (hdisj : ∀ j j' τ, |coord (s j) (c j) τ| < 7 → |coord (s j') (c j') τ| < 7 → j = j')
    (L : (ℝ × ℂ) ≃L[ℝ] E3) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hcore : ∀ z j x, |z| ≤ 8 → |x| ≤ 8 →
      g z (s j + c j * x, 0) = φ j (L (x, (h z : ℂ) * Complex.I)))
    (himm : ∀ z τ, |z| ≤ 8 → Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g z) (τ, 0))) :
    ∃ F : ℝ → ℝ → ℝ × ℝ → M,
      ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ℝ × ℝ) I ∞ (fun q : (ℝ × ℝ) × ℝ × ℝ => F q.1.1 q.1.2 q.2) ∧
      (∀ u z τ t, F u z (τ + 1, t) = F u z (τ, t)) ∧
      (∀ u z τ, F u z (τ, 0) = g (zClamp z) (τ, 0)) ∧
      (∀ u z τ, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (F u z) (τ, 0))) ∧
      (∃ η : ℝ, 0 < η ∧ ∀ z τ t, |t| ≤ η → F 0 z (τ, t) = g (zClamp z) (τ, t)) ∧
      ∀ z j τ t, |coord (s j) (c j) τ| ≤ 5 → F 1 z (τ, t) =
        φ j (L (coord (s j) (c j) τ, (h (zClamp z) : ℂ) * Complex.I + ((t / 4 : ℝ) : ℂ))) := by
  -- a width of the bands which keeps them in the charts over the windows
  have hloc : ∀ j, IsLocalDiffeomorph 𝓘(ℝ, E3) I ∞ (φ j) := fun j q =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun _ => (hφ j).contMDiffAt)
      (hφb j q)
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j, ∀ p ∈ Icc (-8 : ℝ) 8 ×ˢ Icc (-(15 / 2) : ℝ) (15 / 2),
      g p.1 (s j + c j * p.2, t) ∈ range (φ j) := by
    refine eventually_all.2 fun j => IsCompact.eventually_forall_of_forall_eventually
      (isCompact_Icc.prod isCompact_Icc) fun p hp => ?_
    have hm : Continuous fun w : ℝ × ℝ × ℝ => g w.2.1 (s j + c j * w.2.2, w.1) :=
      hg.continuous.comp (by fun_prop :
        Continuous fun w : ℝ × ℝ × ℝ => (w.2.1, s j + c j * w.2.2, w.1))
    refine ((hloc j).isOpenMap.isOpen_range.preimage hm).mem_nhds ?_
    show g p.1 (s j + c j * p.2, 0) ∈ range (φ j)
    rw [hcore p.1 j p.2 (abs_le.2 hp.1) ((abs_le.2 hp.2).trans (by norm_num))]
    exact mem_range_self _
  obtain ⟨η₀, hη₀, hη⟩ := Metric.eventually_nhds_iff.1 hev
  set η : ℝ := η₀ / 4 with hηdef
  have hηpos : 0 < η := by positivity
  set κ : ℝ → ℝ := fun t => η * clamp (t / η) with hκdef
  have hκ : ContDiff ℝ ∞ κ := contDiff_const.mul (contDiff_clamp.comp (contDiff_id.div_const _))
  have hκle : ∀ t, |κ t| ≤ 2 * η := fun t => by
    rw [hκdef]; dsimp only
    rw [abs_mul, abs_of_pos hηpos, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_clamp_le _) hηpos.le
  have hκid : ∀ t, |t| ≤ η → κ t = t := fun t ht => by
    rw [hκdef]; dsimp only
    rw [clamp_of_abs_le, mul_div_cancel₀ _ hηpos.ne']
    rw [abs_div, abs_of_pos hηpos, div_le_iff₀ hηpos]
    linarith
  have hκev : κ =ᶠ[𝓝 0] id := by
    filter_upwards [(continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually
      (eventually_lt_nhds hηpos)] with t ht
    exact hκid t ht.le
  have hκ0 : κ 0 = 0 := hκid 0 (by simpa using hηpos.le)
  -- the given band, made thin
  set f : (ℝ × ℝ) × ℝ × ℝ → M := fun q => g (zClamp q.1.2) (q.2.1, κ q.2.2) with hfdef
  have hf : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ℝ × ℝ) I ∞ f :=
    hg.comp ((contDiff_zClamp.comp (contDiff_snd.comp contDiff_fst)).prodMk
      ((contDiff_fst.comp contDiff_snd).prodMk
        (hκ.comp (contDiff_snd.comp contDiff_snd)))).contMDiff
  -- the band in the coordinates of a window
  set G : J → ℝ × ℝ × ℝ → ℝ × ℂ := fun j p =>
    L.symm (invFunOn (φ j) univ (g (zClamp p.1) (s j + c j * p.2.1, κ p.2.2))) with hGdef
  have hin : ∀ j (p : ℝ × ℝ × ℝ), |p.2.1| ≤ 15 / 2 →
      g (zClamp p.1) (s j + c j * p.2.1, κ p.2.2) ∈ range (φ j) := fun j p hp => by
    refine hη ?_ j (zClamp p.1, p.2.1) ⟨abs_le.1 (abs_zClamp_le _), abs_le.1 hp⟩
    rw [Real.dist_eq, sub_zero]
    linarith [hκle p.2.2]
  have hGφ : ∀ j (p : ℝ × ℝ × ℝ), |p.2.1| ≤ 15 / 2 →
      φ j (L (G j p)) = g (zClamp p.1) (s j + c j * p.2.1, κ p.2.2) := fun j p hp => by
    obtain ⟨q, hq⟩ := hin j p hp
    simp only [hGdef, ContinuousLinearEquiv.apply_symm_apply]
    exact Function.invFunOn_eq ⟨q, mem_univ _, hq⟩
  have hGsm : ∀ j (p : ℝ × ℝ × ℝ), |p.2.1| < 15 / 2 → ContDiffAt ℝ ∞ (G j) p := by
    intro j p hp
    obtain ⟨q, hq⟩ := hin j p hp.le
    have h1 : ContMDiffAt I 𝓘(ℝ, E3) ∞ (invFunOn (φ j) univ)
        (g (zClamp p.1) (s j + c j * p.2.1, κ p.2.2)) := by
      rw [← hq]
      have hl : IsLocalDiffeomorphAt 𝓘(ℝ, E3) I ∞ (φ j) q := hloc j q
      refine hl.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source] with y hy
      have e1 : φ j (hl.localInverse y) = y := hl.localInverse_right_inv hy
      have e2 : φ j (invFunOn (φ j) univ y) = y := Function.invFunOn_eq ⟨_, mem_univ _, e1⟩
      exact hφinj j (e2.trans e1.symm)
    have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞
        fun p : ℝ × ℝ × ℝ => g (zClamp p.1) (s j + c j * p.2.1, κ p.2.2) :=
      hg.comp ((contDiff_zClamp.comp contDiff_fst).prodMk
        ((contDiff_const.add (contDiff_const.mul (contDiff_fst.comp contDiff_snd))).prodMk
          (hκ.comp (contDiff_snd.comp contDiff_snd)))).contMDiff
    exact L.symm.contDiff.contDiffAt.comp p
      (contMDiffAt_iff_contDiffAt.1 (h1.comp p h2.contMDiffAt))
  have hG0 : ∀ j z x, |x| ≤ 15 / 2 →
      G j (z, x, 0) = (x, (h (zClamp z) : ℂ) * Complex.I) := fun j z x hx => by
    have h1 := hGφ j (z, x, 0) hx
    dsimp only at h1
    rw [hκ0, hcore _ j x (abs_zClamp_le z) (by linarith)] at h1
    exact L.injective (hφinj j h1)
  clear hGdef
  clear_value G
  -- the transverse velocity across the band
  set B : J → ℝ × ℝ → ℝ × ℂ := fun j p => fderiv ℝ (G j) (p.1, p.2, 0) (0, 0, 1) with hBdef
  set w : J → ℝ × ℝ → ℂ := fun j p => (B j p).2 with hwdef
  have hBsm : ∀ j (p : ℝ × ℝ), |p.2| < 15 / 2 → ContDiffAt ℝ ∞ (B j) p := by
    intro j p hp
    have h1 : ContDiffAt ℝ ∞ (fderiv ℝ (G j)) (p.1, p.2, 0) :=
      (hGsm j (p.1, p.2, 0) hp).fderiv_right (by simp)
    have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => ((p.1, p.2, 0) : ℝ × ℝ × ℝ)) p :=
      (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffAt
    exact (h1.comp p h2).clm_apply contDiffAt_const
  have hslice : ∀ j z x, |x| < 15 / 2 →
      HasFDerivAt (fun q : ℝ × ℝ => G j (z, q))
        ((fderiv ℝ (G j) (z, x, 0)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) (x, 0) ∧
      fderiv ℝ (G j) (z, x, 0) (0, 1, 0) = (1, 0) := by
    intro j z x hx
    have hd : HasFDerivAt (G j) (fderiv ℝ (G j) (z, x, 0)) (z, x, 0) :=
      ((hGsm j (z, x, 0) hx).differentiableAt (by simp)).hasFDerivAt
    refine ⟨hd.comp (x, 0) ((hasFDerivAt_const z _).prodMk (hasFDerivAt_id _)), ?_⟩
    have h1 : HasDerivAt (fun y : ℝ => ((z, y, 0) : ℝ × ℝ × ℝ)) (0, 1, 0) x :=
      (hasDerivAt_const x z).prodMk ((hasDerivAt_id x).prodMk (hasDerivAt_const x (0 : ℝ)))
    have h2 : HasDerivAt (fun y : ℝ => G j (z, y, 0)) (fderiv ℝ (G j) (z, x, 0) (0, 1, 0)) x :=
      hd.comp_hasDerivAt x h1
    have h3 : HasDerivAt (fun y : ℝ => ((y, (h (zClamp z) : ℂ) * Complex.I) : ℝ × ℂ)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x _)
    refine h2.unique (h3.congr_of_eventuallyEq ?_)
    filter_upwards [(continuous_abs.tendsto x).eventually (eventually_lt_nhds hx)] with y hy
    exact hG0 j z y hy.le
  have hwne : ∀ j z x, |x| < 15 / 2 → w j (z, x) ≠ 0 := by
    intro j z x hx hw0
    obtain ⟨hsl, hfx⟩ := hslice j z x hx
    set D := (fderiv ℝ (G j) (z, x, 0)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) with hDdef
    -- the band in the window coordinates is immersed
    set A : ℝ × ℝ → ℝ × ℝ := fun q => (s j + c j * q.1, κ q.2) with hAdef
    have hAd : HasFDerivAt A ((c j • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) (x, 0) := by
      refine ((hasFDerivAt_fst.const_mul (c j)).const_add (s j)).prodMk ?_
      have hk : HasDerivAt κ 1 0 := (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq hκev
      exact (HasDerivAt.comp_hasFDerivAt (x := (x, (0 : ℝ))) (f := Prod.snd) hk hasFDerivAt_snd).congr_fderiv (by simp)
    have hA0 : A (x, 0) = (s j + c j * x, 0) := by simp [hAdef, hκ0]
    have hgd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (g (zClamp z)) (A (x, 0)) :=
      (hg.comp (contDiff_const.prodMk contDiff_id).contMDiff).mdifferentiableAt (by simp)
    have hK := (hgd.hasMFDerivAt.comp (x, (0 : ℝ)) hAd.hasMFDerivAt)
    have hψd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) I (fun y => φ j (L y)) (G j (z, x, 0)) :=
      ((hφ j).comp L.contDiff.contMDiff).mdifferentiableAt (by simp)
    have hS : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℂ) (fun q : ℝ × ℝ => G j (z, q)) (x, 0) D :=
      hsl.hasMFDerivAt
    have hK' := hψd.hasMFDerivAt.comp (x, (0 : ℝ)) hS
    have heq : (g (zClamp z) ∘ A) =ᶠ[𝓝 (x, 0)]
        ((fun y => φ j (L y)) ∘ fun q : ℝ × ℝ => G j (z, q)) := by
      have hq : ∀ᶠ q : ℝ × ℝ in 𝓝 (x, 0), |q.1| < 15 / 2 :=
        (continuous_fst.abs.tendsto (x, 0)).eventually (eventually_lt_nhds hx)
      filter_upwards [hq] with q hq
      exact (hGφ j (z, q) hq.le).symm
    have hder := hasMFDerivAt_unique (hK'.congr_of_eventuallyEq heq) hK
    have hker : D (-(B j (z, x)).1, 1) = 0 := by
      have e1 : D (-(B j (z, x)).1, 1) =
          (-(B j (z, x)).1) • fderiv ℝ (G j) (z, x, 0) (0, 1, 0) + B j (z, x) := by
        rw [hBdef, hDdef]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
        rw [← map_smul, ← map_add]
        congr 1
        simp
      rw [e1, hfx]
      refine Prod.ext (by simp) ?_
      show (-(B j (z, x)).1) • (0 : ℂ) + (B j (z, x)).2 = 0
      rw [smul_zero, zero_add]
      exact hw0
    have h0 := DFunLike.congr_fun hder (-(B j (z, x)).1, (1 : ℝ))
    have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ) I (g (zClamp z)) (s j + c j * x, 0)
        (c j * (-(B j (z, x)).1), (1 : ℝ)) = 0 := by
      rw [← hA0]
      refine h0.symm.trans ?_
      show (mfderiv 𝓘(ℝ, ℝ × ℂ) I (fun y => φ j (L y)) (G j (z, x, 0)))
        (D (-(B j (z, x)).1, 1)) = 0
      rw [hker]
      exact map_zero _
    have := (himm _ (s j + c j * x) (abs_zClamp_le z)) (h1.trans (map_zero _).symm)
    exact one_ne_zero (congrArg Prod.snd this)
  -- the profile and the deformation
  set χ : ℝ → ℝ := fun x => Real.smoothTransition (36 - x * x) with hχdef
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.mul contDiff_id))
  set lam : ℝ → ℝ → ℝ := fun u x => Real.smoothTransition u * χ x with hlamdef
  have hlam : ∀ u x, lam u x ∈ Icc (0 : ℝ) 1 := fun u x =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  set W : J → ℝ → ℝ → ℝ → ℂ := fun j u z x =>
    Complex.exp ((lam u x : ℂ) * Complex.log ((1 / 4 : ℂ) / w j (0, 0))) *
      w j (z * (1 - lam u x), x * (1 - lam u x)) with hWdef
  set S : J → (ℝ × ℝ) × ℝ × ℝ → ℝ × ℂ := fun j q =>
    (1 - lam q.1.1 q.2.1) • (G j (q.1.2, q.2) - (q.2.1, (h (zClamp q.1.2) : ℂ) * Complex.I)
        - q.2.2 • ((0 : ℝ), w j (q.1.2, q.2.1))) +
      (q.2.1, (h (zClamp q.1.2) : ℂ) * Complex.I) +
      q.2.2 • ((0 : ℝ), W j q.1.1 q.1.2 q.2.1) with hSdef
  have hshrink : ∀ u x : ℝ, |x * (1 - lam u x)| ≤ |x| := fun u x => by
    rw [abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩) <;>
      linarith [(hlam u x).1, (hlam u x).2]
  have hSsm : ∀ j (q : (ℝ × ℝ) × ℝ × ℝ), |q.2.1| < 15 / 2 → ContDiffAt ℝ ∞ (S j) q := by
    intro j q hq
    have l1 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ × ℝ => lam q.1.1 q.2.1 :=
      (Real.smoothTransition.contDiff.comp (contDiff_fst.comp contDiff_fst)).mul
        (hχ.comp (contDiff_fst.comp contDiff_snd))
    have z1 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ × ℝ => q.1.2 := contDiff_snd.comp contDiff_fst
    have x1 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ × ℝ => q.2.1 := contDiff_fst.comp contDiff_snd
    have t1 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ × ℝ => q.2.2 := contDiff_snd.comp contDiff_snd
    have hI : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ × ℝ =>
        ((q.2.1, (h (zClamp q.1.2) : ℂ) * Complex.I) : ℝ × ℂ) :=
      x1.prodMk ((Complex.ofRealCLM.contDiff.comp
        (hh.comp (contDiff_zClamp.comp z1))).mul contDiff_const)
    have hGq : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℝ × ℝ => G j (q.1.2, q.2)) q :=
      (hGsm j (q.1.2, q.2) hq).comp q (z1.prodMk contDiff_snd).contDiffAt
    have hw1 : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℝ × ℝ => w j (q.1.2, q.2.1)) q :=
      ContDiffAt.snd (f := fun q : (ℝ × ℝ) × ℝ × ℝ => B j (q.1.2, q.2.1))
        ((hBsm j (q.1.2, q.2.1) hq).comp (f := fun q : (ℝ × ℝ) × ℝ × ℝ => (q.1.2, q.2.1)) q
          (z1.prodMk x1).contDiffAt)
    have hw2 : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℝ × ℝ =>
        w j (q.1.2 * (1 - lam q.1.1 q.2.1), q.2.1 * (1 - lam q.1.1 q.2.1))) q :=
      ContDiffAt.snd (f := fun q : (ℝ × ℝ) × ℝ × ℝ =>
          B j (q.1.2 * (1 - lam q.1.1 q.2.1), q.2.1 * (1 - lam q.1.1 q.2.1)))
        ((hBsm j (q.1.2 * (1 - lam q.1.1 q.2.1), q.2.1 * (1 - lam q.1.1 q.2.1))
          ((hshrink _ _).trans_lt hq)).comp (f := fun q : (ℝ × ℝ) × ℝ × ℝ =>
            (q.1.2 * (1 - lam q.1.1 q.2.1), q.2.1 * (1 - lam q.1.1 q.2.1))) q
          ((z1.mul (contDiff_const.sub l1)).prodMk
            (x1.mul (contDiff_const.sub l1))).contDiffAt)
    have hW : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℝ × ℝ => W j q.1.1 q.1.2 q.2.1) q :=
      ((Complex.ofRealCLM.contDiff.comp l1).mul contDiff_const).cexp.contDiffAt.mul hw2
    exact (((contDiffAt_const.sub l1.contDiffAt).smul ((hGq.sub hI.contDiffAt).sub
      (t1.contDiffAt.smul (contDiffAt_const.prodMk hw1)))).add hI.contDiffAt).add
      (t1.contDiffAt.smul (contDiffAt_const.prodMk hW))
  have hS0 : ∀ j u z x, |x| ≤ 15 / 2 →
      S j ((u, z), x, 0) = (x, (h (zClamp z) : ℂ) * Complex.I) := fun j u z x hx => by
    simp only [hSdef]
    rw [hG0 j z x hx]
    simp
  have hlam0 : ∀ u x : ℝ, 6 ≤ |x| → lam u x = 0 := fun u x hx => by
    rw [hlamdef]; dsimp only
    rw [hχdef]; dsimp only
    rw [Real.smoothTransition.zero_of_nonpos (x := 36 - x * x) (by nlinarith [abs_mul_abs_self x]),
      mul_zero]
  have hSfix : ∀ j u z x t, |x| ≤ 15 / 2 → lam u x = 0 → S j ((u, z), x, t) = G j (z, x, t) := by
    intro j u z x t hx h0
    simp only [hSdef, hWdef, h0]
    simp only [sub_zero, one_smul, mul_one, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      one_mul]
    abel
  set F : ℝ → ℝ → ℝ × ℝ → M := fun u z =>
    windowFill s c 7 (fun j q => φ j (L (S j ((u, z), q)))) (fun q => f ((u, z), q)) with hFdef
  have hsmall7 : ∀ j, 7 * |c j| < 1 / 2 := fun j => by linarith [hsmall j, abs_nonneg (c j)]
  refine ⟨F, ?_, fun u z τ t => ?_, fun u z τ => ?_, fun u z τ => ?_, ⟨η, hηpos, fun z τ t ht => ?_⟩,
    fun z j τ t hj => ?_⟩
  · refine contMDiff_windowFill (F := fun j q => φ j (L (S j q))) (f := f) (r' := 6)
      (by norm_num) hc hsmall7 hdisj (fun j x hx => ?_) hf (fun a τ t => hper _ τ _) ?_
    · exact ((hφ j).comp L.contDiff.contMDiff).contMDiffAt.comp x
        (contMDiffAt_iff_contDiffAt.2 (hSsm j x (by linarith)))
    · rintro j ⟨u, z⟩ x t hx hx'
      rw [hSfix j u z x t (by linarith) (hlam0 u x hx.le), hGφ j (z, x, t) (by linarith : |x| ≤ _)]
  · exact windowFill_add_one (f := fun q => f ((u, z), q)) hdisj (fun τ t => hper _ τ _) τ t
  · by_cases h7 : ∃ j, |coord (s j) (c j) τ| < 7
    · obtain ⟨j, hj⟩ := h7
      rw [hFdef]; dsimp only
      rw [windowFill_of_lt hdisj hj, hS0 j u z _ (by linarith),
        ← hcore _ j _ (abs_zClamp_le z) (by linarith)]
      have hper' : Function.Periodic (fun τ' : ℝ => g (zClamp z) (τ', 0)) 1 := fun τ' =>
        hper _ τ' 0
      have := (hper'.int_mul (round (τ - s j))) (s j + c j * coord (s j) (c j) τ)
      rw [mul_one, mul_coord (hc j)] at this
      exact this.symm
    · push Not at h7
      rw [hFdef]; dsimp only
      rw [windowFill_of_forall_le h7, hfdef]
      simp only [hκ0]
  · by_cases h7 : ∃ j, |coord (s j) (c j) τ| < 7
    · obtain ⟨j, hj⟩ := h7
      set x := coord (s j) (c j) τ with hx
      have hsd : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => S j ((u, z), q)) (x, 0) :=
        (hSsm j ((u, z), x, 0) (show |x| < 15 / 2 by linarith)).comp (x, (0 : ℝ))
          (contDiff_const.prodMk contDiff_id).contDiffAt
      set D := fderiv ℝ (fun q : ℝ × ℝ => S j ((u, z), q)) (x, 0) with hD
      have hDd : HasFDerivAt (fun q : ℝ × ℝ => S j ((u, z), q)) D (x, 0) :=
        (hsd.differentiableAt (by simp)).hasFDerivAt
      have hD1 : D (1, 0) = (1, 0) := by
        have h1 : HasDerivAt (fun y : ℝ => ((y, 0) : ℝ × ℝ)) (1, 0) x :=
          (hasDerivAt_id x).prodMk (hasDerivAt_const x (0 : ℝ))
        have h3 : HasDerivAt (fun y : ℝ => ((y, (h (zClamp z) : ℂ) * Complex.I) : ℝ × ℂ))
            (1, 0) x := (hasDerivAt_id x).prodMk (hasDerivAt_const x _)
        refine (hDd.comp_hasDerivAt x h1).unique (h3.congr_of_eventuallyEq ?_)
        filter_upwards [(continuous_abs.tendsto x).eventually
          (eventually_lt_nhds (show |x| < 15 / 2 by linarith))] with y hy
        exact hS0 j u z y hy.le
      have hD2 : (D (0, 1)).2 = W j u z x := by
        have h1 : HasDerivAt (fun t : ℝ => ((x, t) : ℝ × ℝ)) (0, 1) 0 :=
          (hasDerivAt_const (0 : ℝ) x).prodMk (hasDerivAt_id (0 : ℝ))
        have hGd : HasDerivAt (fun t : ℝ => G j (z, x, t)) (B j (z, x)) 0 :=
          ((hGsm j (z, x, 0) (show |x| < 15 / 2 by linarith)).differentiableAt
            (by simp)).hasFDerivAt.comp_hasDerivAt 0
              ((hasDerivAt_const (0 : ℝ) z).prodMk h1)
        have h4 := (((hGd.sub_const (x, (h (zClamp z) : ℂ) * Complex.I)).sub
          ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), w j (z, x)))).const_smul
            (1 - lam u x)).add_const (x, (h (zClamp z) : ℂ) * Complex.I) |>.add
          ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), W j u z x))
        have h5 := (hDd.comp_hasDerivAt 0 h1).unique h4
        rw [h5]
        simp [hwdef]
      have hWne : W j u z x ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _)
        (hwne j _ _ ((hshrink u x).trans_lt (by linarith)))
      have hDinj : Injective D := by
        refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
        have e1 : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by simp
        rw [e1, map_add, map_smul, map_smul, hD1] at hv
        have e2 := congrArg Prod.snd hv
        simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add, Prod.snd_zero, hD2] at e2
        have h2 : v.2 = 0 := (smul_eq_zero.1 e2).resolve_right hWne
        rw [h2] at hv
        have e3 := congrArg Prod.fst hv
        simp at e3
        exact Prod.ext e3 h2
      have hLd : HasFDerivAt (fun q : ℝ × ℝ => L (S j ((u, z), q)))
          ((L : ℝ × ℂ →L[ℝ] E3).comp D) (x, 0) :=
        (L : ℝ × ℂ →L[ℝ] E3).hasFDerivAt.comp (x, 0) hDd
      refine injective_mfderiv_windowFill_of_lt (hc j) (hsmall7 j) hdisj hj ?_ ?_
      · exact (((hφ j).mdifferentiableAt (by simp)).comp (x, (0 : ℝ))
          hLd.differentiableAt.mdifferentiableAt)
      · have e := mfderiv_comp (x, (0 : ℝ)) ((hφ j).mdifferentiableAt (by simp))
          hLd.differentiableAt.mdifferentiableAt
        rw [mfderiv_eq_fderiv, hLd.fderiv] at e
        change Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (φ j ∘ fun q : ℝ × ℝ => L (S j ((u, z), q))) (x, 0))
        rw [e]
        exact (hφb j _).1.comp (L.injective.comp hDinj)
    · push Not at h7
      have hev6 : ∀ᶠ τ' in 𝓝 τ, ∀ j, 6 < |coord (s j) (c j) τ'| :=
        eventually_all.2 fun j => (continuous_abs_coord' _ _).continuousAt.eventually
          (eventually_gt_nhds (lt_of_lt_of_le (by norm_num) (h7 j)))
      have heq : F u z =ᶠ[𝓝 (τ, 0)] g (zClamp z) := by
        have hfst : Tendsto (Prod.fst : ℝ × ℝ → ℝ) (𝓝 (τ, 0)) (𝓝 τ) := continuous_fst.tendsto _
        have hsnd : Tendsto (Prod.snd : ℝ × ℝ → ℝ) (𝓝 (τ, 0)) (𝓝 0) := continuous_snd.tendsto _
        filter_upwards [hfst.eventually hev6, hsnd.eventually hκev] with q hq hq2
        obtain ⟨τ', t'⟩ := q
        have hκt : κ t' = t' := hq2
        by_cases h' : ∃ j, |coord (s j) (c j) τ'| < 7
        · obtain ⟨j, hj⟩ := h'
          rw [hFdef]; dsimp only
          rw [windowFill_of_lt hdisj hj, hSfix j u z _ t' (by linarith) (hlam0 u _ (hq j).le),
            hGφ j (z, coord (s j) (c j) τ', t')
              (show |coord (s j) (c j) τ'| ≤ 15 / 2 by linarith), hκt]
          have hper' : Function.Periodic (fun τ'' : ℝ => g (zClamp z) (τ'', t')) 1 := fun τ'' =>
            hper _ τ'' t'
          have := (hper'.int_mul (round (τ' - s j))) (s j + c j * coord (s j) (c j) τ')
          rw [mul_one, mul_coord (hc j)] at this
          exact this.symm
        · push Not at h'
          rw [hFdef]; dsimp only
          rw [windowFill_of_forall_le h', hfdef]
          simp only [hκt]
      rw [heq.mfderiv_eq]
      exact himm _ τ (abs_zClamp_le z)
  · have hl0 : ∀ x, lam 0 x = 0 := fun x => by
      rw [hlamdef]; dsimp only
      rw [Real.smoothTransition.zero_of_nonpos le_rfl, zero_mul]
    rw [hFdef]; dsimp only
    by_cases h7 : ∃ j, |coord (s j) (c j) τ| < 7
    · obtain ⟨j, hj⟩ := h7
      rw [windowFill_of_lt hdisj hj, hSfix j 0 z _ t (by linarith) (hl0 _),
        hGφ j (z, coord (s j) (c j) τ, t) (show |coord (s j) (c j) τ| ≤ 15 / 2 by linarith),
        hκid t ht]
      have hper' : Function.Periodic (fun τ'' : ℝ => g (zClamp z) (τ'', t)) 1 := fun τ'' =>
        hper _ τ'' t
      have := (hper'.int_mul (round (τ - s j))) (s j + c j * coord (s j) (c j) τ)
      rw [mul_one, mul_coord (hc j)] at this
      exact this.symm
    · push Not at h7
      rw [windowFill_of_forall_le h7, hfdef]
      simp only [hκid t ht]
  · rw [hFdef]; dsimp only
    rw [windowFill_of_lt hdisj (hj.trans_lt (by norm_num))]
    set x := coord (s j) (c j) τ with hx
    have hl1 : lam 1 x = 1 := by
      rw [hlamdef, hχdef]; dsimp only
      rw [Real.smoothTransition.one_of_one_le le_rfl, Real.smoothTransition.one_of_one_le
        (by nlinarith [abs_mul_abs_self x, abs_nonneg x]), one_mul]
    have hw00 := hwne j 0 0 (by norm_num)
    have hW1 : W j 1 z x = (1 / 4 : ℂ) := by
      simp only [hWdef, hl1, sub_self, mul_zero, Complex.ofReal_one, one_mul]
      rw [Complex.exp_log (div_ne_zero (by norm_num) hw00), div_mul_cancel₀ _ hw00]
    congr 2
    simp only [hSdef, hl1, sub_self, zero_smul, zero_add, hW1]
    refine Prod.ext (by simp) ?_
    simp only [Prod.snd_add, Prod.smul_snd, Complex.real_smul, Complex.ofReal_div,
      Complex.ofReal_ofNat]
    ring

end Skein.KCF
