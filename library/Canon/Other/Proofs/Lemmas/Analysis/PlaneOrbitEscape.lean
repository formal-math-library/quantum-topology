import Canon.Other.Proofs.Lemmas.Topology.TangentTurning
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Orbits of a plane field with a logarithm leave every compact set

If a field on the plane has no zeros and its direction has a continuous logarithm, none of its
orbits stays in a compact set. Otherwise an orbit returns to a short transversal, and its arc up
to the first return, closed along a flow box, is a simple closed curve whose velocity is nowhere
opposite to the field: its velocity would then turn zero times, but it turns an odd number of
times.

## Main results

* `Canon.exists_orbit_notMem`: the orbit of every point leaves every compact set.
-/

noncomputable section

open Complex Set Filter Function
open scoped ContDiff Topology

namespace Canon

variable {V : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ}

/-- The flow box at `p`: flow for the first time from the line through `p` across the field. -/
def flowBox (V : ℂ → ℂ) (Φ : ℝ → ℂ → ℂ) (p : ℂ) (q : ℝ × ℝ) : ℂ :=
  Φ q.1 (p + (q.2 : ℂ) * (I * V p))

lemma contDiff_flowBox (hΦ : ContDiff ℝ ∞ fun z : ℝ × ℂ => Φ z.1 z.2) (p : ℂ) :
    ContDiff ℝ ∞ (flowBox V Φ p) :=
  hΦ.comp (contDiff_fst.prodMk (contDiff_const.add
    ((ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)))

/-- Along the first coordinate of a flow box the velocity is the field. -/
lemma fderiv_flowBox_fst (hΦ : ContDiff ℝ ∞ fun z : ℝ × ℂ => Φ z.1 z.2)
    (hd : ∀ x t, HasDerivAt (fun u => Φ u x) (V (Φ t x)) t) (p : ℂ) (q : ℝ × ℝ) :
    fderiv ℝ (flowBox V Φ p) q (1, 0) = V (flowBox V Φ p q) := by
  have h₁ := ((contDiff_flowBox (V := V) hΦ p).differentiable (by simp) q).hasFDerivAt
  have h₂ : HasDerivAt (fun u : ℝ => (u, q.2)) ((1 : ℝ), (0 : ℝ)) q.1 :=
    HasDerivAt.prodMk (hasDerivAt_id q.1) (hasDerivAt_const q.1 q.2)
  exact (HasFDerivAt.comp_hasDerivAt (f := fun u : ℝ => (u, q.2)) q.1 h₁ h₂).unique
    (hd (p + (q.2 : ℂ) * (I * V p)) q.1)

/-- A field without zeros whose direction has a continuous logarithm traps no orbit in a compact
set. -/
theorem exists_orbit_notMem (hΦ : ContDiff ℝ ∞ fun z : ℝ × ℂ => Φ z.1 z.2)
    (h0 : ∀ x, Φ 0 x = x) (hadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hd : ∀ x t, HasDerivAt (fun u => Φ u x) (V (Φ t x)) t)
    {θ : ℂ → ℂ} (hθ : Continuous θ) (hθV : ∀ z, exp (θ z) = V z)
    {K : Set ℂ} (hK : IsCompact K) (x : ℂ) : ∃ t : ℝ, 0 ≤ t ∧ Φ t x ∉ K := by
  by_contra hcon
  push Not at hcon
  have hV0 : ∀ z, V z ≠ 0 := fun z => hθV z ▸ exp_ne_zero _
  obtain ⟨p, -, ψ, hψ, hlim⟩ := hK.tendsto_subseq (x := fun n : ℕ => Φ n x)
    fun n => hcon n n.cast_nonneg
  set Ψ := flowBox V Φ p
  have hΨ : ContDiff ℝ ∞ Ψ := contDiff_flowBox hΦ p
  have hΨ0 : Ψ (0, 0) = p := by simp [Ψ, flowBox, h0]
  have hbij : Bijective (fderiv ℝ Ψ (0, 0)) := by
    have h₂ : fderiv ℝ Ψ (0, 0) (0, 1) = I * V p := by
      have h₁ := (hΨ.differentiable (by simp) ((0 : ℝ), (0 : ℝ))).hasFDerivAt
      have hline : HasDerivAt (fun w : ℝ => ((0 : ℝ), w)) ((0 : ℝ), (1 : ℝ)) 0 :=
        HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)) (hasDerivAt_id (0 : ℝ))
      have he : (fun w : ℝ => Ψ (0, w)) = fun w : ℝ => p + (w : ℂ) * (I * V p) := by
        funext w; simp [Ψ, flowBox, h0]
      have h₃ : HasDerivAt (fun w : ℝ => Ψ (0, w)) (I * V p) 0 := by
        rw [he]
        simpa using ((ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (I * V p)).const_add p
      exact (HasFDerivAt.comp_hasDerivAt (f := fun w : ℝ => ((0 : ℝ), w)) 0 h₁ hline).unique h₃
    have h₁ : fderiv ℝ Ψ (0, 0) (1, 0) = V p := by
      rw [fderiv_flowBox_fst hΦ hd]
      show V (Ψ (0, 0)) = V p
      rw [hΨ0]
    have hinj : Injective (fderiv ℝ Ψ (0, 0)) := by
      refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
      have hz' : z = z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ)) := by simp
      rw [hz', map_add, map_smul, map_smul, h₁, h₂, real_smul, real_smul, ← mul_assoc,
        ← add_mul, mul_eq_zero, or_iff_left (hV0 p), Complex.ext_iff] at hz
      simp at hz
      exact Prod.ext hz.1 hz.2
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ Ψ (0, 0)).toLinearMap) (by rw [Complex.finrank_real_complex]; simp)).1 hinj⟩
  let D : (ℝ × ℝ) ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective (fderiv ℝ Ψ (0, 0)).toLinearMap hbij).toContinuousLinearEquiv
  have hstrict : HasStrictFDerivAt Ψ (D : ℝ × ℝ →L[ℝ] ℂ) (0, 0) :=
    hΨ.contDiffAt.hasStrictFDerivAt'
      ((hΨ.differentiable (by simp) ((0 : ℝ), (0 : ℝ))).hasFDerivAt) (by simp)
  obtain ⟨r, hr, hbox⟩ := Metric.eventually_nhds_iff.1
    ((hstrict.eventually_left_inverse).and
      (((hΨ.continuous_fderiv (by simp)).continuousAt (x := ((0 : ℝ), (0 : ℝ)))).preimage_mem_nhds
        (ContinuousLinearEquiv.isOpen.mem_nhds (x := fderiv ℝ Ψ (0, 0)) ⟨D, rfl⟩)))
  set ε := r / 8
  have hε : 0 < ε := by positivity
  have hmem : ∀ q : ℝ × ℝ, |q.1| ≤ 3 * ε → |q.2| ≤ ε → dist q (0, 0) < r := fun q h₁ h₂ => by
    rw [Prod.dist_eq, max_lt_iff]
    simp only [Real.dist_eq, sub_zero, ε] at *
    constructor <;> linarith
  have hinj : ∀ q q' : ℝ × ℝ, |q.1| ≤ 3 * ε → |q.2| ≤ ε → |q'.1| ≤ 3 * ε → |q'.2| ≤ ε →
      Ψ q = Ψ q' → q = q' := fun q q' a b a' b' h =>
    (hbox (hmem q a b)).1.symm.trans
      ((congrArg (hstrict.localInverse Ψ D (0, 0)) h).trans (hbox (hmem q' a' b')).1)
  have hflow : ∀ s u w : ℝ, Φ s (Ψ (u, w)) = Ψ (s + u, w) := fun s u w => (hadd s u _).symm
  set T := {t : ℝ | ∃ w : ℝ, |w| ≤ ε ∧ Φ t x = Ψ (0, w)}
  have hgap : ∀ {s t : ℝ}, s ∈ T → t ∈ T → s ≤ t → t ≤ s + 3 * ε → s = t := by
    rintro s t ⟨w, hw, hsw⟩ ⟨w', hw', htw⟩ hle hlt
    have h : Ψ (t - s, w) = Ψ (0, w') := by
      rw [← htw, show t = t - s + s by ring, hadd, hsw, hflow]
      simp
    have := congrArg Prod.fst (hinj (t - s, w) (0, w')
      (by rw [abs_of_nonneg (by linarith : 0 ≤ t - s)]; linarith) hw (by simp; positivity) hw' h)
    simp at this
    linarith
  have hvisit : ∀ A : ℝ, ∃ t ∈ T, A ≤ t := by
    intro A
    have hnhds : Ψ '' Metric.ball (0, 0) ε ∈ 𝓝 p := by
      rw [← hΨ0, ← hstrict.map_nhds_eq_of_equiv]
      exact image_mem_map (Metric.ball_mem_nhds _ hε)
    have hA : ∀ᶠ n in atTop, A + ε ≤ (ψ n : ℝ) :=
      (tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop).eventually_ge_atTop _
    obtain ⟨n, ⟨q, hq, hqn⟩, hn⟩ := ((hlim.eventually hnhds).and hA).exists
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero,
      sub_zero] at hq
    refine ⟨ψ n - q.1, ⟨q.2, hq.2.le, ?_⟩, by linarith [le_abs_self q.1]⟩
    rw [show (ψ n : ℝ) - q.1 = -q.1 + ψ n by ring, hadd]
    refine (congrArg (Φ (-q.1)) hqn.symm).trans ((hflow _ _ _).trans ?_)
    simp
  obtain ⟨a, ha, -⟩ := hvisit 0
  obtain ⟨a', ha', ha'le⟩ := hvisit (a + 3 * ε + 1)
  -- the first return
  have hTcl : IsClosed T := by
    have hS : IsCompact ((fun w : ℝ => Ψ (0, w)) '' Icc (-ε) ε) :=
      isCompact_Icc.image (hΨ.continuous.comp (continuous_const.prodMk continuous_id))
    convert hS.isClosed.preimage
      (continuous_iff_continuousAt.2 fun t => (hd x t).continuousAt) using 1
    ext t
    simp [T, abs_le, eq_comm, and_comm]
  obtain ⟨b, ⟨hb, hab, -⟩, hbmin⟩ : ∃ b, (b ∈ T ∧ a + ε ≤ b ∧ b ≤ a') ∧
      ∀ t ∈ T, a + ε ≤ t → t ≤ a' → b ≤ t := by
    obtain ⟨b, hb, hmin⟩ := (isCompact_Icc.inter_right hTcl).exists_isLeast
      (s := Icc (a + ε) a' ∩ T) ⟨a', ⟨by linarith, le_rfl⟩, ha'⟩
    exact ⟨b, ⟨hb.2, hb.1.1, hb.1.2⟩, fun t ht h₁ h₂ => hmin ⟨⟨h₁, h₂⟩, ht⟩⟩
  have hbmin' : ∀ t ∈ T, a < t → b ≤ t := fun t ht hat => by
    by_contra hlt
    rcases le_or_gt (a + ε) t with h | h
    · exact hlt (hbmin t ht h (by linarith [not_le.1 hlt, hbmin a' ha' (by linarith) le_rfl]))
    · linarith [hgap ha ht hat.le (by linarith)]
  set L := b - a
  have hL : 3 * ε < L := by
    by_contra h
    simp only [L] at h
    linarith [hgap ha hb (by linarith) (by linarith [not_lt.1 h])]
  obtain ⟨wa, hwa, hwaeq⟩ := ha
  obtain ⟨wb, hwb, hwbeq⟩ := hb
  let W : ℝ → ℝ := fun u => wb + (wa - wb) * Real.smoothTransition ((u + ε / 2) / ε)
  have hWsm : ContDiff ℝ ∞ W := contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)))
  have hWlo : ∀ u, u ≤ -(ε / 2) → W u = wb := fun u hu => by
    simp [W, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le : (u + ε / 2) / ε ≤ 0)]
  have hWhi : ∀ u, ε / 2 ≤ u → W u = wa := fun u hu => by
    simp [W, Real.smoothTransition.one_of_one_le
      ((one_le_div hε).2 (by linarith) : 1 ≤ (u + ε / 2) / ε)]
  have hWle : ∀ u, |W u| ≤ ε := fun u => by
    rw [abs_le] at hwa hwb ⊢
    have h₀ := Real.smoothTransition.nonneg ((u + ε / 2) / ε)
    have h₁ := Real.smoothTransition.le_one ((u + ε / 2) / ε)
    simp only [W]
    constructor <;> nlinarith
  let G : ℝ → ℂ := fun u => Ψ (u, W u)
  have hG : ContDiff ℝ ∞ G := hΨ.comp (contDiff_id.prodMk hWsm)
  have hGhi : ∀ u, ε / 2 ≤ u → G u = Φ (a + u) x := fun u hu => by
    show Ψ (u, W u) = _
    rw [hWhi u hu, add_comm a, hadd, hwaeq, hflow, add_zero]
  have hGlo : ∀ u, u ≤ -(ε / 2) → ε / 2 ≤ u + L → G u = G (u + L) := fun u hu hu' => by
    rw [hGhi (u + L) hu']
    show Ψ (u, W u) = _
    rw [hWlo u hu, show a + (u + L) = u + b by simp [L]; ring, hadd, hwbeq, hflow, add_zero]
  have hLpos : 0 < L := by linarith
  let c : ℝ → ℂ := fun r => G (toIcoMod hLpos (-ε) r)
  have hcG : ∀ u ∈ Ioo (-(2 * ε)) (L - ε), c u = G u := by
    intro u hu
    rcases le_or_gt (-ε) u with h | h
    · show G _ = G u
      rw [(toIcoMod_eq_self hLpos).2 ⟨h, by linarith [hu.2]⟩]
    · show G _ = G u
      rw [← toIcoMod_add_right hLpos (-ε) u,
        (toIcoMod_eq_self hLpos).2 ⟨by linarith [hu.1], by linarith⟩]
      exact (hGlo u (by linarith) (by linarith [hu.1])).symm
  have hcper : Periodic c L := fun r => congrArg G (toIcoMod_add_right hLpos (-ε) r)
  have hlocal : ∀ r, ∃ u ∈ Ico (-ε) (L - ε), ∃ d : ℝ, r = u + d ∧ c r = G u ∧
      c =ᶠ[𝓝 r] fun r' => G (r' - d) := by
    intro r
    set u := toIcoMod hLpos (-ε) r
    have hu : u ∈ Ico (-ε) (L - ε) := by
      have := toIcoMod_mem_Ico hLpos (-ε) r
      exact ⟨this.1, by linarith [this.2]⟩
    refine ⟨u, hu, r - u, by ring, rfl, ?_⟩
    filter_upwards [(continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds (show id r - (r - u) ∈ Ioo (-(2 * ε)) (L - ε) by
        simp; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩))] with r' hr'
    show c r' = G (r' - (r - u))
    rw [← hcG (r' - (r - u)) hr']
    have hk : r - u = toIcoDiv hLpos (-ε) r • L := by
      have := toIcoMod_add_toIcoDiv_zsmul hLpos (-ε) r
      linarith
    rw [hk, hcper.sub_zsmul_eq]
  have hcsm : ContDiff ℝ ∞ c := contDiff_iff_contDiffAt.2 fun r => by
    obtain ⟨u, -, d, -, -, hev⟩ := hlocal r
    exact ((hG.comp (contDiff_id.sub contDiff_const)).contDiffAt).congr_of_eventuallyEq hev
  have hderivG : ∀ u, deriv G u = fderiv ℝ Ψ (u, W u) (1, deriv W u) := fun u =>
    (HasFDerivAt.comp_hasDerivAt (f := fun u => (u, W u)) u
      (hΨ.differentiable (by simp) (u, W u)).hasFDerivAt
      (HasDerivAt.prodMk (hasDerivAt_id u) (hWsm.differentiable (by simp) u).hasDerivAt)).deriv
  -- the velocity is never opposite to the field
  have hvel : ∀ r, ∀ k : ℝ, 0 ≤ k → deriv c r + (k : ℂ) * V (c r) ≠ 0 := by
    intro r k hk
    obtain ⟨u, hu, d, hrd, hcu, hev⟩ := hlocal r
    rw [hev.deriv_eq, deriv_comp_sub_const, hcu, show r - d = u by rw [hrd]; ring, hderivG,
      show V (G u) = fderiv ℝ Ψ (u, W u) (1, 0) from (fderiv_flowBox_fst hΦ hd p _).symm,
      ← real_smul, ← map_smul, ← map_add]
    rcases le_or_gt u (ε / 2) with h | h
    · obtain ⟨e, he⟩ := (hbox (hmem (u, W u) (by rw [abs_le]; constructor <;> linarith [hu.1])
        (hWle u))).2
      intro h0'
      rw [← he] at h0'
      have := congrArg Prod.fst (e.map_eq_zero_iff.1 h0')
      simp at this
      linarith
    · have hW' : deriv W u = 0 := by
        have : W =ᶠ[𝓝 u] fun _ => wa := by
          filter_upwards [Ioi_mem_nhds h] with v hv using hWhi v hv.le
        rw [this.deriv_eq, deriv_const]
      rw [hW', show ((1 : ℝ), (0 : ℝ)) + k • ((1 : ℝ), (0 : ℝ)) = (1 + k) • ((1 : ℝ), (0 : ℝ))
        by simp, map_smul, fderiv_flowBox_fst hΦ hd]
      exact smul_ne_zero (by linarith) (hV0 _)
  -- no double points
  have hGinj : ∀ u ∈ Ico (-ε) (L - ε), ∀ u' ∈ Ico (-ε) (L - ε), u < u' → G u ≠ G u' := by
    intro u hu u' hu' hlt h
    have habs : ∀ v, -ε ≤ v → v ≤ ε → |v| ≤ 3 * ε := fun v h₁ h₂ =>
      abs_le.2 ⟨by linarith, by linarith⟩
    rcases le_or_gt u' ε with h' | h'
    · exact hlt.ne (congrArg Prod.fst (hinj (u, W u) (u', W u') (habs u hu.1 (hlt.le.trans h'))
        (hWle u) (habs u' hu'.1 h') (hWle u') h))
    rw [hGhi u' (by linarith)] at h
    rcases le_or_gt (ε / 2) u with h'' | h''
    · rw [hGhi u h''] at h
      have ht : a + (u' - u) ∈ T := by
        refine ⟨wa, hwa, ?_⟩
        have h₂ := congrArg (Φ (-u)) h
        rw [← hadd, ← hadd] at h₂
        rw [show a + (u' - u) = -u + (a + u') by ring, ← h₂, show -u + (a + u) = a by ring, hwaeq]
      linarith [hbmin' _ ht (by linarith), hu'.2, hu.1, hu.2, show L = b - a from rfl]
    · have ht : a + u' - u ∈ T := by
        refine ⟨W u, hWle u, ?_⟩
        rw [show a + u' - u = -u + (a + u') by ring, hadd, ← h, hflow, neg_add_cancel]
      linarith [hbmin' _ ht (by linarith), hu'.2, hu.1, show L = b - a from rfl]
  let C : ℝ → ℂ := fun t => c (L * t)
  have hCd : ∀ t, HasDerivAt C ((L : ℂ) * deriv c (L * t)) t := fun t => by
    have := (hcsm.differentiable (by simp) (L * t)).hasDerivAt.scomp t
      ((hasDerivAt_id t).const_mul L)
    rw [mul_one, real_smul] at this
    exact this
  have hC' : Continuous fun t => (L : ℂ) * deriv c (L * t) :=
    continuous_const.mul ((hcsm.continuous_deriv (by simp)).comp
      (continuous_const.mul continuous_id))
  have hCp : Periodic C 1 := fun t => by
    show c (L * (t + 1)) = c (L * t)
    rw [mul_add, mul_one]
    exact hcper _
  have hC0 : ∀ t, (L : ℂ) * deriv c (L * t) ≠ 0 := fun t =>
    mul_ne_zero (ofReal_ne_zero.2 hLpos.ne') (by simpa using hvel (L * t) 0 le_rfl)
  have hCinj : ∀ s t, C s = C t → ∃ n : ℤ, t = s + n := by
    intro s t h
    have hu : ∀ v, toIcoMod hLpos (-ε) v ∈ Ico (-ε) (L - ε) := fun v => by
      have := toIcoMod_mem_Ico hLpos (-ε) v
      exact ⟨this.1, by linarith [this.2]⟩
    have heq : toIcoMod hLpos (-ε) (L * s) = toIcoMod hLpos (-ε) (L * t) := by
      rcases lt_trichotomy (toIcoMod hLpos (-ε) (L * s)) (toIcoMod hLpos (-ε) (L * t)) with
        h' | h' | h'
      · exact absurd h (hGinj _ (hu _) _ (hu _) h')
      · exact h'
      · exact absurd h.symm (hGinj _ (hu _) _ (hu _) h')
    obtain ⟨m, hm⟩ := (toIcoMod_eq_toIcoMod hLpos).1 heq
    refine ⟨m, ?_⟩
    have : L * t = L * (s + m) := by rw [zsmul_eq_mul] at hm; linarith
    exact mul_left_cancel₀ hLpos.ne' this
  obtain ⟨m, hm⟩ := exists_odd_hasLogShift_deriv hCd hC' hCp hC0 hCinj
  let k : ℝ → ℝ := fun s => max 0 (min 1 s)
  let F : ℝ → ℝ → ℂ := fun s t =>
    ((1 - k s : ℝ) : ℂ) * ((L : ℂ) * deriv c (L * t)) + (k s : ℂ) * ((L : ℂ) * V (c (L * t)))
  have hVc : Continuous V := by
    rw [show V = fun z => exp (θ z) from (funext hθV).symm]
    fun_prop
  have hFc : Continuous (uncurry F) := by
    have := hC'
    have hc := hcsm.continuous
    have hk : Continuous k := by fun_prop
    exact ((continuous_ofReal.comp (continuous_const.sub (hk.comp continuous_fst))).mul
      (this.comp continuous_snd)).add ((continuous_ofReal.comp (hk.comp continuous_fst)).mul
      (continuous_const.mul (hVc.comp (hc.comp (continuous_const.mul continuous_snd)))))
  have hcd : ∀ r, deriv c (r + L) = deriv c r := fun r => by
    rw [← deriv_comp_add_const, show (fun y => c (y + L)) = c from funext hcper]
  have hFp : ∀ s, Periodic (F s) 1 := fun s t => by
    simp only [F, mul_add, mul_one, hcd, hcper (L * t)]
  have hF0 : ∀ s t, F s t ≠ 0 := by
    intro s t h
    rcases eq_or_lt_of_le (show k s ≤ 1 from max_le zero_le_one (min_le_left _ _)) with h₁ | h₁
    · simp [F, h₁, hV0, hLpos.ne'] at h
    · have hk1 : (0 : ℝ) < 1 - k s := by linarith
      refine hvel (L * t) (k s / (1 - k s)) (div_nonneg (le_max_left _ _) hk1.le) ?_
      have hne : (((1 - k s : ℝ) : ℂ) * L) ≠ 0 :=
        mul_ne_zero (ofReal_ne_zero.2 hk1.ne') (ofReal_ne_zero.2 hLpos.ne')
      refine (mul_eq_zero.1 (?_ : (((1 - k s : ℝ) : ℂ) * L) * _ = 0)).resolve_left hne
      rw [← h]
      have hk1' : ((1 - k s : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hk1.ne'
      simp only [F, ofReal_div]
      field_simp
  have h1 : HasLogShift (F 1) 0 := by
    refine ⟨fun t => log L + θ (c (L * t)), ?_, fun t => ?_, fun t => ?_⟩
    · exact continuous_const.add (hθ.comp (hcsm.continuous.comp
        (continuous_const.mul continuous_id)))
    · rw [exp_add, exp_log (ofReal_ne_zero.2 hLpos.ne'), hθV]
      simp [F, k]
    · simp only
      rw [mul_add, mul_one, hcper]
      simp
  have h2 := hasLogShift_of_homotopy hFc hFp hF0 h1 0
  rw [show F 0 = fun t => (L : ℂ) * deriv c (L * t) from funext fun t => by simp [F, k]] at h2
  have := hm.unique h2
  omega

end Canon
