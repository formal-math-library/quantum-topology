import Canon.Lemmas.Skein.SLnCut.TurnExists
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Straightening a crossing in coordinates

A framed curve in the coordinates `(x, y, h)` which crosses a plane `x = const` with nonzero
velocity across it is deformed near the crossing time, keeping the crossing point and creating
no other point on this plane: first the framing is turned upward, then it is made the height
axis, and then the curve is made straight and horizontal, run through at constant speed.

## Main results

* `Skein.SLnCut.exists_straightening`: the deformation.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.SLnCut

/-- A vector with nonzero part in the plane along a velocity is independent of it. -/
theorem linearIndependent_of_planePart_ne_zero {v f : Coords} (hv : v 0 ≠ 0)
    (h : planePart v f ≠ 0) : LinearIndependent ℝ ![v, f] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  by_cases hb : b = 0
  · subst hb
    rw [zero_smul, add_zero] at hab
    exact ⟨(smul_eq_zero.1 hab).resolve_right fun hv0 => hv (by rw [hv0]; rfl), rfl⟩
  · refine absurd ((planePart_eq_zero_iff hv).2 ?_) h
    have hf : f = (-(a / b)) • v := by
      rw [← sub_eq_zero, ← smul_right_inj hb, smul_zero, ← hab, smul_sub, smul_smul,
        mul_neg, mul_div_cancel₀ _ hb, neg_smul, sub_neg_eq_add, add_comm]
    have hc : f 0 / v 0 = -(a / b) := by
      rw [show f 0 = -(a / b) * v 0 from congrArg (fun w : Coords => w 0) hf,
        mul_div_cancel_right₀ _ hv]
    rw [hc]
    exact hf

/-- A vector with nonzero coordinate across the planes and the height axis are independent. -/
theorem linearIndependent_single_two {v : Coords} (hv : v 0 ≠ 0) :
    LinearIndependent ℝ ![v, EuclideanSpace.single (2 : Fin 3) (1 : ℝ)] :=
  linearIndependent_of_planePart_ne_zero hv fun h => by simp [planePart] at h

/-- **Straightening a crossing.**  A framed curve `γ`, `φ` in coordinates whose velocity at the
time `0` has nonzero first coordinate is deformed on a short interval around `0`: the point at
`0` stays, the first coordinate stays strictly monotone, and at the end the curve is straight and
horizontal near `0`, with the height axis as framing. -/
theorem exists_straightening {γ φ : ℝ → Coords} {ρ : ℝ} (hρ : 0 < ρ)
    (hγ : ContDiffOn ℝ ∞ γ (Ioo (-ρ) ρ)) (hφ : ContinuousOn φ (Ioo (-ρ) ρ))
    (hli : ∀ s ∈ Ioo (-ρ) ρ, LinearIndependent ℝ ![deriv γ s, φ s])
    (hx : ∀ s ∈ Ioo (-ρ) ρ, 0 < deriv γ 0 0 * deriv γ s 0) {N : Set Coords} (hN : N ∈ 𝓝 (γ 0)) :
    ∃ R, 0 < R ∧ 2 * R ≤ ρ ∧ ∃ r, 0 < r ∧ r < R ∧ ∃ Γ Φ : ℝ × ℝ → Coords,
      ContDiffOn ℝ ∞ Γ (univ ×ˢ Ioo (-ρ) ρ) ∧ ContinuousOn Φ (univ ×ˢ Ioo (-ρ) ρ) ∧
      (∀ u : ℝ, ∀ s ∈ Ioo (-ρ) ρ,
        (u ≤ 0 ∨ R ≤ |s| → Γ (u, s) = γ s ∧ Φ (u, s) = φ s) ∧ (|s| ≤ R → Γ (u, s) ∈ N) ∧
        0 < deriv γ 0 0 * deriv (fun z => Γ (u, z)) s 0 ∧
        LinearIndependent ℝ ![deriv (fun z => Γ (u, z)) s, Φ (u, s)]) ∧
      (∀ u : ℝ, Γ (u, 0) = γ 0) ∧
      ∀ u : ℝ, 1 ≤ u → ∀ s, |s| ≤ r →
        Γ (u, s) = γ 0 + (s * deriv γ 0 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∧
          Φ (u, s) = EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  set κ := deriv γ 0 0 with hκ
  set I := Ioo (-ρ) ρ
  have hI : IsOpen I := isOpen_Ioo
  have h0I : (0 : ℝ) ∈ I := ⟨by linarith, hρ⟩
  have h0 : deriv γ 0 0 ≠ 0 := fun h => lt_irrefl (0 : ℝ) (by simpa [h] using hx 0 h0I)
  set e0 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  set e2 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  -- the bumps
  let B₁ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let B₂ : ContDiffBump (0 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let B₃ : ContDiffBump (0 : ℝ) := ⟨1 / 32, 1 / 16, by norm_num, by norm_num⟩
  obtain ⟨C, hC⟩ := (B₃.contDiff.continuous_deriv (n := ∞) (by simp)).bounded_above_of_compact_support
    B₃.hasCompactSupport.deriv
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  -- the good interval
  have hdc : ContinuousOn (deriv γ) I := hγ.continuousOn_deriv_of_isOpen hI (by simp)
  have hpl : planePart (deriv γ 0) (φ 0) ≠ 0 := fun h => by
    rw [planePart_eq_zero_iff h0] at h
    have h' := LinearIndependent.pair_iff.1 (hli 0 h0I) (-(φ 0 0 / deriv γ 0 0)) 1
      (by rw [one_smul, neg_smul, ← h, neg_add_cancel])
    exact one_ne_zero h'.2
  obtain ⟨θ₀, hθ₀⟩ := exists_upPart_pos hpl
  have hcoord : ∀ i : Fin 3, ContinuousOn (fun s => deriv γ s i) I := fun i =>
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp_continuousOn hdc
  have hfcoord : ∀ i : Fin 3, ContinuousOn (fun s => φ s i) I := fun i =>
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp_continuousOn hφ
  set P := I ∩ {s | deriv γ s 0 ≠ 0} with hPdef
  have hP : IsOpen P := (hcoord 0).isOpen_inter_preimage hI isOpen_ne
  have hplane : ContinuousOn (fun s => planePart (deriv γ s) (φ s)) P := by
    have h : ∀ i, ContinuousOn (fun s => φ s i - φ s 0 * deriv γ s i / deriv γ s 0) P := fun i =>
      ((hfcoord i).mono inter_subset_left).sub
        ((((hfcoord 0).mono inter_subset_left).mul ((hcoord i).mono inter_subset_left)).div
          ((hcoord 0).mono inter_subset_left) fun s hs => hs.2)
    exact (h 1).prodMk (h 2)
  have hup : ContinuousOn (fun s => upPart θ₀ (deriv γ s) (φ s)) P := by
    unfold upPart turnLin
    exact ((continuous_const.mul continuous_fst).add
      (continuous_const.mul continuous_snd)).comp_continuousOn hplane
  have hP0 : P ∈ 𝓝 (0 : ℝ) := hP.mem_nhds ⟨h0I, h0⟩
  have hd0 : HasDerivAt γ (deriv γ 0) 0 :=
    ((hγ.differentiableOn (by simp)).differentiableAt (hI.mem_nhds h0I)).hasDerivAt
  have hx0 : HasDerivAt (fun s => γ s 0) κ 0 :=
    (EuclideanSpace.proj (0 : Fin 3) : Coords →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hd0
  set ε := |κ| / (4 * (C + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨b₀, hb₀, hball_sub⟩ := Metric.mem_nhds_iff.1 hN
  have hline : ContinuousAt (fun s : ℝ => γ 0 + (s * κ) • e0) 0 := by fun_prop
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ P ∧ κ ^ 2 / 2 < κ * deriv γ s 0 ∧
      0 < upPart θ₀ (deriv γ s) (φ s) ∧ |γ s 0 - γ 0 0 - s * κ| ≤ ε * |s| ∧
      γ s ∈ Metric.ball (γ 0) b₀ ∧ γ 0 + (s * κ) • e0 ∈ Metric.ball (γ 0) b₀ := by
    have h1 : ContinuousAt (fun s => κ * deriv γ s 0) 0 :=
      continuousAt_const.mul ((hcoord 0).continuousAt (hI.mem_nhds h0I))
    filter_upwards [hP0, h1.eventually_const_lt (show κ ^ 2 / 2 < κ * deriv γ 0 0 by
        rw [← hκ]; nlinarith [mul_self_pos.2 h0]),
      (hup.continuousAt hP0).eventually_const_lt hθ₀, hx0.isLittleO.def hε,
      (hγ.continuousOn.continuousAt (hI.mem_nhds h0I)).preimage_mem_nhds
        (Metric.ball_mem_nhds _ hb₀),
      hline.preimage_mem_nhds (by simpa using Metric.ball_mem_nhds (γ 0) hb₀)]
      with s a b c d e f
    exact ⟨a, b, c, by simpa [Real.norm_eq_abs] using d, e, f⟩
  obtain ⟨ρ₁, hρ₁, hgood⟩ := Metric.eventually_nhds_iff.1 hev
  set R := min (ρ₁ / 2) (ρ / 2)
  have hR : 0 < R := lt_min (half_pos hρ₁) (half_pos hρ)
  have hRρ : 2 * R ≤ ρ := by linarith [min_le_right (ρ₁ / 2) (ρ / 2)]
  set J := Ioo (-(2 * R)) (2 * R) with hJdef
  have hJ : ∀ s ∈ J, s ∈ P ∧ κ ^ 2 / 2 < κ * deriv γ s 0 ∧
      0 < upPart θ₀ (deriv γ s) (φ s) ∧ |γ s 0 - γ 0 0 - s * κ| ≤ ε * |s| ∧
      γ s ∈ Metric.ball (γ 0) b₀ ∧ γ 0 + (s * κ) • e0 ∈ Metric.ball (γ 0) b₀ := fun s hs =>
    hgood (by
      rw [Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [hs.1, hs.2, min_le_left (ρ₁ / 2) (ρ / 2)])
  have hJI : J ⊆ I := fun s hs => (hJ s hs).1.1
  -- the stages
  set σ : ℝ → ℝ → ℝ := fun k u => Real.smoothTransition (3 * u - k) with hσ
  have hσm : ∀ k u, σ k u ∈ Icc (0 : ℝ) 1 := fun k u =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hσ0 : ∀ k u, 3 * u ≤ k → σ k u = 0 := fun k u h =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hσ1 : ∀ k u, k + 1 ≤ 3 * u → σ k u = 1 := fun k u h =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hσne : ∀ k u, σ k u ≠ 0 → k < 3 * u := fun k u h => lt_of_not_ge fun h' => h (hσ0 k u h')
  have hσs : ∀ k, ContDiff ℝ ∞ (σ k) := fun k =>
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  set w₁ : ℝ × ℝ → ℝ := fun z => σ 0 z.1 * B₁ (z.2 / R)
  set w₂ : ℝ × ℝ → ℝ := fun z => σ 1 z.1 * B₂ (z.2 / R)
  set w₃ : ℝ × ℝ → ℝ := fun z => σ 2 z.1 * B₃ (z.2 / R)
  have hscale : ContDiff ℝ ∞ fun z : ℝ × ℝ => z.2 / R := contDiff_snd.div_const R
  have hw₁ : ContDiff ℝ ∞ w₁ := ((hσs 0).comp contDiff_fst).mul (B₁.contDiff.comp hscale)
  have hw₂ : ContDiff ℝ ∞ w₂ := ((hσs 1).comp contDiff_fst).mul (B₂.contDiff.comp hscale)
  have hw₃ : ContDiff ℝ ∞ w₃ := ((hσs 2).comp contDiff_fst).mul (B₃.contDiff.comp hscale)
  have hin : ∀ (B : ContDiffBump (0 : ℝ)) {s : ℝ}, |s| ≤ B.rIn * R → B (s / R) = 1 :=
    fun B {s} h => B.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_div, abs_of_pos hR, div_le_iff₀ hR]
      exact h)
  have hout : ∀ (B : ContDiffBump (0 : ℝ)) {s : ℝ}, B.rOut * R ≤ |s| → B (s / R) = 0 :=
    fun B {s} h => B.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hR, le_div_iff₀ hR]
      exact h)
  set Γ : ℝ × ℝ → Coords := fun z => γ z.2 + w₃ z • (γ 0 + (z.2 * κ) • e0 - γ z.2) with hΓ
  set Φ : ℝ × ℝ → Coords := fun z => (1 - w₂ z) • turnCoord (w₁ z) (w₁ z * θ₀) (deriv γ z.2) (φ z.2)
    + w₂ z • e2 with hΦ
  have in₁ : ∀ {s : ℝ}, |s| ≤ R / 2 → B₁ (s / R) = 1 := fun {s} h =>
    hin B₁ (show |s| ≤ 1 / 2 * R by linarith)
  have in₂ : ∀ {s : ℝ}, |s| ≤ R / 8 → B₂ (s / R) = 1 := fun {s} h =>
    hin B₂ (show |s| ≤ 1 / 8 * R by linarith)
  have in₃ : ∀ {s : ℝ}, |s| ≤ R / 32 → B₃ (s / R) = 1 := fun {s} h =>
    hin B₃ (show |s| ≤ 1 / 32 * R by linarith)
  have out₁ : ∀ {s : ℝ}, R ≤ |s| → B₁ (s / R) = 0 := fun {s} h =>
    hout B₁ (show 1 * R ≤ |s| by linarith)
  have out₂ : ∀ {s : ℝ}, R / 4 ≤ |s| → B₂ (s / R) = 0 := fun {s} h =>
    hout B₂ (show 1 / 4 * R ≤ |s| by linarith)
  have out₃ : ∀ {s : ℝ}, R / 16 ≤ |s| → B₃ (s / R) = 0 := fun {s} h =>
    hout B₃ (show 1 / 16 * R ≤ |s| by linarith)
  have hIP : I ⊆ P := fun s hs =>
    ⟨hs, fun h => lt_irrefl (0 : ℝ) (by simpa [h] using hx s hs)⟩
  have hmaps : MapsTo (fun z : ℝ × ℝ => z.2) (univ ×ˢ I) I := fun z hz => hz.2
  have hγ2 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => γ z.2) (univ ×ˢ I) :=
    hγ.comp contDiff_snd.contDiffOn hmaps
  refine ⟨R, hR, hRρ, R / 32, by positivity, by linarith, Γ, Φ,
    hγ2.add (hw₃.contDiffOn.smul ((contDiffOn_const.add
      ((contDiff_snd.mul contDiff_const).smul contDiff_const).contDiffOn).sub hγ2)),
    ?_, fun u s hs => ?_, fun u => by simp [hΓ], fun u hu s hs => ?_⟩
  · have hpl2 : ContinuousOn (fun z : ℝ × ℝ => planePart (deriv γ z.2) (φ z.2)) (univ ×ˢ I) :=
      hplane.comp continuousOn_snd fun z hz => hIP hz.2
    have hturn : ContinuousOn (fun z : ℝ × ℝ =>
        turnLin (w₁ z) (w₁ z * θ₀) (planePart (deriv γ z.2) (φ z.2))) (univ ×ˢ I) := by
      have hg : Continuous fun y : (ℝ × ℝ) × ℝ × ℝ => turnLin y.1.1 y.1.2 y.2 := by
        unfold turnLin
        fun_prop
      exact hg.comp_continuousOn
        ((hw₁.continuous.prodMk (hw₁.continuous.mul continuous_const)).continuousOn.prodMk hpl2)
    refine ((continuousOn_const.sub hw₂.continuous.continuousOn).smul
      ((((hφ.comp continuousOn_snd hmaps)).add ?_).add ?_)).add
      (hw₂.continuous.continuousOn.smul continuousOn_const)
    · exact ((continuous_fst.comp_continuousOn hturn).sub
        (continuous_fst.comp_continuousOn hpl2)).smul continuousOn_const
    · exact ((continuous_snd.comp_continuousOn hturn).sub
        (continuous_snd.comp_continuousOn hpl2)).smul continuousOn_const
  · have hsame : u ≤ 0 ∨ R ≤ |s| → Γ (u, s) = γ s ∧ Φ (u, s) = φ s := fun h => by
      have hw : w₁ (u, s) = 0 ∧ w₂ (u, s) = 0 ∧ w₃ (u, s) = 0 := by
        rcases h with h | h
        · simp [w₁, w₂, w₃, hσ0 0 u (by linarith), hσ0 1 u (by linarith), hσ0 2 u (by linarith)]
        · have f1 := out₁ h
          have f2 := out₂ (s := s) (by linarith)
          have f3 := out₃ (s := s) (by linarith)
          simp [w₁, w₂, w₃, f1, f2, f3]
      constructor
      · simp [hΓ, hw.2.2]
      · simp [hΦ, hw.1, hw.2.1, turnCoord_zero_zero]
    by_cases hsJ : s ∈ J
    case neg =>
      have hbigs : R < |s| := by
        by_contra h
        exact hsJ ⟨by linarith [neg_abs_le s, not_lt.1 h], by linarith [le_abs_self s, not_lt.1 h]⟩
      have heq : ∀ᶠ z in 𝓝 s, Γ (u, z) = γ z := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hbigs] with z hz
        have f3 := out₃ (s := z) (by have h' : R < |z| := hz; linarith)
        simp [hΓ, w₃, f3]
      refine ⟨hsame, fun h => absurd h (not_le.2 hbigs), ?_, ?_⟩
      · rw [EventuallyEq.deriv_eq heq]
        exact hx s hs
      · rw [EventuallyEq.deriv_eq heq, (hsame (.inr hbigs.le)).2]
        exact hli s hs
    obtain ⟨⟨hsI, hv⟩, hbig, hupos, hrem, hball₁, hball₂⟩ := hJ s hsJ
    have hd : HasDerivAt γ (deriv γ s) s :=
      ((hγ.differentiableOn (by simp)).differentiableAt (hI.mem_nhds hsI)).hasDerivAt
    have hB3 : HasDerivAt (fun z => B₃ (z / R)) (deriv B₃ (s / R) * (1 / R)) s :=
      HasDerivAt.comp (h := fun z => z / R) s
        (B₃.contDiff.differentiable (n := ∞) (by simp) (s / R)).hasDerivAt
        ((hasDerivAt_id s).div_const R)
    have hBd : HasDerivAt (fun z => σ 2 u * B₃ (z / R))
        (σ 2 u * (deriv B₃ (s / R) * (1 / R))) s :=
      hB3.const_mul _
    change HasDerivAt (fun z => w₃ (u, z)) _ s at hBd
    set τ := w₃ (u, s)
    set τ' := σ 2 u * (deriv B₃ (s / R) * (1 / R))
    have hΓd : HasDerivAt (fun z => Γ (u, z))
        (deriv γ s + (τ • (κ • e0 - deriv γ s) + τ' • (γ 0 + (s * κ) • e0 - γ s))) s :=
      hd.add (hBd.smul (((((hasDerivAt_id s).mul_const κ).smul_const e0).const_add (γ 0)).sub hd
        |>.congr_deriv (by simp)))
    have hτm : τ ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg (hσm 2 u).1 B₃.nonneg,
      mul_le_one₀ (hσm 2 u).2 B₃.nonneg B₃.le_one⟩
    have hball : Γ (u, s) ∈ Metric.ball (γ 0) b₀ := by
      have h := (convex_ball (γ 0) b₀).add_smul_sub_mem hball₁ hball₂ hτm
      exact h
    have hpos : 0 < κ * deriv (fun z => Γ (u, z)) s 0 := by
      rw [hΓd.deriv]
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e0,
        PiLp.single_apply, if_true, mul_one]
      have hb : |τ'| * |γ 0 0 + s * κ - γ s 0| ≤ C * ε := by
        rcases le_or_gt |s| R with h | h
        · have h1 : |τ'| ≤ C / R := by
            simp only [τ', abs_mul, abs_div, abs_one, abs_of_pos hR, abs_of_nonneg (hσm 2 u).1]
            calc σ 2 u * (|deriv B₃ (s / R)| * (1 / R)) ≤ 1 * (C * (1 / R)) := by
                  gcongr
                  exacts [(hσm 2 u).2, by simpa [Real.norm_eq_abs] using hC (s / R)]
              _ = C / R := by ring
          have h2 : |γ 0 0 + s * κ - γ s 0| ≤ ε * R := by
            rw [abs_sub_comm, ← sub_sub]
            exact hrem.trans (by gcongr)
          calc |τ'| * |γ 0 0 + s * κ - γ s 0| ≤ C / R * (ε * R) :=
                mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
            _ = C * ε := by field_simp
        · have h1 : (fun z => B₃ (z / R)) =ᶠ[𝓝 s] fun _ => 0 := by
            filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds h] with z hz
            exact out₃ (by have hz' : R < |z| := hz; linarith)
          have h2 : deriv B₃ (s / R) * (1 / R) = 0 :=
            hB3.unique
              ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq h1)
          simp only [τ', h2, mul_zero, abs_zero, zero_mul]
          positivity
      have hCε : C * ε ≤ |κ| / 4 := by
        simp only [ε]
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [abs_nonneg κ, mul_nonneg hC0 (abs_nonneg κ)]
      have hmain : κ ^ 2 / 2 ≤ κ * ((1 - τ) * deriv γ s 0 + τ * κ) := by
        nlinarith [mul_le_mul_of_nonneg_left hbig.le (sub_nonneg.2 hτm.2), sq_nonneg κ, hτm.1]
      have herr : |κ * (τ' * (γ 0 0 + s * κ - γ s 0))| ≤ κ ^ 2 / 4 := by
        rw [abs_mul, abs_mul]
        calc |κ| * (|τ'| * |γ 0 0 + s * κ - γ s 0|) ≤ |κ| * (|κ| / 4) :=
              mul_le_mul_of_nonneg_left (hb.trans hCε) (abs_nonneg κ)
          _ = κ ^ 2 / 4 := by rw [← sq_abs κ]; ring
      nlinarith [neg_abs_le (κ * (τ' * (γ 0 0 + s * κ - γ s 0))), mul_self_pos.2 h0]
    have hne : deriv (fun z => Γ (u, z)) s 0 ≠ 0 := fun h => by
      rw [h, mul_zero] at hpos
      exact lt_irrefl _ hpos
    refine ⟨hsame, fun _ => hball_sub hball, hpos, ?_⟩
    by_cases hz : σ 2 u ≠ 0 ∧ |s| ≤ R / 16
    · have h3 := hσne 2 u hz.1
      have hΦe : Φ (u, s) = e2 := by
        have h : w₂ (u, s) = 1 := by
          simp only [w₂, hσ1 1 u (by linarith), one_mul]
          exact in₂ (by linarith [hz.2])
        simp [hΦ, h]
      rw [hΦe]
      exact linearIndependent_single_two hne
    · have hzero : τ = 0 ∧ τ' = 0 := by
        rw [not_and_or, not_not, not_le] at hz
        rcases hz with hz | hz
        · simp [τ, τ', w₃, hz]
        · have h1 : (fun z => w₃ (u, z)) =ᶠ[𝓝 s] fun _ => 0 := by
            filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hz] with z hz'
            simp only [w₃]
            rw [out₃ (s := z) (by have h' : R / 16 < |z| := hz'; linarith), mul_zero]
          exact ⟨h1.self_of_nhds, hBd.unique
            ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq h1)⟩
      have hder : deriv (fun z => Γ (u, z)) s = deriv γ s := by
        rw [hΓd.deriv, hzero.1, hzero.2]
        simp
      rw [hder]
      refine linearIndependent_of_planePart_ne_zero hv ?_
      have hlin : planePart (deriv γ s) (Φ (u, s)) = (1 - w₂ (u, s)) •
          turnLin (w₁ (u, s)) (w₁ (u, s) * θ₀) (planePart (deriv γ s) (φ s)) +
            w₂ (u, s) • ((0, 1) : ℝ × ℝ) := by
        rw [← planePart_turnCoord]
        refine Prod.ext ?_ ?_ <;>
          simp only [hΦ, e2, planePart, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            PiLp.single_apply, Prod.smul_mk, Prod.mk_add_mk, Fin.reduceEq, if_false, if_true] <;>
          ring
      rw [hlin]
      by_cases h2 : w₂ (u, s) = 0
      · rw [h2]
        simp only [sub_zero, one_smul, zero_smul, add_zero]
        have hne' : planePart (deriv γ s) (φ s) ≠ 0 := fun h => by
          simp [upPart, h, turnLin] at hupos
        exact turnLin_ne_zero hne' fun h => by
          rw [h, one_mul]
          exact hupos.ne'
      · have hu1 : 1 < 3 * u := hσne 1 u fun h => h2 (by simp [w₂, h])
        have hs1 : |s| ≤ R / 2 := by
          by_contra hh
          exact h2 (by
            simp only [w₂]
            rw [out₂ (by linarith [not_le.1 hh]), mul_zero])
        have h1 : w₁ (u, s) = 1 := by
          simp only [w₁, hσ1 0 u (by linarith), in₁ hs1, one_mul]
        rw [h1, one_mul]
        intro h
        have hz2 := congrArg Prod.snd h
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero, mul_one] at hz2
        have hw2 : w₂ (u, s) ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg (hσm 1 u).1 B₂.nonneg,
          mul_le_one₀ (hσm 1 u).2 B₂.nonneg B₂.le_one⟩
        have h2' : 0 < w₂ (u, s) := lt_of_le_of_ne hw2.1 (Ne.symm h2)
        change (1 - w₂ (u, s)) * upPart θ₀ (deriv γ s) (φ s) + w₂ (u, s) = 0 at hz2
        nlinarith [mul_nonneg (sub_nonneg.2 hw2.2) hupos.le]
  · have h3 : w₃ (u, s) = 1 := by
      simp only [w₃, hσ1 2 u (by linarith), one_mul]
      exact in₃ hs
    have h2 : w₂ (u, s) = 1 := by
      simp only [w₂, hσ1 1 u (by linarith), one_mul]
      exact in₂ (by linarith)
    exact ⟨by simp [hΓ, h3], by simp [hΦ, h2]⟩

end Skein.SLnCut
