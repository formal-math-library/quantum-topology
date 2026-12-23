/-
Closed one-forms on a solid torus made constant near its core by a cut-off differential.
-/
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold.LocalRightInverse
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.ClosedPullback
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.TubePrimitive

/-!
# Closed one-forms made constant near a core

A closed one-form on a solid torus of a tube with period `λ` on the core is, near the core, the
constant form `λ dt / 2π` plus the differential of a function which is smooth and supported near
the core.  If the form is only given off the core and has period `m` on the meridians, the
constant form is `(m dθ + λ dt) / 2π` and the function is smooth off the core.

## Main results

* `Knot.Tube.exists_cutoff_whole`: forms on the whole solid torus.
* `Knot.Tube.exists_cutoff_punctured`: forms off the core.
* `Knot.Tube.exists_cutoff`: one function for several components.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Metric Function
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Knot.Tube

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The closed solid torus of a radius is closed. -/
theorem isClosed_image_closedBall (T : Tube L) (i : Fin n) (b : ℝ) :
    IsClosed (T i '' (univ ×ˢ closedBall (0 : ℂ) b)) := by
  have h1 : T i '' (univ ×ˢ closedBall (0 : ℂ) b) =
      T i '' (Icc 0 (2 * Real.pi) ×ˢ closedBall (0 : ℂ) b) := by
    refine Subset.antisymm ?_ (image_mono (prod_mono (subset_univ _) le_rfl))
    rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    have hper : Function.Periodic (fun t => T i (t, w)) (2 * Real.pi) := fun t => T.periodic i t w
    obtain ⟨t', ht', he⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos t
    exact ⟨(t', w), ⟨Ico_subset_Icc_self ht', hw⟩, he.symm⟩
  rw [h1]
  exact ((isCompact_Icc.prod (isCompact_closedBall _ _)).image
    (T.contMDiff_self i).continuous).isClosed

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
open Classical in
/-- A function of the coordinates constant on the fibres and zero outside a closed set gives a
function on the manifold. -/
theorem exists_pushforward {F : ℝ × ℂ → M} {D : Set (ℝ × ℂ)} (hD : IsOpen D)
    (hF : ∀ p ∈ D, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ F p)
    (hFb : ∀ p ∈ D, Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) F p))
    {g : ℝ × ℂ → ℝ} (hg : ∀ p ∈ D, ContDiffAt ℝ ∞ g p)
    (hfib : ∀ p ∈ D, ∀ p' ∈ D, F p = F p' → g p = g p') {C : Set M} (hC : IsClosed C)
    (hzero : ∀ p ∈ D, F p ∉ C → g p = 0) :
    ∃ f : M → ℝ, (∀ y ∉ C, f y = 0) ∧
      (∀ y, y ∈ F '' D ∨ y ∉ C → ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ f y) ∧
      ∀ p ∈ D, ∀ u : ℝ × ℂ, mfderiv (𝓡 3) 𝓘(ℝ) f (F p) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) F p u) =
        fderiv ℝ g p u := by
  let f : M → ℝ := fun y => if hy : ∃ p ∈ D, F p = y then g hy.choose else 0
  have hfF : ∀ p ∈ D, f (F p) = g p := fun p hp => by
    have hy : ∃ p' ∈ D, F p' = F p := ⟨p, hp, rfl⟩
    simp only [f, dif_pos hy]
    exact hfib _ hy.choose_spec.1 p hp hy.choose_spec.2
  have hsupp : ∀ y ∉ C, f y = 0 := fun y hy => by
    simp only [f]
    split_ifs with h'
    · exact hzero _ h'.choose_spec.1 (by rw [h'.choose_spec.2]; exact hy)
    · rfl
  have hs : ∀ p ∈ D, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ f (F p) := fun p hp =>
    Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) (hF p hp) (hFb p hp) (f' := g)
      (contMDiffAt_iff_contDiffAt.2 (hg p hp))
      (eventually_of_mem (hD.mem_nhds hp) fun q hq => hfF q hq)
  refine ⟨f, hsupp, ?_, fun p hp u => ?_⟩
  · rintro y (⟨p, hp, rfl⟩ | hy)
    · exact hs p hp
    · exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (eventually_of_mem (hC.isOpen_compl.mem_nhds hy) hsupp)
  · have h1 := mfderiv_comp p ((hs p hp).mdifferentiableAt (by simp))
      ((hF p hp).mdifferentiableAt (by simp))
    rw [Filter.EventuallyEq.mfderiv_eq (show f ∘ F =ᶠ[𝓝 p] g from
      eventually_of_mem (hD.mem_nhds hp) fun q hq => hfF q hq), mfderiv_eq_fderiv] at h1
    exact (congrArg (fun A : ℝ × ℂ →L[ℝ] ℝ => A u) h1).symm

variable {ν : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {U : Set M}

/-- **A closed form on the whole solid torus.** -/
theorem exists_cutoff_whole (T : Tube L) (i : Fin n)
    (hTU : ∀ t w, ‖w‖ < 1 → T i (t, w) ∈ U) (hν : Manifold.IsSmoothFormOn (𝓡 3) U ν)
    (hd : ∀ x ∈ U, Manifold.extDeriv (𝓡 3) ν x = 0) {a : ℝ} (ha : 0 < a) (ha1 : 2 * a < 1)
    {w₀ : ℂ} (hw₀ : ‖w₀‖ < 1) {lam : ℝ}
    (hlam : Manifold.loopIntegral (fun t : ℝ => T i (t, w₀)) ν = lam) :
    ∃ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f ∧
      (∀ y ∉ T i '' (univ ×ˢ closedBall (0 : ℂ) (2 * a)), f y = 0) ∧
      ∀ t w, ‖w‖ < a → ∀ u : ℝ × ℂ,
        ν (T i (t, w)) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, w) u] =
          lam / (2 * Real.pi) * u.1 + (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ) f (T i (t, w))
            (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, w) u)) := by
  set D : Set (ℝ × ℂ) := univ ×ˢ ball (0 : ℂ) 1 with hDdef
  have hDo : IsOpen D := isOpen_univ.prod isOpen_ball
  have hDc : Convex ℝ D := convex_univ.prod (convex_ball _ _)
  have hTs : ∀ p : ℝ × ℂ, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T i) p := T.contMDiff_self i
  obtain ⟨h, hhon, hhd⟩ := Manifold.exists_primitive_of_convex hDo hDc
    (show ((0, 0) : ℝ × ℂ) ∈ D by simp [D]) (fun p _ => hTs p)
    (fun p hp => hTU _ _ (mem_ball_zero_iff.1 hp.2)) hν hd
  set A : ℝ × ℂ →L[ℝ] ℝ := (lam / (2 * Real.pi)) • ContinuousLinearMap.fst ℝ ℝ ℂ with hA
  set vt : ℝ × ℂ := (2 * Real.pi, 0)
  have hAvt : A vt = lam := by simp [A, vt]
  have hstep : ∀ p ∈ D, h (p + vt) - A (p + vt) = h p - A p := by
    intro p hp
    have hcurve := Manifold.loopIntegral_eq_sub hDo (hhon.of_le (by simp)) hhd
      (fun q _ => (hTs q).mdifferentiableAt (by simp)) (a := fun s : ℝ => (s, w₀))
      (contDiff_id.prodMk contDiff_const) (fun s => by simpa [D] using hw₀)
    have hshift := Manifold.primitive_add_sub_eq hDo hDc (fun q _ => hTs q) hhon hhd (v := vt)
      (fun q hq => ⟨mem_univ _, by simpa [vt] using hq.2⟩)
      (fun q _ => by rw [show q + vt = (q.1 + 2 * Real.pi, q.2) by simp [vt, Prod.ext_iff]]
                     exact T.periodic i q.1 q.2) hp (show ((0, w₀) : ℝ × ℂ) ∈ D by simpa [D] using hw₀)
    rw [hlam] at hcurve
    have he : ((0, w₀) : ℝ × ℂ) + vt = (2 * Real.pi, w₀) := by simp [vt]
    rw [he] at hshift
    rw [map_add, hAvt]
    linarith
  have hfib : ∀ p ∈ D, ∀ p' ∈ D, T i p = T i p' → h p - A p = h p' - A p' := by
    intro p hp p' hp' he
    obtain ⟨-, hw, k, hk⟩ := T.injective he
    have hper : Periodic (fun t : ℝ => h (t, p'.2) - A (t, p'.2)) (2 * Real.pi) := fun t => by
      have := hstep (t, p'.2) ⟨mem_univ _, hp'.2⟩
      simpa [vt] using this
    have := hper.int_mul k p'.1
    rw [show p = (p'.1 + k * (2 * Real.pi), p'.2) from Prod.ext (by dsimp; linarith) hw]
    exact this
  let χ : ContDiffBump (0 : ℂ) := ⟨a, 2 * a, ha, by linarith⟩
  have hC := T.isClosed_image_closedBall i (2 * a)
  obtain ⟨f, hf0, hfs, hfd⟩ := exists_pushforward hDo (fun p _ => hTs p)
    (fun p _ => T.mfderiv_self_bijective i p) (g := fun p => χ p.2 * (h p - A p))
    (fun p hp => (χ.contDiff.contDiffAt.comp p contDiffAt_snd).mul
      ((hhon.contDiffAt (hDo.mem_nhds hp)).sub A.contDiff.contDiffAt))
    (fun p hp p' hp' he => by
      rw [hfib p hp p' hp' he, (T.injective he).2.1])
    hC (fun p _ hpC => by
      have : 2 * a < ‖p.2‖ := lt_of_not_ge fun hle =>
        hpC ⟨p, ⟨mem_univ _, by simpa using hle⟩, rfl⟩
      rw [χ.zero_of_le_dist (by rw [dist_zero_right]; exact this.le), zero_mul])
  refine ⟨f, fun y => hfs y ?_, hf0, fun t w hw u => ?_⟩
  · by_cases hy : y ∈ T i '' (univ ×ˢ closedBall (0 : ℂ) (2 * a))
    · obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hy
      exact Or.inl ⟨p, ⟨mem_univ _, by
        rw [mem_ball_zero_iff]; exact lt_of_le_of_lt (by simpa using hp) ha1⟩, rfl⟩
    · exact Or.inr hy
  · have hp : ((t, w) : ℝ × ℂ) ∈ D := ⟨mem_univ _, by
      rw [mem_ball_zero_iff]; linarith⟩
    have hev : (fun p : ℝ × ℂ => χ p.2 * (h p - A p)) =ᶠ[𝓝 (t, w)] fun p => h p - A p := by
      filter_upwards [(continuous_snd.norm).continuousAt.eventually_lt continuousAt_const
        (show ‖((t, w) : ℝ × ℂ).2‖ < a from hw)] with p hp
      rw [χ.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact hp.le), one_mul]
    rw [hfd _ hp, hev.fderiv_eq, fderiv_fun_sub
      ((hhon.contDiffAt (hDo.mem_nhds hp)).differentiableAt (by simp)) A.differentiableAt,
      ← hhd _ hp, ContinuousLinearMap.fderiv]
    show _ = _ + (fderiv ℝ h (t, w) u - lam / (2 * Real.pi) * u.1)
    ring

/-- **A closed form off the core.** -/
theorem exists_cutoff_punctured (T : Tube L) (i : Fin n)
    (hTU : ∀ t w, w ≠ 0 → ‖w‖ < 1 → T i (t, w) ∈ U) (hν : Manifold.IsSmoothFormOn (𝓡 3) U ν)
    (hd : ∀ x ∈ U, Manifold.extDeriv (𝓡 3) ν x = 0) {a : ℝ} (ha : 0 < a) (ha1 : 2 * a < 1)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {m : ℝ}
    (hm : Manifold.loopIntegral (fun s : ℝ => T i (0, ρ * Complex.exp (s * Complex.I))) ν = m)
    {w₀ : ℂ} (hw₀ : w₀ ≠ 0) (hw₀1 : ‖w₀‖ < 1) {lam : ℝ}
    (hlam : Manifold.loopIntegral (fun t : ℝ => T i (t, w₀)) ν = lam) :
    ∃ f : M → ℝ, (∀ y ∉ range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ f y) ∧
      (∀ y ∉ T i '' (univ ×ˢ closedBall (0 : ℂ) (2 * a)), f y = 0) ∧
      ∀ t w, w ≠ 0 → ‖w‖ < a → ∀ u : ℝ × ℂ,
        ν (T i (t, w)) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, w) u] =
          m / (2 * Real.pi) * (u.2 / w).im + lam / (2 * Real.pi) * u.1 +
            (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ) f (T i (t, w))
              (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, w) u)) := by
  set F : ℝ × ℂ → M := fun p => T i (p.1, Complex.exp p.2) with hFdef
  obtain ⟨hF, hFb⟩ := T.contMDiff_logTube i
  have hDo : IsOpen logDomain := isOpen_lt (Complex.continuous_re.comp continuous_snd)
    continuous_const
  have hDc : Convex ℝ logDomain :=
    convex_halfSpace_lt (Complex.reLm.comp (LinearMap.snd ℝ ℝ ℂ)).isLinear 0
  have hDU : MapsTo F logDomain U := fun p hp => hTU _ _ (Complex.exp_ne_zero _) (by
    rw [Complex.norm_exp]; exact Real.exp_lt_one_iff.2 hp)
  set c₁ : ℝ × ℂ := (0, (Real.log ρ : ℂ))
  have hc₁ : c₁ ∈ logDomain := by simp [c₁, Real.log_neg hρ0 hρ1]
  obtain ⟨h, hhon, hhd⟩ :=
    Manifold.exists_primitive_of_convex hDo hDc hc₁ (fun p _ => hF p) hDU hν hd
  set A : ℝ × ℂ →L[ℝ] ℝ := (lam / (2 * Real.pi)) • ContinuousLinearMap.fst ℝ ℝ ℂ +
    (m / (2 * Real.pi)) • Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ) with hA
  set vt : ℝ × ℂ := (2 * Real.pi, 0)
  set vθ : ℝ × ℂ := (0, ((2 * Real.pi : ℝ) : ℂ) * Complex.I)
  have hAvt : A vt = lam := by simp [A, vt]
  have hAvθ : A vθ = m := by simp [A, vθ]
  have hθ : ∀ p ∈ logDomain, h (p + vθ) - A (p + vθ) = h p - A p := by
    intro p hp
    have hcurve := Manifold.loopIntegral_eq_sub hDo (hhon.of_le (by simp)) hhd
      (fun q _ => (hF q).mdifferentiableAt (by simp))
      (a := fun s : ℝ => ((0 : ℝ), (Real.log ρ : ℂ) + s * Complex.I))
      (contDiff_const.prodMk (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)))
      (fun s => by simp [Real.log_neg hρ0 hρ1])
    have hshift := Manifold.primitive_add_sub_eq hDo hDc (fun q _ => hF q) hhon hhd (v := vθ)
      (fun q hq => by simpa [vθ] using hq)
      (fun q _ => by simp [vθ, Complex.exp_add, Complex.exp_two_pi_mul_I]) hp hc₁
    have e0 : ((0 : ℝ), (Real.log ρ : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) = c₁ := by simp [c₁]
    have e1 : ((0 : ℝ), (Real.log ρ : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I) = c₁ + vθ := by
      simp [c₁, vθ]
    rw [e0, e1] at hcurve
    have ecurve : (fun s : ℝ => T i (0, ρ * Complex.exp (s * Complex.I))) =
        fun s : ℝ => F ((0 : ℝ), (Real.log ρ : ℂ) + s * Complex.I) := funext fun s => by
      simp only [F, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ0]
    rw [ecurve, hcurve] at hm
    rw [map_add, hAvθ]
    linarith
  have hwlog : ((0 : ℝ), Complex.log w₀) ∈ logDomain := by
    simpa [Complex.log_re] using Real.log_neg (norm_pos_iff.2 hw₀) hw₀1
  have ht : ∀ p ∈ logDomain, h (p + vt) - A (p + vt) = h p - A p := by
    intro p hp
    have hcurve := Manifold.loopIntegral_eq_sub hDo (hhon.of_le (by simp)) hhd
      (fun q _ => (hF q).mdifferentiableAt (by simp))
      (a := fun s : ℝ => (s, Complex.log w₀)) (contDiff_id.prodMk contDiff_const)
      (fun s => by simpa using hwlog)
    have hshift := Manifold.primitive_add_sub_eq hDo hDc (fun q _ => hF q) hhon hhd (v := vt)
      (fun q hq => by simpa [vt] using hq) (fun q _ => by simp [vt, T.periodic]) hp hwlog
    rw [show ((0 : ℝ), Complex.log w₀) + vt = (2 * Real.pi, Complex.log w₀) by simp [vt]] at hshift
    rw [show (fun t : ℝ => T i (t, w₀)) = fun t : ℝ => F (t, Complex.log w₀) from
      funext fun t => by simp only [F, Complex.exp_log hw₀], hcurve] at hlam
    rw [map_add, hAvt]
    linarith
  have hfib : ∀ p ∈ logDomain, ∀ p' ∈ logDomain, F p = F p' → h p - A p = h p' - A p' := by
    intro p hp p' hp' he
    obtain ⟨-, hw, k, hk⟩ := T.injective he
    obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 hw
    set G : ℝ × ℂ → ℝ := fun x => h x - A x
    have hper1 : Periodic (fun t : ℝ => G (t, p.2)) (2 * Real.pi) := fun t => by
      have := ht (t, p.2) hp
      simpa [vt, G] using this
    have hper2 : Periodic (fun s : ℝ => G (p'.1, p'.2 + s * Complex.I)) (2 * Real.pi) := fun s => by
      have := hθ (p'.1, p'.2 + s * Complex.I) (by simpa using hp')
      simp only [G] at this ⊢
      rw [show ((p'.1, p'.2 + s * Complex.I) : ℝ × ℂ) + vθ =
        (p'.1, p'.2 + ((s + 2 * Real.pi : ℝ) : ℂ) * Complex.I) by simp [vθ]; ring] at this
      exact this
    have e1 : G p = G (p'.1, p.2) := by
      have : G (p'.1 + k * (2 * Real.pi), p.2) = G (p'.1, p.2) := hper1.int_mul k p'.1
      rw [show p'.1 + k * (2 * Real.pi) = p.1 by linarith] at this
      exact this
    have e2 : G (p'.1, p.2) = G p' := by
      have : G (p'.1, p'.2 + ((0 + j * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
          G (p'.1, p'.2 + ((0 : ℝ) : ℂ) * Complex.I) := hper2.int_mul j 0
      simp only [zero_add, Complex.ofReal_zero, zero_mul, add_zero] at this
      rw [hj]
      convert this using 3
      push_cast
      ring
    exact e1.trans e2
  let χ : ContDiffBump (0 : ℂ) := ⟨a, 2 * a, ha, by linarith⟩
  have hC := T.isClosed_image_closedBall i (2 * a)
  obtain ⟨f, hf0, hfs, hfd⟩ := exists_pushforward hDo (fun p _ => hF p) (fun p _ => hFb p)
    (g := fun p => χ (Complex.exp p.2) * (h p - A p))
    (fun p hp => (χ.contDiff.contDiffAt.comp p
      (Complex.contDiff_exp.comp contDiff_snd).contDiffAt).mul
      ((hhon.contDiffAt (hDo.mem_nhds hp)).sub A.contDiff.contDiffAt))
    (fun p hp p' hp' he => by rw [hfib p hp p' hp' he, (T.injective he).2.1])
    hC (fun p _ hpC => by
      have : 2 * a < ‖Complex.exp p.2‖ := lt_of_not_ge fun hle =>
        hpC ⟨(p.1, Complex.exp p.2), ⟨mem_univ _, by simpa using hle⟩, rfl⟩
      rw [χ.zero_of_le_dist (by rw [dist_zero_right]; exact this.le), zero_mul])
  have hrng : ∀ t (w : ℂ), w ≠ 0 → ‖w‖ < 1 → ∃ p ∈ logDomain, F p = T i (t, w) ∧ p.1 = t ∧
      Complex.exp p.2 = w := fun t w hw0 hw1 =>
    ⟨(t, Complex.log w), by simpa [Complex.log_re] using Real.log_neg (norm_pos_iff.2 hw0) hw1,
      by simp only [F, Complex.exp_log hw0], rfl, Complex.exp_log hw0⟩
  refine ⟨f, fun y hy => hfs y ?_, hf0, fun t w hw0 hw u => ?_⟩
  · by_cases hyC : y ∈ T i '' (univ ×ˢ closedBall (0 : ℂ) (2 * a))
    · obtain ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := hyC
      have hw0 : w ≠ 0 := by rintro rfl; exact hy ⟨t, (T.core i t).symm⟩
      obtain ⟨p, hp, hpy, -⟩ := hrng t w hw0 (lt_of_le_of_lt (by simpa using hw) ha1)
      exact Or.inl ⟨p, hp, hpy⟩
    · exact Or.inr hyC
  · obtain ⟨⟨t', z⟩, hp, -, rfl, rfl⟩ := hrng t w hw0 (by linarith)
    set u' : ℝ × ℂ := (u.1, u.2 / Complex.exp z)
    have he : HasFDerivAt (fun p : ℝ × ℂ => (p.1, Complex.exp p.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          (Complex.exp z • ContinuousLinearMap.snd ℝ ℝ ℂ)) (t', z) :=
      hasFDerivAt_fst.prodMk
        ((hasFDerivAt_snd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℂ) (t', z)).cexp)
    have hdF : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) F (t', z) u' =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t', Complex.exp z) u := by
      rw [show F = T i ∘ fun p : ℝ × ℂ => (p.1, Complex.exp p.2) from rfl,
        mfderiv_comp (t', z) ((T.contMDiff_self i).mdifferentiableAt (by simp))
          he.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, he.fderiv]
      refine congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t', Complex.exp z)) (Prod.ext rfl ?_)
      show Complex.exp z * (u.2 / Complex.exp z) = u.2
      rw [mul_div_cancel₀ _ (Complex.exp_ne_zero _)]
    have hev : (fun p : ℝ × ℂ => χ (Complex.exp p.2) * (h p - A p)) =ᶠ[𝓝 (t', z)]
        fun p => h p - A p := by
      filter_upwards [((Complex.continuous_exp.comp continuous_snd).norm).continuousAt.eventually_lt
        continuousAt_const (show ‖Complex.exp ((t', z) : ℝ × ℂ).2‖ < a from hw)] with p hp
      rw [χ.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact hp.le), one_mul]
    show ν (F (t', z)) _ = _ + (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ) f (F (t', z)) _)
    rw [← hdF, hfd _ hp, hev.fderiv_eq, fderiv_fun_sub
      ((hhon.contDiffAt (hDo.mem_nhds hp)).differentiableAt (by simp)) A.differentiableAt,
      ← hhd _ hp, ContinuousLinearMap.fderiv]
    show _ = _ + (fderiv ℝ h (t', z) u' -
      (lam / (2 * Real.pi) * u.1 + m / (2 * Real.pi) * (u.2 / Complex.exp z).im))
    ring

/-- **One function for several components.**  Let `ν` be closed on `U`, which contains the solid
tori of the components in `J` off their cores, and each of these cores either lies in `U` or
misses it.  Then `ν` less the differential of a function on `U`, supported in the solid tori of
radius `2a`, is constant on those of radius `a`, with the periods of `ν` as coefficients, and the
function vanishes on the solid tori where `ν` does. -/
theorem exists_cutoff (T : Tube L) {J : Set (Fin n)} (hν : Manifold.IsSmoothFormOn (𝓡 3) U ν)
    (hd : ∀ x ∈ U, Manifold.extDeriv (𝓡 3) ν x = 0)
    (hTU : ∀ i ∈ J, ∀ t w, w ≠ 0 → ‖w‖ < 1 → T i (t, w) ∈ U)
    (hcore : ∀ i ∈ J, (∀ t, L i t ∈ U) ∨ ∀ t, L i t ∉ U) {a : ℝ} (ha : 0 < a)
    (ha1 : 2 * a < 1) :
    ∃ f : M → ℝ, (∀ y ∈ U, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ f y) ∧
      (∀ y, (∀ i ∈ J, y ∉ T i '' (univ ×ˢ closedBall (0 : ℂ) (2 * a))) → f y = 0) ∧
      (∀ i ∈ J, (∀ t w, ‖w‖ < 1 → T i (t, w) ∈ U → ν (T i (t, w)) = 0) →
        ∀ y ∈ T i '' (univ ×ˢ closedBall (0 : ℂ) (2 * a)), f y = 0) ∧
      ∀ i ∈ J, ∀ t w, ‖w‖ < a → T i (t, w) ∈ U → ∀ u : ℝ × ℂ,
        (ν (T i (t, w)) - Manifold.extDeriv (𝓡 3) (Manifold.zeroForm (𝓡 3) f) (T i (t, w)))
            ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, w) u] =
          Manifold.loopIntegral (fun s : ℝ => T i (0, a * Complex.exp (s * Complex.I))) ν /
              (2 * Real.pi) * (u.2 / w).im +
            Manifold.loopIntegral (fun s : ℝ => T i (s, (a : ℂ))) ν / (2 * Real.pi) * u.1 := by
  classical
  set C : Fin n → Set M := fun i => T i '' (univ ×ˢ closedBall (0 : ℂ) (2 * a)) with hCdef
  set μ : Fin n → ℝ := fun i =>
    Manifold.loopIntegral (fun s : ℝ => T i (0, a * Complex.exp (s * Complex.I))) ν with hμ
  set lam : Fin n → ℝ := fun i => Manifold.loopIntegral (fun s : ℝ => T i (s, (a : ℂ))) ν with hlam
  have ha' : ‖(a : ℂ)‖ = a := by simp [abs_of_pos ha]
  have hnorm : ∀ s : ℝ, ‖(a : ℂ) * Complex.exp (s * Complex.I)‖ = a := fun s => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, ha', mul_one]
  have hone : ∀ i, ∃ f : M → ℝ, (∀ y ∉ C i, f y = 0) ∧
      (i ∈ J → (∀ y ∈ U, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ f y) ∧
        ((∀ t w, ‖w‖ < 1 → T i (t, w) ∈ U → ν (T i (t, w)) = 0) → ∀ y, f y = 0) ∧
        ∀ t w, ‖w‖ < a → T i (t, w) ∈ U → ∀ u : ℝ × ℂ,
          ν (T i (t, w)) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, w) u] =
            μ i / (2 * Real.pi) * (u.2 / w).im + lam i / (2 * Real.pi) * u.1 +
              (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ) f (T i (t, w))
                (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, w) u))) := by
    intro i
    by_cases hiJ : i ∈ J
    swap
    · exact ⟨fun _ => 0, fun _ _ => rfl, fun h => absurd h hiJ⟩
    by_cases hz : ∀ t w, ‖w‖ < 1 → T i (t, w) ∈ U → ν (T i (t, w)) = 0
    · have hloop : ∀ (w : ℝ → ℂ) (t : ℝ → ℝ), (∀ s, ‖w s‖ = a) →
          Manifold.loopIntegral (fun s => T i (t s, w s)) ν = 0 := fun w t hw => by
        refine (intervalIntegral.integral_congr fun s _ => ?_).trans intervalIntegral.integral_zero
        show ν (T i (t s, w s)) _ = 0
        rw [hz _ _ (by rw [hw]; linarith) (hTU i hiJ _ _ (norm_pos_iff.1 (by rw [hw]; exact ha))
          (by rw [hw]; linarith))]
        rfl
      refine ⟨fun _ => 0, fun _ _ => rfl, fun _ => ⟨fun _ _ => contMDiffAt_const,
        fun _ _ => rfl, fun t w hw hwU u => ?_⟩⟩
      rw [hz t w (by linarith) hwU, show μ i = 0 from hloop _ (fun _ => 0) hnorm,
        show lam i = 0 from hloop (fun _ => (a : ℂ)) id fun _ => ha', mfderiv_const]
      show (0 : ℝ) = _ + (0 : ℝ)
      simp
    rcases hcore i hiJ with hin | hout
    · have hTU' : ∀ t w, ‖w‖ < 1 → T i (t, w) ∈ U := fun t w hw => by
        by_cases hw0 : w = 0
        · rw [hw0, T.core]; exact hin t
        · exact hTU i hiJ t w hw0 hw
      obtain ⟨f, hfs, hf0, hfd⟩ := T.exists_cutoff_whole i hTU' hν hd ha ha1
        (w₀ := (a : ℂ)) (by rw [ha']; linarith) (lam := lam i) rfl
      have hμ0 : μ i = 0 := by
        have hDo : IsOpen (univ ×ˢ ball (0 : ℂ) 1 : Set (ℝ × ℂ)) := isOpen_univ.prod isOpen_ball
        obtain ⟨h, hhon, hhd⟩ := Manifold.exists_primitive_of_convex hDo
          (convex_univ.prod (convex_ball _ _))
          (show ((0, 0) : ℝ × ℂ) ∈ univ ×ˢ ball (0 : ℂ) 1 by simp)
          (fun p _ => T.contMDiff_self i p)
          (fun p hp => hTU' _ _ (mem_ball_zero_iff.1 hp.2)) hν hd
        have := Manifold.loopIntegral_eq_sub hDo (hhon.of_le (by simp)) hhd
          (fun q _ => (T.contMDiff_self i q).mdifferentiableAt (by simp))
          (a := fun s : ℝ => ((0 : ℝ), (a : ℂ) * Complex.exp (s * Complex.I)))
          (contDiff_const.prodMk (contDiff_const.mul
            (Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const))))
          (fun s => ⟨mem_univ _, by rw [mem_ball_zero_iff, hnorm]; linarith⟩)
        simpa [Complex.exp_two_pi_mul_I] using this
      refine ⟨f, hf0, fun _ => ⟨fun y _ => hfs y, fun hz' => absurd hz' hz, fun t w hw _ u => ?_⟩⟩
      rw [hμ0, zero_div, zero_mul, zero_add]
      exact hfd t w hw u
    · obtain ⟨f, hfs, hf0, hfd⟩ := T.exists_cutoff_punctured i (hTU i hiJ) hν hd ha ha1 ha
        (by linarith) (m := μ i) rfl (w₀ := (a : ℂ)) (by simpa using ha.ne')
        (by rw [ha']; linarith) (lam := lam i) rfl
      have hcoreU : ∀ t w, T i (t, w) ∈ U → w ≠ 0 := fun t w hwU hw0 => by
        rw [hw0, T.core] at hwU
        exact hout t hwU
      refine ⟨f, hf0, fun _ => ⟨fun y hy => hfs y ?_,
        fun hz' => absurd hz' hz,
        fun t w hw hwU u => hfd t w (hcoreU t w hwU) hw u⟩⟩
      rintro ⟨t, rfl⟩
      exact hout t hy
  choose f hf0 hf using hone
  set F : M → ℝ := fun y => ∑ i ∈ Finset.univ.filter (· ∈ J), f i y with hFdef
  have hC : ∀ i, IsClosed (C i) := fun i => T.isClosed_image_closedBall i _
  have hdisj : ∀ i j, j ≠ i → ∀ y ∈ C i, y ∉ C j := by
    rintro i j hij _ ⟨p, -, rfl⟩ ⟨p', -, he⟩
    exact hij (T.injective he).1
  have hFC : ∀ i ∈ J, ∀ y, (∀ j, j ≠ i → y ∉ C j) → F y = f i y := fun i hi y hy =>
    Finset.sum_eq_single i (fun j _ hj => hf0 j y (hy j hj))
      fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩) h
  have hFs : ∀ y ∈ U, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ F y := fun y hy =>
    ContMDiffAt.sum fun i hi => (hf i (Finset.mem_filter.1 hi).2).1 y hy
  refine ⟨F, hFs, fun y hy => Finset.sum_eq_zero fun i hi =>
      hf0 i y (hy i (Finset.mem_filter.1 hi).2),
    fun i hi hz y hy => ?_, fun i hi t w hw hwU u => ?_⟩
  · rw [hFC i hi y fun j hj => hdisj i j hj y hy]
    exact (hf i hi).2.1 hz y
  · have hp : T i (t, w) ∈ C i := ⟨(t, w), ⟨mem_univ _, by simp; linarith⟩, rfl⟩
    have hev : F =ᶠ[𝓝 (T i (t, w))] f i := by
      filter_upwards [(isClosed_iUnion_of_finite fun j : {j // j ≠ i} => hC j).isOpen_compl.mem_nhds
        (show T i (t, w) ∈ (⋃ j : {j // j ≠ i}, C j)ᶜ by
          simpa using fun j hj => hdisj i j hj _ hp)] with y hy
      exact hFC i hi y fun j hj hyj => hy (mem_iUnion.2 ⟨⟨j, hj⟩, hyj⟩)
    rw [ContinuousAlternatingMap.sub_apply, Manifold.extDeriv_zeroForm_apply (hFs _ hwU),
      hev.mfderiv_eq]
    exact sub_eq_iff_eq_add.2 ((hf i hi).2.2 t w hw hwU u)

end Knot.Tube

end
