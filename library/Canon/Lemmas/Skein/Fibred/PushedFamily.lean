/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Fibred.Push
import Canon.Lemmas.Skein.Fibred.PictureLift
import Canon.Lemmas.Skein.Fibred.GermCongr
import Canon.Lemmas.Skein.Fibred.GermPosition
import Canon.Lemmas.Reidemeister.Smooth.LocalGeneric

/-!
# A family of band germs pushed horizontally in a fibre chart

Let `G u` be a smooth family of band germs in a fibred three-manifold which moves only over the
unit disc of the base chart of a fibre chart, and let `K` be a closed picture of its cores: a
family of closed plane curves which shows the shadows of the cores over a larger disc.  The
horizontal pushes of `Skein.Fibred.IsFibreChart.eventually_exists_pushFamily`, damped in time,
move the family to families `G' u` with the same ends, and the closed pictures of their cores are
the perturbations `Reidemeister.Smooth.pertCurve` of `K` along a lift of `K` to the fibre chart.
This is the step which makes the theory of generic families of closed plane curves available
for families of band germs.

## Main results

* `Skein.Fibred.IsFibreChart.eventually_exists_pushFamily`: the horizontal pushes with small
  coefficients, damped by a function of the time, form smooth families of diffeomorphisms;
* `Skein.Fibred.exists_forall_abs_le_of_periodic`: a continuous family of periodic functions is
  bounded at the times of a compact set;
* `Skein.Fibred.IsFibreChart.exists_pushed_family`: the pushed families and their closed
  pictures.
-/

open scoped Manifold ContDiff Topology NNReal

noncomputable section

namespace Skein.Fibred

open Reidemeister Reidemeister.Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-! ## The horizontal pushes with a time factor -/

/-- **Diffeomorphisms from small displacements in a fibre chart, with a time factor.**  Let
`W (a, ·)` be a smooth family of displacements of `ℝ³`, with parameter `a` in a normed space,
which vanish outside a compact set `K` and vanish identically for `a = 0`, and let `χ` be a
smooth function with values in `[0, 1]`.  Then for every small `a` there is a smooth family of
diffeomorphisms `φ v` of `M`, fixing the points outside the image of `K`, which is the implanted
map `q ↦ q + W (χ v • a, q)`. -/
theorem IsFibreChart.exists_pos_forall_diffeomorph_family_smul [T2Space M]
    {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (h : IsFibreChart o p e ψ) {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {W : P × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hW : ContDiff ℝ ∞ W)
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K)
    (hsupp : ∀ a q, q ∉ K → W (a, q) = 0) (h0 : ∀ q, W (0, q) = 0) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχ01 : ∀ u, χ u ∈ Set.Icc (0 : ℝ) 1) :
    ∃ ε > 0, ∀ a : P, ‖a‖ < ε → ∃ φ : ℝ → M ≃ₘ⟮I, I⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × M => φ z.1 z.2) ∧
      (∀ v q, φ v (ψ q) = ψ (q + W (χ v • a, q))) ∧ ∀ v x, x ∉ ψ '' K → φ v x = x := by
  obtain ⟨ε, hε, hlip⟩ := exists_pos_forall_lipschitzWith hW hK hsupp h0
    (c := 1 / 2) (by norm_num)
  refine ⟨ε, hε, fun a ha => ?_⟩
  have hρ : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 3) => χ z.1 :=
    hχ.comp contDiff_fst
  have hin : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 3) =>
      ((χ z.1 • a, z.2) : P × EuclideanSpace ℝ (Fin 3)) :=
    (hρ.smul contDiff_const).prodMk contDiff_snd
  have hW' : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 3) => W (χ z.1 • a, z.2) :=
    hW.comp hin
  have hsmall : ∀ v : ℝ, ‖χ v • a‖ < ε := by
    intro v
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ01 v).1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg a) (hχ01 v).2) ha
  have hc : (1 / 2 : ℝ≥0) < 1 := by norm_num
  have hl : ∀ v : ℝ, LipschitzWith (1 / 2 : ℝ≥0) fun q : EuclideanSpace ℝ (Fin 3) =>
      W (χ v • a, q) := fun v => hlip _ (hsmall v)
  have hs : ∀ (v : ℝ) (q : EuclideanSpace ℝ (Fin 3)), q ∉ K → W (χ v • a, q) = 0 :=
    fun v q hq => hsupp _ q hq
  obtain ⟨φ, h1, h2, h3⟩ := h.exists_diffeomorph_family
    (W := fun z : ℝ × EuclideanSpace ℝ (Fin 3) => W (χ z.1 • a, z.2)) hW' hK hs hc hl
  exact ⟨φ, h1, h2, h3⟩

/-- **The horizontal pushes with a time factor form a smooth family of diffeomorphisms.**
Let `f` be a smooth function on the plane which vanishes outside the open disc of radius `R`,
`μ` a smooth function with compact support and `χ` a smooth function with values in `[0, 1]`.
For all coefficient vectors `b` near zero there is a smooth family of diffeomorphisms `φ u` of
`M` which in the fibre chart moves the point `q` horizontally by the polynomial field with
coefficients `b`, damped by `χ u`, by the cube of `f` of the shadow of `q` and by `μ` of its
height; `φ u` fixes the points outside the image of the chart and the points which do not lie
over the open disc of radius `R` of the base chart, and keeps the points over this disc over
it. -/
theorem IsFibreChart.eventually_exists_pushFamily [T2Space M] {o : Manifold.Orientation I M}
    {p : M → F} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {μ χ : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {R : ℝ}
    (hfR : ∀ x, f x ≠ 0 → ‖x‖ < R) (hμ : ContDiff ℝ ∞ μ) (hμc : HasCompactSupport μ)
    (hχ : ContDiff ℝ ∞ χ) (hχ01 : ∀ u, χ u ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᶠ b in 𝓝 (0 : Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)),
      ∃ φ : ℝ → M ≃ₘ⟮I, I⟯ M,
        ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × M => φ z.1 z.2) ∧
        (∀ u q, φ u (ψ q) = ψ (q + (χ u * (f (shadowL q) ^ 3 * μ (q 2))) •
          horizLift (pertField 43 23 b q))) ∧
        (∀ u x, x ∉ Set.range ψ → φ u x = x) ∧
        (∀ u x, p x ∉ e.symm '' Metric.ball 0 R → φ u x = x) ∧
        ∀ u x, p x ∈ e.symm '' Metric.ball 0 R → p (φ u x) ∈ e.symm '' Metric.ball 0 R := by
  -- the cylinder outside which nothing moves
  set K : Set (EuclideanSpace ℝ (Fin 3)) :=
    {q | shadowL q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ∧ q 2 ∈ tsupport μ}
    with hKdef
  have hK : IsCompact K := by
    have hc2 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 2 :=
      (continuous_apply 2).comp (PiLp.continuous_ofLp 2 _)
    have hcl : IsClosed K :=
      (Metric.isClosed_closedBall.preimage shadowL.continuous).inter
        ((isClosed_tsupport μ).preimage hc2)
    have hJ : Continuous fun z : EuclideanSpace ℝ (Fin 2) × ℝ =>
        (horizLift z.1 + z.2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) :
          EuclideanSpace ℝ (Fin 3)) :=
      (horizLift.continuous.comp continuous_fst).add (continuous_snd.smul continuous_const)
    refine ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R).prod hμc).image hJ
      |>.of_isClosed_subset hcl ?_
    rintro q ⟨hq1, hq2⟩
    refine ⟨(shadowL q, q 2), ⟨hq1, hq2⟩, ?_⟩
    ext i
    fin_cases i <;> simp [horizLift, shadowL]
  have hsupp : ∀ (a : Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)) q, q ∉ K →
      pushDisp 43 23 f μ (a, q) = 0 := by
    intro a q hq
    by_cases h1 : f (shadowL q) = 0
    · simp [pushDisp_apply, h1]
    · have h2 : q 2 ∉ tsupport μ := fun h2 =>
        hq ⟨mem_closedBall_zero_iff.2 (hfR _ h1).le, h2⟩
      have h3 : μ (q 2) = 0 := image_eq_zero_of_notMem_tsupport h2
      simp [pushDisp_apply, h3]
  obtain ⟨ε, hε, hall⟩ := hψ.exists_pos_forall_diffeomorph_family_smul
    (contDiff_pushDisp 43 23 hf hμ) hK hsupp (pushDisp_zero 43 23 f μ) hχ hχ01
  filter_upwards [Metric.ball_mem_nhds _ hε] with b hb
  obtain ⟨φ, h1, h2, h3⟩ := hall b (by simpa using hb)
  have hform : ∀ u q, φ u (ψ q) = ψ (q + (χ u * (f (shadowL q) ^ 3 * μ (q 2))) •
      horizLift (pertField 43 23 b q)) := by
    intro u q
    rw [h2, pushDisp_apply, pertField_smul, map_smul, smul_smul, mul_comm]
  have hout : ∀ u x, x ∉ Set.range ψ → φ u x = x := fun u x hx =>
    h3 u x fun hx' => hx (Set.image_subset_range ψ _ hx')
  have hfix : ∀ u x, p x ∉ e.symm '' Metric.ball 0 R → φ u x = x := by
    intro u x hx
    by_cases hr : x ∈ Set.range ψ
    · obtain ⟨q, rfl⟩ := hr
      have h0 : f (shadowL q) = 0 := by
        by_contra hcon
        refine hx ⟨shadowL q, mem_ball_zero_iff.2 (hfR _ hcon), ?_⟩
        rw [← hψ.chart_proj q, e.left_inv (hψ.proj_mem_source q)]
      rw [hform, h0]
      simp
    · exact hout u x hr
  refine ⟨φ, h1, hform, hout, hfix, fun u x hx => ?_⟩
  by_contra hcon
  have h4 := hfix u _ hcon
  rw [(φ u).injective h4] at hcon
  exact hcon hx

/-! ## The pushed family and its closed picture -/

/-- A jointly continuous family of periodic functions is bounded at the times of a compact
set. -/
theorem exists_forall_abs_le_of_periodic {h : ℝ → ℝ → ℝ}
    (hc : Continuous fun q : ℝ × ℝ => h q.1 q.2) {T : ℝ} (hT : 0 < T)
    (hper : ∀ u, Function.Periodic (h u) T) {A : Set ℝ} (hA : IsCompact A) :
    ∃ Z, ∀ u ∈ A, ∀ t, |h u t| ≤ Z := by
  obtain ⟨Z, hZ⟩ := (hA.prod (isCompact_Icc (a := (0 : ℝ)) (b := T))).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨Z, fun u hu t => ?_⟩
  obtain ⟨t', ht', he⟩ := (hper u).exists_mem_Ico₀ hT t
  rw [he]
  exact hZ (u, t') ⟨hu, Set.Ico_subset_Icc_self ht'⟩

/-- **The family pushed horizontally over the disc of radius `3/2`, with its closed picture.**
Let `G u` be band germs for all times `u`, jointly smooth, moving only over the closed unit disc
of the base chart of a fibre chart and regular over its complement, and let `K` be a closed
picture of radius `3` of the cores.  Then there are a smooth damping function `θ`, which is
nonzero exactly at the times of `(0, 1)` and the parameters at which `K` is in the open disc of
radius `3/2` and is flat at its zeros, and a smooth family `Γ` of space curves, immersed and
injective where `θ` does not vanish, such that for all small coefficient vectors `b` there is a
jointly smooth family `G' u` of band germs, equal to `G u` outside `(0, 1)`, moving only over the
closed disc of radius `3/2` and regular over its complement, of whose cores the perturbed family
`pertCurve 43 23 θ Γ K b` is a closed picture of radius `5/2`; the perturbed points stay in the
open disc of radius `3/2`. -/
theorem IsFibreChart.exists_pushed_family [T2Space M] [T2Space F]
    {o : Manifold.Orientation I M} {p : M → F} (hp : IsFibred o p)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ) {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → M}
    (hGs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => G q.1 i q.2)
    (hGb : ∀ u, IsBandGerm I (G u))
    (hloc : ∀ i s, (∀ u, ∀ᶠ t in 𝓝 (0 : ℝ), G u i (s, t) = G 0 i (s, t)) ∨
      ∀ u, p (G u i (s, 0)) ∈ e.symm '' Metric.closedBall 0 1)
    (hout : ∀ u, IsRegularGermOver o p (G u) (e.symm '' Metric.closedBall 0 1)ᶜ)
    {K : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hK : IsClosedPicture p e (fun u i s => G u i (s, 0)) K 3) :
    ∃ (θ : ℝ → Fin n → ℝ → ℝ) (Γ : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)),
      (∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => θ q.1 i q.2) ∧
      (∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Γ q.1 i q.2) ∧
      (∀ u i, Function.Periodic (θ u i) (2 * Real.pi)) ∧
      (∀ u i, Function.Periodic (Γ u i) (2 * Real.pi)) ∧
      (∀ u i t, θ u i t ≠ 0 ↔ u ∈ Set.Ioo (0 : ℝ) 1 ∧ ‖K u i t‖ < 3 / 2) ∧
      (∀ u i t, θ u i t = 0 → deriv (θ u i) t = 0) ∧
      (∀ u i t, θ u i t ≠ 0 → deriv (Γ u i) t ≠ 0) ∧
      (∀ u i j s t, θ u i s ≠ 0 → θ u j t ≠ 0 → Γ u i s = Γ u j t →
        SameParam (2 * Real.pi) i j s t) ∧
      ∀ᶠ b in 𝓝 (0 : Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)),
        ∃ G' : ℝ → Fin n → ℝ × ℝ → M,
          (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => G' q.1 i q.2) ∧
          (∀ u, IsBandGerm I (G' u)) ∧ (∀ u, u ∉ Set.Ioo (0 : ℝ) 1 → G' u = G u) ∧
          (∀ i s, (∀ u, ∀ᶠ t in 𝓝 (0 : ℝ), G' u i (s, t) = G' 0 i (s, t)) ∨
            ∀ u, p (G' u i (s, 0)) ∈ e.symm '' Metric.closedBall 0 (3 / 2)) ∧
          (∀ u, IsRegularGermOver o p (G' u) (e.symm '' Metric.closedBall 0 (3 / 2))ᶜ) ∧
          IsClosedPicture p e (fun u i s => G' u i (s, 0)) (pertCurve 43 23 θ Γ K b) (5 / 2) ∧
          ∀ u i t, θ u i t ≠ 0 → ‖pertCurve 43 23 θ Γ K b u i t‖ < 3 / 2 := by
  classical
  -- the cores
  have hCs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => G q.1 i (q.2, 0) := by
    intro i
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((q.1, q.2, 0) : ℝ × ℝ × ℝ) :=
      contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
    exact (hGs i).comp h1.contMDiff
  have hC : ∀ u, IsCoreSystem I fun i s => G u i (s, 0) := fun u => (hGb u).isCoreSystem
  have hint : ∀ u i s, I.IsInteriorPoint (G u i (s, 0)) := fun u => (hGb u).2.2.2.2
  -- the lift of the closed picture
  obtain ⟨Γ, hΓ, hΓper, hΓψ, hΓd, hΓinj⟩ := hK.exists_lift hψ hCs hC (ρ' := 2) (by norm_num)
  have hd2 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 2 :=
    contDiff_piLp_apply 2
  -- the heights of the lift are bounded during `[0, 1]`
  have hZ : ∃ Z : ℝ, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t, |Γ u i t 2| ≤ Z := by
    have h1 : ∀ i, ∃ Z, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t, |Γ u i t 2| ≤ Z := fun i =>
      exists_forall_abs_le_of_periodic (h := fun u t => Γ u i t 2)
        (hd2.continuous.comp (hΓ i).continuous)
        Real.two_pi_pos (fun u t => by simp only; rw [hΓper u i t]) isCompact_Icc
    choose Zf hZf using h1
    obtain ⟨Z, hZ⟩ := (Set.finite_range Zf).bddAbove
    exact ⟨Z, fun u hu i t => (hZf i u hu t).trans (hZ (Set.mem_range_self i))⟩
  obtain ⟨Z, hZ⟩ := hZ
  -- the damping functions
  set f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => Real.smoothTransition (9 / 4 - ‖x‖ ^ 2)
    with hfdef
  have hf : ContDiff ℝ ∞ f :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hfne : ∀ x, f x ≠ 0 ↔ ‖x‖ < 3 / 2 := by
    intro x
    rw [hfdef]
    simp only [ne_eq, Real.smoothTransition.zero_iff_nonpos, not_le]
    constructor
    · intro h
      nlinarith [norm_nonneg x]
    · intro h
      nlinarith [norm_nonneg x]
  set χ : ℝ → ℝ := fun u => Real.smoothTransition u * Real.smoothTransition (1 - u) with hχdef
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  have hχ01 : ∀ u, χ u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  have hχne : ∀ u, χ u ≠ 0 ↔ u ∈ Set.Ioo (0 : ℝ) 1 := by
    intro u
    rw [hχdef]
    simp only [ne_eq, mul_eq_zero, Real.smoothTransition.zero_iff_nonpos, not_or, not_le,
      Set.mem_Ioo, sub_pos]
  let μb : ContDiffBump (0 : ℝ) := ⟨|Z| + 1, |Z| + 2, by positivity, by linarith⟩
  set μ : ℝ → ℝ := fun z => μb z with hμdef
  have hμ : ContDiff ℝ ∞ μ := μb.contDiff
  have hμc : HasCompactSupport μ := μb.hasCompactSupport
  have hμ1 : ∀ z : ℝ, |z| ≤ Z → μ z = 1 := by
    intro z hz
    refine μb.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    exact hz.trans ((le_abs_self Z).trans (by linarith))
  set θ : ℝ → Fin n → ℝ → ℝ := fun u i t => χ u * (f (K u i t) ^ 3 * μ (Γ u i t 2)) with hθdef
  have hθ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => θ q.1 i q.2 := by
    intro i
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => μ (Γ q.1 i q.2 2) :=
      hμ.comp (hd2.comp (hΓ i))
    exact (hχ.comp contDiff_fst).mul (((hf.comp (hK.contDiff i)).pow 3).mul h1)
  have hθper : ∀ u i, Function.Periodic (θ u i) (2 * Real.pi) := by
    intro u i t
    simp only [hθdef]
    rw [hK.periodic u i t, hΓper u i t]
  have hθne : ∀ u i t, θ u i t ≠ 0 ↔ u ∈ Set.Ioo (0 : ℝ) 1 ∧ ‖K u i t‖ < 3 / 2 := by
    intro u i t
    constructor
    · intro h
      have h1 : χ u ≠ 0 := fun h0 => h (by simp only [hθdef, h0, zero_mul])
      have h2 : f (K u i t) ≠ 0 := fun h0 => h (by simp only [hθdef, h0]; ring)
      exact ⟨(hχne u).1 h1, (hfne _).1 h2⟩
    · rintro ⟨hu, hKt⟩
      have h1 : χ u ≠ 0 := (hχne u).2 hu
      have h2 : f (K u i t) ≠ 0 := (hfne _).2 hKt
      have h3 : μ (Γ u i t 2) = 1 := hμ1 _ (hZ u (Set.Ioo_subset_Icc_self hu) i t)
      simp only [hθdef, h3, mul_one]
      exact mul_ne_zero h1 (pow_ne_zero 3 h2)
  have hflat : ∀ u i t, θ u i t = 0 → deriv (θ u i) t = 0 := by
    intro u i t h0
    by_cases hu : χ u = 0
    · have h1 : θ u i = fun _ => 0 := by
        funext t'
        simp only [hθdef, hu, zero_mul]
      rw [h1]
      exact deriv_const t 0
    · have hg0 : f (K u i t) = 0 := by
        by_contra hcon
        exact (hθne u i t).2 ⟨(hχne u).1 hu, (hfne _).1 hcon⟩ h0
      have hsec : ContDiff ℝ ∞ fun t : ℝ => ((u, t) : ℝ × ℝ) := contDiff_const.prodMk contDiff_id
      have hg : DifferentiableAt ℝ (fun t => f (K u i t)) t :=
        ((hf.comp ((hK.contDiff i).comp hsec)).differentiable (by simp)).differentiableAt
      have hh : DifferentiableAt ℝ (fun t => μ (Γ u i t 2)) t :=
        ((hμ.comp (hd2.comp ((hΓ i).comp hsec))).differentiable (by simp)).differentiableAt
      have hd := ((hg.hasDerivAt.pow 3).mul hh.hasDerivAt).const_mul (χ u)
      have h1 : θ u i =
          fun y => χ u * ((fun t => f (K u i t)) ^ 3 * fun t => μ (Γ u i t 2)) y := rfl
      rw [h1, hd.deriv]
      simp [hg0]
  refine ⟨θ, Γ, hθ, hΓ, hθper, hΓper, hθne, hflat,
    fun u i t h => hΓd u i t (lt_trans ((hθne u i t).1 h).2 (by norm_num)),
    fun u i j s t hs ht h => hΓinj u i j s t (lt_trans ((hθne u i s).1 hs).2 (by norm_num))
      (lt_trans ((hθne u j t).1 ht).2 (by norm_num)) h, ?_⟩
  filter_upwards [hψ.eventually_exists_pushFamily hf (R := 3 / 2) (fun x hx => (hfne x).1 hx)
    hμ hμc hχ hχ01] with b hb
  obtain ⟨φ, hφs, hφψ, hφout, hφfix, hφin⟩ := hb
  -- facts on the pushes
  have hφid : ∀ u, χ u = 0 → ∀ x, φ u x = x := by
    intro u hu x
    by_cases hx : x ∈ Set.range ψ
    · obtain ⟨q, rfl⟩ := hx
      rw [hφψ, hu, zero_mul, zero_smul, add_zero]
    · exact hφout u x hx
  have hsub : ∀ {r : ℝ}, 3 / 2 ≤ r → e.symm '' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2) ⊆
      e.symm '' Metric.closedBall 0 r := fun hr =>
    Set.image_mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hr))
  have hφcl : ∀ u x {r : ℝ}, 3 / 2 ≤ r → (p (φ u x) ∈ e.symm '' Metric.closedBall 0 r ↔
      p x ∈ e.symm '' Metric.closedBall 0 r) := by
    intro u x r hr
    by_cases hx : p x ∈ e.symm '' Metric.ball 0 (3 / 2)
    · exact ⟨fun _ => hsub hr hx, fun _ => hsub hr (hφin u x hx)⟩
    · rw [hφfix u x hx]
  have hW : IsOpen (e.symm '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2))ᶜ :=
    (hψ.isCompact_symm_image (isCompact_closedBall 0 _)).isClosed.isOpen_compl
  have hcont : ∀ u i s, ContinuousAt (fun q : ℝ × ℝ => p (G u i q)) (s, 0) := fun u i s =>
    ContinuousAt.comp (hp.continuousAt (hint u i s)) ((hGb u).1 i).continuous.continuousAt
  have hfixnear : ∀ u v i s, p (G u i (s, 0)) ∉ e.symm '' Metric.closedBall 0 (3 / 2) →
      ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), φ v (G u i q) = G u i q := by
    intro u v i s hx
    filter_upwards [(hcont u i s).preimage_mem_nhds (hW.mem_nhds hx)] with q hq
    exact hφfix v _ fun hcon => hq (hsub le_rfl hcon)
  -- the shadow of a pushed core point
  have hshadow : ∀ u i s, ‖K u i (2 * Real.pi * s)‖ ≤ 5 / 2 →
      p (G u i (s, 0)) ∈ e.symm '' Metric.closedBall 0 3 →
      e (p (φ u (G u i (s, 0)))) = pertCurve 43 23 θ Γ K b u i (2 * Real.pi * s) := by
    intro u i s hn hmem
    have hKe : K u i (2 * Real.pi * s) = e (p (G u i (s, 0))) := hK.eq_of_mem u i s hmem
    by_cases hlt : ‖K u i (2 * Real.pi * s)‖ < 3 / 2
    · have hq : ψ (Γ u i (2 * Real.pi * s)) = G u i (s, 0) :=
        hΓψ u i s (lt_trans hlt (by norm_num))
      have hsh : shadowL (Γ u i (2 * Real.pi * s)) = K u i (2 * Real.pi * s) := by
        rw [← hψ.chart_proj, hq, hKe]
      rw [← hq, hφψ, hψ.chart_proj, map_add, map_smul, shadowL_horizLift, hsh]
      rfl
    · have h0 : θ u i (2 * Real.pi * s) = 0 := by
        by_contra hcon
        exact hlt ((hθne u i _).1 hcon).2
      have hfix : φ u (G u i (s, 0)) = G u i (s, 0) := by
        refine hφfix u _ fun hcon => hlt ?_
        rw [hψ.mem_symm_image_iff] at hcon
        rw [hKe]
        exact mem_ball_zero_iff.1 hcon.2
      rw [hfix, ← hKe]
      simp only [pertCurve, h0, zero_smul, add_zero]
  have hnorm : ∀ u i s, p (G u i (s, 0)) ∉ e.symm '' Metric.closedBall 0 (5 / 2) →
      5 / 2 < ‖K u i (2 * Real.pi * s)‖ := by
    intro u i s hx
    by_cases h3 : p (G u i (s, 0)) ∈ e.symm '' Metric.closedBall 0 3
    · have hKe : K u i (2 * Real.pi * s) = e (p (G u i (s, 0))) := hK.eq_of_mem u i s h3
      by_contra hcon
      refine hx ((hψ.mem_symm_image_iff).2 ⟨((hψ.mem_symm_image_iff).1 h3).1, ?_⟩)
      rw [← hKe]
      exact mem_closedBall_zero_iff.2 (not_lt.1 hcon)
    · exact lt_trans (by norm_num) (hK.lt_of_notMem u i s h3)
  refine ⟨fun u i x => φ u (G u i x), fun i => ?_, fun u => (hGb u).comp_diffeomorph (φ u),
    fun u hu => ?_, fun i s => ?_, fun u => ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod I) ∞
        (fun q : ℝ × ℝ × ℝ => (q.1, G q.1 i q.2)) :=
      contDiff_fst.contMDiff.prodMk (hGs i)
    exact hφs.comp h2
  · funext i x
    refine hφid u ?_ _
    by_contra hcon
    exact hu ((hχne u).1 hcon)
  · rcases hloc i s with h | h
    · by_cases hfar : p (G 0 i (s, 0)) ∈ e.symm '' Metric.closedBall 0 (3 / 2)
      · refine Or.inr fun u => ?_
        have hu0 : G u i (s, 0) = G 0 i (s, 0) := (h u).self_of_nhds
        show p (φ u (G u i (s, 0))) ∈ _
        rw [hφcl u _ le_rfl, hu0]
        exact hfar
      · refine Or.inl fun u => ?_
        have hfix0 : ∀ v, ∀ᶠ t in 𝓝 (0 : ℝ), φ v (G 0 i (s, t)) = G 0 i (s, t) := by
          intro v
          have h1 := hfixnear 0 v i s hfar
          rw [nhds_prod_eq] at h1
          exact h1.curry.self_of_nhds
        filter_upwards [h u, hfix0 u, hfix0 0] with t h1 h2 h3
        show φ u (G u i (s, t)) = φ 0 (G 0 i (s, t))
        rw [h1, h2, h3]
    · refine Or.inr fun u => ?_
      show p (φ u (G u i (s, 0))) ∈ _
      rw [hφcl u _ le_rfl]
      exact Set.image_mono (Metric.closedBall_subset_closedBall (by norm_num)) (h u)
  · refine ((hout u).mono (Set.compl_subset_compl.2 (Set.image_mono
      (Metric.closedBall_subset_closedBall (by norm_num))))).congr_of_eventually fun i s hs => ?_
    have hx : p (G u i (s, 0)) ∉ e.symm '' Metric.closedBall 0 (3 / 2) := fun hcon =>
      hs ((hφcl u _ le_rfl).2 hcon)
    have h1 := hfixnear u u i s hx
    rw [nhds_prod_eq] at h1
    exact h1.curry
  · exact contDiff_pertCurve_right 43 23 hθ hΓ hK.contDiff b
  · exact periodic_pertCurve 43 23 hθper hΓper hK.periodic b
  · intro u i s hmem
    have hmem' : p (G u i (s, 0)) ∈ e.symm '' Metric.closedBall 0 (5 / 2) :=
      (hφcl u _ (by norm_num)).1 hmem
    have h3 : p (G u i (s, 0)) ∈ e.symm '' Metric.closedBall 0 3 :=
      Set.image_mono (Metric.closedBall_subset_closedBall (by norm_num)) hmem'
    refine (hshadow u i s ?_ h3).symm
    rw [hK.eq_of_mem u i s h3]
    exact mem_closedBall_zero_iff.1 ((hψ.mem_symm_image_iff).1 hmem').2
  · intro u i s hnot
    have hx : p (G u i (s, 0)) ∉ e.symm '' Metric.closedBall 0 (5 / 2) := fun hcon =>
      hnot ((hφcl u _ (by norm_num)).2 hcon)
    have h1 := hnorm u i s hx
    have h0 : θ u i (2 * Real.pi * s) = 0 := by
      by_contra hcon
      have := ((hθne u i _).1 hcon).2
      linarith
    simp only [pertCurve, h0, zero_smul, add_zero]
    exact h1
  · intro u i t hne
    have ht : t = 2 * Real.pi * (t / (2 * Real.pi)) := by
      field_simp
    have hlt : ‖K u i (2 * Real.pi * (t / (2 * Real.pi)))‖ < 3 / 2 := by
      rw [← ht]
      exact ((hθne u i t).1 hne).2
    have h3 : p (G u i (t / (2 * Real.pi), 0)) ∈ e.symm '' Metric.closedBall 0 3 :=
      hK.mem_of_norm_le (by linarith)
    have hKe := hK.eq_of_mem u i _ h3
    have hball : p (G u i (t / (2 * Real.pi), 0)) ∈ e.symm '' Metric.ball 0 (3 / 2) := by
      refine (hψ.mem_symm_image_iff).2 ⟨((hψ.mem_symm_image_iff).1 h3).1, ?_⟩
      rw [← hKe]
      exact mem_ball_zero_iff.2 hlt
    have h5 := hshadow u i _ (by linarith) h3
    rw [← ht] at h5
    rw [← h5]
    exact mem_ball_zero_iff.1 ((hψ.mem_symm_image_iff).1 (hφin u _ hball)).2

end Skein.Fibred
