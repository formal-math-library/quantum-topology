/-
The trajectories over one connection between neighbouring eigenvectors of its Dirac operator.
-/
import Canon.Lemmas.MonopoleFloer.Height
import Canon.Lemmas.MonopoleFloer.Reducible.DiracFlow
import Canon.Lemmas.MonopoleFloer.Reducible.LinePoint
import Canon.Lemmas.MonopoleFloer.Signs.OrientedPaths

/-!
# Trajectories between neighbouring eigenvectors

Over one reducible connection, all trajectories in the boundary of the blow-up between two
eigenvectors whose eigenvalues are neighbours are, up to gauge, the paths in the directions of
`φ + exp (δ t) z ψ`.

## Main result

* `MonopoleFloer.exists_eq_linePath`: the trajectories.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology ComplexConjugate
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {φ ψ : Y → ℍ[ℝ]} [MeasurableSpace Y] [BorelSpace Y]
  [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {q : Field Y → Field Y} {A : Y → Fin 3 → ℝ}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (ha : IsAdmissiblePerturbation he u q) {a b : CriticalClass he u q}
  (hac : a.IsRepresentedBy he u q ⟨A, 0, φ⟩) (hbc : b.IsRepresentedBy he u q ⟨A, 0, ψ⟩)
  (hlt : rate he u q ⟨A, 0, ψ⟩ < rate he u q ⟨A, 0, φ⟩)
  (hgap : ∀ c, IsCriticalPoint he u q c → c.radius = 0 → c.form = A →
    rate he u q c ≤ rate he u q ⟨A, 0, ψ⟩ ∨ rate he u q ⟨A, 0, φ⟩ ≤ rate he u q c)

include hu hu0 hq ha hac hbc hlt hgap

/-- The trajectories over the connection which start at the eigenvector. -/
private theorem exists_eq_linePath_of_form {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ)
    (hr : ∀ t, (γ t).radius = 0) (hf : ∀ t, (γ t).form = A)
    (h0 : TendsToPoint e atBot γ ⟨A, 0, φ⟩) : ∃ z : ℂ, z ≠ 0 ∧
      γ = linePath he u A φ ψ (rate he u q ⟨A, 0, φ⟩ - rate he u q ⟨A, 0, ψ⟩) z := by
  have hn := contMDiff_direction he u hu hu0
  have hc := hac.1
  have hc' := hbc.1
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ := hc.1.1.2
  have hs := contMDiff_spinorSum hn hφ hc'.1.1.2
  obtain ⟨c₁, hc₁, h1⟩ := hγ.2.2.2.2
  have hconst {χ : Y → ℍ[ℝ]} (l : Filter ℝ) : TendsSmoothly e l (fun _ => χ) χ := fun w ε hε =>
    .of_forall fun t y => by simpa using hε
  have hl {l : Filter ℝ} [l.IsCountablyGenerated] {p : BlownUp Y} (hp : IsConfiguration e p)
      (h : TendsToPoint e l γ p) {χ : Y → ℍ[ℝ]} (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ χ) :=
    FurtherProofs.MonopoleKnot.tendsto_integral_inner he (fun _ => hχ.continuous)
      (fun t => (hγ.2.1 t).1.2.continuous) hχ.continuous hp.1.2.continuous (hconst l) h.2.2
  obtain ⟨w, hw⟩ := IsDiracFlow.exists_eq_spinorSum hu hu0 hq (ha.1 _ hc) (ha.1 _ hc') hlt hac hbc
    (fun χ hχ => hgap _ hχ rfl rfl) hγ hr hf (hγ.isDiracFlow hr hf) fun χ hχ _ _ =>
      ⟨⟨_, hl hc.1 h0 hχ.1.1.2⟩, _, hl hc₁.1.1 h1 hχ.1.1.2⟩
  set κ := rate he u q ⟨A, 0, φ⟩
  set μ := rate he u q ⟨A, 0, ψ⟩
  set E : ℝ → ℝ := fun t => Real.exp ((∫ s in (0 : ℝ)..t, rate he u q (γ s)) - κ * t)
  have hE (t : ℝ) : 0 < E t := Real.exp_pos _
  have hE' (t : ℝ) : Real.exp ((∫ s in (0 : ℝ)..t, rate he u q (γ s)) - μ * t) =
      E t * Real.exp ((κ - μ) * t) := by
    rw [← Real.exp_add]
    ring_nf
  simp only [hE'] at hw
  -- the coefficient of the first eigenvector is positive
  have h2 (z : ℂ) : Tendsto (fun t => E t * (conj z * w.1).re) atBot (𝓝 z.re) := by
    have h3 := hl hc.1 h0 (hs (z, 0))
    have h4 := integral_inner_spinorSum hu hu0 hq hc hc' hlt (z, 0) (1, 0)
    rw [show spinorSum he u φ ψ (1, 0) = φ from
      funext fun y => by simp [spinorSum_apply, spinorSMul]] at h4
    simp only [h4, mul_one, mul_zero, add_zero, Complex.conj_re] at h3
    refine h3.congr fun t => ?_
    rw [hw, integral_inner_spinorSum hu hu0 hq hc hc' hlt, map_zero, zero_mul, add_zero,
      mul_smul_comm, Complex.smul_re, smul_eq_mul]
  have h3 : w.1.im = 0 := by
    refine (one_mul _).symm.trans ((tendsto_nhds_unique ((h2 1).mul_const w.1.im)
      (((h2 Complex.I).mul_const w.1.re).congr fun t => ?_)).trans (zero_mul w.1.re))
    simp
    ring
  have h4 : 0 < w.1.re := by
    obtain ⟨t, ht⟩ := ((h2 1).eventually_const_lt one_pos).exists
    exact pos_of_mul_pos_right (by simpa using ht) (hE t).le
  have h5 : w.1 = w.1.re := Complex.ext rfl h3
  set z : ℂ := w.1.re⁻¹ • w.2
  have h6 (t : ℝ) : (γ t).spinor = spinorSum he u φ ψ (unitPair (Real.exp ((κ - μ) * t) • z)) := by
    set v := Real.exp ((κ - μ) * t) • z
    have h7 : (E t • w.1, (E t * Real.exp ((κ - μ) * t)) • w.2) =
        (E t * w.1.re) • ((1 : ℂ), v) := by
      refine Prod.ext ?_ ?_
      · change E t • w.1 = (E t * w.1.re) • (1 : ℂ)
        rw [mul_smul, Complex.real_smul (x := w.1.re), mul_one, ← h5]
      · simp only [v, z, Prod.smul_snd, smul_smul]
        congr 1
        field_simp
    have h8 : E t * w.1.re = (√(1 + ‖v‖ ^ 2))⁻¹ := by
      have h9 := (hγ.2.1 t).2.2
      simp only [← real_inner_self_eq_norm_sq] at h9
      rw [hw, h7, integral_inner_spinorSum hu hu0 hq hc hc' hlt] at h9
      have h10 : (E t * w.1.re * √(1 + ‖v‖ ^ 2)) ^ 2 = 1 := by
        refine Eq.trans ?_ h9
        rw [mul_pow, Real.sq_sqrt (by positivity), ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply]
        simp
        ring
      exact eq_inv_of_mul_eq_one_left
        ((pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).1 h10)
    rw [hw, h7, h8]
    rfl
  have h7 : γ = linePath he u A φ ψ (κ - μ) z :=
    funext fun t => BlownUp.ext (hf t) (hr t) (h6 t)
  refine ⟨z, fun hz => hlt.ne ?_, h7⟩
  have h8 : γ = fun _ => ⟨A, 0, φ⟩ := funext fun t => BlownUp.ext (hf t) (hr t) ((h6 t).trans (by
    rw [hz, smul_zero]
    exact funext fun y => by simp [unitPair, spinorSum_apply, spinorSMul]))
  rw [h8] at h1
  obtain rfl := h1.unique ⟨fun w ε hε => .of_forall fun t y => by simpa using hε,
    tendsto_const_nhds, hconst _⟩
  exact (hbc.rate_eq hu hu0 hq hc₁).2.symm

/-- **The trajectories between two neighbouring eigenvectors** in the boundary of the blow-up, up to
gauge. -/
theorem exists_eq_linePath {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ)
    (hr : ∀ t, (γ t).radius = 0) : ∃ g ∈ gaugeGroup Y, ∃ z : ℂ, z ≠ 0 ∧
      γ = fun t => (linePath he u A φ ψ (rate he u q ⟨A, 0, φ⟩ - rate he u q ⟨A, 0, ψ⟩) z t).gauge
        (e := e) he u g := by
  have hn := contMDiff_direction he u hu hu0
  have hfl : HasFlatConnection he u := by
    by_contra h
    exact ha.2.2 h _ hac.1 rfl
  obtain ⟨L, -, hL⟩ := exists_height hu hu0 hfl hq
  have h1 (t : ℝ) : (γ t).form = (γ 0).form :=
    congrArg Prod.fst ((hL a b γ hγ _ _ hac hbc).2 (by simp [BlownUp.blowDown]) t)
  obtain ⟨c₀, hc₀, h0⟩ := hγ.2.2.2.1
  obtain ⟨g, hg, rfl⟩ := hac.exists_gauge hu0 hc₀
  have hg' := inv_mem_gaugeGroup hg
  have h2 := h0.gauge hn hg' (fun t => (hγ.2.1 t).1) hc₀.1.1.1
  rw [gauge_inv_gauge hu0 hg] at h2
  have h3 (t : ℝ) : ((γ t).gauge (e := e) he u fun y => (g y)⁻¹).form = A := by
    refine funext fun y => tendsto_nhds_unique ?_ (tendsto_of_tendsSmoothly h2.1 y)
    simp only [BlownUp.gauge, gaugeField, h1]
    exact tendsto_const_nhds
  obtain ⟨z, hz, h4⟩ := exists_eq_linePath_of_form hu hu0 hq ha hac hbc hlt hgap
    (hγ.gauge hu hu0 hq hg') hr h3 h2
  refine ⟨g, hg, z, hz, funext fun t => ?_⟩
  rw [← h4]
  have h5 := gauge_inv_gauge (he := he) hu0 hg' (γ t)
  simpa only [inv_inv] using h5.symm

end MonopoleFloer
