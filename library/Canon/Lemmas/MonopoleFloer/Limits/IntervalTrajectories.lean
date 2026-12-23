/-
Trajectories on intervals in Coulomb gauge, with bounds.
-/
import Canon.Lemmas.MonopoleFloer.Limits.Trajectories

/-!
# Trajectories on intervals in Coulomb gauge

A trajectory on an interval is a line in Coulomb gauge on a smaller interval.  The bounds depend on
the energy and the growth of the perturbation only, not on the length of the interval.

## Main results

* `MonopoleFloer.IsTrajectoryOn.gauge`: gauge transforms of trajectories.
* `MonopoleFloer.IsTrajectoryOn.timeDeriv_blowDown`: the velocity below a trajectory.
* `MonopoleFloer.exists_isCoulombPath_Icc`: the bounds for trajectories on intervals.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields contMDiff_slice)
open FarTopology.InstantonClosed.Cylinder (exists_norm_le_of_tendsto)
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten (direction contMDiff_direction spinorSMul)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

section

variable {q : ℝ → Field Y → Field Y} (hq : ∀ t, IsTame e.isFrame u (q t)) {I : Set ℝ}
  {γ : ℝ → BlownUp Y} (h : IsTrajectoryOn e.isFrame u q I γ)
include hu hu0 hq h

/-- **Gauge transforms of trajectories** on a set of times. -/
theorem IsTrajectoryOn.gauge {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) :
    IsTrajectoryOn e.isFrame u q I fun t => (γ t).gauge e.isFrame u g where
  isSmoothTangentPath := ⟨isSmoothFamily_gaugeField e.isFrame hu hu0 h.isSmoothTangentPath.1
    (G := fun _ => g) (hg.1.comp contMDiff_snd) fun _ => hg.2, h.isSmoothTangentPath.2⟩
  isConfiguration t := (h.isConfiguration t).gauge (contMDiff_direction e.isFrame u hu hu0) hg hu0
  tangentTimeDeriv_eq t ht := by
    rw [blownGradient_gauge hu hu0 (hq t) hg (h.isConfiguration t).1, tangentTimeDeriv_gauge hu0 hg,
      h.tangentTimeDeriv_eq t ht]
    exact Prod.ext rfl (Prod.ext rfl (funext fun y => by simp [turnTangent, spinorSMul]))

/-- The pairs below a trajectory move against the gradient. -/
theorem IsTrajectoryOn.timeDeriv_blowDown {t : ℝ} (ht : t ∈ I) :
    timeDeriv 1 (fun t => (γ t).blowDown) t = -gradient e.isFrame u (q t) (γ t).blowDown := by
  rw [FurtherProofs.MonopoleKnot.timeDeriv_blowDown h.isSmoothTangentPath,
    h.tangentTimeDeriv_eq t ht,
    ← pushTangent_blownGradient_of_isTame hu hu0 (hq t) (h.isConfiguration t).1]
  refine Prod.ext rfl ?_
  simp [pushTangent, neg_add_rev, add_comm]

end

variable [ConnectedSpace Y] (A B : ℝ)
include hu hu0

/-- **Trajectories on intervals in Coulomb gauge** have bounds which depend on the energy and the
growth of the perturbation only, after a gauge transformation which is constant in time. -/
theorem exists_isCoulombPath_Icc : ∃ M, ∀ p : ℝ → Field Y → Field Y,
    (∀ t, IsTame e.isFrame u (p t)) → (∀ t, IsLinearlyBounded e.toFun B (p t)) →
    ∀ (γ : ℝ → BlownUp Y) (a b t : ℝ), IsTrajectoryOn e.isFrame u p (Icc a b) γ →
      ∫ τ in a..b, fieldNorm e.toFun 0 (gradient e.isFrame u (p τ) (γ τ).blowDown) ^ 2 ≤ A →
      t ∈ Icc (a + 1) (b - 1) →
      ∃ g ∈ gaugeGroup Y, ∃ (θ : _) (v w : ℝ → FrameFields e.isFrame SpinorPair),
        IsCoulombPath u (fun t => (γ t).gauge e.isFrame u g) θ v ∧
        IsLineOver u (Icc (a + 1) (b - 1)) p v w ∧
        IsFiniteLine u p M (Icc (a + 1) (b - 1)) w ∧ ‖w t‖ ≤ M := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator (e := e) hu hu0 hn
  have hj := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_formEnergy_le (e := e) hu hu0 B
  obtain ⟨W, hW⟩ := exists_stoppedForms e.isFrame hn C₁ A
  obtain ⟨C₂, hC₂⟩ := exists_norm_le_add (e := e) hu hu0 W
  obtain ⟨K, hK0, hK⟩ := exists_sq_le_fieldInner e.isFrame hu hu0 B
  obtain ⟨C₃, hC₃⟩ := exists_fieldNorm_gaugeField_le_of_gradient e.isFrame hu hu0 (K * (1 + √A))
  refine ⟨max (A + C₂ + 1) (2 * (C₃ + 4 * √A) + C₂), fun p hp hB γ a b t hγ hA ht => ?_⟩
  set G : ℝ → ℝ := fun τ => fieldNorm e.toFun 0 (timeDeriv 1 (fun t => (γ t).blowDown) τ) ^ 2
  have hbs {γ : ℝ → BlownUp Y} (hγ : IsTrajectoryOn e.isFrame u p (Icc a b) γ) :
      IsSmoothFamily fun t => (γ t).blowDown :=
    ⟨hγ.isSmoothTangentPath.1.1,
      (hγ.isSmoothTangentPath.2.contMDiff.comp contMDiff_fst).smul hγ.isSmoothTangentPath.1.2⟩
  have hG : Continuous G := (continuous_fieldNorm_family e.isFrame
    (isSmoothFamily_timeDeriv (hbs hγ) 1) 0).pow 2
  have hG0 (τ : ℝ) : 0 ≤ G τ := sq_nonneg _
  have hGe {τ : ℝ} (hτ : τ ∈ Icc a b) :
      fieldNorm e.toFun 0 (gradient e.isFrame u (p τ) (γ τ).blowDown) ^ 2 = G τ := by
    simp [G, hγ.timeDeriv_blowDown hu hu0 hp hτ, fieldNorm_zero_sq]
  have hab : a ≤ b := by linarith [ht.1, ht.2]
  have hGA : ∫ τ in a..b, G τ ≤ A := by
    rwa [← intervalIntegral.integral_congr fun τ hτ => hGe (uIcc_of_le hab ▸ hτ)]
  obtain ⟨t₀, ht₀, h₀⟩ := exists_mem_Icc_le_of_integral_le hG hG0 hGA (s := t - 1)
    (by linarith [ht.1]) (by linarith [ht.2])
  have hA0 : 0 ≤ A := (hG0 t₀).trans h₀
  have ht₀' : t₀ ∈ Icc a b := ⟨by linarith [ht.1, ht₀.1], by linarith [ht.2, ht₀.2]⟩
  obtain ⟨g, hg, hgC⟩ := hC₃ (γ t₀).blowDown (isSmoothField_slice (hbs hγ) t₀) (by
    have h1 := (hK (γ t₀).blowDown (p t₀ (γ t₀).blowDown) (isSmoothField_slice (hbs hγ) t₀)
      (isSmoothField_apply (hp t₀).smooth (isSmoothField_slice (hbs hγ) t₀))
        (hB t₀ _ (isSmoothField_slice (hbs hγ) t₀))).2
    change _ ≤ K * (1 + fieldNorm e.toFun 0 (gradient e.isFrame u (p t₀) (γ t₀).blowDown)) at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (add_le_add_right (Real.le_sqrt_of_sq_le ?_) _) hK0)
    rwa [hGe ht₀'])
  have hγ' := hγ.gauge hu hu0 hp hg
  have hGe' {τ : ℝ} (hτ : τ ∈ Icc a b) : fieldNorm e.toFun 0 (gradient e.isFrame u (p τ)
      ((γ τ).gauge e.isFrame u g).blowDown) ^ 2 = G τ := by
    rw [blowDown_gauge, gradient_gaugeField (hp τ) hu0 hn hg (isSmoothField_slice (hbs hγ) τ),
      fieldNorm_zero_turnField hu0 hg, hGe hτ]
  have hsub {s s' : ℝ} (hs : s ∈ Icc a b) (hs' : s' ∈ Icc a b) : ∫ τ in s..s', G τ ≤ A := by
    rcases le_total s s' with h1 | h1
    · exact (intervalIntegral.integral_mono_interval hs.1 h1 hs'.2 (ae_of_all _ hG0)
        (hG.intervalIntegrable _ _)).trans hGA
    · rw [intervalIntegral.integral_symm]
      exact (neg_nonpos.2 (intervalIntegral.integral_nonneg h1 fun τ _ => hG0 τ)).trans hA0
  have hnear : fieldNorm e.toFun 0 ((γ t).gauge e.isFrame u g).blowDown ≤ C₃ + 4 * √A := by
    have h1 := fieldNorm_sub_le_sqrt e.isFrame (hbs hγ') (E := A) (a := t - 1) (b := t) ?_
      (by simpa using ht₀) ⟨sub_le_self t zero_le_one, le_rfl⟩
    · have h2 := fieldNorm_add_le e.isFrame 0 (isSmoothField_slice (hbs hγ') t₀)
        (isSmoothField_sub (isSmoothField_slice (hbs hγ') t) (isSmoothField_slice (hbs hγ') t₀))
      rw [add_sub_cancel] at h2
      rw [sub_sub_cancel, Real.sqrt_one, one_mul] at h1
      rw [← blowDown_gauge] at hgC
      exact h2.trans (add_le_add hgC h1)
    have h2 : a ≤ t - 1 := by linarith [ht.1]
    have h3 : t ≤ b := by linarith [ht.2]
    refine (intervalIntegral.integral_congr fun τ hτ => ?_).trans_le
      (hsub ⟨h2, by linarith⟩ ⟨by linarith, h3⟩)
    rw [uIcc_of_le (by linarith)] at hτ
    rw [← hGe' ⟨h2.trans hτ.1, hτ.2.trans h3⟩]
    simp [hγ'.timeDeriv_blowDown hu hu0 hp ⟨h2.trans hτ.1, hτ.2.trans h3⟩, fieldNorm_zero_sq]
  obtain ⟨f, c, c', hf, hfI, hfa, hfb, hfW⟩ := hW (fun t => ((γ t).gauge e.isFrame u g).form) G a b
    hγ'.isSmoothTangentPath.1.1 hG hG0 (by linarith [ht.1, ht.2]) hGA fun τ hτ => by
      rw [← hGe' hτ]
      exact hC₁ p hp hB _ _ hγ' τ hτ
  have hfs (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (f t) :=
    hf.comp (contMDiff_const (c := t).prodMk contMDiff_id)
  have hc : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ c := hfa a le_rfl ▸ hfs a
  have hc' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ c' := hfb b le_rfl ▸ hfs b
  have hl : TendsSmoothly e.toFun atBot f c := fun w ε hε => by
    filter_upwards [eventually_le_atBot a] with t ht y
    simpa [hfa t ht] using hε
  have hl' : TendsSmoothly e.toFun atTop f c' := fun w ε hε => by
    filter_upwards [eventually_ge_atTop b] with t ht y
    simpa [hfb t ht] using hε
  obtain ⟨θ, θ₀, θ₁, hθ, hθ₀, hθ₁, hl₀, hl₁, hd₀, hd₁, hm, h2⟩ :=
    exists_coulombGauge hu hu0 hf hc hc' hl hl'
  have hpath {δ : ℝ → BlownUp Y} (hδ : IsSmoothTangentPath (coordinates δ)) :
      ∃ v : ℝ → FrameFields e.isFrame SpinorPair, IsCoulombPath u δ θ v ∧
        FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(v t) := by
    have hE := isSmoothFamily_coulomb (e := e) hu hu0 hδ hθ
    exact ⟨fun t => .mk e.isFrame _ (contMDiff_slice hE t), ⟨hθ, fun _ => rfl⟩, hE⟩
  obtain ⟨r, hr, b₀, hb₀⟩ : ∃ r : ℝ → FrameFields e.isFrame SpinorPair,
      (∀ t, ⇑(r t) = extendedSection (fun y => -deriv (fun s => θ s y) t,
        (fun y k => f t y k - 2 * frameDeriv e.toFun k (θ t) y, 0))) ∧ ∃ b₀, ∀ t, ‖r t‖ ≤ b₀ := by
    have hδ {d : Y → Fin 3 → ℝ} (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) :
        IsConfiguration e.toFun ⟨d, 0, (γ a).spinor⟩ :=
      ⟨⟨hd, (hγ.isConfiguration a).1.2⟩, le_rfl, (hγ.isConfiguration a).2.2⟩
    obtain ⟨v, hv, hE⟩ := hpath (δ := fun t => ⟨f t, 0, (γ a).spinor⟩)
      ⟨⟨hf, (hγ.isConfiguration a).1.2.comp contMDiff_snd⟩, contDiff_const⟩
    obtain ⟨r, hr, hrv⟩ := hv.exists_form
    have hg {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
        (fun y => Complex.exp (f y * Complex.I)) ∈ gaugeGroup Y := by
      simpa only [one_mul] using exp_mem_gaugeGroup hf 1
    have hlim {l : Filter ℝ} {d : Y → Fin 3 → ℝ} (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d)
        (hl : TendsSmoothly e.toFun l f d) {φ : Y → ℝ} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ)
        (hlφ : TendsSmoothly e.toFun l θ φ)
        (hld : TendsSmoothly e.toFun l (fun t y => deriv (fun s => θ s y) t) 0) :
        ∃ x, Tendsto (fun t => hT.embed 0 (v t)) l (𝓝 x) :=
      ⟨_, hv.tendsto_embed hj (fun t => hδ (hfs t)) (hδ hd) hφ ⟨hl, tendsto_const_nhds,
        fun w ε hε => .of_forall fun t y => by simpa using hε⟩ hlφ hld (x := pairSection e.isFrame
          ((hδ hd).gauge hn (hg hφ) hu0).isSmoothField_toPair) rfl 0⟩
    obtain ⟨x, hx⟩ := hlim hc hl hθ₀ hl₀ hd₀
    obtain ⟨x', hx'⟩ := hlim hc' hl' hθ₁ hl₁ hd₁
    obtain ⟨b₀, hb₀⟩ := exists_norm_le_of_tendsto (hj.continuous_embed hE 0) hx' hx
    exact ⟨r, hr, b₀, fun t => (hrv t).trans ((Completion.norm_coe (v t)).symm.trans_le (hb₀ t))⟩
  have hr' := hC₂ f θ r hf hθ hm h2 hr ⟨b₀, hb₀⟩ hfW
  obtain ⟨v, hv, -⟩ := hpath hγ'.isSmoothTangentPath
  have hIab : Icc (a + 1) (b - 1) ⊆ Icc a b := Icc_subset_Icc (by linarith) (by linarith)
  have hγI : IsTrajectoryOn e.isFrame u p (Icc (a + 1) (b - 1)) fun t =>
      (γ t).gauge e.isFrame u g := ⟨hγ'.isSmoothTangentPath, hγ'.isConfiguration, fun t ht =>
    hγ'.tangentTimeDeriv_eq t (hIab ht)⟩
  obtain ⟨w, hw, hw', hwn⟩ := hγI.exists_isFiniteLine hu hu0 hp hv hm
    (fun t ht => by simpa only [hfI t ht] using h2 t) ordConnected_Icc (fun s t hs ht =>
      (intervalIntegral.integral_congr fun τ hτ =>
        hGe' (hIab (ordConnected_Icc.uIcc_subset hs ht hτ))).trans_le (hsub (hIab hs) (hIab ht)))
    (x := r) (fun t ht => by simpa only [hfI t ht] using hr t)
    (fun t ht => by simpa only [hfI t ht] using hr'.1 t) fun s _ t _ => hr'.2 s t
  exact ⟨g, hg, θ, v, w, hv, hw, hw'.mono (le_max_left _ _), (hwn t ht).trans
    (le_trans (by linarith) (le_max_right _ _))⟩

end MonopoleFloer
