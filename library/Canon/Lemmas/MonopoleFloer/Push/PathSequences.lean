/-
Paths that converge, at sequences of times.
-/
import Canon.Lemmas.MonopoleFloer.Push.GaugeSequences
import Canon.Lemmas.MonopoleFloer.Signs.GaugeTransforms

/-!
# Converging paths at sequences of times

A trajectory has limits at both ends.  So each sequence of times has a subsequence on which its
points converge, and what can be shown on such sequences holds uniformly in the time.  If paths tend
to a trajectory up to gauge transformations, then on such a sequence their points have the same
limit after gauge transformations which are known up to a constant.

## Main results

* `MonopoleFloer.IsTrajectory.eventually_forall`: what holds at sequences of times holds uniformly.
* `MonopoleFloer.TendsToPair.eventually_isNear`: points with the same limit are near each other.
* `MonopoleFloer.IsCoulombGauge.exists_subseq_isSupClose`: the functions of a Coulomb gauge at a
  sequence of times.
* `MonopoleFloer.exists_subseq_gauge`: the points of converging paths at a sequence of times.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter FurtherProofs.MonopoleKnot SmoothConvergence
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a b : CriticalClass he u q}
  {γ : ℝ → BlownUp Y}

/-- **What holds at sequences of times holds uniformly** in the time, since a trajectory has limits
at its ends. -/
theorem IsTrajectory.eventually_forall (hγ : IsTrajectory he u q a b γ) {E : ℕ → Prop}
    (hE : ∀ᶠ n in atTop, E n) {P : ℕ → ℝ → Prop}
    (h : ∀ (n : ℕ → ℕ) (t : ℕ → ℝ) (c : BlownUp Y), StrictMono n → (∀ i, E (n i)) →
      IsConfiguration e c → TendsToPair e (fun i => γ (t i)) c → ∃ i, P (n i) (t i)) :
    ∀ᶠ n in atTop, ∀ t, P n t := by
  by_contra hP
  obtain ⟨n, hn, h1⟩ := extraction_of_frequently_atTop ((not_eventually.1 hP).and_eventually hE)
  simp only [not_forall] at h1
  choose h1 h2 using h1
  choose t ht using h1
  obtain ⟨c, hc, φ, hφ, h3⟩ := hγ.exists_subseq_tendsToPair t
  obtain ⟨i, hi⟩ := h _ _ c (hn.comp hφ) (fun i => h2 (φ i)) hc h3
  exact ht _ hi

include he in
/-- Points with the same limit are near each other. -/
theorem TendsToPair.eventually_isNear {c c' : ℕ → BlownUp Y} {c₀ : BlownUp Y}
    (h : TendsToPair e c c₀) (h' : TendsToPair e c' c₀)
    (hc : ∀ i, IsSmoothField ((c i).form, (c i).spinor))
    (hc' : ∀ i, IsSmoothField ((c' i).form, (c' i).spinor))
    (hc₀ : IsSmoothField (c₀.form, c₀.spinor)) (m : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i in atTop, IsNear e m r (c i) (c' i) := by
  have h1 := (h.tendsto_fieldNorm m).add (h'.tendsto_fieldNorm m)
  rw [add_zero] at h1
  have h2 := (h'.tendsto_radius.sub h.tendsto_radius).abs
  rw [sub_self, abs_zero] at h2
  filter_upwards [h1.eventually_lt_const hr, h2.eventually_lt_const hr] with i h3 h4
  refine ⟨lt_of_le_of_lt ?_ h3, h4⟩
  have h5 := fieldNorm_sub_le he (hc' i) hc₀ (hc i) m
  rw [fieldNorm_sub_comm he hc₀ (hc i)] at h5
  exact h5.trans_eq (add_comm _ _)

variable [T2Space Y]

/-- The functions of a Coulomb gauge at a sequence of times have a subsequence which converges. -/
theorem IsCoulombGauge.exists_subseq_isSupClose {θ : ℝ → Y → ℝ} (hθ : IsCoulombGauge he u γ θ)
    (t : ℕ → ℝ) : ∃ θ₀ : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ₀ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ j, IsSupClose e univ j atTop (fun i => θ (t (φ i))) fun _ => θ₀ := by
  have hs (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (θ t) :=
    hθ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨x, φ, hφ, hx⟩ := CompactSpace.tendsto_subseq fun i => (t i : EReal)
  have h1 {l : Filter ℝ} (hl : l = atBot ∨ l = atTop) (h : Tendsto (fun i => t (φ i)) atTop l) :
      ∃ θ₀ : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ₀ ∧
        ∀ j, IsSupClose e univ j atTop (fun i => θ (t (φ i))) fun _ => θ₀ := by
    obtain ⟨θ₀, h0, h1, -⟩ := hθ.exists_tendsSmoothly hl
    exact ⟨θ₀, h0, fun j => ((tendsSmoothly_iff_isSupClose he hs h0).1 h1 j).comp h⟩
  induction x with
  | bot =>
    obtain ⟨θ₀, h0, h2⟩ := h1 (.inl rfl) (EReal.tendsto_coe_nhds_bot_iff.1 hx)
    exact ⟨θ₀, h0, φ, hφ, h2⟩
  | top =>
    obtain ⟨θ₀, h0, h2⟩ := h1 (.inr rfl) (EReal.tendsto_coe_nhds_top_iff.1 hx)
    exact ⟨θ₀, h0, φ, hφ, h2⟩
  | coe t₀ =>
    refine ⟨θ t₀, hs t₀, φ, hφ, fun j => ?_⟩
    obtain ⟨C, hC⟩ := exists_supSize_le_fieldNorm he j
    have h2 (t : ℝ) : IsSmoothField ((fun y _ => θ t y, 0) : Field Y) :=
      ⟨contMDiff_pi_space.2 fun _ => hs t, contMDiff_const⟩
    have h3 : IsSmoothFamily fun t => ((fun y _ => θ t y, 0) : Field Y) - (fun y _ => θ t₀ y, 0) :=
      ⟨contMDiff_pi_space.2 fun _ => hθ.contMDiff.sub ((hs t₀).comp contMDiff_snd),
        contMDiff_const.sub contMDiff_const⟩
    have h4 := ((continuous_fieldNorm_family he h3 (j + 4)).tendsto t₀).comp
      (EReal.tendsto_coe.1 hx)
    have h5 : fieldNorm e (j + 4)
        (((fun y _ => θ t₀ y, 0) : Field Y) - (fun y _ => θ t₀ y, 0)) = 0 := by
      have h6 := fieldNorm_smul he (j + 4) (h2 t₀) 0
      rwa [zero_smul, abs_zero, zero_mul, ← sub_self ((fun y _ => θ t₀ y, 0) : Field Y)] at h6
    rw [h5] at h4
    have h6 := ENNReal.tendsto_ofReal h4
    rw [ENNReal.ofReal_zero] at h6
    have h7 : IsSupClose e univ j atTop
        (fun i y => ((fun _ => θ (t (φ i)) y, 0) : (Fin 3 → ℝ) × ℍ[ℝ]))
          fun _ y => (fun _ => θ t₀ y, 0) :=
      tendsto_zero_of_le_mul ENNReal.coe_ne_top h6 (.of_forall fun i => (hC _
        ⟨(h2 (t (φ i))).1.sub (h2 t₀).1, (h2 (t (φ i))).2.sub (h2 t₀).2⟩).1)
    exact h7.clm he (fun i => (h2 (t (φ i))).1.prodMk_space (h2 (t (φ i))).2)
      (fun _ => (h2 t₀).1.prodMk_space (h2 t₀).2)
      ((ContinuousLinearMap.proj 0).comp (.fst ℝ (Fin 3 → ℝ) ℍ[ℝ]))

omit [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] in
/-- Constants which converge. -/
theorem isSupClose_const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {α : ℕ → V} {α₀ : V}
    (h : Tendsto α atTop (𝓝 α₀)) (j : ℕ) :
    IsSupClose e univ j atTop (fun i (_ : Y) => α i) fun _ _ => α₀ := by
  have h1 (v : V) : supSize e univ j (fun _ : Y => v) ≤ ‖v‖ₑ := by
    induction j with
    | zero => exact iSup₂_le fun _ _ => le_rfl
    | succ j ih =>
      have h2 (i : Fin 3) : frameDeriv e i (fun _ : Y => v) = 0 :=
        funext fun y => frameDeriv_fun_const e i v y
      simpa [supSize_succ, h2, supSize_zero] using ih
  have h2 := (h.sub_const α₀).enorm
  rw [sub_self, enorm_zero] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun i => h1 (α i - α₀)

/-- **Converging paths at sequences of times.**  If the points of the limit converge at these times,
then those of the paths have the same limit on a subsequence, after the gauge transformations which
are given by the Coulomb gauges up to constants. -/
theorem exists_subseq_gauge (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hγ : IsTrajectory he u q a b γ) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) {θ : ℝ → Y → ℝ}
    (hθ : IsCoulombGauge he u (fun t => (γ t).gauge he u g) θ) {g' : ℕ → Y → ℂ}
    {θ' : ℕ → ℝ → Y → ℝ} {γ' : ℕ → ℝ → BlownUp Y}
    (hnear : ∀ m r, 0 < r → ∀ᶠ n in atTop, ∀ t, ∃ α : ℝ, IsNear e m r
      ((γ t).gauge he u fun y => g y * Complex.exp ((θ t y + α) * Complex.I))
      ((γ' n t).gauge he u fun y => g' n y * Complex.exp (θ' n t y * Complex.I)))
    {n : ℕ → ℕ} (hn : StrictMono n)
    (hgood : ∀ i, (∀ t, IsConfiguration e (γ' (n i) t)) ∧ g' (n i) ∈ gaugeGroup Y ∧
      ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (θ' (n i) t)) {t : ℕ → ℝ} {c : BlownUp Y}
    (hc : IsConfiguration e c) (h : TendsToPair e (fun i => γ (t i)) c) :
    ∃ (φ : ℕ → ℕ) (α : ℕ → ℝ), StrictMono φ ∧ TendsToPair e (fun i =>
      (γ' (n (φ i)) (t (φ i))).gauge he u fun y => g' (n (φ i)) y * (g y)⁻¹ * Complex.exp
        ((θ' (n (φ i)) (t (φ i)) y - θ (t (φ i)) y - α i) * Complex.I)) c := by
  have hdir := contMDiff_direction he u hu hu0
  obtain ⟨φ₁, hφ₁, h1⟩ := extraction_forall_of_eventually fun k : ℕ =>
    hn.tendsto_atTop.eventually (hnear k (1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat)
  choose α hα using fun k => h1 k (t (φ₁ k))
  obtain ⟨θ₀, hθ₀, φ₂, hφ₂, h2⟩ := hθ.exists_subseq_isSupClose fun k => t (φ₁ k)
  obtain ⟨α₀, -, φ₃, hφ₃, h3⟩ := (isCompact_Icc (a := -Real.pi) (b := Real.pi)).tendsto_subseq
    (x := fun i => (Complex.exp (α (φ₂ i) * Complex.I)).arg)
      fun i => ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  set ψ : ℕ → ℕ := fun i => φ₂ (φ₃ i)
  have hψ : StrictMono ψ := hφ₂.comp hφ₃
  set φ : ℕ → ℕ := fun i => φ₁ (ψ i)
  have hφ : StrictMono φ := hφ₁.comp hψ
  set α' : ℕ → ℝ := fun i => (Complex.exp (α (ψ i) * Complex.I)).arg
  have hα' (i : ℕ) : Complex.exp (α' i * Complex.I) = Complex.exp (α (ψ i) * Complex.I) := by
    simpa using Complex.norm_mul_exp_arg_mul_I (Complex.exp (α (ψ i) * Complex.I))
  have hθs (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (θ t) :=
    hθ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  set κ : ℕ → Y → ℝ := fun i y => θ (t (φ i)) y + α' i
  set κ₀ : Y → ℝ := fun y => θ₀ y + α₀
  have hκ (i : ℕ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (κ i) := (hθs _).add contMDiff_const
  have hκ₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ κ₀ := hθ₀.add contMDiff_const
  have h4 (j : ℕ) : IsSupClose e univ j atTop κ fun _ => κ₀ :=
    IsSupClose.add he (fun i => hθs (t (φ i))) (fun _ => hθ₀) (fun _ => contMDiff_const)
      (fun _ => contMDiff_const) ((h2 j).comp hφ₃.tendsto_atTop) (isSupClose_const h3 j)
  have hE {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
      (fun y => Complex.exp (f y * Complex.I)) ∈ gaugeGroup Y := by
    simpa only [one_mul] using exp_mem_gaugeGroup hf 1
  have h5 := ((h.comp hφ.tendsto_atTop).gauge_of_isSupClose (he := he) hu hu0
    (fun i => (hγ.2.1 _).1) hc.1 (fun i => hE (hκ i)) (hE hκ₀)
      (isSupClose_exp he hκ hκ₀ h4)).gauge (he := he) hu hu0
        (.of_forall fun i => isSmoothField_gaugeField hdir (hE (hκ i)) (hγ.2.1 _).1)
          (isSmoothField_gaugeField hdir (hE hκ₀) hc.1) hg
  have h6 (i : ℕ) : ((γ (t (φ i))).gauge (e := e) he u fun y =>
      Complex.exp (κ i y * Complex.I)).gauge (e := e) he u g = (γ (t (φ i))).gauge he u fun y =>
        g y * Complex.exp ((θ (t (φ i)) y + α (ψ i)) * Complex.I) := by
    rw [gauge_gauge_point hu0 hg (hE (hκ i))]
    refine congrArg (fun g => (γ (t (φ i))).gauge he u g) (funext fun y => ?_)
    rw [mul_comm, add_mul, Complex.exp_add, ← hα', ← Complex.exp_add, ← add_mul,
      ← Complex.ofReal_add]
  have h7 (i : ℕ) : IsConfiguration e ((γ (t (φ i))).gauge he u fun y =>
      g y * Complex.exp ((θ (t (φ i)) y + α (ψ i)) * Complex.I)) :=
    h6 i ▸ ((hγ.2.1 _).gauge hdir (hE (hκ i)) hu0).gauge hdir hg hu0
  simp only [h6] at h5
  have hc' := (hc.gauge hdir (hE hκ₀) hu0).gauge hdir hg hu0
  have hp (i : ℕ) : IsConfiguration e ((γ' (n (φ i)) (t (φ i))).gauge he u fun y => g' (n (φ i)) y *
      Complex.exp (θ' (n (φ i)) (t (φ i)) y * Complex.I)) :=
    ((hgood (φ i)).1 _).gauge hdir (mul_mem_gaugeGroup (hgood (φ i)).2.1
      (hE ((hgood (φ i)).2.2 _))) hu0
  have h8 := h5.of_isNear he h7 hp hc' fun m r hr => by
    filter_upwards [hψ.tendsto_atTop.eventually (eventually_ge_atTop m), hψ.tendsto_atTop.eventually
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hr)] with i h8 h9
    exact ⟨(fieldNorm_mono h8 _).trans_lt ((hα (ψ i)).1.trans h9), (hα (ψ i)).2.trans h9⟩
  have h9 := (h8.gauge (he := he) hu hu0 (.of_forall fun i => (hp i).1) hc'.1
    (inv_mem_gaugeGroup hg)).gauge_of_isSupClose (he := he) hu hu0
      (fun i => isSmoothField_gaugeField hdir (inv_mem_gaugeGroup hg) (hp i).1)
        (isSmoothField_gaugeField hdir (inv_mem_gaugeGroup hg) hc'.1) (fun i => hE (hκ i).neg)
          (hE hκ₀.neg) (isSupClose_exp he (fun i => (hκ i).neg) hκ₀.neg fun j =>
            (h4 j).clm he hκ (fun _ => hκ₀) (-ContinuousLinearMap.id ℝ ℝ))
  refine ⟨φ, α', hφ, ?_⟩
  have h10 : (((c.gauge he u fun y => Complex.exp (κ₀ y * Complex.I)).gauge he u g).gauge he u
      fun y => (g y)⁻¹).gauge he u (fun y => Complex.exp ((-κ₀ y : ℝ) * Complex.I)) = c := by
    rw [gauge_gauge_point hu0 (inv_mem_gaugeGroup hg) hg, gauge_gauge_point hu0 (hE hκ₀.neg)
      (mul_mem_gaugeGroup hg (inv_mem_gaugeGroup hg)), gauge_gauge_point hu0 (mul_mem_gaugeGroup
        (mul_mem_gaugeGroup hg (inv_mem_gaugeGroup hg)) (hE hκ₀.neg)) (hE hκ₀)]
    refine Eq.trans (congrArg (fun g => c.gauge he u g) (funext fun y => ?_)) c.gauge_one
    have h11 : g y ≠ 0 := norm_ne_zero_iff.1 (by simp [hg.2 y])
    rw [mul_inv_cancel₀ h11, one_mul, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
      add_neg_cancel, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  rw [h10] at h9
  refine Eq.mp (congrArg (fun p => TendsToPair e p c) (funext fun i => ?_)) h9
  rw [gauge_gauge_point hu0 (inv_mem_gaugeGroup hg) (mul_mem_gaugeGroup (hgood (φ i)).2.1
    (hE ((hgood (φ i)).2.2 _))), gauge_gauge_point hu0 (hE (hκ i).neg) (mul_mem_gaugeGroup
      (mul_mem_gaugeGroup (hgood (φ i)).2.1 (hE ((hgood (φ i)).2.2 _))) (inv_mem_gaugeGroup hg))]
  refine congrArg (fun g => (γ' (n (φ i)) (t (φ i))).gauge he u g) (funext fun y => ?_)
  rw [mul_assoc, mul_assoc, mul_assoc, mul_left_comm (Complex.exp _), ← Complex.exp_add, ← add_mul]
  simp only [κ]
  push_cast
  ring_nf

end MonopoleFloer
