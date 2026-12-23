/-
The lines of a slide in the neck of a handle.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckStrip
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The lines of a slide

A slide moves a line in the neck of a handle. Near the ends of the neck this line is straight, and
it rests. So the density of the lines along it is the same at both ends.

## Main results

* `SeibergWitten.HeegaardPlug.Slide.IsFlat.exists_rate`: the rate at which the density changes.
* `SeibergWitten.HeegaardPlug.AlignedField.IsStillAt.slope_eq_zero`: the line is straight near the
  ends of the neck.
* `SeibergWitten.HeegaardPlug.AlignedField.IsStillAt.integral_eq_zero`: **the density is the same at
  both ends**.
* `SeibergWitten.HeegaardPlug.AlignedField.IsSlide.exists_leftMul_eq`: near the ends of the neck the
  line and the real direction form a holomorphic curve.
-/

open Complex Metric Set SeibergWitten.VortexSurface Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {w d : ℝ} {E : Slide}

/-- The rate at which the density of the lines changes along the moving line. -/
theorem Slide.IsFlat.exists_rate (hE : E.IsFlat w d) : ∃ f : ℝ × ℝ → ℝ, ContDiff ℝ ∞ f ∧
    ∀ s t, let ρ (t : ℝ) : ℝ := E.density s (E.curve (s, t)) t
      0 < ρ t ∧ HasDerivAt ρ (deriv ρ t) t ∧ f (s, t) = deriv ρ t / ρ t := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => E.slope p.1 p.2 := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => fderiv ℝ E.curve p (0, 1) :=
      (hE.contDiff_curve.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
    refine (funext fun p => ?_ : (fun p : ℝ × ℝ => E.slope p.1 p.2) = _) ▸ h1
    exact ((hE.contDiff_curve.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
  have h2 (p : ℝ × ℝ) : 0 < E.width p := by
    linarith [(abs_le.1 (hE.abs_width_sub_le p.1 p.2)).1]
  let ρ (p : ℝ × ℝ) : ℝ := E.density p.1 (E.curve p) p.2
  have h3 (p : ℝ × ℝ) : 0 < (E.slope p.1 p.2 + E.shear (E.curve p, p.2)) ^ 2 +
      E.width (E.curve p, p.2) ^ 2 := by
    have := h2 (E.curve p, p.2)
    positivity
  have h4 : ContDiff ℝ ∞ ρ := by
    have h5 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (E.curve p, p.2) :=
      hE.contDiff_curve.prodMk contDiff_snd
    exact ((((h1.add (hE.contDiff_shear.comp h5)).pow 2).add
      ((hE.contDiff_width.comp h5).pow 2)).sqrt fun p => (h3 p).ne').inv
        fun p => (Real.sqrt_pos.2 (h3 p)).ne'
  have h5 (p) : 0 < ρ p := inv_pos.2 (Real.sqrt_pos.2 (h3 p))
  have h6 : ContDiff ℝ ∞ fun p : ℝ × ℝ => fderiv ℝ ρ p (0, 1) :=
    (h4.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  refine ⟨fun p => fderiv ℝ ρ p (0, 1) / ρ p, h6.div h4 fun p => (h5 p).ne', fun s t => ?_⟩
  have h7 : HasDerivAt (fun t : ℝ => ρ (s, t)) (fderiv ℝ ρ (s, t) (0, 1)) t :=
    (h4.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
  exact ⟨h5 (s, t), h7.differentiableAt.hasDerivAt, congrArg (· / ρ (s, t)) h7.deriv.symm⟩

/-- The metric of a slide is nearly flat. -/
theorem Slide.IsFlat.abs_sqrt_sub_one_le (hE : E.IsFlat w d) (s x t : ℝ) :
    |√(((E.slope s t + E.shear (x, t)) / E.width (x, t)) ^ 2 + 1) - 1| ≤ 1 / 16 := by
  have h1 := hE.abs_slope_add_le s x t
  have h2 := (abs_le.1 (hE.abs_width_sub_le x t)).1
  obtain ⟨a, ha⟩ : ∃ a, a = (E.slope s t + E.shear (x, t)) / E.width (x, t) := ⟨_, rfl⟩
  have h3 : |a| ≤ 1 / 7 := by
    rw [ha, abs_div, div_le_iff₀ (abs_pos.2 (by linarith)),
      abs_of_pos (by linarith : 0 < E.width _)]
    linarith
  have h4 : a ^ 2 ≤ 1 / 49 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg a]
  have h5 : 1 ≤ √(a ^ 2 + 1) := Real.one_le_sqrt.2 (by linarith [sq_nonneg a])
  rw [← ha, abs_of_nonneg (by linarith), sub_le_iff_le_add]
  exact Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {y : SymmetricProductSpace S g} {x : Fin g ⊕ Fin g → ℝ} {k : Fin g ⊕ Fin g}
  {K : ℝ → ExactField o} {G : ExactField o} {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {s₁ t : ℝ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The derivative of a periodic map is periodic. -/
private theorem mfderiv_eq_of_comp_add_eq {f : ℂ × ℝ → M} {p p' τ : ℂ × ℝ} (hp : p' = p + τ)
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p') (h : f ∘ (· + τ) = f) (q : ℂ × ℝ) :
    (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p' q : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p q := by
  subst hp
  have h1 := hf.hasMFDerivAt.comp p ((hasFDerivAt_id p).add_const τ).hasMFDerivAt
  let D (f : ℂ × ℝ → M) : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p
  exact congrArg (fun L : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L q)
    (h1.mfderiv.symm.trans (congrArg D h))

namespace AlignedField

/-- The derivative of the coordinates in a neck is periodic. -/
theorem mfderiv_neck_add_period (N : AlignedField F A H P ν ε δ μ B) (k : Fin g ⊕ Fin g)
    (hB : H.radius d ≤ B) (ht : t ∈ Ioo 0 d) (r : ℝ) (n : ℤ) (q : ℂ × ℝ) :
    (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck k) (((r + n * w : ℝ) : ℂ), t) q :
      EuclideanSpace ℝ (Fin 3)) = mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck k) ((r : ℂ), t) q := by
  refine mfderiv_eq_of_comp_add_eq (τ := (((n * w : ℝ) : ℂ), 0)) (by simp)
    ((N.contMDiffAt_neck k ⟨ht.1, ht.2.le⟩ (by simp) (mem_ball_zero_iff.2
      ((H.norm_neckPoint_ofReal _ ht.1.le).trans_lt
        ((H.strictMono_radius ht.2).trans_le hB)))).mdifferentiableAt (by simp))
    (funext fun p => congrArg (N.handle k)
      (neckPoint_add_period H.period_ne_zero H.radius n p)) q

/-- The line of a slide is a still line at one time. -/
theorem IsStillAt.exists_curve_eq (h : N.IsStillAt k E K y x G s₁) (hB : H.radius d ≤ B)
    (ht : t ∈ Ioo 0 d) : ∃ n : ℤ, E.curve (s₁, t) =
      x k * Real.smoothTransition ((t - 1) / (d - 2)) + n * w := by
  have h1 (r : ℝ) : neckPoint w H.radius (r, t) ∈ (N.handle k).source :=
    (N.isScaled k).source_eq ▸ mem_ball_zero_iff.2 ((H.norm_neckPoint_ofReal r ht.1.le).trans_lt
      ((H.strictMono_radius ht.2).trans_le hB))
  obtain ⟨-, -, n, hn⟩ := H.eq_of_neckPoint_eq ht.1.le ht.1.le
    ((N.handle k).injOn (h1 _) (h1 _) (h.neck_eq t ht))
  exact ⟨n, by simpa [sub_eq_iff_eq_add'] using hn⟩

/-- Near the ends of the neck the line of a slide does not move, and it is straight. -/
theorem IsStillAt.slope_eq_zero (h : N.IsStillAt k E K y x G s₁) (hE : E.IsFlat w d)
    (hB : H.radius d ≤ B) (ht : t ∈ Ioo 0 1 ∪ Ioo (d - 1) d) (s : ℝ) : E.slope s t = 0 ∧
      ∃ n : ℤ, E.curve (s, t) = (if t < 1 then 0 else x k) + n * w := by
  have hd := hE.one_le
  have hd' := hE.lt
  have hd'' := hE.le_sub
  have hw : 0 < |w| := abs_pos.2 H.period_ne_zero
  have h1 : IsOpen (Ioo 0 1 ∪ Ioo (d - 1) d) := isOpen_Ioo.union isOpen_Ioo
  have h2 {t : ℝ} (ht : t ∈ Ioo 0 1 ∪ Ioo (d - 1) d) :
      t ∈ Ioo 0 d ∧ t ∉ Icc E.first E.last ∧
        x k * Real.smoothTransition ((t - 1) / (d - 2)) = if t < 1 then 0 else x k := by
    rcases ht with ht | ht
    · have h3 : (t - 1) / (d - 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) (by linarith)
      exact ⟨⟨ht.1, by linarith [ht.2]⟩, fun h3 => by linarith [h3.1, ht.2],
        by rw [Real.smoothTransition.zero_of_nonpos h3, mul_zero, if_pos ht.2]⟩
    · have h3 : 1 ≤ (t - 1) / (d - 2) := (one_le_div (by linarith)).2 (by linarith [ht.1])
      exact ⟨⟨by linarith [ht.1], ht.2⟩, fun h3 => by linarith [h3.2, ht.1],
        by rw [Real.smoothTransition.one_of_one_le h3, mul_one, if_neg (by linarith [ht.1])]⟩
  have h3 {t : ℝ} (ht : t ∈ Ioo 0 1 ∪ Ioo (d - 1) d) : ∃ n : ℤ, E.curve (s, t) =
      (if t < 1 then 0 else x k) + n * w := by
    obtain ⟨h4, h5, h6⟩ := h2 ht
    rw [hE.curve_eq s t h5, ← hE.curve_eq s₁ t h5, ← h6]
    exact h.exists_curve_eq hB h4
  refine ⟨?_, h3 ht⟩
  -- the curve is locally constant
  have h4 : ∀ᶠ t' in 𝓝 t, (t' < 1 ↔ t < 1) := by
    rcases ht with ht | ht
    · filter_upwards [gt_mem_nhds ht.2] with t' ht'
      exact iff_of_true ht' ht.2
    · filter_upwards [lt_mem_nhds ht.1] with t' ht'
      exact iff_of_false (by linarith) (by linarith [ht.1])
  have h5 : Continuous fun t => E.curve (s, t) :=
    hE.contDiff_curve.continuous.comp (Continuous.prodMk_right s)
  have h6 : (fun t => E.curve (s, t)) =ᶠ[𝓝 t] fun _ => E.curve (s, t) := by
    filter_upwards [h1.mem_nhds ht, h4, h5.continuousAt.eventually (ball_mem_nhds _ hw)]
      with t' ht1 ht2 ht3
    obtain ⟨n, hn⟩ := h3 ht
    obtain ⟨n', hn'⟩ := h3 ht1
    rw [Real.dist_eq] at ht3
    rw [hn, hn'] at ht3 ⊢
    simp only [ht2] at ht3 ⊢
    have h7 : (n' : ℝ) * w - n * w = (n' - n : ℤ) * w := by push_cast; ring
    rw [add_sub_add_left_eq_sub, h7, abs_mul, mul_lt_iff_lt_one_left hw] at ht3
    have h8 : n' - n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast ht3)
    rw [sub_eq_zero.1 h8]
  exact h6.deriv_eq.trans (deriv_const _ _)

/-- Near the ends of the neck the lines have the usual density. -/
theorem IsStillAt.density_eq_one (h : N.IsStillAt k E K y x G s₁) (hE : E.IsFlat w d)
    (hB : H.radius d ≤ B) (ht : t ∈ Ioo 0 1 ∪ Ioo (d - 1) d) (s r : ℝ) : E.density s r t = 1 := by
  have h1 : t ∉ Icc E.first E.last := fun h1 => ht.elim
    (fun h2 => by linarith [h1.1, h2.2, hE.one_le]) fun h2 => by linarith [h1.2, h2.1, hE.le_sub]
  simp [Slide.density, (h.slope_eq_zero hE hB ht s).1, hE.shear_eq_zero _ _ h1,
    hE.width_eq_one _ _ h1]

/-- **The density is the same at both ends** of the neck, so the integral of its rate is zero. -/
theorem IsStillAt.integral_eq_zero (h : N.IsStillAt k E K y x G s₁) (hE : E.IsFlat w d)
    (hB : H.radius d ≤ B) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfE : ∀ s t, let ρ (t : ℝ) : ℝ := E.density s (E.curve (s, t)) t
      0 < ρ t ∧ HasDerivAt ρ (deriv ρ t) t ∧ f (s, t) = deriv ρ t / ρ t) (s : ℝ) :
    ∫ t in 0..d, f (s, t) = 0 := by
  let ρ (t : ℝ) : ℝ := E.density s (E.curve (s, t)) t
  have hρ : Continuous ρ := continuous_iff_continuousAt.2 fun t => (hfE s t).2.1.continuousAt
  have h1 : IsClosed {t | ρ t = 1} := isClosed_eq hρ continuous_const
  have hd := hE.one_le.trans (hE.lt.le.trans hE.le_sub)
  have h2 : ρ 0 = 1 := (closure_minimal (fun t ht => h.density_eq_one hE hB (.inl ht) s _) h1) <| by
    rw [closure_Ioo zero_ne_one]
    exact left_mem_Icc.2 zero_le_one
  have h3 : ρ d = 1 := (closure_minimal (fun t ht => h.density_eq_one hE hB (.inr ht) s _) h1) <| by
    rw [closure_Ioo (by linarith : d - 1 < d).ne]
    exact right_mem_Icc.2 (by linarith)
  have h4 (t : ℝ) : HasDerivAt (fun t => Real.log (ρ t)) (f (s, t)) t := by
    rw [(hfE s t).2.2]
    exact (hfE s t).2.1.log (hfE s t).1.ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h4 t)
    ((hf.continuous.comp (Continuous.prodMk_right s)).intervalIntegrable _ _), h2, h3, sub_self]

/-- The isotopy of a slide moves the still line to the line of the slide. -/
theorem IsSlide.apply_symm_neck (h : N.IsSlide k E Θ K) (hs : N.IsStillAt k E K y x G s₁)
    (ht : t ∈ Ioo 0 d) (s : ℝ) : Θ s ((Θ s₁).symm (N.neck k
      ((x k * Real.smoothTransition ((t - 1) / (d - 2)) : ℝ), t))) =
        N.neck k (E.curve (s, t), t) := by
  rw [← hs.neck_eq t ht, ← h.apply_neck s₁ ht, Diffeomorph.symm_apply_apply, h.apply_neck s ht]

/-- Near the ends of the neck the line of a slide and the real direction form a holomorphic
curve. -/
theorem IsSlide.exists_leftMul_eq (h : N.IsSlide k E Θ K) (hs : N.IsStillAt k E K y x G s₁)
    (hμ : 0 < μ) (hB : H.radius d ≤ B) {F₂ : ℂ → ℝ × M} {z : ℂ}
    (hz : N.neckTime k z ∈ Ioo 0 1 ∪ Ioo (d - 1) d)
    (hF : F₂ =ᶠ[𝓝 z] fun z => ((1 - 2 * ε) * z.im,
      N.neck k (E.curve (s₁, N.neckTime k z), N.neckTime k z))) {v : M → Fin 3 → ℝ} {l : ℝ}
    (hv : v (F₂ z).2 ⬝ᵥ v (F₂ z).2 = 1) (hl : (K s₁).field (F₂ z).2 = l • v (F₂ z).2) :
    ∃ a : ℂ, leftMul (K 0).isFrame v (F₂ z).2
      (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F₂ z (1 : ℂ)) =
        mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F₂ z a := by
  set t := N.neckTime k z with ht
  set q : ℂ × ℝ := (E.curve (s₁, t), t) with hq
  have hd := h.isFlat.one_le
  have hd' := h.isFlat.le_sub
  have hd'' := h.isFlat.lt
  have htd : t ∈ Ioo 0 d := hz.elim (fun h => ⟨h.1, by linarith [h.2]⟩)
    fun h => ⟨by linarith [h.1], h.2⟩
  have htE : t ∉ Icc E.first E.last := fun h1 => hz.elim (fun h2 => by linarith [h1.1, h2.2])
    fun h2 => by linarith [h1.2, h2.1]
  obtain ⟨h1, -⟩ := hs.slope_eq_zero h.isFlat hB hz s₁
  have hσ : zeroSign k * zeroSign k = 1 := by cases k <;> simp [zeroSign]
  -- the derivative of the strip
  have hneck : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck k) q :=
    (N.contMDiffAt_neck k ⟨htd.1, htd.2.le⟩ (by simp) (mem_ball_zero_iff.2
      ((H.norm_neckPoint_ofReal _ htd.1.le).trans_lt
        ((H.strictMono_radius htd.2).trans_le hB)))).mdifferentiableAt (by simp)
  let D : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck k) q
  have h2 : HasFDerivAt (fun z : ℂ => ((E.curve (s₁, N.neckTime k z) : ℂ), N.neckTime k z))
      ((-(zeroSign k * (1 - 2 * ε) / μ) • reCLM).smulRight ((0 : ℂ), (1 : ℝ))) z := by
    have h2 : HasDerivAt (fun t => E.curve (s₁, t)) 0 t := by
      rw [← h1]
      exact (((h.isFlat.contDiff_curve.comp (contDiff_prodMk_right s₁)).differentiable
        (by simp)) t).hasDerivAt
    have h3 := (h2.ofReal_comp.prodMk (hasDerivAt_id t)).hasFDerivAt.comp z
      (N.hasFDerivAt_neckTime k z)
    refine h3.congr_fderiv (ContinuousLinearMap.ext fun a => ?_)
    simp
  have h3 (a : ℂ) : (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F₂ z a :
      ℝ × EuclideanSpace ℝ (Fin 3)) =
        ((1 - 2 * ε) * a.im, (-(zeroSign k * (1 - 2 * ε) / μ) * a.re) • D (0, 1)) := by
    have h4 := ((imCLM.hasFDerivAt (x := z)).const_mul (1 - 2 * ε)).hasMFDerivAt.prodMk
      (hneck.hasMFDerivAt.comp z h2.hasMFDerivAt)
    have h5 := hF.mfderiv_eq.trans h4.mfderiv
    refine (congrArg (fun L : ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) => L a) h5).trans ?_
    refine Prod.ext rfl (map_smul D (-(zeroSign k * (1 - 2 * ε) / μ) * a.re) ((0 : ℂ), (1 : ℝ)))
  -- the field
  have h4 : (F₂ z).2 = N.neck k q := congrArg Prod.snd hF.self_of_nhds
  have h5 : D (0, 1) = (μ * zeroSign k) • (K 0).vector ((K s₁).field (F₂ z).2) (F₂ z).2 := by
    obtain ⟨r, hr, -, h5⟩ := h.exists_pos
    have h6 : (K s₁).vector ((K s₁).field (N.neck k q)) (N.neck k q) =
        (zeroSign k / μ) • D (E.vector s₁ q) :=
      (h5 s₁ q.1 t htd (by simpa [hq] using hr)).2 (by simpa [hq] using hr)
    have h7 : E.vector s₁ q = (0, 1) := by
      rw [Slide.vector, h.isFlat.width_eq_one _ _ htE, hs.density_eq_one h.isFlat hB hz, h1]
      simp [hq]
      rfl
    rw [h7, ← h4] at h6
    rw [ExactField.vector, ← h.frame_eq s₁]
    refine ((smul_smul _ _ _).trans ?_).symm.trans (congrArg ((μ * zeroSign k) • ·) h6.symm)
    rw [← mul_div_assoc, mul_assoc, hσ, mul_one, div_self hμ.ne', one_smul]
  have h6 (p : M) (w : ℝ × EuclideanSpace ℝ (Fin 3)) : leftMul (K 0).isFrame v p w =
      (-(v p ⬝ᵥ (K 0).coord p w.2), (K 0).vector (w.1 • v p + v p ⨯₃ (K 0).coord p w.2) p) :=
    leftMul_apply (K 0).isFrame v p w
  have h7 : (K 0).coord (F₂ z).2 ((-(zeroSign k * (1 - 2 * ε) / μ) * (1 : ℂ).re) • D (0, 1)) =
      (-(1 - 2 * ε) * l) • v (F₂ z).2 := by
    have h7 : (K 0).coord (F₂ z).2 (D (0, 1)) = (μ * zeroSign k) • l • v (F₂ z).2 := by
      rw [← hl, ← (K 0).coord_vector (F₂ z).2 ((K s₁).field (F₂ z).2), ← map_smul]
      exact congrArg ((K 0).coord (F₂ z).2) h5
    refine (map_smul ((K 0).coord (F₂ z).2) _ (D (0, 1))).trans ((congrArg _ h7).trans ?_)
    rw [smul_smul, smul_smul]
    congr 2
    rw [one_re, mul_one, neg_mul, div_mul_eq_mul_div, mul_comm μ, ← mul_assoc,
      mul_div_cancel_right₀ _ hμ.ne', mul_right_comm (zeroSign k), hσ, one_mul]
  refine ⟨l * I, ?_⟩
  rw [h3, h3, h6]
  refine Prod.ext ?_ ?_
  · simp only [h7]
    rw [dotProduct_smul, hv]
    simp
    ring
  · simp only [h7]
    simp [ExactField.vector]
    rfl

end AlignedField

end SeibergWitten.HeegaardPlug
