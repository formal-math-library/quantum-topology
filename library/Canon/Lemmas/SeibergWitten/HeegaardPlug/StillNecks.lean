/-
Static fields that lead given lines to the handles, in the necks.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BentNecks
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ConstantEdge
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineStripFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineStripLengths
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckRise
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ScaledCurve

/-!
# The necks of static fields

A static field turns the lines of an aligned field so that they run to the axes of the handles. This
happens in the necks, and there the slopes are small.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsStill.hasBentNecks`: static fields have bent necks.
-/

open Complex Filter HeegaardFloer Manifold Metric Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B η : ℝ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The derivatives of the coordinates in a neck along the lines before it. -/
private theorem mfderiv_neck {φ : EuclideanSpace ℝ (Fin 3) → M}
    {m : ℂ × ℝ → EuclideanSpace ℝ (Fin 3)} {n : ℂ × ℝ → M} {σ μ c : ℝ} {p : ℂ × ℝ}
    (hφ : MDifferentiableAt (𝓡 3) (𝓡 3) φ (m p)) (hm : DifferentiableAt ℝ m p)
    (hn : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n (p.1.re + σ * μ ^ 2 * p.1.im * I, c - μ * p.2))
    (h : ∀ᶠ q in 𝓝 p, n (q.1.re + σ * μ ^ 2 * q.1.im * I, c - μ * q.2) = φ (m q)) (v : ℂ × ℝ) :
    (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) φ (m p) (fderiv ℝ m p v)) =
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n (p.1.re + σ * μ ^ 2 * p.1.im * I, c - μ * p.2)
        (v.1.re + σ * μ ^ 2 * v.1.im * I, -(μ * v.2)) := by
  let f (q : ℂ × ℝ) : ℂ × ℝ := (q.1.re + σ * μ ^ 2 * q.1.im * I, c - μ * q.2)
  let L : ℂ × ℝ →L[ℝ] ℂ × ℝ :=
    (ofRealCLM.comp (reCLM.comp (.fst ℝ ℂ ℝ)) + (ofRealCLM.comp
      ((σ * μ ^ 2) • imCLM.comp (.fst ℝ ℂ ℝ))).smulRight I).prod (-(μ • .snd ℝ ℂ ℝ))
  have hL (v : ℂ × ℝ) : L v = (v.1.re + σ * μ ^ 2 * v.1.im * I, -(μ * v.2)) := by
    simp [L]
  have hf : HasFDerivAt f L p := by
    have h1 : f = fun q => (0, c) + L q := funext fun q => by simp [f, hL, sub_eq_add_neg]
    exact h1 ▸ L.hasFDerivAt.const_add _
  have h1 := HasMFDerivAt.comp p hn.hasMFDerivAt hf.hasMFDerivAt
  have h2 := HasMFDerivAt.comp p hφ.hasMFDerivAt hm.hasFDerivAt.hasMFDerivAt
  have h3 := hasMFDerivAt_unique h2 (h1.congr_of_eventuallyEq (h.mono fun _ h => h.symm))
  refine (congrArg (fun B : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => B v) h3).trans ?_
  rw [← hL]
  rfl

/-- The coordinates before a neck, as a complex number. -/
private theorem add_mul_I (σ μ r s : ℝ) : (r : ℂ) + σ * μ ^ 2 * s * I = ⟨r, σ * μ ^ 2 * s⟩ :=
  Complex.ext (by simp [← ofReal_pow]) (by simp [← ofReal_pow])

namespace AlignedField

variable (N : AlignedField F A H P ν ε δ μ B) (j : Fin g ⊕ Fin g)

/-- The points of the neck in the coordinates of the lines. -/
private def neckLine (q : ℂ × ℝ) : ℂ × ℝ :=
  (q.1.re + zeroSign j * μ ^ 2 * q.1.im * I, N.delay j - μ * q.2)

private theorem zeroSign_mul_self : (zeroSign j : ℝ) * zeroSign j = 1 := by
  cases j <;> simp [zeroSign]

private theorem im_neckLine (q : ℂ × ℝ) : (N.neckLine j q).1.im = zeroSign j * μ ^ 2 * q.1.im :=
  congrArg im (add_mul_I (zeroSign j) μ _ _)

private theorem abs_im_neckLine (q : ℂ × ℝ) : |(N.neckLine j q).1.im| = μ ^ 2 * |q.1.im| := by
  have h1 : |(zeroSign j : ℝ)| = 1 := by cases j <;> simp [zeroSign]
  rw [im_neckLine, abs_mul, abs_mul, h1, one_mul, abs_of_nonneg (sq_nonneg μ)]

private theorem exists_neckLine (hμ : 0 < μ) (p : ℂ × ℝ) : ∃ q, N.neckLine j q = p := by
  refine ⟨(⟨p.1.re, zeroSign j * p.1.im / μ ^ 2⟩, (N.delay j - p.2) / μ),
    Prod.ext (Complex.ext ?_ ?_) ?_⟩
  · rw [neckLine, add_mul_I]
  · rw [im_neckLine]
    field_simp
    linear_combination p.1.im * zeroSign_mul_self j
  · simp [neckLine, mul_div_cancel₀ _ hμ.ne']

variable {N j}

private theorem height_neckLine (hμ : 0 < μ) {q : ℂ × ℝ} (hq : q.2 ≤ d) :
    N.height j (N.neckLine j q).2 = μ ^ 2 := by
  have h1 : (N.delay j - (N.neckLine j q).2) / μ = q.2 := by
    rw [neckLine, sub_sub_cancel, mul_div_cancel_left₀ _ hμ.ne']
  rw [height, neckHeight, h1, H.stretch_eq_one _ hq, one_pow, mul_one]

private theorem line_neckLine {q : ℂ × ℝ} (hq : q.2 ∈ Ioc 0 d) (hz : |q.1.im| < 1)
    (hB : ‖neckPoint w H.radius q‖ < B) :
    N.line j (N.neckLine j q) = N.handle j (neckPoint w H.radius q) :=
  N.line_eq_handle j q.1 q.2 hq.1 (by rwa [H.stretch_eq_one _ hq.2, one_pow])
    (mem_ball_zero_iff.2 hB)

variable {x : Fin g ⊕ Fin g → ℝ} {G : ExactField o} {K κ ℓ : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}

private theorem IsGuided.width_pos (hG : N.IsGuided K κ ℓ η q (fun _ => G) ξ V) (hμ : 0 < μ)
    (hd : 2 < d) (j : Fin g ⊕ Fin g) : 0 < η := by
  have h1 := ((hG.isGuide j).norm_curve_le 0 0 ⟨le_rfl, by nlinarith [N.lt_delay j]⟩).1
  have h2 : 0 < N.height j 0 := mul_pos (pow_pos hμ 2) (pow_pos (H.stretch_pos _) 2)
  have h3 : 0 ≤ K * μ := (mul_nonneg_iff_of_pos_right h2).1 (le_trans (by positivity) h1)
  linarith [hG.mul_lt]

/-- A static field differs from the aligned field only where the lines are turned. -/
private theorem IsStill.form_eq_of_ne (h : N.IsStill η x G)
    (hG : N.IsGuided K κ ℓ η q (fun _ => G) ξ V) (hμ : 0 < μ) (hη : η ≤ 1) (hd : 2 < d)
    (hB : ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B) {y : M}
    (hy : ∀ j, ∀ p : ℂ × ℝ, |p.1.im| ≤ 3 / 4 * η → p.2 ∈ Icc 1 d →
      y ≠ N.handle j (neckPoint w H.radius p)) : G.form y = N.form y := by
  by_cases h0 : y ∈ ⋃ j, N.line j '' N.strip η j
  swap
  · exact h.form_eq y h0
  obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 h0
  have hη0 := hG.width_pos hμ hd j
  have h1 : (edgeGuide w (zeroSign j) μ d (N.delay j) (ν j) (N.height j) fun _ => x j).cutForm
      (fun t => η * N.height j t / 2) (0, p) = 0 := by
    obtain ⟨q, rfl⟩ := N.exists_neckLine j hμ p
    by_cases h2 : q.2 ∈ Icc 1 (d - 1)
    · have h3 : q.2 ∈ Icc 1 d := ⟨h2.1, by linarith [h2.2]⟩
      have h4 : 3 / 4 * η < |q.1.im| := by
        by_contra! h4
        exact hy j q h4 h3 (line_neckLine ⟨by linarith [h3.1], h3.2⟩ (by linarith)
          (hB q (by linarith) ⟨by linarith [h3.1], h3.2⟩))
      have h5 : 3 / 2 < |(N.neckLine j q).1.im / (η * N.height j (N.neckLine j q).2 / 2)| := by
        have h6 : 0 < η * μ ^ 2 / 2 := by positivity
        rw [height_neckLine hμ h3.2, abs_div, abs_im_neckLine, abs_of_pos h6, lt_div_iff₀ h6]
        linarith [mul_lt_mul_of_pos_left h4 (pow_pos hμ 2)]
      rw [Guide.cutForm, Real.smoothTransition.zero_of_nonpos, zero_smul]
      rw [← sq_abs]
      nlinarith
    · refine cutForm_edgeGuide_eq_zero _ hμ hd (by nlinarith [N.lt_delay j]) ?_ 0 _
      rw [mem_Icc, not_and_or, not_le, not_le] at h2
      refine h2.symm.imp (fun h2 => ?_) fun h2 => ?_
      · exact sub_lt_sub_left (mul_lt_mul_of_pos_left h2 hμ) _
      · exact sub_lt_sub_left (mul_lt_of_lt_one_right hμ h2) _
  have h2 := (N.isLineStrip j).isLocalDiffeomorphAt (by cases j <;> simp [zeroSign])
    (hG.mem_lineDomain j p hp.1 hp.2.le)
  let L := h2.mfderivToContinuousLinearEquiv (by simp)
  ext v
  have h3 := h.form_apply j p hp (L.symm (v 0))
  have h4 : mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) p (L.symm (v 0)) = v 0 := L.apply_symm_apply _
  have h5 : (fun _ => v 0) = v := funext fun i => congrArg v (Subsingleton.elim 0 i)
  rw [h1, h4, h5] at h3
  simpa using h3

/-- Beyond the lines that are turned, the static field is the aligned field. -/
private theorem IsStill.eventually_form_eq (h : N.IsStill η x G)
    (hG : N.IsGuided K κ ℓ η q (fun _ => G) ξ V) (hμ : 0 < μ) (hη : η ≤ 1) (hd : 2 < d)
    (hw : 0 < w) (hB : ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B)
    {p : ℂ × ℝ} (hp : η ≤ |p.1.im|) (hp1 : |p.1.im| ≤ 1) (ht : p.2 ∈ Icc 1 d) :
    ∀ᶠ y in 𝓝 (N.handle j (neckPoint w H.radius p)), G.form y = N.form y := by
  have hη0 := hG.width_pos hμ hd j
  have hs (i) : (N.handle i).source = ball 0 B := (N.isScaled i).source_eq
  have h0 {p : ℂ × ℝ} (hp : |p.1.im| ≤ 1) (ht : p.2 ∈ Icc 1 d) (i : Fin g ⊕ Fin g) :
      neckPoint w H.radius p ∈ (N.handle i).source := by
    rw [hs, mem_ball_zero_iff]
    exact hB p hp ⟨by linarith [ht.1], ht.2⟩
  -- the product of the height and the square of the distance from the axis
  let f (y : EuclideanSpace ℝ (Fin 3)) : ℝ := |y 2| * (y 0 ^ 2 + y 1 ^ 2)
  have hf : Continuous f := by fun_prop
  have h1 {p : ℂ × ℝ} (ht : p.2 ∈ Icc 1 d) :
      f (neckPoint w H.radius p) = w / π * |p.1.im| := by
    have h2 := H.radius_pos (zero_le_one.trans ht.1)
    have h3 : neckPoint w H.radius p 2 = w * p.1.im / (π * H.radius p.2 ^ 2) := by
      simp [neckPoint_eq]
    simp only [f]
    rw [neckPoint_sq_add_sq, h3, abs_div, abs_mul, abs_of_pos hw,
      abs_of_pos (by positivity : 0 < π * H.radius p.2 ^ 2)]
    field_simp
  have h2 : ∀ᶠ y in 𝓝 (N.handle j (neckPoint w H.radius p)), y ∈ (N.handle j).target ∧
      w / π * (3 / 4 * η) < f ((N.handle j).symm y) := by
    refine ((N.handle j).open_target.eventually_mem ((N.handle j).map_source (h0 hp1 ht j))).and ?_
    have h3 := (hf.continuousAt.comp ((N.handle j).continuousAt_symm
      ((N.handle j).map_source (h0 hp1 ht j)))).tendsto
    refine h3.eventually_const_lt ?_
    rw [Function.comp_apply, (N.handle j).left_inv (h0 hp1 ht j), h1 ht]
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  refine h2.mono fun y hy => h.form_eq_of_ne hG hμ hη hd hB ?_
  rintro i p hp ht rfl
  have h3 : i = j := by
    by_contra hij
    exact disjoint_left.1 (N.disjoint hij)
      (.inl ((N.handle i).map_source (h0 (by linarith) ht i))) (.inl hy.1)
  subst h3
  rw [(N.handle i).left_inv (h0 (by linarith) ht i), h1 ht] at hy
  exact hy.2.not_ge (mul_le_mul_of_nonneg_left hp (by positivity))

/-- The coordinates of the lines that are turned. -/
private theorem IsGuided.mfderiv_handle (hG : N.IsGuided K κ ℓ η q (fun _ => G) ξ V) (hμ : 0 < μ)
    (hη : η ≤ 1) (hB : ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B)
    {p : ℂ × ℝ} (hp : |p.1.im| < η) (ht : p.2 ∈ Icc 1 d) :
    N.neckLine j p ∈ N.strip η j ∧ ∀ u : ℂ × ℝ,
      (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) (N.handle j)
        (neckPoint w H.radius p) (fderiv ℝ (neckPoint w H.radius) p u)) =
          mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) (N.neckLine j p)
            (u.1.re + zeroSign j * μ ^ 2 * u.1.im * I, -(μ * u.2)) := by
  have ht0 : 0 < p.2 := one_pos.trans_le ht.1
  have h1 : N.neckLine j p ∈ N.strip η j := by
    refine ⟨⟨?_, sub_lt_self _ (mul_pos hμ ht0)⟩, ?_⟩
    · have h2 := mul_le_mul_of_nonneg_left ht.2 hμ.le
      have h3 := N.lt_delay j
      exact sub_pos.2 (by linarith)
    · rw [abs_im_neckLine, height_neckLine hμ ht.2, mul_comm η]
      exact mul_lt_mul_of_pos_left hp (pow_pos hμ 2)
  have h2 : ‖neckPoint w H.radius p‖ < B := hB p (by linarith) ⟨ht0.le, ht.2⟩
  have h3 : ContDiffAt ℝ ∞ (neckPoint w H.radius) p :=
    contDiffAt_neckPoint w H.contDiff_radius (H.radius_pos ht0.le).ne'
  refine ⟨h1, mfderiv_neck ?_ (h3.differentiableAt (by simp)) ?_ ?_⟩
  · exact (N.isScaled j).isSmoothChart.mdifferentiable.mdifferentiableAt
      ((N.isScaled j).source_eq ▸ mem_ball_zero_iff.2 h2)
  · exact ((N.isLineStrip j).contMDiffAt _
      (hG.mem_lineDomain j _ h1.1 h1.2.le)).mdifferentiableAt (by simp)
  · have h4 : ∀ᶠ q : ℂ × ℝ in 𝓝 p, 0 < q.2 :=
      (continuous_snd.tendsto _).eventually (lt_mem_nhds ht0)
    have h5 : ∀ᶠ q : ℂ × ℝ in 𝓝 p, |q.1.im| < H.stretch q.2 ^ 2 := by
      have h5 := H.contDiff_stretch.continuous
      refine (isOpen_lt (f := fun q : ℂ × ℝ => |q.1.im|) (by fun_prop) (by fun_prop)).mem_nhds ?_
      rw [mem_ofPred_eq, H.stretch_eq_one _ ht.2, one_pow]
      exact hp.trans_le hη
    filter_upwards [h4, h5, h3.continuousAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h2))]
      with q h4 h5 h6
    exact N.line_eq_handle j q.1 q.2 h4 h5 h6

/-- **Static fields have bent necks**: they differ from the aligned field in the necks of the
handles only, and the slopes are small there. -/
theorem IsStill.hasBentNecks (h : N.IsStill η x G) (hG : N.IsGuided K κ ℓ η q (fun _ => G) ξ V)
    (hV : ∀ j s (r t : ℝ), t ∈ Ioo 0 (N.delay j) → (V j (s, r, t)).1.im = 0) (hμ : 0 < μ)
    (hη : η ≤ 1) (hd : 2 < d) (hw : 0 < w)
    (hB : ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B) :
    N.HasBentNecks G where
  frame_eq := h.frame_eq
  form_eq y hy := h.form_eq_of_ne hG hμ hη hd hB fun j p hp ht => hy j p (by linarith) ht
  exists_vector_eq j z t hz ht := by
    intro y
    rcases lt_or_ge |z.im| η with h0 | h0
    · obtain ⟨hp, h1⟩ := hG.mfderiv_handle hμ hη hB (p := (z, t)) (j := j) h0 ht
      set p := N.neckLine j (z, t) with hpdef
      have h2 := hG.vector_field j 0 p hp
      have h3 := (hG.isGuide j).stripNorm_sub_le 0 p hp
      rw [height_neckLine hμ ht.2, stripNorm, Real.sqrt_sq hμ.le] at h3
      set v := V j (0, p) with hv
      have hσ := zeroSign_mul_self j
      have hσ1 : |(zeroSign j : ℝ)| = 1 := by cases j <;> simp [zeroSign]
      simp only [Prod.fst_sub, Prod.snd_sub, sub_zero] at h3
      have h4 : |v.2 - 1| ≤ 1 / 16 := le_trans (le_add_of_nonneg_left (by positivity)) h3
      have h5 : 15 / 16 ≤ v.2 := by linarith [(abs_le.1 h4).1]
      have h5' : 0 < v.2 := by linarith
      let D : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) p
      let Gv (y : M) : EuclideanSpace ℝ (Fin 3) := G.vector (G.field y) y
      have h6 : N.line j p = y := line_neckLine ⟨by linarith [ht.1], ht.2⟩ (by linarith)
        (hB _ (by linarith) ⟨by linarith [ht.1], ht.2⟩)
      let a : ℂ := ⟨-(μ * v.1.re / v.2), -(zeroSign j * v.1.im / (μ * v.2))⟩
      refine ⟨a, v.2 / μ, ?_, ?_, fun hz0 => ?_, div_pos h5' hμ, ?_⟩
      · have h7 : μ * |v.1.re| ≤ 1 / 16 := by
          have := div_nonneg (abs_nonneg v.1.im) hμ.le
          linarith [abs_nonneg (v.2 - 1)]
        simp only [a]
        rw [abs_neg, abs_div, abs_mul, abs_of_pos hμ, abs_of_pos h5', div_le_one h5']
        linarith
      · have h7 : |v.1.im| / μ ≤ 1 / 16 := by
          have := mul_nonneg hμ.le (abs_nonneg v.1.re)
          linarith [abs_nonneg (v.2 - 1)]
        simp only [a]
        rw [abs_neg, abs_div, abs_mul, hσ1, one_mul, abs_of_pos (mul_pos hμ h5'), ← div_div,
          div_le_one h5']
        linarith
      · have h7 : p = ((z.re : ℂ), N.delay j - μ * t) := by
          simp [hpdef, neckLine, hz0]
        have h8 : v.1.im = 0 := by
          rw [hv, h7]
          exact hV j 0 _ _ hp.1
        simp [a, h8]
      · have h7 : (zeroSign j * (v.2 / μ)) • (((a.re : ℂ) + zeroSign j * μ ^ 2 * a.im * I,
            -(μ * (1 : ℝ))) : ℂ × ℝ) = -zeroSign j • v := by
          rw [add_mul_I]
          refine Prod.ext (Complex.ext ?_ ?_) ?_
          · simp [a]
            field_simp
          · simp [a]
            field_simp
            linear_combination zeroSign j * v.1.im * hσ
          · simp
            field_simp
        change Gv y = (zeroSign j * (v.2 / μ)) • (show EuclideanSpace ℝ (Fin 3) from
          mfderiv (𝓡 3) (𝓡 3) (N.handle j) (neckPoint w H.radius (z, t))
            (fderiv ℝ (neckPoint w H.radius) (z, t) (a, 1)))
        rw [h1 (a, 1), ← h6]
        exact h2.trans ((map_smul D _ _).symm.trans ((congrArg D h7.symm).trans (map_smul D _ _)))
    · have h1 := h.eventually_form_eq hG hμ hη hd hw hB (p := (z, t)) (j := j) h0 (by linarith) ht
      obtain ⟨c, hc, h2⟩ := ExactField.exists_vector_eq_smul_vector (F := N.toExactField) (N := G)
        (extDeriv_congr_of_eventuallyEq h1)
      have h3 : neckPoint w H.radius (z, t) ∈ ball 0 B := mem_ball_zero_iff.2
        (hB _ (by linarith) ⟨by linarith [ht.1], ht.2⟩)
      refine ⟨0, c / μ, by simp, by simp, by simp, div_pos hc hμ, ?_⟩
      have h4 := (H.isLineMap z t (by linarith [ht.1]) (by
        rw [H.stretch_eq_one _ ht.2]
        linarith)).mfderiv_apply
      rw [one_smul, mfderiv_eq_fderiv] at h4
      have h5 : N.vector (N.field y) y =
          zeroSign j • N.vector (H.field (neckPoint w H.radius (z, t))) y := by
        rw [(N.isScaled j).field_apply _ h3, ← N.coord_symm_apply, ← N.coord_symm_apply, map_smul]
      have h6 := (N.isScaled j).mfderiv_vector h3 (H.field (neckPoint w H.radius (z, t)))
      let Φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        mfderiv (𝓡 3) (𝓡 3) (N.handle j) (neckPoint w H.radius (z, t))
      have h7 := (congrArg Φ h4).trans h6
      refine h2.trans (Eq.trans ?_ (congrArg ((zeroSign j * (c / μ)) • ·) h7).symm)
      change c • N.vector (N.field y) y = (zeroSign j * (c / μ)) • μ • N.vector _ y
      rw [h5, smul_smul, smul_smul]
      congr 1
      field_simp
  abs_form_sub_le j z t hz ht u := by
    intro y v
    rcases lt_or_ge |z.im| η with h0 | h0
    · obtain ⟨hp, h1⟩ := hG.mfderiv_handle hμ hη hB (p := (z, t)) (j := j) h0 ht
      set p := N.neckLine j (z, t)
      have h2 := h.form_apply j p hp (u.1.re + zeroSign j * μ ^ 2 * u.1.im * I, -(μ * u.2))
      have h3 : N.line j p = y := line_neckLine ⟨by linarith [ht.1], ht.2⟩ (by linarith)
        (hB _ (by linarith) ⟨by linarith [ht.1], ht.2⟩)
      have h4 (E : ExactField o) : E.form y (fun _ => v) = E.form (N.line j p) fun _ =>
          mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) p
            (u.1.re + zeroSign j * μ ^ 2 * u.1.im * I, -(μ * u.2)) :=
        congrArg₂ (fun (y : M) (v : EuclideanSpace ℝ (Fin 3)) => E.form y fun _ => v) h3.symm (h1 u)
      rw [h4, h4, h2, add_sub_cancel_left]
      have h5 : N.height j p.2 = μ ^ 2 := height_neckLine hμ ht.2
      have h6 : μ ≤ p.2 := by
        have h6 := mul_le_mul_of_nonneg_left ht.2 hμ.le
        have h7 := N.lt_delay j
        exact le_sub_iff_add_le.2 (by linarith)
      obtain ⟨h7, h8⟩ := abs_cutForm_edgeGuide_le (w := w) (σ := zeroSign j) (d := d)
        (D := N.delay j) (ν := ν j) (r := fun t => η * N.height j t / 2) (x j) h6
        (h5 ▸ pow_pos hμ 2) 0 p.1
      rw [h5, Real.sqrt_sq hμ.le] at h8
      rw [abs_im_neckLine] at h7 h8
      rw [add_mul_I]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_neg, abs_mul, abs_of_pos hμ]
      linarith [mul_le_mul_of_nonneg_right h7 (abs_nonneg u.1.re),
        mul_le_mul_of_nonneg_right h8 (abs_nonneg u.2)]
    · rw [(h.eventually_form_eq hG hμ hη hd hw hB (p := (z, t)) h0 (by linarith) ht).self_of_nhds,
        sub_self, abs_zero]
      positivity

end AlignedField

end SeibergWitten.HeegaardPlug
