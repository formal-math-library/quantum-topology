/-
Extension of germs of diffeomorphisms of a band around a circle.
-/
import Canon.Lemmas.Bordism.CircleIsotopy
import Canon.Lemmas.Manifold.CollarGermRel
import Canon.Lemmas.Torus.Covering
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Germs of diffeomorphisms of the band around a circle

A diffeomorphism between two neighbourhoods of the circle `Circle × {0}` in the cylinder
`Circle × ℝ` which carries the circle onto itself with degree one and keeps the sides agrees near
the circle with a diffeomorphism of the whole cylinder which is the identity far out.  The germ is
given by its lift `(θ, t) ↦ (A (θ, t), b (θ, t))` to the strip.

The extension is a change of height along the vertical lines followed by a change of angle along
the horizontal ones.  The height is `t + ψ t * (b (θ, τ t) - τ t)`, where `τ` is the identity near
`0`, has slope in `[0, 1]` and is constant far out, and `ψ` is a cutoff so slowly varying that the
derivative in `t` stays positive.  The angle is interpolated with the identity by a cutoff in the
height, evaluated at `τ` of it.

## Main results

* `Circle.exists_strip_mem`: an open periodic set around the line contains a strip.
* `Circle.exists_lift_germ_extension`: the extension in the strip.
* `Circle.exists_diffeomorph_cylinder_germ`: the extension in the cylinder.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Circle

/-- An open set of the plane around the line `ℝ × {0}` which is invariant under the translations
of the angle by the multiples of `2π` contains a strip around the line. -/
theorem exists_strip_mem {O : Set (ℝ × ℝ)} (hO : IsOpen O) (h0 : ∀ θ, (θ, (0 : ℝ)) ∈ O)
    (hper : ∀ (θ t : ℝ) (k : ℤ), (θ, t) ∈ O → (θ + k * (2 * Real.pi), t) ∈ O) :
    ∃ δ > 0, ∀ θ t : ℝ, |t| ≤ δ → (θ, t) ∈ O := by
  obtain ⟨u, v, -, hv, hu, h0v, huv⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)) (isCompact_singleton (x := (0 : ℝ))) hO
    (by rintro ⟨θ, t⟩ ⟨-, ht⟩; rw [mem_singleton_iff] at ht; subst ht; exact h0 θ)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv 0 (h0v (mem_singleton 0))
  refine ⟨ε / 2, half_pos hε, fun θ t ht => ?_⟩
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  set k : ℤ := ⌊θ / (2 * Real.pi)⌋ with hk
  have h1 : (k : ℝ) * (2 * Real.pi) ≤ θ := (le_div_iff₀ hpi).1 (Int.floor_le _)
  have h2 : θ < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ hpi).1 (Int.lt_floor_add_one _)
  have hmem : (θ - k * (2 * Real.pi), t) ∈ O :=
    huv ⟨hu ⟨by linarith, by linarith⟩, hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith)⟩
  simpa using hper _ t k hmem

/-- The derivative along the second coordinate as a directional derivative. -/
theorem hasDerivAt_snd_slice {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun t => f (p.1, t)) (fderiv ℝ f p (0, 1)) p.2 :=
  hf.hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))

/-- The derivative along the first coordinate as a directional derivative. -/
theorem hasDerivAt_fst_slice {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun θ => f (θ, p.2)) (fderiv ℝ f p (1, 0)) p.1 :=
  hf.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))

/-- The directional derivatives of a function which changes by constants under the translations
of the angle are periodic. -/
theorem fderiv_add_of_periodic {f : ℝ × ℝ → ℝ} {δ c : ℝ} {p v : ℝ × ℝ}
    (hp : |p.2| < δ) (hper : ∀ q : ℝ × ℝ, |q.2| < δ → f (q + v) = f q + c) :
    fderiv ℝ f (p + v) = fderiv ℝ f p := by
  have hev : (fun q => f (q + v)) =ᶠ[𝓝 p] fun q => f q + c := by
    filter_upwards [(isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds hp]
      with q hq
    exact hper q hq
  have h1 := hev.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right, fderiv_add_const] at h1
  exact h1

/-- A two-sided plateau: the identity on `[-c, c]`, with slope in `[0, 1]`, with values in
`[-2c, 2c]`, and of slope `0` outside. -/
theorem exists_plateau_abs {c : ℝ} (hc : 0 < c) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∀ s, |s| ≤ c → τ s = s) ∧ (∀ s, |τ s| ≤ 2 * c) ∧
      (∀ s, 0 ≤ deriv τ s ∧ deriv τ s ≤ 1) ∧ ∀ s, 2 * c ≤ |s| → deriv τ s = 0 := by
  obtain ⟨τ, hτs, hτid, hτd, -, hτd0, hτnn, hτle⟩ := Manifold.exists_plateau hc
  have hτd' : Differentiable ℝ τ := hτs.differentiable (by simp)
  have hd : ∀ s, HasDerivAt (fun s => -τ (-τ s)) (deriv τ (-τ s) * deriv τ s) s := by
    intro s
    have h := ((hτd' (-τ s)).hasDerivAt.comp s (hτd' s).hasDerivAt.neg).neg
    exact h.congr_deriv (by simp)
  refine ⟨fun s => -τ (-τ s), (hτs.comp hτs.neg).neg, fun s hs => ?_, fun s => ?_, fun s => ?_,
    fun s hs => ?_⟩
  · rw [abs_le] at hs
    show -τ (-τ s) = s
    rw [hτid s hs.2, hτid (-s) (by linarith), neg_neg]
  · rw [abs_neg, abs_le]
    refine ⟨?_, hτle _⟩
    rcases le_total (-τ s) c with h | h
    · rw [hτid _ h]; linarith [hτle s]
    · linarith [hτnn _ (hc.le.trans h)]
  · rw [(hd s).deriv]
    exact ⟨mul_nonneg (hτd _).1 (hτd _).1,
      mul_le_one₀ (hτd _).2 (hτd _).1 (hτd _).2⟩
  · rw [(hd s).deriv]
    rcases le_abs.1 hs with h | h
    · rw [hτd0 s h, mul_zero]
    · rw [hτid s (by linarith), hτd0 (-s) h, zero_mul]

/-- The profile of the cutoffs: `1` on `[-1, 1]` and `0` outside `(-2, 2)`. -/
theorem exists_cutoff : ∃ (φ : ℝ → ℝ) (C : ℝ), ContDiff ℝ ∞ φ ∧ (∀ x, |x| ≤ 1 → φ x = 1) ∧
    (∀ x, 2 ≤ |x| → φ x = 0) ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ ∀ x, |deriv φ x| ≤ C := by
  set φ : ℝ → ℝ := fun x => Real.smoothTransition (2 - x ^ 2) with hφ
  have hs : ContDiff ℝ ∞ φ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))
  have h0 : ∀ x, 2 ≤ |x| → φ x = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs x])
  have hc : HasCompactSupport φ := HasCompactSupport.intro (isCompact_Icc (a := (-2 : ℝ)) (b := 2))
    fun x hx => h0 x (by
      by_contra h
      push Not at h
      rw [abs_lt] at h
      exact hx ⟨h.1.le, h.2.le⟩)
  obtain ⟨C, hC⟩ := hc.deriv.exists_bound_of_continuous (hs.continuous_deriv (by simp))
  refine ⟨φ, C, hs, fun x hx => Real.smoothTransition.one_of_one_le ?_, h0,
    fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, hC⟩
  nlinarith [sq_abs x, abs_nonneg x]

section Germ

variable {A b : ℝ × ℝ → ℝ} {a : ℝ}

/-- **Extension of a germ in the strip.**  Let `(A, b)` be defined and smooth on the strip
`|t| < a`, let it commute with the translations of the angle, let `b` vanish on the line and let
the derivatives of `A` along the line and of `b` across it be positive.  Some diffeomorphism of
the plane which commutes with the translations of the angle agrees with `(A, b)` near the line and
is the identity far out. -/
theorem exists_lift_germ_extension (ha : 0 < a) (hA : ContDiffOn ℝ ∞ A {p | |p.2| < a})
    (hb : ContDiffOn ℝ ∞ b {p | |p.2| < a})
    (hAper : ∀ (θ t : ℝ) (k : ℤ), |t| < a →
      A (θ + k * (2 * Real.pi), t) = A (θ, t) + k * (2 * Real.pi))
    (hbper : ∀ (θ t : ℝ) (k : ℤ), |t| < a → b (θ + k * (2 * Real.pi), t) = b (θ, t))
    (hb0 : ∀ θ, b (θ, 0) = 0) (hAd : ∀ θ, 0 < fderiv ℝ A (θ, 0) (1, 0))
    (hbd : ∀ θ, 0 < fderiv ℝ b (θ, 0) (0, 1)) :
    ∃ (F G : ℝ × ℝ → ℝ × ℝ) (ε R : ℝ), 0 < ε ∧ ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ G ∧
      (∀ p, G (F p) = p) ∧ (∀ q, F (G q) = q) ∧
      (∀ (θ t : ℝ) (k : ℤ), F (θ + k * (2 * Real.pi), t) = F (θ, t) + (k * (2 * Real.pi), 0)) ∧
      (∀ (θ t : ℝ) (k : ℤ), G (θ + k * (2 * Real.pi), t) = G (θ, t) + (k * (2 * Real.pi), 0)) ∧
      (∀ θ t : ℝ, |t| < ε → F (θ, t) = (A (θ, t), b (θ, t))) ∧
      ∀ θ t : ℝ, R ≤ |t| → F (θ, t) = (θ, t) := by
  have hS : IsOpen {p : ℝ × ℝ | |p.2| < a} :=
    isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
  have hadd : ∀ (θ t : ℝ) (k : ℤ),
      (θ, t) + ((k : ℝ) * (2 * Real.pi), (0 : ℝ)) = (θ + k * (2 * Real.pi), t) := fun θ t k => by
    simp
  -- the strip where `b` increases across the line
  obtain ⟨c, hc, hcO⟩ := exists_strip_mem
    (O := {p | |p.2| < a} ∩ (fun p => fderiv ℝ b p (0, 1)) ⁻¹' Ioi 0)
    (((hb.continuousOn_fderiv_of_isOpen hS (by simp)).clm_apply
      continuousOn_const).isOpen_inter_preimage hS isOpen_Ioi)
    (fun θ => ⟨by simpa using ha, hbd θ⟩) (by
      rintro θ t k ⟨ht, hpos⟩
      refine ⟨ht, ?_⟩
      show 0 < fderiv ℝ b _ _
      rw [← hadd, fderiv_add_of_periodic (δ := a) (c := 0) (show |((θ, t) : ℝ × ℝ).2| < a from ht)
        (fun q hq => by rw [add_zero, ← hbper q.1 q.2 k hq, ← hadd])]
      exact hpos)
  obtain ⟨τ, hτs, hτid, hτb, hτd, hτd0⟩ := exists_plateau_abs (half_pos hc)
  have hτc : ∀ t, |τ t| ≤ c := fun t => (hτb t).trans_eq (by ring)
  have hτa : ∀ t, |τ t| < a := fun t => (hcO 0 _ (hτc t)).1
  obtain ⟨φ, C, hφs, hφ1, hφ0, hφ01, hφC⟩ := exists_cutoff
  -- the excess of the height and its bound
  set e : ℝ × ℝ → ℝ := fun p => b (p.1, τ p.2) - τ p.2 with he
  have hes : ContDiff ℝ ∞ e := by
    refine ContDiff.sub ?_ (hτs.comp contDiff_snd)
    exact hb.comp_contDiff (contDiff_fst.prodMk (hτs.comp contDiff_snd)) fun p => hτa p.2
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod
    (isCompact_Icc (a := -c) (b := c))).exists_bound_of_continuousOn
      (f := fun p : ℝ × ℝ => b p - p.2)
      ((hb.continuousOn.mono fun p hp => (hcO p.1 p.2 (abs_le.2 hp.2)).1).sub continuousOn_snd)
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have heM : ∀ p, |e p| ≤ M := by
    rintro ⟨θ, t⟩
    set k : ℤ := ⌊θ / (2 * Real.pi)⌋ with hk
    have h1 : (k : ℝ) * (2 * Real.pi) ≤ θ := (le_div_iff₀ hpi).1 (Int.floor_le _)
    have h2 : θ < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ hpi).1 (Int.lt_floor_add_one _)
    have h3 := hM (θ - k * (2 * Real.pi), τ t) ⟨⟨by linarith, by linarith⟩, abs_le.1 (hτc t)⟩
    rw [Real.norm_eq_abs] at h3
    rwa [← hbper _ _ k (hτa t), sub_add_cancel] at h3
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (heM 0)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hφC 0)
  -- the height
  set L : ℝ := c + C * M + 1 with hL
  have hLc : c ≤ L := by nlinarith [mul_nonneg hC0 hM0]
  have hL0 : 0 < L := lt_of_lt_of_le hc hLc
  set B : ℝ × ℝ → ℝ := fun p => p.2 + φ (p.2 / L) * e p with hB
  have hBs : ContDiff ℝ ∞ B :=
    contDiff_snd.add ((hφs.comp (contDiff_snd.div_const L)).mul hes)
  have hBd : ∀ p, 0 < fderiv ℝ B p (0, 1) := by
    rintro ⟨θ, t⟩
    have hbslice := hasDerivAt_snd_slice (f := b) (p := (θ, τ t))
      ((hb.differentiableOn (by simp)).differentiableAt (hS.mem_nhds (hτa t)))
    have hτdt : HasDerivAt τ (deriv τ t) t := (hτs.differentiable (by simp) t).hasDerivAt
    have he' : HasDerivAt (fun s => e (θ, s))
        (fderiv ℝ b (θ, τ t) (0, 1) * deriv τ t - deriv τ t) t :=
      (hbslice.comp t hτdt).sub hτdt
    have hφ' : HasDerivAt (fun s => φ (s / L)) (deriv φ (t / L) * (1 / L)) t :=
      (hφs.differentiable (by simp) _).hasDerivAt.comp t ((hasDerivAt_id t).div_const L)
    have hB' : HasDerivAt (fun s => B (θ, s)) _ t := (hasDerivAt_id t).add (hφ'.mul he')
    rw [← (hasDerivAt_snd_slice (hBs.differentiable (by simp) (θ, t))).deriv, hB'.deriv]
    have hbpos : 0 < fderiv ℝ b (θ, τ t) (0, 1) := (hcO θ _ (hτc t)).2
    rcases le_or_gt |t| L with hle | hlt
    · have h1 : φ (t / L) = 1 := hφ1 _ (by rwa [abs_div, abs_of_pos hL0, div_le_one hL0])
      have h2 : deriv φ (t / L) = 0 := IsLocalMax.deriv_eq_zero
        (Eventually.of_forall fun x => (hφ01 x).2.trans_eq h1.symm)
      rw [h1, h2]
      obtain ⟨h3, h4⟩ := hτd t
      rcases lt_or_ge (deriv τ t) 1 with h | h
      · nlinarith [mul_nonneg h3 hbpos.le]
      · rw [le_antisymm h4 h]; linarith
    · rw [hτd0 t (by linarith)]
      have h5 : |deriv φ (t / L) * (1 / L) * e (θ, t)| < 1 := by
        rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.2 hL0), mul_one_div, div_mul_eq_mul_div,
          div_lt_one hL0]
        calc |deriv φ (t / L)| * |e (θ, t)| ≤ C * M :=
              mul_le_mul (hφC _) (heM _) (abs_nonneg _) hC0
          _ < L := by linarith
      have := (abs_lt.1 h5).1
      simp only [mul_zero, sub_zero, add_zero]
      linarith
  have hBfar : ∀ θ t : ℝ, 2 * L ≤ |t| → B (θ, t) = t := fun θ t ht => by
    simp [hB, hφ0 (t / L) (by rwa [abs_div, abs_of_pos hL0, le_div_iff₀ hL0])]
  have hBnear : ∀ θ t : ℝ, |t| ≤ c / 2 → B (θ, t) = b (θ, t) := fun θ t ht => by
    have h1 : φ (t / L) = 1 :=
      hφ1 _ (by rw [abs_div, abs_of_pos hL0, div_le_one hL0]; linarith)
    simp [hB, he, h1, hτid t ht]
  have hBper : ∀ (θ t : ℝ) (k : ℤ), B (θ + k * (2 * Real.pi), t) = B (θ, t) := fun θ t k => by
    simp [hB, he, hbper θ _ k (hτa t)]
  have hBsurj : ∀ θ, Function.Surjective fun t => B (θ, t) := fun θ => by
    refine (hBs.continuous.comp (continuous_const.prodMk continuous_id)).surjective ?_ ?_
    · exact tendsto_id.congr' ((eventually_ge_atTop (2 * L)).mono fun t ht =>
        (hBfar θ t (ht.trans (le_abs_self t))).symm)
    · exact tendsto_id.congr' ((eventually_le_atBot (-(2 * L))).mono fun t ht =>
        (hBfar θ t (le_trans (by linarith) (neg_le_abs t))).symm)
  obtain ⟨β, hβs, hBβ, hβB⟩ := exists_contDiff_fibrewise_inverse hBs hBd hBsurj
  have hβ0 : ∀ θ, β (θ, 0) = 0 := fun θ => by
    have h := hβB θ 0
    rwa [hBnear θ 0 (by rw [abs_zero]; linarith), hb0] at h
  have hβper : ∀ (θ s : ℝ) (k : ℤ), β (θ + k * (2 * Real.pi), s) = β (θ, s) := fun θ s k => by
    have h := hβB (θ + k * (2 * Real.pi)) (β (θ, s))
    rwa [hBper, hBβ] at h
  -- the angle
  set A' : ℝ × ℝ → ℝ := fun p => A (p.1, β p) with hA'
  have hS' : IsOpen {p : ℝ × ℝ | |β p| < a} :=
    isOpen_lt (continuous_abs.comp hβs.continuous) continuous_const
  have hA's : ContDiffOn ℝ ∞ A' {p | |β p| < a} :=
    hA.comp (contDiff_fst.prodMk hβs).contDiffOn fun p hp => hp
  have hA'per : ∀ (θ s : ℝ) (k : ℤ), |β (θ, s)| < a →
      A' (θ + k * (2 * Real.pi), s) = A' (θ, s) + k * (2 * Real.pi) := fun θ s k h => by
    simp only [hA', hβper, hAper θ _ k h]
  obtain ⟨δ, hδ, hδO⟩ := exists_strip_mem hS' (fun θ => by simpa [hβ0] using ha)
    (fun θ t k h => by simpa [hβper] using h)
  obtain ⟨d, hd, hdO⟩ := exists_strip_mem
    (O := {p | |p.2| < δ} ∩ (fun p => fderiv ℝ A' p (1, 0)) ⁻¹' Ioi 0)
    ((((hA's.mono fun p hp => hδO p.1 p.2 (le_of_lt hp)).continuousOn_fderiv_of_isOpen
      (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const) (by simp)).clm_apply
      continuousOn_const).isOpen_inter_preimage
        (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const) isOpen_Ioi)
    (fun θ => ⟨by simpa using hδ, by
      show 0 < fderiv ℝ A' (θ, 0) (1, 0)
      have h1 := hasDerivAt_fst_slice (f := A') (p := (θ, 0))
        ((hA's.differentiableOn (by simp)).differentiableAt
          (hS'.mem_nhds (hδO θ 0 (by rw [abs_zero]; exact hδ.le))))
      have h2 := hasDerivAt_fst_slice (f := A) (p := (θ, 0))
        ((hA.differentiableOn (by simp)).differentiableAt
          (hS.mem_nhds (show |((θ, 0) : ℝ × ℝ).2| < a by simpa using ha)))
      have h3 : (fun x => A' (x, (0 : ℝ))) = fun x => A (x, 0) := by
        funext x; simp only [hA', hβ0]
      rw [h3] at h1
      rw [h1.unique h2]
      exact hAd θ⟩) (by
      rintro θ t k ⟨ht, hpos⟩
      refine ⟨ht, ?_⟩
      show 0 < fderiv ℝ A' _ _
      rw [← hadd, fderiv_add_of_periodic (δ := δ) (c := k * (2 * Real.pi))
        (show |((θ, t) : ℝ × ℝ).2| < δ from ht)
        (fun q hq => by rw [← hA'per q.1 q.2 k (hδO q.1 q.2 hq.le), ← hadd])]
      exact hpos)
  obtain ⟨σ, hσs, hσid, hσb, -, -⟩ := exists_plateau_abs (half_pos hd)
  have hσd : ∀ s, |σ s| ≤ d := fun s => (hσb s).trans_eq (by ring)
  have hσδ : ∀ θ s, |β (θ, σ s)| < a := fun θ s =>
    hδO θ _ (le_of_lt (hdO θ _ (hσd s)).1)
  set K : ℝ × ℝ → ℝ := fun p => p.2 + φ p.1 * (A' (p.2, σ p.1) - p.2) with hK
  have hKs : ContDiff ℝ ∞ K := contDiff_snd.add ((hφs.comp contDiff_fst).mul
    ((hA's.comp_contDiff (contDiff_snd.prodMk (hσs.comp contDiff_fst))
      fun p => hσδ p.2 p.1).sub contDiff_snd))
  have hKd : ∀ p, 0 < fderiv ℝ K p (0, 1) := by
    rintro ⟨s, θ⟩
    have h1 := hasDerivAt_fst_slice (f := A') (p := (θ, σ s))
      ((hA's.differentiableOn (by simp)).differentiableAt (hS'.mem_nhds (hσδ θ s)))
    have hK' : HasDerivAt (fun x => K (s, x))
        (1 + φ s * (fderiv ℝ A' (θ, σ s) (1, 0) - 1)) θ :=
      (hasDerivAt_id θ).add ((h1.sub (hasDerivAt_id θ)).const_mul (φ s))
    rw [← (hasDerivAt_snd_slice (hKs.differentiable (by simp) (s, θ))).deriv, hK'.deriv]
    have hpos : 0 < fderiv ℝ A' (θ, σ s) (1, 0) := (hdO θ _ (hσd s)).2
    obtain ⟨h3, h4⟩ := hφ01 s
    rcases lt_or_ge (φ s) 1 with h | h
    · nlinarith [mul_nonneg h3 hpos.le]
    · rw [le_antisymm h4 h]; linarith
  have hKper : ∀ (s θ : ℝ) (k : ℤ),
      K (s, θ + k * (2 * Real.pi)) = K (s, θ) + k * (2 * Real.pi) := fun s θ k => by
    simp only [hK, hA'per θ _ k (hσδ θ s)]
    ring
  obtain ⟨E, hEs, hKE, hEK⟩ := exists_contDiff_fibrewise_inverse hKs hKd fun s =>
    surjective_of_add_int_mul (hKs.continuous.comp (continuous_const.prodMk continuous_id))
      (hKper s)
  have hEper : ∀ (s u : ℝ) (k : ℤ),
      E (s, u + k * (2 * Real.pi)) = E (s, u) + k * (2 * Real.pi) := fun s u k => by
    have h := hEK s (E (s, u) + k * (2 * Real.pi))
    rwa [hKper, hKE] at h
  -- the strip where the composition is the germ
  obtain ⟨ε, hε, hεO⟩ := exists_strip_mem
    (O := {p | |p.2| < c / 2} ∩ B ⁻¹' {s | |s| < min (d / 2) 1})
    ((isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).inter
      ((isOpen_lt continuous_abs continuous_const).preimage hBs.continuous))
    (fun θ => by
      have : B (θ, 0) = 0 := by rw [hBnear θ 0 (by rw [abs_zero]; linarith), hb0]
      simp [this, hc, hd])
    (fun θ t k h => by simpa [hBper] using h)
  refine ⟨fun p => (K (B p, p.1), B p), fun q => (E (q.2, q.1), β (E (q.2, q.1), q.2)), ε,
    max (2 * L) 2, hε, (hKs.comp (hBs.prodMk contDiff_fst)).prodMk hBs,
    (hEs.comp (contDiff_snd.prodMk contDiff_fst)).prodMk
      (hβs.comp ((hEs.comp (contDiff_snd.prodMk contDiff_fst)).prodMk contDiff_snd)),
    fun p => ?_, fun q => ?_, fun θ t k => ?_, fun θ t k => ?_, fun θ t ht => ?_, fun θ t ht => ?_⟩
  · simp only [hEK, hβB]
  · simp only [hBβ, hKE]
  · simp [hBper, hKper]
  · simp [hEper, hβper]
  · obtain ⟨h1, h2⟩ := hεO θ t ht.le
    have h1' : |t| ≤ c / 2 := le_of_lt h1
    have h2' : |B (θ, t)| < min (d / 2) 1 := h2
    have hφB : φ (B (θ, t)) = 1 := hφ1 _ (h2'.le.trans (min_le_right _ _))
    have hσB : σ (B (θ, t)) = B (θ, t) := hσid _ (h2'.le.trans (min_le_left _ _))
    simp only [hK, hφB, hσB, hA', hβB]
    rw [hBnear θ t h1']
    simp
  · have h1 : B (θ, t) = t := hBfar θ t ((le_max_left _ _).trans ht)
    simp only [h1, hK, hφ0 t ((le_max_right _ _).trans ht), zero_mul, add_zero]

/-- **Extension of a germ in the cylinder.**  A germ along `Circle × {0}` whose lift to the strip
satisfies the hypotheses of `Circle.exists_lift_germ_extension` extends to a diffeomorphism of
the cylinder which is the identity far out. -/
theorem exists_diffeomorph_cylinder_germ (ha : 0 < a) (hA : ContDiffOn ℝ ∞ A {p | |p.2| < a})
    (hb : ContDiffOn ℝ ∞ b {p | |p.2| < a})
    (hAper : ∀ (θ t : ℝ) (k : ℤ), |t| < a →
      A (θ + k * (2 * Real.pi), t) = A (θ, t) + k * (2 * Real.pi))
    (hbper : ∀ (θ t : ℝ) (k : ℤ), |t| < a → b (θ + k * (2 * Real.pi), t) = b (θ, t))
    (hb0 : ∀ θ, b (θ, 0) = 0) (hAd : ∀ θ, 0 < fderiv ℝ A (θ, 0) (1, 0))
    (hbd : ∀ θ, 0 < fderiv ℝ b (θ, 0) (0, 1)) :
    ∃ (Γ : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), (𝓡 1).prod 𝓘(ℝ, ℝ)⟯ (Circle × ℝ)) (ε R : ℝ),
      0 < ε ∧ (∀ θ t : ℝ, |t| < ε → Γ (exp θ, t) = (exp (A (θ, t)), b (θ, t))) ∧
      ∀ q : Circle × ℝ, R ≤ |q.2| → Γ q = q := by
  obtain ⟨F, G, ε, R, hε, hFs, hGs, hGF, hFG, hFper, hGper, hnear, hfar⟩ :=
    exists_lift_germ_extension ha hA hb hAper hbper hb0 hAd hbd
  let down : (ℝ × ℝ → ℝ × ℝ) → Circle × ℝ → Circle × ℝ := fun H q =>
    (exp (H (Complex.arg (q.1 : ℂ), q.2)).1, (H (Complex.arg (q.1 : ℂ), q.2)).2)
  have hdown : ∀ {H : ℝ × ℝ → ℝ × ℝ},
      (∀ (θ t : ℝ) (k : ℤ), H (θ + k * (2 * Real.pi), t) = H (θ, t) + (k * (2 * Real.pi), 0)) →
      ∀ θ t : ℝ, down H (exp θ, t) = (exp (H (θ, t)).1, (H (θ, t)).2) := by
    intro H hH θ t
    obtain ⟨k, hk⟩ := exp_eq_exp.1 (exp_arg (exp θ))
    simp only [down, hk, hH, Prod.fst_add, Prod.snd_add, add_zero, exp_add, exp_int_mul_two_pi,
      mul_one]
  have hsm : ∀ {H : ℝ × ℝ → ℝ × ℝ}, ContDiff ℝ ∞ H →
      (∀ (θ t : ℝ) (k : ℤ), H (θ + k * (2 * Real.pi), t) = H (θ, t) + (k * (2 * Real.pi), 0)) →
      ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ (down H) := by
    intro H hH hper
    have hπ : SmoothCover.HasSmoothSections (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
        (Prod.map exp (id : ℝ → ℝ)) :=
      SmoothCover.hasSmoothSections_circleExp.prodMap SmoothCover.hasSmoothSections_id
    have hG' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ H :=
      ((contDiff_fst.comp hH).contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)).prodMk
        ((contDiff_snd.comp hH).contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd))
    exact hπ.contMDiff_of_lift (contMDiff_circleExp.prodMap contMDiff_id) hG'
      fun p => hdown hper p.1 p.2
  have hinv : ∀ {H H' : ℝ × ℝ → ℝ × ℝ},
      (∀ (θ t : ℝ) (k : ℤ), H' (θ + k * (2 * Real.pi), t) = H' (θ, t) + (k * (2 * Real.pi), 0)) →
      (∀ p, H' (H p) = p) → ∀ q : Circle × ℝ, down H' (down H q) = q := by
    intro H H' hper hcomp q
    rw [show down H q = (exp (H (Complex.arg (q.1 : ℂ), q.2)).1,
      (H (Complex.arg (q.1 : ℂ), q.2)).2) from rfl, hdown hper, hcomp]
    exact Prod.ext (exp_arg q.1) rfl
  refine ⟨{ toFun := down F
            invFun := down G
            left_inv := hinv hGper hGF
            right_inv := hinv hFper hFG
            contMDiff_toFun := hsm hFs hFper
            contMDiff_invFun := hsm hGs hGper }, ε, R, hε, fun θ t ht => ?_, fun q hq => ?_⟩
  · show down F (exp θ, t) = _
    rw [hdown hFper, hnear θ t ht]
  · show down F q = q
    simp only [down, hfar _ _ hq, exp_arg]

end Germ

end Circle
