/-
Two regular solutions of time dependent equations, glued: the composite solution.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedEnd

/-!
# The composite solution

Two solutions of time dependent equations, the first equation one field after the time `1`, the
second that field before the time `-1`, with bijective linearisations, are spliced at the middle
of a long neck.  The spliced path has exactly one small correction to a solution of the glued
equation, and the linearisations near it are bijective with one bound.  As for broken solutions
the linearised equations may carry further terms, and weights which are `1` on the neck.

* `FarTopology.InstantonClosed.exists_centredBorder`: the linearisations on a long neck.
* `FarTopology.InstantonClosed.exists_gluedComposite`: the composite solution.
-/

open Set Filter Topology
open scoped NNReal RealInnerProductSpace BoundedContinuousFunction
open FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

/-- A glued field is continuous in the time and the point when both fields are and they agree
where they meet. -/
theorem continuous_uncurry_gluedField {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]
    {F F' : ℝ → Z → W} {F₀ : Z → W} (hF : ∀ s, 1 ≤ s → F s = F₀)
    (hF' : ∀ s, s ≤ -1 → F' s = F₀) (hc : Continuous (Function.uncurry F))
    (hc' : Continuous (Function.uncurry F')) {T : ℝ} (hT : 1 ≤ T) :
    Continuous (Function.uncurry (gluedField F F' T)) := by
  have h1 : Continuous fun q : ℝ × Z => F (q.1 + T) q.2 :=
    hc.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)
  have h2 : Continuous fun q : ℝ × Z => F' (q.1 - T) q.2 :=
    hc'.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)
  refine (Continuous.if_le h1 h2 continuous_fst (continuous_const (y := (0 : ℝ)))
    fun q hq => ?_).congr fun q => ?_
  · rw [hF _ (by linarith), hF' _ (by linarith)]
  · by_cases h : q.1 ≤ 0 <;> simp [Function.uncurry, gluedField, h]

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {i : S →ₗ[ℝ] H} {A₀ A₁ : ℝ → S →ₗ[ℝ] H}
  {A₂ : S →ₗ[ℝ] H} {B₀ B₁ : ℝ →ᵇ (H →L[ℝ] H)} {R₀ R₁ : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}

/-- **The linearisations on a long neck.**  Near the operators of the two pieces, each on its side
of the middle, the equation is bounded below and solvable, with one bound. -/
theorem exists_centredBorder (hA : ∀ s, 1 ≤ s → A₀ s = A₂) (hA' : ∀ s, s ≤ -1 → A₁ s = A₂)
    (hR₀ : ∀ f v : ℝ →ᵇ H, IsWeakPath i A₀ B₀ f v ↔ v = R₀ f)
    (hR₁ : ∀ f v : ℝ →ᵇ H, IsWeakPath i A₁ B₁ f v ↔ v = R₁ f) :
    ∃ c L ε : ℝ, 0 ≤ c ∧ 1 ≤ L ∧ 0 < ε ∧ ∀ T, L + 1 ≤ T → ∀ B : ℝ →ᵇ (H →L[ℝ] H),
      (∀ t, t ≤ L → ‖B t - B₀ (t + T)‖ ≤ ε) → (∀ t, -L ≤ t → ‖B t - B₁ (t - T)‖ ≤ ε) →
      (∀ f v : ℝ →ᵇ H, IsWeakPath i (gluedField A₀ A₁ T) B f v → ‖v‖ ≤ c * ‖f‖) ∧
      ∀ f : ℝ →ᵇ H, ∃ v : ℝ →ᵇ H, IsWeakPath i (gluedField A₀ A₁ T) B f v := by
  set c := ‖R₀‖ + ‖R₁‖ with hc
  have hc0 : 0 ≤ c := by positivity
  obtain ⟨L₁, ε₁, hL₁, hε₁, hgreen⟩ := exists_gluedGreen (i := i) (S := S) hc0
  obtain ⟨L₂, ε₂, hL₂, hε₂, hzero⟩ := exists_eq_zero_of_glued (i := i) (S := S) hc0
  refine ⟨4 * c, max 1 (max L₁ L₂), min ε₁ ε₂, by positivity, le_max_left _ _, lt_min hε₁ hε₂,
    fun T hT B hn₀ hn₁ => ?_⟩
  set L := max 1 (max L₁ L₂)
  have hl₁ : L₁ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hl₂ : L₂ ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  let Bp := B₀.compContinuous (ContinuousMap.addRight T)
  let Bp' := B₁.compContinuous (ContinuousMap.addRight (-T))
  -- A piece moved in time.
  have hmove : ∀ {A : ℝ → S →ₗ[ℝ] H} {Bq : ℝ →ᵇ (H →L[ℝ] H)}
      {R : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}, (∀ f v : ℝ →ᵇ H, IsWeakPath i A Bq f v ↔ v = R f) →
      ∀ (h : ℝ) (f v : ℝ →ᵇ H), IsWeakPath i (fun t => A (t + h))
        (Bq.compContinuous (ContinuousMap.addRight h)) f v ↔
          v = shiftPath h (R (shiftPath (-h) f)) := by
    intro A Bq R hR h f v
    constructor <;> intro hv
    · have h' := hv.comp_add_time (-h)
      have h'' : IsWeakPath i A Bq (shiftPath (-h) f) (shiftPath (-h) v) := by
        convert h' using 1 <;> funext s <;> simp [neg_add_cancel_right]
      rw [← (hR _ _).1 h'', shiftPath_shiftPath_of_add_eq_zero (add_neg_cancel h)]
    · subst hv
      convert ((hR (shiftPath (-h) f) _).2 rfl).comp_add_time h using 1 <;> funext s <;>
        simp [add_neg_cancel_right]
  have hp₀ := hmove hR₀ T
  have hp₁ := hmove hR₁ (-T)
  have hle : ∀ {R : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}, ‖R‖ ≤ c → ∀ (h : ℝ) (f : ℝ →ᵇ H),
      ‖shiftPath h (R (shiftPath (-h) f))‖ ≤ c * ‖f‖ := fun {R} hR h f =>
    (norm_shiftPath_le _ _).trans ((R.le_of_opNorm_le hR _).trans
      (mul_le_mul_of_nonneg_left (norm_shiftPath_le _ _) hc0))
  have hn : ‖R₀‖ ≤ c ∧ ‖R₁‖ ≤ c :=
    ⟨le_add_of_nonneg_right R₁.opNorm_nonneg, le_add_of_nonneg_left R₀.opNorm_nonneg⟩
  have hAl : ∀ t, t ≤ L → gluedField A₀ A₁ T t = A₀ (t + T) := fun t ht =>
    gluedField_eq_left hA hA' (by linarith)
  have hAr : ∀ t, -L ≤ t → gluedField A₀ A₁ T t = A₁ (t + -T) := fun t ht => by
    rw [gluedField_eq_right hA hA' (by linarith), sub_eq_add_neg]
  have hBl : ∀ t, t ≤ L → ‖B t - Bp t‖ ≤ min ε₁ ε₂ := fun t ht => hn₀ t ht
  have hBr : ∀ t, -L ≤ t → ‖B t - Bp' t‖ ≤ min ε₁ ε₂ := fun t ht => by
    simpa [Bp', sub_eq_add_neg] using hn₁ t ht
  obtain ⟨R, hR, hRb⟩ := hgreen (gluedField A₀ A₁ T) (fun t => A₀ (t + T))
    (fun t => A₁ (t + -T)) B Bp Bp'
    ((shiftPath T).comp (R₀.comp (shiftPath (-T))))
    ((shiftPath (-T)).comp (R₁.comp (shiftPath (-(-T)))))
    (fun f => (hp₀ f _).2 rfl) (fun f => (hp₁ f _).2 rfl)
    (ContinuousLinearMap.opNorm_le_bound _ hc0 fun f => hle hn.1 T f)
    (ContinuousLinearMap.opNorm_le_bound _ hc0 fun f => hle hn.2 (-T) f)
    (fun t ht => hAl t (ht.trans hl₁)) (fun t ht => hAr t (by linarith))
    (fun t ht => (hBl t (ht.trans hl₁)).trans (min_le_left _ _))
    (fun t ht => (hBr t (by linarith)).trans (min_le_left _ _))
  refine ⟨fun f v hv => ?_, fun f => ⟨R f, hR f⟩⟩
  have h0 : v - R f = 0 := hzero (gluedField A₀ A₁ T) (fun t => A₀ (t + T))
    (fun t => A₁ (t + -T)) B Bp Bp'
    (fun g u hu => by rw [(hp₀ g u).1 hu]; exact hle hn.1 T g)
    (fun g u hu => by rw [(hp₁ g u).1 hu]; exact hle hn.2 (-T) g)
    (fun t ht => hAl t (ht.trans hl₂)) (fun t ht => hAr t (by linarith))
    (fun t ht => (hBl t (ht.trans hl₂)).trans (min_le_right _ _))
    (fun t ht => (hBr t (by linarith)).trans (min_le_right _ _))
    (v - R f) (by simpa using hv.sub (hR f))
  rw [sub_eq_zero.1 h0]
  exact hRb f

variable {b : H} {p d p' d' g g' : ℝ → H} {C δ : ℝ} {G G' : ℝ → H → H} {G₂ : H → H}
  {E E' : ℝ → H → H →L[ℝ] H} {E₂ : H → H →L[ℝ] H}

/-- **The composite solution.**  Two regular solutions glue, for all long necks, to one solution
near the spliced path in the centred time, unique among the paths as near with the weights.  The
linearisations near the spliced path are bounded below and solvable with one bound. -/
theorem exists_gluedComposite (hp : IsDecayingPiece p d b C δ)
    (hp' : IsDecayingPiece (fun s => p' (-s)) (fun s => -d' (-s)) b C δ) (hδ : 0 < δ)
    (hA : ∀ s, 1 ≤ s → A₀ s = A₂) (hA' : ∀ s, s ≤ -1 → A₁ s = A₂)
    (hG : ∀ s, 1 ≤ s → G s = G₂) (hG' : ∀ s, s ≤ -1 → G' s = G₂) {K : ℝ≥0}
    (hG₂ : LipschitzOnWith K G₂ (Metric.closedBall 0 C))
    (hE : ∀ s, 1 ≤ s → E s = E₂) (hE' : ∀ s, s ≤ -1 → E' s = E₂)
    (hGd : ∀ s, Differentiable ℝ (G s)) (hGd' : ∀ s, Differentiable ℝ (G' s))
    (hGc : Continuous (Function.uncurry G)) (hGc' : Continuous (Function.uncurry G'))
    (hDc : Continuous (Function.uncurry fun s => fderiv ℝ (G s)))
    (hDc' : Continuous (Function.uncurry fun s => fderiv ℝ (G' s)))
    (hEc : Continuous (Function.uncurry E)) (hEc' : Continuous (Function.uncurry E'))
    {k : ℝ} (hk : 0 ≤ k)
    (hGK : ∀ s x y, ‖x‖ ≤ C + 1 → ‖y‖ ≤ C + 1 →
      ‖fderiv ℝ (G s) x - fderiv ℝ (G s) y‖ ≤ k * ‖x - y‖ ∧ ‖E s x - E s y‖ ≤ k * ‖x - y‖)
    (hGK' : ∀ s x y, ‖x‖ ≤ C + 1 → ‖y‖ ≤ C + 1 →
      ‖fderiv ℝ (G' s) x - fderiv ℝ (G' s) y‖ ≤ k * ‖x - y‖ ∧
        ‖E' s x - E' s y‖ ≤ k * ‖x - y‖)
    {φ₀ d₀ φ₁ d₁ : ℝ → ℝ} (hφ₀ : ∀ s, HasDerivAt φ₀ (d₀ s) s ∧ 0 ≤ φ₀ s)
    (hφ₁ : ∀ s, HasDerivAt φ₁ (d₁ s) s ∧ 0 ≤ φ₁ s) (hd₀ : Continuous d₀) (hd₁ : Continuous d₁)
    (hz₀ : ∀ s, 1 ≤ s → φ₀ s = 0 ∧ d₀ s = 0) (hz₁ : ∀ s, s ≤ -1 → φ₁ s = 0 ∧ d₁ s = 0)
    (hwp : IsWeakPath i A₀ 0 (fun s => g s - G s (p s)) p)
    (hwp' : IsWeakPath i A₁ 0 (fun s => g' s - G' s (p' s)) p')
    (hB₀ : ∀ s, B₀ s = fderiv ℝ (G s) (p s) + E s (p s) - d₀ s • ContinuousLinearMap.id ℝ H)
    (hB₁ : ∀ s, B₁ s = fderiv ℝ (G' s) (p' s) + E' s (p' s) - d₁ s • ContinuousLinearMap.id ℝ H)
    (hR₀ : ∀ f v : ℝ →ᵇ H, IsWeakPath i A₀ B₀ f v ↔ v = R₀ f)
    (hR₁ : ∀ f v : ℝ →ᵇ H, IsWeakPath i A₁ B₁ f v ↔ v = R₁ f) :
    ∃ T₀ C' c ρ : ℝ, 0 < ρ ∧ 2 ≤ T₀ ∧ ∀ T, T₀ ≤ T → ∃ P w v : ℝ →ᵇ H,
      (∀ t, P t = preglue b p p' T t) ∧
      (∀ t, v t = Real.exp (-(φ₀ (t + T) + φ₁ (t - T))) • w t) ∧
      IsWeakPath i (gluedField A₀ A₁ T) 0 (fun t => preglue 0 g g' T t -
        gluedField G G' T t (P t + v t) - gluedField E E' T t (P t) (v t))
        (fun t => P t + v t) ∧
      ‖w‖ ≤ C' * Real.exp (-δ * T) ∧
      (∀ u : ℝ →ᵇ H, ‖u‖ ≤ ρ → IsWeakPath i (gluedField A₀ A₁ T) 0
          (fun t => preglue 0 g g' T t -
            gluedField G G' T t (P t + Real.exp (-(φ₀ (t + T) + φ₁ (t - T))) • u t) -
            gluedField E E' T t (P t) (Real.exp (-(φ₀ (t + T) + φ₁ (t - T))) • u t))
          (fun t => P t + Real.exp (-(φ₀ (t + T) + φ₁ (t - T))) • u t) → u = w) ∧
      ∀ (x : ℝ → H) (B : ℝ →ᵇ (H →L[ℝ] H)), (∀ t, ‖x t‖ ≤ ρ) →
        (∀ t, B t = fderiv ℝ (gluedField G G' T t) (P t + x t) +
          gluedField E E' T t (P t + x t) -
          (d₀ (t + T) + d₁ (t - T)) • ContinuousLinearMap.id ℝ H) →
        (∀ f v : ℝ →ᵇ H, IsWeakPath i (gluedField A₀ A₁ T) B f v → ‖v‖ ≤ c * ‖f‖) ∧
        ∀ f : ℝ →ᵇ H, ∃ v : ℝ →ᵇ H, IsWeakPath i (gluedField A₀ A₁ T) B f v := by
  obtain ⟨c, L, ε, hc, hL, hε, hborder⟩ := exists_centredBorder hA hA' hR₀ hR₁
  obtain ⟨a, C₁, hC₁, ha⟩ := exists_gluedDefect_family hp hp' hδ.le hG hG' hG₂
  obtain ⟨LP, hLP, hP⟩ := exists_norm_preglue_sub_le hp hp'
  have hC := hp.nonneg
  set ρ := min (min 1 (1 / (2 * (c * k) + 1))) (ε / (4 * k + 4)) with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min one_pos (by positivity)) (by positivity)
  have hρ1 : ρ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hρsmall : 2 * (c * (k * ρ)) ≤ 1 := by
    have h1 : ρ * (2 * (c * k) + 1) ≤ 1 :=
      (le_div_iff₀ (by positivity)).1 ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have hev : ∀ {x : ℝ}, 0 < x → ∀ M : ℝ, ∀ᶠ T in atTop, M * Real.exp (-δ * T) ≤ x := fun hx M => by
    have h := ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul M)
    rw [mul_zero] at h
    exact h.eventually_le_const hx
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 ((eventually_ge_atTop (L + 2)).and
    ((hev hρ0 (2 * c * C₁)).and
      (hev (by positivity : 0 < ε / (4 * k + 4)) (2 * C * Real.exp (δ * (L + 1))))))
  refine ⟨max T₀ 2, 2 * c * C₁, c, ρ, hρ0, le_max_right _ _, fun T hT => ?_⟩
  obtain ⟨hTL, hsize, hnearT⟩ := hT₀ T ((le_max_left _ _).trans hT)
  have hT2 : 2 ≤ T := (le_max_right _ _).trans hT
  let P : ℝ →ᵇ H := BoundedContinuousFunction.ofNormedAddCommGroup (preglue b p p' T)
    (LipschitzWith.of_dist_le_mul (K := LP.toNNReal) fun t t' => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal LP hLP, Real.norm_eq_abs]
      simpa using hP T T t t').continuous C fun t => norm_preglue_le hp hp' T t
  have hPn : ‖P‖ ≤ C := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hC _
  -- Near the middle the spliced path is near both pieces.
  have hside : ∀ {t : ℝ} (x : H),
      (t ≤ L → ‖P t + x - p (t + T)‖ ≤ 2 * C * Real.exp (-δ * (T - L - 1)) + ‖x‖) ∧
        (-L ≤ t → ‖P t + x - p' (t - T)‖ ≤ 2 * C * Real.exp (-δ * (T - L - 1)) + ‖x‖) :=
    fun {t} x => by
      obtain ⟨h1, h2⟩ := norm_preglue_add_sub_le hp hp' hδ.le (L := L) (T := T) (s := t + T)
        (by linarith) hTL x
      rw [add_sub_cancel_right] at h1 h2
      rw [show t + T - 2 * T = t - T by ring] at h2
      exact ⟨fun h => h1 (by linarith), fun h => h2 (by linarith)⟩
  have hDG : ∀ t, fderiv ℝ (gluedField G G' T t) =
      gluedField (fun s => fderiv ℝ (G s)) (fun s => fderiv ℝ (G' s)) T t := fun t => by
    unfold gluedField
    split <;> rfl
  have hD : ∀ s, 1 ≤ s → fderiv ℝ (G s) = fderiv ℝ G₂ := fun s hs => by rw [hG s hs]
  have hD' : ∀ s, s ≤ -1 → fderiv ℝ (G' s) = fderiv ℝ G₂ := fun s hs => by rw [hG' s hs]
  have hl : ∀ t, t ≤ L → ∀ x, fderiv ℝ (gluedField G G' T t) x + gluedField E E' T t x -
      (d₀ (t + T) + d₁ (t - T)) • ContinuousLinearMap.id ℝ H =
      fderiv ℝ (G (t + T)) x + E (t + T) x - d₀ (t + T) • ContinuousLinearMap.id ℝ H :=
    fun t ht x => by
      rw [hDG, gluedField_eq_left hD hD' (by linarith), gluedField_eq_left hE hE' (by linarith),
        (hz₁ (t - T) (by linarith)).2, add_zero]
  have hr : ∀ t, -L ≤ t → ∀ x, fderiv ℝ (gluedField G G' T t) x + gluedField E E' T t x -
      (d₀ (t + T) + d₁ (t - T)) • ContinuousLinearMap.id ℝ H =
      fderiv ℝ (G' (t - T)) x + E' (t - T) x - d₁ (t - T) • ContinuousLinearMap.id ℝ H :=
    fun t ht x => by
      rw [hDG, gluedField_eq_right hD hD' (by linarith), gluedField_eq_right hE hE' (by linarith),
        (hz₀ (t + T) (by linarith)).2, zero_add]
  have hball' : ∀ s, ‖p' s‖ ≤ C + 1 := fun s => by
    have h := hp'.norm_le (-s)
    rw [neg_neg] at h
    exact h.trans (le_add_of_nonneg_right zero_le_one)
  have hball : ∀ s, ‖p s‖ ≤ C + 1 := fun s =>
    (hp.norm_le s).trans (le_add_of_nonneg_right zero_le_one)
  have hPx : ∀ {x : H} (t : ℝ), ‖x‖ ≤ 1 → ‖P t + x‖ ≤ C + 1 := fun t hx =>
    (norm_add_le _ _).trans (add_le_add ((P.norm_coe_le_norm t).trans hPn) hx)
  -- The linearisations near the spliced path.
  have hnear : ∀ (x : ℝ → H) (B : ℝ →ᵇ (H →L[ℝ] H)), (∀ t, ‖x t‖ ≤ ρ) →
      (∀ t, B t = fderiv ℝ (gluedField G G' T t) (P t + x t) + gluedField E E' T t (P t + x t) -
        (d₀ (t + T) + d₁ (t - T)) • ContinuousLinearMap.id ℝ H) →
      (∀ f v : ℝ →ᵇ H, IsWeakPath i (gluedField A₀ A₁ T) B f v → ‖v‖ ≤ c * ‖f‖) ∧
      ∀ f : ℝ →ᵇ H, ∃ v : ℝ →ᵇ H, IsWeakPath i (gluedField A₀ A₁ T) B f v := by
    intro x B hx hB
    have he : 2 * C * Real.exp (-δ * (T - L - 1)) =
        2 * C * Real.exp (δ * (L + 1)) * Real.exp (-δ * T) := by
      rw [mul_assoc _ (Real.exp _), ← Real.exp_add]
      ring_nf
    have hfar : ∀ (t : ℝ) {y : H},
        ‖P t + x t - y‖ ≤ 2 * C * Real.exp (-δ * (T - L - 1)) + ‖x t‖ →
        2 * k * ‖P t + x t - y‖ ≤ ε := fun t {y} hw => by
      have h3 : ‖P t + x t - y‖ ≤ 2 * (ε / (4 * k + 4)) := by
        linarith [(hx t).trans (min_le_right _ _)]
      have h4 : ε / (4 * k + 4) * (4 * k + 4) = ε := div_mul_cancel₀ _ (by positivity)
      linarith [mul_le_mul_of_nonneg_left h3 hk, div_pos hε (by positivity : 0 < 4 * k + 4)]
    refine hborder T (by linarith) B (fun t ht => ?_) fun t ht => ?_
    · rw [hB, hl t ht, hB₀, sub_sub_sub_cancel_right]
      exact (norm_linearTerm_sub_le hGK _ (hPx t ((hx t).trans hρ1)) (hball _)).trans
        (hfar t ((hside (x t)).1 ht))
    · rw [hB, hr t ht, hB₁, sub_sub_sub_cancel_right]
      exact (norm_linearTerm_sub_le hGK' _ (hPx t ((hx t).trans hρ1)) (hball' _)).trans
        (hfar t ((hside (x t)).2 ht))
  have hGc₂ := continuous_uncurry_gluedField (T := T) hG hG' hGc hGc' (by linarith)
  have hDc₂ : Continuous (Function.uncurry fun t => fderiv ℝ (gluedField G G' T t)) := by
    simp only [hDG]
    exact continuous_uncurry_gluedField hD hD' hDc hDc' (by linarith)
  have hEc₂ := continuous_uncurry_gluedField (T := T) hE hE' hEc hEc' (by linarith)
  -- The linear term along the spliced path is bounded by those of the pieces.
  let B : ℝ →ᵇ (H →L[ℝ] H) := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => fderiv ℝ (gluedField G G' T t) (P t) + gluedField E E' T t (P t) -
      (d₀ (t + T) + d₁ (t - T)) • ContinuousLinearMap.id ℝ H)
    (((hDc₂.comp (continuous_id.prodMk P.continuous)).add
      (hEc₂.comp (continuous_id.prodMk P.continuous))).sub
      (((hd₀.comp (continuous_add_const T)).add (hd₁.comp (continuous_sub_right T))).smul
        continuous_const))
    (‖B₀‖ + ‖B₁‖ + 2 * k * (2 * (C + 1))) fun t => by
      have hz : ‖(0 : H)‖ ≤ 1 := by simp
      have hd' : ∀ {y : H}, ‖y‖ ≤ C + 1 → 2 * k * ‖P t + 0 - y‖ ≤ 2 * k * (2 * (C + 1)) :=
        fun hy => mul_le_mul_of_nonneg_left
          ((norm_sub_le _ _).trans (by linarith [hPx (x := 0) t hz])) (by positivity)
      rcases le_total t 0 with ht | ht
      · rw [hl t (by linarith), show P t = P t + 0 by rw [add_zero]]
        have h := (norm_le_norm_add_norm_sub' _ (B₀ (t + T))).trans
          (add_le_add (B₀.norm_coe_le_norm (t + T))
            ((congrArg norm (show fderiv ℝ (G (t + T)) (P t + 0) + E (t + T) (P t + 0) -
                d₀ (t + T) • ContinuousLinearMap.id ℝ H - B₀ (t + T) = _ by
              rw [hB₀, sub_sub_sub_cancel_right])).trans_le
              ((norm_linearTerm_sub_le hGK _ (hPx t hz) (hball _)).trans (hd' (hball _)))))
        exact h.trans (by linarith [norm_nonneg B₁])
      · rw [hr t (by linarith), show P t = P t + 0 by rw [add_zero]]
        have h := (norm_le_norm_add_norm_sub' _ (B₁ (t - T))).trans
          (add_le_add (B₁.norm_coe_le_norm (t - T))
            ((congrArg norm (show fderiv ℝ (G' (t - T)) (P t + 0) + E' (t - T) (P t + 0) -
                d₁ (t - T) • ContinuousLinearMap.id ℝ H - B₁ (t - T) = _ by
              rw [hB₁, sub_sub_sub_cancel_right])).trans_le
              ((norm_linearTerm_sub_le hGK' _ (hPx t hz) (hball' _)).trans (hd' (hball' _)))))
        exact h.trans (by linarith [norm_nonneg B₀])
  obtain ⟨hlow, hex⟩ := hnear 0 B (fun _ => by simpa using hρ0.le) fun t => by
    rw [Pi.zero_apply, add_zero]; rfl
  obtain ⟨hval, hasize, -, -⟩ := ha T hT2
  have hPw : IsWeakPath i (gluedField A₀ A₁ T) 0
      (fun t => preglue 0 g g' T t + a T t - gluedField G G' T t (P t)) P := by
    simp only [hval]
    exact isWeakPath_preglue (b := b) (T := T) hwp hwp'
      (fun t ht => gluedField_eq_left hA hA' (by linarith))
      fun t ht => gluedField_eq_right hA hA' (by linarith)
  have hGd₂ : ∀ t, Differentiable ℝ (gluedField G G' T t) := fun t => by
    unfold gluedField
    split
    · exact hGd _
    · exact hGd' _
  obtain ⟨w, hw⟩ := exists_correctedSolutions (i := i) (A := gluedField A₀ A₁ T) (ι := Unit)
    (s := univ) (G := gluedField G G' T) (Y := Fin 0 → ℝ) (gluedField E E' T)
    (fun _ => preglue 0 g g' T) (fun _ => P) (fun _ => a T)
    (fun _ t => φ₀ (t + T) + φ₁ (t - T)) (fun _ t => d₀ (t + T) + d₁ (t - T))
    (fun _ => B) (fun _ => 0) (r := C + 1) hc hk hρ1 hρsmall
    (fun _ _ => hPw)
    (fun _ _ t => ((hφ₀ _).1.comp_add_const t T).add ((hφ₁ _).1.comp_sub_const t T))
    (fun _ _ t => add_nonneg (hφ₀ _).2 (hφ₁ _).2)
    (fun _ _ t => by
      by_cases h : 1 ≤ |t|
      · simp [hval, gluedDefect_eq_zero b p p' G G' T h]
      · obtain ⟨h1, h2⟩ := abs_lt.1 (not_le.1 h)
        simp [(hz₀ (t + T) (by linarith)).1, (hz₁ (t - T) (by linarith)).1])
    (fun _ _ t => rfl) hGd₂ hGc₂ hDc₂
    (fun t x y hx hy => by
      rw [hDG]
      unfold gluedField
      split
      · exact (hGK _ x y hx hy).1
      · exact (hGK' _ x y hx hy).1)
    (fun _ _ => by linarith)
    (fun _ _ f v hv => (hlow f v hv).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hc))
    (fun _ _ f => (hex f).imp fun v hv => ⟨hv, rfl⟩)
    (fun _ _ => (mul_le_mul_of_nonneg_left hasize (by positivity)).trans (by linarith))
  obtain ⟨h1, -, h3, h4, -⟩ := hw () (mem_univ _)
  have hwn : ‖w ()‖ ≤ 2 * c * C₁ * Real.exp (-δ * T) := h3.trans
    ((mul_le_mul_of_nonneg_left hasize (by positivity)).trans_eq (by ring))
  let θ : ℝ → ℝ := fun t => Real.exp (-(φ₀ (t + T) + φ₁ (t - T)))
  have hθc : Continuous θ := Real.continuous_exp.comp
    (continuous_iff_continuousAt.2 fun t => (((hφ₀ _).1.comp_add_const t T).add
      ((hφ₁ _).1.comp_sub_const t T)).continuousAt).neg
  let v : ℝ →ᵇ H := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => θ t • w () t) (hθc.smul (w ()).continuous) ‖w ()‖ fun t => by
      rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2
        (neg_nonpos.2 (add_nonneg (hφ₀ _).2 (hφ₁ _).2)))).trans ((w ()).norm_coe_le_norm t)
  exact ⟨P, w (), v, fun _ => rfl, fun _ => rfl, h1, hwn,
    fun u hu hu' => h4 u hu hu' rfl, hnear⟩

end FarTopology.InstantonClosed

end
