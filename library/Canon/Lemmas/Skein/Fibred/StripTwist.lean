/-
The twist function of a band germ which is a strip read in a fibre chart.
-/
import Canon.Lemmas.Skein.Fibred.StandardGerm
import Canon.Lemmas.Skein.Fibred.ChartFacts
import Canon.Lemmas.Skein.Fibred.HalfTwistLocal
import Canon.Lemmas.Skein.Fibred.SmoothingCores
import Canon.Lemmas.Skein.StripSmooth

/-!
# The twist function of a strip read in a fibre chart

Where a band germ is, in a fibre chart, a map of the plane into space with the lengthwise
parameter changed and the transverse one rescaled, its twist function is the determinant of the
horizontal parts of the two partial derivatives of that map, up to the derivative of the change
of parameter and the scale.  For the bands of the standard pictures of the skein module these
determinants do not vanish.

## Main results

* `Skein.Fibred.IsFibreChart.twistDet_eq_of_eventually_eq`: the twist function of a germ given in
  a fibre chart.
* `Skein.Fibred.planeDet_fderiv_overStrip`, `Skein.Fibred.planeDet_fderiv_underStrip`,
  `Skein.Fibred.planeDet_fderiv_smoothingStrip_ne_zero`,
  `Skein.Fibred.planeDet_fderiv_tiltedBand_ne_zero`: the horizontal determinants of the standard
  bands.
* `Skein.Fibred.IsCrossingGerm.twistDet_ne_zero`, `Skein.Fibred.IsLoopGerm.twistDet_ne_zero`: a
  standard crossing and a standard loop are not vertical.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram KauffmanSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-- **The twist function of a germ given in a fibre chart.**  If near the parameter `s`
of its `i`-th core the germ `g` is, in the fibre chart `ψ`, the map `σ` with the lengthwise
parameter changed by `θ` and the transverse one multiplied by `ε`, then the twist function of
`g` at `s` is `θ' ε` times the determinant of the horizontal parts of the two partial
derivatives of `σ`. -/
theorem IsFibreChart.twistDet_eq_of_eventually_eq {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (h : IsFibreChart o p e ψ) {n : ℕ} {g : Fin n → ℝ × ℝ → M} {i : Fin n} {s : ℝ}
    {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {θ : ℝ → ℝ} {ε : ℝ}
    (hσ : DifferentiableAt ℝ σ (θ s, 0)) (hθ : DifferentiableAt ℝ θ s)
    (hev : ∀ᶠ r in 𝓝 ((s, 0) : ℝ × ℝ), g i r = ψ (σ (θ r.1, ε * r.2))) :
    twistDet p e g i s = deriv θ s * ε *
      planeDet (Reidemeister.shadowL (fderiv ℝ σ (θ s, 0) (1, 0)))
        (Reidemeister.shadowL (fderiv ℝ σ (θ s, 0) (0, 1))) := by
  have hc1 : ContinuousAt (fun s' : ℝ => ((s', 0) : ℝ × ℝ)) s := by fun_prop
  have hc2 : ContinuousAt (fun t : ℝ => ((s, t) : ℝ × ℝ)) 0 := by fun_prop
  have h1 : (fun s' => e (p (g i (s', 0)))) =ᶠ[𝓝 s]
      fun s' => Reidemeister.shadowL (σ (θ s', 0)) := by
    filter_upwards [hc1.eventually hev] with s' hs'
    rw [hs', h.chart_proj]
    simp
  have h2 : (fun t => e (p (g i (s, t)))) =ᶠ[𝓝 0]
      fun t => Reidemeister.shadowL (σ (θ s, ε * t)) := by
    filter_upwards [hc2.eventually hev] with t ht
    rw [ht, h.chart_proj]
  have hd1 : HasDerivAt (fun s' => Reidemeister.shadowL (σ (θ s', 0)))
      (Reidemeister.shadowL (fderiv ℝ σ (θ s, 0) (deriv θ s, 0))) s := by
    have hin : HasDerivAt (fun s' : ℝ => ((θ s', 0) : ℝ × ℝ)) (deriv θ s, 0) s :=
      hθ.hasDerivAt.prodMk (hasDerivAt_const s (0 : ℝ))
    have := (hσ.hasFDerivAt.comp_hasDerivAt s hin)
    exact Reidemeister.shadowL.hasFDerivAt.comp_hasDerivAt s this
  have hd2 : HasDerivAt (fun t => Reidemeister.shadowL (σ (θ s, ε * t)))
      (Reidemeister.shadowL (fderiv ℝ σ (θ s, 0) (0, ε))) 0 := by
    have hin : HasDerivAt (fun t : ℝ => ((θ s, ε * t) : ℝ × ℝ)) (0, ε) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_mul ε)
      simpa using (hasDerivAt_const (0 : ℝ) (θ s)).prodMk this
    have hσ' : HasFDerivAt σ (fderiv ℝ σ (θ s, 0)) ((θ s, ε * 0) : ℝ × ℝ) := by
      simpa using hσ.hasFDerivAt
    have := (hσ'.comp_hasDerivAt (0 : ℝ) hin)
    exact Reidemeister.shadowL.hasFDerivAt.comp_hasDerivAt 0 this
  have e1 : ((deriv θ s, 0) : ℝ × ℝ) = deriv θ s • ((1, 0) : ℝ × ℝ) := by simp
  have e2 : ((0, ε) : ℝ × ℝ) = ε • ((0, 1) : ℝ × ℝ) := by simp
  rw [twistDet, h1.deriv_eq, h2.deriv_eq, hd1.deriv, hd2.deriv, e1, e2]
  simp only [map_smul, planeDet, PiLp.smul_apply, smul_eq_mul]
  ring

/-! ### The horizontal determinants of the standard bands -/

/-- The determinant of the horizontal parts of the two partial derivatives of a map of the plane
into space, from the derivatives of its first two coordinates along the two lines through the
point. -/
theorem planeDet_shadowL_fderiv_eq {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {x : ℝ × ℝ}
    (hσ : DifferentiableAt ℝ σ x) {a₀ a₁ b₀ b₁ : ℝ}
    (h₀₀ : HasDerivAt (fun u => σ (u, x.2) 0) a₀ x.1)
    (h₀₁ : HasDerivAt (fun u => σ (u, x.2) 1) a₁ x.1)
    (h₁₀ : HasDerivAt (fun u => σ (x.1, u) 0) b₀ x.2)
    (h₁₁ : HasDerivAt (fun u => σ (x.1, u) 1) b₁ x.2) :
    planeDet (Reidemeister.shadowL (fderiv ℝ σ x (1, 0)))
      (Reidemeister.shadowL (fderiv ℝ σ x (0, 1))) = a₀ * b₁ - a₁ * b₀ := by
  have hl1 : HasDerivAt (fun u : ℝ => ((u, x.2) : ℝ × ℝ)) (1, 0) x.1 :=
    (hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2)
  have hl2 : HasDerivAt (fun u : ℝ => ((x.1, u) : ℝ × ℝ)) (0, 1) x.2 :=
    (hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2)
  have hA : HasDerivAt (fun u => σ (u, x.2)) (fderiv ℝ σ x (1, 0)) x.1 :=
    HasFDerivAt.comp_hasDerivAt (l := σ) x.1 (by simpa using hσ.hasFDerivAt) hl1
  have hB : HasDerivAt (fun u => σ (x.1, u)) (fderiv ℝ σ x (0, 1)) x.2 :=
    HasFDerivAt.comp_hasDerivAt (l := σ) x.2 (by simpa using hσ.hasFDerivAt) hl2
  have hk : ∀ k : Fin 3, ∀ {c : ℝ → EuclideanSpace ℝ (Fin 3)} {c' : EuclideanSpace ℝ (Fin 3)}
      {t : ℝ}, HasDerivAt c c' t → HasDerivAt (fun u => c u k) (c' k) t := fun k c c' t hc =>
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hc
  have e₀₀ := (hk 0 hA).unique h₀₀
  have e₀₁ := (hk 1 hA).unique h₀₁
  have e₁₀ := (hk 0 hB).unique h₁₀
  have e₁₁ := (hk 1 hB).unique h₁₁
  simp only [planeDet, Reidemeister.shadowL_apply_zero, Reidemeister.shadowL_apply_one]
  rw [e₀₀, e₀₁, e₁₀, e₁₁]

/-- The upper band of the standard crossing is a differentiable map. -/
private theorem differentiable_overStrip : Differentiable ℝ overStrip :=
  contDiff_overStrip.differentiable (by simp)

/-- The lower band of the standard crossing is a differentiable map. -/
private theorem differentiable_underStrip : Differentiable ℝ underStrip :=
  contDiff_underStrip.differentiable (by simp)

/-- The upper band of the standard crossing is nowhere vertical. -/
theorem planeDet_fderiv_overStrip (t : ℝ) :
    planeDet (Reidemeister.shadowL (fderiv ℝ overStrip (t, 0) (1, 0)))
      (Reidemeister.shadowL (fderiv ℝ overStrip (t, 0) (0, 1))) = 1 / 4 := by
  rw [planeDet_shadowL_fderiv_eq (differentiable_overStrip _) (a₀ := 1) (a₁ := 0) (b₀ := 0)
    (b₁ := 1 / 4)]
  · norm_num
  · simpa [overStrip] using hasDerivAt_id' t
  · simpa [overStrip] using hasDerivAt_const t (0 : ℝ)
  · simpa [overStrip] using hasDerivAt_const (0 : ℝ) t
  · simpa [overStrip] using (hasDerivAt_id' (0 : ℝ)).div_const 4

/-- The lower band of the standard crossing is nowhere vertical. -/
theorem planeDet_fderiv_underStrip (t : ℝ) :
    planeDet (Reidemeister.shadowL (fderiv ℝ underStrip (t, 0) (1, 0)))
      (Reidemeister.shadowL (fderiv ℝ underStrip (t, 0) (0, 1))) = -(1 / 4) := by
  rw [planeDet_shadowL_fderiv_eq (differentiable_underStrip _) (a₀ := 0) (a₁ := 1)
    (b₀ := 1 / 4) (b₁ := 0)]
  · norm_num
  · simpa [underStrip] using hasDerivAt_const t (0 : ℝ)
  · simpa [underStrip] using hasDerivAt_id' t
  · simpa [underStrip] using (hasDerivAt_id' (0 : ℝ)).div_const 4
  · simpa [underStrip] using hasDerivAt_const (0 : ℝ) t

/-- The bands of the standard smoothings are nowhere vertical. -/
theorem planeDet_fderiv_smoothingStrip_ne_zero {d d' : Fin 4} (hdd : d' = d + 1 ∨ d' = d + 3)
    (t : ℝ) :
    planeDet (Reidemeister.shadowL (fderiv ℝ (smoothingStrip (axis d) (axis d')) (t, 0) (1, 0)))
      (Reidemeister.shadowL (fderiv ℝ (smoothingStrip (axis d) (axis d')) (t, 0) (0, 1))) ≠
        0 := by
  set σ := smoothingStrip (axis d) (axis d') with hσ
  have hσd : DifferentiableAt ℝ σ (t, 0) :=
    (KauffmanSphere.contDiff_smoothingStrip _ _).differentiable (by simp) _
  have hinj : Function.Injective (fderiv ℝ σ (t, 0)) :=
    KauffmanSphere.injective_fderiv_smoothingStrip hdd (T := t) (t := 0) (by simp)
  -- the derivative is horizontal
  have h2 : ∀ v : ℝ × ℝ, fderiv ℝ σ (t, 0) v 2 = 0 := by
    intro v
    have ha : HasFDerivAt (fun q => σ q 2)
        ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp
          (fderiv ℝ σ (t, 0))) (t, 0) :=
      (EuclideanSpace.proj (2 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp (t, 0) hσd.hasFDerivAt
    have hb : HasFDerivAt (fun q => σ q 2) (0 : ℝ × ℝ →L[ℝ] ℝ) (t, 0) := by
      simp only [hσ, KauffmanSphere.smoothingStrip_apply_two]
      exact hasFDerivAt_const 0 _
    have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) (ha.unique hb)
    simpa using this
  -- a vector whose image has no horizontal part vanishes
  have hz : ∀ v : ℝ × ℝ, Reidemeister.shadowL (fderiv ℝ σ (t, 0) v) = 0 → v = 0 := by
    intro v hv
    refine hinj ((Reidemeister.eq_of_shadowL_eq_of_heightL_eq (by rw [hv, map_zero])
      (by simp [h2 v])).trans (map_zero _).symm)
  intro hdet
  set u := Reidemeister.shadowL (fderiv ℝ σ (t, 0) (1, 0)) with hu
  set w := Reidemeister.shadowL (fderiv ℝ σ (t, 0) (0, 1)) with hw
  have hdet' : u 0 * w 1 - u 1 * w 0 = 0 := hdet
  have hcomb : ∀ α β : ℝ, Reidemeister.shadowL (fderiv ℝ σ (t, 0) (α, β)) = α • u + β • w := by
    intro α β
    have : ((α, β) : ℝ × ℝ) = α • ((1, 0) : ℝ × ℝ) + β • ((0, 1) : ℝ × ℝ) := by simp
    rw [this, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  have k1 : ((w 1, -u 1) : ℝ × ℝ) = 0 := by
    refine hz _ ?_
    rw [hcomb]
    ext k
    fin_cases k
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
      linarith
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
      ring
  have k2 : ((w 0, -u 0) : ℝ × ℝ) = 0 := by
    refine hz _ ?_
    rw [hcomb]
    ext k
    fin_cases k
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
      ring
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
      linarith
  have hu0 : u = 0 := by
    ext k
    fin_cases k
    · simpa using (neg_eq_zero.mp (congrArg Prod.snd k2))
    · simpa using (neg_eq_zero.mp (congrArg Prod.snd k1))
  have := hz (1, 0) hu0
  exact one_ne_zero (congrArg Prod.fst this)

/-- The standard flat annulus is nowhere vertical. -/
theorem planeDet_fderiv_tiltedBand_ne_zero (s : ℝ) :
    planeDet (Reidemeister.shadowL (fderiv ℝ (tiltedBand 0) (s, 0) (1, 0)))
      (Reidemeister.shadowL (fderiv ℝ (tiltedBand 0) (s, 0) (0, 1))) ≠ 0 := by
  have hd : DifferentiableAt ℝ (tiltedBand 0) (s, 0) :=
    (contDiff_tiltedBand_apply 0).differentiable (by simp) _
  have hc : HasDerivAt (fun u : ℝ => Real.cos (2 * Real.pi * u))
      (-Real.sin (2 * Real.pi * s) * (2 * Real.pi)) s := by
    simpa using ((hasDerivAt_id' s).const_mul (2 * Real.pi)).cos
  have hs : HasDerivAt (fun u : ℝ => Real.sin (2 * Real.pi * u))
      (Real.cos (2 * Real.pi * s) * (2 * Real.pi)) s := by
    simpa using ((hasDerivAt_id' s).const_mul (2 * Real.pi)).sin
  have ht : HasDerivAt (fun u : ℝ => 3 / 2 + u / 2) (1 / 2) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).div_const 2).const_add (3 / 2)
  rw [planeDet_shadowL_fderiv_eq hd
    (a₀ := 3 / 2 * (-Real.sin (2 * Real.pi * s) * (2 * Real.pi)))
    (a₁ := 3 / 2 * (Real.cos (2 * Real.pi * s) * (2 * Real.pi)))
    (b₀ := 1 / 2 * Real.cos (2 * Real.pi * s)) (b₁ := 1 / 2 * Real.sin (2 * Real.pi * s))]
  · have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    have h2 : 3 / 2 * (-Real.sin (2 * Real.pi * s) * (2 * Real.pi)) *
        (1 / 2 * Real.sin (2 * Real.pi * s)) -
        3 / 2 * (Real.cos (2 * Real.pi * s) * (2 * Real.pi)) *
          (1 / 2 * Real.cos (2 * Real.pi * s)) = -(3 / 2 * Real.pi) := by
      linear_combination (-(3 / 2) * Real.pi) * h1
    rw [h2]
    exact neg_ne_zero.mpr (by positivity)
  · simpa [tiltedBand] using hc.const_mul (3 / 2)
  · simpa [tiltedBand] using hs.const_mul (3 / 2)
  · simpa [tiltedBand] using ht.mul_const (Real.cos (2 * Real.pi * s))
  · simpa [tiltedBand] using ht.mul_const (Real.sin (2 * Real.pi * s))

/-! ### The standard germs are not vertical -/

/-- A standard crossing is not vertical over its square. -/
theorem IsCrossingGerm.twistDet_ne_zero {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    {ρ : ℝ} {n : ℕ} {g : Fin n → ℝ × ℝ → M} (h : IsCrossingGerm o p e ψ ρ g) {i : Fin n}
    {s : ℝ} {q : EuclideanSpace ℝ (Fin 3)} (h0 : |q 0| < ρ) (h1 : |q 1| < ρ)
    (hq : g i (s, 0) = ψ q) : twistDet p e g i s ≠ 0 := by
  obtain ⟨σ, a, w, ε, hσ, hw, hε, hev⟩ := h.strip i s q h0 h1 hq
  have hε0 : ε ≠ 0 := fun h' => by
    rw [h', abs_zero] at hε
    exact zero_ne_one hε
  have hθ : HasDerivAt (fun r : ℝ => a + w * r) w s := by
    simpa using ((hasDerivAt_id' s).const_mul w).const_add a
  have hσd : DifferentiableAt ℝ σ (a + w * s, 0) := by
    rcases hσ with rfl | rfl
    · exact differentiable_overStrip _
    · exact differentiable_underStrip _
  rw [h.chart.twistDet_eq_of_eventually_eq (θ := fun r => a + w * r) hσd
    hθ.differentiableAt hev, hθ.deriv]
  rcases hσ with rfl | rfl
  · rw [planeDet_fderiv_overStrip]
    exact mul_ne_zero (mul_ne_zero hw hε0) (by norm_num)
  · rw [planeDet_fderiv_underStrip]
    exact mul_ne_zero (mul_ne_zero hw hε0) (by norm_num)

/-- A standard loop is nowhere vertical. -/
theorem IsLoopGerm.twistDet_ne_zero {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    {ρ : ℝ} {n : ℕ} {g : Fin n → ℝ × ℝ → M} {a : ℝ × ℝ → M} (h : IsLoopGerm o p e ψ ρ g a)
    (s : ℝ) : twistDet p e (Fin.append g fun _ : Fin 1 => a) (Fin.last n) s ≠ 0 := by
  have hlast : (Fin.append g fun _ : Fin 1 => a) (Fin.last n) = a := by
    have : Fin.last n = Fin.natAdd n (0 : Fin 1) := by
      ext
      simp
    rw [this, Fin.append_right]
  have hev : ∀ᶠ r in 𝓝 ((s, 0) : ℝ × ℝ), (Fin.append g fun _ : Fin 1 => a) (Fin.last n) r =
      ψ (tiltedBand 0 (id r.1, 1 * r.2)) := by
    filter_upwards [h.loop s] with r hr
    rw [hlast, hr, one_mul]
    rfl
  have hd : DifferentiableAt ℝ (tiltedBand 0) (id s, 0) :=
    (contDiff_tiltedBand_apply 0).differentiable (by simp) _
  rw [h.chart.twistDet_eq_of_eventually_eq (θ := id) hd differentiableAt_id hev]
  simp only [deriv_id, one_mul, id]
  exact planeDet_fderiv_tiltedBand_ne_zero s

end Skein.Fibred
