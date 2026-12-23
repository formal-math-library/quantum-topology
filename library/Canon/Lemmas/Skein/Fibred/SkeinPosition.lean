/-
A skein triple in standard position over a square of a fibre chart.
-/
import Canon.Lemmas.Skein.Fibred.BallPosition
import Canon.Lemmas.Skein.Fibred.StandardGerm
import Canon.Lemmas.Skein.Fibred.StrandPoint
import Canon.Lemmas.Skein.Fibred.StripTwist
import Canon.Lemmas.Skein.SameSideManifold
import Canon.Lemmas.Skein.SmoothingTransfer

/-!
# A skein triple in standard position

The three framed links of a skein triple of a fibred manifold are moved, by one ambient isotopy,
so that over a square of a fibre chart they are the standard crossing and its two standard
smoothings, seen in the chart: the coordinate ball of the triple is carried onto the chart
(`Skein.Fibred.exists_diffeomorph_family_ball_position`), the two smoothings are swept out by
bands which away from the ball are the bands of the crossing (`Skein.exists_bands_of_smoothing`,
which needs the same side of the band up on both strands,
`Skein.mul_mul_mul_neg_of_crossing_of_eq`).

## Main results

* `Skein.Fibred.isCrossingGerm_of_position`, `Skein.Fibred.isSmoothingGerm_of_position`: the
  bands of a crossing and of a smoothing, carried onto a fibre chart, are a standard crossing and
  a standard smoothing.
* `Skein.Fibred.exists_isCrossingGerm_of_isSkeinTriple`: a skein triple in standard position.
-/

open scoped Manifold ContDiff Topology

open Set Filter

noncomputable section

namespace Skein.Fibred

open KauffmanSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

omit [IsManifold I ∞ M] [TopologicalSpace M] [ChartedSpace H M] in
/-- Near a parameter of its core whose point is a point of a strand of the standard crossing
strictly inside the standard ball, a band which contains a band of the crossing as a lengthwise
piece is this band of the crossing, run through at constant speed. -/
theorem eventually_eq_comp_strip {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hper : ∀ i s t, b i (s + 1, t) = b i (s, t)) {φ : EuclideanSpace ℝ (Fin 3) → M}
    {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {i₁ : Fin n} {t₁ c₁ e₁ : ℝ} (hc₁ : c₁ ≠ 0)
    (he₁ : |e₁| = 1)
    (hstrip : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * x, e₁ * s) = φ (σ (x, s)))
    {s t : ℝ} {k : ℤ} (hk : t₁ + c₁ * t = s + k) {ρ : ℝ} (ht : |t| < ρ) (hρ : ρ ≤ 3) :
    ∀ᶠ r in 𝓝 ((s, 0) : ℝ × ℝ), |(k - t₁) / c₁ + c₁⁻¹ * r.1| < ρ ∧ |e₁ * r.2| < 1 ∧
      b i₁ r = φ (σ ((k - t₁) / c₁ + c₁⁻¹ * r.1, e₁ * r.2)) := by
  have hcont : Continuous fun r : ℝ × ℝ => ((k - t₁) / c₁ + c₁⁻¹ * r.1, e₁ * r.2) := by
    fun_prop
  have hopen : IsOpen {v : ℝ × ℝ | |v.1| < ρ ∧ |v.2| < 1} := by
    have h1 : IsOpen {v : ℝ × ℝ | |v.1| < ρ} := isOpen_lt (by fun_prop) continuous_const
    have h2 : IsOpen {v : ℝ × ℝ | |v.2| < 1} := isOpen_lt (by fun_prop) continuous_const
    exact h1.inter h2
  have hval : (k - t₁) / c₁ + c₁⁻¹ * s = t := by
    field_simp
    linarith
  have hmem : ((k - t₁) / c₁ + c₁⁻¹ * s, e₁ * 0) ∈ {v : ℝ × ℝ | |v.1| < ρ ∧ |v.2| < 1} := by
    rw [hval, mul_zero]
    exact ⟨ht, by simp⟩
  filter_upwards [hcont.continuousAt.preimage_mem_nhds (hopen.mem_nhds hmem)] with r hr
  have h1 : |(k - t₁) / c₁ + c₁⁻¹ * r.1| < ρ := hr.1
  have h2 : |e₁ * r.2| < 1 := hr.2
  refine ⟨h1, h2, ?_⟩
  have h3 := hstrip ((k - t₁) / c₁ + c₁⁻¹ * r.1)
    ⟨by linarith [(abs_lt.1 h1).1], by linarith [(abs_lt.1 h1).2]⟩ (e₁ * r.2)
    ⟨(abs_lt.1 h2).1.le, (abs_lt.1 h2).2.le⟩
  have h4 : t₁ + c₁ * ((k - t₁) / c₁ + c₁⁻¹ * r.1) = r.1 + k := by
    field_simp
    ring
  have h5 : e₁ * (e₁ * r.2) = r.2 := by
    have h6 : e₁ * e₁ = 1 := by
      rw [← abs_mul_abs_self, he₁]
      norm_num
    rw [← mul_assoc, h6, one_mul]
  rw [h4, h5, apply_add_int_of_periodic (hper i₁) k r.1 r.2] at h3
  exact h3

/-- A point of a band of the standard crossing with lengthwise parameter less than `14/5` in
absolute value and transverse parameter less than `1` lies in the cube of half side `14/5`. -/
theorem strip_mem_cube {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ : σ = overStrip ∨ σ = underStrip) {τ u : ℝ} (hτ : |τ| < 14 / 5) (hu : |u| < 1)
    (k : Fin 3) : |σ (τ, u) k| ≤ 14 / 5 := by
  have hh : |hill τ| ≤ 14 / 5 :=
    abs_le.2 ⟨by linarith [hill_nonneg τ], by linarith [hill_le_one τ]⟩
  have hu4 : |u / 4| ≤ 14 / 5 := by
    rw [abs_div]
    norm_num
    linarith
  rcases hσ with rfl | rfl
  · fin_cases k
    · simpa using hτ.le
    · simpa using hu4
    · simpa using hh
  · fin_cases k
    · simpa using hu4
    · simpa using hτ.le
    · simpa using hh

/-- **The crossing in standard position.**  Let the family of bands `b` meet the image of the
standard ball under `φ` in the standard crossing, and let `Ξ` be a map of `M` which carries `φ`
on the cube of half side `14/5` to the fibre chart `ψ`, such that the points of the cores of `b`
which `Ξ` carries over the open square of half side `27/10` come from the cube.  Then `Ξ ∘ b`
is a standard crossing over the square. -/
theorem isCrossingGerm_of_position {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψ : IsFibreChart o p e ψ) {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hinj : InjOn φ standardBall) {i₁ i₂ : Fin n}
    {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (hinter : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    {Ξ : M → M} (hF1 : ∀ x : EuclideanSpace ℝ (Fin 3), (∀ k, |x k| ≤ 14 / 5) → Ξ (φ x) = ψ x)
    (hF2 : ∀ i s (q : EuclideanSpace ℝ (Fin 3)), Ξ (b i (s, 0)) = ψ q → |q 0| < 27 / 10 →
      |q 1| < 27 / 10 → ∃ x : EuclideanSpace ℝ (Fin 3), (∀ k, |x k| ≤ 14 / 5) ∧
        b i (s, 0) = φ x) :
    IsCrossingGerm o p e ψ (27 / 10) fun i q => Ξ (b i q) := by
  have hcube : ∀ x : EuclideanSpace ℝ (Fin 3), (∀ k, |x k| ≤ 14 / 5) → x ∈ standardBall :=
    fun x hx k => (hx k).trans (by norm_num)
  refine ⟨hψ, fun i s q hq0 hq1 hq => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨x, hx, hbx⟩ := hF2 i s q hq hq0 hq1
    have hqx : q = x := hψ.injective (by rw [← hq, hbx, hF1 x hx])
    subst hqx
    rcases exists_strand_of_core_eq hb hinj he₁ he₂ hover hunder hinter (hcube q hx) hbx with
      ⟨t, ht, rfl, rfl, k, hk⟩ | ⟨t, ht, rfl, rfl, k, hk⟩
    · have ht' : |t| < 14 / 5 := by
        have h1 : |t| < 27 / 10 := by simpa using hq0
        linarith
      refine ⟨overStrip, (k - t₁) / c₁, c₁⁻¹, e₁, Or.inl rfl, inv_ne_zero hc₁, he₁, ?_⟩
      filter_upwards [eventually_eq_comp_strip hb.2.1 hc₁ he₁ hover hk ht' (by norm_num)]
        with r hr
      show Ξ (b _ r) = _
      rw [hr.2.2, hF1 _ (strip_mem_cube (Or.inl rfl) hr.1 hr.2.1)]
    · have ht' : |t| < 14 / 5 := by
        have h1 : |t| < 27 / 10 := by simpa using hq1
        linarith
      refine ⟨underStrip, (k - t₂) / c₂, c₂⁻¹, e₂, Or.inr rfl, inv_ne_zero hc₂, he₂, ?_⟩
      filter_upwards [eventually_eq_comp_strip hb.2.1 hc₂ he₂ hunder hk ht' (by norm_num)]
        with r hr
      show Ξ (b _ r) = _
      rw [hr.2.2, hF1 _ (strip_mem_cube (Or.inr rfl) hr.1 hr.2.1)]
  · refine ⟨i₁, t₁ + c₁ * t, ?_⟩
    have h1 := hover t ⟨by linarith [(abs_lt.1 ht).1], by linarith [(abs_lt.1 ht).2]⟩ 0
      ⟨by norm_num, by norm_num⟩
    rw [mul_zero] at h1
    show Ξ (b i₁ (t₁ + c₁ * t, 0)) = ψ (overStrip (t, 0))
    rw [h1, hF1 _ (strip_mem_cube (Or.inl rfl) (by linarith) (by simp))]
  · refine ⟨i₂, t₂ + c₂ * t, ?_⟩
    have h1 := hunder t ⟨by linarith [(abs_lt.1 ht).1], by linarith [(abs_lt.1 ht).2]⟩ 0
      ⟨by norm_num, by norm_num⟩
    rw [mul_zero] at h1
    show Ξ (b i₂ (t₂ + c₂ * t, 0)) = ψ (underStrip (t, 0))
    rw [h1, hF1 _ (strip_mem_cube (Or.inr rfl) (by linarith) (by simp))]

/-- **A smoothing in standard position.**  In the situation of
`Skein.Fibred.isCrossingGerm_of_position`, let `b'` be the bands of a smoothing of the crossing
of `b`: its cores are the cores of `b` outside the image of the ball and the arcs `C` of the
smoothing inside, and near every point of a core `b'` is `b` or, at a point of the box, a band
of the smoothing.  If also the points of the cores of `b'` which `Ξ` carries over the square
come from the cube, then `Ξ ∘ b'` is a standard smoothing of `Ξ ∘ b` over the square. -/
theorem isSmoothingGerm_of_position {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψ : IsFibreChart o p e ψ) {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hinj : InjOn φ standardBall) {i₁ i₂ : Fin n}
    {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (hinter : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    {Ξ : M → M} (hF1 : ∀ x : EuclideanSpace ℝ (Fin 3), (∀ k, |x k| ≤ 14 / 5) → Ξ (φ x) = ψ x)
    (hcross : IsCrossingGerm o p e ψ (27 / 10) fun i q => Ξ (b i q))
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : C = zeroArcs ∨ C = inftyArcs) {n' : ℕ}
    {b' : Fin n' → ℝ × ℝ → M}
    (hcore : ∀ x, (∃ i s, b' i (s, 0) = x) ↔
      ((∃ i s, b i (s, 0) = x) ∧ x ∉ φ '' standardBall) ∨ x ∈ φ '' (C ∩ standardBall))
    (hloc : ∀ i s, (∃ (i₀ : Fin n) (a w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧
        ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), b' i q = b i₀ (a + w * q.1, e * q.2)) ∨
      ∃ (d d' : Fin 4) (θ : ℝ → ℝ) (e : ℝ), (d' = d + 1 ∨ d' = d + 3) ∧ |e| = 1 ∧
        ContDiffAt ℝ ∞ θ s ∧ deriv θ s ≠ 0 ∧
        smoothingStrip (axis d) (axis d') (θ s, 0) ∈ crossBox ∧
        ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ),
          b' i q = φ (smoothingStrip (axis d) (axis d') (θ q.1, e * q.2)))
    (hF2 : ∀ i s (q : EuclideanSpace ℝ (Fin 3)), Ξ (b' i (s, 0)) = ψ q → |q 0| < 27 / 10 →
      |q 1| < 27 / 10 → ∃ x : EuclideanSpace ℝ (Fin 3), (∀ k, |x k| ≤ 14 / 5) ∧
        b' i (s, 0) = φ x) :
    IsSmoothingGerm p e ψ (27 / 10) C (fun i q => Ξ (b i q)) fun i q => Ξ (b' i q) := by
  have hcube : ∀ x : EuclideanSpace ℝ (Fin 3), (∀ k, |x k| ≤ 14 / 5) → x ∈ standardBall :=
    fun x hx k => (hx k).trans (by norm_num)
  have hC2 : ∀ q ∈ C, q 2 = 0 := by
    rcases hC with rfl | rfl <;> exact fun q hq => hq.1
  have hsign : ∀ ε : ℝ, |ε| = 1 → ε ≠ 0 := by
    rintro ε hε rfl
    simp at hε
  -- a point of a core of the smoothing over the square
  have key : ∀ i s (q : EuclideanSpace ℝ (Fin 3)), |q 0| < 27 / 10 → |q 1| < 27 / 10 →
      Ξ (b' i (s, 0)) = ψ q → q ∈ C ∧ b' i (s, 0) = φ q ∧ ∀ k, |q k| ≤ 14 / 5 := by
    intro i s q hq0 hq1 hq
    obtain ⟨x, hx, hbx⟩ := hF2 i s q hq hq0 hq1
    have hqx : q = x := hψ.injective (by rw [← hq, hbx, hF1 x hx])
    subst hqx
    refine ⟨?_, hbx, hx⟩
    rcases (hcore (φ q)).1 ⟨i, s, hbx⟩ with ⟨-, hnot⟩ | ⟨x', hx', hφ⟩
    · exact absurd ⟨q, hcube q hx, rfl⟩ hnot
    · rw [← hinj hx'.2 (hcube q hx) hφ]
      exact hx'.1
  refine ⟨fun i s q hq0 hq1 hq => (key i s q hq0 hq1 hq).1, fun q hqC hq0 hq1 => ?_,
    fun i s q hq0 hq1 hq => ?_, fun i s hs => ?_, fun i s hs => ?_⟩
  · -- the arcs are cores
    have hq : ∀ k, |q k| ≤ 14 / 5 := by
      intro k
      fin_cases k
      · exact hq0.le.trans (by norm_num)
      · exact hq1.le.trans (by norm_num)
      · show |q 2| ≤ 14 / 5
        rw [hC2 q hqC]
        norm_num
    obtain ⟨i, s, h⟩ := (hcore (φ q)).2 (Or.inr ⟨q, ⟨hqC, hcube q hq⟩, rfl⟩)
    refine ⟨i, s, ?_⟩
    show Ξ (b' i (s, 0)) = ψ q
    rw [h, hF1 q hq]
  · -- not vertical
    obtain ⟨hqC, hbq, hqc⟩ := key i s q hq0 hq1 hq
    rcases hloc i s with ⟨i₀, a, w, ε, hw, hε, hev⟩ | ⟨d, d', θ, ε, hdd, hε, hθ, hθ', hbox, hev⟩
    · have hpt : b i₀ (a + w * s, 0) = φ q := by
        have h1 := hev.self_of_nhds
        simp only [mul_zero] at h1
        rw [← h1, hbq]
      obtain ⟨σ, a', w', ε', hσ, hw', hε', hev'⟩ := hcross.strip i₀ (a + w * s) q hq0 hq1 (by
        show Ξ (b i₀ (a + w * s, 0)) = ψ q
        rw [hpt, hF1 q hqc])
      have htend : Tendsto (fun r : ℝ × ℝ => (a + w * r.1, ε * r.2)) (𝓝 (s, 0))
          (𝓝 (a + w * s, 0)) := by
        have hcont : ContinuousAt (fun r : ℝ × ℝ => (a + w * r.1, ε * r.2)) (s, 0) := by
          fun_prop
        have h2 := hcont.tendsto
        simpa using h2
      have hcomp : ∀ᶠ r in 𝓝 ((s, 0) : ℝ × ℝ), Ξ (b' i r) =
          ψ (σ ((fun r : ℝ => a' + w' * a + w' * w * r) r.1, ε' * ε * r.2)) := by
        filter_upwards [hev, htend.eventually hev'] with r h1 h2
        have e1 : a' + w' * (a + w * r.1) = a' + w' * a + w' * w * r.1 := by ring
        have e2 : ε' * (ε * r.2) = ε' * ε * r.2 := by ring
        have h3 : Ξ (b i₀ (a + w * r.1, ε * r.2)) =
            ψ (σ (a' + w' * (a + w * r.1), ε' * (ε * r.2))) := h2
        rw [h1, h3, e1, e2]
      have hσd : DifferentiableAt ℝ σ ((fun r : ℝ => a' + w' * a + w' * w * r) s, 0) := by
        rcases hσ with rfl | rfl
        · exact (contDiff_overStrip.differentiable (by simp)) _
        · exact (contDiff_underStrip.differentiable (by simp)) _
      have hθd : DifferentiableAt ℝ (fun r : ℝ => a' + w' * a + w' * w * r) s := by fun_prop
      have htw := hψ.twistDet_eq_of_eventually_eq (g := fun i q => Ξ (b' i q)) (i := i)
        (σ := σ) (θ := fun r : ℝ => a' + w' * a + w' * w * r) (ε := ε' * ε) hσd hθd hcomp
      have hd : deriv (fun r : ℝ => a' + w' * a + w' * w * r) s = w' * w := by
        have h4 : HasDerivAt (fun r : ℝ => a' + w' * a + w' * w * r) (w' * w) s := by
          simpa using ((hasDerivAt_id s).const_mul (w' * w)).const_add (a' + w' * a)
        exact h4.deriv
      rw [htw, hd]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero hw' hw)
        (mul_ne_zero (hsign ε' hε') (hsign ε hε))) ?_
      rcases hσ with rfl | rfl
      · rw [planeDet_fderiv_overStrip]
        norm_num
      · rw [planeDet_fderiv_underStrip]
        norm_num
    · have hpt : smoothingStrip (axis d) (axis d') (θ s, 0) = q := by
        have h1 := hev.self_of_nhds
        simp only [mul_zero] at h1
        exact hinj (crossBox_subset_standardBall hbox) (hcube q hqc) (by rw [← h1, hbq])
      have hcont : ContinuousAt
          (fun r : ℝ × ℝ => smoothingStrip (axis d) (axis d') (θ r.1, ε * r.2)) (s, 0) := by
        have h1 : ContinuousAt (fun r : ℝ × ℝ => (θ r.1, ε * r.2)) (s, 0) :=
          (ContinuousAt.comp (f := Prod.fst) (x := ((s, 0) : ℝ × ℝ)) hθ.continuousAt
            continuousAt_fst).prodMk (by fun_prop)
        exact ((contDiff_smoothingStrip _ _).continuous.continuousAt).comp h1
      have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 3) | |x 0| < 14 / 5 ∧ |x 1| < 14 / 5} := by
        have h1 : IsOpen {x : EuclideanSpace ℝ (Fin 3) | |x 0| < 14 / 5} :=
          isOpen_lt (by fun_prop) continuous_const
        have h2 : IsOpen {x : EuclideanSpace ℝ (Fin 3) | |x 1| < 14 / 5} :=
          isOpen_lt (by fun_prop) continuous_const
        exact h1.inter h2
      have hmem : smoothingStrip (axis d) (axis d') (θ s, ε * 0) ∈
          {x : EuclideanSpace ℝ (Fin 3) | |x 0| < 14 / 5 ∧ |x 1| < 14 / 5} := by
        rw [mul_zero, hpt]
        exact ⟨by linarith, by linarith⟩
      have hcomp : ∀ᶠ r in 𝓝 ((s, 0) : ℝ × ℝ), Ξ (b' i r) =
          ψ (smoothingStrip (axis d) (axis d') (θ r.1, ε * r.2)) := by
        filter_upwards [hev, hcont.preimage_mem_nhds (hopen.mem_nhds hmem)] with r h1 h2
        rw [h1]
        refine hF1 _ fun k => ?_
        fin_cases k
        · exact h2.1.le
        · exact h2.2.le
        · show |smoothingStrip (axis d) (axis d') (θ r.1, ε * r.2) 2| ≤ 14 / 5
          rw [smoothingStrip_apply_two]
          norm_num
      have htw := hψ.twistDet_eq_of_eventually_eq (g := fun i q => Ξ (b' i q)) (i := i)
        (σ := smoothingStrip (axis d) (axis d')) (θ := θ) (ε := ε)
        ((contDiff_smoothingStrip _ _).differentiable (by simp) _)
        (hθ.differentiableAt (by simp)) hcomp
      rw [htw]
      exact mul_ne_zero (mul_ne_zero hθ' (hsign ε hε))
        (planeDet_fderiv_smoothingStrip_ne_zero hdd _)
  · -- away from the square the new germ is the old germ
    rcases hloc i s with ⟨i₀, a, w, ε, hw, hε, hev⟩ | ⟨d, d', θ, ε, hdd, hε, hθ, hθ', hbox, hev⟩
    · refine ⟨i₀, a, w, ε, hw, hε, ?_⟩
      filter_upwards [hev] with r hr
      show Ξ (b' i r) = Ξ (b i₀ (a + w * r.1, ε * r.2))
      rw [hr]
    · exfalso
      apply hs
      have h1 := hev.self_of_nhds
      simp only [mul_zero] at h1
      have hxc : ∀ k, |smoothingStrip (axis d) (axis d') (θ s, 0) k| ≤ 14 / 5 :=
        fun k => (hbox k).trans (by norm_num)
      show p (Ξ (b' i (s, 0))) ∈ _
      rw [h1, hF1 _ hxc, hψ.proj]
      exact ⟨_, ⟨by simpa using hbox 0, by simpa using hbox 1⟩, rfl⟩
  · -- away from the square the old cores are new cores
    suffices h : ∃ i' s', b' i' (s', 0) = b i (s, 0) by
      obtain ⟨i', s', h⟩ := h
      exact ⟨i', s', congrArg Ξ h⟩
    refine (hcore _).2 ?_
    by_cases hball : b i (s, 0) ∈ φ '' standardBall
    · obtain ⟨x, hx, hφx⟩ := hball
      right
      have hnbox : x ∉ crossBox := by
        intro hbox
        apply hs
        have hxc : ∀ k, |x k| ≤ 14 / 5 := fun k => (hbox k).trans (by norm_num)
        show p (Ξ (b i (s, 0))) ∈ _
        rw [← hφx, hF1 x hxc, hψ.proj]
        exact ⟨_, ⟨by simpa using hbox 0, by simpa using hbox 1⟩, rfl⟩
      have hxA : x ∈ crossArcs := by
        rcases exists_strand_of_core_eq hb hinj he₁ he₂ hover hunder hinter hx hφx.symm with
          ⟨t, -, rfl, -⟩ | ⟨t, -, rfl, -⟩
        · exact Or.inl ⟨by simp, by simp⟩
        · exact Or.inr ⟨by simp, by simp⟩
      exact ⟨x, ⟨(mem_arcs_iff_mem_crossArcs_of_notMem_crossBox hC hnbox).2 hxA, hx⟩, hφx⟩
    · exact Or.inl ⟨⟨i, s, rfl⟩, hball⟩

/-- A point of a strand of the standard crossing lies in the plane `z = 0` or has all
coordinates at most `1` in absolute value. -/
theorem strip_flat_or_small {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ : σ = overStrip ∨ σ = underStrip) (t : ℝ) :
    σ (t, 0) 2 = 0 ∨ ∀ k, |σ (t, 0) k| ≤ 1 := by
  have hh : |hill t| ≤ 1 := abs_le.2 ⟨by linarith [hill_nonneg t], by linarith [hill_le_one t]⟩
  by_cases h1 : 1 ≤ |t|
  · left
    rcases hσ with rfl | rfl
    · simp [hill_of_one_le h1]
    · simp [hill_of_one_le h1]
  · right
    rw [not_le] at h1
    intro k
    rcases hσ with rfl | rfl
    · fin_cases k
      · simpa using h1.le
      · simp
      · simpa using hh
    · fin_cases k
      · simp
      · simpa using h1.le
      · simpa using hh

/-- **A skein triple in standard position.**  The three links of a skein triple are
swept out by families of bands which one smooth family of diffeomorphisms of `M`, starting at
the identity, carries to a standard crossing and its two standard smoothings over the open
square of half side `27/10` of a fibre chart. -/
theorem exists_isCrossingGerm_of_isSkeinTriple [T2Space M] [T2Space F]
    {o : Manifold.Orientation I M} {p : M → F} (hp : IsFibred o p)
    {Lp L0 Li : FramedLink I M} (h : IsSkeinTriple o Lp L0 Li) :
    ∃ (Ξ : ℝ → M ≃ₘ⟮I, I⟯ M) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
      (ψ : EuclideanSpace ℝ (Fin 3) → M) (np n0 ni : ℕ) (bp : Fin np → ℝ × ℝ → M)
      (b0 : Fin n0 → ℝ × ℝ → M) (bi : Fin ni → ℝ × ℝ → M),
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × M => Ξ z.1 z.2) ∧ (∀ x, Ξ 0 x = x) ∧
      IsBandFamily I bp ∧ (Lp : Set M) = bandSet bp ∧
      IsBandFamily I b0 ∧ (L0 : Set M) = bandSet b0 ∧
      IsBandFamily I bi ∧ (Li : Set M) = bandSet bi ∧
      IsCrossingGerm o p e ψ (27 / 10) (fun i q => Ξ 1 (bp i q)) ∧
      IsSmoothingGerm p e ψ (27 / 10) zeroArcs (fun i q => Ξ 1 (bp i q))
        (fun i q => Ξ 1 (b0 i q)) ∧
      IsSmoothingGerm p e ψ (27 / 10) inftyArcs (fun i q => Ξ 1 (bp i q))
        (fun i q => Ξ 1 (bi i q)) := by
  obtain ⟨φ, hφ, ⟨n, b, hb, hLp, ⟨i₁, t₁, c₁, e₁, hc₁, he₁, hover⟩,
    ⟨i₂, t₂, c₂, e₂, hc₂, he₂, hunder⟩⟩, hP, h0, hi, hout0, houti⟩ := h
  obtain ⟨hφsm, hφpres, hφinj⟩ := hφ
  have hbij : ∀ x, Function.Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ x) := by
    intro x
    obtain ⟨B, hB, -⟩ := hφpres x
    have hfun : ⇑(mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ x) = ⇑B :=
      funext fun v => (hB v).symm
    rw [hfun]
    exact B.bijective
  have hfin : FiniteDimensional ℝ E := by
    obtain ⟨B, -, -⟩ := hφpres 0
    have B' : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] E := B
    exact B'.finiteDimensional
  have hint : ∀ x, I.IsInteriorPoint (φ x) := fun x =>
    (hφsm.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv (hbij x).2
      BoundarylessManifold.isInteriorPoint
  have hinter : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) := by
    rw [← hLp]
    exact hP
  -- the same side is up
  obtain ⟨m0, d0, hd0, hL0⟩ := L0.exists_bands
  obtain ⟨mi, di, hdi, hLi⟩ := Li.exists_bands
  have hL0' : (L0 : Set M) = bandSet d0 := hL0
  have hLi' : (Li : Set M) = bandSet di := hLi
  have hside : i₁ = i₂ → c₁ * e₁ * (c₂ * e₂) < 0 := by
    rintro rfl
    exact mul_mul_mul_neg_of_crossing_of_eq hb hφsm hφinj hc₁ hc₂ he₁ he₂ hover hunder
      hinter hd0 hdi (by rw [← hL0']; exact h0) (by rw [← hLi']; exact hi)
      (by rw [← hLp, ← hL0']; exact hout0) (by rw [← hLp, ← hLi']; exact houti)
  -- the bands of the two smoothings
  obtain ⟨n0, b0, hb0, hset0, hcore0, hloc0⟩ := exists_bands_of_smoothing hb hφsm hφinj
    (fun x _ => (hbij x).1) (fun x _ => hint x) hc₁ hc₂ he₁ he₂ hover hunder hinter hside
    (T := zeroSmoothing) (C := zeroArcs) (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨ni, bi, hbi, hseti, hcorei, hloci⟩ := exists_bands_of_smoothing hb hφsm hφinj
    (fun x _ => (hbij x).1) (fun x _ => hint x) hc₁ hc₂ he₁ he₂ hover hunder hinter hside
    (T := inftySmoothing) (C := inftyArcs) (Or.inr ⟨rfl, rfl⟩)
  have hL0b : (L0 : Set M) = bandSet b0 := by
    rw [hset0, ← hLp, hout0, ← h0]
    exact (Set.sdiff_union_inter _ _).symm
  have hLib : (Li : Set M) = bandSet bi := by
    rw [hseti, ← hLp, houti, ← hi]
    exact (Set.sdiff_union_inter _ _).symm
  -- the position of the ball
  have hline : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun s : ℝ => ((s, 0) : ℝ × ℝ) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  obtain ⟨Ξ, e, ψ, hΞ, hΞ0, hψ, hF1, hF2⟩ := exists_diffeomorph_family_ball_position hp
    ⟨hφsm, hφpres, hφinj⟩ (ι := Fin n ⊕ (Fin n0 ⊕ Fin ni))
    (c := Sum.elim (fun i s => b i (s, 0))
      (Sum.elim (fun i s => b0 i (s, 0)) fun i s => bi i (s, 0)))
    (by
      rintro (i | i | i)
      · exact (hb.1 i).comp hline
      · exact (hb0.1 i).comp hline
      · exact (hbi.1 i).comp hline)
    (by
      rintro (i | i | i) s
      · exact hb.2.1 i s 0
      · exact hb0.2.1 i s 0
      · exact hbi.2.1 i s 0)
    (by
      rintro (i | i | i) s
      · exact hb.2.2.2.2 i s 0 (by simp)
      · exact hb0.2.2.2.2 i s 0 (by simp)
      · exact hbi.2.2.2.2 i s 0 (by simp))
    (by
      rintro (i | i | i) s x hx hcx
      · rcases exists_strand_of_core_eq hb hφinj he₁ he₂ hover hunder hinter hx hcx with
          ⟨t, -, rfl, -⟩ | ⟨t, -, rfl, -⟩
        · exact strip_flat_or_small (Or.inl rfl) t
        · exact strip_flat_or_small (Or.inr rfl) t
      · rcases (hcore0 (φ x)).1 ⟨i, s, hcx⟩ with ⟨-, hnot⟩ | ⟨x', hx', hφx⟩
        · exact absurd ⟨x, hx, rfl⟩ hnot
        · left
          rw [← hφinj hx'.2 hx hφx]
          exact hx'.1.1
      · rcases (hcorei (φ x)).1 ⟨i, s, hcx⟩ with ⟨-, hnot⟩ | ⟨x', hx', hφx⟩
        · exact absurd ⟨x, hx, rfl⟩ hnot
        · left
          rw [← hφinj hx'.2 hx hφx]
          exact hx'.1.1)
  have hcross : IsCrossingGerm o p e ψ (27 / 10) fun i q => Ξ 1 (b i q) :=
    isCrossingGerm_of_position hψ hb hφinj hc₁ hc₂ he₁ he₂ hover hunder hinter (Ξ := Ξ 1) hF1
      fun i s q => hF2 (Sum.inl i) s q
  refine ⟨Ξ, e, ψ, n, n0, ni, b, b0, bi, hΞ, hΞ0, hb, hLp, hb0, hL0b, hbi, hLib, hcross, ?_, ?_⟩
  · exact isSmoothingGerm_of_position hψ hb hφinj he₁ he₂ hover hunder hinter (Ξ := Ξ 1) hF1
      hcross (Or.inl rfl) hcore0 hloc0 fun i s q => hF2 (Sum.inr (Sum.inl i)) s q
  · exact isSmoothingGerm_of_position hψ hb hφinj he₁ he₂ hover hunder hinter (Ξ := Ξ 1) hF1
      hcross (Or.inr rfl) hcorei hloci fun i s q => hF2 (Sum.inr (Sum.inr i)) s q

end Skein.Fibred
