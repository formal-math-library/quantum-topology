/-
Strips of lines that have moved in the neck of a handle, and the strips of a slide at rest.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EndChart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlidingStrip
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillPlanes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripScales

/-!
# Slides at rest

A slide moves a line in the neck of one handle. While its clock stands still, its strips do not
move. They consist of pages and of lines, and each line is given by one function between the page
and the axis of the handle, up to a multiple of the period.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.FollowLines`: strips of lines that do not move.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.FollowsNeck.followsLine`: lines in the neck.
* `SeibergWitten.HeegaardPlug.AlignedField.FollowsLine.congr`: the period of the lines.
* `SeibergWitten.HeegaardPlug.AlignedField.IsSlide.exists_followLines`: **the strips of a slide at
  rest follow lines.**
-/

open Complex Filter HeegaardFloer Manifold Metric Set SeibergWitten.VortexSurface Topology
open scoped ComplexConjugate ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}

/-- At the times in `J` the strips `F₁ i` do not move. They consist of the pages over the points
`P k (x k)`, of strips that follow the lines `ξ k` between the pages and the axes, and of other
strips on the axes, up to the places `y₁`. -/
structure AlignedField.FollowLines (N : AlignedField F A H P ν ε δ μ B)
    (e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y) (τ : Fin g ≃ Fin g) (u : Fin g → ℂ)
    (x y₁ : Fin g ⊕ Fin g → ℝ) (ξ f : Fin g ⊕ Fin g → ℝ → ℝ) (F₁ : Fin g → ℂ → ℝ × M)
    (E : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]) (m c' : Fin g → ℂ → ℝ) (A₁ A₁' Q : Fin g → ℂ → ℂ →L[ℝ] ℂ)
    (J : Set ℝ) : Prop where
  contDiff (k : Fin g ⊕ Fin g) : ContDiff ℝ ∞ (ξ k)
  pos (k : Fin g ⊕ Fin g) (t : ℝ) : 0 < f k t
  exists_eq_add (k : Fin g ⊕ Fin g) : ∃ n : ℤ, ξ k 0 = x k + n * w
  eventually_eq_zero (k : Fin g ⊕ Fin g) : ∀ᶠ t in 𝓝[<] N.delay k, ξ k t = 0
  add_eq (i : Fin g) (z : ℂ) (s : ℝ) (hz : z.re ∈ Ioo (y₁ (.inr (τ i)) - 8 * μ)
      (1 - y₁ (.inl i) + 8 * μ)) (ht : (1 - 2 * ε) * z.im ∈ J) (hs : (1 - 2 * ε) * (z.im + s) ∈ J) :
    F₁ i (z + s * I) = ((1 - 2 * ε) * (z.im + s), (F₁ i z).2) ∧ E i (z + s * I) = E i z ∧
      m i (z + s * I) = m i z ∧ c' i (z + s * I) = c' i z ∧ A₁ i (z + s * I) = A₁ i z ∧
      A₁' i (z + s * I) = A₁' i z ∧ Q i (z + s * I) = Q i z
  page (i : Fin g) (z : ℂ) (hz : z.re ∈ Icc 0 1) (ht : (1 - 2 * ε) * z.im ∈ J) :
    F₁ i z = F.pageMap (ε + (1 - 2 * ε : ℝ) * z, P (.inl i) (x (.inl i)))
  frame (i : Fin g) (z : ℂ) (hz : z.re ∈ Ioo 0 1) (ht : (1 - 2 * ε) * z.im ∈ J) (b : ℂ) :
    let k := Sum.inr (τ i)
    tangentVector e (F₁ i z) (E i z b) = mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (fun y => F.pageMap (ε + (1 - 2 * ε : ℝ) * z, P k y)) (x k) (collarFrame (ν k) (x k) b)
  line (i : Fin g) (k : Fin g ⊕ Fin g) (hk : k = .inl i ∨ k = .inr (τ i)) (z : ℂ)
    (hz : (edgeCoord (zeroSign k) z).re ∈ Ioo (N.axisPlace 0 k) 0)
    (ht : (1 - 2 * ε) * z.im ∈ J) :
    N.FollowsLine e k (k.elim (fun _ => u i) fun _ => 1) (ξ k) (f k) (F₁ i) (E i) (m i) (c' i) z

namespace AlignedField

variable {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y} {k : Fin g ⊕ Fin g} {u : ℂ}
  {x f l ξ f' : ℝ → ℝ} {F₁ : ℂ → ℝ × M} {E : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {m c' : ℂ → ℝ}
  {A₁ A₁' Q : ℂ → ℂ →L[ℝ] ℂ} {z : ℂ}

/-- In the neck of a handle both descriptions of a strip agree. -/
theorem FollowsNeck.followsLine (h : N.FollowsNeck e k u x f l F₁ E m c' A₁ A₁' Q z) (hμ : 0 < μ)
    (hδ : 0 < δ) (hB : H.radius d < B) (hz : N.neckTime k z ∈ Ioo 0 d)
    (hf : DifferentiableAt ℝ f (N.neckTime k z))
    (hξ : ξ (-(1 - 2 * ε) * (edgeCoord (zeroSign k) z).re) = x (N.neckTime k z))
    (hf' : f' =ᶠ[𝓝 (-(1 - 2 * ε) * (edgeCoord (zeroSign k) z).re)]
      fun t => f ((N.delay k - t) / μ)) :
    N.FollowsLine e k u ξ f' F₁ E m c' z := by
  set c₁ := 1 - 2 * ε
  set p := edgeCoord (zeroSign k) z
  obtain ⟨t, ht⟩ : ∃ t, t = -c₁ * p.re := ⟨_, rfl⟩
  have h0 : (N.delay k - t) / μ = N.neckTime k z := by
    rw [ht, neckTime]
    congr 1
    ring
  have h1 : N.delay k - μ * N.neckTime k z = t := by
    rw [← h0, mul_div_cancel₀ _ hμ.ne', sub_sub_cancel]
  have hft : f' t = f (N.neckTime k z) := by
    rw [← h0, ht]
    exact hf'.self_of_nhds
  have hturn := turn_eventuallyEq (N := N) (j := k) (p := (ξ t, t)) hμ (by
    rw [← h1]
    nlinarith [hz.2])
  have hrate : stripRate (N.turn k) (ξ t, t) = 0 := by
    rw [stripRate, hturn.fderiv_eq]
    simp [turnRate]
  have hξt : (ξ t : ℂ) = x (N.neckTime k z) := by rw [ht, hξ]
  obtain ⟨h2, h3⟩ := N.mfderiv_neck hμ hδ hB k (x (N.neckTime k z)) hz
  refine ⟨?_, ?_, ?_, fun b => ?_⟩
  · change F₁ z = (c₁ * z.im, N.line k ((ξ (-c₁ * p.re) : ℂ), -c₁ * p.re))
    rw [← ht, h.eq, h2, h1, hξt]
  · have h4 : HasDerivAt f' (-(deriv f (N.neckTime k z) / μ)) t := by
      have h4 : HasDerivAt (fun t => f ((N.delay k - t) / μ))
          (deriv f (N.neckTime k z) * -(1 / μ)) t :=
        HasDerivAt.comp t (h₂ := f) (h0 ▸ hf.hasDerivAt)
          ((((hasDerivAt_id t).const_sub (N.delay k)).div_const μ).congr_deriv (by ring))
      rw [← ht] at hf'
      exact (h4.congr_of_eventuallyEq hf').congr_deriv (by ring)
    have h5 : HasFDerivAt (fun z : ℂ => f' (-c₁ * z.re)) _ p :=
      HasDerivAt.comp_hasFDerivAt p (h₂ := f') (ht ▸ h4)
        ((reCLM.hasFDerivAt (x := p)).const_mul (-c₁))
    have h6 : d + 1 - N.neckTime k z = (t - N.delay k) / μ + d + 1 := by
      rw [← h0]
      ring
    rw [h.mass]
    simp only [edgeMass, edgeTime, guideField]
    rw [← ht, hrate, h5.fderiv, ← h6, Real.smoothTransition.one_of_one_le (by linarith [hz.2]),
      hft, logDeriv_apply]
    simp
    ring
  · rw [h.shear, edgeShear, edgeTime, ← ht, hrate]
    simp
  · have h4 : N.turn k (ξ t, t) = (μ ^ 2 : ℝ) * I := by
      rw [ofReal_pow]
      exact hturn.self_of_nhds
    have h5 : √((μ ^ 2 : ℝ) * I : ℂ).im = μ := by
      rw [im_ofReal_mul, I_im, mul_one, Real.sqrt_sq hμ.le]
    have h6 := h3 ((u * b).re / f (N.neckTime k z) + (u * b).im * I)
    have h7 : ((u * b).re / f (N.neckTime k z) + (u * b).im * I : ℂ) =
        ⟨(u * b).re / f (N.neckTime k z), (u * b).im⟩ := by
      rw [mk_eq_add_mul_I]
      push_cast
      rfl
    have h8 : (μ : ℂ) ≠ 0 := ofReal_ne_zero.2 hμ.ne'
    change tangentVector e (F₁ z) (E z b) = ((0, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line k)
      ((ξ (-c₁ * p.re) : ℂ), -c₁ * p.re) (turnFrame (N.turn k (ξ (-c₁ * p.re), -c₁ * p.re))
        ((u * b).re / f' (-c₁ * p.re) + (u * b).im * I), (0 : ℝ))) : ℝ × EuclideanSpace ℝ (Fin 3))
    rw [h.frame b, ← ht, h4, turnFrame_apply, h5, hft, h7]
    rw [h7] at h6
    refine congrArg (Prod.mk (0 : ℝ)) (Eq.trans ?_ (h6.trans ?_))
    · refine congrArg (fun v : ℂ => (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck k)
        ((x (N.neckTime k z) : ℂ), N.neckTime k z) (v, (0 : ℝ)) : EuclideanSpace ℝ (Fin 3))) ?_
      push_cast
      rw [div_div, mul_comm (f _ : ℂ)]
    · rw [h1, hξt]
      refine congrArg (fun v : ℂ => (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line k)
        ((x (N.neckTime k z) : ℂ), t) (v, (0 : ℝ)) : EuclideanSpace ℝ (Fin 3))) ?_
      push_cast
      field_simp

/-- The lines have the period `w`. -/
theorem line_add_period (N : AlignedField F A H P ν ε δ μ B) (hδ : 0 < δ) (k : Fin g ⊕ Fin g)
    (x : ℝ) {t : ℝ} (ht : t ∈ Ioo (-δ) (N.delay k)) (n : ℤ) :
    N.line k ((x + n * w : ℝ), t) = N.line k ((x : ℂ), t) ∧ ∀ q : ℂ × ℝ,
      (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line k) (((x + n * w : ℝ) : ℂ), t) q :
        EuclideanSpace ℝ (Fin 3)) = mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line k) ((x : ℂ), t) q := by
  let τ : ℂ × ℝ := (((n * w : ℝ) : ℂ), 0)
  have h1 : (((x + n * w : ℝ) : ℂ), t) = ((x : ℂ), t) + τ := by simp [τ]
  have h2 := N.isLineStrip k
  have h3 (p : ℂ × ℝ) (hp : p ∈ lineDomain δ μ (-δ) (N.delay k)) :
      p + τ ∈ lineDomain δ μ (-δ) (N.delay k) := by
    simpa [lineDomain, τ] using hp
  have h4 : ((x : ℂ), t) ∈ lineDomain δ μ (-δ) (N.delay k) := ⟨ht, by simpa using by positivity⟩
  have h5 (p : ℂ × ℝ) (hp : p ∈ lineDomain δ μ (-δ) (N.delay k)) :
      N.line k (p + τ) = N.line k p :=
    ((h2.eq_iff p (p + τ) hp (h3 p hp)).2 ⟨n, by simp [τ, Prod.ext_iff]⟩).symm
  refine ⟨h1 ▸ h5 _ h4, fun q => ?_⟩
  have h6 := (h2.contMDiffAt _ (h3 _ h4)).mdifferentiableAt (by simp)
  have h7 := h6.hasMFDerivAt.comp ((x : ℂ), t)
    (((hasFDerivAt_id ((x : ℂ), t)).add_const τ).hasMFDerivAt)
  have h8 : N.line k ∘ (· + τ) =ᶠ[𝓝 ((x : ℂ), t)] N.line k :=
    eventually_of_mem (h2.isOpen.mem_nhds h4) h5
  rw [h1]
  exact congrArg (fun L : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L q)
    (h7.mfderiv.symm.trans h8.mfderiv_eq)

/-- The lines of a strip are given up to multiples of the period. -/
theorem FollowsLine.congr (h : N.FollowsLine e k u ξ f F₁ E m c' z) (hδ : 0 < δ)
    (hν : ∀ z t, ν k (z + w, t) = ν k (z, t)) {e' : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {ξ' : ℝ → ℝ} {F₂ : ℂ → ℝ × M} {E₂ : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {m₂ c₂ : ℂ → ℝ} {t : ℝ}
    (ht : -(1 - 2 * ε) * (edgeCoord (zeroSign k) z).re = t) (ht' : t ∈ Ioo (-δ) (N.delay k)) {n : ℤ}
    (hξ : ξ' t = ξ t + n * w) (hf : f' =ᶠ[𝓝 t] f)
    (h' : F₂ z = F₁ z ∧ m₂ z = m z ∧ c₂ z = c' z ∧ E₂ z = E z)
    (he : ∀ i, e' i (F₁ z).2 = e i (F₁ z).2) : N.FollowsLine e' k u ξ' f' F₂ E₂ m₂ c₂ z := by
  obtain ⟨hF, hm, hc, hE⟩ := h'
  set c₁ := 1 - 2 * ε
  set p := edgeCoord (zeroSign k) z
  have h1 (z : ℂ) (t : ℝ) : N.turn k (z + (n * w : ℝ), t) = N.turn k (z, t) := by
    have h1 : Function.Periodic (fun z => ν k (z, t / μ)) (w : ℂ) := fun z => hν z _
    have h2 := h1.int_mul n z
    simp only [turn, stripTurn]
    push_cast
    rw [h2]
  have h2 : stripRate (N.turn k) (ξ' t, t) = stripRate (N.turn k) (ξ t, t) := by
    rw [hξ, ofReal_add, stripRate, stripRate, h1, fderiv_add_period h1]
  obtain ⟨h3, h4⟩ := N.line_add_period hδ k (ξ t) ht' n
  rw [← hξ] at h3 h4
  refine ⟨?_, ?_, ?_, fun b => ?_⟩
  · change F₂ z = (c₁ * z.im, N.line k ((ξ' (-c₁ * p.re) : ℂ), -c₁ * p.re))
    rw [hF, h.eq, ht, h3]
  · have h5 : (fun z : ℂ => f' (-c₁ * z.re)) =ᶠ[𝓝 p] fun z => f (-c₁ * z.re) := by
      rw [← ht] at hf
      exact hf.comp_tendsto ((by fun_prop : Continuous fun z : ℂ => -c₁ * z.re).tendsto p)
    rw [hm, h.mass]
    simp only [edgeMass, edgeTime, guideField]
    rw [h5.fderiv_eq, ht, h2, hf.self_of_nhds]
  · rw [hc, h.shear]
    simp only [edgeShear, edgeTime]
    rw [ht, h2]
  · have h5 : tangentVector e' (F₁ z) (E z b) = tangentVector e (F₁ z) (E z b) := by
      simp only [tangentVector, he]
      rfl
    change tangentVector e' (F₂ z) (E₂ z b) = ((0, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line k)
      ((ξ' (-c₁ * p.re) : ℂ), -c₁ * p.re) (turnFrame (N.turn k (ξ' (-c₁ * p.re), -c₁ * p.re))
        ((u * b).re / f' (-c₁ * p.re) + (u * b).im * I), (0 : ℝ))) : ℝ × EuclideanSpace ℝ (Fin 3))
    rw [hF, hE, h5, h.frame b, ht, h4, hf.self_of_nhds, hξ, ofReal_add, h1]

/-- The line of a slide, from the page to the axis. -/
private theorem IsStillAt.exists_line {E : Slide} {Kf : ℝ → ExactField o} {G : ExactField o}
    {y : SymmetricProductSpace S g} {x : Fin g ⊕ Fin g → ℝ} {s₁ : ℝ}
    (hs : N.IsStillAt k E Kf y x G s₁) (hE : E.IsFlat w d) (hB : H.radius d ≤ B) (s : ℝ) :
    ∃ (ξ f : ℝ → ℝ) (n₀ n₁ : ℤ), ContDiff ℝ ∞ ξ ∧ (∀ t, 0 < f t) ∧
      (∀ t < d, ξ t = E.curve (s, t) + n₀ * w ∧
        f =ᶠ[𝓝 t] fun t => E.density s (E.curve (s, t)) t) ∧
      (∀ t ∈ Ioo 0 1, ξ t = 0 ∧ f =ᶠ[𝓝 t] fun _ => 1) ∧
      ∀ t > d - 1, ξ t = x k + n₁ * w ∧ f =ᶠ[𝓝 t] fun _ => 1 := by
  have hd : 2 < d := by linarith [hE.one_le, hE.lt, hE.le_sub]
  have h1 : ContDiff ℝ ∞ fun t => E.curve (s, t) := hE.contDiff_curve.comp (contDiff_prodMk_right s)
  have hconst {a b : ℝ} (h : Ioo a b ⊆ Ioo 0 1 ∪ Ioo (d - 1) d) {t t' : ℝ} (ht : t ∈ Ioo a b)
      (ht' : t' ∈ Ioo a b) : E.curve (s, t) = E.curve (s, t') :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (h1.differentiable (by simp)).differentiableOn
      (fun t ht => (hs.slope_eq_zero hE hB (h ht) s).1) ht ht'
  obtain ⟨-, m₀, hm₀⟩ := hs.slope_eq_zero hE hB (t := 1 / 2) (.inl ⟨by norm_num, by norm_num⟩) s
  obtain ⟨-, m₁, hm₁⟩ := hs.slope_eq_zero hE hB (t := d - 1 / 2) (.inr ⟨by linarith, by linarith⟩) s
  rw [if_pos (by norm_num), zero_add] at hm₀
  rw [if_neg (by linarith)] at hm₁
  have h2 {t : ℝ} (ht : t ∈ Ioo 0 1) : E.curve (s, t) = m₀ * w :=
    (hconst subset_union_left ht ⟨by norm_num, by norm_num⟩).trans hm₀
  have h3 {t : ℝ} (ht : t ∈ Ioo (d - 1) d) : E.curve (s, t) = x k + m₁ * w :=
    (hconst subset_union_right ht ⟨by linarith, by linarith⟩).trans hm₁
  obtain ⟨f, -, hf⟩ := hE.exists_rate
  let ξ (t : ℝ) : ℝ := if t < d - 1 / 2 then E.curve (s, t) - m₀ * w else x k + (m₁ - m₀) * w
  let ρ (t : ℝ) : ℝ := if t < d - 1 / 2 then E.density s (E.curve (s, t)) t else 1
  have h4 {t : ℝ} (ht : t < d) : ξ t = E.curve (s, t) - m₀ * w := by
    by_cases h : t < d - 1 / 2
    · exact if_pos h
    · rw [h3 ⟨by linarith, ht⟩]
      exact (if_neg h).trans (by ring)
  have h5 {t : ℝ} (ht : d - 1 < t) : ξ t = x k + (m₁ - m₀) * w := by
    by_cases h : t < d - 1 / 2
    · refine (if_pos h).trans ?_
      rw [h3 ⟨ht, by linarith⟩]
      ring
    · exact if_neg h
  have h6 {t : ℝ} (ht : t < d) : ρ t = E.density s (E.curve (s, t)) t := by
    by_cases h : t < d - 1 / 2
    · exact if_pos h
    · exact (if_neg h).trans
        (hs.density_eq_one hE hB (.inr ⟨by linarith, ht⟩) s _).symm
  have h7 {t : ℝ} (ht : d - 1 < t) : ρ t = 1 := by
    by_cases h : t < d - 1 / 2
    · exact (if_pos h).trans (hs.density_eq_one hE hB (.inr ⟨ht, by linarith⟩) s _)
    · exact if_neg h
  refine ⟨ξ, ρ, -m₀, m₁ - m₀, contDiff_iff_contDiffAt.2 fun t => ?_, fun t => ?_, fun t ht =>
    ⟨(h4 ht).trans (by push_cast; ring), ?_⟩, fun t ht => ?_, fun t ht =>
      ⟨(h5 ht).trans (by push_cast; ring), ?_⟩⟩
  · rcases lt_or_ge t d with ht | ht
    · exact (h1.sub contDiff_const).contDiffAt.congr_of_eventuallyEq
        ((gt_mem_nhds ht).mono fun t ht => h4 ht)
    · exact contDiffAt_const.congr_of_eventuallyEq
        ((lt_mem_nhds (by linarith : d - 1 < t)).mono fun t ht => h5 ht)
  · rcases lt_or_ge t d with ht | ht
    · exact h6 ht ▸ (hf s t).1
    · exact h7 (by linarith) ▸ one_pos
  · exact (gt_mem_nhds ht).mono fun t ht => h6 ht
  · refine ⟨by rw [h4 (by linarith [ht.2]), h2 ht, sub_self], ?_⟩
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with t ht
    rw [h6 (by linarith [ht.2]), hs.density_eq_one hE hB (.inl ht)]
  · exact (lt_mem_nhds ht).mono fun t ht => h7 ht

/-- **The strips of a slide where its clock stands still**. -/
theorem IsSlide.exists_followLines {E : Slide} {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    {Kf : ℝ → ExactField o} {G : ExactField o} {v : M → Fin 3 → ℝ} {y : SymmetricProductSpace S g}
    {x : Fin g ⊕ Fin g → ℝ} {s₁ a₀ b₁ K κ α : ℝ} {τ : Fin g ≃ Fin g} {u : Fin g → ℂ}
    {F₁ F₂ : Fin g → ℂ → ℝ × M} {E₁ E₂ : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {R : Fin g → Set ℝ}
    {m c' m₂ c₂ : Fin g → ℂ → ℝ} {A₁ A₁' Q A₂ A₂' Q₂ : Fin g → ℂ → ℂ →L[ℝ] ℂ}
    {y₀ y₁ : Fin g ⊕ Fin g → ℝ} (h : N.IsSlide k E Θ Kf) (hs : N.IsStillAt k E Kf y x G s₁)
    (hμ : 0 < μ) (hδ : 0 < δ) (hε : ε ∈ Ioc 0 (1 / 4)) (hB : H.radius d < B)
    (hν : ∀ k z t, ν k (z + w, t) = ν k (z, t))
    (hS : ∀ i, N.IsStillStrip v y x a₀ b₁ i (τ i) K κ α (u i) (F₁ i) (E₁ i) (R i) (m i) (c' i)
      (A₁ i) (A₁' i) (Q i) (y₀ (.inr (τ i))) (y₁ (.inr (τ i))) (y₁ (.inl i)) (y₀ (.inl i)))
    {c : ℝ → ℝ} (hoff : ∀ i (z : ℂ),
      z.re ∈ Ioo (y₁ (.inr (τ i)) - 8 * μ) (1 - y₁ (.inl i) + 8 * μ) →
      (k = .inl i ∨ k = .inr (τ i) → N.neckTime k z ∉ Icc (3 / 4) (d - 3 / 4)) →
        (F₂ i z = F₁ i z ∧ m₂ i z = m i z ∧ c₂ i z = c' i z ∧ E₂ i z = E₁ i z ∧
          A₂ i z = A₁ i z ∧ A₂' i z = A₁' i z ∧ Q₂ i z = Q i z) ∧
        ∀ j, (Kf 0).frame j (F₁ i z).2 = N.frame j (F₁ i z).2)
    (hrest : ∀ i z, k = .inl i ∨ k = .inr (τ i) → N.neckTime k z ∈ Icc (3 / 4) (d - 3 / 4) →
      let s := (F₁ i z).1
      deriv c s = 0 → deriv (deriv c) s = 0 → N.FollowsNeck (Kf 0).frame k
        (k.elim (fun _ => u i) fun _ => 1) (fun t => E.curve (c s, t))
        (fun t => E.density (c s) (E.curve (c s, t)) t)
        (fun t => √(((E.slope (c s) t + E.shear (E.curve (c s, t), t)) /
          E.width (E.curve (c s, t), t)) ^ 2 + 1)) (F₂ i) (E₂ i) (m₂ i) (c₂ i) (A₂ i) (A₂' i)
        (Q₂ i) z)
    (s : ℝ) : ∃ ξ f, N.FollowLines (Kf 0).frame τ u x y₁ ξ f F₂ E₂ m₂ c₂ A₂ A₂' Q₂
      {t | c t = s ∧ deriv c t = 0 ∧ deriv (deriv c) t = 0} := by
  have hE := h.isFlat
  have hE1 := hE.one_le
  have hE2 := hE.lt
  have hE3 := hE.le_sub
  have hd : 2 < d := by linarith
  have hc₁ : 0 < 1 - 2 * ε := by linarith [hε.2]
  obtain ⟨ξ₀, f₀, n₀, n₁, hξ₀, hf₀, hneck, hend, hpage⟩ := hs.exists_line hE hB.le s
  let T (j : Fin g ⊕ Fin g) (t : ℝ) : ℝ := (N.delay j - t) / μ
  have hT (j : Fin g ⊕ Fin g) : ContDiff ℝ ∞ (T j) := by
    simp only [T]
    fun_prop
  have hTz (j : Fin g ⊕ Fin g) (z : ℂ) :
      T j (-(1 - 2 * ε) * (edgeCoord (zeroSign j) z).re) = N.neckTime j z := by
    simp only [T, neckTime]
    congr 1
    ring
  have hT0 (j : Fin g ⊕ Fin g) : d - 1 < T j 0 := by
    simp only [T]
    rw [sub_zero, lt_div_iff₀ hμ]
    nlinarith [N.lt_delay j]
  have hTd (j : Fin g ⊕ Fin g) : ∀ᶠ t in 𝓝[<] N.delay j, T j t ∈ Ioo 0 1 := by
    filter_upwards [Ioo_mem_nhdsLT (sub_lt_self (N.delay j) hμ)] with t ht
    exact ⟨div_pos (by linarith [ht.2]) hμ, (div_lt_one hμ).2 (by linarith [ht.1])⟩
  let ξ (j : Fin g ⊕ Fin g) (t : ℝ) : ℝ := if j = k then ξ₀ (T j t) else neckCurve d (x j) (T j t)
  let f (j : Fin g ⊕ Fin g) (t : ℝ) : ℝ := if j = k then f₀ (T j t) else neckDensity d (x j) (T j t)
  have hpage' (i : Fin g) {z : ℂ} (hz : z.re ∈ Icc 0 1) := hoff i z
    ⟨by linarith [hz.1, (hS i).left.le, (hS i).left.nonpos],
      by linarith [hz.2, (hS i).right.le, (hS i).right.nonpos]⟩ fun hk h1 => by
        have h2 : 0 ≤ (edgeCoord (zeroSign k) z).re := by
          rcases hk with rfl | rfl
          · norm_num [edgeCoord, zeroSign]
            linarith [hz.2]
          · norm_num [edgeCoord, zeroSign, hz.1]
        refine (h1.2.trans_lt ?_).false
        rw [neckTime, lt_div_iff₀ hμ]
        nlinarith [N.lt_delay k, mul_nonneg hc₁.le h2]
  refine ⟨ξ, f, ⟨fun j => ?_, fun j t => ?_, fun j => ?_, fun j => ?_, fun i z t hz ht ht' => ?_,
    fun i z hz ht => ?_, fun i z hz ht b => ?_, fun i j hj z hz ht => ?_⟩⟩
  · by_cases hj : j = k
    · simp only [ξ, if_pos hj]
      exact hξ₀.comp (hT j)
    · simp only [ξ, if_neg hj]
      exact (contDiff_neckCurve d (x j)).comp (hT j)
  · by_cases hj : j = k
    · simp only [f, if_pos hj]
      exact hf₀ _
    · simp only [f, if_neg hj]
      exact neckDensity_pos _ _ _
  · by_cases hj : j = k
    · subst hj
      exact ⟨n₁, by simp only [ξ, if_true]; exact (hpage _ (hT0 j)).1⟩
    · refine ⟨0, ?_⟩
      simp only [ξ, if_neg hj]
      rw [(neckCurve_eventuallyEq hd (.inr (hT0 j)) _).self_of_nhds, if_neg (by linarith [hT0 j])]
      simp
  · filter_upwards [hTd j] with t ht
    by_cases hj : j = k
    · subst hj
      simp only [ξ, if_true]
      exact (hend _ ht).1
    · simp only [ξ, if_neg hj]
      rw [(neckCurve_eventuallyEq hd (.inl ht.2) _).self_of_nhds, if_pos ht.2]
  · -- nothing moves
    have h1 : N.neckTime k (z + t * I) = N.neckTime k z := by simp [neckTime, edgeCoord]
    have h2 : (z + t * I).re = z.re := by simp
    have h3 : (F₁ i z).1 = (1 - 2 * ε) * z.im := ((hS i).mem_stillLines z hz).1
    obtain ⟨h4, h5⟩ := (hS i).add_eq z t
    by_cases hk : (k = .inl i ∨ k = .inr (τ i)) ∧ N.neckTime k z ∈ Icc (3 / 4) (d - 3 / 4)
    · have h6 := hrest i z hk.1 hk.2
      have h7 := hrest i (z + t * I) hk.1 (h1 ▸ hk.2)
      have h8 : (F₁ i (z + t * I)).1 = (1 - 2 * ε) * (z.im + t) := by
        rw [h4, h3]
        ring
      simp only [h3] at h6
      simp only [h8] at h7
      replace h6 := h6 ht.2.1 ht.2.2
      replace h7 := h7 ht'.2.1 ht'.2.2
      rw [ht.1] at h6
      rw [ht'.1] at h7
      have h9 := h7.eq
      have h10 := h7.mass
      have h11 := h7.frame
      have h12 := h7.turn
      generalize N.neckTime k (z + t * I) = r at h1 h9 h10 h11 h12
      subst h1
      rw [← h6.mass] at h10
      have h13 : F₂ i (z + t * I) = ((1 - 2 * ε) * (z.im + t), (F₂ i z).2) := by
        rw [h9, h6.eq]
        simp
      refine ⟨h13, frame_eq_of_tangentVector_eq (Kf 0).isFrame (congrArg Prod.snd h13) h6.frame h11,
        h10, h7.shear.trans h6.shear.symm, ?_, ?_, ?_⟩ <;> ext1 b
      · rw [h7.lead, h6.lead]
      · rw [h12, h6.turn]
      · rw [h7.term, h6.term, h10]
    · have h6 (h : k = .inl i ∨ k = .inr (τ i)) : N.neckTime k z ∉ Icc (3 / 4) (d - 3 / 4) :=
        fun h' => hk ⟨h, h'⟩
      obtain ⟨⟨e1, e2, e3, e4, e5, e6, e7⟩, -⟩ := hoff i z hz h6
      obtain ⟨⟨j1, j2, j3, j4, j5, j6, j7⟩, -⟩ := hoff i (z + t * I) (h2 ▸ hz) (h1 ▸ h6)
      rw [e1, e2, e3, e4, e5, e6, e7, j1, j2, j3, j4, j5, j6, j7, h4, h3]
      exact ⟨Prod.ext (by ring) rfl, h5⟩
  · obtain ⟨⟨hF, -⟩, -⟩ := hpage' i hz
    exact hF.trans ((hS i).page z hz)
  · obtain ⟨⟨hF, -, -, hE, -⟩, he⟩ := hpage' i (Ioo_subset_Icc_self hz)
    have h2 : tangentVector (Kf 0).frame (F₁ i z) (E₁ i z b) =
        tangentVector N.frame (F₁ i z) (E₁ i z b) := by
      simp only [tangentVector, he]
      rfl
    have h3 := (hS i).frame (.inr (τ i)) (.inr rfl) z hz b
    simp only [Sum.elim_inr, one_mul] at h3
    change tangentVector (Kf 0).frame (F₂ i z) (E₂ i z b) = (_ : ℝ × EuclideanSpace ℝ (Fin 3))
    rw [hF, hE]
    exact h2.trans h3
  · -- the lines between the pages and the axes
    obtain ⟨t, ht0⟩ : ∃ t, -(1 - 2 * ε) * (edgeCoord (zeroSign j) z).re = t := ⟨_, rfl⟩
    have ht' : t ∈ Ioo 0 (N.delay j) := by
      have h1 := hz.1
      simp only [axisPlace, Pi.zero_apply, mul_zero, zero_sub] at h1
      rw [div_lt_iff₀ hc₁] at h1
      exact ⟨ht0 ▸ mul_pos_of_neg_of_neg (by linarith) hz.2, by linarith⟩
    have hTt : T j t = N.neckTime j z := ht0 ▸ hTz j z
    have hτ : 0 < N.neckTime j z := hTt ▸ div_pos (by linarith [ht'.2]) hμ
    have hne {j' : Fin g ⊕ Fin g} (hj' : j' = .inl i ∨ j' = .inr (τ i)) (hjj : j' ≠ j) :
        N.neckTime j' z ∉ Icc (3 / 4) (d - 3 / 4) := fun h1 => by
      have h2 : (edgeCoord (zeroSign j') z).re + (edgeCoord (zeroSign j) z).re = 1 := by
        rcases hj' with rfl | rfl <;> rcases hj with rfl | rfl <;>
          first | exact absurd rfl hjj | (norm_num [edgeCoord, zeroSign]; ring)
      refine (h1.2.trans_lt ?_).false
      rw [neckTime, lt_div_iff₀ hμ]
      nlinarith [N.lt_delay j', hz.2]
    have hU : z.re ∈ Ioo (y₁ (.inr (τ i)) - 8 * μ) (1 - y₁ (.inl i) + 8 * μ) := by
      have h1 : -N.delay j < (1 - 2 * ε) * (edgeCoord (zeroSign j) z).re := by linarith [ht'.2]
      rcases hj with rfl | rfl
      · have h2 : (edgeCoord (zeroSign (.inl i)) z).re = 1 - z.re := by
          norm_num [edgeCoord, zeroSign]
          ring
        rw [h2] at h1 hz
        have h3 := lt_of_mul_lt_mul_left ((hS i).lt_delay.2.trans h1) hc₁.le
        exact ⟨by linarith [hz.2, (hS i).left.le, (hS i).left.nonpos],
          by linarith [(hS i).right.le]⟩
      · have h2 : (edgeCoord (zeroSign (.inr (τ i))) z).re = z.re := by simp [edgeCoord, zeroSign]
        rw [h2] at h1 hz
        have h3 := lt_of_mul_lt_mul_left ((hS i).lt_delay.1.trans h1) hc₁.le
        exact ⟨by linarith [(hS i).left.le],
          by linarith [hz.2, (hS i).right.le, (hS i).right.nonpos]⟩
    by_cases hin : j = k ∧ N.neckTime k z ∈ Icc (3 / 4) (d - 3 / 4)
    · obtain ⟨rfl, hin⟩ := hin
      have h1 := hrest i z hj hin
      simp only [((hS i).mem_stillLines z hU).1] at h1
      have h2 := h1 ht.2.1 ht.2.2
      rw [ht.1] at h2
      obtain ⟨_, -, hrate⟩ := hE.exists_rate
      have h3 := h2.followsLine (f' := f j) (ξ := fun _ => E.curve (s, N.neckTime j z)) hμ hδ hB
        ⟨hτ, by linarith [hin.2]⟩ (hrate s _).2.1.differentiableAt rfl (by
          rw [ht0]
          simp only [f, if_true]
          exact ((hneck _ (by linarith [hin.2])).2.comp_tendsto
            (hTt ▸ (hT j).continuous.tendsto t)))
      refine h3.congr hδ (hν j) ht0 ⟨by linarith [ht'.1], ht'.2⟩ (n := n₀) ?_ .rfl
        ⟨rfl, rfl, rfl, rfl⟩ fun _ => rfl
      simp only [ξ, if_true]
      rw [hTt]
      exact (hneck _ (by linarith [hin.2])).1
    · obtain ⟨⟨e1, e2, e3, e4, -⟩, he⟩ := hoff i z hU fun hk h1 => by
        by_cases hjk : j = k
        · exact hin ⟨hjk, h1⟩
        · exact hne hk (Ne.symm hjk) h1
      obtain ⟨j1, j2, j3, j4⟩ := (hS i).wall j hj z hz.2.le hτ
      have h2 : N.FollowsLine N.frame j (j.elim (fun _ => u i) fun _ => 1)
          (fun t => neckCurve d (x j) ((N.delay j - t) / μ))
          (fun t => neckDensity d (x j) ((N.delay j - t) / μ)) (F₁ i) (E₁ i) (m i) (c' i) z :=
        ⟨j1, j2, j3, j4⟩
      by_cases hjk : j = k
      · subst hjk
        have h3 : T j t < 1 ∨ d - 1 < T j t := by
          by_contra! h3
          exact hin ⟨rfl, by rw [← hTt]; exact ⟨by linarith [h3.1], by linarith [h3.2]⟩⟩
        have h4 := neckCurve_eventuallyEq hd h3 (x j)
        have h5 := neckDensity_eventuallyEq hd h3 (x j)
        obtain ⟨n, h6, h7⟩ : ∃ n : ℤ, ξ₀ (T j t) = (if T j t < 1 then 0 else x j) + n * w ∧
            f₀ =ᶠ[𝓝 (T j t)] fun _ => 1 := by
          rcases h3 with h3 | h3
          · exact ⟨0, by simpa [h3] using (hend _ ⟨hTt ▸ hτ, h3⟩).1, (hend _ ⟨hTt ▸ hτ, h3⟩).2⟩
          · exact ⟨n₁, by rw [if_neg (by linarith)]; exact (hpage _ h3).1, (hpage _ h3).2⟩
        refine h2.congr hδ (hν j) ht0 ⟨by linarith [ht'.1], ht'.2⟩ (n := n) ?_ ?_
          ⟨e1, e2, e3, e4⟩ he
        · simp only [ξ, if_true]
          exact h6.trans (congrArg (· + n * w) h4.self_of_nhds.symm)
        · simp only [f, if_true]
          exact (h7.trans h5.symm).comp_tendsto ((hT j).continuous.tendsto t)
      · exact h2.congr hδ (hν j) ht0 ⟨by linarith [ht'.1], ht'.2⟩ (n := 0) (by simp [ξ, hjk, T])
          (by simp only [f, if_neg hjk, T]; exact .rfl) ⟨e1, e2, e3, e4⟩ he

end AlignedField

end SeibergWitten.HeegaardPlug
