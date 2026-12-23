/-
Functions that fall along the static field of a generator, in the necks.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandlePlanes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckFunction
import Canon.Lemmas.SeibergWitten.MovingPath.FallingSum

/-!
# The fall in the necks

In the necks of the handles, the functions of a generator fall along its static field at least like
the square of the distance from its lines, until the neck time one. We change them so that this is
true until the neck time `3 / 4`.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.exists_neck_fall`
-/

open Complex Manifold Set
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- The lines of a generator and the planes of the handles are in the middle of the strips. -/
theorem AlignedField.IsGuided.im_eq_zero_of_mem {N : AlignedField F A H P ν ε δ μ B} {K κ ℓ η : ℝ}
    {q : ℂ → SymmetricProductSpace S g} {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
    {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} (h : N.IsGuided K κ ℓ η q G ξ V) (hμ : 0 < μ)
    (hℓ : 0 < ℓ) (hd : 0 ≤ d) (hB : H.radius 1 < B) (hε : ε ∈ Ioo 0 (1 / 2))
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A) {j : Fin g ⊕ Fin g}
    {s t : ℝ} {z : ℂ} (hp : (z, t) ∈ lineDomain δ μ (-δ) (N.delay j)) (ht : 0 < t)
    (hξ : (ξ j (s, t)).im = 0)
    (hz : (s, N.line j (z, t)) ∈ N.surface q ξ ∪ N.planes (H.radius 1)) : z.im = 0 := by
  have key {z' : ℂ} (hz' : (z', t) ∈ lineDomain δ μ (-δ) (N.delay j)) (h0 : z'.im = 0)
      (hzz : N.line j (z', t) = N.line j (z, t)) : z.im = 0 := by
    obtain ⟨k, hk⟩ := ((N.isLineStrip j).eq_iff _ _ hz' hp).1 hzz
    rw [show z = z' + k * w from congrArg Prod.fst hk]
    simpa using h0
  rcases hz with hz | ⟨i, p, hp0, hp1, hpz⟩
  · rw [h.mem_surface_iff hμ hℓ hd ((H.strictMono_radius one_pos).trans hB) hε hF hp rfl
      fun h0 => absurd ht h0.not_gt] at hz
    exact key (h.curve_mem j hμ s ⟨ht.le, hp.1.2⟩).2 hξ hz
  · obtain ⟨rfl, τ, hτ, hτt, hpτ⟩ := N.exists_radius_eq hμ hd hB hp hp0 hp1 hpz.symm
    obtain ⟨x, hx⟩ := N.exists_line_eq_plane j hτ.1
      ((H.strictMono_radius.monotone hτ.2).trans_lt hB) hp0 hpτ
    rw [← hτt] at hx
    refine key (z' := x) ⟨hp.1, ?_⟩ (ofReal_im x) (hx.trans hpz)
    rw [ofReal_im, abs_zero]
    exact (abs_nonneg _).trans_lt hp.2

/-- The points of the lines have numbers near any given one. -/
private theorem exists_number {N : AlignedField F A H P ν ε δ μ B} (hw : 0 < w) {j : Fin g ⊕ Fin g}
    {z : ℂ} {t : ℝ} (hp : (z, t) ∈ lineDomain δ μ (-δ) (N.delay j)) (y : ℂ) :
    ∃ z' : ℂ, z'.im = z.im ∧ |(z' - y).re| ≤ w / 2 ∧ N.line j (z', t) = N.line j (z, t) := by
  let z' : ℂ := z + ((-round ((z - y).re / w) : ℤ) : ℂ) * w
  have h1 : z'.im = z.im := by simp [z']
  have h0 : (z', t) ∈ lineDomain δ μ (-δ) (N.delay j) := ⟨hp.1, h1.symm ▸ hp.2⟩
  refine ⟨z', h1, ?_, (((N.isLineStrip j).eq_iff _ _ hp h0).2 ⟨_, rfl⟩).symm⟩
  have h2 : (z' - y).re = ((z - y).re / w - round ((z - y).re / w)) * w := by
    simp only [z', sub_re, add_re, re_mul_ofReal, intCast_re]
    push_cast
    field_simp
    ring
  rw [h2, abs_mul, abs_of_pos hw]
  exact (mul_le_mul_of_nonneg_right (abs_sub_round _) hw.le).trans_eq (by ring)

/-- Away from the middle of the strips, functions that fall strictly along a static field off the
lines of a generator fall at a positive rate. -/
private theorem exists_le_fall [T2Space M] {N : AlignedField F A H P ν ε δ μ B} {K κ ℓ η : ℝ}
    {q : ℂ → SymmetricProductSpace S g} {G : ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
    {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} (h : N.IsGuided K κ ℓ η q (fun _ => G) ξ V)
    (hw : 0 < w) (hμ : 0 < μ) (hη : 0 < η) (hℓ : 0 < ℓ) (hd : 0 ≤ d) (hB : H.radius 1 < B)
    (hε : ε ∈ Ioo 0 (1 / 2))
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A)
    (hξ : ∀ j t, (ξ j (0, t)).im = 0) {U : Set M} (hU : IsClosed U) {u : M → ℝ} (hu : Continuous u)
    (hu0 : ∀ y ∈ U, (0, y) ∉ N.surface q ξ ∪ N.planes (H.radius 1) → 0 < u y) {k t₀ t₁ : ℝ}
    (hk : 0 < k) (ht₀ : ∀ j, 0 < N.delay j - t₀) (ht₁ : 0 < t₁) :
    ∃ c > 0, ∀ j z t, t ∈ Icc (N.delay j - t₀) (N.delay j - t₁) → k ≤ |z.im| →
      |z.im| ≤ η * N.height j t / 2 → N.line j (z, t) ∈ U → c ≤ u (N.line j (z, t)) := by
  let X (j : Fin g ⊕ Fin g) : Set (ℂ × ℝ) := {p | p.2 ∈ Icc (N.delay j - t₀) (N.delay j - t₁) ∧
    |p.1.re| ≤ w ∧ k ≤ |p.1.im| ∧ |p.1.im| ≤ η * N.height j p.2 / 2}
  have hh (j) : Continuous (N.height j) :=
    (contDiff_neckHeight (μ := μ) (D := N.delay j) H.contDiff_stretch).continuous
  have hX (j) : IsCompact (X j) := by
    have h1 := hh j
    obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (N.delay j - t₀)
      (N.delay j - t₁)) (h1.const_mul η |>.div_const 2).continuousOn
    refine ((isCompact_Icc.reProdIm isCompact_Icc).prod isCompact_Icc).of_isClosed_subset
      (s := (Icc (-w) w ×ℂ Icc (-R) R) ×ˢ Icc (N.delay j - t₀) (N.delay j - t₁)) ?_ fun p hp =>
        ⟨⟨abs_le.1 hp.2.1, abs_le.1 (hp.2.2.2.trans ((le_abs_self _).trans (hR _ hp.1)))⟩, hp.1⟩
    have h2 : Continuous fun p : ℂ × ℝ => |p.1.re| := by fun_prop
    have h3 : Continuous fun p : ℂ × ℝ => |p.1.im| := by fun_prop
    exact (isClosed_Icc.preimage continuous_snd).inter ((isClosed_le h2 continuous_const).inter
      ((isClosed_le continuous_const h3).inter (isClosed_le h3
        (((h1.comp continuous_snd).const_mul η).div_const 2))))
  have hXD (j) (p) (hp : p ∈ X j) : p ∈ lineDomain δ μ (-δ) (N.delay j) := by
    have h1 : 0 < N.height j p.2 := neckHeight_pos H.stretch_pos hμ.ne' p.2
    exact h.mem_lineDomain j p ⟨(ht₀ j).trans_le hp.1.1, by linarith [hp.1.2]⟩
      (hp.2.2.2.trans (by linarith [mul_pos hη h1]))
  have hc : IsCompact (⋃ j, N.line j '' X j) := isCompact_iUnion fun j =>
    (hX j).image_of_continuousOn fun p hp =>
      ((N.isLineStrip j).contMDiffAt p (hXD j p hp)).continuousAt.continuousWithinAt
  obtain ⟨c, hc0, hc⟩ := (hc.inter_right hU).exists_forall_le' hu.continuousOn fun y hy => by
    obtain ⟨hy, hyU⟩ := hy
    obtain ⟨j, ⟨z, t⟩, hp, rfl⟩ := mem_iUnion.1 hy
    refine hu0 _ hyU fun hX => (hk.trans_le hp.2.2.1).ne' ?_
    rw [h.im_eq_zero_of_mem hμ hℓ hd hB hε hF (hXD j _ hp) ?_ (hξ j t) hX, abs_zero]
    exact (ht₀ j).trans_le hp.1.1
  refine ⟨c, hc0, fun j z t ht hz hz' hzU => ?_⟩
  have h1 : 0 < N.height j t := neckHeight_pos H.stretch_pos hμ.ne' t
  have h2 := h.mem_lineDomain j (z, t) ⟨(ht₀ j).trans_le ht.1, by linarith [ht.2]⟩
    (hz'.trans (by linarith [mul_pos hη h1]))
  obtain ⟨z', h3, h4, h5⟩ := exists_number hw h2 0
  rw [← h5]
  refine hc _ ⟨mem_iUnion.2 ⟨j, _, ⟨ht, ?_, by rwa [h3], by rwa [h3]⟩, rfl⟩, h5 ▸ hzU⟩
  rw [sub_zero] at h4
  linarith

/-- **The fall in the necks**: a function that falls along the static field of a generator is
changed in the necks, so that it falls at least like the square of the distance from the lines, from
the neck time `3 / 4` on. -/
theorem AlignedField.IsGuided.exists_neck_fall [T2Space M] [CompactSpace M]
    {N : AlignedField F A H P ν ε δ μ B} (hw : 0 < w) (hd : 2 < d) (hμ : 0 < μ) {K κ ℓ η : ℝ}
    (hη : 0 < η) (hℓ : 0 < ℓ) (hB : H.radius 1 < B) (hε : ε ∈ Ioo 0 (1 / 2))
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A)
    {x : SymmetricProductSpace S g} {x' : Fin g ⊕ Fin g → ℝ} {G : ExactField o}
    (hG : let f j (_ : ℝ × ℝ) : ℂ := x' j
      N.IsGuided K κ ℓ η (fun _ => x) (fun _ => G) (fun j => (N.guide j (f j)).curve) fun j =>
        curlField (N.edgeForm η j (f j)))
    {U : Set M} (hU : IsClosed U) {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    {u : M → Fin 3 → ℝ} {C k : ℝ} (hC : 0 < C) (hk : 0 < k) :
    let ξ j := (N.guide j fun _ => (x' j : ℂ)).curve
    (∀ y ∈ U, |f y| + ‖u y‖ ≤ C * (G.field y ⬝ᵥ G.field y) ∧
      G.gradient f y ⬝ᵥ G.gradient f y + u y ⬝ᵥ u y + |u y ⬝ᵥ G.field y| ≤
        -(C * (G.gradient f y ⬝ᵥ G.field y)) ∧
      ((0, y) ∉ N.surface (fun _ => x) ξ ∪ N.planes (H.radius 1) →
        G.gradient f y ⬝ᵥ G.field y < 0)) →
    (∀ j z t, t ∈ Ioo 0 (N.delay j - μ) → |z.im| ≤ η * N.height j t / 2 →
      |(z - ξ j (0, t)).re| ≤ w / 2 → k * neckCut μ d (N.delay j) t * ‖z - ξ j (0, t)‖ ^ 2 ≤
        -(G.gradient f (N.line j (z, t)) ⬝ᵥ G.field (N.line j (z, t)))) →
    ∃ f' : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f' ∧ (∀ y ∉ A, f' y = f y) ∧
      (∃ C' > 0, ∀ y ∈ U, |f' y| + ‖u y‖ ≤ C' * (G.field y ⬝ᵥ G.field y) ∧
        G.gradient f' y ⬝ᵥ G.gradient f' y + u y ⬝ᵥ u y + |u y ⬝ᵥ G.field y| ≤
          -(C' * (G.gradient f' y ⬝ᵥ G.field y)) ∧
        ((0, y) ∉ N.surface (fun _ => x) ξ ∪ N.planes (H.radius (3 / 4)) →
          G.gradient f' y ⬝ᵥ G.field y < 0)) ∧
      ∃ k' > 0, ∀ j z t, t ∈ Ioo 0 (N.delay j - 3 / 4 * μ) → |z.im| ≤ η * N.height j t / 2 →
        |(z - ξ j (0, t)).re| ≤ w / 2 → N.line j (z, t) ∈ U → k' * ‖z - ξ j (0, t)‖ ^ 2 ≤
          -(G.gradient f' (N.line j (z, t)) ⬝ᵥ G.field (N.line j (z, t))) := by
  intro ξ hfU hneck
  have hξ (j t) : (ξ j (0, t)).im = 0 := by simp [ξ, guide, edgeGuide, edgeCurve]
  obtain ⟨f₂, f₃, hf₂, hf₃, h₂₃, hsupp, k₂, hk₂, C₂, hf₂₃⟩ :=
    IsGuided.exists_neckFunction hw hd hμ hη hG
  have hd0 : 0 < d - 2 := sub_pos.2 hd
  have hD (j) : μ * 4 < N.delay j := by nlinarith [N.lt_delay j]
  have hdom {j z t} (ht : t ∈ Ioo 0 (N.delay j)) (hz : |z.im| ≤ η * N.height j t / 2) :
      (z, t) ∈ lineDomain δ μ (-δ) (N.delay j) := by
    have h1 : 0 < N.height j t := neckHeight_pos H.stretch_pos hμ.ne' t
    exact hG.mem_lineDomain j (z, t) ht (hz.trans (by linarith [mul_pos hη h1]))
  let p (y : M) : ℝ := -(G.gradient f y ⬝ᵥ G.field y)
  let q (y : M) : ℝ := -(G.gradient f₂ y ⬝ᵥ G.field y)
  have h0 (v : Fin 3 → ℝ) : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hp0 (y) (hy : y ∈ U) : 0 ≤ p y := by
    refine nonneg_of_mul_nonneg_right (a := C) ?_ hC
    refine le_trans ?_ ((hfU y hy).2.1.trans_eq (mul_neg _ _).symm)
    exact add_nonneg (add_nonneg (h0 _) (h0 _)) (abs_nonneg _)
  -- where the old function falls fast enough
  obtain ⟨c₀, hc₀, hold⟩ : ∃ c₀ > 0, ∀ j z t, t ∈ Ioc 0 (N.delay j - 3 / 2 * μ) →
      |z.im| ≤ η * N.height j t / 2 → |(z - ξ j (0, t)).re| ≤ w / 2 →
        c₀ * ‖z - ξ j (0, t)‖ ^ 2 ≤ p (N.line j (z, t)) := by
    have h1 : 0 < Real.smoothTransition (1 / 2 / (d - 2)) :=
      Real.smoothTransition.pos_of_pos (by positivity)
    refine ⟨k * Real.smoothTransition (1 / 2 / (d - 2)), by positivity, fun j z t ht hz hz' =>
      le_trans ?_ (hneck j z t ⟨ht.1, by linarith [ht.2]⟩ hz hz')⟩
    gcongr
    refine Real.smoothTransition.monotone (div_le_div_of_nonneg_right ?_ hd0.le)
    rw [le_sub_iff_add_le, le_div_iff₀ hμ]
    linarith [ht.2]
  obtain ⟨c₁, hc₁, hstrict⟩ : ∃ c > 0, ∀ j z t,
      t ∈ Icc (N.delay j - 3 / 2 * μ) (N.delay j - 3 / 4 * μ) → k₂ ≤ |z.im| →
        |z.im| ≤ η * N.height j t / 2 → N.line j (z, t) ∈ U → c ≤ p (N.line j (z, t)) := by
    have h1 : Continuous p := ((continuous_pi fun k => (contMDiff_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn G.isFrame k) hf).continuous).dotProduct
        G.contMDiff.continuous).neg
    exact exists_le_fall hG hw hμ hη hℓ (by linarith) hB hε hF hξ hU h1
      (fun y hy hyX => neg_pos.2 ((hfU y hy).2.2 hyX)) hk₂ (fun j => by linarith [hD j])
        (by positivity)
  set M₁ := 1 / k₂
  set M₂ := (1 + M₁) * (|C₂| / c₀) + 1
  have hM₁ : 0 < M₁ := by positivity
  have hM₂ : 0 < M₂ := by positivity
  have hMk : M₁ * k₂ = 1 := one_div_mul_cancel hk₂.ne'
  -- there the new function may grow
  have hgrow {j z t} (ht : t ∈ Ioc 0 (N.delay j - 3 / 2 * μ)) (hz : |z.im| ≤ η * N.height j t / 2)
      (hz' : |(z - ξ j (0, t)).re| ≤ w / 2) :
      f₃ (N.line j (z, t)) + p (N.line j (z, t)) ≤
        M₁ * q (N.line j (z, t)) + M₂ * p (N.line j (z, t)) := by
    have h1 := (hf₂₃ j z t ⟨ht.1, by linarith [ht.2]⟩ hz hz').2.1 ht.2
    have h2 := hold j z t ht hz hz'
    have h3 : C₂ * ‖z - ξ j (0, t)‖ ^ 2 ≤ |C₂| / c₀ * p (N.line j (z, t)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]
      calc C₂ * ‖z - ξ j (0, t)‖ ^ 2 * c₀ ≤ |C₂| * ‖z - ξ j (0, t)‖ ^ 2 * c₀ := by
            gcongr
            exact le_abs_self C₂
        _ = |C₂| * (c₀ * ‖z - ξ j (0, t)‖ ^ 2) := by ring
        _ ≤ _ := by gcongr
    have h4 : -(M₁ * |q (N.line j (z, t))|) ≤ M₁ * q (N.line j (z, t)) := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_abs_le _) hM₁.le
    have h5 : 0 ≤ f₃ (N.line j (z, t)) := (abs_nonneg _).trans (h₂₃ _)
    have h6 := mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left h5).trans (h1.trans h3)) hM₁.le
    have h7 := (le_add_of_nonneg_right (abs_nonneg _)).trans (h1.trans h3)
    simp only [M₂]
    linarith
  have hP1 (y) (hy : y ∈ U) : f₃ y ≤ M₁ * q y + M₂ * p y := by
    have h1 := mul_nonneg hM₂.le (hp0 y hy)
    by_cases h2 : f₃ y = 0
    · obtain ⟨K, -, hK⟩ := MovingPath.exists_sq_frameDeriv_le G.isFrame hf₂ hf₃ h₂₃
      have h3 : G.gradient f₂ y = 0 := funext fun k => pow_eq_zero_iff two_ne_zero |>.1 <|
        le_antisymm ((hK y k).trans_eq (by rw [h2, mul_zero])) (sq_nonneg _)
      simp only [q, h2, h3, zero_dotProduct, neg_zero, mul_zero, zero_add]
      exact h1
    obtain ⟨j, z, t, ht, hz, rfl⟩ := hsupp y h2
    have ht' : t ∈ Ioo 0 (N.delay j) := ⟨by linarith [ht.1, hD j], by linarith [ht.2]⟩
    obtain ⟨z', h3, h4, h5⟩ := exists_number hw (hdom ht' hz) (ξ j (0, t))
    rw [← h3] at hz
    rw [← h5] at hy h1 ⊢
    rcases le_total t (N.delay j - 3 / 2 * μ) with h6 | h6
    · linarith [hgrow ⟨ht'.1, h6⟩ hz h4, hp0 _ hy]
    · have h7 := mul_le_mul_of_nonneg_left ((hf₂₃ j z' t ht' hz h4).1 h6) hM₁.le
      rw [← mul_assoc, hMk, one_mul] at h7
      linarith
  obtain ⟨k₃, hk₃, hP2⟩ : ∃ k' > 0, ∀ j z t, t ∈ Ioo 0 (N.delay j - 3 / 4 * μ) →
      |z.im| ≤ η * N.height j t / 2 → |(z - ξ j (0, t)).re| ≤ w / 2 → N.line j (z, t) ∈ U →
        k' * ‖z - ξ j (0, t)‖ ^ 2 ≤ M₁ * q (N.line j (z, t)) + M₂ * p (N.line j (z, t)) := by
    set R := (w / 2) ^ 2 + (η * μ ^ 2 / 2) ^ 2
    have hR : 0 < R := by positivity
    refine ⟨min c₀ (min 1 (c₁ / R)), by positivity, fun j z t ht hz hz' hU => ?_⟩
    have h1 := hp0 _ hU
    have h2 : 0 ≤ ‖z - ξ j (0, t)‖ ^ 2 := by positivity
    have ht' : t ∈ Ioo 0 (N.delay j) := ⟨ht.1, by linarith [ht.2]⟩
    rcases le_or_gt t (N.delay j - 3 / 2 * μ) with h3 | h3
    · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) h2).trans
        ((hold j z t ⟨ht.1, h3⟩ hz hz').trans (le_trans ?_ (hgrow ⟨ht.1, h3⟩ hz hz')))
      exact le_add_of_nonneg_left ((abs_nonneg _).trans (h₂₃ _))
    obtain ⟨h4, -, h5⟩ := hf₂₃ j z t ht' hz hz'
    rcases le_total |z.im| k₂ with h6 | h6
    · have h7 := mul_le_mul_of_nonneg_left (h5 ⟨h3, ht.2⟩ h6) hM₁.le
      rw [← mul_assoc, hMk] at h7
      refine (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) h2).trans
        (h7.trans ?_)
      exact le_add_of_nonneg_right (mul_nonneg hM₂.le h1)
    · have h7 : ‖z - ξ j (0, t)‖ ^ 2 ≤ R := by
        have h7 : N.height j t = μ ^ 2 := by
          rw [height, neckHeight, H.stretch_eq_one, one_pow, mul_one]
          rw [div_le_iff₀ hμ]
          nlinarith
        rw [h7] at hz
        rw [Complex.sq_norm, normSq_apply, ← sq, ← sq, sub_im, hξ, sub_zero]
        exact add_le_add (sq_le_sq.2 (hz'.trans (le_abs_self _)))
          (sq_le_sq.2 (hz.trans (le_abs_self _)))
      have h8 := hstrict j z t ⟨h3.le, ht.2.le⟩ h6 hz hU
      have h9 : c₁ / R * ‖z - ξ j (0, t)‖ ^ 2 ≤ c₁ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hR]
        gcongr
      have h10 := mul_nonneg hM₁.le ((mul_nonneg hk₂.le ((abs_nonneg _).trans (h₂₃ _))).trans
        (h4 h3.le))
      have h11 : 1 ≤ M₂ := le_add_of_nonneg_left (by positivity)
      refine (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) h2).trans
        (h9.trans (h8.trans ?_))
      exact (le_mul_of_one_le_left h1 h11).trans (le_add_of_nonneg_left h10)
  obtain ⟨hdot, C', hC', hfin⟩ := MovingPath.exists_fall_add G.isFrame (V := U) (v := G.field)
    (a := u) hf hf₂ hf₃ h₂₃ hC hM₁ hM₂ (fun y hy => ⟨(hfU y hy).1, (hfU y hy).2.1⟩) fun y hy => by
      refine (hP1 y hy).trans_eq ?_
      simp only [p, q]
      rw [mul_neg, mul_neg, ← sub_eq_add_neg]
      rfl
  set f' : M → ℝ := fun y => f y + M₁ / (2 * M₂) * f₂ y
  have hfall (y) : M₁ * q y + M₂ * p y + M₂ * p y = 2 * M₂ * -(G.gradient f' y ⬝ᵥ G.field y) := by
    have h1 : G.gradient f' y ⬝ᵥ G.field y = -p y - M₁ / (2 * M₂) * q y := by
      refine (hdot y).trans ?_
      simp only [p, q, neg_neg, mul_neg, sub_neg_eq_add]
      rfl
    rw [h1]
    field_simp
    ring
  refine ⟨f', hf.add (contMDiff_const.mul hf₂), fun y hy => ?_, ⟨C', hC', fun y hy =>
    ⟨(hfin y hy).1, (hfin y hy).2, fun hyX => ?_⟩⟩, k₃ / (2 * M₂), by positivity,
      fun j z t ht hz hz' hU => ?_⟩
  · have h1 : f₃ y = 0 := by
      by_contra h1
      obtain ⟨j, z, t, ht, hz, rfl⟩ := hsupp y h1
      have h2 : 0 < t := by linarith [ht.1, hD j]
      exact hy (N.line_mem j (z, t) (hdom ⟨h2, by linarith [ht.2]⟩ hz) h2)
    have h2 : f₂ y = 0 := abs_nonpos_iff.1 ((h₂₃ y).trans_eq h1)
    simp only [f', h2, mul_zero, add_zero]
  · refine neg_pos.1 (pos_of_mul_pos_right (a := 2 * M₂) ?_ (by positivity))
    rw [← hfall]
    by_cases hy1 : (0, y) ∈ N.planes (H.radius 1)
    · obtain ⟨j, e, he, he1, rfl⟩ : ∃ j, ∃ e : EuclideanSpace ℝ (Fin 3), e 2 = 0 ∧
        ‖e‖ ≤ H.radius 1 ∧ N.handle j e = y := hy1
      have h1 : H.radius (3 / 4) < ‖e‖ := not_le.1 fun h1 => hyX (.inr ⟨j, e, he, h1, rfl⟩)
      obtain ⟨τ, hτ, hτe⟩ := intermediate_value_Ioc (by norm_num : (3 / 4 : ℝ) ≤ 1)
        H.contDiff_radius.continuous.continuousOn ⟨h1, he1⟩
      obtain ⟨r, hr⟩ := N.exists_line_eq_plane j (by linarith [hτ.1])
        ((H.strictMono_radius.monotone hτ.2).trans_lt hB) he hτe.symm
      have ht : N.delay j - μ * τ ∈ Ioo 0 (N.delay j - 3 / 4 * μ) :=
        ⟨by nlinarith [hD j, hτ.2], by nlinarith [hτ.1]⟩
      have ht' : N.delay j - μ * τ ∈ Ioo 0 (N.delay j) := ⟨ht.1, by linarith [ht.2]⟩
      have hh : 0 < N.height j (N.delay j - μ * τ) := neckHeight_pos H.stretch_pos hμ.ne' _
      have hr0 : |(r : ℂ).im| ≤ η * N.height j (N.delay j - μ * τ) / 2 := by
        rw [ofReal_im, abs_zero]
        positivity
      obtain ⟨z, h2, h3, h4⟩ := exists_number hw (hdom ht' hr0) (ξ j (0, N.delay j - μ * τ))
      rw [← h2] at hr0
      rw [← hr, ← h4] at hy hyX ⊢
      refine lt_of_lt_of_le ?_ (add_le_add (hP2 j z _ ht hr0 h3 hy) (mul_nonneg hM₂.le (hp0 _ hy)))
      have h5 : z ≠ ξ j (0, N.delay j - μ * τ) := by
        rintro rfl
        exact hyX (.inl (.inl (.inr ⟨j, _, ⟨ht'.1.le, ht'.2⟩, rfl⟩)))
      have := norm_pos_iff.2 (sub_ne_zero.2 h5)
      positivity
    · have h1 := neg_pos.2 ((hfU y hy).2.2 fun h => h.elim (fun h => hyX (.inl h)) hy1)
      exact add_pos_of_nonneg_of_pos (((abs_nonneg _).trans (h₂₃ y)).trans (hP1 y hy))
        (mul_pos hM₂ h1)
  · rw [div_mul_eq_mul_div, div_le_iff₀' (by positivity)]
    exact (hP2 j z t ht hz hz' hU).trans ((le_add_of_nonneg_right
      (mul_nonneg hM₂.le (hp0 _ hU))).trans_eq (hfall _))

end SeibergWitten.HeegaardPlug
