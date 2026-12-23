/-
The derivatives of fields that follow a disc in the necks behind the pages.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideCurve
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LinePlane
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ThinGuide
import Canon.Lemmas.SeibergWitten.VortexSurface.CoordinateDeriv

/-!
# The derivatives of guided fields in the necks

Behind the pages a field that follows a holomorphic disc runs through a neck that has the scale `μ`
of the handles. There we know the metric in the coordinates along the lines. So the covariant
derivatives of the field along the surface of the disc are at most of the order `1 / μ`.

## Main results

* `SeibergWitten.HeegaardPlug.abs_fderiv_turnSq_le`: the rate at which lengths change.
* `SeibergWitten.HeegaardPlug.Handle.exists_norm_fieldDeriv_line_le`: bounds for the derivatives.
-/

open Complex Filter Set SeibergWitten.VortexSurface Topology
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The square of a length, in the frame of the quarter turn. -/
theorem turnSq_eq_turnCoord {ν : ℂ} (hν : 0 < ν.im) (u : ℂ × ℝ) :
    turnSq ν u = ‖turnCoord ν u.1‖ ^ 2 + u.2 ^ 2 := by
  rw [← turnSq_turnFrame hν, turnFrame_turnCoord hν]

/-- **The rate at which lengths change**, if the quarter turn changes. -/
theorem abs_fderiv_turnSq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : E → ℂ}
    {p : E} (hν : DifferentiableAt ℝ ν p) (h0 : 0 < (ν p).im) (X : E) (u : ℂ × ℝ) :
    |fderiv ℝ (fun q => turnSq (ν q) u) p X| ≤
      ‖turnRate (ν p) (fderiv ℝ ν p X)‖ * turnSq (ν p) u := by
  have h1 : HasFDerivAt (fun q => (ν q).re) _ p := reCLM.hasFDerivAt.comp p hν.hasFDerivAt
  have h2 : HasFDerivAt (fun q => (ν q).im) _ p := imCLM.hasFDerivAt.comp p hν.hasFDerivAt
  have h3 : HasFDerivAt (fun q => (ν q).im⁻¹) _ p :=
    (hasDerivAt_inv h0.ne').comp_hasFDerivAt p h2
  have h4 := (((h2.mul_const (u.1.re ^ 2)).sub (h1.mul_const (2 * u.1.re * u.1.im))).add
    (((h1.pow 2).add_const 1).mul (h3.mul_const (u.1.im ^ 2)))).add_const (u.2 ^ 2)
  have h5 : (fun q => turnSq (ν q) u) =ᶠ[𝓝 p] fun q => (ν q).im * u.1.re ^ 2 -
      (ν q).re * (2 * u.1.re * u.1.im) + ((ν q).re ^ 2 + 1) * ((ν q).im⁻¹ * u.1.im ^ 2) +
        u.2 ^ 2 := by
    filter_upwards [(continuous_im.continuousAt.comp hν.continuousAt).eventually
      (lt_mem_nhds h0)] with q hq
    have hq' : (ν q).im ≠ 0 := ne_of_gt hq
    rw [turnSq_eq hq']
    field_simp
    ring
  rw [(h4.congr_of_eventuallyEq h5).fderiv, turnSq_eq h0.ne']
  set n := ν p
  set n' := fderiv ℝ ν p X with hn'
  obtain ⟨x, hx⟩ : ∃ x, x = √n.im * (u.1.re - n.re / n.im * u.1.im) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = u.1.im / √n.im := ⟨_, rfl⟩
  set r := turnRate n n' with hr
  have h6 := Real.sq_sqrt h0.le
  have h7 : 0 < √n.im := Real.sqrt_pos.2 h0
  have h8 : n.im * (u.1.re - n.re / n.im * u.1.im) ^ 2 + u.1.im ^ 2 / n.im =
      ‖(⟨x, y⟩ : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, normSq_mk, hx, hy, ← sq, ← sq, mul_pow, div_pow, h6]
  rw [h8]
  have h9 := (abs_im_le_norm (r * conj ((⟨x, y⟩ : ℂ) ^ 2))).trans_eq (norm_mul _ _)
  rw [norm_conj, norm_pow] at h9
  have h10 : ‖r‖ * ‖(⟨x, y⟩ : ℂ)‖ ^ 2 ≤ ‖r‖ * (‖(⟨x, y⟩ : ℂ)‖ ^ 2 + u.2 ^ 2) := by
    gcongr
    exact le_add_of_nonneg_right (sq_nonneg _)
  refine le_trans (le_of_eq (congrArg abs ?_)) (h9.trans h10)
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply, reCLM_apply,
    imCLM_apply, smul_eq_mul]
  simp [hr, turnRate, sq, hx, hy, ← hn']
  obtain ⟨s, hs⟩ : ∃ s, s = √n.im := ⟨_, rfl⟩
  rw [← hs] at h6 h7 ⊢
  rw [← h6]
  field_simp
  ring

section Squeeze

variable {w δ k d : ℝ} {ν : ℂ × ℝ → ℂ} {r : ℝ → ℝ}

/-- The metric behind the pages. -/
theorem IsSqueezedStrip.exists_turnSq_bounds (H : IsSqueezedStrip w δ k d ν r) :
    ∃ C, 1 ≤ C ∧ ∀ {μ D : ℝ} {h : ℝ → ℝ}, IsStripHeight k d μ D r h →
      ∀ z t, |z.im| ≤ δ / 2 → t ∈ Ico 0 D → √(h t) ≤ C ∧
        let n := stripTurn μ ν h (z, t)
        (∀ u, √(turnSq n u) ≤ C * stripNorm (h t) u ∧ stripNorm (h t) u ≤ C * √(turnSq n u)) ∧
        ∀ X, ‖turnRate n (fderiv ℝ (stripTurn μ ν h) (z, t) X)‖ ≤ C / μ * √(turnSq n X) := by
  obtain ⟨C, hC, hH⟩ := H.exists_turn_bounds
  refine ⟨C * (C + 1), by nlinarith, fun {μ D h} h1 z t hz ht => ?_⟩
  have hz' : |z.im| < δ := hz.trans_lt (half_lt_self H.width_pos)
  have hμ := h1.pos
  obtain ⟨-, h2, h3, h4, h5, h6⟩ := hH h1 z t hz ht
  refine ⟨h2.trans (by nlinarith), ?_⟩
  intro n
  have hn : 0 < n.im := H.stripTurn_pos h1 hz' t
  have h7 (u : ℂ × ℝ) : ‖turnCoord n u.1‖ ≤ √(turnSq n u) ∧ |u.2| ≤ √(turnSq n u) ∧
      √(turnSq n u) ≤ ‖turnCoord n u.1‖ + |u.2| := by
    rw [turnSq_eq_turnCoord hn]
    refine ⟨Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)),
      Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩⟩
    · rw [sq_abs]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [← sq_abs u.2]
      nlinarith [mul_nonneg (norm_nonneg (turnCoord n u.1)) (abs_nonneg u.2)]
  have h8 (u : ℂ × ℝ) : stripNorm (h t) u = stripNorm (h t) (u.1, 0) + |u.2| := by
    simp [stripNorm]
  refine ⟨fun u => ⟨(h7 u).2.2.trans ?_, ?_⟩, fun X => (h6 X).trans ?_⟩
  · have e1 := stripNorm_nonneg (h t) u
    have e2 : 0 ≤ stripNorm (h t) (u.1, 0) := stripNorm_nonneg _ _
    have e3 := abs_nonneg u.2
    have e4 := h8 u
    calc _ ≤ C * stripNorm (h t) u + stripNorm (h t) u := by
          refine add_le_add ((h3 u.1).trans ?_) (by linarith)
          gcongr
          linarith
      _ = (C + 1) * stripNorm (h t) u := by ring
      _ ≤ _ := by
          gcongr
          nlinarith
  · calc _ ≤ C * √(turnSq n u) + √(turnSq n u) := by
          rw [h8]
          exact add_le_add ((h4 u.1).trans (by gcongr; exact (h7 u).1)) (h7 u).2.1
      _ = (C + 1) * √(turnSq n u) := by ring
      _ ≤ _ := by
          gcongr
          nlinarith
  · have h9 : (if t ≤ μ then ‖X.1‖ else 0) ≤ C * √(turnSq n X) := by
      split_ifs with h
      · exact (h5 h X.1).trans (by gcongr; exact (h7 X).1)
      · positivity
    have h10 : C * √(turnSq n X) ≤ C / μ * √(turnSq n X) := by
      gcongr
      exact (le_div_iff₀ hμ).2 (mul_le_of_le_one_right (by linarith) h1.le_one)
    calc _ ≤ C * (C / μ * √(turnSq n X) + √(turnSq n X) / μ) := by
          gcongr
          exacts [h9.trans h10, (h7 X).2.1]
      _ = _ := by ring

end Squeeze

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {w d δ K : ℝ} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}

/-- The coordinates along the lines are regular. -/
private theorem ExactField.IsLineMap.isInvertible {N : ExactField o} {τ : ℝ} {ν : ℂ}
    {n : ℂ × ℝ → M} {p : ℂ × ℝ} (h : N.IsLineMap τ ν n p) (hτ : τ = 1 ∨ τ = -1) :
    (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p).IsInvertible := by
  have hν := h.im_pos
  set L : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p with hL
  have hi : Function.Injective L := (injective_iff_map_eq_zero L).2 fun v hv => by
    have h1 : turnSq ν v = 0 := by
      have h2 : N.coord (n p) (L v) = 0 := by rw [hv]; exact map_zero _
      exact (h.dotProduct_coord hτ hν v).symm.trans ((congrArg₂ _ h2 h2).trans (zero_dotProduct _))
    rw [turnSq_eq_turnCoord hν, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
      sq_eq_zero_iff, sq_eq_zero_iff, norm_eq_zero] at h1
    exact Prod.ext (by rw [← turnFrame_turnCoord hν v.1, h1.1, map_zero]; rfl) h1.2
  have hd : Module.finrank ℝ (ℂ × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by simp
  have hs : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) hd).1 hi
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hi, hs⟩).toContinuousLinearEquiv, rfl⟩

/-- The derivatives in one neck. -/
private theorem exists_norm_fieldDeriv_neck_le (H : Handle w d) (hw : 0 < w) (hd : 1 ≤ d)
    (hδ : 0 < δ) (hK : 0 ≤ K) (j : Fin g ⊕ Fin g)
    (hP : ∀ z : ℂ, |z.im| < δ → Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z))
    (hν : IsSqueeze w δ (P j) (ν j)) : ∃ K' μ₀ : ℝ, 0 < μ₀ ∧
      ∀ {thin : Set (S × ℝ)} {T L : ℝ} {F : PlugField o ι a b c thin T L} {A : Set M}
        {H' : Handle w d} {ε μ B κ ℓ η : ℝ} {N : AlignedField F A H' P ν ε δ μ B}
        {q : ℂ → SymmetricProductSpace S g} {G : ℝ → ExactField o}
        {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ},
        H'.stretch = H.stretch → 0 < μ → μ ≤ μ₀ → 0 < ℓ → N.IsGuided K κ ℓ η q G ξ V →
        ∀ (s : ℝ), ∀ t ∈ Ico 0 (N.delay j), ∀ i,
          ‖imQ (fieldDeriv N.isFrame (G s).field (N.line j (ξ j (s, t), t)) i)‖ ≤ K' / μ := by
  obtain ⟨k, hk, hkν⟩ := hν.exists_eq_exp
  have H₁ : IsSqueezedStrip w δ k d (ν j) H.stretch :=
    { period_pos := hw
      width_pos := hδ
      height_pos := hk
      one_le := hd
      contDiffOn_turn := hν.contDiffOn
      add_period := hν.add_period
      turn_pos := hν.im_pos
      turn_eq := fun z t hz ht => hP z hz ((hν.mfderiv_apply z t hz ht).trans
        (hν.mfderiv_apply z 0 hz (by norm_num)).symm)
      turn_eq_exp := hkν
      contDiff_stretch := H.contDiff_stretch
      stretch_pos := H.stretch_pos
      stretch_eq_one := H.stretch_eq_one
      deriv_stretch := H.deriv_stretch }
  obtain ⟨C, hC, h1⟩ := H₁.exists_turnSq_bounds
  have hC0 : 0 < C := by linarith
  refine ⟨C * (K * C) + 3 / 2 * C, min 1 (δ / (2 * (K * C ^ 2 + 1))), by positivity, ?_⟩
  intro thin T L F A H' ε μ B κ ℓ η N q G ξ V hst hμ hμ₀ hℓ hN s t ht i
  have hh : IsStripHeight k d μ (N.delay j) H.stretch (N.height j) :=
    { pos := hμ
      le_one := hμ₀.trans (min_le_left _ _)
      lt := N.lt_delay j
      eq := fun t => by rw [AlignedField.height, neckHeight, hst]
      eq_exp := fun t ht => by
        have h2 := N.turn_eq j 0 t (by simpa using hδ) ht
        rw [hkν _ _ (by simpa using hδ) ((one_le_div hμ).2 ht.1)] at h2
        have h3 := mul_right_cancel₀ I_ne_zero h2
        rw [AlignedField.height, neckHeight, mul_div_assoc]
        exact_mod_cast h3.symm }
  have hD := hN.isGuide j
  have hσ : -zeroSign j = 1 ∨ -zeroSign j = -1 := by cases j <;> simp [zeroSign]
  have h2 (t : ℝ) (ht : t ∈ Ico 0 (N.delay j)) : |(ξ j (s, t)).im| ≤ K * μ * N.height j t :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (hD.norm_curve_le s t ht).1
  have hz (t : ℝ) (ht : t ∈ Ico 0 (N.delay j)) : |(ξ j (s, t)).im| ≤ δ / 2 := by
    refine (h2 t ht).trans ?_
    have h3 := (h1 hh 0 t (by simpa using (half_pos hδ).le) ht).1
    rw [Real.sqrt_le_left hC0.le] at h3
    have h4 := (le_div_iff₀ (by positivity)).1 (hμ₀.trans (min_le_right _ _))
    have h5 : K * μ * N.height j t ≤ K * μ * C ^ 2 := by gcongr
    nlinarith
  revert t
  suffices key : ∀ t ∈ Ioo 0 (N.delay j),
      ‖imQ (fieldDeriv N.isFrame (G s).field (N.line j (ξ j (s, t), t)) i)‖ ≤
        (C * (K * C) + 3 / 2 * C) / μ by
    intro t ht
    obtain rfl | ht0 := ht.1.eq_or_lt
    swap
    · exact key t ⟨ht0, ht.2⟩
    have h3 : ContinuousAt (fun t => ξ j (s, t)) 0 :=
      (hD.contDiffOn_curve.continuousOn.continuousAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
        ⟨trivial, neg_lt_zero.2 hℓ, ht.2⟩)).comp (f := fun t => (s, t)) (by fun_prop)
    have h4 : ContinuousAt (N.line j) (ξ j (s, 0), 0) := by
      refine (N.isLineMap j _ 0 ⟨neg_lt_zero.2 hδ, ?_⟩ ?_).contMDiffAt.continuousAt
      · linarith [N.lt_delay j]
      · simpa using (hz 0 ht).trans_lt (half_lt_self hδ)
    have h5 : ContinuousAt (fun t => N.line j (ξ j (s, t), t)) 0 :=
      h4.comp (f := fun t => (ξ j (s, t), t)) (h3.prodMk continuousAt_id)
    have h6 := (imQCLM.continuous.comp (continuous_fieldDeriv (he := N.isFrame)
      (G s).contMDiff i)).norm.continuousAt.comp h5
    refine le_of_tendsto (x := 𝓝[>] (0 : ℝ)) (h6.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsGT ht.2] with t ht using key t ht
  intro t ht
  replace h2 := h2 t ⟨ht.1.le, ht.2⟩
  replace hz := hz t ⟨ht.1.le, ht.2⟩
  have h0 : 0 < N.height j t := H₁.height_apply_pos hh t
  set p : ℂ × ℝ := (ξ j (s, t), t) with hp
  have hs : p ∈ guideStrip (η / 2) (N.delay j) (N.height j) := by
    refine ⟨ht, h2.trans_lt ?_⟩
    have := hN.mul_lt
    gcongr
    linarith
  have hη : 0 < η := by nlinarith [hN.mul_lt]
  have hs' : p ∈ N.strip η j := ⟨ht, hs.2.trans_le (by gcongr; linarith)⟩
  have ho : IsOpen (N.strip η j) := isOpen_guideStrip (H₁.contDiff_height hh).continuous η
  obtain ⟨-, h4, h5⟩ := h1 hh p.1 t hz ⟨ht.1.le, ht.2⟩
  have hL := hN.isLineMap j p hs'
  have hV : DifferentiableAt ℝ (V j) (s, p) := (hD.contDiffOn_field.contDiffAt
    ((isOpen_univ.prod ho).mem_nhds ⟨trivial, hs'⟩)).differentiableAt (by simp)
  have hV' : HasFDerivAt (fun q => -zeroSign j • V j (s, q))
      (-zeroSign j • fderiv ℝ (V j) (s, p) ∘L .inr ℝ ℝ (ℂ × ℝ)) p :=
    (hV.hasFDerivAt.comp p (hasFDerivAt_prodMk_right s p)).const_smul (-zeroSign j)
  have hσσ : -zeroSign j * -zeroSign j = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hn (u : ℂ × ℝ) : turnSq (N.turn j p) (-zeroSign j • u) = turnSq (N.turn j p) u := by
    rw [turnSq_smul, sq, hσσ, one_mul]
  have h6 : ∀ᶠ q in 𝓝 p, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) q (-zeroSign j • V j (s, q)) =
      ∑ i, (G s).field (N.line j q) i • N.frame i (N.line j q) := by
    filter_upwards [ho.mem_nhds hs'] with q hq
    refine (map_smul _ _ _).trans ((hN.vector_field j s q hq).symm.trans ?_)
    simp only [ExactField.vector, hN.frame_eq]
  have h7 : ∀ᶠ q in 𝓝 p, ∀ X,
      let c i := N.isFrame.coeff i (N.line j q) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) q X)
      c ⬝ᵥ c = turnSq (N.turn j q) X := by
    filter_upwards [ho.mem_nhds hs'] with q hq X
    refine Eq.trans ?_ ((hN.isLineMap j q hq).dotProduct_coord hσ (hN.im_turn_pos j q hq) X)
    have h8 : (fun i => N.isFrame.coeff i (N.line j q)
        (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) q X)) =
          N.coord (N.line j q) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) q X) := by
      funext i
      simp [IsLocalFrameOn.coeff, ExactField.coord]
    exact congrArg₂ _ h8 h8
  have h8 (X W : ℂ × ℝ) : |fderiv ℝ (fun q => turnSq (N.turn j q) W) p X| ≤
      C / μ * √(turnSq (N.turn j p) X) * turnSq (N.turn j p) W := by
    have h9 := H₁.contDiffAt_stripTurn hh (hz.trans_lt (half_lt_self hδ)) t
    refine (abs_fderiv_turnSq_le (ν := N.turn j) (h9.differentiableAt (by simp))
      (hN.im_turn_pos j p hs') X W).trans ?_
    gcongr
    · rw [turnSq_eq_turnCoord (hN.im_turn_pos j p hs')]
      positivity
    · exact h5 X
  have h9 (X : ℂ × ℝ) : √(turnSq (N.turn j p)
      (fderiv ℝ (fun q => -zeroSign j • V j (s, q)) p X)) ≤
        C * (K / μ * C) * √(turnSq (N.turn j p) X) := by
    have h10 : stripNorm (N.height j t) (fderiv ℝ (V j) (s, p) (0, X)) ≤
        K / μ * stripNorm (N.height j t) X := by
      refine (hD.stripNorm_fderiv_le s p hs 0 X).trans ?_
      rw [abs_zero, mul_zero, zero_add]
      refine mul_le_mul_of_nonneg_right ?_ (stripNorm_nonneg _ _)
      split_ifs
      exacts [(le_div_iff₀ hμ).2 (mul_le_of_le_one_right hK hh.le_one), le_rfl]
    rw [hV'.fderiv]
    calc _ = √(turnSq (N.turn j p) (fderiv ℝ (V j) (s, p) (0, X))) := congrArg _ (hn _)
      _ ≤ C * (K / μ * (C * √(turnSq (N.turn j p) X))) := (h4 _).1.trans (by
          gcongr
          exact h10.trans (by gcongr; exact (h4 X).2))
      _ = _ := by ring
  have h10 := norm_fieldDeriv_le (he := N.isFrame) hL.contMDiffAt (hL.isInvertible hσ)
    ((G s).contMDiff.mdifferentiableAt (by simp)) hV'.differentiableAt h6 h7 h8 h9 i
  rw [hn, hD.turnSq_eq_one s t ht, Real.sqrt_one, mul_one] at h10
  exact h10.trans_eq (by ring)

/-- **In the necks** the derivatives of a field that follows a disc are bounded in the scale of the
handles, along the surface of the disc. -/
theorem Handle.exists_norm_fieldDeriv_line_le (H : Handle w d) (hw : 0 < w) (hd : 1 ≤ d)
    (hδ : 0 < δ) (hK : 0 ≤ K)
    (hP : ∀ j, ∀ z : ℂ, |z.im| < δ → Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z))
    (hν : ∀ j, IsSqueeze w δ (P j) (ν j)) : ∃ K' μ₀ : ℝ, 0 < μ₀ ∧
      ∀ {thin : Set (S × ℝ)} {T L : ℝ} {F : PlugField o ι a b c thin T L} {A : Set M}
        {H' : Handle w d} {ε μ B κ ℓ η : ℝ} {N : AlignedField F A H' P ν ε δ μ B}
        {q : ℂ → SymmetricProductSpace S g} {G : ℝ → ExactField o}
        {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ},
        H'.stretch = H.stretch → 0 < μ → μ ≤ μ₀ → 0 < ℓ → N.IsGuided K κ ℓ η q G ξ V →
        ∀ (j : Fin g ⊕ Fin g) (s : ℝ), ∀ t ∈ Ico 0 (N.delay j), ∀ i,
          ‖imQ (fieldDeriv N.isFrame (G s).field (N.line j (ξ j (s, t), t)) i)‖ ≤ K' / μ := by
  choose K' μ₀ hμ₀ h using fun j =>
    exists_norm_fieldDeriv_neck_le (o := o) (ι := ι) (a := a) (b := b) (c := c) H hw hd hδ hK j
      (hP j) (hν j)
  obtain ⟨C, hC⟩ := Finite.exists_le K'
  have h1 : ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ j, μ ≤ μ₀ j :=
    eventually_all.2 fun j => (eventually_le_nhds (hμ₀ j)).filter_mono nhdsWithin_le_nhds
  obtain ⟨μ₁, hμ₁, h2⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h1
  refine ⟨C, μ₁, hμ₁, ?_⟩
  intro thin T L F A H' ε μ B κ ℓ η N q G ξ V hst hμ hμ' hℓ hN j s t ht i
  exact (h j hst hμ (h2 ⟨hμ, hμ'⟩ j) hℓ hN s t ht i).trans (by gcongr; exact hC j)

end SeibergWitten.HeegaardPlug
