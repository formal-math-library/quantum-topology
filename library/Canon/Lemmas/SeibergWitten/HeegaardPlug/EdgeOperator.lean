/-
The linearised equation of the surface behind an edge is an equation with a wall.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeEnd
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeLayer

/-!
# The operator behind an edge

The surface of a holomorphic disc continues behind an edge of the page as the surface of a guide. We
show that in suitable frames its linearised equation is an equation with a wall behind the edge.
Over the page the frames and the equation depend on the part of the surface there only.

## Main result

* `SeibergWitten.HeegaardPlug.exists_isWallOperator_of_isGuide`
-/

open Complex Set
open SeibergWitten.DiscSurface
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {σ K κ ℓ k d δ w : ℝ} {ν : ℂ × ℝ → ℂ} {r : ℝ → ℝ} {X : ℂ → ℂ}

/-- The linearised equation of the surface behind an edge has a wall. -/
theorem IsSqueezedStrip.exists_isWallOperator (H : IsSqueezedStrip w δ k d ν r) (hσ : |σ| = 1)
    (hK : 1 ≤ K) (hκ : 0 ≤ κ) (hℓ : 0 < ℓ) (hX : ContDiffOn ℝ ∞ X {z | z.re ∈ Ioo 0 ℓ})
    (hXK : ∀ z : ℂ, z.re ∈ Ioo 0 ℓ →
      |(X z).im| ≤ δ / 2 ∧ ‖fderiv ℝ X z‖ ≤ K * Real.exp (-κ * |z.im|)) :
    ∃ C μ₀, 1 ≤ C ∧ 0 < μ₀ ∧ ∀ {η c μ D : ℝ} {h : ℝ → ℝ} {ξ : ℝ × ℝ → ℂ}
      {V U : ℝ × ℂ × ℝ → ℂ × ℝ} {W : Set (ℝ × ℂ × ℝ)} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ},
      IsEdgeField σ K κ ℓ η k d δ c μ D ν r h X ξ V U W J → μ ≤ μ₀ →
      ∀ (T : Set ℝ) (K' κ' : ℝ), C ≤ K' → (∀ x ∈ T, K' * Real.exp (-κ / 2 * |x|) ≤ κ') →
      let ν' := stripTurn μ ν h
      let M := edgeLead σ c ν' ξ U
      IsWallOperator K' κ' ℓ (2 * μ) σ 1 (-1) {z | z ∈ edgeStrip ℓ c μ D ∧ z.im ∈ T}
        (edgeLayer c d μ D) (edgeMass c d μ D ν' ξ U) (edgeShear c ν' ξ)
        (fun z => .mul ℝ ℂ (M z * I)) (fun z => .mul ℝ ℂ (M z * edgeSide σ c ν' ξ U z))
        (edgeTerm σ c ν' ξ U J) := by
  obtain ⟨P, μ₁, hP, hμ₁, h1⟩ := H.exists_isGraphPoint hσ hK hκ hℓ hXK
  obtain ⟨A, μ₂, hA, hμ₂, h2⟩ := H.exists_isWalled hσ hK hκ hℓ hX hXK
  obtain ⟨B, μ₃, hB, hμ₃, h3⟩ := H.exists_edgeSide_bound hσ hK hκ hℓ hXK
  refine ⟨A + B, min μ₁ (min μ₂ μ₃), by linarith, by positivity,
    fun {η c μ D h ξ V U W J} N hμ T K' κ' hK' hT => ?_⟩
  obtain ⟨m1, m2, m3⟩ : μ ≤ μ₁ ∧ μ ≤ μ₂ ∧ μ ≤ μ₃ := by simpa using hμ
  intro ν' M
  have h4 := h1 N m1
  obtain ⟨-, -, h5, h6⟩ := N.contDiffOn_frame H hσ h4
  refine ⟨hσ, M, edgeSide σ c ν' ξ U, fun z => (M z)⁻¹ • edgeTerm σ c ν' ξ U J z,
    h5.mono fun z hz => hz.1, h6.mono fun z hz => hz.1,
    (N.contDiffOn_wallTerm H hσ h4).mono fun z hz => hz.1, h2 N m2 T K' κ' (by linarith) hT,
    fun z hz => ?_⟩
  have h7 := (h4 z hz.1).norm_graphLead_sub_le hσ
  have h8 : M z ≠ 0 := fun h8 => by
    change ‖M z - 1‖ ≤ 1 / 8 at h7
    rw [h8, zero_sub, norm_neg, norm_one] at h7
    norm_num at h7
  refine ⟨h7, (h4 z hz.1).norm_graphSide_sub_le hσ, (h3 N m3 z hz.1).trans (by linarith),
    fun hz' => ?_, fun b => ⟨mul_assoc _ _ _, mul_assoc _ _ _, ?_⟩⟩
  · obtain ⟨-, e1, e2⟩ := N.guideField_page H hz.1 hz'.1
    simp only [M, edgeLead, edgeSide, e1, e2, ν']
    simp [graphLead, graphSide]
  · rw [smul_apply, smul_eq_mul, mul_inv_cancel_left₀ h8]

/-- The linearised equation of the surface behind an edge, in the frame of its normal planes. -/
theorem IsEdgeField.edge_equation {η c μ D C : ℝ} {h : ℝ → ℝ} {ξ : ℝ × ℝ → ℂ}
    {V U : ℝ × ℂ × ℝ → ℂ × ℝ} {W : Set (ℝ × ℂ × ℝ)} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {z : ℂ}
    (N : IsEdgeField σ K κ ℓ η k d δ c μ D ν r h X ξ V U W J) (H : IsSqueezedStrip w δ k d ν r)
    (hσ : |σ| = 1) (hC : 1 ≤ C) (hz : z ∈ edgeStrip ℓ c μ D) :
    let ν' := stripTurn μ ν h
    let q := edgeTime c z
    IsGraphPoint C σ (guideField ξ U q).2 (guidePart ν' ξ U q) (guideSpeed ν' ξ q)
        (turnCoord (guideTurn ν' ξ q) (fderiv ℝ ξ q (0, 1))) → ∀ a b : ℂ,
      let ξ' (z : ℂ) : ℂ := ξ (edgeTime c z)
      let E (z : ℂ) := guideFrame σ ν' ξ U (edgeTime c z)
      let x := (z, ξ' z)
      let T : ℂ × ℂ := (1, fderiv ℝ ξ' z 1)
      let M := edgeLead σ c ν' ξ U z
      let l := ‖a‖ ^ 2 + turnSq (guideTurn ν' ξ q) (fderiv ℝ ξ' z a + E z b, 0)
      ‖(a, b)‖ ^ 2 ≤ 200 * C ^ 2 * l ∧ l ≤ 200 * C ^ 2 * ‖(a, b)‖ ^ 2 ∧
        E z (M * (I * b)) =
          (J x (0, E z b)).2 - fderiv ℝ ξ' z (J x (0, E z b)).1 - (J x T).1.re • E z b ∧
        M * (edgeSide σ c ν' ξ U z * b) = -(J x T).1.im • b ∧
        E z (edgeTerm σ c ν' ξ U J z b) = surfaceTerm J ξ' E z b := by
  intro ν' q G a b ξ' E x T M l
  have hq := N.edgeTime_mem hz
  have hn : 0 < (guideTurn ν' ξ q).im := N.im_turn_pos H hq
  have h1 (a : ℂ) := (N.fderiv_curve H hz a).2
  have h2 (a : ℂ × ℂ) : J x a = let y := lineTurn σ (guideTurn ν' ξ q) (turnFrame (guideTurn ν' ξ q)
      (guidePart ν' ξ U q), (guideField ξ U q).2) (c * a.1, a.2); (y.1 / c, y.2) := by
    rw [guidePart, turnFrame_turnCoord hn]
    exact N.turn_apply _ (N.mem _ _ hq) a
  obtain ⟨h3, h4⟩ := G.lineTurn_lead hσ hn N.scale_pos.ne' h1 h2 b
  obtain ⟨h5, h6⟩ := G.le_turnSq hn hC (by rw [abs_of_pos N.scale_pos]; exact N.scale_mem.2) h1 a b
  exact ⟨h5, h6, h3, h4, (congrArg (turnFrame _) (G.graphFrame_graphCoord' _)).trans
    (turnFrame_turnCoord hn _)⟩

/-- The curve of the guide continues the curve `X` in the page. In the coordinate `z` on its surface
the edge of the page is `re z = 0`. Then in the frame `E` of the normal planes the linearised
equation has a wall behind the edge. Over the page the frame and the term of order zero depend on
`X` only, and there is no wall at the ends of the lines. -/
theorem exists_isWallOperator_of_isGuide {σ K κ ℓ d w δ k : ℝ} (hσ : |σ| = 1) (hK : 1 ≤ K)
    (hκ : 0 ≤ κ) (hℓ : 0 < ℓ) (hd : 1 ≤ d) (hw : 0 < w) (hδ : 0 < δ) (hk : 0 < k)
    {ν : ℂ × ℝ → ℂ} {r : ℝ → ℝ} {X : ℂ → ℂ} (hν : ContDiffOn ℝ ∞ ν ({z | |z.im| < δ} ×ˢ univ))
    (hνw : ∀ z t, ν (z + w, t) = ν (z, t)) (hν0 : ∀ z t, |z.im| < δ → 0 < (ν (z, t)).im)
    (hν1 : ∀ z t, |z.im| < δ → t ≤ 1 / 8 → ν (z, t) = ν (z, 0))
    (hν2 : ∀ z t, |z.im| < δ → 1 ≤ t → ν (z, t) = k * Real.exp (-2 * t) * I)
    (hr : ContDiff ℝ ∞ r) (hr0 : ∀ t, 0 < r t) (hr1 : ∀ t ≤ d, r t = 1)
    (hr2 : ∀ t ≥ d + 1, deriv r t = r t) (hX : ContDiffOn ℝ ∞ X {z | z.re ∈ Ioo 0 ℓ})
    (hXK : ∀ z : ℂ, z.re ∈ Ioo 0 ℓ →
      |(X z).im| ≤ δ / 2 ∧ ‖fderiv ℝ X z‖ ≤ K * Real.exp (-κ * |z.im|)) :
    ∃ (K' : ℝ) (E₀ S₀ : ℂ → ℂ →L[ℝ] ℂ), 1 ≤ K' ∧ ContDiffOn ℝ ∞ E₀ {z | z.re ∈ Ioo 0 ℓ} ∧
      ContDiffOn ℝ ∞ S₀ {z | z.re ∈ Ioo 0 ℓ} ∧
      (∀ z : ℂ, z.re ∈ Ioo 0 ℓ → ∀ y : ℂ,
        E₀ z y = (√(ν (X z, 0)).im)⁻¹ • (y.re + y.im * ν (X z, 0) : ℂ)) ∧ ∃ μ₀ > 0, ∀ {μ c D η : ℝ}
      {h : ℝ → ℝ} {ξ : ℝ × ℝ → ℂ} {V U : ℝ × ℂ × ℝ → ℂ × ℝ} {W : Set (ℝ × ℂ × ℝ)}
      {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}, 0 < μ → μ ≤ μ₀ → c ∈ Icc (1 / 2) 1 → μ * (d + 2) < D →
      2 * K * μ < η → (∀ t, h t = μ ^ 2 * r ((D - t) / μ) ^ 2) →
      (∀ t ∈ Icc μ (D - μ * (d + 1)), h t = k * Real.exp (-2 * t / μ)) →
      let ν' := stripTurn μ ν h
      IsGuide σ K κ ℓ η μ d D ν' h ξ V →
      (∀ s, ∀ t ∈ Ioc (-ℓ) 0, ξ (s, t) = X ((μ - t + s * I) / c)) →
      -- the unit field near the curve
      IsOpen W → ContDiffOn ℝ ∞ U W →
      (∀ s, ∀ t ∈ Ioo (-c * (ℓ - 2 * μ)) D, (s, ξ (s, t), t) ∈ W) →
      (∀ x ∈ W, |x.2.1.im| < δ ∧
        U x = if x.2.2 ≤ 0 then (0, 1) else (√(turnSq (ν' x.2) (V x)))⁻¹ • V x) →
      -- the almost complex structure
      let f (x : ℂ × ℂ) : ℝ × ℂ × ℝ := (c * x.1.im, x.2, -c * x.1.re)
      ContDiffOn ℝ ∞ J (f ⁻¹' W) →
      (∀ x, f x ∈ W → ∀ a, J x a =
        let y := lineTurn σ (ν' (f x).2) (U (f x)) (c * a.1, a.2)
        (y.1 / c, y.2)) →
      let O : Set ℂ := {z | z.re ∈ Ioo (-D / c) (ℓ - 2 * μ)}
      let ξ' (z : ℂ) : ℂ := ξ (edgeTime c z)
      let E (z : ℂ) := guideFrame σ ν' ξ U (edgeTime c z)
      let m := edgeMass c d μ D ν' ξ U
      let c' := edgeShear c ν' ξ
      ∃ (B : Set ℝ) (A A' Q : ℂ → ℂ →L[ℝ] ℂ), ContDiffOn ℝ ∞ E O ∧
        (∀ (T : Set ℝ) (κ' : ℝ), (∀ x ∈ T, K' * Real.exp (-κ / 2 * |x|) ≤ κ') →
          IsWallOperator K' κ' ℓ (2 * μ) σ 1 (-1) {z | z ∈ O ∧ z.im ∈ T} B m c' A A' Q) ∧
        (∀ z ∈ O, (∃ φ : ℝ, 0 < φ ∧ E z 1 = φ) ∧
          (z.re < 0 → (z.re ∉ B → c / μ ≤ m z) ∧ |m z| ≤ K' / μ ∧ |c' z| ≤ K' / μ) ∧
          (0 < z.re → E z = E₀ (z + μ / c) ∧ Q z = S₀ (z + μ / c)) ∧
          (z.re < -(D - μ) / c → m z = 0 ∧ c' z = 0 ∧ Q z = 0 ∧
            ∀ b, A z b = I * b ∧ A' z b = σ * b ∧ E z b = b.re / μ + μ * b.im * I)) ∧
        ∀ z ∈ O, ∀ a b : ℂ,
          let x := (z, ξ' z)
          let T : ℂ × ℂ := (1, fderiv ℝ ξ' z 1)
          let π (y : ℂ × ℂ) : ℂ := y.2 - fderiv ℝ ξ' z y.1
          let l := ‖a‖ ^ 2 + turnSq (ν' (f x).2) (fderiv ℝ ξ' z a + E z b, 0)
          ‖(a, b)‖ ^ 2 ≤ K' * l ∧ l ≤ K' * ‖(a, b)‖ ^ 2 ∧
          E z (A z b) = π (J x (0, E z b)) - (J x T).1.re • E z b ∧
          A' z b = -(J x T).1.im • b ∧
          E z (Q z b) = π (fderiv ℝ J x (0, E z b) T + J x (0, fderiv ℝ E z 1 b)) -
            fderiv ℝ E z (J x T).1 b := by
  have H : IsSqueezedStrip w δ k d ν r :=
    ⟨hw, hδ, hk, hd, hν, hνw, hν0, hν1, hν2, hr, hr0, hr1, hr2⟩
  obtain ⟨P, μ₁, hP, hμ₁, h1⟩ := H.exists_isGraphPoint hσ hK hκ hℓ hXK
  obtain ⟨A, μ₂, hA, hμ₂, h2⟩ := H.exists_isWallOperator hσ hK hκ hℓ hX hXK
  obtain ⟨A', μ₃, hA', hμ₃, h6⟩ := H.exists_edgeMass_bounds (X := X) hσ hK hκ hℓ
  obtain ⟨h3, h4⟩ := H.contDiffOn_pageFrame (σ := σ) hX hXK
  refine ⟨A + A' + 200 * P ^ 2, pageFrame ν X, pageTerm σ ν X, by linarith [sq_nonneg P], h3, h4,
    fun z hz y => ?_, min μ₁ (min μ₂ (min (min 1 μ₃) (ℓ / 2))), by positivity,
    fun {μ c D η h ξ V U W J} hμ0 hμ hc hD hη hh hh' G hξ hW hU hWξ hWU hJ hJ' => ?_⟩
  · rw [pageFrame, turnFrame_apply, real_smul, ofReal_inv]
  obtain ⟨m1, m2, ⟨m3, m5⟩, m4⟩ : μ ≤ μ₁ ∧ μ ≤ μ₂ ∧ (μ ≤ 1 ∧ μ ≤ μ₃) ∧ μ ≤ ℓ / 2 := by
    simpa using hμ
  have N : IsEdgeField σ K κ ℓ η k d δ c μ D ν r h X ξ V U W J :=
    { isStripHeight := ⟨hμ0, m3, hD, hh, hh'⟩
      mul_lt := hη
      isGuide := G
      scale_mem := hc
      two_mul_le := by linarith
      curve_eq := hξ
      isOpen := hW
      contDiffOn_unit := hU
      mem := hWξ
      im_lt := fun x hx => (hWU x hx).1
      unit_eq := fun x hx => (hWU x hx).2
      contDiffOn_turn := hJ
      turn_apply := hJ' }
  have h5 := h1 N m1
  set ν' := stripTurn μ ν h
  refine ⟨edgeLayer c d μ D, fun z => .mul ℝ ℂ (edgeLead σ c ν' ξ U z * I),
    fun z => .mul ℝ ℂ (edgeLead σ c ν' ξ U z * edgeSide σ c ν' ξ U z), edgeTerm σ c ν' ξ U J,
    (N.contDiffOn_frame H hσ h5).1, fun T κ' => h2 N m2 T (A + A' + 200 * P ^ 2) κ' (by
      linarith [sq_nonneg P]),
    fun z hz => ⟨?_, fun hz' => ⟨fun hz'' => ?_, ?_⟩, fun hz' => ?_, fun hz' => ?_⟩,
    fun z hz a b => ?_⟩
  · have e1 : 0 < (guideTurn ν' ξ (edgeTime c z)).im := N.im_turn_pos H (N.edgeTime_mem hz)
    have e2 : 0 < (guideField ξ U (edgeTime c z)).2 := by linarith [(h5 z hz).mem.1]
    refine ⟨(√(guideTurn ν' ξ (edgeTime c z)).im)⁻¹ * (guideField ξ U (edgeTime c z)).2⁻¹,
      by positivity, ?_⟩
    simp [guideFrame, graphFrame_apply, turnFrame_apply, ← ofReal_inv]
  · exact (N.edgeMass_eq H (N.time_mem_of_notMem hz hz' hz'')).1.ge
  · obtain ⟨-, -, e1, e2, -⟩ := h6 N m5 z hz hz'
    have e3 : A' / μ ≤ (A + A' + 200 * P ^ 2) / μ := by
      gcongr
      linarith [sq_nonneg P]
    exact ⟨e1.trans e3, e2.trans e3⟩
  · rw [← ofReal_div]
    exact ⟨(N.guideFrame_page H hz hz'.le).1, N.edgeTerm_page H hz hz'⟩
  · have e1 : (edgeTime c z).2 ∈ Ioo (D - μ) D := by
      refine ⟨?_, (N.edgeTime_mem hz).2⟩
      rw [lt_div_iff₀ N.scale_pos] at hz'
      simp only [edgeTime]
      linarith
    obtain ⟨e2, e3⟩ := N.edgeMass_end H e1
    obtain ⟨e4, e5, e6⟩ := N.guideFrame_end H e1
    refine ⟨e2, e3, N.edgeTerm_end H hℓ hz e1, fun b => ⟨?_, ?_, e6 b⟩⟩
    · simp [edgeLead, e5, graphLead, ν']
    · simp [edgeLead, edgeSide, e4, e5, graphLead, graphSide, ν']
  · obtain ⟨e1, e2, e3, e4, e5⟩ := N.edge_equation H hσ hP hz (h5 z hz) a b
    have e6 : 0 < 200 * P ^ 2 := by positivity
    exact ⟨e1.trans (mul_le_mul_of_nonneg_right (by linarith) ((mul_nonneg_iff_of_pos_left e6).1
      ((sq_nonneg _).trans e1))), e2.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)),
      (congrArg _ (mul_assoc _ _ _)).trans e3, (mul_assoc _ _ _).trans e4, e5⟩

end SeibergWitten.HeegaardPlug
