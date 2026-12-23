/-
The term of order zero behind an edge is near that of a wall.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeTerm

/-!
# The wall behind an edge

In the frames of the normal planes the linearised equation of the surface behind an edge has large
coefficients. We show that they are those of a wall, up to a bounded error.

## Main definition

* `SeibergWitten.HeegaardPlug.edgeTerm`: the term of order zero.

## Main result

* `SeibergWitten.HeegaardPlug.IsSqueezedStrip.exists_edgeTerm_bound`
-/

open Complex Set Topology
open scoped ComplexConjugate

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The term of order zero in the linearised equation of the surface behind an edge. -/
def edgeTerm (σ c : ℝ) (ν : ℂ × ℝ → ℂ) (ξ : ℝ × ℝ → ℂ) (U : ℝ × ℂ × ℝ → ℂ × ℝ)
    (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  guideCoord σ ν ξ U (edgeTime c z) ∘L surfaceTerm J (fun z => ξ (edgeTime c z))
    (fun z => guideFrame σ ν ξ U (edgeTime c z)) z

namespace IsEdgeField

variable {σ K κ ℓ η k d δ w c μ D : ℝ} {ν : ℂ × ℝ → ℂ} {r h : ℝ → ℝ} {X : ℂ → ℂ} {ξ : ℝ × ℝ → ℂ}
  {V U : ℝ × ℂ × ℝ → ℂ × ℝ} {W : Set (ℝ × ℂ × ℝ)} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {z : ℂ}
  (N : IsEdgeField σ K κ ℓ η k d δ c μ D ν r h X ξ V U W J)

include N

theorem guideFrame_eq {q : ℝ × ℝ} (hq : q.2 ∈ Ioo 0 D) :
    guideFrame σ (stripTurn μ ν h) ξ U q = guideFrame σ (stripTurn μ ν h) ξ V q := by
  rw [guideFrame, guideFrame, N.guidePart_eq hq, N.guideField_eq hq]

/-- The derivative of the frame behind the edge. -/
theorem fderiv_guideFrame (hq : (edgeTime c z).2 ∈ Ioo 0 D)
    (hE : DifferentiableAt ℝ (fun z => guideFrame σ (stripTurn μ ν h) ξ U (edgeTime c z)) z)
    {e b L : ℂ} (h1 : HasDerivAt (fun s : ℝ => guideFrame σ (stripTurn μ ν h) ξ V
      (edgeTime c z + s • edgeTime c e) b) L 0) :
    fderiv ℝ (fun z => guideFrame σ (stripTurn μ ν h) ξ U (edgeTime c z)) z e b = L := by
  have h2 : HasDerivAt
      (fun s : ℝ => guideFrame σ (stripTurn μ ν h) ξ U (edgeTime c (z + s • e)) b) _ 0 :=
    HasDerivAt.clm_apply (hE.hasFDerivAt.hasLineDerivAt e) (hasDerivAt_const 0 b)
  have h3 (s : ℝ) : edgeTime c (z + s • e) = edgeTime c z + s • edgeTime c e := by
    simp [edgeTime]
    constructor <;> ring
  have h4 : ∀ᶠ s in 𝓝 (0 : ℝ), (edgeTime c z + s • edgeTime c e).2 ∈ Ioo 0 D :=
    (Continuous.tendsto' (f := fun s : ℝ => (edgeTime c z + s • edgeTime c e).2) (by fun_prop) 0 _
      (by simp)).eventually (isOpen_Ioo.mem_nhds hq)
  have h5 := h2.unique (h1.congr_of_eventuallyEq (h4.mono fun s hs => by
    beta_reduce
    rw [h3, N.guideFrame_eq hs]))
  simpa using h5

/-- The term of order zero behind the edge. -/
theorem edgeTerm_apply (H : IsSqueezedStrip w δ k d ν r) (hz : z ∈ edgeStrip ℓ c μ D)
    (hq : (edgeTime c z).2 ∈ Ioo 0 D) {b δ₁ δ₂ : ℂ} :
    let ν' := stripTurn μ ν h
    let q := edgeTime c z
    let n := guideTurn ν' ξ q
    let u := (guideField ξ V q).2
    let v := guidePart ν' ξ V q
    let x := guideSpeed ν' ξ q
    let y := turnCoord n (fderiv ℝ ξ q (0, 1))
    let e := turnFrame n (graphFrame u (graphShear σ u v x) b)
    let V' := fderiv ℝ V (q.1, ξ q, q.2) (0, e, 0)
    fderiv ℝ (fun z => guideFrame σ ν' ξ U (edgeTime c z)) z 1 b = turnFrame n δ₁ →
    fderiv ℝ (fun z => guideFrame σ ν' ξ U (edgeTime c z)) z I b = turnFrame n δ₂ →
    edgeTerm σ c ν' ξ U J z b = graphCoord u (graphShear σ u v x) (graphTurn σ u v x y δ₁ -
      (conj v * y).im * δ₁ + σ * (u + (conj v * y).re) * δ₂ + c * graphTerm σ u v x y
        (turnRate n (fderiv ℝ ν' (ξ q, q.2) (e, 0))) (turnCoord n V'.1) V'.2) := by
  intro ν' q n u v x y e V' h1 h2
  have hn : 0 < n.im := N.im_turn_pos H (N.edgeTime_mem hz)
  have h4 : guideFrame σ ν' ξ U q b = e := by rw [N.guideFrame_eq hq]; rfl
  have h5 : guidePart ν' ξ U q = v := N.guidePart_eq hq
  have h6 : guideField ξ U q = (turnFrame n v, u) := by
    rw [N.guideField_eq hq]
    exact Prod.ext (turnFrame_turnCoord hn _).symm rfl
  have h7 : fderiv ℝ U (q.1, ξ q, q.2) (0, e, 0) = (turnFrame n (turnCoord n V'.1), V'.2) := by
    rw [N.fderiv_unit H hq, turnFrame_turnCoord hn]
  rw [edgeTerm, guideCoord, N.guideField_eq hq, h5]
  exact congrArg (graphCoord u (graphShear σ u v x)) (N.turnCoord_surfaceTerm H hz h4 h6 h7 h1 h2)

end IsEdgeField

variable {σ K κ ℓ k d δ w : ℝ} {ν : ℂ × ℝ → ℂ} {r : ℝ → ℝ} {X : ℂ → ℂ}

theorem norm_sub_wall_le (L : ℂ →L[ℝ] ℂ) (a : ℂ) (m c C : ℝ)
    (h : ∀ b, b = 1 ∨ b = I → ‖a * L b - (c * (b - conj b) - m * I * conj b)‖ ≤ C) (b : ℂ) :
    ‖a * L b - (c * (b - conj b) - m * I * conj b)‖ ≤ 2 * C * ‖b‖ := by
  have h1 : a * L b - (c * (b - conj b) - m * I * conj b) =
      b.re * (a * L 1 - (c * (1 - conj 1) - m * I * conj 1)) +
        b.im * (a * L I - (c * (I - conj I) - m * I * conj I)) := by
    have h2 : conj b = b.re - b.im * I := by apply Complex.ext <;> simp
    rw [map_eq_re_im L b, h2, map_one (starRingEnd ℂ), conj_I]
    nth_rw 3 [← re_add_im b]
    ring
  rw [h1]
  refine (norm_add_le_of_le (norm_mul_le_of_le ((norm_real _).trans_le (abs_re_le_norm b))
    (h 1 (.inl rfl))) (norm_mul_le_of_le ((norm_real _).trans_le (abs_im_le_norm b))
      (h I (.inr rfl)))).trans_eq (by ring)

/-- Behind the edge the linearised equation has a wall. -/
theorem IsSqueezedStrip.exists_edgeTerm_bound (H : IsSqueezedStrip w δ k d ν r) (hσ : |σ| = 1)
    (hK : 1 ≤ K) (hκ : 0 ≤ κ) (hℓ : 0 < ℓ) (hX : ∀ z : ℂ, z.re ∈ Ioo 0 ℓ →
      |(X z).im| ≤ δ / 2 ∧ ‖fderiv ℝ X z‖ ≤ K * Real.exp (-κ * |z.im|)) (B : ℝ) :
    ∃ C μ₀, 1 ≤ C ∧ 0 < μ₀ ∧ ∀ {η c μ D : ℝ} {h : ℝ → ℝ} {ξ : ℝ × ℝ → ℂ}
      {V U : ℝ × ℂ × ℝ → ℂ × ℝ} {W : Set (ℝ × ℂ × ℝ)} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ},
      IsEdgeField σ K κ ℓ η k d δ c μ D ν r h X ξ V U W J → μ ≤ μ₀ → ∀ z ∈ edgeStrip ℓ c μ D,
      z.re < 0 →
      let ν' := stripTurn μ ν h
      let q := edgeTime c z
      let u := (guideField ξ V q).2
      let g := turnRate (guideTurn ν' ξ q) (fderiv ℝ ν' (ξ q, q.2) (fderiv ℝ ξ q (0, -c), -c))
      let u' := (fderiv ℝ V (q.1, ξ q, q.2) (0, fderiv ℝ ξ q (0, -c), -c)).2
      ∀ m c' : ℝ, |m - (g.im / 2 + u' / u)| ≤ B → |2 * c' - g.re| ≤ B → ∀ b,
        ‖(graphLead σ (guidePart ν' ξ V q) (guideSpeed ν' ξ q))⁻¹ * edgeTerm σ c ν' ξ U J z b -
          (c' * (b - conj b) - m * I * conj b)‖ ≤ C * ‖b‖ := by
  obtain ⟨A, μ₁, hA, hμ₁, h1⟩ := H.exists_curve_bounds (ℓ := ℓ) hσ hK hκ
  obtain ⟨P, μ₂, hP, hμ₂, h2⟩ := H.exists_isGraphPoint_guide hσ hK hκ hℓ
  obtain ⟨F, μ₃, hF, hμ₃, h3⟩ := H.exists_frame_bounds hσ hK hκ hℓ
  obtain ⟨T, μ₄, hT, hμ₄, h4⟩ := H.exists_term_bounds hσ hK hκ hℓ
  obtain ⟨P', μ₅, hP', hμ₅, h5⟩ := H.exists_isGraphPoint hσ hK hκ hℓ hX
  obtain ⟨S, hS, hS1, hS2, hS3, hS4, hS5⟩ : ∃ S, 1 ≤ S ∧ 2 * F * A ≤ S ∧ P ≤ S ∧ 22 * F + T ≤ S ∧
      B ≤ S ∧ 2 * F ≤ S := by
    refine ⟨2 * F * A + P + (22 * F + T) + |B|, ?_⟩
    have : 0 ≤ 2 * F * A := by positivity
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [le_abs_self B, abs_nonneg B]
  refine ⟨2 * (20 * S ^ 2), min μ₁ (min μ₂ (min μ₃ (min μ₄ μ₅))),
    by linarith [one_le_pow₀ hS (n := 2)], by positivity,
    fun {η c μ D h ξ V U W J} N hμ z hz hz0 => ?_⟩
  obtain ⟨m1, m2, m3, m4, m5⟩ : μ ≤ μ₁ ∧ μ ≤ μ₂ ∧ μ ≤ μ₃ ∧ μ ≤ μ₄ ∧ μ ≤ μ₅ := by simpa using hμ
  have hc := N.scale_pos
  have hG := N.toIsSqueezedGuide
  have hμ0 := hG.isStripHeight.pos
  intro ν' q u g u' m c' hm hc'
  have hq : q.2 ∈ Ioo 0 D := N.edgeTime_mem_pos hz hz0
  refine norm_sub_wall_le _ _ m c' (20 * S ^ 2) fun b hb => ?_
  obtain ⟨-, -, -, -, -, -, -, a2⟩ := h1 hG m1 q hq
  obtain ⟨b1, b2, b3, b4, b5⟩ := h2 hG m2 q hq
  obtain ⟨ζ₁, c1, -, c2, c3, c4, c5⟩ := h3 hG m3 q hq (0, -c) (by simp) (by
    simpa [abs_of_pos hc] using N.scale_mem.2)
  obtain ⟨ζ₂, d1, -, d2, d3, d4, -⟩ := h3 hG m3 q hq (c, 0) (by
    simpa [abs_of_pos hc] using N.scale_mem.2) (by simp)
  have e1 := h4 hG m4 q hq
  have hE : DifferentiableAt ℝ (fun z => guideFrame σ ν' ξ U (edgeTime c z)) z :=
    ((N.contDiffOn_frame H hσ (h5 N m5)).1.contDiffAt ((isOpen_edgeStrip ℓ c μ D).mem_nhds
      hz)).differentiableAt (by simp)
  have i1 : edgeTime c 1 = (0, -c) := by simp [edgeTime]
  have i2 : edgeTime c I = (c, 0) := by simp [edgeTime]
  have f1 := N.fderiv_guideFrame hq hE (e := 1) (by rw [i1]; exact c1 b)
  have f2 := N.fderiv_guideFrame hq hE (e := I) (by rw [i2]; exact d1 b)
  obtain ⟨t, ht⟩ : ∃ t : ℂ → ℂ, ∀ b, t b =
      let n := guideTurn ν' ξ q
      let v := guidePart ν' ξ V q
      let x := guideSpeed ν' ξ q
      let e := turnFrame n (graphFrame u (graphShear σ u v x) b)
      let V' := fderiv ℝ V (q.1, ξ q, q.2)
      c * graphTerm σ u v x (turnCoord n (fderiv ℝ ξ q (0, 1)))
        (turnRate n (fderiv ℝ ν' (ξ q, q.2) (e, 0))) (turnCoord n (V' (0, e, 0)).1)
        (V' (0, e, 0)).2 := ⟨_, fun b => rfl⟩
  have f3 := N.edgeTerm_apply H hz hq f1 f2
  have f4 := ht b
  dsimp only at f3 f4
  rw [← f4] at f3
  have i3 : u' = -c * (fderiv ℝ V (q.1, ξ q, q.2) (0, fderiv ℝ ξ q (0, 1), 1)).2 := by
    have i4 : fderiv ℝ ξ q (0, -c) = -c • fderiv ℝ ξ q (0, 1) := by rw [← map_smul]; simp
    have i5 : ((0 : ℝ), fderiv ℝ ξ q (0, -c), -c) =
        -c • ((0 : ℝ), fderiv ℝ ξ q (0, 1), (1 : ℝ)) := by
      rw [i4]
      simp
    simp only [u', i5, map_smul, Prod.smul_snd, smul_eq_mul]
  have i6 : c ≤ 1 := N.scale_mem.2
  have i7 : 1 + |-c| / μ ≤ 2 / μ := by
    rw [abs_neg, abs_of_pos hc, le_div_iff₀ hμ0, add_mul, div_mul_cancel₀ _ hμ0.ne']
    linarith [hG.isStripHeight.le_one]
  have i10 : F * (2 / μ) ≤ S / μ := by
    rw [mul_div_assoc', mul_comm F]
    gcongr
  have i8 : |u'| ≤ S / μ := by
    refine (c2.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))).trans i10
    split_ifs
    · rw [le_div_iff₀ hμ0]
      linarith [hG.isStripHeight.le_one]
    · exact i7
  have i9 : ‖g‖ ≤ S / μ := (c4.trans (by gcongr)).trans i10
  have i11 : |g.re * (u - 1)| ≤ S := by
    obtain ht | ht := le_or_gt q.2 (D - μ * d)
    · rw [abs_mul]
      calc _ ≤ F * (2 / μ) * (A * μ) := by
            gcongr
            exacts [(abs_re_le_norm g).trans (c4.trans (by gcongr)), (a2 ht).2]
        _ = 2 * F * A := by field_simp
        _ ≤ _ := hS1
    · rw [show g = 0 from c5 ht, zero_re, zero_mul, abs_zero]
      linarith
  have i12 (b : ℂ) (hb : b = 1 ∨ b = I) : ‖t b + (b.im * (u' / u ^ 2) : ℝ)‖ ≤ T := by
    have i13 := norm_mul_le_of_le ((norm_real c).trans_le ((abs_of_pos hc).trans_le i6)) (e1 b hb)
    rw [one_mul] at i13
    have i14 (G : ℂ) (l : ℝ) : c * G + (b.im * (-c * l / u ^ 2) : ℝ) =
        c * (G - (b.im * (l / u ^ 2) : ℝ)) := by
      push_cast
      ring
    rw [ht, i3]
    exact (congrArg norm (i14 _ _)).trans_le i13
  rw [abs_zero, zero_div, add_zero, mul_one] at d4
  rw [abs_zero, zero_div, add_zero, ite_self, mul_one] at d2
  rw [f3]
  exact b1.norm_sub_wall_le hσ hS (by linarith : 0 ≤ F) hS3 hμ0 b2 b3 (b4.trans (by gcongr))
    (b5.trans (by gcongr)) i9 i8 (c3.trans (by linarith)) i11 d4 d2 d3 i12 (hm.trans hS4)
      (hc'.trans hS4) hb

end SeibergWitten.HeegaardPlug
