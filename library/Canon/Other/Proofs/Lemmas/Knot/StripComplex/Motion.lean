import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.DirectedMotion
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.NormalAngle
import Canon.Other.Proofs.Lemmas.Knot.StripComplex.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Moving two thin strips with a link

Closed curves move with a unit direction along which nearby points are separated in proportion to
their parameters, and with it move a unit normal and two angles, `β` and `β - ρ`. The two fields of
spokes at these angles, of a length that is small against a fine mesh, make two strips along the
chord polygons which form a straight complex at every time. They share exactly the spokes where `ρ`
is a whole number of turns; when this happens only at even nodes, at times not depending on the
motion, a piecewise affine homeomorphism of space carries the strips along.

## Main definitions

* `Canon.IsSpokeField`: the data, along a `Canon.IsDirectedMotion`.
* `Canon.sampled`, `Canon.stripSpokes`, `Canon.sharedNodes`: their values at the nodes.
* `Canon.nodeSpokes`, `Canon.IsNodeAngles`: angles and lengths given node by node.

## Main results

* `Canon.IsDirectedMotion.exists_eventually_isStripLayout`: angles turning by less than a right
  angle from node to node give straight strips, uniformly.
* `Canon.IsSpokeField.exists_eventually_isStraightComplex`: the strips are straight.
* `Canon.IsSpokeField.exists_eventually_complexCarries`: they are carried by a homeomorphism of
  space.
-/

noncomputable section

open Set Filter Function Real
open scoped Topology RealInnerProductSpace

namespace Canon

/-- Euclidean three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The inner product of two turned normals is the cosine of the angle between them. -/
theorem inner_angleField_angleField {n v : Space} (hv : ‖v‖ = 1) (hn1 : ‖n‖ = 1)
    (hn : ⟪v, n⟫ = 0) (a b : ℝ) :
    ⟪angleField n v a, angleField n v b⟫ = cos (a - b) := by
  obtain ⟨c0, c1, c2⟩ := normalVector_apply v n
  have hv' := inner_self_eq_one hv
  have hn' := inner_self_eq_one hn1
  rw [inner_eq_sum] at hn
  simp only [inner_eq_sum, angleField_apply, c0, c1, c2, cos_sub]
  linear_combination (cos a * cos b +
    sin a * sin b * (v 0 * v 0 + v 1 * v 1 + v 2 * v 2)) * hn' + sin a * sin b * hv' -
    sin a * sin b * (v 0 * n 0 + v 1 * n 1 + v 2 * n 2) * hn

/-- The difference of two turned normals is at right angles to the normal between them. -/
theorem angleField_sub_angleField (n v : Space) (β ρ : ℝ) :
    angleField n v β - angleField n v (β - ρ) =
      (2 * sin (ρ / 2)) • angleField n v (β - ρ / 2 + π / 2) := by
  simp only [angleField, cos_add_pi_div_two, sin_add_pi_div_two, smul_add, smul_smul,
    neg_smul]
  rw [add_sub_add_comm, ← sub_smul, ← sub_smul, cos_sub_cos, sin_sub_sin,
    show (β + (β - ρ)) / 2 = β - ρ / 2 by ring, show (β - (β - ρ)) / 2 = ρ / 2 by ring]
  module

/-- A continuous family whose differences repeat with period one is uniformly continuous along
the curves, uniformly in time. -/
theorem exists_forall_dist_lt_of_shift {X : Type*} [PseudoMetricSpace X] {G : ℝ → ℝ → X}
    (hG : Continuous (uncurry G))
    (hshift : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, dist (G u (s + 1)) (G u (t + 1)) = dist (G u s) (G u t))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, |t - s| < η → dist (G u s) (G u t) < ε := by
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.1
    (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := (-1 : ℝ)) (b := 2))).uniformContinuousOn_of_continuous hG.continuousOn)
    ε hε
  refine ⟨min η 1, lt_min hη one_pos, fun u hu s t hst => ?_⟩
  have hper : Periodic (fun x => dist (G u x) (G u (x + (t - s)))) 1 := fun x => by
    simp only [add_right_comm x 1 (t - s), hshift u hu]
  have e := hper.sub_int_mul_eq (x := s) ⌊s⌋
  simp only [mul_one, add_sub_cancel] at e
  rw [← e]
  have h0 := Int.fract_nonneg s
  have h1 := Int.fract_lt_one s
  rw [Int.fract] at h0 h1
  have hd := abs_lt.1 (hst.trans_le (min_le_right _ _))
  refine huc (u, s - ⌊s⌋) ⟨hu, by linarith, by linarith⟩ (u, s - ⌊s⌋ + (t - s))
    ⟨hu, by linarith, by linarith⟩ ?_
  rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _), sub_add_cancel_left,
    abs_neg]
  exact hst.trans_le (min_le_left _ _)

/-- A half angle whose sine vanishes only at even nodes has sines of one sign at two neighbouring
nodes. -/
theorem mul_sin_nonneg {f : ℝ → ℝ} (hf : Continuous f) {N : ℕ} (hN : 0 < (N : ℝ))
    (hnodes : ∀ x, sin (f x / 2) = 0 → ∃ k : ℤ, x = 2 * k / N) {o e : ℤ}
    (hoe : e - o = 1 ∨ e - o = -1) :
    0 ≤ sin (f (o / N) / 2) * sin (f (e / N) / 2) := by
  wlog hlt : o < e generalizing o e
  · rw [mul_comm]
    exact this (by omega) (by omega)
  by_contra hneg
  push Not at hneg
  have hcont : Continuous fun x => sin (f x / 2) := continuous_sin.comp (hf.div_const 2)
  have hle : (o : ℝ) / N ≤ e / N := by gcongr
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ Ioo ((o : ℝ) / N) (e / N), sin (f x / 2) = 0 := by
    rcases mul_neg_iff.1 hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact intermediate_value_Ioo' hle hcont.continuousOn ⟨h2, h1⟩
    · exact intermediate_value_Ioo hle hcont.continuousOn ⟨h1, h2⟩
  obtain ⟨m, rfl⟩ := hnodes x hx0
  rw [mem_Ioo, div_lt_div_iff_of_pos_right hN, div_lt_div_iff_of_pos_right hN] at hx
  have h1 : o < 2 * m := by exact_mod_cast hx.1
  have h2 : 2 * m < e := by exact_mod_cast hx.2
  omega

variable {ι : Type*}

/-- Along a directed motion, a unit normal `n`, two angles `β` and `β - ρ` that grow by whole
turns in a period and a positive length `ℓ`, all continuous. -/
structure IsSpokeField (H v n : ℝ → ι → ℝ → Space) (β ρ ℓ : ℝ → ι → ℝ → ℝ) : Prop
    extends IsDirectedMotion H v where
  continuous_normal : ∀ i, Continuous fun z : ℝ × ℝ => n z.1 i z.2
  periodic_normal : ∀ u i, Periodic (n u i) 1
  normal : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, ‖n u i s‖ = 1 ∧ ⟪v u i s, n u i s⟫ = 0
  continuous_angle : ∀ i, Continuous (fun z : ℝ × ℝ => β z.1 i z.2) ∧
    Continuous (fun z : ℝ × ℝ => ρ z.1 i z.2)
  shift : ∀ u i, ∃ k l : ℤ, ∀ s, β u i (s + 1) = β u i s + 2 * π * k ∧
    ρ u i (s + 1) = ρ u i s + 2 * π * l
  continuous_length : ∀ i, Continuous fun z : ℝ × ℝ => ℓ z.1 i z.2
  periodic_length : ∀ u i, Periodic (ℓ u i) 1
  length_pos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, 0 < ℓ u i s

/-- The values of closed curves at the multiples of `1 / N`. -/
def sampled {E : Type*} (N : ℕ) (γ : ι → ℝ → E) (i : ι) (k : ℤ) : E := γ i (k / N)


/-- The nodes at which the two strips share their spokes. -/
def sharedNodes [Fintype ι] (N : ℕ) (ρ : ι → ℝ → ℝ) : Finset (ι × Fin N) :=
  Finset.univ.filter fun x => sin (ρ x.1 ((x.2 : ℕ) / N) / 2) = 0

/-- Far apart nodes of a directed motion are apart, uniformly. -/
theorem IsDirectedMotion.exists_apart [Finite ι] {H v : ℝ → ι → ℝ → Space}
    (h : IsDirectedMotion H v) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, ‖H u i s - H u j t‖ < δ →
      i = j ∧ ∃ k : ℤ, |t - s - k| < r := by
  have key : ∀ i j, ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖H u i s - H u j t‖ < δ → i = j ∧ ∃ k : ℤ, |t - s - k| < r := fun i j => by
    let K := (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩
      {z : ℝ × ℝ × ℝ | i = j → ∀ k : ℤ, r ≤ |z.2.2 - z.2.1 - k|}
    have hK : IsCompact K := by
      refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right ?_
      rcases eq_or_ne i j with rfl | hij
      · simp only [true_implies, ofPred_forall]
        exact isClosed_iInter fun k => isClosed_le continuous_const
          (((continuous_snd.comp continuous_snd).sub
            (continuous_fst.comp continuous_snd)).sub continuous_const).abs
      · simp [hij]
    have c₁ : Continuous fun z : ℝ × ℝ × ℝ => H z.1 i z.2.1 :=
      (h.continuous i).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have c₂ : Continuous fun z : ℝ × ℝ × ℝ => H z.1 j z.2.2 :=
      (h.continuous j).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    have hpos : ∀ z ∈ K, 0 < ‖H z.1 i z.2.1 - H z.1 j z.2.2‖ := by
      intro z hz
      refine norm_pos_iff.2 (sub_ne_zero.2 fun e => ?_)
      obtain ⟨hij, k, hk⟩ := h.injective z.1 hz.1.1 i j _ _ e
      have := hz.2 hij k
      rw [hk, add_sub_cancel_left, sub_self, abs_zero] at this
      linarith
    obtain ⟨δ, hδ, hmin⟩ := hK.exists_forall_le' (a := (0 : ℝ))
      (f := fun z : ℝ × ℝ × ℝ => ‖H z.1 i z.2.1 - H z.1 j z.2.2‖) (c₁.sub c₂).norm.continuousOn
      hpos
    refine ⟨δ, hδ, fun u hu s hs t ht hlt => ?_⟩
    by_contra hcon
    push Not at hcon
    exact (hmin (u, s, t) ⟨⟨hu, hs, ht⟩, hcon⟩).not_gt hlt
  choose δ hδ hd using key
  obtain ⟨δ₀, hle⟩ : ∃ δ₀, 0 < δ₀ ∧ ∀ z : ι × ι, δ₀ ≤ δ z.1 z.2 := by
    have := Fintype.ofFinite ι
    rcases isEmpty_or_nonempty (ι × ι) with h0 | h0
    · exact ⟨1, one_pos, fun z => isEmptyElim z⟩
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty fun z : ι × ι => δ z.1 z.2,
        (Finset.lt_inf'_iff _).2 fun z _ => hδ _ _, fun z => Finset.inf'_le _ (Finset.mem_univ z)⟩
  refine ⟨δ₀, hle.1, fun u hu i j s t hlt => ?_⟩
  have hs : H u i (Int.fract s) = H u i s := by
    rw [Int.fract, ← mul_one (⌊s⌋ : ℝ)]
    exact (h.periodic u i).sub_int_mul_eq _
  have ht : H u j (Int.fract t) = H u j t := by
    rw [Int.fract, ← mul_one (⌊t⌋ : ℝ)]
    exact (h.periodic u j).sub_int_mul_eq _
  obtain ⟨hij, k, hk⟩ := hd i j u hu (Int.fract s) ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
    (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    (by rw [hs, ht]; exact hlt.trans_le (hle.2 (i, j)))
  refine ⟨hij, k + ⌊t⌋ - ⌊s⌋, ?_⟩
  convert hk using 2
  simp only [Int.fract]
  push_cast
  ring

/-- Spokes at the ends of an edge whose angles differ by less than a right angle, in frames that
hardly differ, and that are in the same order are ordered alike around the edge. -/
theorem isOrdered_angleField {d v₀ v₁ n₀ n₁ : Space}
    {β₀ β₁ ρ₀ ρ₁ a₀ a₁ q C γ ε L : ℝ} (hq : 0 < q)
    (hv₀ : ‖v₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hn₀ : ‖n₀‖ = 1 ∧ ⟪v₀, n₀⟫ = 0)
    (hn₁ : ‖n₁‖ = 1 ∧ ⟪v₁, n₁⟫ = 0) (hd₀ : q ≤ |⟪v₀, d⟫|) (hd₁ : q ≤ |⟪v₁, d⟫|)
    (hC : ‖d‖ ≤ C * q) (hγ : γ ≤ 1) (hε : 2 * (C * ε) ≤ γ) (hdv : ‖v₀ - v₁‖ ≤ ε)
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hL : a₀ ≤ L) (hsmall : 4 * (1 + C) * L < γ * q)
    (hB : γ ≤ ⟪angleField n₀ v₀ β₀, angleField n₁ v₁ β₁⟫)
    (hW : γ ≤ ⟪angleField n₀ v₀ (β₀ - ρ₀), angleField n₁ v₁ (β₁ - ρ₁)⟫)
    (hj : γ ≤ ⟪angleField n₀ v₀ (β₀ - ρ₀ / 2 + π / 2),
      angleField n₁ v₁ (β₁ - ρ₁ / 2 + π / 2)⟫)
    (hσ : 0 ≤ sin (ρ₀ / 2) * sin (ρ₁ / 2)) :
    StripEdge.IsOrdered d v₀ v₁ (fun c => a₀ • angleField n₀ v₀ (bif c then β₀ - ρ₀ else β₀))
      (fun c => a₁ • angleField n₁ v₁ (bif c then β₁ - ρ₁ else β₁)) (γ / (2 * (1 + C))) L q := by
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg d).trans hC) hq
  set K := 1 + C
  have hK : 0 < K := by linarith
  -- the form agreeing with `⟪x, ·⟫` on the plane orthogonal to `y` and vanishing on the edge
  let form : Space → Space → Space := fun x y => K⁻¹ • (x - (⟪x, d⟫ / ⟪y, d⟫) • y)
  have hform : ∀ x y : Space, ‖x‖ = 1 → ‖y‖ = 1 → q ≤ |⟪y, d⟫| →
      ‖form x y‖ ≤ 1 ∧ ⟪form x y, d⟫ = 0 ∧ (∀ z, ⟪y, z⟫ = 0 → ⟪form x y, z⟫ = K⁻¹ * ⟪x, z⟫) ∧
      ∀ z, |⟪y, z⟫| ≤ ε → K⁻¹ * (⟪x, z⟫ - C * ε) ≤ ⟪form x y, z⟫ := fun x y hx hy hy' => by
    have hne : ⟪y, d⟫ ≠ 0 := abs_pos.1 (hq.trans_le hy')
    have hx' : |⟪x, d⟫ / ⟪y, d⟫| ≤ C := by
      rw [abs_div, div_le_iff₀ (hq.trans_le hy')]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hx, one_mul]
      exact hC.trans (mul_le_mul_of_nonneg_left hy' hC0)
    refine ⟨?_, ?_, fun z hz => ?_, fun z hz => ?_⟩
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg hK.le, inv_mul_le_one₀ hK]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, hx, hy, mul_one, Real.norm_eq_abs]
      linarith
    · simp [form, inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ hne]
    · simp [form, inner_sub_left, real_inner_smul_left, hz]
    · simp only [form, inner_sub_left, real_inner_smul_left]
      refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) (inv_nonneg.2 hK.le)
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul hx' hz (abs_nonneg _) hC0
  have hang₀ : ∀ b, ‖angleField n₀ v₀ b‖ = 1 ∧ ⟪v₀, angleField n₀ v₀ b⟫ = 0 := fun b =>
    ⟨norm_angleField hv₀ hn₀.1 hn₀.2 b, inner_angleField hn₀.2 b⟩
  have hang₁ : ∀ b, ‖angleField n₁ v₁ b‖ = 1 ∧ ⟪v₁, angleField n₁ v₁ b⟫ = 0 := fun b =>
    ⟨norm_angleField hv₁ hn₁.1 hn₁.2 b, inner_angleField hn₁.2 b⟩
  refine ⟨hq, ⟨hv₀, hv₁⟩, ⟨hd₀, hd₁⟩, fun c => ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun c => ?_, fun c => ⟨?_, ?_⟩,
    ⟨?_, ?_⟩, fun b c => ?_, ?_⟩
  · simp [inner_smul_right, (hang₀ _).2]
  · simp [inner_smul_right, (hang₁ _).2]
  · simp [norm_smul, (hang₀ _).1]
  · simp [norm_smul, (hang₁ _).1]
  · simpa [norm_smul, (hang₀ _).1, abs_of_pos ha₀] using hL
  · exact smul_ne_zero ha₀.ne' fun h => by simpa [h] using (hang₀ (bif c then β₀ - ρ₀ else β₀)).1
  · exact smul_ne_zero ha₁.ne' fun h => by simpa [h] using (hang₁ (bif c then β₁ - ρ₁ else β₁)).1
  · rw [show γ / (2 * K) * q = γ * q / (2 * K) by ring, lt_div_iff₀ (by positivity)]
    linarith
  · rw [div_le_one (by positivity)]
    linarith
  · set W₀ := angleField n₀ v₀ (bif c then β₀ - ρ₀ else β₀)
    set W₁ := angleField n₁ v₁ (bif c then β₁ - ρ₁ else β₁)
    have hWW : γ ≤ ⟪W₀, W₁⟫ := by cases c <;> assumption
    obtain ⟨h1, h2, h3, h4⟩ := hform W₀ v₀ (hang₀ _).1 hv₀ hd₀
    refine ⟨_, h1, h2, ?_, ?_, ?_⟩
    · rw [h3 _ (by rw [inner_smul_right]; exact mul_eq_zero_of_right _ (hang₀ _).2),
        h3 _ (by rw [inner_smul_right]; exact mul_eq_zero_of_right _ (hang₀ _).2)]
      simp only [inner_smul_right, real_inner_self_eq_norm_sq, (hang₀ _).1, one_pow, W₀]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ ha₀.le) (inv_nonneg.2 hK.le)
      refine (real_inner_le_norm _ _).trans ?_
      rw [(hang₀ _).1, (hang₀ _).1, one_mul]
    · rw [h3 _ (by rw [inner_smul_right]; exact mul_eq_zero_of_right _ (hang₀ _).2)]
      simp only [inner_smul_right, W₀, real_inner_self_eq_norm_sq, (hang₀ _).1]
      positivity
    · have hz : |⟪v₀, W₁⟫| ≤ ε := by
        have := abs_real_inner_le_norm (v₀ - v₁) W₁
        rw [inner_sub_left, (hang₁ _).2, sub_zero, (hang₁ _).1, mul_one] at this
        exact this.trans hdv
      rw [norm_smul, (hang₁ _).1, mul_one, Real.norm_of_nonneg ha₁.le, inner_smul_right, mul_comm]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (h4 W₁ hz)) ha₁.le
      rw [show γ / (2 * K) = K⁻¹ * (γ / 2) by rw [inv_mul_eq_div, div_div]]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hK.le)
      linarith
  · obtain ⟨e, he, he₀, he₁⟩ : ∃ e : ℝ, |e| = 1 ∧ e * sin (ρ₀ / 2) = |sin (ρ₀ / 2)| ∧
        0 ≤ e * sin (ρ₁ / 2) := by
      rcases lt_trichotomy (sin (ρ₀ / 2)) 0 with h | h | h
      · exact ⟨-1, by simp, by rw [abs_of_neg h, neg_one_mul], by nlinarith⟩
      · rcases le_total 0 (sin (ρ₁ / 2)) with h' | h'
        · exact ⟨1, by simp, by simp [h], by simpa using h'⟩
        · exact ⟨-1, by simp, by simp [h], by simpa using h'⟩
      · exact ⟨1, by simp, by rw [abs_of_pos h, one_mul], by nlinarith⟩
    set j₀ := angleField n₀ v₀ (β₀ - ρ₀ / 2 + π / 2)
    set j₁ := angleField n₁ v₁ (β₁ - ρ₁ / 2 + π / 2)
    obtain ⟨h1, h2, h3, h4⟩ := hform j₁ v₁ (hang₁ _).1 hv₁ hd₁
    refine ⟨e • form j₁ v₁, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [norm_smul, he] using h1
    · simp [real_inner_smul_left, h2]
    · have hz : |⟪v₁, j₀⟫| ≤ ε := by
        have := abs_real_inner_le_norm (v₁ - v₀) j₀
        rw [inner_sub_left, (hang₀ _).2, sub_zero, (hang₀ _).1, mul_one, norm_sub_rev] at this
        exact this.trans hdv
      have hkey : γ / (2 * K) ≤ ⟪form j₁ v₁, j₀⟫ := by
        refine le_trans ?_ (h4 j₀ hz)
        rw [show γ / (2 * K) = K⁻¹ * (γ / 2) by rw [inv_mul_eq_div, div_div]]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hK.le)
        rw [real_inner_comm j₀ j₁]
        linarith
      simp only [cond_false, cond_true, ← smul_sub, angleField_sub_angleField, norm_smul,
        inner_smul_right, real_inner_smul_left, Real.norm_eq_abs, (hang₀ _).1, abs_mul, abs_two,
        abs_of_pos ha₀, mul_one]
      rw [show a₀ * (2 * sin (ρ₀ / 2) * (e * ⟪form j₁ v₁, j₀⟫)) =
          (a₀ * (2 * (e * sin (ρ₀ / 2)))) * ⟪form j₁ v₁, j₀⟫ by ring, he₀, mul_comm (γ / (2 * K))]
      exact mul_le_mul_of_nonneg_left hkey (by positivity)
    all_goals
      simp only [cond_false, cond_true, real_inner_smul_left, inner_smul_right]
      rw [h3 _ (hang₁ _).2, inner_angleField_angleField hv₁ hn₁.1 hn₁.2]
    · rw [show β₁ - ρ₁ / 2 + π / 2 - β₁ = π / 2 - ρ₁ / 2 by ring, cos_pi_div_two_sub,
        show a₁ * (e * (K⁻¹ * sin (ρ₁ / 2))) = (a₁ * K⁻¹) * (e * sin (ρ₁ / 2)) by ring]
      exact mul_nonneg (by positivity) he₁
    · rw [show β₁ - ρ₁ / 2 + π / 2 - (β₁ - ρ₁) = ρ₁ / 2 + π / 2 by ring, cos_add_pi_div_two,
        show a₁ * (e * (K⁻¹ * -sin (ρ₁ / 2))) = -((a₁ * K⁻¹) * (e * sin (ρ₁ / 2))) by ring,
        neg_nonpos]
      exact mul_nonneg (by positivity) he₁

/-- A closed curve sampled at the multiples of `1 / N` repeats after `N` steps. -/
theorem periodic_sampled {E : Type*} {N : ℕ} (hN : N ≠ 0) {γ : ι → ℝ → E}
    (hγ : ∀ i, Periodic (γ i) 1) (i : ι) : Periodic (sampled N γ i) (N : ℤ) := fun k => by
  rw [sampled, sampled, Int.cast_add, Int.cast_natCast, add_div, div_self (Nat.cast_ne_zero.2 hN)]
  exact hγ i _

/-- The direction separates nodes that are near in the mesh by at least one step. -/
theorem div_le_inner_sampled {v₀ : Space} {γ : ℝ → Space} {c : ℝ} (hc : 0 ≤ c) {N : ℕ}
    (hN : 0 < (N : ℝ)) {k m : ℤ} (hne : m ≠ k)
    (h : c * ((m : ℝ) / N - k / N) ^ 2 ≤ ((m : ℝ) / N - k / N) * ⟪v₀, γ (m / N) - γ (k / N)⟫) :
    c / N ≤ (if k < m then (1 : ℝ) else -1) * ⟪v₀, γ (m / N) - γ (k / N)⟫ := by
  set X := ⟪v₀, γ (m / N) - γ (k / N)⟫
  obtain ⟨e, he, hd⟩ : ∃ e : ℝ, e = (if k < m then (1 : ℝ) else -1) ∧
      1 / (N : ℝ) ≤ e * ((m : ℝ) / N - k / N) := by
    refine ⟨_, rfl, ?_⟩
    rw [← sub_div, ← mul_div_assoc, div_le_div_iff_of_pos_right hN]
    split_ifs with hkm
    · have : ((k + 1 : ℤ) : ℝ) ≤ m := by exact_mod_cast hkm
      push_cast at this
      linarith
    · have : ((m + 1 : ℤ) : ℝ) ≤ k := by exact_mod_cast (show m + 1 ≤ k by omega)
      push_cast at this
      linarith
  rw [← he]
  have hee : e * e = 1 := by rw [he]; split_ifs <;> norm_num
  set z := e * ((m : ℝ) / N - k / N)
  have hz0 : 0 < z := lt_of_lt_of_le (by positivity) hd
  have h3 : c * z ≤ e * X := by
    refine le_of_mul_le_mul_left ?_ hz0
    calc z * (c * z) = e * e * (c * ((m : ℝ) / N - k / N) ^ 2) := by simp only [z]; ring
      _ ≤ e * e * (((m : ℝ) / N - k / N) * X) := by rw [hee, one_mul, one_mul]; exact h
      _ = z * (e * X) := by simp only [z]; ring
  refine le_trans ?_ h3
  rw [div_eq_mul_one_div c]
  exact mul_le_mul_of_nonneg_left hd hc

/-- Over short intervals a direction and a unit normal along it hardly change, uniformly in time,
nor does any normal of fixed angle to that one. -/
theorem IsDirectedMotion.eventually_frame_near [Finite ι] {H v n : ℝ → ι → ℝ → Space}
    (h : IsDirectedMotion H v) (hnc : ∀ i, Continuous fun z : ℝ × ℝ => n z.1 i z.2)
    (hnp : ∀ u i, Periodic (n u i) 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s t, |t - s| ≤ 1 / (N : ℝ) →
      ‖v u i s - v u i t‖ ≤ ε ∧
        ∀ b, ‖angleField (n u i s) (v u i s) b - angleField (n u i t) (v u i t) b‖ ≤ ε := by
  suffices ∀ i, ∀ᶠ N : ℕ in atTop, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, |t - s| ≤ 1 / (N : ℝ) →
      ‖v u i s - v u i t‖ ≤ ε ∧
        ∀ b, ‖angleField (n u i s) (v u i s) b - angleField (n u i t) (v u i t) b‖ ≤ ε from
    (eventually_all.2 this).mono fun N hN u hu i => hN i u hu
  intro i
  obtain ⟨η₀, hη₀, h₀⟩ := exists_forall_dist_lt_of_shift (G := fun u s => v u i s)
    (h.continuous_dir i) (fun u _ s t => by simp only [h.periodic_dir u i _]) hε
  obtain ⟨η₁, hη₁, h₁⟩ := exists_forall_dist_lt_of_shift (G := fun u s => n u i s)
    (hnc i) (fun u _ s t => by simp only [hnp u i _]) (half_pos hε)
  obtain ⟨η₂, hη₂, h₂⟩ := exists_forall_dist_lt_of_shift
    (G := fun u s => normalVector (v u i s) (n u i s))
    (by simpa [angleField, uncurry_def] using
      continuous_angleField (hnc i) (h.continuous_dir i) (continuous_const (y := π / 2)))
    (fun u _ s t => by simp only [hnp u i _, h.periodic_dir u i _]) (half_pos hε)
  filter_upwards [tendsto_one_div_atTop_nhds_zero_nat.eventually_lt_const
    (lt_min hη₀ (lt_min hη₁ hη₂))] with N hN u hu s t hst
  have hlt := hst.trans_lt hN
  simp only [lt_min_iff] at hlt
  refine ⟨by rw [← dist_eq_norm]; exact (h₀ u hu s t hlt.1).le, fun b => ?_⟩
  rw [angleField, angleField, add_sub_add_comm, ← smul_sub, ← smul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, ← dist_eq_norm, ← dist_eq_norm, Real.norm_eq_abs, Real.norm_eq_abs]
  calc |cos b| * dist (n u i s) (n u i t) +
        |sin b| * dist (normalVector (v u i s) (n u i s)) (normalVector (v u i t) (n u i t))
      ≤ 1 * (ε / 2) + 1 * (ε / 2) :=
        add_le_add (mul_le_mul (abs_cos_le_one b) (h₁ u hu s t hlt.2.1).le dist_nonneg zero_le_one)
          (mul_le_mul (abs_sin_le_one b) (h₂ u hu s t hlt.2.2).le dist_nonneg zero_le_one)
    _ = ε := by ring

/-- Spokes at the nodes of mesh `1 / N`, `lam / N` times lengths, at the angles `a` and `a - ρ`,
all given node by node. -/
def nodeSpokes (N : ℕ) (lam : ℝ) (n v : ι → ℝ → Space) (a ρ l : ι → ℤ → ℝ) (c : Bool) (i : ι)
    (k : ℤ) : Space :=
  (lam / N * l i k) • angleField (n i (k / N)) (v i (k / N))
    (bif c then a i k - ρ i k else a i k)

/-- Angles and lengths given node by node, closing up after `N` nodes: the angles turn by at most
`θ` from a node to the next, where the two strips are in the same order, and the lengths are
positive, at most `M`. -/
structure IsNodeAngles (N : ℕ) (θ M : ℝ) (a ρ l : ι → ℤ → ℝ) : Prop where
  closes : ∀ i (k : ℤ), ∃ p q : ℤ, a i (k + N) = a i k + 2 * π * p ∧
    ρ i (k + N) = ρ i k + 2 * π * q ∧ l i (k + N) = l i k
  step : ∀ i (k : ℤ), |a i (k + 1) - a i k| ≤ θ ∧
    |(a i (k + 1) - ρ i (k + 1)) - (a i k - ρ i k)| ≤ θ
  same_side : ∀ i (k : ℤ), 0 ≤ sin (ρ i k / 2) * sin (ρ i (k + 1) / 2)
  length : ∀ i (k : ℤ), l i k ∈ Ioc 0 M

/-- For short spokes and fine meshes, any angles that turn by less than a right angle from node to
node give a strip layout, uniformly in the angles and in time. -/
theorem IsDirectedMotion.exists_eventually_isStripLayout [Fintype ι] [DecidableEq ι]
    {H v n : ℝ → ι → ℝ → Space} (h : IsDirectedMotion H v)
    (hnc : ∀ i, Continuous fun z : ℝ × ℝ => n z.1 i z.2) (hnp : ∀ u i, Periodic (n u i) 1)
    (hn : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, ‖n u i s‖ = 1 ∧ ⟪v u i s, n u i s⟫ = 0)
    {θ : ℝ} (hθ : θ ∈ Ico 0 (π / 2)) {M : ℝ} (hM : 0 < M) :
    ∃ lam₀ > 0, ∀ lam ∈ Ioo 0 lam₀, ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N →
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ a ρ l : ι → ℤ → ℝ, IsNodeAngles N θ M a ρ l →
        ∀ Z : Finset (ι × Fin N), (∀ x, x ∈ Z ↔ sin (ρ x.1 (x.2 : ℕ) / 2) = 0) →
          ∃ (R : ℕ) (δ : ℝ), IsStripLayout Z (sampled N (H u))
            (nodeSpokes N lam (n u) (v u) a ρ l) (sampled N (v u)) R δ := by
  obtain ⟨c, C, r, hc, hr, hb⟩ := h.bounds
  obtain ⟨δ, hδ, hapart⟩ := h.exists_apart (half_pos hr)
  set C' := |C| / c
  have hC' : 0 ≤ C' := by positivity
  -- the margin left by the angles
  set γ := cos θ / 2
  have hcos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  have hγ : 0 < γ := half_pos hcos
  have hγ1 : γ ≤ 1 := by simp only [γ]; linarith [cos_le_one θ]
  set ε := γ / (2 * (1 + C'))
  have hε : 0 < ε := by positivity
  have hεγ : 2 * (C' * ε) ≤ γ ∧ ε ≤ γ := by
    have e : ε * (2 * (1 + C')) = γ := div_mul_cancel₀ _ (by positivity)
    constructor <;> nlinarith
  refine ⟨γ * c / (4 * (1 + C') * M), by positivity, fun lam hlam => ?_⟩
  have hlamM : 4 * (1 + C') * (lam * M) < γ * c := by
    have h1 := (lt_div_iff₀ (by positivity : 0 < 4 * (1 + C') * M)).1 hlam.2
    linarith
  have hlc : lam * M < c := by nlinarith [mul_pos hlam.1 hM]
  filter_upwards [h.eventually_frame_near hnc hnp hε,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 / r),
    tendsto_natCast_atTop_atTop.eventually_gt_atTop ((|C| + lam * M) / (δ / 2))]
    with N hnear hNr hNδ hN0 heven u hu a ρ l hA Z hZ
  have hNne : N ≠ 0 := NeZero.ne N
  have hNpos : (0 : ℝ) < N := by positivity
  rw [div_le_iff₀ hr] at hNr
  rw [div_lt_iff₀ (half_pos hδ)] at hNδ
  set R := ⌊r * N / 2⌋₊
  have hR : (R : ℝ) ≤ r * N / 2 := Nat.floor_le (by positivity)
  -- nodes near in the mesh are near in the parameter
  have hnode : ∀ k m : ℤ, |m - k| ≤ (R + 1 : ℕ) → |(m : ℝ) / N - k / N| < r := fun k m hm => by
    have hm' : |(m : ℝ) - k| ≤ R + 1 := by exact_mod_cast hm
    rw [← sub_div, abs_div, abs_of_pos hNpos, div_lt_iff₀ hNpos]
    linarith
  have hnext : ∀ k : ℤ, |((k + 1 : ℤ) : ℝ) / N - k / N| = 1 / N := fun k => by
    push_cast
    rw [← sub_div, add_sub_cancel_left, abs_of_nonneg (by positivity)]
  have hlen : ∀ i (k : ℤ), 0 < lam / N * l i k ∧ lam / N * l i k ≤ lam * M / N := fun i k =>
    ⟨mul_pos (div_pos hlam.1 hNpos) (hA.length i k).1, by
      rw [div_mul_eq_mul_div]
      exact (div_le_div_iff_of_pos_right hNpos).2
        (mul_le_mul_of_nonneg_left (hA.length i k).2 hlam.1.le)⟩
  set S := nodeSpokes N lam (n u) (v u) a ρ l
  have hunit : ∀ i s b, ‖angleField (n u i s) (v u i s) b‖ = 1 := fun i s b =>
    norm_angleField (h.norm_dir u i s) (hn u hu i s).1 (hn u hu i s).2 b
  have hnorm : ∀ b i k, ‖S b i k‖ = lam / N * l i k := fun b i k => by
    simp only [S, nodeSpokes, norm_smul, Real.norm_of_nonneg (hlen i k).1.le, hunit, mul_one]
  have hinner : ∀ b i (k m : ℤ), |⟪v u i (k / N), S b i m⟫| < c / N := fun b i k m => by
    refine (abs_real_inner_le_norm _ _).trans_lt ?_
    rw [h.norm_dir u, one_mul, hnorm]
    exact (hlen i m).2.trans_lt ((div_lt_div_iff_of_pos_right hNpos).2 hlc)
  have hsep : ∀ i (k m : ℤ), |m - k| ≤ (R + 1 : ℕ) → m ≠ k →
      c / N ≤ (if k < m then (1 : ℝ) else -1) *
        ⟪v u i (k / N), sampled N (H u) i m - sampled N (H u) i k⟫ := fun i k m hm hne =>
    div_le_inner_sampled (γ := H u i) hc.le hNpos hne (hb u hu i _ _ (hnode k m hm)).1
  refine ⟨R, δ, heven,
    fun i => ⟨periodic_sampled hNne (fun j => h.periodic u j) i, fun b => ?_⟩,
    fun i k => ?_, fun x => ?_, fun b i k => ?_, fun i k m h1 h2 => ?_,
    fun i k m h1 h2 => ?_, fun i j k m hlt => ?_, fun b i k => ?_, fun i k => ?_⟩
  · intro k
    obtain ⟨p, q, ha, hρ, hl⟩ := hA.closes i k
    have e : ((k + (N : ℤ) : ℤ) : ℝ) / N = k / N + 1 := by
      push_cast
      rw [add_div, div_self hNpos.ne']
    simp only [S, nodeSpokes, e, hnp u i _, h.periodic_dir u i _, ha, hρ, hl]
    congr 1
    cases b
    · simp [angleField, mul_comm (2 * π), cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
    · simp only [cond_true, angleField]
      rw [show a i k + 2 * π * p - (ρ i k + 2 * π * q) = a i k - ρ i k + (p - q : ℤ) * (2 * π) by
        push_cast; ring, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  · rw [hnorm, hnorm]
  · rw [hZ]
    simp only [S, nodeSpokes, cond_false, cond_true, Int.cast_natCast]
    rw [← sub_eq_zero (a := _ • _), ← smul_sub, angleField_sub_angleField]
    have hne := (hlen x.1 (x.2 : ℕ)).1.ne'
    have hn1 : angleField (n u x.1 ((x.2 : ℕ) / N)) (v u x.1 ((x.2 : ℕ) / N))
        (a x.1 (x.2 : ℕ) - ρ x.1 (x.2 : ℕ) / 2 + π / 2) ≠ 0 := fun e => by
      have := hunit x.1 ((x.2 : ℕ) / N) (a x.1 (x.2 : ℕ) - ρ x.1 (x.2 : ℕ) / 2 + π / 2)
      rw [e, norm_zero] at this
      exact zero_ne_one this
    simp [hne, hn1]
  · simp only [S, sampled, nodeSpokes, inner_smul_right, inner_angleField (hn u hu i _).2,
      mul_zero]
  · have := hsep i k m (by rw [abs_le]; omega) h1.ne'
    rw [if_pos h1, one_mul] at this
    have hc0 := div_pos hc hNpos
    refine ⟨lt_of_lt_of_le hc0 this, fun b => ?_⟩
    rw [add_sub_right_comm, inner_add_right]
    have := (abs_lt.1 (hinner b i k m)).1
    simp only [sampled] at *
    linarith
  · have := hsep i k m (by rw [abs_le]; omega) h1.ne
    rw [if_neg (by omega), neg_one_mul] at this
    have hc0 := div_pos hc hNpos
    refine ⟨by simp only [sampled] at *; linarith, fun b => ?_⟩
    rw [add_sub_right_comm, inner_add_right]
    have := (abs_lt.1 (hinner b i k m)).2
    simp only [sampled] at *
    linarith
  · obtain ⟨hij, t, ht⟩ := hapart u hu i j _ _ hlt
    refine ⟨hij, t, ?_⟩
    have h1 : |((m - k - t * N : ℤ) : ℝ)| ≤ r * N / 2 := by
      have e : ((m - k - t * N : ℤ) : ℝ) = ((m : ℝ) / N - k / N - t) * N := by
        push_cast; field_simp
      rw [e, abs_mul, abs_of_pos hNpos]
      nlinarith
    have h2 : ((|m - k - t * N|).toNat : ℝ) ≤ r * N / 2 := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (abs_nonneg _), Int.cast_abs]
      exact h1
    have := Nat.le_floor h2
    omega
  · have key : ∀ m : ℤ, ‖sampled N (H u) i (k + 1) - sampled N (H u) i k‖ + ‖S b i m‖ < δ / 2 :=
      fun m => by
        rw [hnorm]
        have hstep := (hb u hu i _ _ (hnode k (k + 1) (by simp))).2
        rw [hnext] at hstep
        refine (add_le_add (hstep.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
          (by positivity))) (hlen i m).2).trans_lt ?_
        rw [mul_one_div, ← add_div, div_lt_iff₀ hNpos]
        linarith
    exact ⟨key k, key (k + 1)⟩
  · set o := oddNode k
    set e := evenNode k
    have hoe : (o = k + 1 ∧ e = k) ∨ (o = k ∧ e = k + 1) := oddNode_evenNode k
    have habs : |e - o| ≤ (R + 1 : ℕ) := by rw [abs_le]; omega
    have habs' : |o - e| ≤ (R + 1 : ℕ) := by rwa [abs_sub_comm]
    have hdist : |(e : ℝ) / N - o / N| = 1 / N := by
      rcases hoe with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      · rw [abs_sub_comm]; exact hnext k
      · exact hnext k
    obtain ⟨hdv, hfr⟩ := hnear u hu i _ _ hdist.le
    have hinto : ∀ x y, |y - x| ≤ θ →
        γ ≤ ⟪angleField (n u i (o / N)) (v u i (o / N)) x,
          angleField (n u i (e / N)) (v u i (e / N)) y⟫ := fun x y hxy => by
      have h1 := abs_real_inner_le_norm (angleField (n u i (o / N)) (v u i (o / N)) x)
        (angleField (n u i (o / N)) (v u i (o / N)) y -
          angleField (n u i (e / N)) (v u i (e / N)) y)
      rw [inner_sub_right, inner_angleField_angleField (h.norm_dir u i _) (hn u hu i _).1
        (hn u hu i _).2, hunit, one_mul, ← cos_abs, abs_sub_comm x y] at h1
      have h2 : cos θ ≤ cos |y - x| :=
        cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [hθ.2, pi_pos]) hxy
      have h3 := (abs_le.1 (h1.trans ((hfr y).trans hεγ.2))).2
      simp only [γ] at h3 ⊢
      linarith
    obtain ⟨hs₁, hs₂⟩ := hA.step i k
    have hs₃ : |(a i (k + 1) - ρ i (k + 1) / 2 + π / 2) - (a i k - ρ i k / 2 + π / 2)| ≤ θ := by
      rw [abs_le] at hs₁ hs₂ ⊢
      constructor <;> linarith
    have hd1 := hsep i o e habs (by omega)
    have hd2 := hsep i e o habs' (by omega)
    have hd : ∀ (P : Prop) [Decidable P] (X : ℝ),
        c / N ≤ (if P then 1 else -1) * X → c / N ≤ |X| := fun P _ X hX => by
      split_ifs at hX
      · exact hX.trans (by rw [one_mul]; exact le_abs_self X)
      · exact hX.trans (by rw [neg_one_mul]; exact neg_le_abs X)
    refine ⟨γ / (2 * (1 + C')), lam * M / N, c / N, isOrdered_angleField (C := C') (ε := ε)
      (div_pos hc hNpos) (h.norm_dir u i _) (h.norm_dir u i _) (hn u hu i _)
      (hn u hu i _) (hd _ _ hd1) ?_ ?_ hγ1 hεγ.1 hdv (hlen i o).1 (hlen i e).1 (hlen i o).2 ?_
      (hinto _ _ ?_) (hinto _ _ ?_) (hinto _ _ ?_) ?_⟩
    · rw [← abs_neg, ← inner_neg_right, neg_sub]
      exact hd _ _ hd2
    · refine ((hb u hu i _ _ (hnode o e habs)).2).trans ?_
      rw [hdist, show C' * (c / N) = |C| * (1 / N) by simp only [C']; field_simp]
      exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    · rw [show 4 * (1 + C') * (lam * M / N) = 4 * (1 + C') * (lam * M) / N by ring,
        ← mul_div_assoc]
      exact (div_lt_div_iff_of_pos_right hNpos).2 hlamM
    all_goals rcases hoe with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · rw [abs_sub_comm]; exact hs₁
    · exact hs₁
    · rw [abs_sub_comm]; exact hs₂
    · exact hs₂
    · rw [abs_sub_comm]; exact hs₃
    · exact hs₃
    · rw [mul_comm]; exact hA.same_side i k
    · exact hA.same_side i k

/-- The spokes at the nodes of mesh `1 / N`: `lam / N` times the length, at the angle `β` for the
first strip and at `β - ρ` for the second. -/
def stripSpokes (N : ℕ) (lam : ℝ) (n v : ι → ℝ → Space) (β ρ ℓ : ι → ℝ → ℝ) :
    Bool → ι → ℤ → Space :=
  nodeSpokes N lam n v (sampled N β) (sampled N ρ) (sampled N ℓ)

namespace IsSpokeField

variable {H v n : ℝ → ι → ℝ → Space} {β ρ ℓ : ℝ → ι → ℝ → ℝ} (h : IsSpokeField H v n β ρ ℓ)
include h

/-- A bound on the lengths of the spokes. -/
theorem exists_length_le [Finite ι] :
    ∃ M > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, ℓ u i s ≤ M := by
  have := Fintype.ofFinite ι
  choose M hM using fun i => ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
      (h.continuous_length i).continuousOn
  have h1 : 0 ≤ ∑ j, |M j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  refine ⟨∑ j, |M j| + 1, by linarith, fun u hu i s => ?_⟩
  have h2 := hM i (u, Int.fract s) ⟨hu, Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  have e : ℓ u i (Int.fract s) = ℓ u i s := by
    rw [Int.fract, ← mul_one (⌊s⌋ : ℝ)]
    exact (h.periodic_length u i).sub_int_mul_eq _
  rw [Real.norm_eq_abs, e] at h2
  linarith [le_abs_self (ℓ u i s), le_abs_self (M i),
    Finset.single_le_sum (f := fun j => |M j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)]

/-- For fine meshes the angles at the nodes turn by little, are in the same order and have bounded
lengths. -/
theorem eventually_isNodeAngles [Finite ι] {M : ℝ} (hM : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, ℓ u i s ≤ M)
    (hfix : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, sin (ρ u i s / 2) = 0 ↔ sin (ρ 0 i s / 2) = 0)
    {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ N : ℕ in atTop, 0 < N → (∀ i s, sin (ρ 0 i s / 2) = 0 → ∃ k : ℤ, s = 2 * k / N) →
      ∀ u ∈ Icc (0 : ℝ) 1,
        IsNodeAngles N θ M (sampled N (β u)) (sampled N (ρ u)) (sampled N (ℓ u)) := by
  have hone : ∀ i, ∀ᶠ N : ℕ in atTop, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, |t - s| ≤ 1 / (N : ℝ) →
      |β u i t - β u i s| ≤ θ ∧ |(β u i t - ρ u i t) - (β u i s - ρ u i s)| ≤ θ := fun i => by
    obtain ⟨η₁, hη₁, h₁⟩ := exists_forall_dist_lt_of_shift (G := fun u s => β u i s)
      (h.continuous_angle i).1 (fun u _ s t => by
        obtain ⟨k, l, hk⟩ := h.shift u i
        simp only [(hk _).1, dist_add_right]) hθ
    obtain ⟨η₂, hη₂, h₂⟩ := exists_forall_dist_lt_of_shift (G := fun u s => β u i s - ρ u i s)
      ((h.continuous_angle i).1.sub (h.continuous_angle i).2) (fun u _ s t => by
        obtain ⟨k, l, hk⟩ := h.shift u i
        simp only [(hk _).1, (hk _).2, add_sub_add_comm, dist_add_right]) hθ
    filter_upwards [tendsto_one_div_atTop_nhds_zero_nat.eventually_lt_const (lt_min hη₁ hη₂)]
      with N hN u hu s t hst
    have hlt := hst.trans_lt hN
    rw [lt_min_iff] at hlt
    have e₁ := h₁ u hu s t hlt.1
    have e₂ := h₂ u hu s t hlt.2
    rw [Real.dist_eq, abs_sub_comm] at e₁ e₂
    exact ⟨e₁.le, e₂.le⟩
  filter_upwards [eventually_all.2 hone] with N hN hN0 hnodes u hu
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  refine ⟨fun i k => ?_, fun i k => ?_, fun i k => ?_, fun i k =>
    ⟨h.length_pos u hu i _, hM u hu i _⟩⟩
  · obtain ⟨p, q, hpq⟩ := h.shift u i
    have e : ((k + (N : ℤ) : ℤ) : ℝ) / N = k / N + 1 := by
      push_cast
      rw [add_div, div_self hNpos.ne']
    exact ⟨p, q, by simp only [sampled, e, (hpq _).1], by simp only [sampled, e, (hpq _).2],
      by simp only [sampled, e, h.periodic_length u i _]⟩
  · refine hN i u hu _ _ (le_of_eq ?_)
    push_cast
    rw [← sub_div, add_sub_cancel_left, abs_of_nonneg (by positivity)]
  · exact mul_sin_nonneg (f := ρ u i) ((h.continuous_angle i).2.comp
      (continuous_const.prodMk continuous_id)) hNpos
      (fun x hx => hnodes i x ((hfix u hu i x).1 hx)) (.inl (by omega))

/-- For short spokes and fine meshes the two strips at the nodes make a straight complex at every
time of the motion. -/
theorem exists_eventually_isStraightComplex [Fintype ι] [DecidableEq ι]
    (hfix : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, sin (ρ u i s / 2) = 0 ↔ sin (ρ 0 i s / 2) = 0) :
    ∃ lam₀ > 0, ∀ lam ∈ Ioo 0 lam₀, ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N →
      (∀ i s, sin (ρ 0 i s / 2) = 0 → ∃ k : ℤ, s = 2 * k / N) → ∀ u ∈ Icc (0 : ℝ) 1,
        IsStraightComplex (stripTriangles (sharedNodes N (ρ 0)))
          (stripVertices (sharedNodes N (ρ 0)) (sampled N (H u))
            (stripSpokes N lam (n u) (v u) (β u) (ρ u) (ℓ u))) := by
  obtain ⟨M, hM, hℓ⟩ := h.exists_length_le
  obtain ⟨lam₀, h0, hlay⟩ := h.toIsDirectedMotion.exists_eventually_isStripLayout
    h.continuous_normal h.periodic_normal h.normal (θ := π / 4)
    ⟨by positivity, by linarith [pi_pos]⟩ hM
  refine ⟨lam₀, h0, fun lam hlam => ?_⟩
  filter_upwards [hlay lam hlam, h.eventually_isNodeAngles hℓ hfix (θ := π / 4) (by positivity)]
    with N hN hA hN0 heven hnodes u hu
  obtain ⟨R, δ, hL⟩ := hN hN0 heven u hu _ _ _ (hA (NeZero.pos N) hnodes u hu)
    (sharedNodes N (ρ 0)) fun x => by
      simp only [sharedNodes, Finset.mem_filter, Finset.mem_univ, true_and, sampled,
        Int.cast_natCast]
      exact (hfix u hu _ _).symm
  exact hL.isStraightComplex

/-- For short spokes and fine meshes a piecewise affine homeomorphism of space carries the strips
at the start of the motion to those at its end, linearly on each triangle. -/
theorem exists_eventually_complexCarries [Fintype ι] [DecidableEq ι]
    (hfix : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, sin (ρ u i s / 2) = 0 ↔ sin (ρ 0 i s / 2) = 0) :
    ∃ lam₀ > 0, ∀ lam ∈ Ioo 0 lam₀, ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N →
      (∀ i s, sin (ρ 0 i s / 2) = 0 → ∃ k : ℤ, s = 2 * k / N) →
        ComplexCarries (stripTriangles (sharedNodes N (ρ 0)))
          (stripVertices (sharedNodes N (ρ 0)) (sampled N (H 0))
            (stripSpokes N lam (n 0) (v 0) (β 0) (ρ 0) (ℓ 0)))
          (stripVertices (sharedNodes N (ρ 0)) (sampled N (H 1))
            (stripSpokes N lam (n 1) (v 1) (β 1) (ρ 1) (ℓ 1))) := by
  obtain ⟨lam₀, h0, hlam⟩ := h.exists_eventually_isStraightComplex hfix
  refine ⟨lam₀, h0, fun lam hl => (hlam lam hl).mono fun N hN hN0 heven hnodes => ?_⟩
  have hP : Continuous fun u : unitInterval => stripVertices (sharedNodes N (ρ 0))
      (sampled N (H u)) (stripSpokes N lam (n u) (v u) (β u) (ρ u) (ℓ u)) := by
    have c1 : ∀ i (x : ℝ), Continuous fun u : unitInterval => H u i x := fun i x =>
      (h.continuous i).comp (continuous_subtype_val.prodMk continuous_const)
    have c2 : ∀ b i (k : ℤ), Continuous fun u : unitInterval =>
        stripSpokes N lam (n u) (v u) (β u) (ρ u) (ℓ u) b i k := fun b i k => by
      have ev : ∀ {X : Type} [TopologicalSpace X] {f : ℝ → ι → ℝ → X},
          (Continuous fun z : ℝ × ℝ => f z.1 i z.2) →
            Continuous fun u : unitInterval => f u i (k / N) :=
        fun hf => hf.comp (continuous_subtype_val.prodMk continuous_const)
      refine (continuous_const.mul (ev (h.continuous_length i))).smul
        (continuous_angleField (ev (h.continuous_normal i)) (ev (h.continuous_dir i)) ?_)
      cases b
      · exact ev (h.continuous_angle i).1
      · exact (ev (h.continuous_angle i).1).sub (ev (h.continuous_angle i).2)
    refine continuous_pi fun x => ?_
    rcases x with x | x | x
    · exact c1 _ _
    · exact (c1 _ _).add (c2 _ _ _)
    · exact (c1 _ _).add (c2 _ _ _)
  simpa using complexCarries_of_motion (P := fun u : unitInterval =>
    stripVertices (sharedNodes N (ρ 0)) (sampled N (H u))
      (stripSpokes N lam (n u) (v u) (β u) (ρ u) (ℓ u))) hP
    (fun u => hN hN0 heven hnodes u u.2) 0 1

end IsSpokeField

end Canon
