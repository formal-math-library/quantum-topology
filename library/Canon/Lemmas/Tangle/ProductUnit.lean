import Canon.Lemmas.Tangle.ProductClass
import Canon.Lemmas.Tangle.ElementaryWords
import Canon.Lemmas.Tangle.TensorIsotopy
import Canon.Lemmas.Tangle.CircleShift

/-!
# The parallel strands are a unit of the product of tangles

The product of tangles of `Canon.Tangle.Product` puts the first tangle on top of the second.
This file proves that the parallel strands `TangleB.strands w`, put under a tangle whose word of
signs on the bottom line is `w`, or on top of a tangle whose word of signs on the top line is
`w`, do not change its isotopy class.

## Main results

* `TangleB.mem_orientedCarrier_rescale_height`: the oriented image of a tangle whose heights are
  rescaled.
* `TangleB.HasStraightEnds.exists_collar`: a tangle with straight vertical ends consists, near
  its bottom face and near its top face, of vertical segments.
* `TangleB.HasStraightEnds.exists_isProduct_strands`,
  `TangleB.HasStraightEnds.exists_strands_isProduct`: a tangle with straight vertical ends,
  stretched in the collar of its bottom face, or of its top face, is its product with the
  parallel strands under it, or on top of it.
* `TangleB.exists_isotopic_isProduct_strands`, `TangleB.exists_isotopic_strands_isProduct`: every
  tangle is isotopic to a tangle whose product with the parallel strands of its bottom word
  under it, or of its top word on top of it, is isotopic to it; first for tangles without arcs
  tangent to the faces (`TangleB.exists_isProduct_strands_isotopic_of_transversal`,
  `TangleB.exists_strands_isProduct_isotopic_of_transversal`).
-/

open Set Filter Topology
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-! ### The oriented image of a tangle with rescaled heights -/

/-- The velocity of a space curve whose heights are rescaled by `Ψ`. -/
theorem Curve.deriv_rescale_height {γ : ℝ → ℝ × ℝ × ℝ} {Ψ : ℝ → ℝ} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (hΨ : DifferentiableAt ℝ Ψ (γ t).2.2) :
    deriv (fun s => ((γ s).1, (γ s).2.1, Ψ (γ s).2.2)) t =
      ((deriv γ t).1, (deriv γ t).2.1, deriv Ψ (γ t).2.2 * (deriv γ t).2.2) := by
  have h := hγ.hasDerivAt
  have h1 : HasDerivAt (fun s => (γ s).1) (deriv γ t).1 t := h.fst
  have h2 : HasDerivAt (fun s => (γ s).2.1) (deriv γ t).2.1 t := h.snd.fst
  have h3 : HasDerivAt (fun s => (γ s).2.2) (deriv γ t).2.2 t := h.snd.snd
  have h4 : HasDerivAt (fun s => Ψ (γ s).2.2) (deriv Ψ (γ t).2.2 * (deriv γ t).2.2) t :=
    hΨ.hasDerivAt.comp t h3
  have h5 : HasDerivAt (fun s => ((γ s).1, (γ s).2.1, Ψ (γ s).2.2))
      ((deriv γ t).1, (deriv γ t).2.1, deriv Ψ (γ t).2.2 * (deriv γ t).2.2) t :=
    h1.prodMk (h2.prodMk h4)
  exact h5.deriv

/-- The oriented image of a tangle whose heights are rescaled by an increasing diffeomorphism
`Ψ`: the points are moved to the new heights, and the vertical components of the directions are
multiplied by the derivative of `Ψ`. -/
theorem mem_orientedCarrier_rescale_height (S : TangleB a c) {Ψ : ℝ → ℝ} (hΨ : IsIncrDiffeo Ψ)
    (h0 : Ψ 0 = 0) (q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    q ∈ (S.rescale (fun x => x) Ψ isIncrDiffeo_id hΨ rfl h0).orientedCarrier ↔
      ∃ p ∈ S.orientedCarrier, q = ((p.1.1, p.1.2.1, Ψ p.1.2.2),
        (p.2.1, p.2.2.1, deriv Ψ p.1.2.2 * p.2.2.2)) := by
  have hd : ∀ z, DifferentiableAt ℝ Ψ z := fun z =>
    (hΨ.contDiff.differentiable (by simp)).differentiableAt
  have ha : ∀ i t, deriv ((S.rescale (fun x => x) Ψ isIncrDiffeo_id hΨ rfl h0).arc i) t =
      ((deriv (S.arc i) t).1, (deriv (S.arc i) t).2.1,
        deriv Ψ (S.arc i t).2.2 * (deriv (S.arc i) t).2.2) := fun i t =>
    Curve.deriv_rescale_height ((S.arc_contDiff i).differentiable (by simp)).differentiableAt
      (hd _)
  have hc : ∀ j t, deriv ((S.rescale (fun x => x) Ψ isIncrDiffeo_id hΨ rfl h0).circle j) t =
      ((deriv (S.circle j) t).1, (deriv (S.circle j) t).2.1,
        deriv Ψ (S.circle j t).2.2 * (deriv (S.circle j) t).2.2) := fun j t =>
    Curve.deriv_rescale_height
      ((S.circle_contDiff j).differentiable (by simp)).differentiableAt (hd _)
  have key : ∀ (k d : ℝ) (v : ℝ × ℝ × ℝ), k • ((v.1, v.2.1, d * v.2.2) : ℝ × ℝ × ℝ) =
      ((k • v).1, (k • v).2.1, d * (k • v).2.2) := by
    intro k d v
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [Prod.smul_snd, smul_eq_mul]
    ring
  constructor
  · rintro (⟨i, t, ht, k, hk, rfl⟩ | ⟨j, t, k, hk, rfl⟩)
    · refine ⟨_, S.mem_orientedCarrier_arc i ht hk, ?_⟩
      rw [ha, key]
      rfl
    · refine ⟨_, S.mem_orientedCarrier_circle j t hk, ?_⟩
      rw [hc, key]
      rfl
  · rintro ⟨p, hp | hp, rfl⟩
    · obtain ⟨i, t, ht, k, hk, rfl⟩ := hp
      refine Or.inl ⟨i, t, ht, k, hk, ?_⟩
      rw [ha, key]
      rfl
    · obtain ⟨j, t, k, hk, rfl⟩ := hp
      refine Or.inr ⟨j, t, k, hk, ?_⟩
      rw [hc, key]
      rfl

/-! ### The collars of a tangle with straight vertical ends -/

/-- A tangle with straight ends that are vertical has a collar on its bottom face and on its top
face: at distance less than some `ε` from the face of height `z₀` its oriented image consists of
vertical segments over its end points on that face, each with the directions of that end
point. -/
theorem HasStraightEnds.exists_collar {S : TangleB a c} (hS : S.HasStraightEnds)
    (hv : ∀ i, ((deriv (S.arc i) 0).1 = 0 ∧ (deriv (S.arc i) 0).2.1 = 0) ∧
      (deriv (S.arc i) 1).1 = 0 ∧ (deriv (S.arc i) 1).2.1 = 0) {z₀ : ℝ}
    (hz₀ : z₀ = 0 ∨ z₀ = S.height) :
    ∃ ε : ℝ, 0 < ε ∧ ε < S.height ∧
      (∀ x v ζ, ((x, 0, z₀), v) ∈ S.orientedCarrier → ζ ∈ Icc (0 : ℝ) S.height →
        |ζ - z₀| < ε → ((x, 0, ζ), v) ∈ S.orientedCarrier) ∧
      ∀ q u, (q, u) ∈ S.orientedCarrier → |q.2.2 - z₀| < ε →
        q.2.1 = 0 ∧ ((q.1, 0, z₀), u) ∈ S.orientedCarrier := by
  -- a common length of the straight pieces
  obtain ⟨δ, ⟨hδc, hδ2⟩, hδ⟩ : ∃ δ : ℝ, ((∀ i, ∀ t : ℝ, |t| < δ →
      S.arc i t = S.arc i 0 + t • deriv (S.arc i) 0 ∧
        S.arc i (1 + t) = S.arc i 1 + t • deriv (S.arc i) 1) ∧ δ ∈ Ioo (0 : ℝ) (1 / 2)) ∧
      δ ∈ Ioi (0 : ℝ) := by
    have key : ∀ i, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t : ℝ, |t| < δ →
        S.arc i t = S.arc i 0 + t • deriv (S.arc i) 0 ∧
          S.arc i (1 + t) = S.arc i 1 + t • deriv (S.arc i) 1 := by
      intro i
      obtain ⟨⟨ε, hε, hc⟩, -⟩ := hS i
      filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ t ht
      exact hc t (ht.trans hδ.2)
    exact (((eventually_all.2 key).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).and self_mem_nhdsWithin).exists
  have hδ : 0 < δ := hδ
  have hδ' : δ < 1 / 2 := hδ2.2
  -- the velocity on the straight pieces
  have hd0 : ∀ i, ∀ t : ℝ, |t| < δ → deriv (S.arc i) t = deriv (S.arc i) 0 := by
    intro i t ht
    have hev : S.arc i =ᶠ[𝓝 t] fun s => S.arc i 0 + s • deriv (S.arc i) 0 := by
      filter_upwards [Ioo_mem_nhds (abs_lt.1 ht).1 (abs_lt.1 ht).2] with s hs
      exact (hδc i s (abs_lt.2 hs)).1
    rw [hev.deriv_eq]
    have h : HasDerivAt (fun s : ℝ => S.arc i 0 + s • deriv (S.arc i) 0)
        (deriv (S.arc i) 0) t := by
      simpa using ((hasDerivAt_id t).smul_const (deriv (S.arc i) 0)).const_add (S.arc i 0)
    exact h.deriv
  have hd1 : ∀ i, ∀ t : ℝ, |t| < δ → deriv (S.arc i) (1 + t) = deriv (S.arc i) 1 := by
    intro i t ht
    have hev : S.arc i =ᶠ[𝓝 (1 + t)] fun s => S.arc i 1 + (s - 1) • deriv (S.arc i) 1 := by
      filter_upwards [Ioo_mem_nhds (show 1 + -δ < 1 + t by linarith [(abs_lt.1 ht).1])
        (show 1 + t < 1 + δ by linarith [(abs_lt.1 ht).2])] with s hs
      have h := (hδc i (s - 1) (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)).2
      rwa [add_sub_cancel] at h
    rw [hev.deriv_eq]
    have h : HasDerivAt (fun s : ℝ => S.arc i 1 + (s - 1) • deriv (S.arc i) 1)
        (deriv (S.arc i) 1) (1 + t) := by
      simpa using (((hasDerivAt_id (1 + t)).sub_const 1).smul_const
        (deriv (S.arc i) 1)).const_add (S.arc i 1)
    exact h.deriv
  have hD0 : ∀ i, deriv (S.arc i) 0 = (0, 0, (deriv (S.arc i) 0).2.2) := fun i =>
    Prod.ext (hv i).1.1 (Prod.ext (hv i).1.2 rfl)
  have hD1 : ∀ i, deriv (S.arc i) 1 = (0, 0, (deriv (S.arc i) 1).2.2) := fun i =>
    Prod.ext (hv i).2.1 (Prod.ext (hv i).2.2 rfl)
  have ha0 : ∀ i, (deriv (S.arc i) 0).2.2 ≠ 0 := fun i h =>
    S.arc_deriv_ne_zero i 0 ⟨le_rfl, zero_le_one⟩ (by rw [hD0 i, h]; rfl)
  have ha1 : ∀ i, (deriv (S.arc i) 1).2.2 ≠ 0 := fun i h =>
    S.arc_deriv_ne_zero i 1 ⟨zero_le_one, le_rfl⟩ (by rw [hD1 i, h]; rfl)
  -- only end points of arcs lie on the face
  have hface : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (S.arc i t).2.2 = z₀ → t = 0 ∨ t = 1 := by
    intro i t ht h
    rcases hz₀ with rfl | rfl
    · exact S.eq_zero_or_eq_one_of_arc_snd_snd_eq_zero i ht h
    · exact S.eq_zero_or_eq_one_of_arc_snd_snd_eq_height i ht h
  have hcirc : ∀ j t, (S.circle j t).2.2 ≠ z₀ := by
    intro j t
    have h := S.circle_snd_snd_mem_Ioo j t
    rcases hz₀ with rfl | rfl
    · exact h.1.ne'
    · exact h.2.ne
  -- the distances to the face away from the straight pieces that end on it
  have hK : ∀ i, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1 ∩
      ({t | δ / 2 ≤ t ∨ (S.arc i 0).2.2 ≠ z₀} ∩ {t | t ≤ 1 - δ / 2 ∨ (S.arc i 1).2.2 ≠ z₀}),
      2 * ρ ≤ |(S.arc i t).2.2 - z₀| := by
    intro i
    have hc1 : IsClosed {t : ℝ | δ / 2 ≤ t ∨ (S.arc i 0).2.2 ≠ z₀} := by
      by_cases h : (S.arc i 0).2.2 = z₀
      · have e : {t : ℝ | δ / 2 ≤ t ∨ (S.arc i 0).2.2 ≠ z₀} = Ici (δ / 2) := by
          ext t
          simp [h]
        rw [e]
        exact isClosed_Ici
      · have e : {t : ℝ | δ / 2 ≤ t ∨ (S.arc i 0).2.2 ≠ z₀} = univ := by
          ext t
          simp [h]
        rw [e]
        exact isClosed_univ
    have hc2 : IsClosed {t : ℝ | t ≤ 1 - δ / 2 ∨ (S.arc i 1).2.2 ≠ z₀} := by
      by_cases h : (S.arc i 1).2.2 = z₀
      · have e : {t : ℝ | t ≤ 1 - δ / 2 ∨ (S.arc i 1).2.2 ≠ z₀} = Iic (1 - δ / 2) := by
          ext t
          simp [h]
        rw [e]
        exact isClosed_Iic
      · have e : {t : ℝ | t ≤ 1 - δ / 2 ∨ (S.arc i 1).2.2 ≠ z₀} = univ := by
          ext t
          simp [h]
        rw [e]
        exact isClosed_univ
    refine eventually_two_mul_le_of_isCompact (isCompact_Icc.inter_right (hc1.inter hc2))
      ((continuous_snd.comp (continuous_snd.comp (S.arc_contDiff i).continuous)).sub
        continuous_const).abs.continuousOn ?_
    rintro t ⟨ht, h1, h2⟩
    refine abs_pos.2 (sub_ne_zero.2 fun h0 => ?_)
    rcases hface i t ht h0 with rfl | rfl
    · rcases h1 with h1 | h1
      · linarith
      · exact h1 h0
    · rcases h2 with h2 | h2
      · linarith
      · exact h2 h0
  have hKc : ∀ j, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ t, 2 * ρ ≤ |(S.circle j t).2.2 - z₀| := by
    intro j
    filter_upwards [eventually_two_mul_le_of_isCompact isCompact_Icc
      ((continuous_snd.comp (continuous_snd.comp (S.circle_contDiff j).continuous)).sub
        continuous_const).abs.continuousOn
      (fun t _ => abs_pos.2 (sub_ne_zero.2 (hcirc j t)))] with ρ hρ t
    have hfr : S.circle j (Int.fract t) = S.circle j t := by
      have h1 := (S.circle_periodic j).sub_int_mul_eq (x := t) ⌊t⌋
      rw [mul_one] at h1
      exact h1
    rw [← hfr]
    exact hρ (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hsp : ∀ i, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < δ / 2 * |(deriv (S.arc i) 0).2.2| ∧
      ρ < δ / 2 * |(deriv (S.arc i) 1).2.2| := by
    intro i
    filter_upwards [Ioo_mem_nhdsGT (mul_pos (half_pos hδ) (abs_pos.2 (ha0 i))),
      Ioo_mem_nhdsGT (mul_pos (half_pos hδ) (abs_pos.2 (ha1 i)))] with ρ r1 r2
    exact ⟨r1.2, r2.2⟩
  obtain ⟨ε, ⟨⟨hεK, hεc⟩, hεs⟩, hε, hεh⟩ := ((((eventually_all.2 hK).and
    (eventually_all.2 hKc)).and (eventually_all.2 hsp)).and
    (Ioo_mem_nhdsGT S.height_pos)).exists
  have z : ∀ {p q : ℝ × ℝ × ℝ}, p = q → p.2.2 = q.2.2 := fun e => congrArg (fun q => q.2.2) e
  -- the parameter on a straight piece of the point at the height `ζ`
  have hpar : ∀ {d ζ : ℝ}, d ≠ 0 → |ζ - z₀| < ε → ε < δ / 2 * |d| → |(ζ - z₀) / d| < δ / 2 := by
    intro d ζ hd hζ hε'
    rw [abs_div, div_lt_iff₀ (abs_pos.2 hd)]
    linarith
  refine ⟨ε, hε, hεh, fun x v ζ hm hζI hζ => ?_, fun q u hm hq => ?_⟩
  · obtain ⟨i, t, ht, hp, k, hk, rfl⟩ := (S.mem_orientedCarrier_face_iff hz₀) |>.1 hm
    rcases ht with rfl | rfl
    · -- an arc starts at the point
      have hs0 : 0 ≤ (ζ - z₀) / (deriv (S.arc i) 0).2.2 := by
        rcases hz₀ with rfl | rfl
        · exact div_nonneg (by linarith [hζI.1]) ((hS.deriv_snd_snd i).1 (z hp)).le
        · exact div_nonneg_of_nonpos (by linarith [hζI.2]) ((hS.deriv_snd_snd i).2.1 (z hp)).le
      have hsδ := hpar (ha0 i) hζ (hεs i).1
      rw [abs_of_nonneg hs0] at hsδ
      have habs : |(ζ - z₀) / (deriv (S.arc i) 0).2.2| < δ := by
        rw [abs_of_nonneg hs0]
        linarith
      have e1 : S.arc i ((ζ - z₀) / (deriv (S.arc i) 0).2.2) = (x, 0, ζ) := by
        rw [(hδc i _ habs).1, hp, hD0 i]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp
        · simp
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          rw [div_mul_cancel₀ _ (ha0 i)]
          ring
      have hmem := S.mem_orientedCarrier_arc i (t := (ζ - z₀) / (deriv (S.arc i) 0).2.2)
        ⟨hs0, by linarith⟩ hk
      rw [e1, hd0 i _ habs] at hmem
      exact hmem
    · -- an arc ends at the point
      have hs0 : (ζ - z₀) / (deriv (S.arc i) 1).2.2 ≤ 0 := by
        rcases hz₀ with rfl | rfl
        · exact div_nonpos_of_nonneg_of_nonpos (by linarith [hζI.1])
            ((hS.deriv_snd_snd i).2.2.1 (z hp)).le
        · exact div_nonpos_of_nonpos_of_nonneg (by linarith [hζI.2])
            ((hS.deriv_snd_snd i).2.2.2 (z hp)).le
      have hsδ := hpar (ha1 i) hζ (hεs i).2
      rw [abs_of_nonpos hs0] at hsδ
      have habs : |(ζ - z₀) / (deriv (S.arc i) 1).2.2| < δ := by
        rw [abs_of_nonpos hs0]
        linarith
      have e1 : S.arc i (1 + (ζ - z₀) / (deriv (S.arc i) 1).2.2) = (x, 0, ζ) := by
        rw [(hδc i _ habs).2, hp, hD1 i]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp
        · simp
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          rw [div_mul_cancel₀ _ (ha1 i)]
          ring
      have hmem := S.mem_orientedCarrier_arc i (t := 1 + (ζ - z₀) / (deriv (S.arc i) 1).2.2)
        ⟨by linarith, by linarith⟩ hk
      rw [e1, hd1 i _ habs] at hmem
      exact hmem
  · rcases hm with ⟨i, t, ht, k, hk, e⟩ | ⟨j, t, k, hk, e⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      have hcases : (t < δ / 2 ∧ (S.arc i 0).2.2 = z₀) ∨
          (1 - δ / 2 < t ∧ (S.arc i 1).2.2 = z₀) := by
        by_contra hcon
        rw [not_or, not_and_or, not_and_or] at hcon
        have h := hεK i t ⟨ht, hcon.1.imp not_lt.1 id, hcon.2.imp not_lt.1 id⟩
        linarith
      rcases hcases with ⟨htδ, hz0⟩ | ⟨htδ, hz1⟩
      · have habs : |t| < δ := by
          rw [abs_of_nonneg ht.1]
          linarith
        have hy : (S.arc i t).2.1 = 0 := by
          rw [(hδc i t habs).1]
          simp [(S.arc_zero_mem i).2.2.1, (hv i).1.2]
        have hx : (S.arc i t).1 = (S.arc i 0).1 := by
          rw [(hδc i t habs).1]
          simp [(hv i).1.1]
        have hp0 : S.arc i 0 = ((S.arc i 0).1, 0, z₀) :=
          Prod.ext rfl (Prod.ext (S.arc_zero_mem i).2.2.1 hz0)
        have hmem := S.mem_orientedCarrier_arc i (t := 0) ⟨le_rfl, zero_le_one⟩ hk
        rw [hp0] at hmem
        refine ⟨hy, ?_⟩
        rw [hx, hd0 i t habs]
        exact hmem
      · have habs : |t - 1| < δ := by
          rw [abs_of_nonpos (by linarith [ht.2])]
          linarith
        have hc := (hδc i (t - 1) habs).2
        have hdd := hd1 i (t - 1) habs
        rw [add_sub_cancel] at hc hdd
        have hy : (S.arc i t).2.1 = 0 := by
          rw [hc]
          simp [(S.arc_one_mem i).2.2.1, (hv i).2.2]
        have hx : (S.arc i t).1 = (S.arc i 1).1 := by
          rw [hc]
          simp [(hv i).2.1]
        have hp1 : S.arc i 1 = ((S.arc i 1).1, 0, z₀) :=
          Prod.ext rfl (Prod.ext (S.arc_one_mem i).2.2.1 hz1)
        have hmem := S.mem_orientedCarrier_arc i (t := 1) ⟨zero_le_one, le_rfl⟩ hk
        rw [hp1] at hmem
        refine ⟨hy, ?_⟩
        rw [hx, hdd]
        exact hmem
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      have h := hεc j t
      linarith

/-! ### Stretching a collar -/

/-- An increasing diffeomorphism of the line that is the identity up to `a` and the translation
by `1` from `b` on. -/
theorem exists_isIncrDiffeo_add_one {a b : ℝ} (hab : a < b) :
    ∃ Ψ : ℝ → ℝ, IsIncrDiffeo Ψ ∧ (∀ z ≤ a, Ψ z = z) ∧ ∀ z, b ≤ z → Ψ z = z + 1 :=
  IsIncrDiffeo.exists_glue isIncrDiffeo_id (isIncrDiffeo_add_const 1) hab
    (show a < b + 1 by linarith)

/-- A tangle with straight vertical ends whose end points on the bottom line are the upper end
points of the parallel strands of a word `w`, with the same directions, has a product with
these strands which is a rescaling of the tangle: the tangle itself, stretched by `1` in the
collar of its bottom face. -/
theorem HasStraightEnds.exists_isProduct_strands {S : TangleB a c} (hS : S.HasStraightEnds)
    (hv : ∀ i, ((deriv (S.arc i) 0).1 = 0 ∧ (deriv (S.arc i) 0).2.1 = 0) ∧
      (deriv (S.arc i) 1).1 = 0 ∧ (deriv (S.arc i) 1).2.1 = 0) {w : List Bool}
    (hw : S.width = (strands w).width)
    (hends : ∀ x v, ((x, 0, 0), v) ∈ S.orientedCarrier ↔
      ((x, 0, 1), v) ∈ (strands w).orientedCarrier) :
    ∃ P : TangleB a c, S.IsProduct (strands w) P ∧ S.IsRescaling P := by
  obtain ⟨ε, hε, hεh, hup, hdown⟩ := hS.exists_collar hv (Or.inl rfl)
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1⟩ := exists_isIncrDiffeo_add_one (show ε / 3 < ε / 2 by linarith)
  have h0 : Ψ 0 = 0 := hΨ0 0 (by linarith)
  have hd1 : ∀ z, ε / 2 < z → deriv Ψ z = 1 := by
    intro z hz
    have hev : Ψ =ᶠ[𝓝 z] fun s => s + 1 := by
      filter_upwards [Ioi_mem_nhds hz] with s hs
      exact hΨ1 s (le_of_lt hs)
    rw [hev.deriv_eq]
    exact ((hasDerivAt_id z).add_const 1).deriv
  -- the directions at the end points on the bottom line are vertical
  have hvert : ∀ x u, ((x, 0, 0), u) ∈ S.orientedCarrier → u.1 = 0 ∧ u.2.1 = 0 := by
    intro x u hm
    obtain ⟨i, t, ht, -, k, -, rfl⟩ := (S.mem_orientedCarrier_face_iff (Or.inl rfl)).1 hm
    rcases ht with rfl | rfl
    · simp [(hv i).1.1, (hv i).1.2]
    · simp [(hv i).2.1, (hv i).2.2]
  -- the points of the stretched collar
  have key : ∀ x d ζ, ((x, 0, 0), d) ∈ S.orientedCarrier → 0 ≤ ζ → ζ ≤ ε / 2 + 1 →
      ∃ p ∈ S.orientedCarrier, (((x, 0, ζ), d) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) =
        ((p.1.1, p.1.2.1, Ψ p.1.2.2), (p.2.1, p.2.2.1, deriv Ψ p.1.2.2 * p.2.2.2)) := by
    intro x d ζ hm hζ0 hζ1
    have hz := hΨ.apply_invFun ζ
    generalize Function.invFun Ψ ζ = z at hz
    have hz0 : 0 ≤ z := by
      rw [← hΨ.strictMono.le_iff_le, h0, hz]
      exact hζ0
    have hz1 : z ≤ ε / 2 := by
      rw [← hΨ.strictMono.le_iff_le, hz, hΨ1 _ le_rfl]
      exact hζ1
    have hdz := hΨ.deriv_pos z
    refine ⟨((x, 0, z), (deriv Ψ z)⁻¹ • d),
      hup x _ z (S.smul_mem_orientedCarrier hm (inv_pos.2 hdz)) ⟨hz0, by linarith⟩
        (abs_lt.2 ⟨by linarith, by linarith⟩), ?_⟩
    obtain ⟨d1, d2⟩ := hvert x d hm
    refine Prod.ext (Prod.ext rfl (Prod.ext rfl hz.symm)) (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp [d1]
    · simp [d2]
    · simp only [Prod.smul_snd, smul_eq_mul]
      rw [mul_inv_cancel_left₀ hdz.ne']
  refine ⟨S.rescale (fun x => x) Ψ isIncrDiffeo_id hΨ rfl h0,
    ⟨hw, hw, ?_, hends, ?_⟩, _, _, isRescalingVia_rescale S isIncrDiffeo_id hΨ rfl h0⟩
  · show Ψ S.height = S.height + 1
    exact hΨ1 _ (by linarith)
  · ext ⟨p, d⟩
    rw [mem_union, mem_image_add_iff, mem_orientedCarrier_rescale_height S hΨ h0]
    constructor
    · rintro ⟨⟨q, u⟩, hq, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      by_cases hqz : ε / 2 < q.2.2
      · -- above the collar the tangle is moved up
        right
        have e1 : (((q.1, q.2.1, Ψ q.2.2) - (0, 0, (strands w).height),
            (u.1, u.2.1, deriv Ψ q.2.2 * u.2.2)) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) = (q, u) := by
          rw [hΨ1 _ hqz.le, hd1 _ hqz]
          refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext rfl (Prod.ext rfl ?_))
          · simp
          · simp
          · show q.2.2 + 1 - 1 = q.2.2
            ring
          · simp
        rw [e1]
        exact hq
      · -- a point of the collar goes to the strands or to the collar
        have hqI := S.snd_snd_mem_Icc_of_mem_orientedCarrier hq
        have hq0 : 0 ≤ q.2.2 := hqI.1
        obtain ⟨hy, hfoot⟩ := hdown q u hq
          (abs_lt.2 ⟨by linarith, by linarith [not_lt.1 hqz]⟩)
        obtain ⟨u1, u2⟩ := hvert _ u hfoot
        have hdz := hΨ.deriv_pos q.2.2
        have e2 : ((u.1, u.2.1, deriv Ψ q.2.2 * u.2.2) : ℝ × ℝ × ℝ) = deriv Ψ q.2.2 • u := by
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · simp [u1]
          · simp [u2]
          · simp
        have hfoot' := S.smul_mem_orientedCarrier hfoot hdz
        have hΨq0 : 0 ≤ Ψ q.2.2 := by
          rw [← h0]
          exact hΨ.strictMono.monotone hq0
        have hΨq1 : Ψ q.2.2 ≤ ε / 2 + 1 := by
          rw [← hΨ1 _ le_rfl]
          exact hΨ.strictMono.monotone (not_lt.1 hqz)
        rw [e2]
        by_cases hle : Ψ q.2.2 ≤ 1
        · left
          obtain ⟨n, hn, h1, -, -, h4⟩ :=
            (mem_orientedCarrier_strands w _).1 ((hends _ _).1 hfoot')
          exact (mem_orientedCarrier_strands w _).2 ⟨n, hn, h1, hy, ⟨hΨq0, hle⟩, h4⟩
        · right
          have e3 : ((q.1, q.2.1, Ψ q.2.2) - (0, 0, (strands w).height) : ℝ × ℝ × ℝ) =
              (q.1, 0, Ψ q.2.2 - 1) := by
            refine Prod.ext ?_ (Prod.ext ?_ rfl)
            · simp
            · simp [hy]
          rw [e3]
          exact hup _ _ _ hfoot' ⟨by linarith [not_le.1 hle], by linarith⟩
            (abs_lt.2 ⟨by linarith [not_le.1 hle], by linarith⟩)
    · rintro (hm | hm)
      · -- a point of the strands comes from the collar
        obtain ⟨n, hn, h1, h2, h3, h4⟩ := (mem_orientedCarrier_strands w _).1 hm
        have hfoot : ((p.1, 0, 0), d) ∈ S.orientedCarrier :=
          (hends _ _).2 ((mem_orientedCarrier_strands w _).2
            ⟨n, hn, h1, rfl, ⟨zero_le_one, le_rfl⟩, h4⟩)
        have hp : p = (p.1, 0, p.2.2) := Prod.ext rfl (Prod.ext h2 rfl)
        rw [hp]
        exact key _ _ _ hfoot h3.1 (by linarith [h3.2])
      · obtain ⟨q, hq⟩ : ∃ q : ℝ × ℝ × ℝ, q = p - (0, 0, (strands w).height) := ⟨_, rfl⟩
        rw [← hq] at hm
        have hp : p = (q.1, q.2.1, q.2.2 + 1) := by
          rw [hq]
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · simp
          · simp
          · show p.2.2 = p.2.2 - 1 + 1
            ring
        rw [hp]
        by_cases hqz : ε / 2 < q.2.2
        · refine ⟨(q, d), hm, ?_⟩
          rw [hΨ1 _ hqz.le, hd1 _ hqz, one_mul]
        · have hq0 : 0 ≤ q.2.2 := (S.snd_snd_mem_Icc_of_mem_orientedCarrier hm).1
          obtain ⟨hy, hfoot⟩ := hdown q d hm
            (abs_lt.2 ⟨by linarith, by linarith [not_lt.1 hqz]⟩)
          rw [hy]
          exact key _ _ _ hfoot (by linarith) (by linarith [not_lt.1 hqz])

/-- A tangle with straight vertical ends whose end points on the top line are the lower end
points of the parallel strands of a word `w`, with the same directions, has a product with
these strands on top of it which is a rescaling of the tangle: the tangle itself, stretched by
`1` in the collar of its top face. -/
theorem HasStraightEnds.exists_strands_isProduct {S : TangleB a c} (hS : S.HasStraightEnds)
    (hv : ∀ i, ((deriv (S.arc i) 0).1 = 0 ∧ (deriv (S.arc i) 0).2.1 = 0) ∧
      (deriv (S.arc i) 1).1 = 0 ∧ (deriv (S.arc i) 1).2.1 = 0) {w : List Bool}
    (hw : (strands w).width = S.width)
    (hends : ∀ x v, ((x, 0, 0), v) ∈ (strands w).orientedCarrier ↔
      ((x, 0, S.height), v) ∈ S.orientedCarrier) :
    ∃ P : TangleB a c, (strands w).IsProduct S P ∧ S.IsRescaling P := by
  obtain ⟨ε, hε, hεh, hup, hdown⟩ := hS.exists_collar hv (Or.inr rfl)
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1⟩ := exists_isIncrDiffeo_add_one
    (show S.height - ε / 2 < S.height - ε / 3 by linarith)
  have h0 : Ψ 0 = 0 := hΨ0 0 (by linarith)
  have hd0 : ∀ z, z < S.height - ε / 2 → deriv Ψ z = 1 := by
    intro z hz
    have hev : Ψ =ᶠ[𝓝 z] fun s => s := by
      filter_upwards [Iio_mem_nhds hz] with s hs
      exact hΨ0 s (le_of_lt hs)
    rw [hev.deriv_eq]
    exact (hasDerivAt_id z).deriv
  -- the directions at the end points on the top line are vertical
  have hvert : ∀ x u, ((x, 0, S.height), u) ∈ S.orientedCarrier → u.1 = 0 ∧ u.2.1 = 0 := by
    intro x u hm
    obtain ⟨i, t, ht, -, k, -, rfl⟩ := (S.mem_orientedCarrier_face_iff (Or.inr rfl)).1 hm
    rcases ht with rfl | rfl
    · simp [(hv i).1.1, (hv i).1.2]
    · simp [(hv i).2.1, (hv i).2.2]
  -- the points of the stretched collar
  have key : ∀ x d ζ, ((x, 0, S.height), d) ∈ S.orientedCarrier → S.height - ε / 2 ≤ ζ →
      ζ ≤ S.height + 1 →
      ∃ p ∈ S.orientedCarrier, (((x, 0, ζ), d) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) =
        ((p.1.1, p.1.2.1, Ψ p.1.2.2), (p.2.1, p.2.2.1, deriv Ψ p.1.2.2 * p.2.2.2)) := by
    intro x d ζ hm hζ0 hζ1
    have hz := hΨ.apply_invFun ζ
    generalize Function.invFun Ψ ζ = z at hz
    have hz0 : S.height - ε / 2 ≤ z := by
      rw [← hΨ.strictMono.le_iff_le, hΨ0 _ le_rfl, hz]
      exact hζ0
    have hz1 : z ≤ S.height := by
      rw [← hΨ.strictMono.le_iff_le, hz, hΨ1 _ (by linarith)]
      exact hζ1
    have hdz := hΨ.deriv_pos z
    refine ⟨((x, 0, z), (deriv Ψ z)⁻¹ • d),
      hup x _ z (S.smul_mem_orientedCarrier hm (inv_pos.2 hdz)) ⟨by linarith, hz1⟩
        (abs_lt.2 ⟨by linarith, by linarith⟩), ?_⟩
    obtain ⟨d1, d2⟩ := hvert x d hm
    refine Prod.ext (Prod.ext rfl (Prod.ext rfl hz.symm)) (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp [d1]
    · simp [d2]
    · simp only [Prod.smul_snd, smul_eq_mul]
      rw [mul_inv_cancel_left₀ hdz.ne']
  refine ⟨S.rescale (fun x => x) Ψ isIncrDiffeo_id hΨ rfl h0,
    ⟨hw, rfl, ?_, hends, ?_⟩, _, _, isRescalingVia_rescale S isIncrDiffeo_id hΨ rfl h0⟩
  · show Ψ S.height = 1 + S.height
    rw [hΨ1 _ (by linarith)]
    ring
  · ext ⟨p, d⟩
    rw [mem_union, mem_image_add_iff, mem_orientedCarrier_rescale_height S hΨ h0]
    constructor
    · rintro ⟨⟨q, u⟩, hq, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      by_cases hqz : q.2.2 < S.height - ε / 2
      · -- below the collar the tangle is not moved
        left
        rw [hΨ0 _ hqz.le, hd0 _ hqz, one_mul]
        exact hq
      · -- a point of the collar goes to the collar or to the strands
        have hq1 : q.2.2 ≤ S.height := (S.snd_snd_mem_Icc_of_mem_orientedCarrier hq).2
        obtain ⟨hy, hfoot⟩ := hdown q u hq
          (abs_lt.2 ⟨by linarith [not_lt.1 hqz], by linarith⟩)
        obtain ⟨u1, u2⟩ := hvert _ u hfoot
        have hdz := hΨ.deriv_pos q.2.2
        have e2 : ((u.1, u.2.1, deriv Ψ q.2.2 * u.2.2) : ℝ × ℝ × ℝ) = deriv Ψ q.2.2 • u := by
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · simp [u1]
          · simp [u2]
          · simp
        have hfoot' := S.smul_mem_orientedCarrier hfoot hdz
        have hΨq0 : S.height - ε / 2 ≤ Ψ q.2.2 := by
          rw [← hΨ0 _ le_rfl]
          exact hΨ.strictMono.monotone (not_lt.1 hqz)
        have hΨq1 : Ψ q.2.2 ≤ S.height + 1 := by
          rw [← hΨ1 S.height (by linarith)]
          exact hΨ.strictMono.monotone hq1
        rw [e2, hy]
        by_cases hle : Ψ q.2.2 ≤ S.height
        · left
          exact hup _ _ _ hfoot' ⟨by linarith, hle⟩ (abs_lt.2 ⟨by linarith, by linarith⟩)
        · right
          obtain ⟨n, hn, h1, -, -, h4⟩ :=
            (mem_orientedCarrier_strands w _).1 ((hends _ _).2 hfoot')
          refine (mem_orientedCarrier_strands w _).2 ⟨n, hn, ?_, ?_, ⟨?_, ?_⟩, h4⟩
          · simpa using h1
          · simp
          · show 0 ≤ Ψ q.2.2 - S.height
            linarith [not_le.1 hle]
          · show Ψ q.2.2 - S.height ≤ 1
            linarith
    · rintro (hm | hm)
      · by_cases hpz : p.2.2 < S.height - ε / 2
        · refine ⟨(p, d), hm, ?_⟩
          rw [hΨ0 _ hpz.le, hd0 _ hpz, one_mul]
        · have hp1 : p.2.2 ≤ S.height := (S.snd_snd_mem_Icc_of_mem_orientedCarrier hm).2
          obtain ⟨hy, hfoot⟩ := hdown p d hm
            (abs_lt.2 ⟨by linarith [not_lt.1 hpz], by linarith⟩)
          have hp : p = (p.1, 0, p.2.2) := Prod.ext rfl (Prod.ext hy rfl)
          rw [hp]
          exact key _ _ _ hfoot (not_lt.1 hpz) (by linarith)
      · -- a point of the strands comes from the collar
        obtain ⟨n, hn, h1, h2, h3, h4⟩ := (mem_orientedCarrier_strands w _).1 hm
        have h1' : p.1 = 1 / 2 + n := by simpa using h1
        have h2' : p.2.1 = 0 := by simpa using h2
        have h3' : 0 ≤ p.2.2 - S.height ∧ p.2.2 - S.height ≤ 1 := h3
        have hfoot : ((p.1, 0, S.height), d) ∈ S.orientedCarrier :=
          (hends _ _).1 ((mem_orientedCarrier_strands w _).2
            ⟨n, hn, h1', rfl, ⟨le_rfl, zero_le_one⟩, h4⟩)
        have hp : p = (p.1, 0, p.2.2) := Prod.ext rfl (Prod.ext h2' rfl)
        rw [hp]
        exact key _ _ _ hfoot (by linarith [h3'.1]) (by linarith [h3'.2])

/-! ### The identity laws -/

/-- The parallel strands have straight ends. -/
theorem strands_hasStraightEnds (w : List Bool) : (strands w).HasStraightEnds := by
  intro i
  have hd : ∀ t, deriv ((strands w).arc i) t = (0, 0, if w.get i then -1 else 1) := fun t =>
    Curve.deriv_strand _ _ _ t
  refine ⟨⟨1, one_pos, fun t _ => ?_⟩, by rw [hd, hd]⟩
  rw [hd, hd, strands_arc, strands_arc, strands_arc, strands_arc]
  constructor <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> cases w.get i <;>
    simp [sub_eq_add_neg]

/-- The velocities of the parallel strands are vertical. -/
theorem deriv_strands_arc (w : List Bool) (i : Fin w.length) (t : ℝ) :
    deriv ((strands w).arc i) t = (0, 0, if w.get i then -1 else 1) :=
  Curve.deriv_strand _ _ _ t

/-- A tangle none of whose arcs is tangent to the top or bottom face at an end point is isotopic
to a tangle `S` which has a product with the parallel strands of its word of signs on the bottom
line, put under it; and this product is isotopic to the tangle. -/
theorem exists_isProduct_strands_isotopic_of_transversal (T : TangleB a c)
    (ht : ∀ i, (deriv (T.arc i) 0).2.2 ≠ 0 ∧ (deriv (T.arc i) 1).2.2 ≠ 0) :
    ∃ S P : TangleB a c, T.IsotopicB S ∧ S.IsProduct (strands T.botWord) P ∧ P.IsotopicB T := by
  obtain ⟨R, hR, hRw, htR, hup, hdown⟩ :=
    exists_isRescaling_ends_match (strands T.botWord) ht (strands_topWord _).symm
  obtain ⟨S, hi, hs, he, hvS⟩ := exists_fixedEndIsotopic_hasStraightEnds R htR
  have hends := ends_iff_of_hasStraightEnds hs (strands_hasStraightEnds T.botWord) hvS
    (fun i => by simp [deriv_strands_arc])
    (fun x => by
      simp only [fun i => (he i).1]
      exact hup x)
    (fun x => by
      simp only [fun i => (he i).2]
      exact hdown x)
  obtain ⟨P, hP, hSP⟩ := hs.exists_isProduct_strands hvS (hi.width_eq.symm.trans hRw) hends
  have hTS : T.IsotopicB S := IsotopicB.of_rescaling hR hi
  exact ⟨S, P, hTS, hP, hSP.symm.isotopic.trans hTS.symm⟩

/-- A tangle none of whose arcs is tangent to the top or bottom face at an end point is isotopic
to a tangle `S` which has a product with the parallel strands of its word of signs on the top
line, put on top of it; and this product is isotopic to the tangle. -/
theorem exists_strands_isProduct_isotopic_of_transversal (T : TangleB a c)
    (ht : ∀ i, (deriv (T.arc i) 0).2.2 ≠ 0 ∧ (deriv (T.arc i) 1).2.2 ≠ 0) :
    ∃ S P : TangleB a c, T.IsotopicB S ∧ (strands T.topWord).IsProduct S P ∧ P.IsotopicB T := by
  obtain ⟨R, hR, hRw, htR, hup, hdown⟩ :=
    exists_isRescaling_lower_ends_match (strands T.topWord) ht (strands_botWord _)
  obtain ⟨S, hi, hs, he, hvS⟩ := exists_fixedEndIsotopic_hasStraightEnds R htR
  have hh : S.height = R.height := hi.height_eq.symm
  have hends := ends_iff_of_hasStraightEnds (strands_hasStraightEnds T.topWord) hs
    (fun i => by simp [deriv_strands_arc]) hvS
    (fun x => by
      simp only [fun i => (he i).2, hh]
      exact hup x)
    (fun x => by
      simp only [fun i => (he i).1, hh]
      exact hdown x)
  obtain ⟨P, hP, hSP⟩ := hs.exists_strands_isProduct hvS (hRw.trans hi.width_eq) hends
  have hTS : T.IsotopicB S := IsotopicB.of_rescaling hR hi
  exact ⟨S, P, hTS, hP, hSP.symm.isotopic.trans hTS.symm⟩

/-- **The parallel strands are a unit of the product, on the bottom.**  Every tangle is isotopic
to a tangle `S` which has a product with the parallel strands of its word of signs on the bottom
line, put under it; and this product is isotopic to the tangle. -/
theorem exists_isotopic_isProduct_strands (T : TangleB a c) :
    ∃ S P : TangleB a c, T.IsotopicB S ∧ S.IsProduct (strands T.botWord) P ∧ P.IsotopicB T := by
  obtain ⟨R, hi, -, -, -, ht⟩ := exists_fixedEndIsotopic_transversal T
  obtain ⟨S, P, hS, hP, hPR⟩ := exists_isProduct_strands_isotopic_of_transversal R ht
  rw [← hi.isotopic.botWord_eq] at hP
  exact ⟨S, P, hi.isotopic.trans hS, hP, hPR.trans hi.isotopic.symm⟩

/-- **The parallel strands are a unit of the product, on the top.**  Every tangle is isotopic
to a tangle `S` which has a product with the parallel strands of its word of signs on the top
line, put on top of it; and this product is isotopic to the tangle. -/
theorem exists_isotopic_strands_isProduct (T : TangleB a c) :
    ∃ S P : TangleB a c, T.IsotopicB S ∧ (strands T.topWord).IsProduct S P ∧ P.IsotopicB T := by
  obtain ⟨R, hi, -, -, -, ht⟩ := exists_fixedEndIsotopic_transversal T
  obtain ⟨S, P, hS, hP, hPR⟩ := exists_strands_isProduct_isotopic_of_transversal R ht
  rw [← hi.isotopic.topWord_eq] at hP
  exact ⟨S, P, hi.isotopic.trans hS, hP, hPR.trans hi.isotopic.symm⟩

end TangleB
