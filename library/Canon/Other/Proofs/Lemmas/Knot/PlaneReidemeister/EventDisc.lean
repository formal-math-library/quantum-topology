import Canon.Other.Proofs.Knot.Diagram.PlaneMoves
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Family
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Compact

/-!
# Small discs round a point of the projection

If every branch through a point of a projection moves away from it with increasing distance on
both sides, then a small round disc round the point meets the projection in one short arc of
each of these branches, crossing the circle there with nonzero radial speed.
-/

noncomputable section

open Set Filter Topology

namespace Canon

/-- The square of the distance between two points of the plane. -/
def sqDist (c x : ℝ × ℝ) : ℝ := (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2

/-- Half the rate at which a point moving with velocity `v` increases its squared distance from
`c`. -/
def radialRate (c x v : ℝ × ℝ) : ℝ := (x.1 - c.1) * v.1 + (x.2 - c.2) * v.2

@[fun_prop]
lemma continuous_sqDist (c : ℝ × ℝ) : Continuous (sqDist c) := by
  unfold sqDist
  fun_prop

lemma sqDist_pos {c x : ℝ × ℝ} (h : x ≠ c) : 0 < sqDist c x := by
  have h' : x.1 - c.1 ≠ 0 ∨ x.2 - c.2 ≠ 0 := by
    by_contra! h₀
    exact h (Prod.ext (sub_eq_zero.1 h₀.1) (sub_eq_zero.1 h₀.2))
  rcases h' with h' | h'
  · exact add_pos_of_pos_of_nonneg (pow_two_pos_of_ne_zero h') (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_two_pos_of_ne_zero h')

lemma hasDerivAt_sqDist {c : ℝ × ℝ} {f : ℝ → ℝ × ℝ} {f' : ℝ × ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => sqDist c (f s)) (2 * radialRate c (f t) f') t := by
  have h₁ := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hf).sub_const c.1
  have h₂ := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hf).sub_const c.2
  refine ((h₁.pow 2).add (h₂.pow 2)).congr_deriv ?_
  simp only [radialRate, Function.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd']
  ring

namespace CurveFamily

variable {F : CurveFamily} {τ₀ : ℝ} {k : ℕ}

/-- Branches that leave a point with increasing distance are cut out by a small disc round it. -/
theorem exists_eventDisc (a : Fin k → Fin F.numComponents × ℝ) (x₀ : ℝ × ℝ)
    (hx : ∀ p : Fin F.numComponents × ℝ,
      F.plane p.1 (τ₀, p.2) = x₀ ↔ ∃ l, SameParam (a l) p)
    (hdist : ∀ l l', SameParam (a l) (a l') → l = l')
    (haway : ∀ l, ∀ᶠ r in 𝓝 (0 : ℝ), r ≠ 0 → 0 < r * radialRate x₀
      (F.plane (a l).1 (τ₀, (a l).2 + r)) (partialParam (F.plane (a l).1) (τ₀, (a l).2 + r)))
    {X : Set (ℝ × ℝ)} (hX : X.Finite) (hx₀ : x₀ ∉ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ R > 0, ∃ arc : Fin k → DiagramArc F.numComponents,
      (∀ l, (arc l).component = (a l).1 ∧ (a l).2 - ε < (arc l).start ∧
        (arc l).finish < (a l).2 + ε ∧ (arc l).start < (a l).2 ∧ (a l).2 < (arc l).finish) ∧
      (∀ p : Fin F.numComponents × ℝ, F.plane p.1 (τ₀, p.2) ∈ roundDisc x₀ R ↔
        ∃ l, (arc l).Contains p) ∧
      (∀ l l' p, (arc l).Contains p → (arc l').Contains p → l = l') ∧
      (∀ l, (∀ t ∈ Ioo (arc l).start (arc l).finish,
          F.plane (arc l).component (τ₀, t) ∈ openRoundDisc x₀ R) ∧
        (∀ t ∈ ({(arc l).start, (arc l).finish} : Set ℝ),
          sqDist x₀ (F.plane (arc l).component (τ₀, t)) = R ^ 2) ∧
        radialRate x₀ (F.plane (arc l).component (τ₀, (arc l).start))
          (partialParam (F.plane (arc l).component) (τ₀, (arc l).start)) < 0 ∧
        0 < radialRate x₀ (F.plane (arc l).component (τ₀, (arc l).finish))
          (partialParam (F.plane (arc l).component) (τ₀, (arc l).finish))) ∧
      ∀ y ∈ X, y ∉ roundDisc x₀ R := by
  -- a common window, short, apart from the other branches and without turning back
  obtain ⟨δ, hδ, hδε, hδ4, hδsep, hδaway⟩ : ∃ δ > 0, δ < ε ∧ δ < 1 / 4 ∧
      (∀ l l' (m : ℤ), (a l).1 = (a l').1 → l ≠ l' → 2 * δ ≤ |(a l').2 - (a l).2 + m|) ∧
      ∀ l r, |r| ≤ δ → r ≠ 0 → 0 < r * radialRate x₀ (F.plane (a l).1 (τ₀, (a l).2 + r))
        (partialParam (F.plane (a l).1) (τ₀, (a l).2 + r)) := by
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 haway)
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < η ∧ δ < ε ∧ δ < 1 / 4 ∧
        ∀ l l', (a l).1 = (a l').1 → l ≠ l' → 2 * δ ≤ |(a l').2 - (a l).2 -
          round ((a l').2 - (a l).2)| := by
      refine eventually_nhdsWithin_of_eventually_nhds ((eventually_lt_nhds hη).and
        ((eventually_lt_nhds hε).and ((eventually_lt_nhds (by norm_num)).and
          (eventually_all.2 fun l => eventually_all.2 fun l' => ?_))))
      by_cases hc : (a l).1 = (a l').1 ∧ l ≠ l'
      · have hpos : 0 < |(a l').2 - (a l).2 - round ((a l').2 - (a l).2)| :=
          abs_pos.2 fun h => hc.2 (hdist l l' ⟨hc.1, round ((a l').2 - (a l).2), by linarith⟩)
        filter_upwards [eventually_le_nhds (half_pos hpos)] with δ hδ _ _
        linarith
      · exact Eventually.of_forall fun δ h₁ h₂ => absurd ⟨h₁, h₂⟩ hc
    obtain ⟨δ, ⟨h₁, h₂, h₃, h₄⟩, hδ⟩ := (hev.and self_mem_nhdsWithin).exists
    refine ⟨δ, hδ, h₂, h₃, fun l l' m hc hne => (h₄ l l' hc hne).trans ?_, fun l r hr hr0 =>
      hball (by simpa using hr.trans_lt h₁) l hr0⟩
    simpa [sub_eq_add_neg] using round_le ((a l').2 - (a l).2) (-m)
  let f : Fin k → ℝ → ℝ := fun l t => sqDist x₀ (F.plane (a l).1 (τ₀, t))
  have hf : ∀ l t, HasDerivAt (f l) (2 * radialRate x₀ (F.plane (a l).1 (τ₀, t))
      (partialParam (F.plane (a l).1) (τ₀, t))) t := fun l t =>
    hasDerivAt_sqDist (F.hasDerivAt_plane _ _ _)
  have hfc : ∀ l, Continuous (f l) := fun l =>
    continuous_iff_continuousAt.2 fun t => (hf l t).continuousAt
  have hinc : ∀ l, StrictMonoOn (f l) (Icc (a l).2 ((a l).2 + δ)) := fun l => by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (hfc l).continuousOn fun t ht => ?_
    rw [interior_Icc] at ht
    have h := hδaway l (t - (a l).2) (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (sub_pos.2 ht.1).ne'
    rw [add_sub_cancel] at h
    rw [(hf l t).deriv]
    linarith [pos_of_mul_pos_right h (sub_pos.2 ht.1).le]
  have hdec : ∀ l, StrictAntiOn (f l) (Icc ((a l).2 - δ) (a l).2) := fun l => by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (hfc l).continuousOn fun t ht => ?_
    rw [interior_Icc] at ht
    have h := hδaway l (t - (a l).2) (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (sub_neg.2 ht.2).ne
    rw [add_sub_cancel] at h
    rw [(hf l t).deriv]
    nlinarith [sub_neg.2 ht.2]
  have hf0 : ∀ l, f l (a l).2 = 0 := fun l => by
    simp only [f, (hx (a l)).2 ⟨l, rfl, 0, by simp⟩, sqDist]
    ring
  -- what lies outside the windows keeps away from the point
  let B : Fin F.numComponents → Set ℝ := fun i => Icc (0 : ℝ) 1 ∩
    (⋃ l ∈ {l | (a l).1 = i}, ⋃ m : ℤ, (fun t : ℝ => t + m - (a l).2) ⁻¹' Ioo (-δ) δ)ᶜ
  let K : Set (ℝ × ℝ) := (⋃ i, (fun t => F.plane i (τ₀, t)) '' B i) ∪ X
  have hK : IsCompact K := (isCompact_iUnion fun i => (isCompact_Icc.inter_right
    (isOpen_biUnion fun l _ => isOpen_iUnion fun m =>
      isOpen_Ioo.preimage (by fun_prop)).isClosed_compl).image (by
        have := (F.contDiff_plane i).continuous
        fun_prop)).union hX.isCompact
  have hK₀ : ∀ y ∈ K, 0 < sqDist x₀ y := fun y hy => sqDist_pos fun e => by
    subst e
    rcases hy with hy | hy
    · simp only [mem_iUnion, mem_image] at hy
      obtain ⟨i, t, ⟨-, ht⟩, he⟩ := hy
      obtain ⟨l, hl, m, hm⟩ := (hx (i, t)).1 he
      simp only [mem_compl_iff, mem_iUnion, mem_preimage, not_exists] at ht
      refine ht l hl (-m) ?_
      simp only at hm
      rw [hm]
      push_cast
      constructor <;> linarith
    · exact hx₀ hy
  obtain ⟨μ, hμ, hμK⟩ := hK.exists_forall_le' (continuous_sqDist x₀).continuousOn hK₀
  obtain ⟨R, hR, hRμ, hRf⟩ : ∃ R > 0, R ^ 2 < μ ∧
      ∀ l, R ^ 2 < f l ((a l).2 - δ) ∧ R ^ 2 < f l ((a l).2 + δ) := by
    have hev : ∀ᶠ R in 𝓝[>] (0 : ℝ), R ^ 2 < μ ∧
        ∀ l, R ^ 2 < f l ((a l).2 - δ) ∧ R ^ 2 < f l ((a l).2 + δ) := by
      have ht : Tendsto (fun R : ℝ => R ^ 2) (𝓝[>] 0) (𝓝 0) :=
        ((continuous_pow 2).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
      refine (ht.eventually (gt_mem_nhds hμ)).and (eventually_all.2 fun l =>
        (ht.eventually (gt_mem_nhds ?_)).and (ht.eventually (gt_mem_nhds ?_)))
      · exact hf0 l ▸ hdec l ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
      · exact hf0 l ▸ hinc l ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    obtain ⟨R, hR, hR0⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨R, hR0, hR⟩
  have hR2 : 0 < R ^ 2 := pow_pos hR 2
  have hL : ∀ l, ∃ L ∈ Ioo ((a l).2 - δ) (a l).2, f l L = R ^ 2 := fun l => by
    obtain ⟨L, hL, hLf⟩ := intermediate_value_Ioo' (show (a l).2 - δ ≤ (a l).2 by linarith)
      (hfc l).continuousOn ⟨(hf0 l).trans_lt hR2, (hRf l).1⟩
    exact ⟨L, hL, hLf⟩
  have hU : ∀ l, ∃ U ∈ Ioo (a l).2 ((a l).2 + δ), f l U = R ^ 2 := fun l => by
    obtain ⟨U, hU, hUf⟩ := intermediate_value_Ioo (show (a l).2 ≤ (a l).2 + δ by linarith)
      (hfc l).continuousOn ⟨(hf0 l).trans_lt hR2, (hRf l).2⟩
    exact ⟨U, hU, hUf⟩
  choose L hL hLf using hL
  choose U hU hUf using hU
  let arc : Fin k → DiagramArc F.numComponents := fun l =>
    ⟨(a l).1, L l, U l, (hL l).2.trans (hU l).1, by linarith [(hL l).1, (hU l).2]⟩
  -- within a window the disc cuts out the arc
  have hwin : ∀ l t, |t - (a l).2| < δ → (f l t ≤ R ^ 2 ↔ t ∈ Icc (L l) (U l)) ∧
      (t ∈ Ioo (L l) (U l) → f l t < R ^ 2) := fun l t ht => by
    rw [abs_lt] at ht
    rcases le_total t (a l).2 with hta | hat
    · have hl : L l ∈ Icc ((a l).2 - δ) (a l).2 := ⟨(hL l).1.le, (hL l).2.le⟩
      have hm : t ∈ Icc ((a l).2 - δ) (a l).2 := ⟨by linarith, hta⟩
      refine ⟨?_, fun h => hLf l ▸ hdec l hl hm h.1⟩
      rw [← hLf l, (hdec l).le_iff_ge hm hl]
      exact ⟨fun h => ⟨h, hta.trans (hU l).1.le⟩, fun h => h.1⟩
    · have hu : U l ∈ Icc (a l).2 ((a l).2 + δ) := ⟨(hU l).1.le, (hU l).2.le⟩
      have hm : t ∈ Icc (a l).2 ((a l).2 + δ) := ⟨hat, by linarith⟩
      refine ⟨?_, fun h => hUf l ▸ hinc l hm hu h.2⟩
      rw [← hUf l, (hinc l).le_iff_le hm hu]
      exact ⟨fun h => ⟨(hL l).2.le.trans hat, h⟩, fun h => h.2⟩
  have hnear : ∀ l t, t ∈ Icc (L l) (U l) → |t - (a l).2| < δ := fun l t ht =>
    abs_lt.2 ⟨by linarith [ht.1, (hL l).1], by linarith [ht.2, (hU l).2]⟩
  refine ⟨R, hR, arc, fun l => ⟨rfl, ?_, ?_, (hL l).2, (hU l).1⟩, fun p => ⟨fun hp => ?_, ?_⟩,
    fun l l' p hl hl' => ?_, fun l => ⟨fun t ht => (hwin l t (hnear l t (Ioo_subset_Icc_self ht))).2
      ht, ?_, ?_, ?_⟩, fun y hy h => ?_⟩
  · show (a l).2 - ε < L l
    linarith [(hL l).1]
  · show U l < (a l).2 + ε
    linarith [(hU l).2]
  · by_contra hno
    have hmem : F.plane p.1 (τ₀, p.2) ∈ K := Or.inl (mem_iUnion.2 ⟨p.1, Int.fract p.2,
      ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, fun hm => hno ?_⟩, by
        show F.plane p.1 (τ₀, Int.fract p.2) = _
        rw [← F.plane_add_int p.1 τ₀ (Int.fract p.2) ⌊p.2⌋, Int.fract_add_floor]⟩)
    · exact not_lt.2 (hμK _ hmem) (lt_of_le_of_lt hp hRμ)
    · simp only [mem_iUnion, mem_preimage] at hm
      obtain ⟨l, hl, m, hm⟩ := hm
      rw [← Int.self_sub_floor] at hm
      refine ⟨l, hl.symm, m - ⌊p.2⌋, ((hwin l _ ?_).1).1 ?_⟩
      · push_cast
        exact abs_lt.2 ⟨by linarith [hm.1], by linarith [hm.2]⟩
      · show sqDist x₀ (F.plane (a l).1 (τ₀, _)) ≤ _
        rw [hl, F.plane_add_int]
        exact hp
  · rintro ⟨l, hl, m, hm⟩
    have h := ((hwin l _ (hnear l _ hm)).1).2 hm
    simp only [f, plane_add_int] at h
    show sqDist x₀ (F.plane p.1 (τ₀, p.2)) ≤ R ^ 2
    rwa [hl]
  · by_contra hne
    obtain ⟨h₁, m, hm⟩ := hl
    obtain ⟨h₂, m', hm'⟩ := hl'
    have h3 := hδsep l l' (m - m') (h₁.symm.trans h₂) hne
    have h4 := abs_lt.1 (hnear l _ hm)
    have h5 := abs_lt.1 (hnear l' _ hm')
    push_cast at h3
    rcases le_abs.1 h3 with h | h <;> linarith
  · rintro t (rfl | rfl)
    exacts [hLf l, hUf l]
  · have h := hδaway l (L l - (a l).2) (abs_le.2 ⟨by linarith [(hL l).1],
      by linarith [(hL l).2]⟩) (sub_neg.2 (hL l).2).ne
    rw [add_sub_cancel] at h
    show radialRate x₀ (F.plane (a l).1 (τ₀, L l)) _ < 0
    nlinarith [sub_neg.2 (hL l).2]
  · have h := hδaway l (U l - (a l).2) (abs_le.2 ⟨by linarith [(hU l).1],
      by linarith [(hU l).2]⟩) (sub_pos.2 (hU l).1).ne'
    rw [add_sub_cancel] at h
    exact pos_of_mul_pos_right h (sub_pos.2 (hU l).1).le
  · exact not_lt.2 (hμK y (Or.inr hy)) (lt_of_le_of_lt h hRμ)

end CurveFamily

end Canon
