/-
Near its ends, a family of tangles is steep with respect to a linear function.
-/
import Canon.Lemmas.Tangle.FramedStraighten
import Canon.Lemmas.Tangle.Upright

/-!
# The ends of the tangles of a family

Over a compact interval of times, the points of the tangles near an end point lie on one arc, close
to its end.  If the function `z + k x` changes there in the direction of the box, at all times, then
the tangles are steep near the end point, with a uniform radius.
-/

open Function Metric Set Filter Topology
open scoped ContDiff

noncomputable section

namespace TangleB

variable {a c : ℕ} {T : ℝ → TangleB a c} {e : Fin a × Bool}

/-- The velocity at an end, directed into the tangle. -/
def inward (S : TangleB a c) (e : Fin a × Bool) : ℝ × ℝ × ℝ :=
  (if e.2 then (-1 : ℝ) else 1) • deriv (S.arc e.1) (if e.2 then 1 else 0)

theorem inward_nonneg (S : TangleB a c) (e : Fin a × Bool) :
    0 ≤ (S.height - 2 * (S.endPoint e).2.2) * (S.inward e).2.2 := by
  obtain ⟨i, b⟩ := e
  have hh := S.height_pos
  rcases (S.endPoint_mem_endLines (i, b)).2.2.2 with hz | hz <;> rw [hz] <;> cases b
  · exact mul_nonneg (by linarith) (by simpa [inward] using (S.deriv_arc_snd_snd_of_bot i).1 hz)
  · exact mul_nonneg (by linarith) (by simpa [inward] using (S.deriv_arc_snd_snd_of_bot i).2 hz)
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
      (by simpa [inward] using (S.deriv_arc_snd_snd_of_top i).1 hz)
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
      (by simpa [inward] using (S.deriv_arc_snd_snd_of_top i).2 hz)

/-- A number `k` such that the function `z + k x` changes in the direction of the box from the end
`e` on. -/
def slope (S : TangleB a c) (e : Fin a × Bool) : ℝ :=
  (S.height - 2 * (S.endPoint e).2.2) / S.height * ((S.inward e).1 / (1 + (S.inward e).1 ^ 2))

theorem abs_slope_le (S : TangleB a c) (e : Fin a × Bool) : |S.slope e| ≤ 1 := by
  have hh := S.height_pos
  obtain ⟨w, hw⟩ : ∃ w, (S.inward e).1 = w := ⟨_, rfl⟩
  have h1 : |w / (1 + w ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos (show 0 < 1 + w ^ 2 by positivity), div_le_one (by positivity),
      ← sq_abs w]
    nlinarith [sq_nonneg (|w| - 1)]
  rw [slope, hw]
  rcases (S.endPoint_mem_endLines e).2.2.2 with hz | hz <;> rw [hz]
  · simpa [hh.ne'] using h1
  · rwa [show (S.height - 2 * S.height) / S.height = -1 by field_simp; ring, neg_one_mul, abs_neg]

theorem slope_pos (S : TangleB a c) (e : Fin a × Bool) (h : proj (S.inward e) ≠ 0) :
    0 < (S.height - 2 * (S.endPoint e).2.2) * slopeHeight (S.slope e) (S.inward e) := by
  have hh := S.height_pos
  have h0 := S.inward_nonneg e
  rw [slopeHeight_apply, slope]
  obtain ⟨⟨x, y, z⟩, hw⟩ : ∃ w, S.inward e = w := ⟨_, rfl⟩
  rw [hw] at h h0 ⊢
  have hsq : (S.height - 2 * (S.endPoint e).2.2) ^ 2 = S.height ^ 2 := by
    rcases (S.endPoint_mem_endLines e).2.2.2 with hz | hz <;> rw [hz] <;> ring
  have key : (S.height - 2 * (S.endPoint e).2.2) *
      (z + (S.height - 2 * (S.endPoint e).2.2) / S.height * (x / (1 + x ^ 2)) * x) =
      (S.height - 2 * (S.endPoint e).2.2) * z + S.height * (x ^ 2 / (1 + x ^ 2)) := by
    rw [mul_add, show ∀ A B C D E : ℝ, A * (B / C * (D / E) * D) = A * B / C * (D ^ 2 / E) from
      fun A B C D E => by ring, ← sq, hsq, sq S.height, mul_div_cancel_right₀ _ hh.ne']
  change 0 < (S.height - 2 * (S.endPoint e).2.2) *
    (z + (S.height - 2 * (S.endPoint e).2.2) / S.height * (x / (1 + x ^ 2)) * x)
  rw [key]
  rcases eq_or_ne x 0 with rfl | hx
  · have hz : z ≠ 0 := fun hz => h (by rw [hz]; rfl)
    simpa using lt_of_le_of_ne h0 fun h1 => by
      rcases mul_eq_zero.1 h1.symm with h2 | h2
      · rw [h2] at hsq
        exact (pow_pos hh 2).ne (by simpa using hsq)
      · exact hz h2
  · have : 0 < S.height * (x ^ 2 / (1 + x ^ 2)) := by positivity
    linarith

theorem IsSmoothFamily.contDiff_slope (hT : IsSmoothFamily T) (e : Fin a × Bool) :
    ContDiff ℝ ∞ fun s => (T s).slope e := by
  have h1 : ContDiff ℝ ∞ fun s => (T s).endPoint e :=
    (hT.contDiff_arc e.1).comp (contDiff_id.prodMk contDiff_const)
  have h2 : ContDiff ℝ ∞ fun s => (T s).inward e :=
    ((Reidemeister.Smooth.contDiff_deriv_moving (γ := fun s => (T s).arc e.1)
      (hT.contDiff_arc e.1)).comp (contDiff_id.prodMk contDiff_const)).const_smul _
  simp only [slope, hT.height_eq _ 0]
  exact ((contDiff_const.sub (contDiff_const.mul h1.snd.snd)).div_const _).mul
    (h2.fst.div (contDiff_const.add (h2.fst.pow 2)) fun s => by positivity)

theorem eventually_forall_lt {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {f : X → ℝ} (hf : Continuous f) (h : ∀ x ∈ K, 0 < f x) :
    ∀ᶠ R in 𝓝 (0 : ℝ), ∀ x ∈ K, R < f x := by
  obtain ⟨R, hR, h⟩ := hK.exists_forall_le' hf.continuousOn h
  filter_upwards [gt_mem_nhds hR] with R' hR' x hx
  exact hR'.trans_le (h x hx)

/-- Near an end point, at all times, there is only the end of its arc. -/
theorem IsSmoothFamily.eventually_near (hT : IsSmoothFamily T) (e : Fin a × Bool) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ R in 𝓝 (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ (T s).orientedCarrier,
      dist q.1 ((T s).endPoint e) < R → ∃ t ∈ Icc (0 : ℝ) 1 ∩ ball (if e.2 then 1 else 0) δ,
        ∃ κ : ℝ, 0 < κ ∧ q = ((T s).arc e.1 t, κ • deriv ((T s).arc e.1) t) := by
  have he : (if e.2 then 1 else 0 : ℝ) ∈ Icc (0 : ℝ) 1 := by split_ifs <;> simp
  have hd : ∀ {γ : ℝ × ℝ → ℝ × ℝ × ℝ}, ContDiff ℝ ∞ γ →
      Continuous fun x => dist (γ x) ((T x.1).endPoint e) := fun hγ =>
    hγ.continuous.dist ((hT.contDiff_arc e.1).continuous.comp
      (continuous_fst.prodMk continuous_const))
  have h1 : ∀ i, ∀ᶠ R in 𝓝 (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 \
      {t | i = e.1 ∧ t ∈ ball (if e.2 then 1 else 0) δ}),
      R < dist ((T x.1).arc i x.2) ((T x.1).endPoint e) := fun i =>
    eventually_forall_lt (isCompact_Icc.prod (isCompact_Icc.diff (isOpen_const.and isOpen_ball)))
      (hd (hT.contDiff_arc i)) fun x ⟨_, hx, hx'⟩ => dist_pos.2 fun h => by
        obtain ⟨h1, h2⟩ := (T x.1).arc_injective _ _ _ hx _ he h
        exact hx' ⟨h1, h2 ▸ mem_ball_self hδ⟩
  have h2 : ∀ j, ∀ᶠ R in 𝓝 (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      R < dist ((T x.1).circle j x.2) ((T x.1).endPoint e) := fun j =>
    eventually_forall_lt (isCompact_Icc.prod isCompact_Icc) (hd (hT.contDiff_circle j)) fun x _ =>
      dist_pos.2 fun h => (T x.1).arc_ne_circle _ _ _ he _ h.symm
  filter_upwards [eventually_all.2 h1, eventually_all.2 h2] with R h1 h2 s hs q hq hR
  rcases hq with ⟨i, t, ht, κ, hκ, rfl⟩ | ⟨j, t, κ, hκ, rfl⟩
  · by_cases h : i = e.1 ∧ t ∈ ball (if e.2 then 1 else 0) δ
    · obtain ⟨rfl, h⟩ := h
      exact ⟨t, ⟨ht, h⟩, κ, hκ, rfl⟩
    · exact absurd hR (h1 i (s, t) ⟨hs, ht, h⟩).not_gt
  · obtain ⟨t', ht', e'⟩ := ((T s).circle_periodic j).exists_mem_Ico₀ one_pos t
    exact absurd (e' ▸ hR) (h2 j (s, t') ⟨hs, Ico_subset_Icc_self ht'⟩).not_gt

/-- **The tangles of a family are steep near an end point**, with a uniform radius, if the function
`z + k x` changes in the direction of the box from this end on. -/
theorem IsSmoothFamily.eventually_isSteep (hT : IsSmoothFamily T) (e : Fin a × Bool) {k : ℝ → ℝ}
    (hk : Continuous k) (h : ∀ s ∈ Icc (0 : ℝ) 1,
      0 < ((T s).height - 2 * ((T s).endPoint e).2.2) * slopeHeight (k s) ((T s).inward e)) :
    ∀ᶠ R in 𝓝 (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, IsSteep (T s) ((T s).endPoint e) (k s) R := by
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, (if e.2 then 1 else 0) = τ := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, (if e.2 then -1 else 1) = σ := ⟨_, rfl⟩
  have hA := (hT.contDiff_arc e.1).continuous
  have hD := (Reidemeister.Smooth.contDiff_deriv_moving (γ := fun s => (T s).arc e.1)
    (hT.contDiff_arc e.1)).continuous
  have he : ∀ s, (T s).endPoint e = (T s).arc e.1 τ := fun s => by rw [endPoint, hτ]
  have h1 : ∀ᶠ t in 𝓝 τ, ∀ s ∈ Icc (0 : ℝ) 1, 0 < ((T s).height - 2 * ((T s).arc e.1 τ).2.2) *
      (σ * slopeHeight (k s) (deriv ((T s).arc e.1) t)) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    simp_rw [hT.height_eq _ 0]
    refine continuousAt_const.eventually_lt (Continuous.continuousAt ?_) ?_
    · have h2 := hD.comp continuous_swap
      exact (continuous_const.sub (continuous_const.mul
        (hA.comp (continuous_snd.prodMk continuous_const)).snd.snd)).mul (continuous_const.mul
          (h2.snd.snd.add ((hk.comp continuous_snd).mul h2.fst)))
    · have := h s hs
      rwa [he, inward, hτ, hσ, map_smul, smul_eq_mul, hT.height_eq s 0] at this
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 h1
  filter_upwards [hT.eventually_near e (lt_min hδ one_pos)] with R hR s hs
  rw [hτ] at hR
  have hC : Convex ℝ (Icc (0 : ℝ) 1 ∩ ball τ (min δ 1)) := (convex_Icc 0 1).inter (convex_ball _ _)
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1 ∩ ball τ (min δ 1), 0 < ((T s).height -
      2 * ((T s).arc e.1 τ).2.2) * (σ * slopeHeight (k s) (deriv ((T s).arc e.1) t)) :=
    fun t ht => hb t (ball_subset_ball (min_le_left _ _) ht.2) s hs
  have hmvt : ∀ t ∈ Icc (0 : ℝ) 1 ∩ ball τ (min δ 1), ∀ t' ∈ Icc (0 : ℝ) 1 ∩ ball τ (min δ 1),
      ∃ x ∈ Icc (0 : ℝ) 1 ∩ ball τ (min δ 1), slopeHeight (k s) ((T s).arc e.1 t') -
        slopeHeight (k s) ((T s).arc e.1 t) =
          slopeHeight (k s) (deriv ((T s).arc e.1) x) * (t' - t) := fun t ht t' ht' => by
    obtain ⟨x, hx, h⟩ := domain_mvt (f := fun t => slopeHeight (k s) ((T s).arc e.1 t))
      (fun x _ => ((slopeHeight (k s)).hasFDerivAt.comp_hasDerivAt x (((T s).arc_contDiff
        e.1).differentiable (by simp) x).hasDerivAt).hasFDerivAt.hasFDerivWithinAt) hC ht ht'
    exact ⟨x, hC.segment_subset ht ht' hx, by simpa [mul_comm] using h⟩
  have hnear : ∀ p ∈ (T s).carrier, dist p ((T s).endPoint e) < R →
      ∃ t ∈ Icc (0 : ℝ) 1 ∩ ball τ (min δ 1), p = (T s).arc e.1 t := fun p hp hd => by
    obtain ⟨v, hv⟩ := (T s).mem_carrier_iff_exists.1 hp
    obtain ⟨t, ht, κ, hκ, h⟩ := hR s hs _ hv hd
    exact ⟨t, ht, congrArg Prod.fst h⟩
  refine ⟨fun q hq hd h0 => ?_, fun p hp p' hp' h => ?_, fun p hp hd hne => ?_⟩
  · obtain ⟨t, ht, κ, hκ, rfl⟩ := hR s hs q hq hd
    rw [map_smul, smul_eq_mul, mul_eq_zero, or_iff_right hκ.ne'] at h0
    simpa [h0] using hpos t ht
  · obtain ⟨t, ht, rfl⟩ := hnear p hp.1 hp.2
    obtain ⟨t', ht', rfl⟩ := hnear p' hp'.1 hp'.2
    obtain ⟨x, hx, e'⟩ := hmvt t ht t' ht'
    rw [h, sub_self, eq_comm, mul_eq_zero, sub_eq_zero] at e'
    rcases e' with e' | e'
    · simpa [e'] using hpos x hx
    · rw [e']
  · obtain ⟨t, ht, rfl⟩ := hnear p hp hd
    rw [he] at hne ⊢
    have hτ' : τ ∈ Icc (0 : ℝ) 1 ∩ ball τ (min δ 1) :=
      ⟨by rw [← hτ]; split_ifs <;> simp, mem_ball_self (lt_min hδ one_pos)⟩
    obtain ⟨x, hx, e'⟩ := hmvt τ hτ' t ht
    have h2 : 0 < σ * (t - τ) ∧ t ∈ Ioo (0 : ℝ) 1 := by
      have h3 : t ≠ τ := fun h => hne (by rw [h])
      have h4 := (mem_ball.1 ht.2).trans_le (min_le_right _ _)
      rw [Real.dist_eq, abs_lt] at h4
      rw [← hσ]
      split_ifs at hτ ⊢ <;> subst hτ
      · have := lt_of_le_of_ne ht.1.2 h3
        exact ⟨by linarith, by linarith, this⟩
      · have := lt_of_le_of_ne ht.1.1 h3.symm
        exact ⟨by linarith, this, by linarith⟩
    obtain ⟨-, -, -, -, b5, b6⟩ := (T s).arc_mem_openBox e.1 t h2.2
    have h3 : 0 < ((T s).height - 2 * ((T s).arc e.1 τ).2.2) *
        ((T s).arc e.1 t - (T s).arc e.1 τ).2.2 := by
      have h4 := ((T s).endPoint_mem_endLines e).2.2.2
      rw [he] at h4
      change 0 < _ * (((T s).arc e.1 t).2.2 - ((T s).arc e.1 τ).2.2)
      rcases h4 with h4 | h4 <;> rw [h4]
      · exact mul_pos (by linarith) (by linarith)
      · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    rw [map_sub, e']
    by_contra! h4
    have h5 := mul_pos (mul_pos (hpos x hx) h2.1) h3
    have h6 := mul_nonpos_of_nonneg_of_nonpos
      (sq_nonneg (((T s).height - 2 * ((T s).arc e.1 τ).2.2) * σ)) h4
    linarith

/-- A tangle with vertical ends is vertical near its end points. -/
theorem HasVerticalEnds.eventually_eq {S : TangleB a c} (h : S.HasVerticalEnds) (e : Fin a × Bool) :
    ∀ᶠ R in 𝓝 (0 : ℝ), ∀ p ∈ S.carrier, dist p (S.endPoint e) < R →
      p.1 = (S.endPoint e).1 ∧ p.2.1 = 0 := by
  obtain ⟨δ, h, hδ⟩ := (h.eventually_arc_eq.and self_mem_nhdsWithin).exists
  filter_upwards [(isSmoothFamily_const S).eventually_near e hδ] with R hR p hp hd
  obtain ⟨v, hv⟩ := S.mem_carrier_iff_exists.1 hp
  obtain ⟨t, ht, κ, -, h'⟩ := hR 0 (by simp) _ hv hd
  rw [show p = _ from congrArg Prod.fst h']
  refine h e.1 _ (by cases e.2 <;> simp) t ht.1 ?_
  have h1 := mem_ball.1 ht.2
  rw [Real.dist_eq] at h1
  linarith

/-- A tangle has vertical ends when the horizontal coordinates are constant near the end points. -/
theorem hasVerticalEnds_of_eventually_eq {S : TangleB a c} (h : ∀ e : Fin a × Bool,
    ∀ᶠ t in 𝓝 (if e.2 then 1 else 0 : ℝ), (S.arc e.1 t).1 = (S.endPoint e).1 ∧
      (S.arc e.1 t).2.1 = (S.endPoint e).2.1) : S.HasVerticalEnds := by
  have key : ∀ e : Fin a × Bool, ∀ᶠ t in 𝓝 (if e.2 then 1 else 0 : ℝ),
      (deriv (S.arc e.1) t).1 = 0 ∧ (deriv (S.arc e.1) t).2.1 = 0 := fun e => by
    filter_upwards [(h e).eventually_nhds] with t ht
    obtain ⟨h1, h2, -⟩ :=
      hasDerivAt_coords ((S.arc_contDiff e.1).differentiable (by simp) t).hasDerivAt
    exact ⟨h1.unique ((hasDerivAt_const t _).congr_of_eventuallyEq (ht.mono fun _ h => h.1)),
      h2.unique ((hasDerivAt_const t _).congr_of_eventuallyEq (ht.mono fun _ h => h.2))⟩
  intro i
  obtain ⟨ε₀, hε₀, h0⟩ := Metric.eventually_nhds_iff.1 (key (i, false))
  obtain ⟨ε₁, hε₁, h1⟩ := Metric.eventually_nhds_iff.1 (key (i, true))
  have hε := lt_min hε₀ hε₁
  refine ⟨min ε₀ ε₁ / 2, half_pos hε, fun t ht => ?_⟩
  rcases ht with ht | ht
  · refine h0 ?_
    have := min_le_left ε₀ ε₁
    rw [if_neg (by simp), Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2]
  · refine h1 ?_
    have := min_le_right ε₀ ε₁
    rw [if_pos rfl, dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.2)]
    linarith [ht.1]

/-- The map which sets the ends upright carries a tangle to a tangle with vertical ends. -/
theorem IsSparse.hasVerticalEnds_image {S : TangleB a c} {ι : Type*} [Fintype ι]
    {E : ι → ℝ × ℝ × ℝ} {φ : ∀ e, ContDiffBump (E e)} {k : ι → ℝ} {r : ℝ} (h : IsSparse φ r)
    (hend : ∀ e, S.endPoint e ∈ range E) (hc : S.IsCarriedBy (upright φ k 1)) :
    hc.image.HasVerticalEnds := by
  refine hasVerticalEnds_of_eventually_eq fun e => ?_
  obtain ⟨e', he⟩ := hend e
  have he' : hc.image.endPoint e = E e' := by
    change upright φ k 1 (S.endPoint e) = _
    rw [← he, h.apply_self]
  have ht : Tendsto (S.arc e.1) (𝓝 (if e.2 then 1 else 0)) (𝓝 (E e')) :=
    he ▸ (S.arc_contDiff e.1).continuous.tendsto _
  filter_upwards [ht.eventually (ball_mem_nhds _ (φ e').rIn_pos)] with t ht
  rw [he']
  exact h.upright_one ht

/-- A family of tangles with vertical ends of a uniform length is collared. -/
theorem IsSmoothFamily.exists_isCollared (hT : IsSmoothFamily T)
    (hc : ∀ s, ∃ s' ∈ Icc (0 : ℝ) 1, T s = T s')
    (hv : ∀ e : Fin a × Bool, ∀ᶠ t in 𝓝 (if e.2 then 1 else 0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1,
      ((T s).arc e.1 t).1 = ((T s).endPoint e).1 ∧ ((T s).arc e.1 t).2.1 = 0) :
    ∃ η ζ, IsCollared T η ζ := by
  -- the length of the vertical ends
  have h1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ e : Fin a × Bool, ∀ t, |t - if e.2 then 1 else 0| ≤ η →
      ∀ s ∈ Icc (0 : ℝ) 1,
        ((T s).arc e.1 t).1 = ((T s).endPoint e).1 ∧ ((T s).arc e.1 t).2.1 = 0 := by
    refine eventually_all.2 fun e => ?_
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (hv e)
    filter_upwards [Ioo_mem_nhdsGT hδ] with η hη t ht
    exact h (ht.trans_lt hη.2)
  obtain ⟨η, h1, hη⟩ := (h1.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  -- the distance of the rest to the faces
  have key : ∀ {K : Set (ℝ × ℝ)} {γ : ℝ × ℝ → ℝ × ℝ × ℝ}, IsCompact K → Continuous γ →
      (∀ x ∈ K, γ x ∈ openBox (T x.1).width (T x.1).height) → ∀ᶠ ζ in 𝓝 (0 : ℝ), ∀ x ∈ K,
        ζ ≤ (γ x).2.2 ∧ (γ x).2.2 ≤ (T x.1).height - ζ := fun hK hγ h => by
    filter_upwards [eventually_forall_lt hK hγ.snd.snd fun x hx => (h x hx).2.2.2.2.1,
      eventually_forall_lt hK (f := fun x => (T 0).height - _) (continuous_const.sub hγ.snd.snd)
        fun x hx => sub_pos.2 (hT.height_eq x.1 0 ▸ (h x hx).2.2.2.2.2)] with ζ h1 h2 x hx
    exact ⟨(h1 x hx).le, by linarith [h2 x hx, hT.height_eq x.1 0]⟩
  have h2 : ∀ᶠ ζ in 𝓝 (0 : ℝ), ∀ i, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc η (1 - η),
      ζ ≤ ((T x.1).arc i x.2).2.2 ∧ ((T x.1).arc i x.2).2.2 ≤ (T x.1).height - ζ :=
    eventually_all.2 fun i => key (isCompact_Icc.prod isCompact_Icc) (hT.contDiff_arc i).continuous
      fun x hx => (T x.1).arc_mem_openBox i _
        ⟨by linarith [hη.1, hx.2.1], by linarith [hη.1, hx.2.2]⟩
  have h3 : ∀ᶠ ζ in 𝓝 (0 : ℝ), ∀ j, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ζ ≤ ((T x.1).circle j x.2).2.2 ∧ ((T x.1).circle j x.2).2.2 ≤ (T x.1).height - ζ :=
    eventually_all.2 fun j => key (isCompact_Icc.prod isCompact_Icc)
      (hT.contDiff_circle j).continuous fun x _ => (T x.1).circle_mem_openBox j _
  obtain ⟨ζ, ⟨h2, h3⟩, hζ⟩ :=
    (((h2.and h3).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  refine ⟨η, ζ, hη.1, hη.2, hζ, fun u i t ht => ?_, fun u i t ht => ?_, fun u i t ht => ?_,
    fun u j t => ?_⟩ <;> obtain ⟨s, hs, hu⟩ := hc u <;> rw [hu]
  · exact h1 (i, false) t (by simpa [abs_of_nonneg ht.1] using ht.2) s hs
  · exact h1 (i, true) t (by
      rw [abs_le]
      exact ⟨by simpa using ht.1, by simpa using ht.2.trans (by linarith [hη.1])⟩) s hs
  · exact h2 i (s, t) ⟨hs, ht⟩
  · obtain ⟨t', ht', e⟩ := ((T s).circle_periodic j).exists_mem_Ico₀ one_pos t
    rw [e]
    exact h3 j (s, t') ⟨hs, Ico_subset_Icc_self ht'⟩

end TangleB

end
