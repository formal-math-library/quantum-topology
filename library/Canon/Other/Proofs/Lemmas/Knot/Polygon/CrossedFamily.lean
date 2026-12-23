import Canon.Other.Proofs.Lemmas.Knot.Polygon.Straighten

/-!
# Smoothing a family of polygons that cross one another

A finite family of closed polygons which turn nowhere straight back and which meet only in
finitely many pairs of points, crossing there with straight pieces, keeps exactly these double
points when its corners are rounded by a small amount, and stays straight near them. In contrast
to `Canon.Polygon.IsTimed.exists_crossed_width` the crossing points may be vertices at which the
polygons run straight on.

## Main results

* `Canon.Polygon.exists_crossedFamily_width`.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace Canon.Polygon

variable {ι : Type*} [Finite ι] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {m : ι → ℕ} {p : ι → ℕ → E} {τ : ι → ℕ → ℝ}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- A periodic function takes one value at times that differ by an integer. -/
private theorem sub_round_spec {F : ℝ → E} (hF : Function.Periodic F 1) (s x : ℝ) :
    |s - x - round (s - x)| = ‖((s - x : ℝ) : UnitAddCircle)‖ ∧
      F s = F (x + (s - x - round (s - x))) := by
  refine ⟨(UnitAddCircle.norm_eq).symm, ?_⟩
  rw [show x + (s - x - round (s - x)) = s - round (s - x) * 1 by ring]
  exact (hF.sub_int_mul_eq _).symm

/-- Two times of the unit interval that differ by an integer are equal. -/
private theorem eq_of_sub_eq_int {s x : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (hx : x ∈ Ico (0 : ℝ) 1)
    {n : ℤ} (h : s - x = n) : s = x := by
  have h1 : (-1 : ℤ) < n := by
    exact_mod_cast (show ((-1 : ℤ) : ℝ) < n by push_cast; linarith [hs.1, hx.2])
  have h2 : n < (1 : ℤ) := by
    exact_mod_cast (show (n : ℝ) < ((1 : ℤ) : ℝ) by push_cast; linarith [hs.2, hx.1])
  obtain rfl : n = 0 := by omega
  rw [Int.cast_zero, sub_eq_zero] at h
  exact h

/-- **Smoothing keeps the crossings of a family.** When the plain polygons meet only at the
places in `X`, paired by `σ`, running straight there with independent velocities `w`, then for
all small widths the smoothed curves are immersed, have just these double points and are straight
near them. -/
theorem exists_crossedFamily_width (h : ∀ i, IsTimed (m i) (p i) (τ i))
    (hacute : ∀ i, ∀ j < m i, ∃ a : E,
      0 < ⟪a, velocity (m i) (p i) (τ i) (j + (m i - 1))⟫ ∧
      0 < ⟪a, velocity (m i) (p i) (τ i) j⟫)
    (X : Finset (ι × ℝ)) (σ : ι × ℝ → ι × ℝ) (w : ι × ℝ → E)
    (hX : ∀ x ∈ X, x.2 ∈ Ico (0 : ℝ) 1)
    (hσ : ∀ x ∈ X, σ x ∈ X ∧ LinearIndependent ℝ ![w x, w (σ x)] ∧
      curve (m (σ x).1) (p (σ x).1) (τ (σ x).1) (max · 0) (σ x).2 =
        curve (m x.1) (p x.1) (τ x.1) (max · 0) x.2)
    (hlin : ∀ x ∈ X, ∃ r > 0, ∀ δ ∈ Ioo (0 : ℝ) r, ∀ d : ℝ, |d| < r →
      curve (m x.1) (p x.1) (τ x.1) (smoothedMax δ) (x.2 + d) =
        curve (m x.1) (p x.1) (τ x.1) (max · 0) x.2 + d • w x)
    (hmeet : ∀ i, ∀ s ∈ Ico (0 : ℝ) 1, ∀ j, ∀ t ∈ Ico (0 : ℝ) 1,
      curve (m i) (p i) (τ i) (max · 0) s = curve (m j) (p j) (τ j) (max · 0) t →
        (i, s) = (j, t) ∨ (i, s) ∈ X ∧ (j, t) = σ (i, s)) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀,
      (∀ i t, deriv (curve (m i) (p i) (τ i) (smoothedMax δ)) t ≠ 0) ∧
      (∀ i, ∀ s ∈ Ico (0 : ℝ) 1, ∀ j, ∀ t ∈ Ico (0 : ℝ) 1,
        curve (m i) (p i) (τ i) (smoothedMax δ) s = curve (m j) (p j) (τ j) (smoothedMax δ) t ↔
          (i, s) = (j, t) ∨ (i, s) ∈ X ∧ (j, t) = σ (i, s)) ∧
      ∀ x ∈ X, curve (m x.1) (p x.1) (τ x.1) (smoothedMax δ) x.2 =
          curve (m x.1) (p x.1) (τ x.1) (max · 0) x.2 ∧
        HasDerivAt (curve (m x.1) (p x.1) (τ x.1) (smoothedMax δ)) (w x) x.2 := by
  classical
  choose! r hr hlin using hlin
  set g : ι → ℝ := fun i => (Finset.range (m i)).inf'
    (Finset.nonempty_range_iff.2 (h i).pos.ne') fun k => τ i (k + 1) - τ i k
  have hg : ∀ i, ∀ k < m i, g i ≤ τ i (k + 1) - τ i k := fun i k hk =>
    Finset.inf'_le (fun k => τ i (k + 1) - τ i k) (Finset.mem_range.2 hk)
  have hg0 : ∀ i, 0 < g i := fun i =>
    (Finset.lt_inf'_iff _).2 fun k hk => sub_pos.2 ((h i).time_lt k (Finset.mem_range.1 hk))
  obtain ⟨ρ, hρ0, hρg, hρX⟩ : ∃ ρ > 0, (∀ i, ρ < g i / 4) ∧ ∀ x ∈ X, ρ < r x := by
    have hgood : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ ∧ (∀ i, ρ < g i / 4) ∧ ∀ x ∈ X, ρ < r x := by
      refine eventually_mem_nhdsWithin.and (.and ?_ ?_)
      · exact eventually_all.2 fun i => nhdsWithin_le_nhds
          (eventually_lt_nhds (by have := hg0 i; linarith))
      · exact X.finite_toSet.eventually_all.2 fun x hx =>
          nhdsWithin_le_nhds (eventually_lt_nhds (hr x hx))
    obtain ⟨ρ, h1, h2, h3⟩ := hgood.exists
    exact ⟨ρ, h1, h2, h3⟩
  set F := fun i => curve (m i) (p i) (τ i) (max · 0) with hFdef
  have hF : ∀ i, Continuous (F i) := fun i =>
    (continuous_curve_max (U := ℝ) (P := fun _ => p i) (T := fun _ => τ i)
      (fun _ => continuous_const) (fun _ => continuous_const) fun _ => h i).comp
        ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)
  set B := fun i => ∑ k ∈ Finset.range (m i + 1), ‖bend (m i) (p i) (τ i) k‖
  have hB : ∀ i, 0 ≤ B i := fun i => Finset.sum_nonneg fun _ _ => norm_nonneg _
  -- away from the diagonal and from the crossings the plain curves are apart
  have hfar : ∀ i j, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (i = j → ρ ≤ ‖((s - t : ℝ) : UnitAddCircle)‖) →
      (∀ x ∈ X, x.1 = i → (σ x).1 = j →
        ρ ≤ max ‖((s - x.2 : ℝ) : UnitAddCircle)‖ ‖((t - (σ x).2 : ℝ) : UnitAddCircle)‖) →
      δ * B i + δ * B j < ‖F i s - F j t‖ := by
    intro i j
    have hc : ∀ x : ℝ, Continuous fun s : ℝ => ‖((s - x : ℝ) : UnitAddCircle)‖ := fun x =>
      (continuous_quotient_mk'.comp (continuous_id.sub continuous_const)).norm
    let far : Set (ℝ × ℝ) :=
      {z | i = j → ρ ≤ ‖((z.1 - z.2 : ℝ) : UnitAddCircle)‖} ∩
        ⋂ x ∈ X, {z : ℝ × ℝ | x.1 = i → (σ x).1 = j →
          ρ ≤ max ‖((z.1 - x.2 : ℝ) : UnitAddCircle)‖
            ‖((z.2 - (σ x).2 : ℝ) : UnitAddCircle)‖}
    have hclosed : IsClosed far := by
      refine IsClosed.inter ?_ (isClosed_biInter fun x _ => ?_)
      · by_cases e : i = j
        · simpa [e] using isClosed_le continuous_const
            ((continuous_quotient_mk'.comp (continuous_fst.sub continuous_snd)).norm)
        · simp [e]
      · by_cases e : x.1 = i ∧ (σ x).1 = j
        · simpa [e.1, e.2] using isClosed_le continuous_const
            (((hc x.2).comp continuous_fst).max ((hc (σ x).2).comp continuous_snd))
        · convert isClosed_univ
          exact eq_univ_of_forall fun z h1 h2 => absurd ⟨h1, h2⟩ e
    obtain ⟨c, hc0, hc⟩ :=
      ((isCompact_Icc.prod isCompact_Icc).inter_right hclosed).exists_forall_le' (a := 0)
        (s := (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ far)
        (f := fun z : ℝ × ℝ => ‖F i z.1 - F j z.2‖)
        (((hF i).comp continuous_fst).sub ((hF j).comp continuous_snd)).norm.continuousOn
        fun z hz => norm_pos_iff.2 (sub_ne_zero.2 fun e => by
          obtain ⟨-, hd, hx⟩ := hz
          have e' : F i (Int.fract z.1) = F j (Int.fract z.2) := by simpa [F, curve] using e
          have h0 : ∀ u : ℝ, ((u - Int.fract u : ℝ) : UnitAddCircle) = 0 := fun u =>
            (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).2 ⟨⌊u⌋, by
              rw [Int.fract, zsmul_eq_mul, mul_one, sub_sub_cancel]⟩
          rcases hmeet i _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ j _
            ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ e' with h1 | ⟨h1, h2⟩
          · obtain ⟨hij, hfr⟩ := Prod.mk.inj h1
            have : ((z.1 - z.2 : ℝ) : UnitAddCircle) = 0 := by
              rw [show z.1 - z.2 = (z.1 - Int.fract z.1) - (z.2 - Int.fract z.2) by
                rw [hfr]; ring, AddCircle.coe_sub, h0, h0, sub_zero]
            have := hd hij
            rw [‹((z.1 - z.2 : ℝ) : UnitAddCircle) = 0›, norm_zero] at this
            linarith
          · have := Set.mem_iInter₂.1 hx _ h1 rfl (by rw [← h2])
            rw [← h2] at this
            simp only [h0, norm_zero, max_self] at this
            linarith)
    refine (((continuous_id.mul continuous_const).add (continuous_id.mul
      continuous_const)).tendsto' 0 (0 : ℝ) (by simp) |>.eventually_lt_const hc0 |>.filter_mono
        nhdsWithin_le_nhds).mono fun δ hδ s hs t ht h1 h2 => hδ.trans_le ?_
    exact hc (s, t) ⟨⟨hs, ht⟩, h1, mem_iInter₂.2 h2⟩
  obtain ⟨δ₀, hδ₀, hall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((eventually_all.2 fun i => eventually_all.2 (hfar i)).and (Ioo_mem_nhdsGT hρ0))
  refine ⟨δ₀, hδ₀, fun δ hδ => ?_⟩
  obtain ⟨hsep, hδ0, hδρ⟩ := hall hδ
  have gap : ∀ i, ∀ k < m i, 2 * δ < τ i (k + 1) - τ i k := fun i k hk => by
    linarith [hg i k hk, hρg i]
  set γ := fun i => curve (m i) (p i) (τ i) (smoothedMax δ) with hγdef
  have lin : ∀ x ∈ X, ∀ s, ‖((s - x.2 : ℝ) : UnitAddCircle)‖ < ρ →
      γ x.1 s = F x.1 x.2 + (s - x.2 - round (s - x.2)) • w x := by
    intro x hx s hs
    obtain ⟨e1, e2⟩ := sub_round_spec (F := γ x.1) (curve_periodic _) s x.2
    rw [e2]
    exact hlin x hx δ ⟨hδ0, hδρ.trans (hρX x hx)⟩ _ ((e1.trans_lt hs).trans (hρX x hx))
  refine ⟨fun i => (h i).deriv_curve_smoothedMax_ne_zero hδ0 (hacute i) (gap i),
    fun i s hs j t ht => ⟨fun e => ?_, ?_⟩, fun x hx => ?_⟩
  · by_cases hnear : i = j ∧ ‖((s - t : ℝ) : UnitAddCircle)‖ < ρ
    · obtain ⟨rfl, hnear⟩ := hnear
      refine .inl (Prod.ext rfl ?_)
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1
        ((h i).coe_eq_of_near hδ0 (hacute i) (hg i) (ρ := ρ) (by linarith [hρg i]) hnear e))
      simp only [zsmul_eq_mul, mul_one] at hn
      exact eq_of_sub_eq_int hs ht (n := -n) (by push_cast; linarith)
    by_cases hx : ∃ x ∈ X, x.1 = i ∧ (σ x).1 = j ∧
        max ‖((s - x.2 : ℝ) : UnitAddCircle)‖ ‖((t - (σ x).2 : ℝ) : UnitAddCircle)‖ < ρ
    · obtain ⟨x, hx, rfl, rfl, hlt⟩ := hx
      obtain ⟨hs', ht'⟩ := max_lt_iff.1 hlt
      obtain ⟨hσx, hind, heq⟩ := hσ x hx
      refine .inr ?_
      have e1 := lin x hx s hs'
      have e2 := lin _ hσx t ht'
      rw [show γ x.1 s = γ (σ x).1 t from e, e2, show F (σ x).1 (σ x).2 = F x.1 x.2 from heq,
        add_right_inj] at e1
      obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hind
        (-(s - x.2 - round (s - x.2))) (t - (σ x).2 - round (t - (σ x).2))
        (by linear_combination (norm := module) e1)
      have hs2 : s = x.2 := eq_of_sub_eq_int hs (hX x hx) (n := round (s - x.2)) (by linarith)
      have ht2 : t = (σ x).2 :=
        eq_of_sub_eq_int ht (hX _ hσx) (n := round (t - (σ x).2)) (by linarith)
      exact ⟨hs2 ▸ hx, by rw [hs2, ht2]⟩
    · simp only [not_exists, not_and, not_lt] at hx hnear
      have hbig := hsep i j s (Ico_subset_Icc_self hs) t (Ico_subset_Icc_self ht) hnear hx
      refine absurd hbig (not_lt.2 (le_trans ?_ (add_le_add
        (IsTimed.norm_curve_smoothedMax_sub_le hδ0 s)
        (IsTimed.norm_curve_smoothedMax_sub_le hδ0 t))))
      rw [show F i s - F j t = (F i s - γ i s) + (γ j t - F j t) by
        rw [show γ i s = γ j t from e]; abel]
      exact (norm_add_le _ _).trans_eq (by rw [norm_sub_rev (F i s)])
  · rintro (e | ⟨hx, e⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rfl
    · have e1 := lin _ hx s (by simpa using hρ0)
      have e2 := lin _ (hσ _ hx).1 (σ (i, s)).2 (by simpa using hρ0)
      simp only [sub_self, round_zero, Int.cast_zero, sub_zero, zero_smul, add_zero] at e1 e2
      obtain ⟨hj, ht'⟩ := Prod.ext_iff.1 e
      simp only at hj ht'
      subst hj ht'
      exact e1.trans ((hσ _ hx).2.2.symm.trans e2.symm)
  · have key : ∀ d, |d| < ρ → γ x.1 (x.2 + d) = F x.1 x.2 + d • w x := fun d hd =>
      hlin x hx δ ⟨hδ0, hδρ.trans (hρX x hx)⟩ d (hd.trans (hρX x hx))
    refine ⟨by simpa using key 0 (by simpa using hρ0), ?_⟩
    refine ((((hasDerivAt_id x.2).sub_const x.2).smul_const (w x)).const_add
      (F x.1 x.2)).congr_of_eventuallyEq ?_ |>.congr_deriv (one_smul ℝ _)
    filter_upwards [Metric.ball_mem_nhds x.2 hρ0] with u hu
    have := key (u - x.2) (by simpa [Metric.mem_ball, Real.dist_eq] using hu)
    rwa [add_sub_cancel] at this

end Canon.Polygon
