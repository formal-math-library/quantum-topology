import Canon.Lemmas.Links5.Proofs.SliceWord.Legs

/-!
# Squares in the places of coupons

The coupons of a layout are points. Small upright squares with the legs of the coupons on them take
their places.

## Main statements

* `Links5.SliceWord.exists_squares`: there are such squares.
-/

noncomputable section

open CategoryTheory Set

namespace Links5.SliceWord

universe u v

open Canon Canon.Skein.RibbonLevel Published5
open RibbonGraphB (unitSquare)

/-- A surface over the plane that contains given segments from one point upwards, and is flat
below this point. -/
theorem exists_fan {ι : Type*} [Finite ι] {m σ : ι → ℝ} (hm : Function.Injective m) :
    ∃ h : ℝ × ℝ → ℝ, Continuous h ∧ (∀ i, ∀ s ≥ 0, h (s * m i, s) = s * σ i) ∧
      ∀ u, ∀ s ≤ 0, h (u, s) = 0 := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨δ, hδ, hgap⟩ : ∃ δ > 0, ∀ i j, i ≠ j → δ ≤ |m i - m j| := by
    obtain ⟨δ, h, hδ⟩ := ((Filter.eventually_all.2 fun p : {p : ι × ι // p.1 ≠ p.2} =>
      eventually_nhdsWithin_of_eventually_nhds
        (ge_mem_nhds (abs_pos.2 (sub_ne_zero.2 (hm.ne p.2))))).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    exact ⟨δ, hδ, fun i j hij => h ⟨(i, j), hij⟩⟩
  refine ⟨fun p => ∑ i, σ i * max 0 (p.2 - |p.1 - p.2 * m i| / δ), by fun_prop,
    fun i s hs => ?_, fun u s hs => ?_⟩ <;> dsimp only
  · rw [Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)]
    · simp [max_eq_right hs, mul_comm]
    · have h := mul_le_mul_of_nonneg_left (hgap i j hj.symm) hs
      rw [max_eq_left, mul_zero]
      rw [← mul_sub, abs_mul, abs_of_nonneg hs, sub_nonpos, le_div_iff₀ hδ]
      exact h
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [max_eq_left, mul_zero]
    have := div_nonneg (abs_nonneg (u - s * m i)) hδ.le
    linarith

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {S : Shape V (CouponColour V)} {L : Layout S}

/-- Small upright squares with the legs of the coupons on them. -/
theorem exists_squares (hL : L.IsAdmissible) (hs : L.HasSlopes) {ε w : ℝ} (hε : 0 < ε) (hw : 0 < w)
    (hfar : ∀ c n, n ≠ .inr (.inl c) → 2 * ε < |L.pos n 1 - L.coupon c 1|)
    (hleg : ∀ k, ε * |L.dir k 0 / L.dir k 1| ≤ w) :
    ∃ κ : Fin S.numCoupons → unitSquare → ℝ × ℝ × ℝ, IsThickening L κ ε ∧ ∀ c,
      IsUprightSquare (κ c) (L.coupon c 1 - ε) (L.coupon c 1 + ε) ∧
        ∀ q, |(κ c q).2.1 - L.coupon c 0| ≤ w ∧
          (κ c q).2.2 = L.coupon c 1 + ε * (2 * q.1.2 - 1) := by
  have hout : ∀ c p i, L.outward (.inl ⟨c, p⟩) i / L.outward (.inl ⟨c, p⟩) 1 =
      L.dir (leg S c p) i / L.dir (leg S c p) 1 := fun c p i => by
    rw [L.outward_eq, leg]
    split_ifs <;> simp
  have key : ∀ c, ∃ D : ℝ × ℝ → ℝ, Continuous D ∧ D 0 = 0 ∧ ∀ k b, S.node k b = .inr (.inl c) →
      ∀ y, L.Reaches k y → D ((y - L.coupon c 1) * (L.dir k 0 / L.dir k 1), y - L.coupon c 1) =
        (y - L.coupon c 1) * (L.dir k 2 / L.dir k 1) := fun c => by
    obtain ⟨f, hf, hfl, hf0⟩ := exists_fan (σ := fun j => L.dir (leg S c (.inr j)) 2 /
      L.dir (leg S c (.inr j)) 1) (hL.order_top c).injective
    obtain ⟨g, hg, hgl, hg0⟩ := exists_fan (σ := fun j => L.dir (leg S c (.inl j)) 2 /
      -L.dir (leg S c (.inl j)) 1) (hL.order_bottom c).injective
    refine ⟨fun p => f p + g (p.1, -p.2), by fun_prop, ?_, fun k b hk y hy => ?_⟩
    · change f (0, 0) + g (0, -0) = 0
      rw [hf0 _ _ le_rfl, hg0 _ _ neg_zero.le, add_zero]
    · have hy := (L.reaches_iff (hs k)).1 hy
      have hn : L.lowNode k = .inr (.inl c) ∨ L.highNode k = .inr (.inl c) := by
        rcases L.nodes_cases k (hs k) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> cases b
        exacts [.inl (h.symm.trans hk), .inr (h'.symm.trans hk), .inr (h.symm.trans hk),
          .inl (h'.symm.trans hk)]
      rcases hn with hn | hn <;> rw [hn] at hy
      · have hy' : 0 ≤ y - L.coupon c 1 := sub_nonneg.2 hy.1
        obtain ⟨j, rfl⟩ := (exists_leg_above_iff hL hs).2 hn
        have := hfl j _ hy'
        rw [hout] at this
        dsimp only
        rw [this, hg0 _ _ (neg_nonpos.2 hy'), add_zero]
      · have hy' : y - L.coupon c 1 ≤ 0 := sub_nonpos.2 hy.2
        obtain ⟨j, rfl⟩ := (exists_leg_below_iff hL hs).2 hn
        have := hgl j _ (neg_nonneg.2 hy')
        rw [div_neg, hout, neg_mul_neg, div_neg, neg_mul_neg] at this
        dsimp only
        rw [this, hf0 _ _ hy', zero_add]
  choose D hD hD0 hDl using key
  have hlow : ∀ c (q : unitSquare), q.1.2 = 0 →
      L.coupon c 1 + ε * (2 * q.1.2 - 1) = L.coupon c 1 - ε := fun c q h => by rw [h]; ring
  have hupp : ∀ c (q : unitSquare), q.1.2 = 1 →
      L.coupon c 1 + ε * (2 * q.1.2 - 1) = L.coupon c 1 + ε := fun c q h => by rw [h]; ring
  have hunit : ∀ {a z : ℝ}, 0 < a → |z| ≤ a → ∃ r ∈ Icc (0 : ℝ) 1, a * (2 * r - 1) = z :=
    fun {a z} ha hz => ⟨(1 + z / a) / 2, by
      have := abs_le.1 ((abs_div z a).trans_le (div_le_one_of_le₀ (by rwa [abs_of_pos ha])
        (abs_nonneg a)))
      constructor <;> linarith, by field_simp; ring⟩
  refine ⟨fun c q => (L.coupon c 2 + D c (w * (2 * q.1.1 - 1), ε * (2 * q.1.2 - 1)),
    L.coupon c 0 + w * (2 * q.1.1 - 1), L.coupon c 1 + ε * (2 * q.1.2 - 1)),
    ⟨hε, hfar, hlow, hupp, fun c => ?_, fun c k b hk t ht hlt => ?_⟩,
    fun c => ⟨⟨by have := hD c; fun_prop, fun q q' h => ?_, fun q => ?_, hlow c, hupp c,
      fun q q' _ _ hlt => ?_⟩, fun q => ⟨?_, rfl⟩⟩⟩
  · refine ⟨⟨(1 / 2, 1 / 2), by norm_num [unitSquare]⟩, ?_⟩
    have : D c (w * (2 * (1 / 2) - 1), ε * (2 * (1 / 2) - 1)) = 0 := by
      rw [← hD0 c]
      congr 1
      norm_num
    simp only [seen, this]
    norm_num
  · obtain ⟨hk', ht'⟩ := reaches_point hs (k := k) ht
    have hp := point_leg hs hk (L.point k t 1)
    rw [ht'] at hp
    obtain ⟨r, hr, h⟩ := hunit hε hlt
    obtain ⟨r', hr', h'⟩ := hunit hw (z := (L.point k t 1 - L.coupon c 1) *
      (L.dir k 0 / L.dir k 1)) ((abs_mul _ _).trans_le
        ((mul_le_mul_of_nonneg_right hlt (abs_nonneg _)).trans (hleg k)))
    refine ⟨⟨(r', r), hr', hr⟩, ?_⟩
    simp only [seen, h, h', hDl c k b hk _ hk', ← hp]
    simp
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    dsimp only at h₁ h₂
    have h₁ := mul_left_cancel₀ hw.ne' (add_left_cancel h₁)
    have h₂ := mul_left_cancel₀ hε.ne' (add_left_cancel h₂)
    exact Subtype.ext (Prod.ext (by linarith) (by linarith))
  · have := q.2.2
    constructor <;> dsimp only <;> nlinarith [this.1, this.2]
  · dsimp only
    nlinarith
  · have := q.2.1
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hw]
    exact mul_le_of_le_one_right hw.le (abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩)

end Links5.SliceWord
