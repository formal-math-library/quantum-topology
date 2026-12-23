import Canon.Lemmas.BraidGroup.LoopDegree
import Canon.StandardForms.LawrenceKrammer
import Canon.Lemmas.Braid.Homological.Lift
import Canon.Lemmas.Braid.Homological.Connected

/-!
# The covering of the pairs of points of a punctured unit disc

The two winding numbers of a loop of pairs are a homomorphism `φ` onto `ℤ × ℤ`, and a path of
the cover above a loop ends at the translate of its origin by the value of `φ`.  A point that
goes once round a puncture gives `q`, an exchange of two points in a disc without punctures gives
`t`; so the cover is path connected when there is a puncture.

## Main results

* `StandardForms.LawrenceKrammer.end_eq_deck_q`, `StandardForms.LawrenceKrammer.end_eq_deck_t`:
  the values on the two loops.
* `StandardForms.LawrenceKrammer.pathConnectedSpace_lkCover`: the cover is path connected.
* `StandardForms.LawrenceKrammer.windingHom_spec`: the homomorphism `φ` gives the monodromy.
-/

open Set Metric unitInterval

namespace StandardForms.LawrenceKrammer

variable {P : Finset (ball (0 : ℂ) 1)}

/-- A path of the cover above a loop of pairs ends at the translate of its origin by the pair of
numbers of turns read off any continuous logarithms of the two functions along the loop. -/
theorem end_eq_deck_of_logs (Γ : C(I, Braid.LKCover P))
    (hloop : Braid.LKCover.proj P (Γ 1) = Braid.LKCover.proj P (Γ 0)) (U V : C(I, ℂ)) (m n : ℤ)
    (hU : ∀ s, Complex.exp (U s) = Braid.PairConfig.punctureProd P (Braid.LKCover.proj P (Γ s)))
    (hU1 : U 1 = U 0 + 2 * Real.pi * Complex.I * m)
    (hV : ∀ s, Complex.exp (V s) = Braid.PairConfig.sepSq P (Braid.LKCover.proj P (Γ s)))
    (hV1 : V 1 = V 0 + 2 * Real.pi * Complex.I * n) :
    Γ 1 = Braid.LKCover.deck P (Multiplicative.ofAdd (m, n)) (Γ 0) := by
  have key : ∀ (c : Braid.LKCover P → ℂ), Continuous c → ∀ (W : C(I, ℂ)) (k : ℤ),
      (∀ s, Complex.exp (c (Γ s)) = Complex.exp (W s)) →
      W 1 = W 0 + 2 * Real.pi * Complex.I * k →
      c (Γ 1) = c (Γ 0) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    intro c hc W k hcW hW1
    have h := Complex.eq_of_continuous_of_forall_exists_int_mul
      (g := fun s => c (Γ s) - W s) ((hc.comp Γ.continuous).sub W.continuous) (fun s => by
        obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hcW s)
        exact ⟨j, by rw [hj]; ring⟩) 1 0
    linear_combination h + hW1
  refine Subtype.ext (Prod.ext hloop (Prod.ext ?_ ?_))
  · exact key _ (Braid.LKCover.continuous_logProd P) U m
      (fun s => (Γ s).2.1.trans (hU s).symm) hU1
  · exact key _ (Braid.LKCover.continuous_logSep P) V n
      (fun s => (Γ s).2.2.trans (hV s).symm) hV1

/-- Finitely many closed curves without zeros whose logarithms change by given numbers of turns
have a product whose logarithm changes by the sum. -/
theorem exists_log_prod (P : Finset (ball (0 : ℂ) 1)) (f : ball (0 : ℂ) 1 → I → ℂ)
    (k : ball (0 : ℂ) 1 → ℤ)
    (h : ∀ p ∈ P, ∃ L : C(I, ℂ), (∀ s, Complex.exp (L s) = f p s) ∧
      L 1 = L 0 + 2 * Real.pi * Complex.I * k p) :
    ∃ L : C(I, ℂ), (∀ s, Complex.exp (L s) = ∏ p ∈ P, f p s) ∧
      L 1 = L 0 + 2 * Real.pi * Complex.I * (∑ p ∈ P, k p : ℤ) := by
  choose L hL hL1 using h
  refine ⟨⟨fun s => ∑ p : P, L p p.2 s, by fun_prop⟩, fun s => ?_, ?_⟩
  · rw [ContinuousMap.coe_mk, Complex.exp_sum, ← Finset.prod_coe_sort P]
    exact Finset.prod_congr rfl fun p _ => hL p p.2 s
  · rw [ContinuousMap.coe_mk, Int.cast_sum,
      Finset.mul_sum, ← Finset.sum_coe_sort P, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => hL1 p p.2

/-- If one point of a pair runs once counterclockwise round a circle about a puncture that
encloses no other puncture while the other stands still outside, every lift ends at the
translate of its origin by `q`. -/
theorem end_eq_deck_q (α β : C(I, closedBall (0 : ℂ) 1))
    (hα : ∀ s, (α s : ℂ) ∉ Braid.punctures P) (hβ : ∀ s, (β s : ℂ) ∉ Braid.punctures P)
    (h : ∀ s, α s ≠ β s) {p : ball (0 : ℂ) 1} {r : ℝ} {y : ℂ} (hp : p ∈ P) (hr : 0 < r)
    (hy : r < ‖y - p‖) (hone : ∀ p' ∈ P, ‖(p' : ℂ) - p‖ ≤ r → p' = p)
    (hval : ∀ s : I, (α s : ℂ) = p + r * Complex.exp (2 * Real.pi * (s : ℝ) * Complex.I) ∧
      (β s : ℂ) = y)
    (Γ : C(I, Braid.LKCover P))
    (hΓ : ∀ s, Braid.LKCover.proj P (Γ s) =
      Braid.PairConfig.mk P (α s) (β s) (hα s) (hβ s) (h s)) :
    Γ 1 = Braid.LKCover.deck P (Multiplicative.ofAdd (1, 0)) (Γ 0) := by
  classical
  have he : ∀ s : I, (α s : ℂ) = p + r * Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)) :=
    fun s => (hval s).1.trans (by ring_nf)
  have hr' : ‖((r : ℝ) : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
  obtain ⟨U, hU, hU1⟩ := exists_log_prod P
    (fun p' s => ((α s : ℂ) - p') * ((β s : ℂ) - p')) (fun p' => if p' = p then 1 else 0)
    (fun p' hp' => by
      have hyp : y - p' ≠ 0 := sub_ne_zero.2 fun e => hβ 0 ⟨p', hp', by rw [(hval 0).2, e]⟩
      by_cases hpp : p' = p
      · subst hpp
        obtain ⟨L, hL, hL1⟩ := BraidGroup.exists_lift_of_circle ((r : ℂ) * (y - p'))
          (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') hyp)
        exact ⟨L, fun s => by rw [hL, he, (hval s).2]; ring, by simpa using hL1⟩
      · have hlt : ‖(r : ℂ) * (y - p')‖ < ‖((p : ℂ) - p') * (y - p')‖ := by
          rw [norm_mul, norm_mul, hr', norm_sub_rev (p : ℂ)]
          exact mul_lt_mul_of_pos_right (not_le.1 fun e => hpp (hone p' hp' e))
            (norm_pos_iff.2 hyp)
        obtain ⟨L, hL, hL1⟩ := BraidGroup.exists_lift_of_norm_lt _ _ hlt
        exact ⟨L, fun s => by rw [hL, he, (hval s).2]; ring, by simpa [hpp] using hL1⟩)
  obtain ⟨V, hV, hV1⟩ := BraidGroup.exists_lift_of_norm_lt ((p : ℂ) - y) r
    (by rw [hr', norm_sub_rev]; exact hy)
  have hα1 : α 1 = α 0 := Subtype.ext (by rw [he, he]; simp [Complex.exp_two_pi_mul_I])
  have hβ1 : β 1 = β 0 := Subtype.ext (by rw [(hval 1).2, (hval 0).2])
  refine end_eq_deck_of_logs Γ ?_ U ⟨fun s => 2 * V s, by fun_prop⟩ 1 0 (fun s => ?_) ?_
    (fun s => ?_) ?_
  · rw [hΓ, hΓ]
    exact congrArg (Quotient.mk _) (Subtype.ext (Prod.ext hα1 hβ1))
  · rw [hU, hΓ]
    rfl
  · rw [hU1, Finset.sum_ite_eq' P p, if_pos hp]
  · show Complex.exp (2 * V s) = _
    rw [hΓ, two_mul, Complex.exp_add, hV]
    show _ = ((α s : ℂ) - β s) ^ 2
    rw [he, (hval s).2]
    ring
  · simp [hV1]

/-- If the two points of a pair change places by a counterclockwise half turn of a disc without
punctures, every lift ends at the translate of its origin by `t`. -/
theorem end_eq_deck_t (α β : C(I, closedBall (0 : ℂ) 1))
    (hα : ∀ s, (α s : ℂ) ∉ Braid.punctures P) (hβ : ∀ s, (β s : ℂ) ∉ Braid.punctures P)
    (h : ∀ s, α s ≠ β s) {m : ℂ} {r : ℝ} (hr : 0 < r)
    (hout : ∀ p' ∈ P, r < ‖(p' : ℂ) - m‖)
    (hval : ∀ s : I, (α s : ℂ) = m + r * Complex.exp (Real.pi * (s : ℝ) * Complex.I) ∧
      (β s : ℂ) = m - r * Complex.exp (Real.pi * (s : ℝ) * Complex.I))
    (Γ : C(I, Braid.LKCover P))
    (hΓ : ∀ s, Braid.LKCover.proj P (Γ s) =
      Braid.PairConfig.mk P (α s) (β s) (hα s) (hβ s) (h s)) :
    Γ 1 = Braid.LKCover.deck P (Multiplicative.ofAdd (0, 1)) (Γ 0) := by
  have hsq : ∀ s : I, Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)) =
      Complex.exp (Real.pi * (s : ℝ) * Complex.I) ^ 2 := fun s => by
    rw [sq, ← Complex.exp_add]
    ring_nf
  obtain ⟨U, hU, hU1⟩ := exists_log_prod P
    (fun p' s => ((α s : ℂ) - p') * ((β s : ℂ) - p')) (fun _ => 0) (fun p' hp' => by
      obtain ⟨L, hL, hL1⟩ := BraidGroup.exists_lift_of_norm_lt ((m - p') ^ 2) (-(r : ℂ) ^ 2) (by
        rw [norm_neg, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le,
          norm_sub_rev]
        exact pow_lt_pow_left₀ (hout p' hp') hr.le two_ne_zero)
      exact ⟨L, fun s => by rw [hL, (hval s).1, (hval s).2, hsq]; ring, by simpa using hL1⟩)
  obtain ⟨V, hV, hV1⟩ := BraidGroup.exists_lift_of_circle (4 * (r : ℂ) ^ 2)
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hr.ne')))
  have hαβ : α 1 = β 0 := Subtype.ext (by
    rw [(hval 1).1, (hval 0).2]
    simp [Complex.exp_pi_mul_I, sub_eq_add_neg])
  have hβα : β 1 = α 0 := Subtype.ext (by
    rw [(hval 1).2, (hval 0).1]
    simp [Complex.exp_pi_mul_I])
  refine end_eq_deck_of_logs Γ ?_ U V 0 1 (fun s => ?_) (by simpa using hU1) (fun s => ?_) hV1
  · rw [hΓ, hΓ]
    exact Quotient.sound (Or.inr (Prod.ext hαβ hβα))
  · rw [hU, hΓ]
    rfl
  · rw [hV, hΓ]
    show _ = ((α s : ℂ) - β s) ^ 2
    rw [(hval s).1, (hval s).2, hsq]
    ring

/-- A covering transformation with a fixed point is trivial. -/
theorem eq_one_of_deck_eq {g : Multiplicative (ℤ × ℤ)} {x : Braid.LKCover P}
    (h : Braid.LKCover.deck P g x = x) : g = 1 := by
  have h1 : x.1.2.1 + ((Multiplicative.toAdd g).1 : ℂ) * (2 * Real.pi * Complex.I) = x.1.2.1 :=
    congrArg (fun z : Braid.LKCover P => z.1.2.1) h
  have h2 : x.1.2.2 + ((Multiplicative.toAdd g).2 : ℂ) * (2 * Real.pi * Complex.I) = x.1.2.2 :=
    congrArg (fun z : Braid.LKCover P => z.1.2.2) h
  simp at h1 h2
  exact Multiplicative.toAdd.injective (Prod.ext h1 h2)

/-- **Connectedness.**  With a puncture the cover is path connected: above the pair
`{p + r, p + 2 r}` next to a puncture `p` the two loops join a point to its translates. -/
theorem pathConnectedSpace_lkCover (hP : P.Nonempty) : PathConnectedSpace (Braid.LKCover P) := by
  obtain ⟨p, hp⟩ := hP
  have hev : ∀ᶠ r in nhdsWithin (0 : ℝ) (Ioi 0), (∀ p' ∈ P, p' ≠ p → 2 * r < ‖(p' : ℂ) - p‖) ∧
      ‖(p : ℂ)‖ + 2 * r ≤ 1 := by
    refine ((Finset.eventually_all P).2 fun p' hp' => ?_).and ?_
    · by_cases hpp : p' = p
      · exact Filter.Eventually.of_forall fun r e => absurd hpp e
      · have hd : 0 < ‖(p' : ℂ) - p‖ :=
          norm_pos_iff.2 (sub_ne_zero.2 fun e => hpp (Subtype.ext e))
        filter_upwards [Ioo_mem_nhdsGT (half_pos hd)] with r hr _
        linarith [hr.2]
    · have hd : 0 < 1 - ‖(p : ℂ)‖ := sub_pos.2 (mem_ball_zero_iff.1 p.2)
      filter_upwards [Ioo_mem_nhdsGT (half_pos hd)] with r hr
      linarith [hr.2]
  obtain ⟨r, ⟨hroom, hin⟩, hr⟩ := (hev.and self_mem_nhdsWithin).exists
  replace hr : 0 < r := hr
  have hball : ∀ z : ℂ, ‖z - p‖ ≤ 2 * r → z ∈ closedBall (0 : ℂ) 1 := fun z hz =>
    mem_closedBall_zero_iff.2 (by linarith [norm_le_norm_sub_add z (p : ℂ)])
  have hmiss : ∀ z : ℂ, r ≤ ‖z - p‖ → ‖z - p‖ ≤ 2 * r → z ∉ Braid.punctures P := by
    rintro z hz1 hz2 ⟨p', hp', rfl⟩
    by_cases hpp : p' = p
    · subst hpp
      simp at hz1
      linarith
    · linarith [hroom p' hp' hpp]
  have hn : ∀ θ : ℝ, ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I
  -- the two loops
  have hα1 : ∀ s : I, ‖((p : ℂ) + r * Complex.exp (2 * Real.pi * (s : ℝ) * Complex.I)) - p‖ = r :=
    fun s => by
      rw [show (2 : ℂ) * Real.pi * (s : ℝ) = ((2 * Real.pi * s : ℝ) : ℂ) by push_cast; ring,
        add_sub_cancel_left, norm_mul, hn, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
  have h2r : ‖((p : ℂ) + 2 * r) - p‖ = 2 * r := by
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    norm_num
  let αq : C(I, closedBall (0 : ℂ) 1) :=
    ⟨fun s => ⟨_, hball _ (by rw [hα1 s]; linarith)⟩,
      Continuous.subtype_mk (by fun_prop) fun s => hball _ (by rw [hα1 s]; linarith)⟩
  let βq : C(I, closedBall (0 : ℂ) 1) :=
    ContinuousMap.const I ⟨(p : ℂ) + 2 * r, hball _ h2r.le⟩
  let m : ℂ := (p : ℂ) + ((3 / 2 * r : ℝ) : ℂ)
  have hm : ∀ (s : I) (e : ℝ), |e| = 1 → r ≤ ‖m + e * ((r / 2 : ℝ) : ℂ) *
      Complex.exp (Real.pi * (s : ℝ) * Complex.I) - p‖ ∧ ‖m + e * ((r / 2 : ℝ) : ℂ) *
      Complex.exp (Real.pi * (s : ℝ) * Complex.I) - p‖ ≤ 2 * r := by
    intro s e he
    have hs : ‖(e : ℂ) * ((r / 2 : ℝ) : ℂ) * Complex.exp (Real.pi * (s : ℝ) * Complex.I)‖ =
        r / 2 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, he, ← Complex.ofReal_mul, hn,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      ring
    have hm' : ‖((3 / 2 * r : ℝ) : ℂ)‖ = 3 / 2 * r := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have := norm_sub_le (((3 / 2 * r : ℝ) : ℂ) + (e : ℂ) * ((r / 2 : ℝ) : ℂ) *
      Complex.exp (Real.pi * (s : ℝ) * Complex.I)) ((e : ℂ) * ((r / 2 : ℝ) : ℂ) *
      Complex.exp (Real.pi * (s : ℝ) * Complex.I))
    have := norm_add_le ((3 / 2 * r : ℝ) : ℂ) ((e : ℂ) * ((r / 2 : ℝ) : ℂ) *
      Complex.exp (Real.pi * (s : ℝ) * Complex.I))
    simp only [m, add_sub_cancel_right] at *
    rw [show ∀ a b : ℂ, (p : ℂ) + a + b - p = a + b from fun a b => by ring]
    constructor <;> linarith
  let αt : C(I, closedBall (0 : ℂ) 1) := ⟨fun s => ⟨_, hball _ (hm s 1 abs_one).2⟩,
    Continuous.subtype_mk (by fun_prop) fun s => hball _ (hm s 1 abs_one).2⟩
  let βt : C(I, closedBall (0 : ℂ) 1) := ⟨fun s => ⟨_, hball _ (hm s (-1) (by simp)).2⟩,
    Continuous.subtype_mk (by fun_prop) fun s => hball _ (hm s (-1) (by simp)).2⟩
  have hαq : ∀ s, (αq s : ℂ) ∉ Braid.punctures P := fun s =>
    hmiss _ (hα1 s).ge ((hα1 s).trans_le (by linarith))
  have hβq : ∀ s, (βq s : ℂ) ∉ Braid.punctures P := fun _ => hmiss _ (by
    show r ≤ ‖((p : ℂ) + 2 * r) - p‖
    linarith [h2r]) h2r.le
  have hq : ∀ s, αq s ≠ βq s := fun s e => by
    have h := congrArg (fun z : closedBall (0 : ℂ) 1 => ‖(z : ℂ) - p‖) e
    have h' : r = 2 * r := (hα1 s).symm.trans (h.trans h2r)
    linarith
  have hαt : ∀ s, (αt s : ℂ) ∉ Braid.punctures P := fun s =>
    hmiss _ (hm s 1 abs_one).1 (hm s 1 abs_one).2
  have hβt : ∀ s, (βt s : ℂ) ∉ Braid.punctures P := fun s =>
    hmiss _ (hm s (-1) (by simp)).1 (hm s (-1) (by simp)).2
  have ht : ∀ s, αt s ≠ βt s := fun s e => by
    have h := congrArg Subtype.val e
    have h0 : ((r : ℝ) : ℂ) * Complex.exp (Real.pi * (s : ℝ) * Complex.I) = 0 := by
      simp [αt, βt] at h
      linear_combination h
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Complex.exp_ne_zero _) h0
  let γq : C(I, Braid.PairConfig P) :=
    ⟨fun s => Braid.PairConfig.mk P (αq s) (βq s) (hαq s) (hβq s) (hq s),
      continuous_quotient_mk'.comp ((αq.continuous.prodMk βq.continuous).subtype_mk _)⟩
  let γt : C(I, Braid.PairConfig P) :=
    ⟨fun s => Braid.PairConfig.mk P (αt s) (βt s) (hαt s) (hβt s) (ht s),
      continuous_quotient_mk'.comp ((αt.continuous.prodMk βt.continuous).subtype_mk _)⟩
  have hstart : γt 0 = γq 0 := by
    refine Quotient.sound (Or.inr (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))) <;>
      · simp [αt, βt, αq, βq, m]
        ring
  -- the translates that can be reached inside the fibre
  let H : Subgroup (Multiplicative (ℤ × ℤ)) :=
    { carrier := {g | ∀ x, Braid.LKCover.proj P x = γq 0 →
        Joined x (Braid.LKCover.deck P g x)}
      one_mem' := fun x _ => by
        rw [map_one]
        exact Joined.refl x
      mul_mem' := fun {g g'} hg hg' x hx => by
        rw [map_mul]
        exact (hg' x hx).trans (hg _ hx)
      inv_mem' := fun {g} hg x hx => by
        have h1 := hg (Braid.LKCover.deck P g⁻¹ x) hx
        rw [← Homeomorph.mul_apply, ← map_mul, mul_inv_cancel, map_one] at h1
        exact h1.symm }
  have hHq : Multiplicative.ofAdd ((1, 0) : ℤ × ℤ) ∈ H := fun x hx => by
    obtain ⟨Γ, hΓ0, hΓ⟩ := Braid.LKCover.exists_path_lift P γq x hx
    have h := end_eq_deck_q αq βq hαq hβq hq (y := (p : ℂ) + 2 * r) hp hr
      (by rw [h2r]; linarith) (fun p' hp' hle => by
        by_contra hne
        linarith [hroom p' hp' hne]) (fun s => ⟨rfl, rfl⟩) Γ hΓ
    exact hΓ0 ▸ ⟨⟨Γ, rfl, h⟩⟩
  have hHt : Multiplicative.ofAdd ((0, 1) : ℤ × ℤ) ∈ H := fun x hx => by
    obtain ⟨Γ, hΓ0, hΓ⟩ := Braid.LKCover.exists_path_lift P γt x (hx.trans hstart.symm)
    have h := end_eq_deck_t αt βt hαt hβt ht (m := m) (r := r / 2) (half_pos hr)
      (fun p' hp' => by
        have hm' : ‖((3 / 2 * r : ℝ) : ℂ)‖ = 3 / 2 * r := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        rcases eq_or_ne p' p with rfl | hne
        · rw [show (p' : ℂ) - m = -((3 / 2 * r : ℝ) : ℂ) by simp [m], norm_neg, hm']
          linarith
        · have := norm_sub_norm_le ((p' : ℂ) - p) ((3 / 2 * r : ℝ) : ℂ)
          rw [show (p' : ℂ) - m = ((p' : ℂ) - p) - ((3 / 2 * r : ℝ) : ℂ) by simp only [m]; ring]
          linarith [hroom p' hp' hne])
      (fun s => ⟨by simp [αt], by simp [βt]; ring⟩) Γ hΓ
    exact hΓ0 ▸ ⟨⟨Γ, rfl, h⟩⟩
  have hH : ∀ g, g ∈ H := fun g => by
    have e : g = Multiplicative.ofAdd ((1, 0) : ℤ × ℤ) ^ (Multiplicative.toAdd g).1 *
        Multiplicative.ofAdd ((0, 1) : ℤ × ℤ) ^ (Multiplicative.toAdd g).2 := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_mul, toAdd_zpow, toAdd_zpow]
      refine Prod.ext ?_ ?_ <;> simp
    rw [e]
    exact H.mul_mem (H.zpow_mem hHq _) (H.zpow_mem hHt _)
  have key : ∀ x, ∃ x', Braid.LKCover.proj P x' = γq 0 ∧ Joined x x' := fun x => by
    obtain ⟨γ⟩ := PathConnectedSpace.joined (Braid.LKCover.proj P x) (γq 0)
    obtain ⟨Γ, hΓ0, hΓ⟩ := Braid.LKCover.exists_path_lift P γ.toContinuousMap x γ.source.symm
    exact ⟨Γ 1, (hΓ 1).trans γ.target, ⟨⟨Γ, hΓ0, rfl⟩⟩⟩
  obtain ⟨x₀, -⟩ := Braid.LKCover.proj_surjective P (γq 0)
  refine ⟨⟨x₀⟩, fun x z => ?_⟩
  obtain ⟨x', hx', hxx'⟩ := key x
  obtain ⟨z', hz', hzz'⟩ := key z
  obtain ⟨g, hg⟩ := Braid.LKCover.exists_deck_eq P x' z' (hx'.trans hz'.symm)
  exact (hxx'.trans (hg ▸ hH g x' hx')).trans hzz'.symm

/-- The homomorphism `φ` is read off continuous logarithms along a loop: the two logarithms gain
`2 π i` times its two exponents. -/
theorem windingHom_eq_of_logs (γ : Path (Braid.PairConfig.base P) (Braid.PairConfig.base P))
    (U V : C(I, ℂ)) (m n : ℤ)
    (hU : ∀ s, Complex.exp (U s) = Braid.PairConfig.punctureProd P (γ s))
    (hU1 : U 1 = U 0 + 2 * Real.pi * Complex.I * m)
    (hV : ∀ s, Complex.exp (V s) = Braid.PairConfig.sepSq P (γ s))
    (hV1 : V 1 = V 0 + 2 * Real.pi * Complex.I * n) :
    windingHom P (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd (m, n) := by
  have hpp : ∀ c, ((BraidGroup.punctureProduct (markValues P) (toUnorderedConfig P c) :
      {z : ℂ // z ≠ 0}) : ℂ) = Braid.PairConfig.punctureProd P c := fun c => by
    induction c using Quotient.inductionOn with
    | _ w => exact Finset.prod_map P _ _
  have hss : ∀ c, ((BraidGroup.discriminant (markValues P) (toUnorderedConfig P c) :
      {z : ℂ // z ≠ 0}) : ℂ) = Braid.PairConfig.sepSq P c := fun c => by
    induction c using Quotient.inductionOn with
    | _ w => rfl
  have ha := BraidGroup.loopDegree_eq_ofAdd_of_exp_lift
    ((γ.map (toUnorderedConfig P).continuous).map
      (BraidGroup.punctureProduct (markValues P)).continuous) U
    (fun s => (hU s).trans (hpp _).symm) m hU1
  have hb := BraidGroup.loopDegree_eq_ofAdd_of_exp_lift
    ((γ.map (toUnorderedConfig P).continuous).map
      (BraidGroup.discriminant (markValues P)).continuous) V
    (fun s => (hV s).trans (hss _).symm) n hV1
  exact Multiplicative.toAdd.injective
    (Prod.ext (congrArg Multiplicative.toAdd ha) (congrArg Multiplicative.toAdd hb))

/-- **The homomorphism `φ`.**  It maps the fundamental group of the pairs onto `ℤ × ℤ` and gives
the translation at the end of every lifted loop, which is closed exactly when `φ` kills it. -/
theorem windingHom_spec (hP : P.Nonempty) :
    Function.Surjective (windingHom P) ∧
      ∀ (γ : Path (Braid.PairConfig.base P) (Braid.PairConfig.base P))
        (Γ : C(I, Braid.LKCover P)), (∀ s, (Braid.LKCover P).proj (Γ s) = γ s) →
          Γ 1 = Braid.LKCover.deck P
              (windingHom P (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) (Γ 0) ∧
            (Γ 1 = Γ 0 ↔
              windingHom P (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1) := by
  let φ := windingHom P
  have hlift : ∀ (γ : Path (Braid.PairConfig.base P) (Braid.PairConfig.base P))
      (Γ : C(I, Braid.LKCover P)), (∀ s, Braid.LKCover.proj P (Γ s) = γ s) →
      Γ 1 = Braid.LKCover.deck P
        (φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) (Γ 0) := by
    intro γ Γ hΓ
    obtain ⟨g, hg⟩ := Braid.LKCover.exists_deck_eq P (Γ 0) (Γ 1)
      (by rw [hΓ, hΓ, γ.source, γ.target])
    have h1 : (Γ 1).1.2.1 = (Γ 0).1.2.1 + 2 * Real.pi * Complex.I * (Multiplicative.toAdd g).1 := by
      rw [← hg, Braid.LKCover.deck_logProd]
      ring
    have h2 : (Γ 1).1.2.2 = (Γ 0).1.2.2 + 2 * Real.pi * Complex.I * (Multiplicative.toAdd g).2 := by
      rw [← hg, Braid.LKCover.deck_logSep]
      ring
    have hφ := windingHom_eq_of_logs γ
      ⟨fun s => (Γ s).1.2.1, (Braid.LKCover.continuous_logProd P).comp Γ.continuous⟩
      ⟨fun s => (Γ s).1.2.2, (Braid.LKCover.continuous_logSep P).comp Γ.continuous⟩ _ _
      (fun s => (Γ s).2.1.trans (congrArg (Braid.PairConfig.punctureProd P) (hΓ s))) h1
      (fun s => (Γ s).2.2.trans (congrArg (Braid.PairConfig.sepSq P) (hΓ s))) h2
    rw [show φ _ = g from hφ, hg]
  refine ⟨fun g => ?_, fun γ Γ hΓ => ⟨hlift γ Γ hΓ, ?_, ?_⟩⟩
  · -- a path of the connected cover from the base point to its translate projects to a loop
    obtain ⟨Γ⟩ := (pathConnectedSpace_lkCover hP).joined (Braid.LKCover.base P)
      (Braid.LKCover.deck P g (Braid.LKCover.base P))
    let γ : Path (Braid.PairConfig.base P) (Braid.PairConfig.base P) :=
      ⟨⟨fun s => Braid.LKCover.proj P (Γ s),
        (Braid.LKCover.continuous_proj P).comp Γ.continuous⟩,
        congrArg (Braid.LKCover.proj P) Γ.source, congrArg (Braid.LKCover.proj P) Γ.target⟩
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ), ?_⟩
    have h := hlift γ Γ.toContinuousMap fun _ => rfl
    simp only [Path.coe_toContinuousMap, Γ.target, Γ.source] at h
    refine (inv_mul_eq_one.1 (eq_one_of_deck_eq (x := Braid.LKCover.base P) ?_))
    rw [map_mul, Homeomorph.mul_apply, h, ← Homeomorph.mul_apply, ← map_mul, inv_mul_cancel,
      map_one, Homeomorph.one_apply]
  · intro h
    exact eq_one_of_deck_eq ((hlift γ Γ hΓ).symm.trans h)
  · intro h
    rw [hlift γ Γ hΓ, h, map_one]
    rfl

end StandardForms.LawrenceKrammer
