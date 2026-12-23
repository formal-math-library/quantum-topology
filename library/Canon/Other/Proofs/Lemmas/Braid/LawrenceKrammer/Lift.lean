import Canon.Other.Proofs.Braid.LawrenceKrammer.Cover
import Canon.Other.Proofs.Lemmas.Braid.LawrenceKrammer.AlexanderTrick
import Canon.Other.Proofs.Lemmas.Topology.ComplexLog
import Canon.Other.Proofs.Lemmas.Topology.DiscFiniteCompl
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Lifting homeomorphisms of the punctured disc to the covering of the space of pairs

For at least one puncture the covering is connected. A homeomorphism in `H(D, P)` has exactly one
lift fixing the base point: existence follows by lifting the Alexander isotopy, which moves the
punctures, through the exponential map; the lift commutes with the covering transformations.
-/

noncomputable section

open scoped unitInterval Real
open Complex (slitPlane)

namespace Canon.LawrenceKrammer

open PuncturedDisc

variable {n : ℕ}

/-! ### The space of pairs -/

namespace PairSpace

theorem isOpenQuotientMap_mk : IsOpenQuotientMap (mk : OrderedPair n → PairSpace n) where
  surjective := mk_surjective
  continuous := continuous_mk
  isOpenMap U hU := by
    show IsOpen (Quotient.mk (pairSetoid n) '' U)
    refine isQuotientMap_quotient_mk'.isOpen_preimage.1 ?_
    have : Quotient.mk (pairSetoid n) ⁻¹' (Quotient.mk (pairSetoid n) '' U) =
        U ∪ OrderedPair.swap ⁻¹' U := by
      ext p
      constructor
      · rintro ⟨q, hq, h⟩
        rcases Quotient.exact h with h' | h'
        · exact Or.inl (h' ▸ hq)
        · refine Or.inr ?_
          rw [h']
          exact hq
      · rintro (h | h)
        · exact ⟨p, h, rfl⟩
        · exact ⟨p.swap, h, mk_swap p⟩
    exact this.symm ▸ hU.union (hU.preimage (by unfold OrderedPair.swap; fun_prop))

/-- A symmetric continuous family of functions of an ordered pair descends to unordered pairs. -/
def familyLift (f : C(I × OrderedPair n, ℂ)) (hf : ∀ s p, f (s, p.swap) = f (s, p)) :
    C(I × PairSpace n, ℂ) where
  toFun sc := Quotient.liftOn sc.2 (fun p => f (sc.1, p)) fun p q h => by
    rcases h with rfl | rfl
    exacts [rfl, (hf _ _).symm]
  continuous_toFun :=
    ((IsOpenQuotientMap.id.prodMap isOpenQuotientMap_mk).continuous_comp_iff).1 f.continuous

/-- Points of the disc off the punctures and off one further point are joined there. -/
theorem joinedIn_compl (w : ClosedDisc) {x y : ClosedDisc} (hx : x ≠ w)
    (hxP : x ∉ Set.range (puncturePoint n)) (hy : y ≠ w)
    (hyP : y ∉ Set.range (puncturePoint n)) :
    JoinedIn {z : ClosedDisc | z ≠ w ∧ z ∉ Set.range (puncturePoint n)} x y := by
  have hS : (insert (w : ℂ) (Set.range (puncture n))).Finite := (Set.finite_range _).insert _
  have out : ∀ {z : ClosedDisc}, z ≠ w → z ∉ Set.range (puncturePoint n) →
      (z : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 \ insert (w : ℂ) (Set.range (puncture n)) := by
    intro z hz hzP
    refine ⟨z.2, ?_⟩
    rintro (h | ⟨j, hj⟩)
    · exact hz (Subtype.ext h)
    · exact hzP ⟨j, Subtype.ext hj⟩
  have h := joinedIn_closedBall_diff_finite hS (out hx hxP) (out hy hyP)
  refine ⟨⟨⟨fun t => ⟨h.somePath t, (h.somePath_mem t).1⟩, by fun_prop⟩,
    Subtype.ext h.somePath.source, Subtype.ext h.somePath.target⟩, fun t => ?_⟩
  have := (h.somePath_mem t).2
  simp only [Set.mem_insert_iff, Set.mem_range, not_or] at this
  exact ⟨fun e => this.1 (congrArg Subtype.val e),
    fun ⟨j, hj⟩ => this.2 ⟨j, congrArg Subtype.val hj⟩⟩

/-- Moving the first point of an ordered pair. -/
theorem joined_fst {x x' y : ClosedDisc} (h : x ≠ y ∧ x ∉ Set.range (puncturePoint n) ∧
      y ∉ Set.range (puncturePoint n))
    (h' : x' ≠ y ∧ x' ∉ Set.range (puncturePoint n) ∧ y ∉ Set.range (puncturePoint n)) :
    Joined (⟨(x, y), h⟩ : OrderedPair n) ⟨(x', y), h'⟩ := by
  have hj := joinedIn_compl y h.1 h.2.1 h'.1 h'.2.1
  exact ⟨⟨⟨fun t => ⟨(hj.somePath t, y), (hj.somePath_mem t).1, (hj.somePath_mem t).2, h.2.2⟩,
    by fun_prop⟩, by simp, by simp⟩⟩

theorem continuous_swap : Continuous (OrderedPair.swap : OrderedPair n → OrderedPair n) := by
  unfold OrderedPair.swap
  fun_prop

theorem joined (c d : PairSpace n) : Joined c d := by
  obtain ⟨⟨⟨x, y⟩, hp⟩, rfl⟩ := mk_surjective c
  obtain ⟨⟨⟨x', y'⟩, hq⟩, rfl⟩ := mk_surjective d
  have hfin : ({z : ℂ | z = x ∨ z = y ∨ z = x' ∨ z = y'} ∪ Set.range (puncture n)).Finite :=
    ((Set.toFinite ({(x : ℂ), (y : ℂ), (x' : ℂ), (y' : ℂ)} : Set ℂ)).subset
      fun z hz => by simpa using hz).union (Set.finite_range _)
  obtain ⟨z, hz, hz'⟩ : (Metric.closedBall (0 : ℂ) 1 \ _).Nonempty :=
    ((Set.Icc_infinite (show (0 : ℝ) < 1 / 2 by norm_num)).image
      (Complex.ofReal_injective.injOn (s := Set.Icc 0 (1 / 2)))).mono (by
        rintro _ ⟨t, ⟨h0, h1⟩, rfl⟩
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg h0]
        linarith) |>.sdiff hfin |>.nonempty
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_range, not_or, not_exists] at hz'
  obtain ⟨⟨h1, h2, h3, h4⟩, hP⟩ := hz'
  let w : ClosedDisc := ⟨z, hz⟩
  have hwP : w ∉ Set.range (puncturePoint n) := fun ⟨j, hj⟩ => hP j (congrArg Subtype.val hj)
  have ne : ∀ {u : ClosedDisc}, z ≠ u → w ≠ u := fun h e => h (congrArg Subtype.val e)
  have s₁ := (joined_fst hp ⟨ne h2, hwP, hp.2.2⟩).map continuous_mk
  have s₂ := ((joined_fst (x := y) (x' := y') (y := w) ⟨(ne h2).symm, hp.2.2, hwP⟩
    ⟨(ne h4).symm, hq.2.2, hwP⟩).map continuous_swap).map continuous_mk
  have s₃ := (joined_fst ⟨ne h4, hwP, hq.2.2⟩ hq).map continuous_mk
  exact (s₁.trans s₂).trans s₃

end PairSpace

open PairSpace

/-! ### The covering -/

namespace Cover

variable [NeZero n]

theorem exists_deck_eq {z w : Cover n} (h : proj z = proj w) : ∃ d, deck d z = w := by
  obtain ⟨a, ha⟩ : ∃ a : ℤ, w.1.2.1 = z.1.2.1 + a * (2 * π * Complex.I) :=
    Complex.exp_eq_exp_iff_exists_int.1 (by rw [w.2.1, z.2.1]; exact congrArg qWinder h.symm)
  obtain ⟨b, hb⟩ : ∃ b : ℤ, w.1.2.2 = z.1.2.2 + b * (2 * π * Complex.I) :=
    Complex.exp_eq_exp_iff_exists_int.1 (by rw [w.2.2, z.2.2]; exact congrArg tWinder h.symm)
  exact ⟨(a, b), ext h ha.symm hb.symm⟩

/-- Every point is joined to a point over the base pair. -/
theorem exists_joined_deck_base (z : Cover n) : ∃ d, Joined (deck d (base n)) z := by
  obtain ⟨γ⟩ := PairSpace.joined (proj z) (PairSpace.base n)
  obtain ⟨L, hL, hL0⟩ := exists_log_homotopy (A := Unit)
    ⟨fun p => qWinder (γ p.1), continuous_qWinder.comp (by fun_prop)⟩
    (fun _ => qWinder_ne_zero _) (.const _ z.1.2.1)
    (fun _ => z.2.1.trans (congrArg qWinder γ.source.symm))
  obtain ⟨M, hM, hM0⟩ := exists_log_homotopy (A := Unit)
    ⟨fun p => tWinder (γ p.1), continuous_tWinder.comp (by fun_prop)⟩
    (fun _ => tWinder_ne_zero _) (.const _ z.1.2.2)
    (fun _ => z.2.2.trans (congrArg tWinder γ.source.symm))
  let Γ : I → Cover n := fun s => ⟨(γ s, L (s, ()), M (s, ())), hL (s, ()), hM (s, ())⟩
  have hΓ : Continuous Γ := by
    unfold Γ Cover
    fun_prop
  have h0 : Γ 0 = z := ext γ.source (hL0 ()) (hM0 ())
  obtain ⟨d, hd⟩ := exists_deck_eq (z := base n) (w := Γ 1) γ.target.symm
  exact ⟨d, ⟨(Path.mk ⟨Γ, hΓ⟩ h0 hd.symm).symm⟩⟩

theorem joined_deck {z w : Cover n} (h : Joined z w) (d : ℤ × ℤ) :
    Joined (deck d z) (deck d w) :=
  h.map (deck d).continuous

/-- A translation that joins some point to its image joins the base point to its image. -/
theorem joined_base_deck {z : Cover n} {d : ℤ × ℤ} (h : Joined z (deck d z)) :
    Joined (base n) (deck d (base n)) := by
  obtain ⟨e, he⟩ := exists_joined_deck_base z
  have h1 : Joined (base n) (deck (-e) z) := by
    simpa [← deck_add, deck_zero] using joined_deck he (-e)
  have h2 : Joined (deck (-e) z) (deck d (deck (-e) z)) := by
    simpa [← deck_add, add_comm] using joined_deck h (-e)
  exact (h1.trans h2).trans (joined_deck h1 d).symm

/-- The loop of pairs turning anticlockwise by half a turn around `-i/2` at radius `1/4`, so that
the two points change places, lifts to a path from a point to its translate by `t`. -/
theorem exists_swap_loop_lift : ∃ (z : Cover n) (Γ : Path z (deck (0, 1) z)),
    ∀ s : I, ∃ p : OrderedPair n, proj (Γ s) = PairSpace.mk p ∧
      (p.1.1 : ℂ) = -(1 / 2) * Complex.I + (1 / 4 : ℝ) * Complex.exp (π * (s : ℝ) * Complex.I) ∧
      (p.1.2 : ℂ) = -(1 / 2) * Complex.I - (1 / 4 : ℝ) * Complex.exp (π * (s : ℝ) * Complex.I) := by
  let v : ℂ := -(1 / 2) * Complex.I
  let u : I → ℂ := fun s => (1 / 4 : ℝ) * Complex.exp (π * (s : ℝ) * Complex.I)
  have hu : ∀ s, ‖u s‖ = 1 / 4 := fun s => by
    simp only [u, norm_mul, Complex.norm_real, ← Complex.ofReal_mul,
      Complex.norm_exp_ofReal_mul_I]
    norm_num
  have hv : ‖v‖ = 1 / 2 := by simp [v]
  have hvp : ∀ j, 1 / 2 ≤ ‖v - puncture n j‖ := fun j => by
    refine le_trans (le_of_eq ?_) (Complex.abs_im_le_norm _)
    simp [v, puncture]
  have mem : ∀ s (c : ℂ), ‖c‖ = 1 → v + c * u s ∈ Metric.closedBall (0 : ℂ) 1 := fun s c hc => by
    rw [mem_closedBall_zero_iff]
    refine (norm_add_le _ _).trans ?_
    rw [hv, norm_mul, hc, hu]
    norm_num
  have avoid : ∀ s (c : ℂ), ‖c‖ = 1 → ∀ j, v + c * u s ≠ puncture n j := fun s c hc j h => by
    have := hvp j
    rw [show v - puncture n j = -(c * u s) by rw [← h]; ring, norm_neg, norm_mul, hc, hu] at this
    norm_num at this
  let P : I → OrderedPair n := fun s =>
    ⟨(⟨v + 1 * u s, mem s 1 norm_one⟩, ⟨v + -1 * u s, mem s (-1) (by simp)⟩),
      fun h => by
        have := congrArg Subtype.val h
        have h0 : u s = 0 := by simp at this; linear_combination this / 2
        simpa [h0] using hu s,
      fun ⟨j, hj⟩ => avoid s 1 norm_one j (congrArg Subtype.val hj).symm,
      fun ⟨j, hj⟩ => avoid s (-1) (by simp) j (congrArg Subtype.val hj).symm⟩
  have hsmall : ∀ s j, ‖u s ^ 2 / (v - puncture n j) ^ 2‖ < 1 := fun s j => by
    rw [norm_div, norm_pow, norm_pow, hu, div_lt_one (by nlinarith [hvp j])]
    nlinarith [hvp j]
  have hne : ∀ j, v - puncture n j ≠ 0 := fun j h => by
    have := hvp j
    rw [h] at this
    norm_num at this
  let A : I → ℂ := fun s => ∑ j, (Complex.log ((v - puncture n j) ^ 2) +
    Complex.log (1 - u s ^ 2 / (v - puncture n j) ^ 2))
  let B : I → ℂ := fun s => Complex.log ((1 / 2 : ℂ) ^ 2) + 2 * π * (s : ℝ) * Complex.I
  have hA : ∀ s, Complex.exp (A s) = qWinder (PairSpace.mk (P s)) := fun s => by
    rw [Complex.exp_sum, qWinder_mk]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [exp_add_log (pow_ne_zero 2 (hne j)) (Complex.slitPlane_ne_zero
      (slitPlane_one_sub (hsmall s j))), mul_sub, mul_one,
      mul_div_cancel₀ _ (pow_ne_zero 2 (hne j))]
    simp only [P]
    ring
  have hB : ∀ s, Complex.exp (B s) = tWinder (PairSpace.mk (P s)) := fun s => by
    rw [Complex.exp_add, Complex.exp_log (by norm_num), tWinder_mk]
    simp only [P, u]
    rw [show 2 * (π : ℂ) * (s : ℝ) * Complex.I =
      ((2 : ℕ) : ℂ) * (π * (s : ℝ) * Complex.I) by push_cast; ring, Complex.exp_nat_mul]
    push_cast
    ring
  have cA : Continuous A := by
    refine continuous_finsetSum _ fun j _ => continuous_const.add ?_
    exact Continuous.clog (by fun_prop) fun s => slitPlane_one_sub (hsmall s j)
  let Γ : I → Cover n := fun s => ⟨(PairSpace.mk (P s), A s, B s), hA s, hB s⟩
  have hΓ : Continuous Γ := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (Continuous.prodMk cA ?_)) _
    · exact continuous_mk.comp (by fun_prop)
    · fun_prop
  have u1 : u 1 = -u 0 := by simp [u, Complex.exp_pi_mul_I]
  refine ⟨Γ 0, ⟨⟨Γ, hΓ⟩, rfl, ext ?_ ?_ ?_⟩, fun s => ⟨P s, rfl, by simp [P, v, u],
    by simp [P, v, u, sub_eq_add_neg]⟩⟩
  · show PairSpace.mk (P 1) = PairSpace.mk (P 0)
    rw [← mk_swap (P 0)]
    congr 1
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) <;>
      simp [P, OrderedPair.swap, u1]
  · show A 1 = A 0 + ((0 : ℤ) : ℂ) * _
    simp [A, u1]
  · show B 1 = B 0 + ((1 : ℤ) : ℂ) * _
    simp [B]

/-- The loop of pairs in which one point circles the leftmost puncture anticlockwise, the other
resting at `-9i/10`, lifts to a path from a point to its translate by `q`. -/
theorem exists_meridian_lift : ∃ (z : Cover n) (Γ : Path z (deck (1, 0) z)),
    ∀ s : I, ∃ p : OrderedPair n, proj (Γ s) = PairSpace.mk p ∧
      (p.1.1 : ℂ) = puncture n 0 + radius n * Complex.exp (2 * π * (s : ℝ) * Complex.I) ∧
      (p.1.2 : ℂ) = -(9 / 10 : ℝ) * Complex.I := by
  let j₀ : Fin n := 0
  let p : ℂ := puncture n j₀
  let v : ℂ := -(9 / 10 : ℝ) * Complex.I
  let u : I → ℂ := fun s => (radius n : ℝ) * Complex.exp (2 * π * (s : ℝ) * Complex.I)
  have hr := radius_pos n
  have hr2 : radius n ≤ 1 / 2 := by
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    nlinarith [succ_mul_radius n]
  have hu : ∀ s, ‖u s‖ = radius n := fun s => by
    simp only [u, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    rw [show 2 * (π : ℂ) * (s : ℝ) * Complex.I = ((2 * π * (s : ℝ) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hv : ‖v‖ = 9 / 10 := by simp [v]
  have hvp : ∀ j, 9 / 10 ≤ ‖v - puncture n j‖ := fun j => by
    refine le_trans (le_of_eq ?_) (Complex.abs_im_le_norm _)
    simp [v, puncture]
    norm_num
  have hsep : ∀ j, j ≠ j₀ → 2 * radius n ≤ ‖p - puncture n j‖ := fun j hj => by
    have hne : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
    have h1 : (1 : ℝ) ≤ (j : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hne
    simp only [p, puncture, j₀, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [le_abs]
    right
    simp only [Fin.val_zero, Nat.cast_zero]
    nlinarith
  have hx : ∀ s, ‖p + u s‖ ≤ 1 := fun s => by
    refine (norm_add_le _ _).trans ?_
    rw [hu]
    simp only [p, puncture, j₀, Complex.norm_real, Real.norm_eq_abs, Fin.val_zero, Nat.cast_zero]
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    rw [abs_of_nonpos (by nlinarith [succ_mul_radius n])]
    linarith
  have hu0 : ∀ s, u s ≠ 0 := fun s h => hr.ne' (by rw [← hu s, h, norm_zero])
  have hxy : ∀ s, ‖u s / (p - v)‖ < 1 := fun s => by
    have := hvp j₀
    rw [norm_div, hu, norm_sub_rev, div_lt_one (by linarith)]
    linarith
  have hsmall : ∀ s j, j ≠ j₀ → ‖u s / (p - puncture n j)‖ < 1 := fun s j hj => by
    have := hsep j hj
    rw [norm_div, hu, div_lt_one (by linarith)]
    linarith
  have hne1 : ∀ {w : ℂ}, ‖w‖ < 1 → (1 : ℂ) + w ∈ slitPlane :=
    fun h => Complex.mem_slitPlane_of_norm_lt_one h
  have hpv : p - v ≠ 0 := fun h => by
    have := hvp j₀
    rw [norm_sub_rev, show puncture n j₀ - v = p - v from rfl, h, norm_zero] at this
    linarith
  have hvne : ∀ j, v - puncture n j ≠ 0 := fun j h => by
    have := hvp j
    rw [h, norm_zero] at this
    linarith
  have hpne : ∀ j, j ≠ j₀ → p - puncture n j ≠ 0 := fun j hj h => by
    have := hsep j hj
    rw [h, norm_zero] at this
    linarith
  let P : I → OrderedPair n := fun s =>
    ⟨(⟨p + u s, mem_closedBall_zero_iff.2 (hx s)⟩,
        ⟨v, mem_closedBall_zero_iff.2 (by rw [hv]; norm_num)⟩),
      fun h => by
        have e : p + u s = v := congrArg Subtype.val h
        have := hxy s
        rw [show u s = -(p - v) by linear_combination e, neg_div, div_self hpv, norm_neg,
          norm_one] at this
        exact lt_irrefl _ this,
      fun ⟨j, hj⟩ => by
        have e : puncture n j = p + u s := congrArg Subtype.val hj
        rcases eq_or_ne j j₀ with rfl | hj'
        · exact hu0 s (by linear_combination -e)
        · have := hsmall s j hj'
          rw [show u s = -(p - puncture n j) by linear_combination -e, neg_div,
            div_self (hpne j hj'), norm_neg, norm_one] at this
          exact lt_irrefl _ this,
      fun ⟨j, hj⟩ => hvne j (sub_eq_zero.2 (congrArg Subtype.val hj).symm)⟩
  let A : I → ℂ := fun s => ∑ j, (Complex.log (v - puncture n j) +
    if j = j₀ then Complex.log (radius n : ℝ) + 2 * π * (s : ℝ) * Complex.I
    else Complex.log (p - puncture n j) + Complex.log (1 + u s / (p - puncture n j)))
  let B : I → ℂ := fun s => Complex.log ((p - v) ^ 2) + 2 * Complex.log (1 + u s / (p - v))
  have hA : ∀ s, Complex.exp (A s) = qWinder (PairSpace.mk (P s)) := fun s => by
    rw [Complex.exp_sum, qWinder_mk]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Complex.exp_add, Complex.exp_log (hvne j)]
    show _ = (p + u s - puncture n j) * (v - puncture n j)
    by_cases hj : j = j₀
    · rw [if_pos hj, Complex.exp_add, Complex.exp_log (by exact_mod_cast hr.ne'), hj]
      simp only [u, p]
      ring
    · rw [if_neg hj, exp_add_log (hpne j hj) (Complex.slitPlane_ne_zero (hne1 (hsmall s j hj))),
        mul_add, mul_one, mul_div_cancel₀ _ (hpne j hj)]
      ring
  have hB : ∀ s, Complex.exp (B s) = tWinder (PairSpace.mk (P s)) := fun s => by
    rw [Complex.exp_add, Complex.exp_log (pow_ne_zero 2 hpv),
      show (2 : ℂ) * Complex.log (1 + u s / (p - v)) =
        ((2 : ℕ) : ℂ) * Complex.log (1 + u s / (p - v)) by norm_num,
      Complex.exp_nat_mul, Complex.exp_log (Complex.slitPlane_ne_zero (hne1 (hxy s))),
      ← mul_pow, mul_add, mul_one, mul_div_cancel₀ _ hpv]
    show _ = (p + u s - v) ^ 2
    ring
  have cA : Continuous A := by
    refine continuous_finsetSum _ fun j _ => continuous_const.add ?_
    by_cases hj : j = j₀
    · simp only [if_pos hj]
      fun_prop
    · simp only [if_neg hj]
      exact continuous_const.add (Continuous.clog (by fun_prop) fun s => hne1 (hsmall s j hj))
  let Γ : I → Cover n := fun s => ⟨(PairSpace.mk (P s), A s, B s), hA s, hB s⟩
  have hΓ : Continuous Γ := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (Continuous.prodMk cA ?_)) _
    · exact continuous_mk.comp (by fun_prop)
    · exact continuous_const.add
        (continuous_const.mul (Continuous.clog (by fun_prop) fun s => hne1 (hxy s)))
  have u1 : u 1 = u 0 := by simp [u, Complex.exp_two_pi_mul_I]
  refine ⟨Γ 0, ⟨⟨Γ, hΓ⟩, rfl, ext ?_ ?_ ?_⟩, fun s => ⟨P s, rfl, rfl, rfl⟩⟩
  · show PairSpace.mk (P 1) = PairSpace.mk (P 0)
    simp [P, u1]
  · show A 1 = A 0 + ((1 : ℤ) : ℂ) * _
    simp only [A, u1, Int.cast_one, one_mul]
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single j₀ (fun j _ hj => by simp [hj]) (by simp)]
    simp
  · show B 1 = B 0 + ((0 : ℤ) : ℂ) * _
    simp [B, u1]

theorem joined (z w : Cover n) : Joined z w := by
  have gq : Joined (base n) (deck (1, 0) (base n)) := by
    obtain ⟨x, Γ, -⟩ := exists_meridian_lift (n := n)
    exact joined_base_deck ⟨Γ⟩
  have gt : Joined (base n) (deck (0, 1) (base n)) := by
    obtain ⟨x, Γ, -⟩ := exists_swap_loop_lift (n := n)
    exact joined_base_deck ⟨Γ⟩
  let S : AddSubgroup (ℤ × ℤ) :=
    { carrier := {d | Joined (base n) (deck d (base n))}
      zero_mem' := by simp [deck_zero]; exact Joined.refl _
      add_mem' := fun {a b} ha hb => by
        show Joined (base n) (deck (a + b) (base n))
        rw [deck_add]
        exact Joined.trans ha (joined_deck hb a)
      neg_mem' := fun {a} ha => by
        show Joined (base n) (deck (-a) (base n))
        simpa [← deck_add, deck_zero] using (joined_deck ha (-a)).symm }
  have all : ∀ d, Joined (base n) (deck d (base n)) := fun d => by
    have : d.1 • ((1, 0) : ℤ × ℤ) + d.2 • ((0, 1) : ℤ × ℤ) ∈ S :=
      S.add_mem (S.zsmul_mem gq _) (S.zsmul_mem gt _)
    rwa [show d.1 • ((1, 0) : ℤ × ℤ) + d.2 • ((0, 1) : ℤ × ℤ) = d by simp] at this
  obtain ⟨d, hd⟩ := exists_joined_deck_base z
  obtain ⟨e, he⟩ := exists_joined_deck_base w
  exact (((all d).trans hd).symm.trans (all e)).trans he

instance : PathConnectedSpace (Cover n) where
  nonempty := ⟨base n⟩
  joined := joined

/-- Two maps over the same map of pairs that agree at one point are equal. -/
theorem eq_of_proj_eq {f g : C(Cover n, Cover n)}
    (h : ∀ z, proj (f z) = proj (g z)) {z₀ : Cover n} (h₀ : f z₀ = g z₀) : f = g := by
  have cq : ∀ k : C(Cover n, Cover n), Continuous fun z => (k z).1.2.1 := fun k =>
    (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).comp k.continuous
  have ct : ∀ k : C(Cover n, Cover n), Continuous fun z => (k z).1.2.2 := fun k =>
    (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).comp k.continuous
  have h2 := eq_of_exp_eq (cq f) (cq g)
    (fun z => (f z).2.1.trans ((congrArg qWinder (h z)).trans (g z).2.1.symm)) z₀ (by rw [h₀])
  have h3 := eq_of_exp_eq (ct f) (ct g)
    (fun z => (f z).2.2.trans ((congrArg tWinder (h z)).trans (g z).2.2.symm)) z₀ (by rw [h₀])
  exact ContinuousMap.ext fun z => ext (h z) (congr_fun h2 z) (congr_fun h3 z)

end Cover

variable [NeZero n]

/-! ### Logarithms along families of embeddings of the disc -/

theorem exists_winder_logs (Φ : C(I × ClosedDisc, ℂ))
    (hinj : ∀ s, Function.Injective fun x => Φ (s, x)) (h₀ : ∀ x, Φ (0, x) = x)
    (hbd : ∀ (s : I) (x : ClosedDisc), ‖(x : ℂ)‖ = 1 → Φ (s, x) = x)
    (hlt : ∀ s j, ‖Φ (s, puncturePoint n j)‖ < 1)
    (π₁ : Equiv.Perm (Fin n)) (h₁ : ∀ j, Φ (1, puncturePoint n j) = puncture n (π₁ j)) :
    ∃ Lq Lt : C(I × Cover n, ℂ),
      (∀ (s : I) (z : Cover n) (p : OrderedPair n), Cover.proj z = PairSpace.mk p →
        Complex.exp (Lq (s, z)) = (∏ j, (Φ (s, p.1.1) - Φ (s, puncturePoint n j)) *
          (Φ (s, p.1.2) - Φ (s, puncturePoint n j))) ∧
        Complex.exp (Lt (s, z)) = (Φ (s, p.1.1) - Φ (s, p.1.2)) ^ 2) ∧
      (∀ z, Lq (0, z) = z.1.2.1 ∧ Lt (0, z) = z.1.2.2) ∧
      (∀ s d z, Lq (s, Cover.deck d z) = Lq (s, z) + (d : ℤ × ℤ).1 * (2 * π * Complex.I) ∧
        Lt (s, Cover.deck d z) = Lt (s, z) + d.2 * (2 * π * Complex.I)) ∧
      Lq (1, Cover.base n) = (Cover.base n).1.2.1 ∧
      Lt (1, Cover.base n) = (Cover.base n).1.2.2 := by
  let fq : C(I × OrderedPair n, ℂ) := ⟨fun sp =>
    ∏ j, (Φ (sp.1, sp.2.1.1) - Φ (sp.1, puncturePoint n j)) *
      (Φ (sp.1, sp.2.1.2) - Φ (sp.1, puncturePoint n j)), by fun_prop⟩
  let ft : C(I × OrderedPair n, ℂ) := ⟨fun sp => (Φ (sp.1, sp.2.1.1) - Φ (sp.1, sp.2.1.2)) ^ 2,
    by fun_prop⟩
  let gq := familyLift fq fun s p => by
    show (∏ j, (Φ (s, p.1.2) - Φ (s, puncturePoint n j)) *
      (Φ (s, p.1.1) - Φ (s, puncturePoint n j))) = ∏ j, (Φ (s, p.1.1) - Φ (s, puncturePoint n j)) *
        (Φ (s, p.1.2) - Φ (s, puncturePoint n j))
    exact Finset.prod_congr rfl fun j _ => mul_comm _ _
  let gt := familyLift ft fun s p => by
    show (Φ (s, p.1.2) - Φ (s, p.1.1)) ^ 2 = (Φ (s, p.1.1) - Φ (s, p.1.2)) ^ 2
    ring
  have gq0 : ∀ sc, gq sc ≠ 0 := by
    rintro ⟨s, c⟩
    obtain ⟨p, rfl⟩ := mk_surjective c
    show (∏ j, (Φ (s, p.1.1) - Φ (s, puncturePoint n j)) *
      (Φ (s, p.1.2) - Φ (s, puncturePoint n j))) ≠ 0
    refine Finset.prod_ne_zero_iff.2 fun j _ => mul_ne_zero ?_ ?_
    · exact sub_ne_zero.2 ((hinj s).ne fun h => p.2.2.1 ⟨j, h.symm⟩)
    · exact sub_ne_zero.2 ((hinj s).ne fun h => p.2.2.2 ⟨j, h.symm⟩)
  have gt0 : ∀ sc, gt sc ≠ 0 := by
    rintro ⟨s, c⟩
    obtain ⟨p, rfl⟩ := mk_surjective c
    exact pow_ne_zero 2 (sub_ne_zero.2 ((hinj s).ne p.2.1))
  have start : ∀ z : Cover n, Complex.exp z.1.2.1 = gq (0, Cover.proj z) ∧
      Complex.exp z.1.2.2 = gt (0, Cover.proj z) := fun z => by
    obtain ⟨p, hp⟩ := mk_surjective (Cover.proj z)
    rw [← hp]
    refine ⟨z.2.1.trans ?_, z.2.2.trans ?_⟩
    · rw [show z.1.1 = PairSpace.mk p from hp.symm]
      show _ = ∏ j, (Φ (0, p.1.1) - Φ (0, puncturePoint n j)) *
        (Φ (0, p.1.2) - Φ (0, puncturePoint n j))
      simp [h₀, puncturePoint]
    · rw [show z.1.1 = PairSpace.mk p from hp.symm]
      show _ = (Φ (0, p.1.1) - Φ (0, p.1.2)) ^ 2
      simp [h₀]
  obtain ⟨Lq, hLq, hLq0⟩ := exists_log_homotopy
    (gq.comp ((ContinuousMap.id I).prodMap Cover.proj)) (fun _ => gq0 _)
    ⟨fun z : Cover n => z.1.2.1, by unfold Cover; fun_prop⟩ fun z => (start z).1
  obtain ⟨Lt, hLt, hLt0⟩ := exists_log_homotopy
    (gt.comp ((ContinuousMap.id I).prodMap Cover.proj)) (fun _ => gt0 _)
    ⟨fun z : Cover n => z.1.2.2, by unfold Cover; fun_prop⟩ fun z => (start z).2
  refine ⟨Lq, Lt, fun s z p hp => ⟨?_, ?_⟩, fun z => ⟨hLq0 z, hLt0 z⟩, fun s d z => ⟨?_, ?_⟩,
    ?_, ?_⟩
  · rw [hLq]
    show gq (s, Cover.proj z) = _
    rw [hp]
    rfl
  · rw [hLt]
    show gt (s, Cover.proj z) = _
    rw [hp]
    rfl
  · refine congr_fun (eq_of_exp_eq (f := fun s => Lq (s, Cover.deck d z))
      (g := fun s => Lq (s, z) + d.1 * (2 * π * Complex.I)) (by fun_prop) (by fun_prop)
      (fun s => ?_) 0 ?_) s
    · rw [Cover.exp_add_two_pi_mul_I, hLq, hLq]
      rfl
    · rw [hLq0, hLq0]
      rfl
  · refine congr_fun (eq_of_exp_eq (f := fun s => Lt (s, Cover.deck d z))
      (g := fun s => Lt (s, z) + d.2 * (2 * π * Complex.I)) (by fun_prop) (by fun_prop)
      (fun s => ?_) 0 ?_) s
    · rw [Cover.exp_add_two_pi_mul_I, hLt, hLt]
      rfl
    · rw [hLt0, hLt0]
      rfl
  · -- the punctures move inside the open disc, so each term keeps a principal logarithm
    have hd : ∀ (d : ClosedDisc), ‖(d : ℂ)‖ = 1 → ∀ s j,
        1 - Φ (s, puncturePoint n j) / d ∈ slitPlane := fun d hd s j =>
      slitPlane_one_sub (by rw [norm_div, hd, div_one]; exact hlt s j)
    let l : ClosedDisc → I → ℂ := fun d s =>
      ∑ j, Complex.log (1 - Φ (s, puncturePoint n j) / d)
    let L : I → ℂ := fun s => (Cover.base n).1.2.1 + (l leftBasePoint s + l rightBasePoint s) -
      (l leftBasePoint 0 + l rightBasePoint 0)
    have cl : ∀ d : ClosedDisc, ‖(d : ℂ)‖ = 1 → Continuous (l d) := fun d h =>
      continuous_finsetSum _ fun j _ => Continuous.clog (by fun_prop) fun s => hd d h s j
    have el : ∀ d : ClosedDisc, ‖(d : ℂ)‖ = 1 → ∀ s,
        Complex.exp (l d s) * (d : ℂ) ^ n = ∏ j, (Φ (s, d) - Φ (s, puncturePoint n j)) := by
      intro d h s
      have d0 : (d : ℂ) ≠ 0 := fun e => by simp [e] at h
      rw [Complex.exp_sum, show (d : ℂ) ^ n = ∏ _j : Fin n, (d : ℂ) by simp,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Complex.exp_log (Complex.slitPlane_ne_zero (hd d h s j)), hbd s d h]
      field_simp
    have base_exp : ∀ s, Complex.exp (Lq (s, Cover.base n)) =
        (∏ j, (Φ (s, leftBasePoint) - Φ (s, puncturePoint n j))) *
          ∏ j, (Φ (s, rightBasePoint) - Φ (s, puncturePoint n j)) := fun s => by
      rw [hLq, ← Finset.prod_mul_distrib]
      rfl
    have eL : (fun s => Lq (s, Cover.base n)) = L := by
      refine eq_of_exp_eq (by fun_prop) ((continuous_const.add
        ((cl _ norm_leftBasePoint).add (cl _ norm_rightBasePoint))).sub continuous_const)
        (fun s => ?_) 0 (by rw [hLq0]; simp [L])
      have h0 := base_exp 0
      rw [hLq0] at h0
      rw [base_exp, Complex.exp_sub, Complex.exp_add, Complex.exp_add, Complex.exp_add,
        show Complex.exp (Cover.base n).1.2.1 = _ from h0, ← el _ norm_leftBasePoint,
        ← el _ norm_rightBasePoint, ← el _ norm_leftBasePoint 0,
        ← el _ norm_rightBasePoint 0]
      field_simp [Complex.exp_ne_zero]
    have l1 : ∀ d, l d 1 = l d 0 := fun d => by
      simp only [l, h₁, h₀]
      exact Equiv.sum_comp π₁ fun j => Complex.log (1 - puncture n j / d)
    rw [show Lq (1, Cover.base n) = L 1 from congr_fun eL 1]
    simp [L, l1]
  · have eL : (fun s => Lt (s, Cover.base n)) = fun _ => (Cover.base n).1.2.2 := by
      refine eq_of_exp_eq (by fun_prop) continuous_const (fun s => ?_) 0 (by rw [hLt0]; rfl)
      rw [hLt, (Cover.base n).2.2]
      show (Φ (s, leftBasePoint) - Φ (s, rightBasePoint)) ^ 2 = _
      rw [hbd s _ norm_leftBasePoint, hbd s _ norm_rightBasePoint]
      rfl
    exact congr_fun eL 1

/-- A continuous family of self-maps over a family of maps of pairs. -/
theorem exists_cover_map {A : Type*} [TopologicalSpace A] (c : C(A, PairSpace n))
    (a b : C(A, ℂ)) (ha : ∀ x, Complex.exp (a x) = qWinder (c x))
    (hb : ∀ x, Complex.exp (b x) = tWinder (c x)) :
    ∃ K : C(A, Cover n), ∀ x, Cover.proj (K x) = c x ∧ (K x).1.2.1 = a x ∧ (K x).1.2.2 = b x :=
  ⟨⟨fun x => ⟨(c x, a x, b x), ha x, hb x⟩, by unfold Cover; fun_prop⟩,
    fun _ => ⟨rfl, rfl, rfl⟩⟩

/-! ### Existence of lifts -/

/-- Existence of lifts: over every element of `H(D, P)` there is a map fixing the base point
that commutes with the covering transformations. -/
theorem exists_lift (h : homeoGroup n) :
    ∃ g : C(Cover n, Cover n), (∀ z, Cover.proj (g z) = PairSpace.map h (Cover.proj z)) ∧
      g (Cover.base n) = Cover.base n ∧ ∀ d z, g (Cover.deck d z) = Cover.deck d (g z) := by
  let Φ : C(I × ClosedDisc, ℂ) :=
    ⟨fun p => alexander h (p.1, p.2), (continuous_alexander h).comp (by fun_prop)⟩
  have hlt : ∀ s j, ‖Φ (s, puncturePoint n j)‖ < 1 := fun s j => by
    by_contra hge
    have e : Φ (s, puncturePoint n j) = puncture n j :=
      injective_alexander h s (alexander_eq_self h s (not_lt.1 hge))
    exact hge (e.symm ▸ norm_puncture_lt_one j)
  obtain ⟨Lq, Lt, hexp, h0, hdeck, hq, ht⟩ := exists_winder_logs (n := n) Φ
    (fun s => (injective_alexander h s).comp Subtype.val_injective)
    (fun x => by simp [Φ, alexander]) (fun s x hx => alexander_eq_self h s hx.ge) hlt
    (permHom n h) fun j => by
      show alexander h (1, puncturePoint n j) = _
      rw [alexander_one, ← puncturePoint_permFun]
      rfl
  have e : ∀ z : Cover n, Complex.exp (Lq (1, z)) = qWinder (PairSpace.map h (Cover.proj z)) ∧
      Complex.exp (Lt (1, z)) = tWinder (PairSpace.map h (Cover.proj z)) := fun z => by
    obtain ⟨p, hp⟩ := mk_surjective (Cover.proj z)
    obtain ⟨e1, e2⟩ := hexp 1 z p hp.symm
    rw [← hp]
    refine ⟨e1.trans ?_, e2.trans ?_⟩
    · show (∏ j, (alexander h (1, p.1.1) - alexander h (1, puncturePoint n j)) *
        (alexander h (1, p.1.2) - alexander h (1, puncturePoint n j))) =
        ∏ j, ((h.1 p.1.1 : ℂ) - puncture n j) * ((h.1 p.1.2 : ℂ) - puncture n j)
      rw [alexander_one, alexander_one]
      simp only [alexander_one, ← puncturePoint_permFun h]
      exact Equiv.prod_comp (permHom n h)
        fun j => ((h.1 p.1.1 : ℂ) - puncture n j) * ((h.1 p.1.2 : ℂ) - puncture n j)
    · show (alexander h (1, p.1.1) - alexander h (1, p.1.2)) ^ 2 = _
      rw [alexander_one, alexander_one]
      rfl
  obtain ⟨g, hg⟩ := exists_cover_map ((PairSpace.map h).comp Cover.proj)
    ⟨fun z => Lq (1, z), by fun_prop⟩ ⟨fun z => Lt (1, z), by fun_prop⟩
    (fun z => (e z).1) fun z => (e z).2
  refine ⟨g, fun z => (hg z).1, Cover.ext ?_ ?_ ?_, fun d z => Cover.ext ?_ ?_ ?_⟩
  · rw [(hg _).1]
    exact PairSpace.map_base h
  · rw [(hg _).2.1]
    exact hq
  · rw [(hg _).2.2]
    exact ht
  · rw [(hg _).1, Cover.proj_deck, (hg _).1]
    rfl
  · rw [(hg _).2.1, Cover.deck_val, (hg z).2.1]
    exact (hdeck 1 d z).1
  · rw [(hg _).2.2, Cover.deck_val, (hg z).2.2]
    exact (hdeck 1 d z).2

/-- A lift, fixing the base point, of a homeomorphism isotopic to the identity relative to
punctures and boundary is homotopic to the identity. -/
theorem homotopic_id_of_mem_isotopicToId {h : homeoGroup n} (hh : h ∈ isotopicToId n)
    {g : C(Cover n, Cover n)} (hg : ∀ z, Cover.proj (g z) = PairSpace.map h (Cover.proj z))
    (hg0 : g (Cover.base n) = Cover.base n) :
    (ContinuousMap.id (Cover n)).Homotopic g := by
  obtain ⟨F, hF, hF0, hF1, hFf⟩ := hh
  have finj : ∀ s, Function.Injective fun x => (F (s, x)).2 := fun s x y e => by
    have : F (s, x) = F (s, y) := Prod.ext ((hF _).trans (hF (s, y)).symm) e
    exact (Prod.ext_iff.1 (F.injective this)).2
  have fP : ∀ s j, (F (s, puncturePoint n j)).2 = puncturePoint n j := fun s j =>
    (Prod.ext_iff.1 (hFf s _ (Or.inr ⟨j, rfl⟩))).2
  have fB : ∀ (s : I) (x : ClosedDisc), ‖(x : ℂ)‖ = 1 → (F (s, x)).2 = x := fun s x hx =>
    (Prod.ext_iff.1 (hFf s x (Or.inl hx))).2
  have favoid : ∀ s x, x ∉ Set.range (puncturePoint n) →
      (F (s, x)).2 ∉ Set.range (puncturePoint n) := by
    rintro s x hx ⟨j, hj⟩
    exact hx ⟨j, finj s ((fP s j).trans hj)⟩
  let Φ : C(I × ClosedDisc, ℂ) := ⟨fun p => ((F p).2 : ℂ), by fun_prop⟩
  obtain ⟨Lq, Lt, hexp, h0, -, hq, ht⟩ := exists_winder_logs (n := n) Φ
    (fun s => Subtype.val_injective.comp (finj s))
    (fun x => by show ((F (0, x)).2 : ℂ) = x; rw [hF0])
    (fun s x hx => congrArg Subtype.val (fB s x hx))
    (fun s j => by
      show ‖((F (s, puncturePoint n j)).2 : ℂ)‖ < 1
      rw [fP]
      exact norm_puncture_lt_one j)
    1 fun j => congrArg Subtype.val (fP 1 j)
  let mv : I × OrderedPair n → OrderedPair n := fun sp =>
    ⟨((F (sp.1, sp.2.1.1)).2, (F (sp.1, sp.2.1.2)).2), (finj sp.1).ne sp.2.2.1,
      favoid _ _ sp.2.2.2.1, favoid _ _ sp.2.2.2.2⟩
  let pairs : C(I × PairSpace n, PairSpace n) :=
    ⟨fun sc => Quotient.liftOn sc.2 (fun p => PairSpace.mk (mv (sc.1, p))) fun p q e => by
        rcases e with rfl | rfl
        exacts [rfl, (PairSpace.mk_swap _).symm],
      ((IsOpenQuotientMap.id.prodMap isOpenQuotientMap_mk).continuous_comp_iff).1
        (continuous_mk.comp (show Continuous mv by fun_prop))⟩
  have e : ∀ sz : I × Cover n,
      Complex.exp (Lq sz) = qWinder (pairs (sz.1, Cover.proj sz.2)) ∧
      Complex.exp (Lt sz) = tWinder (pairs (sz.1, Cover.proj sz.2)) := fun sz => by
    obtain ⟨p, hp⟩ := mk_surjective (Cover.proj sz.2)
    obtain ⟨e1, e2⟩ := hexp sz.1 sz.2 p hp.symm
    rw [← hp]
    refine ⟨e1.trans ?_, e2⟩
    show (∏ j, (((F (sz.1, p.1.1)).2 : ℂ) - (F (sz.1, puncturePoint n j)).2) *
        (((F (sz.1, p.1.2)).2 : ℂ) - (F (sz.1, puncturePoint n j)).2)) =
      ∏ j, (((F (sz.1, p.1.1)).2 : ℂ) - puncture n j) *
        (((F (sz.1, p.1.2)).2 : ℂ) - puncture n j)
    simp only [fP]
    rfl
  obtain ⟨K, hK⟩ := exists_cover_map (pairs.comp ((ContinuousMap.id I).prodMap Cover.proj))
    Lq Lt (fun x => (e x).1) fun x => (e x).2
  have K1 : ∀ z, Cover.proj (K (1, z)) = Cover.proj (g z) := fun z => by
    rw [(hK _).1, hg]
    obtain ⟨p, hp⟩ := mk_surjective (Cover.proj z)
    show pairs (1, Cover.proj z) = _
    rw [← hp]
    show PairSpace.mk (mv (1, p)) = PairSpace.map h (PairSpace.mk p)
    simp only [mv, hF1]
    rfl
  have K1g : K.comp ⟨fun z => (1, z), by fun_prop⟩ = g := by
    refine Cover.eq_of_proj_eq (z₀ := Cover.base n) K1 ?_
    show K (1, Cover.base n) = g (Cover.base n)
    rw [hg0]
    exact Cover.ext ((K1 _).trans (congrArg Cover.proj hg0))
      ((hK _).2.1.trans hq) ((hK _).2.2.trans ht)
  refine ⟨⟨K, fun z => ?_, fun z => DFunLike.congr_fun K1g z⟩⟩
  refine Cover.ext ?_ ((hK _).2.1.trans (h0 z).1) ((hK _).2.2.trans (h0 z).2)
  show Cover.proj (K (0, z)) = Cover.proj z
  rw [(hK _).1]
  obtain ⟨p, hp⟩ := mk_surjective (Cover.proj z)
  show pairs (0, Cover.proj z) = Cover.proj z
  rw [← hp]
  show PairSpace.mk (mv (0, p)) = PairSpace.mk p
  simp only [mv, hF0]

end Canon.LawrenceKrammer
