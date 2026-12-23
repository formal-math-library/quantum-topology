/-
Stability of centred state sums from an explicit place on.
-/
import Canon.Lemmas.StandardForms.JonesTail.CircleThreshold
import Canon.Lemmas.StandardForms.JonesTail.Threshold

/-!
# Stability of centred state sums, explicitly

A centred state sum on at most `m` ends, whose successor has order at most `K` and whose linear
form is at least `-Λ` times the largest value of a state, is stable of order `k` from
`centredThreshold m K Λ k` on.

## Main results

* `StandardForms.JonesTail.stableFrom_centredSum`.
-/

open Finset ColoredJones.Tail ColoredJones.Tail.Centred

open scoped LaurentSeries

namespace StandardForms.JonesTail

/-- The amount by which the weight may fall short of `M` times the load. -/
def weightDefect (K lam M : ℕ) : ℕ := K ^ 2 * (lam + 4 * M) ^ 2 + 2 * M ^ 2

/-- The bound on the values near a big circle of order `k`. -/
def circleRadius (K k : ℕ) : ℕ := (K + 1) * (k + 1)

/-- The place from which a centred state sum is stable of order `k`. -/
def centredThreshold (m K lam k : ℕ) : ℕ :=
  weightDefect K lam (k + 2) +
    m * (2 * m * circleRadius K k ^ 2 + m * circleRadius K k + 1) +
    (k + 1) * (k + 2 + 2 * circleRadius K k + 1 + 1) + k + 1

variable {V : Type*} [Fintype V] {succ : Equiv.Perm (V × Fin 2)}
  {L : (V × Fin 2 → ℕ) →+ ℤ} {ω : (V × Fin 2 → ℕ) → ℤ}
  {sgn : (V × Fin 2 → ℕ) → LaurentSeries ℤ}

/-- **Growth of the weight, explicitly.** If every circle has least value below `M` or cost at
least `M`, the weight is at least `M` times the load of any crossing, less `weightDefect`. -/
theorem mul_load_le_weight (hA : IsAdequate succ)
    (hω : ∀ u, IsState succ u → 4 * ω u = 2 * (pairing succ u : ℤ) + L u)
    (hL : ∀ p : Cyc succ, L (circleState p) = 4) {K lam : ℕ} (hK : orderOf succ ≤ K)
    (hlam : ∀ u, IsState succ u → ∀ A : ℕ, (∀ e, u e ≤ A) → -((lam * A : ℕ) : ℤ) ≤ L u)
    (M : ℕ) {z : V × Fin 2 → ℕ} (hz : IsState succ z)
    (hcond : ∀ p : Cyc succ, cycMin z p < M ∨ M ≤ cost z p) (v : V) :
    (M : ℤ) * load z v - weightDefect K lam M ≤ ω z := by
  classical
  set r : V × Fin 2 → ℕ := fun e => z e - cycMin z (cyc succ e)
  set m : Cyc succ → ℕ := cycMin z
  have hzr : z = addCycles succ r m := by
    funext e
    simp only [addCycles, r, m]
    have := cycMin_le (succ := succ) z e
    omega
  have hr : IsState succ r := isState_sub_cycMin hz
  have hr0 : ∀ p : Cyc succ, cycMin r p = 0 := by
    intro p
    have := cycMin_addCycles r m p
    rw [← hzr] at this
    simp only [m] at this
    omega
  have : Nonempty (V × Fin 2) := ⟨(v, 0)⟩
  obtain ⟨e₀, he₀⟩ := Finite.exists_max r
  set A := r e₀
  have hB : A ^ 2 ≤ K ^ 2 * pairing succ r :=
    (sq_le_pairing hr hr0 e₀).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hK 2))
  have hLr := hlam r hr A he₀
  set p := cyc succ (v, 0)
  set q := cyc succ (v, 1)
  have hload : load z v = r (v, 0) + r (v, 1) + m p + m q := by
    rw [hzr, load, addCycles, addCycles]
    ring
  set S := ∑ e, m (cyc succ e) * m (cyc succ (other e))
  set T := 2 * ∑ a, m a * cost r a + S
  have hT : 2 * M * (m p + m q) ≤ T + 4 * M ^ 2 := by
    have key : ∀ (i : Fin 2), M ≤ m (cyc succ (v, i)) →
        2 * (m (cyc succ (v, i)) * cost z (cyc succ (v, i))) ≤ T := by
      intro i _
      set a := cyc succ (v, i)
      have h1 : m a * cost r a ≤ ∑ b, m b * cost r b :=
        Finset.single_le_sum (f := fun b => m b * cost r b) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ a)
      have h2 : cost z a = cost r a + ∑ e ∈ ends a, m (cyc succ (other e)) := by
        conv_lhs => rw [hzr]
        exact cost_addCycles r m a
      have h3 : 2 * (m a * ∑ e ∈ ends a, m (cyc succ (other e))) ≤ S := by
        have ha : m a * ∑ e ∈ ends a, m (cyc succ (other e)) =
            ∑ e ∈ ends a, m (cyc succ e) * m (cyc succ (other e)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun e he => by rw [mem_ends.1 he]
        have hb : ∑ e ∈ ends a, m (cyc succ e) * m (cyc succ (other e)) =
            ∑ e ∈ (ends a).image other, m (cyc succ e) * m (cyc succ (other e)) := by
          rw [Finset.sum_image fun x _ y _ h => by simpa [other_other] using congrArg other h]
          exact Finset.sum_congr rfl fun e _ => by rw [other_other, mul_comm]
        have hd : Disjoint (ends a) ((ends a).image other) := by
          rw [Finset.disjoint_left]
          intro e he he'
          obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he'
          exact hA.cyc_other_ne f ((mem_ends.1 he).trans (mem_ends.1 hf).symm)
        rw [ha, two_mul]
        conv_lhs => arg 2; rw [hb]
        rw [← Finset.sum_union hd]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      rw [h2, mul_add]
      omega
    have hpq : 2 * (m p * m q) ≤ T := by
      have h := Finset.sum_le_sum_of_subset (f := fun e => m (cyc succ e) * m (cyc succ (other e)))
        (Finset.subset_univ ({(v, 0), (v, 1)} : Finset (V × Fin 2)))
      rw [Finset.sum_pair (by simp), show other (v, (0 : Fin 2)) = (v, 1) from rfl,
        show other (v, (1 : Fin 2)) = (v, 0) from rfl, mul_comm (m (cyc succ (v, 1)))] at h
      change m p * m q + m p * m q ≤ S at h
      simp only [T]
      omega
    rcases le_or_gt M (m p) with hp | hp <;> rcases le_or_gt M (m q) with hq | hq
    · obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hp
      obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hq
      rw [ha, hb] at hpq ⊢
      nlinarith
    · have hc : M ≤ cost z p := (hcond p).resolve_left (not_lt.2 hp)
      nlinarith [key 0 hp, Nat.mul_le_mul_left (m p) hc]
    · have hc : M ≤ cost z q := (hcond q).resolve_left (not_lt.2 hq)
      nlinarith [key 1 hq, Nat.mul_le_mul_left (m q) hc]
    · nlinarith
  have hω2 : 4 * ω z = 2 * (pairing succ r : ℤ) + L r + 2 * (T : ℤ) := by
    rw [hω z hz, hzr, map_addCycles L hL]
    have h3 : ((pairing succ (addCycles succ r m) : ℤ)) + 2 * ∑ a, (m a : ℤ) =
        pairing succ r + 2 * ∑ a, (m a : ℤ) * cost r a + (S : ℤ) := by
      exact_mod_cast pairing_addCycles hr m
    simp only [T]
    push_cast
    linarith
  have hTz : 2 * (M : ℤ) * ((m p : ℤ) + m q) ≤ T + 4 * (M : ℤ) ^ 2 := by exact_mod_cast hT
  have hBz : (A : ℤ) ^ 2 ≤ (K : ℤ) ^ 2 * pairing succ r := by exact_mod_cast hB
  have hload' : (load z v : ℤ) ≤ 2 * A + m p + m q := by
    rw [hload]; have := he₀ (v, 0); have := he₀ (v, 1); push_cast; omega
  have hK1 : (1 : ℤ) ≤ K := by
    have := orderOf_pos succ
    omega
  set b : ℤ := (lam : ℤ) + 4 * M
  have hJ : -((K : ℤ) ^ 2 * b ^ 2) ≤ (pairing succ r : ℤ) - b * A := by
    by_contra hlt
    have h6 := mul_lt_mul_of_pos_left (not_le.1 hlt)
      (show (0 : ℤ) < (K : ℤ) ^ 2 by positivity)
    have h7 : (0 : ℤ) ≤ (K : ℤ) ^ 2 * b * A :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (Int.natCast_nonneg A)
    nlinarith [sq_nonneg ((A : ℤ) - (K : ℤ) ^ 2 * b)]
  have hLr' : -((lam : ℤ) * A) ≤ L r := by exact_mod_cast hLr
  have h5 := mul_le_mul_of_nonneg_left hload' (show (0 : ℤ) ≤ 2 * M by positivity)
  simp only [weightDefect]
  push_cast
  nlinarith [mul_nonneg (sq_nonneg (K : ℤ)) (sq_nonneg b)]

open Classical in
/-- The sum over the multiplicities of a big circle has an expansion of an explicit type. -/
theorem hasExpansion_multRange (k R : ℕ) {m : ℕ} (hm : Fintype.card (V × Fin 2) ≤ m)
    (Pi : Finset (Cyc succ)) {p : Cyc succ} (hp : p ∈ Pi) (z : V × Fin 2 → ℕ)
    (hz : ∀ e ∈ ends p, z e ≤ R ∧ z (other e) ≤ R) :
    HasExpansion k ((k + 2 + 2 * R + 1 : ℕ) : ℤ) ((2 * m * R ^ 2 + m * R + 1 : ℕ) : ℤ) fun n =>
      ∑ l ∈ multRange k Pi z n p, qPow ((l : ℤ) * cost z p) *
        ∏ e ∈ ends p, endFactor Pi z n l e := by
  refine (hasExpansion_circle (ends p) z (fun e => z (other e)) k (k + 2)
    ((Finset.card_le_univ _).trans hm) hz).congr fun n _ => ?_
  rw [multRange, if_pos hp]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine congrArg₂ (· * ·) (by rw [cost]) (Finset.prod_congr rfl fun e he => ?_)
  have hR : IsRep Pi e := Or.inl ((mem_ends.1 he).symm ▸ hp)
  simp only [endFactor, if_pos hR]

open Classical in
/-- **A centred state sum is stable from an explicit place on.** -/
theorem stableFrom_centredSum (hA : IsAdequate succ)
    (hω : ∀ u, IsState succ u → 4 * ω u = 2 * (pairing succ u : ℤ) + L u)
    (hL : ∀ p : Cyc succ, L (circleState p) = 4) (hsgn : ∀ z m, sgn (addCycles succ z m) = sgn z)
    (hs0 : ∀ u, VanishBelow 0 (sgn u)) {m K lam : ℕ} (hm : Fintype.card (V × Fin 2) ≤ m)
    (hK : orderOf succ ≤ K)
    (hlam : ∀ u, IsState succ u → ∀ A : ℕ, (∀ e, u e ≤ A) → -((lam * A : ℕ) : ℤ) ≤ L u) (k : ℕ) :
    StableFrom k (centredThreshold m K lam k) fun n =>
      ∑ u ∈ box succ n, sgn u * qPow (ω u) * weightSeries n u := by
  refine StableFrom.congr (f := fun n => ∑ Pi ∈ (Finset.univ : Finset (Finset (Cyc succ))),
    ∑ u ∈ (box succ n).filter (fun u => big succ k u = Pi), sgn u * qPow (ω u) * weightSeries n u)
    (stableFrom_sum _ fun Pi _ => ?_) fun n _ => (Finset.sum_fiberwise _ (big succ k) _).symm
  by_cases hPi : IsDisjointSet Pi
  swap
  · refine (stableFrom_zero k _).congr fun n _ => Finset.sum_eq_zero fun u hu => ?_
    exact absurd ((Finset.mem_filter.1 hu).2 ▸ isDisjointSet_big k u) hPi
  refine StableFrom.congr ?_ fun n _ => sum_big_eq hω hL hsgn k hPi n
  set R := circleRadius K k with hRdef
  set T₀ : ℕ := k + 2 + 2 * R + 1 with hT₀
  set C₀ : ℕ := 2 * m * R ^ 2 + m * R + 1 with hC₀
  set B₁ : ℕ := weightDefect K lam (k + 2) with hB₁
  set Z := {z : V × Fin 2 → ℕ // Centred.IsReduced k Pi z}
  set sz : (V × Fin 2 → ℕ) → ℕ := fun z => Finset.univ.sup (load z)
  have hgrow : ∀ z : Z, ((k : ℤ) + 2) * sz z.1 - B₁ ≤ ω z.1 := by
    rintro ⟨z, hzs, hzP, hzN⟩
    rcases isEmpty_or_nonempty V with hV | hV
    · have : z = fun _ => 0 := funext fun e => hV.elim e.1
      subst this
      have h0 := hω _ hzs
      rw [show (fun _ => 0 : V × Fin 2 → ℕ) = 0 from rfl, map_zero] at h0
      simp only [pairing, _root_.Pi.zero_apply, mul_zero, Finset.sum_const_zero,
        Nat.cast_zero] at h0
      simp only [sz, Finset.univ_eq_empty, Finset.sup_empty, Nat.bot_eq_zero, Nat.cast_zero,
        mul_zero]
      show 0 - (B₁ : ℤ) ≤ ω (0 : V × Fin 2 → ℕ)
      omega
    · obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (load z)
      have h := mul_load_le_weight hA hω hL hK hlam (k + 2) hzs (fun p => by
        by_cases hp : p ∈ Pi
        · exact Or.inl (by rw [(hzP p hp).1]; omega)
        · exact hzN p hp) v
      simp only [sz]
      rw [hv]
      push_cast at h
      exact h
  have hcard : Fintype.card (Cyc succ) ≤ m :=
    (Fintype.card_le_of_surjective (cyc succ) Quotient.mk_surjective).trans hm
  set Cn : ℕ := Fintype.card (Cyc succ) * C₀
  have hCn : Cn ≤ m * C₀ := Nat.mul_le_mul_right _ hcard
  have hsub : StableFrom k (B₁ + m * C₀ + (k + 1) * (T₀ + 1) + k + 1) fun n =>
      ∑ z ∈ ((box succ n).subtype (Centred.IsReduced k Pi)), reducedTerm k Pi sgn ω z.1 n := by
    refine stableFrom_family (fun z : Z => (sz z.1 : ℤ) + T₀ + 1) (fun z => ω z.1 - Cn)
      (fun z => reducedTerm k Pi sgn ω z.1) (B₁ + m * C₀ + (k + 1) * (T₀ + 1)) ?_
      (fun z => by positivity) (fun z => ?_) (fun N => ?_) _ (fun n z hz => ?_)
      (fun n z _ _ => (vanishBelow_reducedTerm hs0 k Pi z.1 n).mono (by omega))
    · rintro ⟨z, hzs, hzP, hzN⟩
      simp only [neg_sub]
      have h1 : HasExpansion k ((sz z : ℤ) + T₀ + 1) (-ω z) fun _ => sgn z * qPow (ω z) :=
        hasExpansion_const (by simpa using (hs0 z).mul (vanishBelow_qPow (le_refl (ω z))))
      have h2 := hasExpansion_prod (k := k) (t := (sz z : ℤ) + T₀ + 1)
        (Finset.univ : Finset (Cyc succ))
        (c := fun _ => (C₀ : ℤ)) (F := fun p n => ∑ l ∈ multRange k Pi z n p,
          qPow ((l : ℤ) * cost z p) * ∏ e ∈ ends p, endFactor Pi z n l e) fun p _ => ?_
      · refine (h1.mul h2).mono le_rfl le_rfl (le_of_eq ?_) |>.congr fun n _ => rfl
        simp [Cn]
        ring
      by_cases hp : p ∈ Pi
      · refine (hasExpansion_multRange k R hm Pi hp z fun e he => ?_).mono le_rfl (by omega) le_rfl
        obtain ⟨h0, hc⟩ := hzP p hp
        have h3 : z (other e) ≤ cost z p :=
          (Finset.single_le_sum (f := fun f => z (other f)) (fun _ _ => Nat.zero_le _) he).trans
            (Nat.le_succ _)
        have h4 : z e ≤ orderOf succ * cost z p := by
          have := le_of_cycMin_eq_zero (e := e) hzs (by rw [mem_ends.1 he]; exact h0)
          rwa [mem_ends.1 he] at this
        have h5 : orderOf succ * cost z p ≤ K * (k + 1) := Nat.mul_le_mul hK hc
        simp only [hRdef, circleRadius]
        constructor <;> nlinarith
      · have h5 := hasExpansion_prod (k := k) (t := (sz z : ℤ) + T₀ + 1) (ends p)
          (c := fun _ => (0 : ℤ)) (F := fun e n => endFactor Pi z n 0 e) fun e _ =>
            hasExpansion_endFactor k Pi z e (by
              have := Finset.le_sup (f := load z) (Finset.mem_univ e.1)
              simp only [sz]
              omega)
        refine (h5.mono le_rfl le_rfl (by simp)).congr fun n _ => ?_
        simp [multRange, hp, qPow_zero]
    · have := hgrow z
      have : (0 : ℤ) ≤ sz z.1 := Int.natCast_nonneg _
      have : (Cn : ℤ) ≤ (m : ℤ) * C₀ := by exact_mod_cast hCn
      push_cast
      linarith
    · refine Set.Finite.subset
        (((box succ (N + B₁ + Cn + k * (T₀ + 1)).toNat).finite_toSet).preimage
        (Set.injOn_of_injective Subtype.val_injective)) fun z hz => ?_
      refine Finset.mem_coe.2 (mem_box.2 ⟨z.2.1, fun v => ?_⟩)
      have h1 := hgrow z
      have h2 := Finset.le_sup (f := load z.1) (Finset.mem_univ v)
      replace hz : ω z.1 - (Cn : ℤ) - k * ((sz z.1 : ℤ) + T₀ + 1) < N := hz
      simp only [sz] at h1 hz
      have h3 : ((Finset.univ.sup (load z.1) : ℕ) : ℤ) < N + B₁ + Cn + k * (T₀ + 1) := by
        nlinarith [Int.natCast_nonneg (Finset.univ.sup (load z.1))]
      omega
    · refine Finset.mem_subtype.2 (mem_box.2 ⟨z.2.1, fun v => ?_⟩)
      have h2 := Finset.le_sup (f := load z.1) (Finset.mem_univ v)
      simp only [sz] at hz
      omega
  exact (hsub.mono le_rfl).congr fun n _ =>
    (Finset.sum_subtype_eq_sum_filter fun z => reducedTerm k Pi sgn ω z n).symm

end StandardForms.JonesTail
