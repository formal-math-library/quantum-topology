import Canon.Other.Proofs.FiniteType.Kontsevich.MorseKnot
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue

/-!
# A Morse knot has an even number of critical points

Along a periodic function with only simple zeros of the derivative the second derivative changes
its sign from each zero to the next.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function

namespace Canon.Kontsevich

/-- Two neighbouring zeros cannot both be crossed upwards. -/
lemma not_both_pos {g : ℝ → ℝ} (hg : Continuous g) {a b p q : ℝ} (hab : a < b) (ha : g a = 0)
    (hb : g b = 0) (hz : ∀ y ∈ Ioo a b, g y ≠ 0) (hp : HasDerivAt g p a) (hq : HasDerivAt g q b)
    (hp0 : 0 < p) : ¬0 < q := fun hq0 => by
  have h : ∀ {c r : ℝ}, g c = 0 → HasDerivAt g r c → 0 < r →
      ∀ᶠ y in 𝓝[≠] c, 0 < (y - c)⁻¹ * g y := fun {c r} hc hd hr => by
    filter_upwards [(hasDerivAt_iff_tendsto_slope.1 hd).eventually
        (eventually_gt_nhds hr)] with y hy
    simpa [slope_def_field, hc, div_eq_inv_mul] using hy
  obtain ⟨y, hy, hy'⟩ := (((h ha hp hp0).filter_mono
    (nhdsWithin_mono a (show Ioi a ⊆ {a}ᶜ from fun y hy => ne_of_gt (mem_Ioi.1 hy)))).and
        (Ioo_mem_nhdsGT hab)).exists
  obtain ⟨z, hzs, hz'⟩ := (((h hb hq hq0).filter_mono
    (nhdsWithin_mono b (show Iio b ⊆ {b}ᶜ from fun y hy => ne_of_lt (mem_Iio.1 hy)))).and
        (Ioo_mem_nhdsLT hy'.2)).exists
  have gy : 0 < g y :=
    (mul_pos_iff_of_pos_left (inv_pos.2 (sub_pos.2 hy'.1))).1 hy
  have gz : g z < 0 := by
    have : (z - b)⁻¹ < 0 := inv_lt_zero.2 (sub_neg.2 hz'.2)
    nlinarith
  obtain ⟨w, hw, hw0⟩ := intermediate_value_Ioo' hz'.1.le hg.continuousOn ⟨gz, gy⟩
  exact hz w ⟨hy'.1.trans hw.1, hw.2.trans hz'.2⟩ hw0

/-- The derivative of a periodic smooth function with simple zeros has evenly many in a period. -/
lemma even_ncard_zeros {g : ℝ → ℝ} (hg : Differentiable ℝ g) (hper : Periodic g 1)
    (hsimple : ∀ s, g s = 0 → deriv g s ≠ 0) (hfin : {s ∈ Ico (0 : ℝ) 1 | g s = 0}.Finite) :
    Even {s ∈ Ico (0 : ℝ) 1 | g s = 0}.ncard := by
  rw [ncard_eq_toFinset_card _ hfin]
  set S := hfin.toFinset
  rcases Nat.eq_zero_or_pos S.card with h0 | hn
  · simp [h0]
  set n := S.card
  let e : Fin n ≃o S := S.orderIsoOfFin rfl
  have hmem : ∀ i : Fin n, (e i : ℝ) ∈ Ico (0 : ℝ) 1 ∧ g (e i) = 0 := fun i =>
    hfin.mem_toFinset.1 (e i).2
  let x : ℕ → ℝ := fun k => (e ⟨k % n, Nat.mod_lt _ hn⟩ : ℝ) + (k / n : ℕ)
  have hx : ∀ k, x k = (e ⟨k % n, Nat.mod_lt _ hn⟩ : ℝ) + (k / n : ℕ) := fun _ => rfl
  have hz : ∀ k, g (x k) = 0 := fun k => by
    have := hper.nat_mul (k / n) (e ⟨k % n, Nat.mod_lt _ hn⟩ : ℝ)
    rw [mul_one] at this
    rw [hx, this, (hmem _).2]
  have hmono : StrictMono x := strictMono_nat_of_lt_succ fun k => by
    rw [hx, hx]
    have hk := Nat.mod_lt k hn
    have hdiv := Nat.div_add_mod k n
    by_cases hc : k % n + 1 < n
    · obtain ⟨hd, hm⟩ := (Nat.div_mod_unique hn).2
        (⟨by omega, hc⟩ : (k % n + 1) + n * (k / n) = k + 1 ∧ _)
      have : e ⟨k % n, hk⟩ < e ⟨(k + 1) % n, Nat.mod_lt _ hn⟩ :=
        e.strictMono (Fin.mk_lt_mk.2 (by omega))
      rw [hd]
      exact add_lt_add_left (Subtype.coe_lt_coe.2 this) _
    · obtain ⟨hd, hm⟩ := (Nat.div_mod_unique hn).2
        (⟨by rw [Nat.mul_add, Nat.mul_one]; omega, hn⟩ : 0 + n * (k / n + 1) = k + 1 ∧ _)
      rw [hd, Nat.cast_add, Nat.cast_one]
      linarith [(hmem ⟨k % n, hk⟩).1.2, (hmem ⟨(k + 1) % n, Nat.mod_lt _ hn⟩).1.1]
  have hnext : ∀ k, ∀ y ∈ Ioo (x k) (x (k + 1)), g y ≠ 0 := fun k y hy h => by
    have h0 : 0 ≤ x k := add_nonneg (hmem _).1.1 (Nat.cast_nonneg _)
    have hz0 : (0 : ℤ) ≤ ⌊y⌋ := Int.floor_nonneg.2 (h0.trans hy.1.le)
    obtain ⟨z, hzy⟩ := Int.eq_ofNat_of_zero_le hz0
    have hs : y - z ∈ S := hfin.mem_toFinset.2 ⟨⟨by
        have := Int.floor_le y; rw [hzy] at this; push_cast at this; linarith,
      by have := Int.lt_floor_add_one y; rw [hzy] at this; push_cast at this; linarith⟩, by
        have := hper.nat_mul z (y - z)
        rw [mul_one, sub_add_cancel] at this
        rw [← this, h]⟩
    obtain ⟨i, hi⟩ := e.surjective ⟨y - z, hs⟩
    obtain ⟨hd, hm⟩ := (Nat.div_mod_unique hn).2
      (⟨rfl, i.2⟩ : (i : ℕ) + n * z = (i : ℕ) + n * z ∧ _)
    have hy' : y = x (i + n * z) := by
      rw [hx, hd, show (⟨((i : ℕ) + n * z) % n, Nat.mod_lt _ hn⟩ : Fin n) = i from Fin.ext hm, hi]
      simp
    rw [hy'] at hy
    have := hmono.lt_iff_lt.1 hy.1
    have := hmono.lt_iff_lt.1 hy.2
    omega
  have hd : ∀ k, HasDerivAt g (deriv g (x k)) (x k) := fun k => (hg _).hasDerivAt
  have halt : ∀ k, (0 < deriv g (x (k + 1)) ↔ ¬0 < deriv g (x k)) := fun k => by
    refine ⟨fun h1 h0 => not_both_pos hg.continuous (hmono (Nat.lt_succ_self k)) (hz k) (hz _)
      (hnext k) (hd k) (hd _) h0 h1, fun h0 => ?_⟩
    have h0' : 0 < -deriv g (x k) :=
      neg_pos.2 (lt_of_le_of_ne (not_lt.1 h0) (hsimple _ (hz k)))
    have := not_both_pos hg.continuous.neg (hmono (Nat.lt_succ_self k))
      (show -g (x k) = 0 by rw [hz, neg_zero]) (show -g (x (k + 1)) = 0 by rw [hz, neg_zero])
      (fun y hy => neg_ne_zero.2 (hnext k y hy)) (hd k).neg (hd _).neg h0'
    exact lt_of_le_of_ne (by linarith [not_lt.1 this]) (Ne.symm (hsimple _ (hz _)))
  have hpar : ∀ k, (0 < deriv g (x k) ↔ (Even k ↔ 0 < deriv g (x 0))) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [halt, ih, Nat.even_add_one]; tauto
  have hper' : deriv g (x n) = deriv g (x 0) := by
    have hn' : x n = x 0 + 1 := by simp [x, Nat.div_self hn]
    rw [hn']
    conv_rhs => rw [show g = fun y => g (y + 1) from funext fun y => (hper y).symm]
    exact (deriv_comp_add_const g 1 (x 0)).symm
  have h := hpar n
  rw [hper'] at h
  tauto

/-- The height on a Morse knot has an even number of critical points. -/
theorem even_numCriticalPoints (K : Knot) (hK : K.1.IsMorse) : Even K.numCriticalPoints := by
  have hf : ContDiff ℝ ∞ (height ∘ K.curve) := K.1.contDiff_height _
  have hp : Periodic (height ∘ K.curve) 1 := K.1.periodic_height _
  refine even_ncard_zeros ((contDiff_infty_iff_deriv.1 hf).2.differentiable (by simp)) (fun s => ?_)
    (hK _) (hK.finite_criticalPoints _)
  conv_rhs => rw [show height ∘ K.curve = fun y => (height ∘ K.curve) (y + 1) from
    funext fun y => (hp y).symm]
  exact (deriv_comp_add_const (height ∘ K.curve) 1 s).symm

end Canon.Kontsevich
