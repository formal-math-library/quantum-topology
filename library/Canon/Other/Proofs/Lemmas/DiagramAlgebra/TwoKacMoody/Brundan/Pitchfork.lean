import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Brundan.Adjunction
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Brundan.Braid

/-!
# Pitchforks of the second cup and cap

Dotted curls of one colour, and the moves of a strand over the second cup and the second cap of its
own colour.

## Main statements

* `Canon.TwoKacMoody.Brundan.cupL_mul_cross_mul_sigma`: a strand over the second cup.
* `Canon.TwoKacMoody.Brundan.sigma_mul_cross_mul_capL`: a strand under the second cap.
-/

noncomputable section

namespace Canon

namespace TwoKacMoody.Brundan

open SignedIndex TwoPresentation CategorifiedQuantumGroup
open GradedTwoQuiver hiding degree source target

open TwoKacMoody (Generator)

variable {I X k : Type*} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [CommRing k]
  {D : CartanDatum I} {R : RootDatum D X} {P : KLRParameters D k}
  (C : BubbleParameters R P) {lam : X}

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
lemma height_cons_pos_self (i : I) (v : SignedSequence I) :
    height R lam i (pos i :: v) = height R lam i v + 2 := by
  rw [height_cons_pos, D.a_self]

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
lemma cc_cons_pos_self (i : I) (v : SignedSequence I) :
    cc C lam i (pos i :: v) = cc C lam i v := by
  show C.c (lam + R.seqWeight (pos i :: v)) i = _
  rw [show lam + R.seqWeight (pos i :: v) = lam + R.seqWeight v + R.root i by
    simp [RootDatum.seqWeight]; abel, C.c_add_root_self]

/-- Two crossings of one colour in a row vanish. -/
lemma tau_mul_tau_self (u : SignedSequence I) (i : I) (v : SignedSequence I) :
    tauA R P lam u i i v * tauA R P lam u i i v = 0 := by
  rw [tau_mul_tau, P.Q_self, KLR.evalPair_zero, mul_zero]

/-- A dot on the left moves past the second cup. -/
lemma xA_mul_cupL (u : SignedSequence I) (i j : I) (v : SignedSequence I) :
    xA R P lam u i v * cupLA C lam (u ++ [pos i]) j v =
      cupLA C lam (u ++ [pos i]) j v * xA R P lam u i (pos j :: neg j :: v) := by
  have h := el_mul_loc (R := R) (P := P) (lam := lam) (g := .dot i) (u := u) (v := v) (r := v)
    (l := u ++ [pos i]) (x := []) [] rfl (by simp [Generator.target])
    (cupLDiagram_mem C j (lam + R.seqWeight v))
  simpa [cupLA, Generator.source] using h

/-- A dot on the right moves past the second cap. -/
lemma xA_mul_capL_right (u : SignedSequence I) (i j : I) (v : SignedSequence I) :
    xA R P lam (u ++ [neg j, pos j]) i v * capLA C lam u j (pos i :: v) =
      capLA C lam u j (pos i :: v) * xA R P lam u i v := by
  have h := el_mul_loc_left (R := R) (P := P) (lam := lam) (g := .dot i) (u := u) (v := v)
    (l := u ++ [neg j, pos j]) (r := pos i :: v) (x := [neg j, pos j]) [] (by simp) rfl
    (capLDiagram_mem C j (lam + R.seqWeight (pos i :: v)))
  simpa [capLA, Generator.source] using h

/-- Dots on the left of two upward strands move above the crossing. -/
lemma tau_mul_xpow_right (u : SignedSequence I) (i : I) (v : SignedSequence I) (m : ℕ) :
    tauA R P lam u i i v * xA R P lam (u ++ [pos i]) i v ^ m =
      xA R P lam u i (pos i :: v) ^ m * tauA R P lam u i i v -
        ∑ s ∈ Finset.range m, xA R P lam u i (pos i :: v) ^ s *
          (e R P lam (u ++ pos i :: pos i :: v) *
            xA R P lam (u ++ [pos i]) i v ^ (m - 1 - s)) := by
  rw [eq_sub_iff_add_eq, pow_mul_eq_mul_pow_add
    (sub_eq_iff_eq_add'.1 (nilHecke_left (R := R) (P := P) (lam := lam) u i v)) m]
  simp only [mul_assoc]

/-- Dots on the right of two upward strands move above the crossing. -/
lemma tau_mul_xpow_left (u : SignedSequence I) (i : I) (v : SignedSequence I) (m : ℕ) :
    tauA R P lam u i i v * xA R P lam u i (pos i :: v) ^ m =
      xA R P lam (u ++ [pos i]) i v ^ m * tauA R P lam u i i v +
        ∑ s ∈ Finset.range m, xA R P lam (u ++ [pos i]) i v ^ s *
          (e R P lam (u ++ pos i :: pos i :: v) * xA R P lam u i (pos i :: v) ^ (m - 1 - s)) := by
  have h : xA R P lam (u ++ [pos i]) i v * tauA R P lam u i i v =
      tauA R P lam u i i v * xA R P lam u i (pos i :: v) +
        -e R P lam (u ++ pos i :: pos i :: v) := by
    rw [← sub_eq_add_neg, ← nilHecke_right, sub_sub_cancel]
  rw [pow_mul_eq_mul_pow_add h m, add_assoc, ← Finset.sum_add_distrib,
    Finset.sum_eq_zero fun s _ => ?_, add_zero]
  rw [arrows_mul_neg, arrows_neg_mul, ← mul_assoc (xA R P lam _ i v ^ s), neg_add_cancel]

/-- The curl on the right. -/
lemma cupL_mul_tau_mul_eps {i : I} {u v : SignedSequence I} (hn : 0 ≤ height R lam i v) :
    cupLA C lam (u ++ [pos i]) i v *
        (tauA R P lam u i i (neg i :: v) * epsA R P lam (u ++ [pos i]) i v) =
      if height R lam i v = 0 then -((cc C lam i v : k) • e R P lam (u ++ pos i :: v)) else 0 := by
  rw [← sigma_mul_eps, ← mul_assoc, cupL_mul_sigma]
  split_ifs with h0
  · simp only [h0, sub_zero, Int.toNat_one, neg_zero, Int.toNat_zero, Finset.sum_range_one,
      Nat.sub_zero, fcwA_zero, pow_zero, mul_one]
    rw [arrows_neg_mul, smul_mul_assoc, smul_mul_assoc, e_mul_el (by simp [Generator.source]),
      zigzag_pos]
  · rw [show (1 - height R lam i v).toNat = 0 by omega]
    simp

/-- The dotted curl on the right, the dots below the crossing. -/
lemma cupL_mul_xpow_mul_tau_mul_eps {i : I} {u v : SignedSequence I} {s : ℕ}
    (hs : (s : ℤ) ≤ height R lam i v) :
    cupLA C lam (u ++ [pos i]) i v * (xA R P lam (u ++ [pos i]) i (neg i :: v) ^ s *
        (tauA R P lam u i i (neg i :: v) * epsA R P lam (u ++ [pos i]) i v)) =
      if (s : ℤ) = height R lam i v then -((cc C lam i v : k) • e R P lam (u ++ pos i :: v))
      else 0 := by
  have hx := eq_sub_of_add_eq (tau_mul_xpow_left (R := R) (P := P)
    (lam := lam) u i (neg i :: v) s).symm
  rw [← mul_assoc (xA R P lam _ i _ ^ s), hx, sub_mul, mul_sub, mul_assoc (tauA _ _ _ _ _ _ _)]
  have hc : ∀ t : ℕ, xA R P lam u i (pos i :: neg i :: v) ^ t *
      epsA R P lam (u ++ [pos i]) i v = epsA R P lam (u ++ [pos i]) i v * xA R P lam u i v ^ t := by
    intro t
    have h := el_swap' (R := R) (P := P) (lam := lam) (g := .dot i) (h := .counit i) (u := u)
      (v := v) (r := pos i :: neg i :: v) (l := u ++ [pos i]) [] rfl (by simp [Generator.target])
    simp only [Generator.source, Generator.target,
      List.nil_append, List.append_nil] at h
    exact ((show SemiconjBy (epsA R P lam (u ++ [pos i]) i v) (xA R P lam u i v)
      (xA R P lam u i (pos i :: neg i :: v)) from h.symm).pow_right t).eq.symm
  rw [hc s, ← mul_assoc (tauA _ _ _ _ _ _ _), ← mul_assoc, cupL_mul_tau_mul_eps C (by omega),
    Finset.sum_mul, Finset.mul_sum]
  have hsum : ∀ t ∈ Finset.range s, cupLA C lam (u ++ [pos i]) i v *
      (xA R P lam (u ++ [pos i]) i (neg i :: v) ^ t *
        (e R P lam (u ++ pos i :: pos i :: neg i :: v) *
          xA R P lam u i (pos i :: neg i :: v) ^ (s - 1 - t)) * epsA R P lam (u ++ [pos i]) i v) =
      if (t : ℤ) = height R lam i v - 1 then
        (cc C lam i v : k) • (e R P lam (u ++ pos i :: v) * xA R P lam u i v ^ (s - 1 - t))
      else 0 := by
    intro t ht
    rw [Finset.mem_range] at ht
    rw [mul_assoc, mul_assoc, hc, e_mul_el_mul (by simp [Generator.source]),
      ← mul_assoc (xA R P lam _ i _ ^ t), ← mul_assoc, ← cwA_eq, cwA_of_lt C (by omega) (by omega)]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hsum]
  by_cases h : (s : ℤ) = height R lam i v
  · rw [if_pos h]
    cases s with
    | zero => simp [show height R lam i v = 0 by omega]
    | succ s =>
      rw [if_neg (show ¬height R lam i v = 0 by omega), zero_mul, zero_sub, Finset.sum_range_succ,
        Finset.sum_eq_zero (fun t ht => if_neg (by rw [Finset.mem_range] at ht; omega)), zero_add,
        if_pos (by omega), show s + 1 - 1 - s = 0 by omega, pow_zero, mul_one]
  · rw [if_neg h, if_neg (show ¬height R lam i v = 0 by omega), zero_mul,
      Finset.sum_eq_zero fun t ht => if_neg (by rw [Finset.mem_range] at ht; omega), sub_zero]

/-- A strand moves over the second cup of its own colour. -/
theorem cupL_mul_cross_mul_sigma {i : I} {u v : SignedSequence I} (hn : 0 ≤ height R lam i v) :
    cupLA C lam (u ++ [pos i]) i v *
        (tauA R P lam u i i (neg i :: v) * sigmaA R P lam (u ++ [pos i]) i i v) =
      -cupLA C lam u i (pos i :: v) := by
  set L := cupLA C lam (u ++ [pos i]) i v *
    (tauA R P lam u i i (neg i :: v) * sigmaA R P lam (u ++ [pos i]) i i v) with hL
  have hσ : L * sigmaA R P lam u i i (pos i :: v) = 0 := by
    rw [hL, mul_assoc, mul_assoc, cross_mul_sigma_mul_sigma u i i i (fun _ => rfl), ← mul_assoc,
      cupL_mul_sigma]
    rcases hn.lt_or_eq with h | h
    · rw [show (1 - height R lam i v).toNat = 0 by omega]
      simp
    · simp only [← h, sub_zero, Int.toNat_one, neg_zero, Int.toNat_zero, Finset.sum_range_one,
        Nat.sub_zero, fcwA_zero, pow_zero, mul_one]
      rw [arrows_neg_mul, smul_mul_assoc, smul_mul_assoc, e_mul_el (by simp [Generator.source]),
        ← mul_assoc, eta_mul_sigma, mul_assoc, tau_mul_tau_self, mul_zero, smul_zero, neg_zero]
  have hε : ∀ q : ℕ, (q : ℤ) < height R lam i v + 2 →
      L * (xA R P lam u i (neg i :: pos i :: v) ^ q * epsA R P lam u i (pos i :: v)) =
        if (q : ℤ) = height R lam i v + 1 then -((cc C lam i v : k) • e R P lam (u ++ pos i :: v))
        else 0 := by
    intro q hq
    have hx : SemiconjBy (sigmaA R P lam (u ++ [pos i]) i i v)
        (xA R P lam u i (neg i :: pos i :: v)) (xA R P lam u i (pos i :: neg i :: v)) := by
      have h := el_mul_sigma (R := R) (P := P) (lam := lam) (g := .dot i) (u := u) (v := v)
        (i := i) (j := i) (r := pos i :: neg i :: v) (l := u ++ [pos i]) [] rfl
        (by simp [Generator.target]) 1
      simp only [mul_one, Generator.source,
        List.nil_append, List.append_nil] at h
      exact h.symm
    rw [hL, mul_assoc, mul_assoc, ← mul_assoc (sigmaA _ _ _ _ _ _ _), (hx.pow_right q).eq,
      mul_assoc, sigma_mul_eps, ← mul_assoc (tauA _ _ _ _ _ _ _), tau_mul_xpow_left,
      add_mul, mul_assoc, ← mul_assoc (tauA _ _ _ _ _ _ _) (tauA _ _ _ _ _ _ _),
      tau_mul_tau_self, zero_mul, mul_zero, zero_add, Finset.sum_mul, Finset.mul_sum]
    have hterm : ∀ s ∈ Finset.range q, cupLA C lam (u ++ [pos i]) i v *
        (xA R P lam (u ++ [pos i]) i (neg i :: v) ^ s *
          (e R P lam (u ++ pos i :: pos i :: neg i :: v) *
            xA R P lam u i (pos i :: neg i :: v) ^ (q - 1 - s)) *
            (tauA R P lam u i i (neg i :: v) * epsA R P lam (u ++ [pos i]) i v)) =
        xA R P lam u i v ^ (q - 1 - s) *
          if (s : ℤ) = height R lam i v then -((cc C lam i v : k) • e R P lam (u ++ pos i :: v))
          else 0 := by
      intro s hs
      rw [Finset.mem_range] at hs
      have h1 : Commute (xA R P lam (u ++ [pos i]) i (neg i :: v))
          (xA R P lam u i (pos i :: neg i :: v)) := by
        have h := el_swap_symm' (R := R) (P := P) (lam := lam) (g := .dot i) (h := .dot i) (u := u)
          (v := neg i :: v) (r := pos i :: neg i :: v) (l := u ++ [pos i]) []
          (by simp [Generator.source]) rfl
        simpa [Commute, SemiconjBy, Generator.source, Generator.target] using h
      rw [((commute_e_xA (R := R) (P := P) (lam := lam) (x := u ++ pos i :: pos i :: neg i :: v)
        (u := u) (v := pos i :: neg i :: v) rfl).pow_right _).eq,
        ← mul_assoc (xA R P lam _ i _ ^ s), (h1.pow_pow s (q - 1 - s)).eq, mul_assoc, mul_assoc,
        e_mul_el_mul (by simp [Generator.source]), ← mul_assoc,
        ((show SemiconjBy (cupLA C lam (u ++ [pos i]) i v)
          (xA R P lam u i (pos i :: neg i :: v)) (xA R P lam u i v) from
            (xA_mul_cupL C u i i v).symm).pow_right _).eq,
        mul_assoc, cupL_mul_xpow_mul_tau_mul_eps C (by omega)]
    rw [Finset.sum_congr rfl hterm]
    split_ifs with h
    · rw [show q = (height R lam i v).toNat + 1 by omega, Finset.sum_range_succ,
        Finset.sum_eq_zero (fun t ht => by
          rw [Finset.mem_range] at ht; rw [if_neg (by omega), mul_zero]), zero_add,
        if_pos (by omega)]
      simp
    · exact Finset.sum_eq_zero fun t ht => by
        rw [Finset.mem_range] at ht; rw [if_neg (by omega), mul_zero]
  have h := congrArg (L * ·) (rho_mul_inv (R := R) (P := P) (lam := lam) u i (pos i :: v))
  simp only [mul_add, ← mul_assoc L, hσ, zero_mul, zero_add, Finset.mul_sum] at h
  have hLe : L * e R P lam (u ++ pos i :: neg i :: pos i :: v) = L := by
    rw [hL, mul_assoc, mul_assoc]
    congr 2
    simp only [sigmaA, mul_assoc]
    rw [el_mul_e (by simp [Generator.target])]
  rw [hLe] at h
  rw [← h, height_cons_pos_self, show (height R lam i v + 2).toNat =
    (height R lam i v).toNat + 1 + 1 by omega, Finset.sum_range_succ,
    Finset.sum_eq_zero (fun m hm => ?_), zero_add]
  · rw [mul_assoc L, hε _ (by omega), if_pos (by omega),
    cupL_of_pos C (by rw [height_cons_pos_self]; omega),
      cc_cons_pos_self, height_cons_pos_self, arrows_neg_mul, smul_mul_assoc,
      e_mul_el (by simp [Generator.source]),
      show (height R lam i v + 2 - 1).toNat = (height R lam i v).toNat + 1 by omega]
  · rw [Finset.mem_range] at hm
    rw [mul_assoc L, hε _ (by omega), if_neg (by omega), zero_mul]

/-- A comparison moves below a dot on its right. -/
lemma sigma_mul_xA_right (u : SignedSequence I) (i j l : I) (v : SignedSequence I) :
    SemiconjBy (sigmaA R P lam u i j (pos l :: v)) (xA R P lam (u ++ [neg j, pos i]) l v)
      (xA R P lam (u ++ [pos i, neg j]) l v) := by
  simp only [SemiconjBy, sigmaA, mul_assoc]
  rw [el_swap' (g := .counit j) (h := .dot l) [] ?_ ?_]
  · simp only [Generator.source, Generator.target, List.append_assoc, List.cons_append,
      List.nil_append, List.append_nil]
    rw [el_swap (g := .cross j i) (h := .dot l) [neg j] ?_ ?_]
    · simp only [Generator.source, Generator.target, List.append_assoc, List.cons_append,
        List.nil_append]
      rw [el_swap (g := .unit j) (h := .dot l) [pos i, neg j] ?_ ?_]
      · simp [Generator.source, Generator.target]
      all_goals simp [Generator.source, Generator.target]
    all_goals simp [Generator.source, Generator.target]
  all_goals simp [Generator.source, Generator.target]

/-- The dotted curl on the left, the dots below the crossing. -/
lemma eta_mul_xpow_mul_tau_mul_capL {i : I} {u v : SignedSequence I} {s : ℕ}
    (hs : (s : ℤ) ≤ -height R lam i v - 2) :
    etaA R P lam u i (pos i :: v) * (xA R P lam (u ++ [neg i]) i (pos i :: v) ^ s *
        (tauA R P lam (u ++ [neg i]) i i v * capLA C lam u i (pos i :: v))) =
      if (s : ℤ) = -height R lam i v - 2 then
        ((cc C lam i v)⁻¹ : kˣ).1 • e R P lam (u ++ pos i :: v) else 0 := by
  have hh : height R lam i (pos i :: v) = height R lam i v + 2 := height_cons_pos_self i v
  have hcurl : etaA R P lam u i (pos i :: v) *
      (tauA R P lam (u ++ [neg i]) i i v * capLA C lam u i (pos i :: v)) =
      if height R lam i v + 2 = 0 then ((cc C lam i v)⁻¹ : kˣ).1 • e R P lam (u ++ pos i :: v)
      else 0 := by
    rw [← mul_assoc, ← eta_mul_sigma, mul_assoc, sigma_mul_capL, hh]
    split_ifs with h0
    · simp only [h0, Int.toNat_zero, zero_add, Int.toNat_one, Finset.sum_range_one, Nat.sub_zero,
        fccwA_zero, pow_zero, one_mul, cc_cons_pos_self]
      rw [mul_smul_comm, mul_smul_comm, el_mul_e (by simp [Generator.target]), zigzag_pos]
    · rw [show (height R lam i v + 2 + 1).toNat = 0 by omega]
      simp
  have hx : xA R P lam (u ++ [neg i]) i (pos i :: v) * tauA R P lam (u ++ [neg i]) i i v =
      tauA R P lam (u ++ [neg i]) i i v * xA R P lam (u ++ [neg i, pos i]) i v +
        e R P lam (u ++ neg i :: pos i :: pos i :: v) := by
    have h := nilHecke_left (R := R) (P := P) (lam := lam) (u ++ [neg i]) i v
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h
    exact sub_eq_iff_eq_add'.1 h
  have hc : ∀ t : ℕ, xA R P lam (u ++ [neg i, pos i]) i v ^ t * capLA C lam u i (pos i :: v) =
      capLA C lam u i (pos i :: v) * xA R P lam u i v ^ t := fun t =>
    ((show SemiconjBy (capLA C lam u i (pos i :: v)) (xA R P lam u i v)
      (xA R P lam (u ++ [neg i, pos i]) i v) from
        (xA_mul_capL_right C u i i v).symm).pow_right t).eq.symm
  rw [← mul_assoc (xA R P lam _ i _ ^ s), pow_mul_eq_mul_pow_add hx s, add_mul, mul_add, mul_assoc,
    hc s, ← mul_assoc (tauA _ _ _ _ _ _ _), ← mul_assoc (etaA _ _ _ _ _ _), hcurl, Finset.sum_mul,
    Finset.mul_sum]
  have hsum : ∀ t ∈ Finset.range s, etaA R P lam u i (pos i :: v) *
      (xA R P lam (u ++ [neg i]) i (pos i :: v) ^ t *
        e R P lam (u ++ neg i :: pos i :: pos i :: v) *
          xA R P lam (u ++ [neg i, pos i]) i v ^ (s - 1 - t) * capLA C lam u i (pos i :: v)) =
      if (t : ℤ) = -height R lam i v - 3 then
        ((cc C lam i v)⁻¹ : kˣ).1 • (e R P lam (u ++ pos i :: v) *
          xA R P lam u i v ^ (s - 1 - t))
      else 0 := by
    intro t ht
    rw [Finset.mem_range] at ht
    rw [mul_assoc _ (xA R P lam _ i v ^ _), hc, mul_assoc (xA R P lam _ i _ ^ t),
      ← mul_assoc (e R P lam _), e_mul_capL C (by simp), ← mul_assoc (xA R P lam _ i _ ^ t),
      ← mul_assoc (etaA _ _ _ _ _ _), ← ccwA_eq, ccwA_of_lt C (by omega) (by omega), hh,
      cc_cons_pos_self]
    split_ifs <;> first | omega | simp
  rw [Finset.sum_congr rfl hsum]
  by_cases h : (s : ℤ) = -height R lam i v - 2
  · rw [if_pos h]
    cases s with
    | zero => simp [show height R lam i v + 2 = 0 by omega]
    | succ s =>
      rw [if_neg (show ¬height R lam i v + 2 = 0 by omega), zero_mul, zero_add,
        Finset.sum_range_succ,
        Finset.sum_eq_zero (fun t ht => if_neg (by rw [Finset.mem_range] at ht; omega)), zero_add,
        if_pos (by omega), show s + 1 - 1 - s = 0 by omega, pow_zero, mul_one]
  · rw [if_neg h, if_neg (show ¬height R lam i v + 2 = 0 by omega), zero_mul,
      Finset.sum_eq_zero fun t ht => if_neg (by rw [Finset.mem_range] at ht; omega), add_zero]

/-- A strand moves under the second cap of its own colour. -/
theorem sigma_mul_cross_mul_capL {i : I} {u v : SignedSequence I}
    (hn : height R lam i v ≤ -2) :
    sigmaA R P lam u i i (pos i :: v) *
        (tauA R P lam (u ++ [neg i]) i i v * capLA C lam u i (pos i :: v)) =
      -capLA C lam (u ++ [pos i]) i v := by
  have hh : height R lam i (pos i :: v) = height R lam i v + 2 := height_cons_pos_self i v
  set L := sigmaA R P lam u i i (pos i :: v) *
    (tauA R P lam (u ++ [neg i]) i i v * capLA C lam u i (pos i :: v)) with hL
  have hσ : sigmaA R P lam (u ++ [pos i]) i i v * L = 0 := by
    rw [hL, ← mul_assoc (sigmaA R P lam u i i _), ← mul_assoc,
      ← cross_mul_sigma_mul_sigma u i i i (fun _ => rfl), mul_assoc, mul_assoc, sigma_mul_capL, hh]
    by_cases h : height R lam i v = -2
    · simp only [h, neg_add_cancel, Int.toNat_zero, zero_add, Int.toNat_one, Finset.sum_range_one,
        Nat.sub_zero, fccwA_zero, pow_zero, one_mul]
      rw [mul_smul_comm, el_mul_e (by simp [Generator.target]), mul_smul_comm, mul_smul_comm,
        sigma_mul_eps, ← mul_assoc, tau_mul_tau_self, zero_mul, smul_zero]
    · rw [show (height R lam i v + 2 + 1).toNat = 0 by omega]
      simp
  have hη : ∀ q : ℕ, (q : ℤ) < -height R lam i v →
      etaA R P lam (u ++ [pos i]) i v * (xA R P lam (u ++ [pos i, neg i]) i v ^ q * L) =
        if (q : ℤ) = -height R lam i v - 1 then
          -(((cc C lam i v)⁻¹ : kˣ).1 • e R P lam (u ++ pos i :: v))
        else 0 := by
    intro q hq
    rw [hL, ← mul_assoc (xA R P lam _ i _ ^ q), ← ((sigma_mul_xA_right u i i i v).pow_right q).eq,
      ← mul_assoc, ← mul_assoc (etaA _ _ _ _ _ _), eta_mul_sigma, mul_assoc, mul_assoc,
      ← mul_assoc (xA R P lam _ i _ ^ q)]
    have hτ : tauA R P lam (u ++ [neg i]) i i v *
        (xA R P lam (u ++ [neg i, pos i]) i v ^ q * tauA R P lam (u ++ [neg i]) i i v) =
        -∑ s ∈ Finset.range q, xA R P lam (u ++ [neg i]) i (pos i :: v) ^ s *
          (e R P lam (u ++ neg i :: pos i :: pos i :: v) *
            xA R P lam (u ++ [neg i, pos i]) i v ^ (q - 1 - s)) *
              tauA R P lam (u ++ [neg i]) i i v := by
      have h := tau_mul_xpow_right (R := R) (P := P) (lam := lam) (u ++ [neg i]) i v q
      simp only [List.append_assoc, List.cons_append, List.nil_append] at h
      rw [← mul_assoc, h, sub_mul, mul_assoc _ (tauA _ _ _ _ _ _ _), tau_mul_tau_self, mul_zero,
        zero_sub, Finset.sum_mul]
    rw [← mul_assoc (tauA R P lam (u ++ [neg i]) i i v), hτ, arrows_neg_mul, arrows_mul_neg,
      Finset.sum_mul, Finset.mul_sum]
    have hterm : ∀ s ∈ Finset.range q, etaA R P lam u i (pos i :: v) *
        (xA R P lam (u ++ [neg i]) i (pos i :: v) ^ s *
          (e R P lam (u ++ neg i :: pos i :: pos i :: v) *
            xA R P lam (u ++ [neg i, pos i]) i v ^ (q - 1 - s)) *
              tauA R P lam (u ++ [neg i]) i i v * capLA C lam u i (pos i :: v)) =
        xA R P lam u i v ^ (q - 1 - s) *
          if (s : ℤ) = -height R lam i v - 2 then
            ((cc C lam i v)⁻¹ : kˣ).1 • e R P lam (u ++ pos i :: v) else 0 := by
      intro s hs
      rw [Finset.mem_range] at hs
      have h1 : Commute (xA R P lam (u ++ [neg i]) i (pos i :: v))
          (xA R P lam (u ++ [neg i, pos i]) i v) := by
        have h := el_swap' (R := R) (P := P) (lam := lam) (g := .dot i) (h := .dot i)
          (u := u ++ [neg i]) (v := v) (r := pos i :: v) (l := u ++ [neg i, pos i]) []
          rfl (by simp [Generator.target])
        simpa [Commute, SemiconjBy, Generator.source, Generator.target] using h
      have h2 : SemiconjBy (etaA R P lam u i (pos i :: v)) (xA R P lam (u ++ [neg i, pos i]) i v)
          (xA R P lam u i v) := by
        have h := el_swap' (R := R) (P := P) (lam := lam) (g := .unit i) (h := .dot i) (u := u)
          (v := v) (r := pos i :: v) (l := u ++ [neg i, pos i]) [] rfl (by simp [Generator.target])
        simpa [SemiconjBy, Generator.source, Generator.target] using h
      rw [((commute_e_xA (R := R) (P := P) (lam := lam) (x := u ++ neg i :: pos i :: pos i :: v)
          (u := u ++ [neg i, pos i]) (v := v) (by simp)).pow_right _).eq,
        ← mul_assoc (xA R P lam _ i _ ^ s), (h1.pow_pow s (q - 1 - s)).eq]
      simp only [mul_assoc]
      rw [e_mul_el_mul (by simp [Generator.source]), ← mul_assoc (etaA _ _ _ _ _ _),
        (h2.pow_right _).eq, mul_assoc, eta_mul_xpow_mul_tau_mul_capL C (by omega)]
    rw [Finset.sum_congr rfl hterm]
    split_ifs with h
    · rw [show q = (-height R lam i v - 2).toNat + 1 by omega, Finset.sum_range_succ,
        Finset.sum_eq_zero (fun t ht => by
          rw [Finset.mem_range] at ht; rw [if_neg (by omega), mul_zero]), zero_add,
        if_pos (by omega)]
      simp
    · rw [neg_eq_zero]
      exact Finset.sum_eq_zero fun t ht => by
        rw [Finset.mem_range] at ht; rw [if_neg (by omega), mul_zero]
  have h := congrArg (· * L) (inv_mul_rho (R := R) (P := P) (lam := lam) (u ++ [pos i]) i v)
  simp only [add_mul, mul_assoc _ _ L, hσ, mul_zero, zero_add, Finset.sum_mul,
    List.append_assoc, List.cons_append, List.nil_append] at h
  have hLe : e R P lam (u ++ pos i :: neg i :: pos i :: v) * L = L := by
    rw [hL]
    simp only [sigmaA, mul_assoc]
    rw [e_mul_el_mul (by simp [Generator.source])]
  rw [hLe] at h
  rw [← h, show (-height R lam i v).toNat = (-height R lam i v - 1).toNat + 1 by omega,
    Finset.sum_range_succ, Finset.sum_eq_zero (fun m hm => ?_), zero_add]
  · rw [hη _ (by omega), if_pos (by omega),
      capL_of_neg C (by omega), arrows_mul_neg, mul_smul_comm,
      el_mul_e (by simp [Generator.target])]
  · rw [Finset.mem_range] at hm
    rw [hη _ (by omega), if_neg (by omega), mul_zero]

end TwoKacMoody.Brundan

end Canon

end
