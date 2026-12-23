import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.ParameterExponents
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Brundan.Zigzag

/-!
# The second cup and strands of another colour

A strand of colour `i` moves over the second cup of colour `j ≠ i` into the comparison. The proof
tests both sides against the comparison of colour `j` and the dotted counits, or composes them with
the inverse of the comparison, so that only the leading coefficient of the parameters enters.

## Main statements

* `Canon.TwoKacMoody.Brundan.cupL_mul_cross_mul_sigma_of_ne`: a strand over the second cup.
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
/-- The height beside a further strand of colour `i`. -/
lemma height_cons_pos_eq_sub {i j : I} (hji : j ≠ i) (v : SignedSequence I) :
    height R lam j (pos i :: v) = height R lam j v - (-D.a j i).toNat := by
  have := D.a_nonpos hji
  rw [height_cons_pos]
  omega

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- The scalar beside a further strand of colour `i`. -/
lemma cc_cons_pos (i j : I) (v : SignedSequence I) :
    cc C lam j (pos i :: v) = P.t j i * cc C lam j v := by
  show C.c (lam + R.seqWeight (pos i :: v)) j = _
  rw [show lam + R.seqWeight (pos i :: v) = lam + R.seqWeight v + R.root i by
    simp [RootDatum.seqWeight]; abel, C.c_add_root]

/-- A sum over the monomials of `Q j i` of which only the leading one contributes. -/
lemma sum_Q_eq_top {M : Type*} [AddCommGroup M] [Module k M] {i j : I} (hji : j ≠ i)
    (g : (Fin 2 →₀ ℕ) → M)
    (hg : ∀ e ∈ (P.Q j i).support, e 0 < (-D.a j i).toNat → g e = 0) :
    ∑ e ∈ (P.Q j i).support, (P.Q j i).coeff e • g e =
      (P.t j i : k) • g (Finsupp.single 0 (-D.a j i).toNat) := by
  rw [P.coe_t hji]
  refine Finset.sum_eq_single _ (fun e he hne => ?_) fun h => ?_
  · rw [hg e he ((P.exponent_fst_le hji he).2 hne), smul_zero]
  · rw [MvPolynomial.notMem_support_iff.1 h, zero_smul]

/-- The second cup moves past a dot to its left. -/
lemma semiconjBy_cupL_xA {u v l r : SignedSequence I} {i j : I} (m : SignedSequence I)
    (hr : r = m ++ v) (hl : l = u ++ pos i :: m) :
    SemiconjBy (cupLA C lam l j v) (xA R P lam u i (m ++ pos j :: neg j :: v))
      (xA R P lam u i r) := by
  subst hl hr
  have h := el_mul_loc (R := R) (P := P) (lam := lam) (g := .dot i) (u := u) (v := v) (r := m ++ v)
    (l := u ++ pos i :: m) (x := []) m (by simp) (by simp [Generator.target])
    (cupLDiagram_mem C j (lam + R.seqWeight v))
  simpa [SemiconjBy, cupLA, Generator.source] using h.symm

/-- The second cup moves past a unit to its left. -/
lemma cupL_mul_eta (u : SignedSequence I) (i j : I) (v : SignedSequence I) :
    cupLA C lam (u ++ [pos i]) j v * etaA R P lam u j (pos i :: pos j :: neg j :: v) =
      etaA R P lam u j (pos i :: v) * cupLA C lam (u ++ [neg j, pos j, pos i]) j v := by
  have h := el_mul_loc (R := R) (P := P) (lam := lam) (g := .unit j) (u := u) (v := v)
    (r := pos i :: v) (l := u ++ [neg j, pos j, pos i]) (x := []) [pos i] rfl
    (by simp [Generator.target]) (cupLDiagram_mem C j (lam + R.seqWeight v))
  simpa [cupLA, Generator.source] using h.symm

/-- A circle moves past an inverse comparison on its left. -/
lemma cwA_mul_sigmaInv (u : SignedSequence I) (i j : I) (v : SignedSequence I) (q : ℕ) :
    cwA C lam (u ++ [neg j, pos j, pos i]) j v q * sigmaInvA R P lam u j j (pos i :: v) =
      sigmaInvA R P lam u j j (pos i :: v) * cwA C lam (u ++ [pos j, neg j, pos i]) j v q := by
  have h := el_mul_loc (R := R) (P := P) (lam := lam) (g := .crossInv j j) (u := u) (v := v)
    (r := pos i :: v) (l := u ++ [pos j, neg j, pos i]) (x := []) [pos i] rfl
    (by simp [Generator.target]) (cwDiagram_mem C j (lam + R.seqWeight v) q)
  simpa [cwA, Generator.source] using h.symm

/-- The dots of a crossed strand and a cupped strand, under the counit of the latter. -/
lemma cupL_mul_dots_mul_eps (u : SignedSequence I) (i j : I) (v : SignedSequence I) (p q b : ℕ) :
    cupLA C lam (u ++ [neg j, pos j, pos i]) j v *
        (xA R P lam (u ++ [neg j]) j (pos i :: pos j :: neg j :: v) ^ p *
          (xA R P lam (u ++ [neg j, pos j, pos i]) j (neg j :: v) ^ q *
            (xA R P lam (u ++ [neg j, pos j]) i (pos j :: neg j :: v) ^ b *
              epsA R P lam (u ++ [neg j, pos j, pos i]) j v))) =
      xA R P lam (u ++ [neg j]) j (pos i :: v) ^ p *
        (cwA C lam (u ++ [neg j, pos j, pos i]) j v q *
          xA R P lam (u ++ [neg j, pos j]) i v ^ b) := by
  have h₁ : SemiconjBy (epsA R P lam (u ++ [neg j, pos j, pos i]) j v)
      (xA R P lam (u ++ [neg j, pos j]) i v)
      (xA R P lam (u ++ [neg j, pos j]) i (pos j :: neg j :: v)) := by
    have h := el_swap' (R := R) (P := P) (lam := lam) (g := .dot i) (h := .counit j)
      (u := u ++ [neg j, pos j]) (v := v) (r := pos j :: neg j :: v)
      (l := u ++ [neg j, pos j, pos i]) [] rfl (by simp [Generator.target])
    simpa [SemiconjBy, Generator.source, Generator.target] using h.symm
  have h₂ : SemiconjBy (cupLA C lam (u ++ [neg j, pos j, pos i]) j v)
      (xA R P lam (u ++ [neg j]) j (pos i :: pos j :: neg j :: v))
      (xA R P lam (u ++ [neg j]) j (pos i :: v)) := by
    simpa using semiconjBy_cupL_xA C (u := u ++ [neg j]) (v := v) (r := pos i :: v)
      (l := u ++ [neg j, pos j, pos i]) (i := j) (j := j) [pos i] rfl (by simp)
  rw [← (h₁.pow_right b).eq, ← mul_assoc, (h₂.pow_right p).eq, mul_assoc,
    ← mul_assoc (xA R P lam _ j _ ^ q), ← mul_assoc (cupLA _ _ _ _ _) (_ * _), ← cwA_eq]

/-- The dotted counit after a strand over the second cup. -/
lemma cupL_mul_cross_mul_sigma_mul_eps {i j : I} (hij : i ≠ j) (u v : SignedSequence I) {m : ℕ}
    (hm : (m : ℤ) < height R lam j (pos i :: v)) :
    cupLA C lam (u ++ [pos i]) j v *
        (tauA R P lam u i j (neg j :: v) * sigmaA R P lam (u ++ [pos j]) i j v) *
        (xA R P lam u j (neg j :: pos i :: v) ^ m * epsA R P lam u j (pos i :: v)) =
      if (m : ℤ) = height R lam j (pos i :: v) - 1 then
        (cc C lam j (pos i :: v) : k) • e R P lam (u ++ pos i :: v) else 0 := by
  have hh := height_cons_pos_eq_sub (R := R) (lam := lam) hij.symm v
  set n := height R lam j v with hn
  set d := (-D.a j i).toNat with hd
  have hd' : (d : ℤ) = -D.a j i := by
    rw [hd, Int.toNat_of_nonneg]
    have := D.a_nonpos hij.symm
    omega
  have h₁ : SemiconjBy (sigmaA R P lam (u ++ [pos j]) i j v)
      (xA R P lam u j (neg j :: pos i :: v)) (xA R P lam u j (pos i :: neg j :: v)) := by
    have h := sigma_mul_el (R := R) (P := P) (lam := lam) (g := .dot j) (u := u) (i := i) (j := j)
      (v := v) (l := u ++ [pos j]) (r := neg j :: pos i :: v) []
      (by simp [Generator.source]) rfl 1
    simpa [SemiconjBy, Generator.target] using h
  have h₂ : SemiconjBy (tauA R P lam u i j (neg j :: v)) (xA R P lam u j (pos i :: neg j :: v))
      (xA R P lam (u ++ [pos i]) j (neg j :: v)) :=
    (dotSlide_right u hij (neg j :: v)).symm
  rw [mul_assoc, mul_assoc, ← mul_assoc (sigmaA _ _ _ _ _ _ _), (h₁.pow_right m).eq, mul_assoc,
    sigma_mul_eps, ← mul_assoc (tauA _ _ _ _ _ _ _), (h₂.pow_right m).eq, mul_assoc,
    ← mul_assoc (tauA _ _ _ _ _ _ _), tau_mul_tau, ← P.Q_swap j i,
    KLR.evalPair_rename_swap _ ?hc, mul_assoc,
    ← mul_assoc (xA R P lam _ j _ ^ m) (e R P lam _),
    ← ((commute_e_xA (R := R) (P := P) (lam := lam) (x := u ++ pos i :: pos j :: neg j :: v)
      (u := u ++ [pos i]) (v := neg j :: v) (by simp)).pow_right m).eq, mul_assoc, ← mul_assoc
    (cupLA _ _ _ _ _), cupL_mul_e C (by simp), KLR.evalPair, Finset.sum_mul, Finset.mul_sum,
    Finset.mul_sum]
  case hc =>
    have h := el_swap' (R := R) (P := P) (lam := lam) (g := .dot i) (h := .dot j) (u := u)
      (v := neg j :: v) (r := pos j :: neg j :: v) (l := u ++ [pos i]) [] rfl
      (by simp [Generator.target])
    simpa [Commute, SemiconjBy, Generator.source, Generator.target] using h
  simp only [smul_mul_assoc, mul_smul_comm]
  have hterm : ∀ e' : Fin 2 →₀ ℕ, cupLA C lam (u ++ [pos i]) j v *
      (xA R P lam (u ++ [pos i]) j (neg j :: v) ^ m *
        (xA R P lam (u ++ [pos i]) j (neg j :: v) ^ e' 0 *
            xA R P lam u i (pos j :: neg j :: v) ^ e' 1 *
          epsA R P lam (u ++ [pos i]) j v)) =
      cwA C lam (u ++ [pos i]) j v (m + e' 0) * xA R P lam u i v ^ e' 1 := by
    intro e'
    have h₃ : SemiconjBy (epsA R P lam (u ++ [pos i]) j v) (xA R P lam u i v)
        (xA R P lam u i (pos j :: neg j :: v)) := by
      have h := el_swap' (R := R) (P := P) (lam := lam) (g := .dot i) (h := .counit j) (u := u)
        (v := v) (r := pos j :: neg j :: v) (l := u ++ [pos i]) [] rfl
        (by simp [Generator.target])
      simpa [SemiconjBy, Generator.source, Generator.target] using h.symm
    rw [mul_assoc (_ ^ e' 0), ← (h₃.pow_right _).eq, ← mul_assoc (_ ^ m), ← pow_add,
      ← mul_assoc (xA R P lam _ j _ ^ _), ← mul_assoc, ← cwA_eq]
  simp only [hterm]
  refine (sum_Q_eq_top (P := P) hij.symm _ fun e' he' hne => ?_).trans ?_
  swap
  · simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      pow_zero, mul_one, ← hd]
    rw [cwA_of_lt C (by omega) (by omega)]
    by_cases h : (m : ℤ) = height R lam j (pos i :: v) - 1
    · rw [if_pos h, if_pos (by omega), smul_smul, cc_cons_pos, Units.val_mul]
      simp
    · rw [if_neg h, if_neg (by omega), smul_zero]
  · have := (P.exponent_fst_le hij.symm he').1
    rw [cwA_of_lt C (by omega) (by omega), if_neg (by omega), zero_mul]

/-- The correction term of the braid move under the second cup, as a sum. -/
lemma cupL_mul_dividedDiff (u : SignedSequence I) (i j : I) (v : SignedSequence I) :
    cupLA C lam (u ++ [pos i]) j v * (etaA R P lam u j (pos i :: pos j :: neg j :: v) *
        (KLR.dividedDiff (P.Q j i)
            (xA R P lam (u ++ [neg j]) j (pos i :: pos j :: neg j :: v))
            (xA R P lam (u ++ [neg j, pos j]) i (pos j :: neg j :: v))
            (xA R P lam (u ++ [neg j, pos j, pos i]) j (neg j :: v)) *
          epsA R P lam (u ++ [neg j, pos j, pos i]) j v)) =
      ∑ e' ∈ (P.Q j i).support, (P.Q j i).coeff e' • ∑ p ∈ Finset.range (e' 0),
        etaA R P lam u j (pos i :: v) * (xA R P lam (u ++ [neg j]) j (pos i :: v) ^ p *
          (cwA C lam (u ++ [neg j, pos j, pos i]) j v (e' 0 - 1 - p) *
            xA R P lam (u ++ [neg j, pos j]) i v ^ e' 1)) := by
  rw [← mul_assoc, cupL_mul_eta, KLR.dividedDiff, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e' _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
  simp only [mul_assoc]
  rw [cupL_mul_dots_mul_eps]

/-- A strand moves over the second cup of another colour, at positive height. -/
lemma cupL_mul_cross_mul_sigma_of_ne_of_pos {i j : I} (hij : i ≠ j) (u v : SignedSequence I)
    (hpos : 0 < height R lam j (pos i :: v)) :
    cupLA C lam (u ++ [pos i]) j v *
        (tauA R P lam u i j (neg j :: v) * sigmaA R P lam (u ++ [pos j]) i j v) =
      cupLA C lam u j (pos i :: v) := by
  have hh := height_cons_pos_eq_sub (R := R) (lam := lam) hij.symm v
  have hε := fun (m : ℕ) (hm : (m : ℤ) < height R lam j (pos i :: v)) =>
    cupL_mul_cross_mul_sigma_mul_eps C hij u v hm
  set L := cupLA C lam (u ++ [pos i]) j v *
    (tauA R P lam u i j (neg j :: v) * sigmaA R P lam (u ++ [pos j]) i j v) with hL
  have hσ : L * sigmaA R P lam u j j (pos i :: v) = 0 := by
    rw [hL, mul_assoc, mul_assoc, cross_mul_sigma_mul_sigma_sub u hij.symm, mul_sub,
      cupL_mul_dividedDiff, ← mul_assoc, cupL_mul_sigma_of_pos C (by omega), zero_mul, zero_sub,
      neg_eq_zero]
    refine Finset.sum_eq_zero fun e' he' => ?_
    have := (P.exponent_fst_le hij.symm he').1
    rw [Finset.sum_eq_zero fun p hp => ?_, smul_zero]
    rw [Finset.mem_range] at hp
    rw [cwA_of_lt C (by omega) (by omega), if_neg (by omega), zero_mul, mul_zero, mul_zero]
  have h := congrArg (L * ·) (rho_mul_inv (R := R) (P := P) (lam := lam) u j (pos i :: v))
  have hLe : L * e R P lam (u ++ pos j :: neg j :: pos i :: v) = L := by
    rw [hL, mul_assoc, mul_assoc, sigmaA_mul_e (by simp)]
  simp only [mul_add, Finset.mul_sum, ← mul_assoc L, hσ, zero_mul, zero_add, hLe] at h
  rw [← h, show (height R lam j (pos i :: v)).toNat =
    (height R lam j (pos i :: v) - 1).toNat + 1 by omega, Finset.sum_range_succ,
    Finset.sum_eq_zero (fun m hm => ?_), zero_add]
  · rw [mul_assoc L, hε _ (by omega), if_pos (by omega), cupL_of_pos C hpos, smul_mul_assoc,
      e_mul_el (by simp [Generator.source])]
  · rw [Finset.mem_range] at hm
    rw [mul_assoc L, hε _ (by omega), if_neg (by omega), zero_mul]

/-- A strand moves over the second cup of another colour, at non-positive height. -/
lemma cupL_mul_cross_mul_sigma_of_ne_of_nonpos {i j : I} (hij : i ≠ j) (u v : SignedSequence I)
    (hle : height R lam j (pos i :: v) ≤ 0) :
    cupLA C lam (u ++ [pos i]) j v *
        (tauA R P lam u i j (neg j :: v) * sigmaA R P lam (u ++ [pos j]) i j v) =
      cupLA C lam u j (pos i :: v) := by
  have hh := height_cons_pos_eq_sub (R := R) (lam := lam) hij.symm v
  have hna := D.a_nonpos hij.symm
  set N := (-height R lam j (pos i :: v)).toNat with hN
  set Z := sigmaInvA R P lam u j j (pos i :: v) with hZ
  set η := etaA R P lam u j (pos i :: v) with hη
  set x := xA R P lam (u ++ [neg j]) j (pos i :: v) with hx
  set T := η * (x ^ N * Z) with hT
  have hzero : ∀ f < N, η * (x ^ f * Z) = 0 := fun f hf => by
    rw [← mul_assoc]
    exact dottedUnit_mul_inv u j (pos i :: v) (by omega)
  have hxi : SemiconjBy Z (xA R P lam (u ++ [pos j, neg j]) i v)
      (xA R P lam (u ++ [neg j, pos j]) i v) := by
    have h := el_swap' (R := R) (P := P) (lam := lam) (g := .crossInv j j) (h := .dot i) (u := u)
      (v := v) (r := pos i :: v) (l := u ++ [pos j, neg j]) [] rfl (by simp [Generator.target])
    simpa [SemiconjBy, Generator.source, Generator.target] using h
  -- the correction of the braid move
  have hcorr : (∑ e' ∈ (P.Q j i).support, (P.Q j i).coeff e' • ∑ p ∈ Finset.range (e' 0),
      η * (x ^ p * (cwA C lam (u ++ [neg j, pos j, pos i]) j v (e' 0 - 1 - p) *
        xA R P lam (u ++ [neg j, pos j]) i v ^ e' 1))) * Z =
      if 0 < height R lam j v then ((P.t j i : k) * cc C lam j v) • T else 0 := by
    have hterm : ∀ p q b, η * (x ^ p * (cwA C lam (u ++ [neg j, pos j, pos i]) j v q *
        xA R P lam (u ++ [neg j, pos j]) i v ^ b)) * Z =
        η * (x ^ p * Z) * (cwA C lam (u ++ [pos j, neg j, pos i]) j v q *
          xA R P lam (u ++ [pos j, neg j]) i v ^ b) := by
      intro p q b
      simp only [mul_assoc]
      rw [← (hxi.pow_right b).eq, ← mul_assoc (cwA _ _ _ _ _ _), cwA_mul_sigmaInv, mul_assoc]
    simp only [Finset.sum_mul, smul_mul_assoc, hterm]
    refine (sum_Q_eq_top (P := P) hij.symm _ fun e' he' hne => ?_).trans ?_
    swap
    · simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        pow_zero, mul_one]
      by_cases hn : 0 < height R lam j v
      · rw [if_pos hn, Finset.sum_eq_single N, cwA_of_lt C hn (by omega), if_pos (by omega),
          mul_smul_comm, ← hT, smul_smul]
        · have he : T * e R P lam (u ++ [pos j, neg j, pos i] ++ v) = T := by
            rw [hT, hZ, mul_assoc, mul_assoc, el_mul_e (by simp [Generator.target])]
          rw [he]
        · intro p hp hpN
          rw [Finset.mem_range] at hp
          rcases lt_or_gt_of_ne hpN with h | h
          · rw [hzero p h, zero_mul]
          · rw [cwA_of_lt C hn (by omega), if_neg (by omega), mul_zero]
        · intro h
          rw [Finset.mem_range] at h
          omega
      · rw [if_neg hn, Finset.sum_eq_zero fun p hp => ?_, smul_zero]
        rw [Finset.mem_range] at hp
        rw [hzero p (by omega), zero_mul]
    · have := (P.exponent_fst_le hij.symm he').1
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.mem_range] at hp
      by_cases hpN : p < N
      · rw [hzero p hpN, zero_mul]
      · rw [cwA_of_lt C (by omega) (by omega), if_neg (by omega), zero_mul, mul_zero]
  -- the curl under the crossed strand
  have hmain : cupLA C lam (u ++ [pos i]) j v * sigmaA R P lam (u ++ [pos i]) j j v *
      (sigmaA R P lam u i j (pos j :: v) * tauA R P lam (u ++ [neg j]) i j v) * Z =
      if 0 < height R lam j v then 0 else -(((P.t j i : k) * cc C lam j v) • T) := by
    by_cases hn : 0 < height R lam j v
    · rw [if_pos hn, cupL_mul_sigma_of_pos C hn, zero_mul, zero_mul]
    have hτ : SemiconjBy (tauA R P lam (u ++ [neg j]) i j v) x
        (xA R P lam (u ++ [neg j, pos i]) j v) := by
      have h := (dotSlide_right (R := R) (P := P) (lam := lam) (u ++ [neg j]) hij v).symm
      simpa [SemiconjBy, hx] using h
    have hswap : Commute x (xA R P lam (u ++ [neg j, pos j]) i v) := by
      have h := el_swap' (R := R) (P := P) (lam := lam) (g := .dot j) (h := .dot i)
        (u := u ++ [neg j]) (v := v) (r := pos i :: v) (l := u ++ [neg j, pos j]) [] rfl
        (by simp [Generator.target])
      simpa [Commute, SemiconjBy, hx, Generator.source, Generator.target] using h
    have hterm : ∀ f : ℕ, f ≤ (-height R lam j v).toNat →
        etaA R P lam (u ++ [pos i]) j v * xA R P lam (u ++ [pos i, neg j]) j v ^ f *
          (sigmaA R P lam u i j (pos j :: v) * tauA R P lam (u ++ [neg j]) i j v) * Z =
        if f = (-height R lam j v).toNat then (P.t j i : k) • T else 0 := by
      intro f hf
      have hs := (sigma_mul_xA_right (R := R) (P := P) (lam := lam) u i j j v).pow_right f
      simp only [mul_assoc]
      rw [← mul_assoc (xA R P lam _ j _ ^ f), ← hs.eq, mul_assoc, ← mul_assoc (etaA _ _ _ _ _ _),
        eta_mul_sigma, mul_assoc, ← mul_assoc (xA R P lam _ j _ ^ f), ← (hτ.pow_right f).eq,
        mul_assoc, ← mul_assoc (tauA _ _ _ _ _ _ _) (tauA _ _ _ _ _ _ _), tau_mul_tau, mul_assoc,
        ← mul_assoc η, el_mul_e (by simp [Generator.target]), KLR.evalPair, Finset.sum_mul,
        Finset.mul_sum]
      simp only [List.append_assoc, List.cons_append, List.nil_append, smul_mul_assoc,
        mul_smul_comm, ← hx]
      have ht : ∀ e' : Fin 2 →₀ ℕ,
          η * (x ^ e' 0 * xA R P lam (u ++ [neg j, pos j]) i v ^ e' 1 * (x ^ f * Z)) =
            η * (x ^ (e' 0 + f) * Z) * xA R P lam (u ++ [pos j, neg j]) i v ^ e' 1 := by
        intro e'
        rw [mul_assoc, ← mul_assoc (_ ^ e' 1), (hswap.pow_pow f (e' 1)).eq.symm, mul_assoc,
          ← (hxi.pow_right _).eq, ← mul_assoc (x ^ e' 0), ← pow_add]
        simp only [mul_assoc]
      rw [show el R P lam u (Generator.unit j) (pos i :: v) = η from rfl]
      simp only [ht]
      refine (sum_Q_eq_top (P := P) hij.symm _ fun e' he' hne => ?_).trans ?_
      swap
      · simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
          pow_zero, mul_one]
        by_cases hf' : f = (-height R lam j v).toNat
        · rw [if_pos hf', show (-D.a j i).toNat + f = N by omega]
        · rw [if_neg hf', hzero _ (by omega), smul_zero]
      · have := (P.exponent_fst_le hij.symm he').1
        rw [hzero _ (by omega), zero_mul]
    rw [if_neg hn, cupL_mul_sigma, arrows_neg_mul, arrows_neg_mul, Finset.sum_mul, Finset.sum_mul,
      neg_inj, Finset.sum_eq_single (-height R lam j v).toNat]
    · simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [Nat.sub_self, fcwA_zero, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
        mul_assoc (e R P lam _), mul_assoc (e R P lam _), hterm _ le_rfl, if_pos rfl,
        mul_smul_comm, hT, e_mul_el_mul (by simp [Generator.source]), smul_smul, mul_comm]
    · intro f hf hne
      rw [Finset.mem_range] at hf
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [mul_assoc (fcwA _ _ _ _ _ _), mul_assoc (fcwA _ _ _ _ _ _), hterm f (by omega),
        if_neg hne, mul_zero]
    · intro h
      rw [Finset.mem_range] at h
      omega
  set L := cupLA C lam (u ++ [pos i]) j v *
    (tauA R P lam u i j (neg j :: v) * sigmaA R P lam (u ++ [pos j]) i j v) with hL
  have hinv : sigmaA R P lam u j j (pos i :: v) * Z =
      e R P lam (u ++ pos j :: neg j :: pos i :: v) := by
    have h := rho_mul_inv (R := R) (P := P) (lam := lam) u j (pos i :: v)
    rwa [show (height R lam j (pos i :: v)).toNat = 0 by omega, Finset.sum_range_zero,
      add_zero] at h
  have hLe : L * e R P lam (u ++ pos j :: neg j :: pos i :: v) = L := by
    rw [hL, mul_assoc, mul_assoc, sigmaA_mul_e (by simp)]
  rw [← hLe, ← hinv, ← mul_assoc, hL, mul_assoc (cupLA _ _ _ _ _), mul_assoc (tauA _ _ _ _ _ _ _),
    cross_mul_sigma_mul_sigma_sub u hij.symm, mul_sub, cupL_mul_dividedDiff, sub_mul,
    ← mul_assoc (cupLA _ _ _ _ _), hmain, hcorr, cupL_of_nonpos C hle, cc_cons_pos, Units.val_mul,
    arrows_neg_smul, ← hN, ← hη, ← hx, ← hT]
  split_ifs <;> simp

/-- A strand moves over the second cup of another colour. -/
theorem cupL_mul_cross_mul_sigma_of_ne {i j : I} (hij : i ≠ j) (u v : SignedSequence I) :
    cupLA C lam (u ++ [pos i]) j v *
        (tauA R P lam u i j (neg j :: v) * sigmaA R P lam (u ++ [pos j]) i j v) =
      cupLA C lam u j (pos i :: v) :=
  (lt_or_ge 0 (height R lam j (pos i :: v))).elim
    (cupL_mul_cross_mul_sigma_of_ne_of_pos C hij u v)
    (cupL_mul_cross_mul_sigma_of_ne_of_nonpos C hij u v)

end TwoKacMoody.Brundan

end Canon

end
