/-
The limit of the contraction of the complex of a closed braid is Kashaev's invariant.
-/
import Canon.Bridge.Proofs.KnotPolynomial.Kashaev
import Canon.Lemmas.ColoredJones.Closure
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Contraction
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Paths
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.KashaevSum.Inverse
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The contraction as the poles come together

When the parameters of the two poles come together the ratio of the roots of every tetrahedron
tends to `1`. The local sums of a crossing become the entries of Kashaev's R-matrix or of its
inverse, those of an edge Kronecker symbols, and the characters that are left multiply to an
`N`-th root of unity and the character of the difference at the cut edge. So the contraction
tends, up to a root of unity, to the trace of the operator of the closed braid opened at the slot
`0`, over `N` to the power `3`, which is Kashaev's invariant over `N ^ 2`.

## Main results

* `QuantumHyperbolic.BraidComplex.tendsto_pow_value`: the limit.
-/

noncomputable section

open Finset Filter SpineCalculus.Dilogarithm
open scoped Classical Topology ComplexConjugate Manifold

namespace QuantumHyperbolic.BraidComplex

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- The root of a positive bracket is the positive root. -/
theorem edgeRoot_ofReal (hN : N ≠ 0) {x : ℝ} (hx : 0 < x) :
    edgeRoot N (x : ℂ) = ((x ^ ((N : ℝ)⁻¹) : ℝ) : ℂ) := by
  have h : (((x : ℂ)) ^ 2) ^ ((1 : ℂ) / (2 * N)) = ((x ^ ((N : ℝ)⁻¹) : ℝ) : ℂ) := by
    rw [show ((1 : ℂ) / (2 * N)) = (((1 : ℝ) / (2 * N) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_pow, ← Complex.ofReal_cpow (sq_nonneg x)]
    congr 1
    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le]
    congr 1
    push_cast
    field_simp
  rw [edgeRoot, if_pos ?_, h]
  rw [h, ← Complex.ofReal_pow, Real.rpow_inv_natCast_pow hx.le hN]

omit [NeZero N] in
/-- As the poles come together the ratio of the roots of every tetrahedron tends to `1`. -/
theorem tendsto_ratio (hN : N ≠ 0) (t : Tet w) :
    Tendsto (fun ε => ratio N (degenerating ε) t) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨h0, h1, h2, h3⟩ :
      code w t 0 = 0 ∧ code w t 1 = 1 ∧ 2 ≤ code w t 2 ∧ 2 ≤ code w t 3 := by
    rcases t with k | ⟨e, s⟩
    · exact ⟨rfl, rfl, by simp [code], by simp [code]; omega⟩
    · cases hr : reversed w e <;> simp [code, hr, endCode] <;> omega
  set X : ℝ := (code w t 2 : ℝ)
  set Y : ℝ := (code w t 3 : ℝ)
  have hX : 0 < X := by simp [X]; omega
  have hY : 0 < Y := by simp [Y]; omega
  set f : ℝ → ℝ := fun ε => (X - ε) ^ ((N : ℝ)⁻¹) * Y ^ ((N : ℝ)⁻¹) /
    (X ^ ((N : ℝ)⁻¹) * (Y - ε) ^ ((N : ℝ)⁻¹))
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ((f ε : ℝ) : ℂ) = ratio N (degenerating ε) t := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 by norm_num)] with ε hε
    have hd : degenerating ε (code w t 0) = 0 ∧ degenerating ε (code w t 1) = ε ∧
        degenerating ε (code w t 2) = X ∧ degenerating ε (code w t 3) = Y := by
      simp [degenerating, h0, h1, X, Y, show code w t 2 ≠ 1 by omega, show code w t 3 ≠ 1 by omega]
    have hX2 : (2 : ℝ) ≤ X := by simp [X]; exact_mod_cast h2
    have hY2 : (2 : ℝ) ≤ Y := by simp [Y]; exact_mod_cast h3
    simp only [ratio, roots, Matrix.cons_val, neg_div_neg_eq, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2,
      sub_zero, edgeRoot_ofReal hN hX, edgeRoot_ofReal hN hY,
      edgeRoot_ofReal hN (show 0 < X - ε by linarith [hε.2]),
      edgeRoot_ofReal hN (show 0 < Y - ε by linarith [hε.2]), f]
    push_cast
    rfl
  have hf : ContinuousAt f 0 := by
    refine ContinuousAt.div
      (((continuousAt_const.sub continuousAt_id).rpow_const
        (Or.inl (by simp; linarith))).mul continuousAt_const)
      (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).rpow_const
        (Or.inl (by simp; linarith)))) ?_
    simp only [sub_zero]; positivity
  have hf0 : f 0 = 1 := by
    simp only [f, sub_zero]
    exact div_self (by positivity)
  have h := ((Complex.continuous_ofReal.continuousAt.comp hf).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))).congr' hev
  simpa [hf0] using h

omit [NeZero N] in
/-- The parameters are distinct while the poles are apart and close. -/
theorem isGeneric_degenerating {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    IsGeneric w (degenerating ε) := by
  intro i j _ _ h
  simp only [degenerating] at h
  split_ifs at h with hi hj hj
  · omega
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp at h; linarith
    · have : (1 : ℝ) ≤ j := by exact_mod_cast hj0
      linarith
  · rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp at h; linarith
    · have : (1 : ℝ) ≤ i := by exact_mod_cast hi0
      linarith
  · exact_mod_cast h

/-- The negated residue of a state of Kashaev's operator. -/
def residue (i : Fin N) : ZMod N := -((i.val : ℕ) : ZMod N)

/-- Different states have different residues. -/
theorem residue_bijective : Function.Bijective (residue (N := N)) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun i j h => Fin.ext ?_, by simp⟩
  have := congrArg ZMod.val (neg_injective h)
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt]
    at this

/-- The next state has the residue less by one. -/
theorem residue_add_one (i : Fin N) : residue (i + 1) = residue i - 1 := by
  simp only [residue, Fin.val_add, ZMod.natCast_mod, Nat.cast_add, Fin.val_one', neg_add]
  simp [sub_eq_add_neg]

/-- At `u = 1` a crossing is `N⁻¹` times an entry of Kashaev's R-matrix or of its inverse. -/
theorem rMatrix_entry_eq (pos : Bool) (a b c d : Fin N) :
    (bif pos then Kashaev.rMatrix N else (Kashaev.rMatrix N)⁻¹) (a, b) (c, d) =
      N * crossingEntry 1 pos (residue a) (residue b) (residue c) (residue d) := by
  cases pos
  · rw [cond_false, VolumeConjecture.Expansion.rMatrix_inv_apply]
    simp only [Kashaev.rMatrix, Fin.val_neg']
    have hv : ∀ i : Fin N, ((N - i.val : ℕ) : ZMod N) = residue i := fun i => by
      simp [residue, Nat.cast_sub i.isLt.le]
    have h := conj_rEntry_eq_crossingFactor (N := N) (-(((N - c.val) % N : ℕ) : ℤ))
      (-(((N - d.val) % N : ℕ) : ℤ)) (-(((N - a.val) % N : ℕ) : ℤ))
      (-(((N - b.val) % N : ℕ) : ℤ))
    simp only [neg_neg] at h
    rw [h, crossingEntry, cond_false, mul_assoc]
    push_cast [ZMod.natCast_mod]
    simp only [hv]
    ring_nf
  · simp only [cond_true, Kashaev.rMatrix]
    rw [rEntry_eq_crossingFactor, crossingEntry, cond_true, mul_assoc]
    push_cast [residue]
    ring_nf

/-- The character of a sum is the product of the characters. -/
theorem chi_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod N) :
    chi N (∑ i ∈ s, f i) = ∏ i ∈ s, chi N (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => rw [sum_cons, prod_cons, AddChar.map_add_eq_mul, ih]

/-- The character shifts of a crossing by its sign. -/
def signShift (c : Fin w.length) : ZMod N := if sgn w c then -1 else 1

/-- The differences at the crossings add up to those along the edges. -/
theorem sum_gauge {Z : Type*} [AddCommGroup Z] (x : End w → Z) :
    ∑ c : Fin w.length, (x (c, false, false) + x (c, false, true) - x (c, true, false) -
        x (c, true, true)) = ∑ e : Edge w, (x (target w e) - x (source w e)) := by
  calc _ = ∑ h : End w, if h.2.1 then -x h else x h := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun c _ => ?_
        simp [Fintype.sum_prod_type]
        abel
    _ = ∑ h : Edge w ⊕ Edge w, if (endEquiv h).2.1 then -x (endEquiv h) else x (endEquiv h) :=
        (Equiv.sum_comp endEquiv (fun h : End w => if h.2.1 then -x h else x h)).symm
    _ = _ := by
        simp [Fintype.sum_sum_type, endEquiv, source, sub_eq_neg_add, sum_add_distrib]

/-- **The sum over the states of the ends is that of the operator of the word.** -/
theorem sum_states_eq_oneTangle (hn : 0 < n) (hall : ∀ s < n, ∃ h : End w, slot w h = s)
    {e₀ : Edge w} (he₀ : isCut w e₀ = true) :
    (-Kashaev.s N) ^ (n - 1) *
      ∑ y : End w → Fin N,
        (if ∀ e : Edge w, isCut w e = false →
          y (source w e) = if wraps w e then Equiv.addRight (1 : Fin N) (y (target w e))
            else y (target w e) then
          chi N (residue (y (target w e₀)) - residue (y (source w e₀))) * ∏ c : Fin w.length,
            (bif sgn w c then Kashaev.rMatrix N else (Kashaev.rMatrix N)⁻¹)
              (y (c, false, false), y (c, false, true)) (y (c, true, false), y (c, true, true))
        else 0) =
      ∑ i, ∑ l, chi N (residue i - residue l) *
        YangBaxter.oneTangle (Kashaev.rMatrix N) (Kashaev.rMatrix N)⁻¹ (Kashaev.mu N) n w i l := by
  rw [← sum_wordMatrix (Kashaev.rMatrix N) (Kashaev.rMatrix N)⁻¹ (Equiv.addRight (1 : Fin N))
    (fun i l => chi N (residue i - residue l)) hall hn he₀]
  simp only [YangBaxter.oneTangle, mul_sum, mul_ite, mul_zero]
  symm
  calc _ = ∑ b : Fin n → Fin N, ∑ a : Fin n → Fin N, ∑ i, ∑ l,
        if (∀ j : Fin n, j.val = 0 → b j = i ∧ a j = l) then
          chi N (residue i - residue l) *
            (YangBaxter.wordMatrix (Kashaev.rMatrix N) (Kashaev.rMatrix N)⁻¹ n w b a *
              ∏ j : Fin n, if j.val = 0 then 1 else Kashaev.mu N (a j) (b j)) else 0 := by
        simp only [sum_comm (s := (univ : Finset (Fin N))) (t := (univ : Finset (Fin n → Fin N)))]
    _ = _ := by
        refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
        have hz : ∀ i l, (∀ j : Fin n, j.val = 0 → b j = i ∧ a j = l) ↔
            b ⟨0, hn⟩ = i ∧ a ⟨0, hn⟩ = l := fun i l =>
          ⟨fun h => h _ rfl, fun h j hj => by rw [show j = ⟨0, hn⟩ from Fin.ext hj]; exact h⟩
        simp only [hz]
        rw [sum_eq_single (b ⟨0, hn⟩) (fun i _ hi => sum_eq_zero fun l _ =>
            if_neg fun h => hi h.1.symm) (by simp),
          sum_eq_single (a ⟨0, hn⟩) (fun l _ hl => if_neg fun h => hl h.2.symm) (by simp),
          if_pos ⟨rfl, rfl⟩]
        have hmu : ∀ i l : Fin N,
            Kashaev.mu N i l = if i = Equiv.addRight (1 : Fin N) l then -Kashaev.s N else 0 := by
          intro i l
          refine if_congr ?_ rfl rfl
          simp [Fin.ext_iff, Fin.val_add, Nat.add_mod]
        have hprod : ∏ j : Fin n, (if j.val = 0 then 1 else Kashaev.mu N (a j) (b j)) =
            if ∀ j : Fin n, j.val ≠ 0 → a j = Equiv.addRight (1 : Fin N) (b j) then
              (-Kashaev.s N) ^ (n - 1) else 0 := by
          split_ifs with h
          · rw [← mul_prod_erase univ _ (mem_univ (⟨0, hn⟩ : Fin n)), if_pos rfl, one_mul,
              prod_congr rfl fun j hj => show (if j.val = 0 then 1 else Kashaev.mu N (a j) (b j)) =
                  -Kashaev.s N from by
                have hj0 : j.val ≠ 0 := fun e => (mem_erase.1 hj).1 (Fin.ext e)
                rw [if_neg hj0, hmu, if_pos (h j hj0)],
              prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
          · push Not at h
            obtain ⟨j, hj, hne⟩ := h
            exact prod_eq_zero (mem_univ j) (by rw [if_neg hj, hmu, if_neg hne])
        rw [hprod]
        split_ifs <;> ring

/-- The open operator of a braid whose closure is a knot, summed against a character. -/
theorem sum_chi_mul_oneTangle (w : List (Fin (n - 1) × Bool)) (hn : 0 < n)
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L₀) :
    ∑ i, ∑ l, chi N (residue i - residue l) *
        YangBaxter.oneTangle (Kashaev.rMatrix N) (Kashaev.rMatrix N)⁻¹ (Kashaev.mu N) n w i l =
      N * ((-Kashaev.s N) ^ YangBaxter.wordExponent w * Kashaev.invariant N n w) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hK := Kashaev.isKnotDiagram_closureDiagram_of_isClosure h
  obtain ⟨c, hs⟩ : ∃ c : ℂ, YangBaxter.oneTangle (Kashaev.rMatrix N) (Kashaev.rMatrix N)⁻¹
      (Kashaev.mu N) (m + 1) w = c • (1 : Matrix (Fin N) (Fin N) ℂ) :=
    ⟨_, (Kashaev.oneTangle_eq_openTrace N w).trans
      (Canon.Kashaev.openTrace_eq_closureDiagram hK (Nat.pos_of_ne_zero (NeZero.ne N)))⟩
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hs0 : -Kashaev.s N ≠ 0 := neg_ne_zero.2 (Complex.exp_ne_zero _)
  have hc : (-Kashaev.s N) ^ YangBaxter.wordExponent w * Kashaev.invariant N (m + 1) w = c := by
    rw [Kashaev.invariant, hs, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
      mul_assoc, ← mul_assoc, ← zpow_add₀ hs0, add_neg_cancel, zpow_zero, one_mul, mul_comm c,
      inv_mul_cancel_left₀ hN0]
  simp [hc, hs, Matrix.one_apply, mul_comm]

/-- The contraction is a sum over states of the ends, one for each end. -/
theorem value_eq_sum_residue (hN : Odd N) {a : ℕ → ℝ} (ha : IsGeneric w a) :
    value w N a = ((N : ℂ) ^ (2 + 2 * w.length))⁻¹ * ∑ y : End w → Fin N,
      (∏ c, crossingSum a (fun p => residue (y p.1)) c) *
        ∏ e, edgeSum a (fun p => residue (y p.1)) e := by
  rw [value_eq_sum]
  refine congrArg (((N : ℂ) ^ (2 + 2 * w.length))⁻¹ * ·) ?_
  symm
  have hinj : Function.Injective fun (y : End w → Fin N) (p : End w × Bool) => residue (y p.1) :=
    fun y y' e => funext fun g => residue_bijective.1 (congrFun e (g, false))
  refine Fintype.sum_of_injective _ hinj _ _ ?_ ?_
  swap
  · intro y
    with_reducible rfl
  intro P hP
  by_cases hagree : ∀ g, P (g, false) = P (g, true)
  · refine absurd ⟨fun g => (residue_bijective.2 (P (g, false))).choose, funext ?_⟩ hP
    rintro ⟨g, s⟩
    refine ((residue_bijective.2 (P (g, false))).choose_spec).trans ?_
    cases s
    · rfl
    · exact hagree g
  · push Not at hagree
    obtain ⟨g, hg⟩ := hagree
    obtain ⟨e | e, rfl⟩ := endEquiv.surjective g <;>
    · refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ e) ?_)
      by_cases hc : isCut w e = true
      · rw [edgeSum_of_isCut hN ha P e hc, if_neg]
        simp_all [endEquiv]
      · rw [edgeSum_of_not_isCut hN ha P e (by simpa using hc), if_neg]
        simp_all [endEquiv]

/-- The parameters are generic near the end. -/
theorem eventually_isGeneric : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsGeneric w (degenerating ε) := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
  exact isGeneric_degenerating hε.1 hε.2

/-- The limit of a crossing. -/
theorem tendsto_crossingSum (hN : Odd N) (x : End w → ZMod N) (c : Fin w.length) :
    Tendsto (fun ε => crossingSum (degenerating ε) (fun p => x p.1) c) (𝓝[>] 0)
      (𝓝 ((N : ℂ) * chi N (half N * (x (c, false, false) + x (c, false, true) -
          x (c, true, false) - x (c, true, true)) + signShift c) *
        crossingEntry 1 (sgn w c) (x (c, false, false)) (x (c, false, true)) (x (c, true, false))
          (x (c, true, true)))) := by
  have hu := tendsto_ratio (N := N) (NeZero.ne N) (w := w) (.inl (c, false, false))
  have hG := ((continuous_geomMean (N := N)).tendsto 1).comp hu
  rw [geomMean_one] at hG
  have h := ((tendsto_const_nhds (x := (N : ℂ) * chi N (half N * (x (c, false, false) +
      x (c, false, true) - x (c, true, false) - x (c, true, true)) + signShift c))).mul
        (hG.pow 2)).mul
    ((continuousAt_crossingEntry (sgn w c) (x (c, false, false)) (x (c, false, true))
      (x (c, true, false)) (x (c, true, true))).tendsto.comp hu)
  rw [one_pow, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_isGeneric (w := w)] with ε hε
  exact (crossingSum_eq hN hε x c).symm

/-- The limit of an edge. -/
theorem tendsto_edgeSum (hN : Odd N) (x : End w → ZMod N) (e : Edge w) :
    Tendsto (fun ε => edgeSum (degenerating ε) (fun p => x p.1) e) (𝓝[>] 0)
      (𝓝 (if isCut w e then chi N (half N * (x (target w e) - x (source w e)))
        else if x (target w e) - x (source w e) = (if wraps w e then 1 else 0) then
          (N : ℂ) * chi N (half N * ((bif reversed w e then -1 else 1) *
            if wraps w e then 1 else 0))
        else 0)) := by
  have hu := tendsto_ratio (N := N) (NeZero.ne N) (w := w) (.inr (e, false))
  by_cases he : isCut w e = true
  · rw [if_pos he]
    have h := (hu.zpow₀ ((if reversed w e then (1 : ℤ) else -1) * ((N / 2 : ℕ) : ℤ))
      (Or.inl one_ne_zero)).mul_const (chi N (half N * (x (target w e) - x (source w e))))
    rw [one_zpow, one_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_isGeneric (w := w)] with ε hε
    rw [edgeSum_of_isCut hN hε _ _ he]
    exact (if_pos ⟨rfl, rfl⟩).symm
  · rw [if_neg he]
    set r : ZMod N := bif reversed w e then -1 else 1
    set d := x (target w e) - x (source w e)
    set k : ZMod N := if wraps w e then 1 else 0
    have h := (((tendsto_const_nhds (x := (N : ℂ))).mul
        ((hu.inv₀ one_ne_zero).pow (N / 2))).mul_const (chi N (half N * (r * d)))).mul
      ((continuousAt_pairFactor (r * (d - k))).tendsto.comp hu)
    rw [inv_one, one_pow, mul_one, pairFactor_one] at h
    have hr : r * r = 1 := by simp only [r]; cases reversed w e <;> simp
    have hiff : r * (d - k) = 0 ↔ d = k := ⟨fun h0 => sub_eq_zero.1 (by
      linear_combination r * h0 - (d - k) * hr), fun h0 => by rw [h0, sub_self, mul_zero]⟩
    convert h.congr' ?_ using 2
    · by_cases hd : d = k
      · rw [if_pos hd, if_pos (hiff.2 hd), mul_one, hd]
      · rw [if_neg hd, if_neg (mt hiff.1 hd), mul_zero]
    · filter_upwards [eventually_isGeneric (w := w)] with ε hε
      rw [edgeSum_of_not_isCut hN hε _ _ (by simpa using he)]
      exact (if_pos ⟨rfl, rfl⟩).symm

/-- **The limit by Kashaev's operator.** The limits of the local sums at the states of the ends
are, up to one root of unity, the terms of the operator of the word. -/
theorem exists_limit_eq (hN : Odd N) {e₀ : Edge w} (he₀ : isCut w e₀ = true)
    (huniq : ∀ e : Edge w, isCut w e = true → e = e₀) :
    ∃ Z : ℂ, Z ^ N = 1 ∧ ∀ y : End w → Fin N,
      Tendsto (fun ε => (∏ c, crossingSum (degenerating ε) (fun p => residue (y p.1)) c) *
        ∏ e, edgeSum (degenerating ε) (fun p => residue (y p.1)) e) (𝓝[>] 0)
      (𝓝 (Z * (N : ℂ) ^ (2 * w.length - 1) *
        if ∀ e : Edge w, isCut w e = false →
            y (source w e) = if wraps w e then Equiv.addRight (1 : Fin N) (y (target w e))
              else y (target w e) then
          chi N (residue (y (target w e₀)) - residue (y (source w e₀))) * ∏ c : Fin w.length,
            (bif sgn w c then Kashaev.rMatrix N else (Kashaev.rMatrix N)⁻¹)
              (y (c, false, false), y (c, false, true)) (y (c, true, false), y (c, true, true))
        else 0)) := by
  set r : Edge w → ZMod N := fun e => bif reversed w e then -1 else 1
  set k : Edge w → ZMod N := fun e => if wraps w e then 1 else 0
  refine ⟨chi N (half N * ∑ e ∈ univ.erase e₀, (r e + 1) * k e +
    ∑ c : Fin w.length, signShift c), chi_pow_card _, fun y => ?_⟩
  have hlim := (tendsto_finsetProd univ fun c _ =>
      tendsto_crossingSum hN (fun g => residue (y g)) c).mul
    (tendsto_finsetProd univ fun e _ => tendsto_edgeSum hN (fun g => residue (y g)) e)
  convert hlim using 2
  have hcut : ∀ e ∈ univ.erase e₀, isCut w e = false := fun e he =>
    Bool.eq_false_iff.2 fun h => (mem_erase.1 he).1 (huniq e h)
  have hd : ∀ e, (y (source w e) = if wraps w e then Equiv.addRight (1 : Fin N) (y (target w e))
      else y (target w e)) ↔ residue (y (target w e)) - residue (y (source w e)) = k e := fun e => by
    rw [← residue_bijective.1.eq_iff]
    cases hwr : wraps w e <;>
      simp only [k, hwr, Bool.false_eq_true, if_false, if_true, Equiv.coe_addRight,
        residue_add_one] <;>
      constructor <;> intro h' <;> linear_combination -h'
  rw [← mul_prod_erase univ _ (mem_univ e₀), if_pos he₀]
  by_cases hy : ∀ e : Edge w, isCut w e = false →
      y (source w e) = if wraps w e then Equiv.addRight (1 : Fin N) (y (target w e))
        else y (target w e)
  swap
  · rw [if_neg hy, mul_zero]
    push Not at hy
    obtain ⟨e, he, hne⟩ := hy
    refine (mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (prod_eq_zero (i := e)
      (mem_erase.2 ⟨fun e' => by simp [e', he₀] at he, mem_univ _⟩) ?_))).symm
    rw [if_neg (by simp [he]), if_neg]
    exact fun h => hne ((hd e).2 h)
  rw [if_pos hy]
  have he : ∀ e ∈ univ.erase e₀, residue (y (target w e)) - residue (y (source w e)) = k e :=
    fun e he => (hd e).1 (hy e (hcut e he))
  rw [prod_congr rfl fun e he' => (if_neg (by simp [hcut e he'])).trans (if_pos (he e he')),
    prod_mul_distrib (s := univ.erase e₀), prod_const (s := univ.erase e₀), card_erase_of_mem (mem_univ _), card_univ,
    show Fintype.card (Edge w) = 2 * w.length by simp [mul_comm]]
  simp only [rMatrix_entry_eq, prod_mul_distrib]
  set x : End w → ZMod N := fun g => residue (y g)
  set E := ∏ c : Fin w.length, crossingEntry 1 (sgn w c) (x (c, false, false)) (x (c, false, true))
    (x (c, true, false)) (x (c, true, true))
  have hph : (∏ c : Fin w.length, chi N (half N * (x (c, false, false) + x (c, false, true) -
        x (c, true, false) - x (c, true, true)) + signShift c)) *
      (chi N (half N * (x (target w e₀) - x (source w e₀))) *
        ∏ e ∈ univ.erase e₀, chi N (half N * (r e * k e))) =
      chi N (half N * ∑ e ∈ univ.erase e₀, (r e + 1) * k e + ∑ c : Fin w.length, signShift c) *
        chi N (x (target w e₀) - x (source w e₀)) := by
    simp only [← chi_sum, ← AddChar.map_add_eq_mul]
    congr 1
    rw [sum_add_distrib, ← mul_sum, sum_gauge, ← add_sum_erase univ _ (mem_univ e₀),
      sum_congr rfl he, ← mul_sum]
    simp only [add_mul, one_mul, sum_add_distrib]
    linear_combination (x (target w e₀) - x (source w e₀)) * half_mul_two hN
  linear_combination ((∏ _c : Fin w.length, (N : ℂ)) * (N : ℂ) ^ (2 * w.length - 1) * E) * hph.symm

/-- **The limit of the contraction.** As the parameters of the poles come together the `N`-th
power of `N ^ 2` times the contraction tends to that of Kashaev's invariant. -/
theorem tendsto_pow_value (hN : Odd N) (hn : 2 ≤ n) (w : List (Fin (n - 1) × Bool))
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L₀) :
    Tendsto (fun ε => ((N : ℂ) ^ 2 * value w N (degenerating ε)) ^ N) (𝓝[>] 0)
      (𝓝 (Kashaev.invariant N n w ^ N)) := by
  have hall : ∀ s < n, ∃ h : End w, slot w h = s := fun s hs =>
    exists_slot_eq hn (ColoredJones.isCycleOn_of_isClosure w L₀ h).2 hs
  obtain ⟨e₀, he₀, huniq⟩ := existsUnique_isCut (hall 0 (by omega))
  obtain ⟨Z, hZ, hT⟩ := exists_limit_eq hN he₀ huniq
  have hlim := ((tendsto_const_nhds (x := ((N : ℂ) ^ (2 + 2 * w.length))⁻¹)).mul
    (tendsto_finsetSum univ fun y _ => hT y)).congr'
      ((eventually_isGeneric (w := w)).mono fun ε hε => (value_eq_sum_residue hN hε).symm)
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hs : (-Kashaev.s N) ^ N = 1 := by
    rw [hN.neg_pow, Kashaev.s, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hN0, Complex.exp_pi_mul_I]
    ring
  have hs0 : (-Kashaev.s N) ^ (n - 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 (Complex.exp_ne_zero _))
  have hsum := (inv_mul_cancel_left₀ hs0 _).symm.trans (congrArg (((-Kashaev.s N) ^ (n - 1))⁻¹ * ·)
    ((sum_states_eq_oneTangle (N := N) (by omega) hall he₀).trans
      (sum_chi_mul_oneTangle w (by omega) h)))
  rw [← mul_sum, hsum] at hlim
  have hL : 2 + 2 * w.length = 2 + (2 * w.length - 1) + 1 := by
    have := e₀.1.pos; omega
  convert ((tendsto_const_nhds (x := (N : ℂ) ^ 2)).mul hlim).pow N using 2
  rw [show ((N : ℂ) ^ 2 * (((N : ℂ) ^ (2 + 2 * w.length))⁻¹ * (Z * (N : ℂ) ^ (2 * w.length - 1) *
      (((-Kashaev.s N) ^ (n - 1))⁻¹ *
        (N * ((-Kashaev.s N) ^ YangBaxter.wordExponent w * Kashaev.invariant N n w)))))) =
      Z * ((-Kashaev.s N) ^ (n - 1))⁻¹ * (-Kashaev.s N) ^ YangBaxter.wordExponent w *
        Kashaev.invariant N n w by rw [hL, pow_succ, pow_add]; field_simp; ring,
    mul_pow, mul_pow, mul_pow, inv_pow, ← pow_mul, mul_comm (n - 1), pow_mul, hs, hZ,
    ← zpow_natCast ((-Kashaev.s N) ^ YangBaxter.wordExponent w) N, ← zpow_mul,
    mul_comm (YangBaxter.wordExponent w), zpow_mul, zpow_natCast, hs]
  simp

end QuantumHyperbolic.BraidComplex

end
