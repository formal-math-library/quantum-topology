import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.GridClosure
import Canon.Other.Proofs.Lemmas.Knot.Satellite.PatternLink
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CableFormula.TorusWord
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Order.IntermediateValue

/-!
# The row of positive crossings as a pattern

The closed row `σ₁ ⋯ σ_{q-1}` is one point running through a closed curve in the plane, the
translates by multiples of `1 / q` of its time keeping apart. Through such curves it is deformed
to the uniform motion round the circle: the point descends for the time `(q - 1) / q` above the
axis and ascends below it.

## Main definitions

* `Canon.StrandSystem.pattern`: the motion of one point, as a pattern.
* `Canon.SatelliteClosure.rowSystem`: the closed row.
* `Canon.SatelliteClosure.moebiusPattern`: uniform motion carried by a Möbius map of the disc.

## Main results

* `Canon.SatelliteClosure.isSeparatedPattern_rowFamily`: from the row to a moved circle.
* `Canon.SatelliteClosure.isSeparatedPattern_moebiusPattern`: moved circles are separated.
-/

noncomputable section

open Set Function
open scoped ContDiff Real
open Real (smoothTransition)
open Canon.BraidWord (layerBump layerBump_outside)

namespace Canon

namespace StrandSystem

variable {q : ℕ} (P : StrandSystem q)

/-- The position of one point, the time running `q` times as fast, as a complex number. -/
def pattern (i : Fin q) (t : ℝ) : ℂ := Complex.equivRealProdCLM.symm (P.point i (q * t))

lemma contDiff_pattern (i : Fin q) : ContDiff ℝ ∞ (P.pattern i) :=
  Complex.equivRealProdCLM.symm.contDiff.comp ((P.contDiff i).comp (by fun_prop))

/-- When the points form one cycle the motion of each is a separated pattern. -/
theorem isSeparatedPattern_pattern {i : Fin q} (hi : minimalPeriod P.perm i = q) :
    IsSeparatedPattern q (P.pattern i) := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast i.pos.ne'
  refine ⟨fun t => ?_, fun t k e => ?_⟩
  · have h : (P.perm ^ q) i = i := by
      rw [← Equiv.Perm.iterate_eq_pow]
      exact (congrArg (fun k => P.perm^[k] i) hi).symm.trans iterate_minimalPeriod
    simp only [pattern, mul_add, mul_one, P.point_add_natCast, h]
  · simp only [pattern, EmbeddingLike.apply_eq_iff_eq, mul_add, mul_div_cancel₀ _ hq,
      P.point_add_intCast] at e
    have h := P.injective _ e
    have hp : IsPeriodicPt P.perm k.natAbs i := by
      rw [IsPeriodicPt, IsFixedPt, Equiv.Perm.iterate_eq_pow]
      rcases k.natAbs_eq with e | e <;> rw [e] at h
      · rwa [zpow_natCast] at h
      · rw [zpow_neg, zpow_natCast, Equiv.Perm.inv_eq_iff_eq] at h
        exact h.symm
    refine Int.natCast_dvd.2 ?_
    rw [← hi]
    exact hp.minimalPeriod_dvd

end StrandSystem

namespace SatelliteClosure

open BraidGroup BraidWord CableFormula StrandSystem

/-- The real part of a point of the plane. -/
lemma re_equivRealProdCLM_symm (v : ℝ × ℝ) : (Complex.equivRealProdCLM.symm v).re = v.1 := rfl

/-- The imaginary part of a point of the plane. -/
lemma im_equivRealProdCLM_symm (v : ℝ × ℝ) : (Complex.equivRealProdCLM.symm v).im = v.2 := rfl

/-- The strands of a row: those passed move back by one in front, the moving one stays behind. -/
lemma track_rowLetters {N : ℕ} : ∀ (b o : ℕ) (_hb : o + b < N) (p : Fin N) (u : ℝ),
    (o < (p : ℕ) → (p : ℕ) ≤ o + b →
      (track (toWord N ((rowLetters b).map fun i => (o + i, true)))).point p u =
        ((p : ℝ) + 1 - smoothTransition (u - ((p : ℝ) - o - 1)),
          layerBump (u - ((p : ℝ) - o - 1)) / 2)) ∧
      ((p : ℕ) < o ∨ o + b < (p : ℕ) →
        (track (toWord N ((rowLetters b).map fun i => (o + i, true)))).point p u = base p) ∧
      ((p : ℕ) = o →
        ((track (toWord N ((rowLetters b).map fun i => (o + i, true)))).point p u).2 ≤ 0)
  | 0, o, _, p, u => by
    refine ⟨fun h h' => absurd h' (by omega), fun _ => ?_, fun _ => ?_⟩ <;>
      simp [rowLetters, toWord, track, strandX, strandY, base]
  | b + 1, o, hb, p, u => by
    have e : (rowLetters (b + 1)).map (fun i => (o + i, true)) =
        (o, true) :: (rowLetters b).map fun i => (o + 1 + i, true) := by
      simp [rowLetters, List.range_succ_eq_map, Function.comp_def]
      intro a _
      omega
    have ih := track_rowLetters b (o + 1) (by omega : o + 1 + b < N)
    rw [e, toWord, List.filterMap_cons]
    simp only [dif_pos (show o < N - 1 by omega)]
    rw [← toWord]
    set w := toWord N ((rowLetters b).map fun i => (o + 1 + i, true))
    set l : Fin (N - 1) := ⟨o, by omega⟩
    have hl : (BraidGroup.left l : ℕ) = o := rfl
    have hr : (BraidGroup.right l : ℕ) = o + 1 := rfl
    simp only [track, strandX, strandY, Prod.mk.injEq] at ih ⊢
    refine ⟨fun h h' => ?_, fun h => ?_, fun h => ?_⟩
    · have h0 : p ≠ BraidGroup.left l := fun e => by rw [e, hl] at h; omega
      rw [if_neg h0]
      rcases (show o + 1 ≤ (p : ℕ) from h).eq_or_lt with h1 | h1
      · obtain rfl : p = BraidGroup.right l := Fin.ext (h1.symm.trans hr.symm)
        obtain ⟨ex, ey⟩ := (Prod.mk.inj (((ih (BraidGroup.left l) (u - 1)).2.1
          (Or.inl (by omega))).trans (by simp [base] : base (BraidGroup.left l) =
            (((BraidGroup.left l : ℕ) : ℝ) + 1, 0))))
        simp only [Equiv.swap_apply_right, if_true, ex, neg_eq_zero.1 ey, hl, hr]
        push_cast
        constructor <;> ring_nf
      · have h2 : p ≠ BraidGroup.right l := fun e => by rw [e, hr] at h1; omega
        rw [Equiv.swap_apply_of_ne_of_ne h0 h2, if_neg h2]
        obtain ⟨ex, ey⟩ := (ih p (u - 1)).1 h1 (by omega)
        rw [ex, neg_eq_iff_eq_neg.1 ey]
        push_cast
        constructor <;> ring_nf
    · have h0 : p ≠ BraidGroup.left l := fun e => by rw [e, hl] at h; omega
      have h2 : p ≠ BraidGroup.right l := fun e => by rw [e, hr] at h; omega
      obtain ⟨ex, ey⟩ := Prod.mk.inj (((ih p (u - 1)).2.1
        (by rcases h with h | h <;> [left; right] <;> omega)).trans
          (by simp [base] : base p = ((p : ℝ) + 1, 0)))
      rw [if_neg h0, if_neg h2, Equiv.swap_apply_of_ne_of_ne h0 h2]
      simp [base, ex, neg_eq_zero.1 ey]
    · obtain rfl : p = BraidGroup.left l := Fin.ext (h.trans hl.symm)
      have := (ih (BraidGroup.right l) (u - 1)).2.2 hr
      simp only [Equiv.swap_apply_left, if_true]
      have hb : 0 ≤ layerBump u :=
        mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)
      linarith

/-- The word of one row on `q` strands. -/
abbrev rowWord (q : ℕ) : BraidWord q := toWord q ((rowLetters (q - 1)).map fun i => (i, true))

lemma length_rowWord (q : ℕ) : (rowWord q).length = q - 1 := by
  rw [← List.length_map (as := rowWord q) (f := Prod.map Fin.val id)]
  show (natLetters (rowWord q)).length = _
  rw [rowWord, natLetters_toWord]
  · simp [rowLetters]
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    simp [rowLetters] at hi
    simp only
    omega

lemma track_rowWord {q : ℕ} {p : Fin q} (hp : 0 < (p : ℕ)) (u : ℝ) :
    (track (rowWord q)).point p u =
      ((p : ℝ) + 1 - smoothTransition (u - ((p : ℝ) - 1)), layerBump (u - ((p : ℝ) - 1)) / 2) := by
  simpa [rowWord] using
    (track_rowLetters (q - 1) 0 (by omega : 0 + (q - 1) < q) p u).1 hp (by omega)

lemma track_rowWord_zero_snd {q : ℕ} {p : Fin q} (hp : (p : ℕ) = 0) (u : ℝ) :
    ((track (rowWord q)).point p u).2 ≤ 0 := by
  simpa [rowWord] using (track_rowLetters (q - 1) 0 (by omega : 0 + (q - 1) < q) p u).2.2 hp

variable {q : ℕ}

lemma rowPeriod_pos (hq : 2 ≤ q) : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by
  exact_mod_cast (by omega : 0 < q - 1)

/-- The closed row, one crossing to each `1 / (q - 1)` of a unit of time. -/
def rowSystem (hq : 2 ≤ q) : StrandSystem q :=
  (track (rowWord q)).close ((q - 1 : ℕ) : ℝ)
    (show ((rowWord q).length : ℝ) ≤ _ by rw [length_rowWord]) (rowPeriod_pos hq)

/-- The last position. -/
def lastPos (hq : 2 ≤ q) : Fin q := ⟨q - 1, by omega⟩

variable (hq : 2 ≤ q)

include hq in
lemma val_perm_rowSystem {p : Fin q} (hp : 0 < (p : ℕ)) :
    ((rowSystem hq).perm p : ℕ) = p - 1 := by
  have h := (track (rowWord q)).after p ((q - 1 : ℕ) : ℝ)
    (show ((rowWord q).length : ℝ) ≤ _ by rw [length_rowWord])
  rw [track_rowWord hp, base, smoothTransition.one_of_one_le, Prod.mk.injEq] at h
  · have : (((track (rowWord q)).perm p : ℕ) : ℝ) + 1 = (p : ℕ) := by linarith [h.1]
    have : ((track (rowWord q)).perm p : ℕ) + 1 = (p : ℕ) := by exact_mod_cast this
    show ((track (rowWord q)).perm p : ℕ) = _
    omega
  · have : ((p : ℕ) : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : (p : ℕ) ≤ q - 1)
    linarith

include hq in
lemma perm_rowSystem_pow : ∀ {k : ℕ}, k ≤ q - 1 →
    (((rowSystem hq).perm ^ k) (lastPos hq) : ℕ) = q - 1 - k
  | 0, _ => rfl
  | k + 1, hk => by
    rw [pow_succ', Equiv.Perm.mul_apply, val_perm_rowSystem hq
      (by rw [perm_rowSystem_pow (by omega)]; omega), perm_rowSystem_pow (by omega)]
    omega

include hq in
lemma minimalPeriod_rowSystem : minimalPeriod (rowSystem hq).perm (lastPos hq) = q := by
  set σ := (rowSystem hq).perm with hσ
  have h0 : (((σ ^ q) (lastPos hq)) : ℕ) = q - 1 := by
    rw [show σ ^ q = σ * σ ^ (q - 1) by rw [← pow_succ']; congr 1; omega, Equiv.Perm.mul_apply]
    by_contra hne
    have hz : ((σ ^ (q - 1)) (lastPos hq) : ℕ) = 0 := by
      rw [hσ, perm_rowSystem_pow hq le_rfl]; omega
    set r := σ ((σ ^ (q - 1)) (lastPos hq))
    have hr := r.isLt
    have e : σ ⟨(r : ℕ) + 1, by omega⟩ = r :=
      Fin.ext ((val_perm_rowSystem hq (by simp)).trans (by simp))
    have := congrArg Fin.val (σ.injective e)
    rw [hz] at this
    simp at this
  refine le_antisymm (IsPeriodicPt.minimalPeriod_le (by omega) ?_) ?_
  · rw [IsPeriodicPt, IsFixedPt, Equiv.Perm.iterate_eq_pow]
    exact Fin.ext (by rw [h0]; rfl)
  · by_contra! hlt
    have hp : 0 < minimalPeriod σ (lastPos hq) :=
      minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts _)
    have := perm_rowSystem_pow hq (k := minimalPeriod σ (lastPos hq)) (by omega)
    rw [← hσ, ← Equiv.Perm.iterate_eq_pow, iterate_minimalPeriod] at this
    simp only [lastPos] at this hlt hp
    omega

include hq in
/-- The pattern of the row at a time written as a number of turns and a rest. -/
lemma rowPattern_eq {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    ∃ (k : ℕ) (i : Fin q) (s : ℝ), 0 ≤ s ∧ s < 1 ∧ (q : ℝ) * t = k + s ∧ k ≤ q - 1 ∧
      (i : ℕ) = q - 1 - k ∧ (rowSystem hq).pattern (lastPos hq) t =
        Complex.equivRealProdCLM.symm ((track (rowWord q)).point i (s * (q - 1 : ℕ))) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  set k := ⌊(q : ℝ) * t⌋₊ with hkdef
  have hk : k < q := (Nat.floor_lt (by positivity)).2 (by nlinarith)
  have hfr : Int.fract ((q : ℝ) * t) = (q : ℝ) * t - k := by
    rw [Int.fract, ← Int.natCast_floor_eq_floor (by positivity), hkdef]
    simp
  refine ⟨k, ((rowSystem hq).perm ^ k) (lastPos hq), Int.fract ((q : ℝ) * t), Int.fract_nonneg _,
    Int.fract_lt_one _, by rw [hfr]; ring, by omega, perm_rowSystem_pow hq (by omega), ?_⟩
  show Complex.equivRealProdCLM.symm (repeatPoint _ _ _ _) = _
  rw [repeatPoint, ← Int.natCast_floor_eq_floor (by positivity), zpow_natCast]
  rfl

include hq in
/-- While the point descends it is above the axis. -/
lemma im_rowPattern_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : (q : ℝ) * t < (q - 1 : ℕ)) :
    0 ≤ ((rowSystem hq).pattern (lastPos hq) t).im := by
  have hc : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  obtain ⟨k, i, s, hs0, -, hks, -, hi, e⟩ := rowPattern_eq hq h0 (by nlinarith)
  have : k < q - 1 := by exact_mod_cast (by linarith : (k : ℝ) < (q - 1 : ℕ))
  rw [e, track_rowWord (by omega), im_equivRealProdCLM_symm]
  exact div_nonneg (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)) two_pos.le

include hq in
/-- While the point ascends it is below the axis. -/
lemma im_rowPattern_nonpos {t : ℝ} (h0 : ((q - 1 : ℕ) : ℝ) ≤ q * t) (h1 : t < 1) :
    ((rowSystem hq).pattern (lastPos hq) t).im ≤ 0 := by
  have ht : 0 ≤ t := nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans h0) (by positivity)
  obtain ⟨k, i, s, -, hs1, hks, hk, hi, e⟩ := rowPattern_eq hq ht h1
  have : q - 1 ≤ k := by
    have : ((q - 1 : ℕ) : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_lt.1 this
    omega
  rw [e, im_equivRealProdCLM_symm]
  exact track_rowWord_zero_snd (p := i) (by omega) (s * (q - 1 : ℕ))

include hq in
/-- While the point descends, later translates are further on. -/
lemma re_rowPattern_lt {t t' : ℝ} (h0 : 0 ≤ t) (htt : t < t') (h1 : (q : ℝ) * t' ≤ (q - 1 : ℕ))
    {d : ℕ} (hd : (q : ℝ) * t' = q * t + d) :
    ((rowSystem hq).pattern (lastPos hq) t').re < ((rowSystem hq).pattern (lastPos hq) t).re := by
  have hc : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have ht1 : t' < 1 := by nlinarith
  obtain ⟨k, i, s, hs0, hs1, hks, -, hi, e⟩ := rowPattern_eq hq h0 (htt.trans ht1)
  obtain ⟨k', i', s', hs0', hs1', hks', -, hi', e'⟩ := rowPattern_eq hq (h0.trans htt.le) ht1
  obtain ⟨hk, rfl⟩ : k' = k + d ∧ s' = s := by
    have hz : |((k' : ℤ) - k - d : ℤ)| < 1 := by
      have : |(((k' : ℤ) - k - d : ℤ) : ℝ)| < 1 := by
        push_cast; rw [abs_lt]; constructor <;> linarith
      exact_mod_cast this
    have : (k' : ℤ) = k + d := by
      have := Int.abs_lt_one_iff.1 hz
      omega
    have hk : k' = k + d := by exact_mod_cast this
    refine ⟨hk, ?_⟩
    rw [hk] at hks'
    push_cast at hks'
    linarith
  have hd0 : 0 < d := by
    have : (0 : ℝ) < d := by nlinarith
    exact_mod_cast this
  have hk1 : (k' : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by linarith
  have hk1 : k' ≤ q - 1 := by exact_mod_cast hk1
  have hii : ((i' : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast (by omega : (i' : ℕ) + 1 ≤ i)
  rw [e, e', re_equivRealProdCLM_symm, re_equivRealProdCLM_symm, track_rowWord (p := i) (by omega)]
  rcases Nat.eq_zero_or_pos (i' : ℕ) with h | h
  · have hs : s' = 0 := by
      have : k' = q - 1 := by omega
      rw [this] at hks'
      linarith
    rw [hs, zero_mul, Track.before _ _ _ le_rfl, base]
    have := smoothTransition.zero_of_nonpos
      (x := (0 : ℝ) - (((i : ℕ) : ℝ) - 1)) (by linarith [hii, (by positivity : (0 : ℝ) ≤ (i' : ℕ))])
    simp only [this]
    linarith
  · rw [track_rowWord h]
    have := smoothTransition.monotone
      (show s' * ((q - 1 : ℕ) : ℝ) - (((i : ℕ) : ℝ) - 1) ≤
        s' * ((q - 1 : ℕ) : ℝ) - (((i' : ℕ) : ℝ) - 1) by linarith)
    simp only
    linarith

/-- Uniform motion round the circle carried by the Möbius map of the disc that moves `c` to the
centre, then turned by a quarter. -/
def moebiusPattern (c φ : ℝ) (t : ℝ) : ℂ :=
  Complex.I * ((Complex.exp (2 * π * (t - φ) * Complex.I) - c) /
    (1 - c * Complex.exp (2 * π * (t - φ) * Complex.I)))

lemma moebius_denom_ne_zero {c : ℝ} (hc : |c| < 1) (x : ℝ) :
    (1 : ℂ) - c * Complex.exp (x * Complex.I) ≠ 0 := by
  intro h
  have := congrArg (‖·‖) (sub_eq_zero.1 h)
  simp [Complex.norm_exp_ofReal_mul_I] at this
  linarith

/-- A smooth family of moved circles. -/
lemma contDiff_moebiusPattern {c φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (hφ : ContDiff ℝ ∞ φ)
    (h1 : ∀ u, |c u| < 1) : ContDiff ℝ ∞ fun y : ℝ × ℝ => moebiusPattern (c y.1) (φ y.1) y.2 := by
  have hc' : ContDiff ℝ ∞ fun y : ℝ × ℝ => ((c y.1 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (hc.comp contDiff_fst)
  have he : ContDiff ℝ ∞ fun y : ℝ × ℝ =>
      Complex.exp (2 * π * (y.2 - φ y.1) * Complex.I) := by
    have h : ContDiff ℝ ∞ fun y : ℝ × ℝ => (((2 * π * (y.2 - φ y.1) : ℝ)) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_snd.sub (hφ.comp contDiff_fst)))
    have h' := Complex.contDiff_exp.comp (𝕜 := ℝ) (h.mul (contDiff_const (c := Complex.I)))
    simpa [comp_def] using h'
  simp only [moebiusPattern, div_eq_mul_inv]
  refine contDiff_const.mul ((he.sub hc').mul ((contDiff_const.sub (hc'.mul he)).inv fun y => ?_))
  have := moebius_denom_ne_zero (h1 y.1) (2 * π * (y.2 - φ y.1))
  simpa using this

/-- The parts of a moved circle. -/
lemma moebiusPattern_parts {c : ℝ} (hc : |c| < 1) (φ t : ℝ) :
    ∃ N : ℝ, 0 < N ∧
      (moebiusPattern c φ t).re = -((1 - c ^ 2) * Real.sin (2 * π * (t - φ))) / N ∧
      (moebiusPattern c φ t).im = ((1 + c ^ 2) * Real.cos (2 * π * (t - φ)) - 2 * c) / N := by
  set x := 2 * π * (t - φ) with hx
  have h := moebius_denom_ne_zero hc x
  refine ⟨Complex.normSq (1 - c * Complex.exp (x * Complex.I)), Complex.normSq_pos.2 h, ?_, ?_⟩
  all_goals
    simp only [moebiusPattern, show (2 * (π : ℂ) * (t - φ)) = ((x : ℝ) : ℂ) by simp [hx],
      Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.I_re, Complex.I_im]
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    generalize (Complex.normSq (1 - c * Complex.exp (x * Complex.I))) = N
  · ring
  · linear_combination (-c / N) * Real.sin_sq_add_cos_sq x

/-- A moved circle passes through each point once in a period. -/
theorem moebiusPattern_injective {c : ℝ} (hc : |c| < 1) (φ : ℝ) {t t' : ℝ}
    (e : moebiusPattern c φ t = moebiusPattern c φ t') : ∃ k : ℤ, t' = t + k := by
  simp only [moebiusPattern] at e
  have h := moebius_denom_ne_zero hc (2 * π * (t - φ))
  have h' := moebius_denom_ne_zero hc (2 * π * (t' - φ))
  push_cast at h h'
  have e := mul_left_cancel₀ Complex.I_ne_zero e
  rw [div_eq_div_iff h h'] at e
  have hne : (1 : ℂ) - (c : ℂ) ^ 2 ≠ 0 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Ne,
      Complex.ofReal_eq_zero]
    have := (sq_lt_one_iff_abs_lt_one c).2 hc
    linarith
  have hz : Complex.exp (2 * π * (t - φ) * Complex.I) =
      Complex.exp (2 * π * (t' - φ) * Complex.I) :=
    mul_left_cancel₀ hne (by linear_combination e)
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hz
  refine ⟨-k, ?_⟩
  have hk' := congrArg Complex.im hk
  simp at hk'
  push_cast
  have : (2 * π) * (t' - (t - k)) = 0 := by linear_combination -hk'
  linarith [(mul_eq_zero.1 this).resolve_left (by positivity)]

/-- Moved circles are separated patterns. -/
theorem isSeparatedPattern_moebiusPattern {q : ℕ} (hq : 0 < q) {c : ℝ} (hc : |c| < 1) (φ : ℝ) :
    IsSeparatedPattern q (moebiusPattern c φ) := by
  refine .of_injective (fun t => ?_) (fun t t' => moebiusPattern_injective hc φ) hq
  simp only [moebiusPattern]
  push_cast
  rw [show 2 * (π : ℂ) * ((t : ℂ) + 1 - φ) * Complex.I =
    2 * π * (t - φ) * Complex.I + 2 * π * Complex.I by ring, Complex.exp_add,
    Complex.exp_two_pi_mul_I, mul_one]

/-- The centre whose moved circle crosses the axis at the ends of the row's descent. -/
def rowCentre (q : ℕ) : ℝ :=
  Real.cos (π * (((q - 1 : ℕ) : ℝ) / q)) / (1 + Real.sin (π * (((q - 1 : ℕ) : ℝ) / q)))

include hq in
lemma rowRatio_mem : ((q - 1 : ℕ) : ℝ) / q ∈ Ioo (0 : ℝ) 1 := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  refine ⟨div_pos (rowPeriod_pos hq) hqpos, (div_lt_one hqpos).2 ?_⟩
  exact_mod_cast (by omega : q - 1 < q)

include hq in
lemma rowCentre_spec : |rowCentre q| < 1 ∧
    2 * rowCentre q = (1 + rowCentre q ^ 2) * Real.cos (π * (((q - 1 : ℕ) : ℝ) / q)) := by
  obtain ⟨h0, h1⟩ := rowRatio_mem hq
  set a := ((q - 1 : ℕ) : ℝ) / q with ha
  have hs : 0 < Real.sin (π * a) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by nlinarith [Real.pi_pos])
  have hd : 0 < 1 + Real.sin (π * a) := by linarith
  have hsq := Real.sin_sq_add_cos_sq (π * a)
  refine ⟨?_, ?_⟩
  · rw [rowCentre, abs_div, abs_of_pos hd, div_lt_one hd]
    exact (Real.abs_cos_le_one _).trans_lt (by linarith)
  · simp only [rowCentre, ← ha]
    set C := Real.cos (π * a)
    set S := Real.sin (π * a)
    field_simp
    linear_combination (-C) * hsq

include hq in
/-- The circle of the row's centre is above the axis exactly during the descent. -/
lemma im_moebiusPattern_sign {t : ℝ} :
    (0 < t → t < ((q - 1 : ℕ) : ℝ) / q →
      0 < (moebiusPattern (rowCentre q) (((q - 1 : ℕ) : ℝ) / q / 2) t).im) ∧
    (((q - 1 : ℕ) : ℝ) / q < t → t < 1 →
      (moebiusPattern (rowCentre q) (((q - 1 : ℕ) : ℝ) / q / 2) t).im < 0) := by
  obtain ⟨h0, h1⟩ := rowRatio_mem hq
  set a := ((q - 1 : ℕ) : ℝ) / q with ha
  obtain ⟨hc, hspec⟩ := rowCentre_spec hq
  obtain ⟨N, hN, -, him⟩ := moebiusPattern_parts hc (a / 2) t
  have hπ := Real.pi_pos
  rw [him]
  refine ⟨fun ht0 ht1 => div_pos ?_ hN, fun ht0 ht1 => div_neg_of_neg_of_pos ?_ hN⟩
  · have hx : |2 * π * (t - a / 2)| < π * a := by rw [abs_lt]; constructor <;> nlinarith
    have := Real.strictAntiOn_cos ⟨abs_nonneg _, by nlinarith⟩ ⟨by positivity, by nlinarith⟩ hx
    rw [Real.cos_abs, ← ha] at *
    nlinarith [sq_nonneg (rowCentre q)]
  · have hlt : Real.cos (2 * π * (t - a / 2)) < Real.cos (π * a) := by
      rcases le_or_gt (2 * π * (t - a / 2)) π with h | h
      · exact Real.strictAntiOn_cos ⟨by positivity, by nlinarith⟩ ⟨by nlinarith, h⟩ (by nlinarith)
      · rw [← Real.cos_two_pi_sub (2 * π * (t - a / 2))]
        exact Real.strictAntiOn_cos ⟨by positivity, by nlinarith⟩ ⟨by nlinarith, by linarith⟩
          (by nlinarith)
    nlinarith [sq_nonneg (rowCentre q)]

/-- Moved circles stay on the circle. -/
lemma norm_moebiusPattern {c : ℝ} (hc : |c| < 1) (φ t : ℝ) : ‖moebiusPattern c φ t‖ = 1 := by
  set x := 2 * π * (t - φ) with hx
  simp only [moebiusPattern, show (2 * (π : ℂ) * ((t : ℂ) - (φ : ℂ))) = ((x : ℝ) : ℂ) by simp [hx]]
  have h := moebius_denom_ne_zero hc x
  rw [norm_mul, Complex.norm_I, one_mul, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 h),
    ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  linear_combination (1 - c ^ 2) * Real.sin_sq_add_cos_sq x

/-- A moved circle is drawn smoothly. -/
lemma continuous_moebiusPattern {c : ℝ} (hc : |c| < 1) (φ : ℝ) :
    Continuous (moebiusPattern c φ) := by
  have h := (contDiff_moebiusPattern (c := fun _ => c) (φ := fun _ => φ) contDiff_const
    contDiff_const fun _ => hc).continuous
  exact h.comp (f := fun t : ℝ => ((0 : ℝ), t)) (by fun_prop)

include hq in
/-- During the descent the circle of the row's centre moves on strictly. -/
lemma strictAntiOn_re_moebiusPattern :
    StrictAntiOn (fun t => (moebiusPattern (rowCentre q) (((q - 1 : ℕ) : ℝ) / q / 2) t).re)
      (Icc 0 (((q - 1 : ℕ) : ℝ) / q)) := by
  obtain ⟨h0, h1⟩ := rowRatio_mem hq
  set a := ((q - 1 : ℕ) : ℝ) / q with ha
  obtain ⟨hc, hspec⟩ := rowCentre_spec hq
  have hcos : ∀ t ∈ Icc 0 a, 0 ≤ (moebiusPattern (rowCentre q) (a / 2) t).im := by
    intro t ht
    rcases ht.1.eq_or_lt with e | e
    · obtain ⟨N, -, -, him⟩ := moebiusPattern_parts hc (a / 2) t
      rw [him, ← e, show 2 * π * ((0 : ℝ) - a / 2) = -(π * a) by ring, Real.cos_neg, hspec,
        ha, sub_self, zero_div]
    rcases ht.2.eq_or_lt with e' | e'
    · obtain ⟨N, -, -, him⟩ := moebiusPattern_parts hc (a / 2) t
      rw [him, e', show 2 * π * (a - a / 2) = π * a by ring, hspec, ha, sub_self, zero_div]
    · exact ((im_moebiusPattern_sign hq).1 e e').le
  have hnorm := norm_moebiusPattern hc (a / 2)
  have hcont : Continuous fun t => (moebiusPattern (rowCentre q) (a / 2) t).re :=
    Complex.continuous_re.comp (continuous_moebiusPattern hc _)
  have hinj : InjOn (fun t => (moebiusPattern (rowCentre q) (a / 2) t).re) (Icc 0 a) := by
    intro t ht t' ht' e
    have hsq : ∀ s, (moebiusPattern (rowCentre q) (a / 2) s).re ^ 2 +
        (moebiusPattern (rowCentre q) (a / 2) s).im ^ 2 = 1 := fun s => by
      have := Complex.sq_norm (moebiusPattern (rowCentre q) (a / 2) s)
      rw [hnorm s, Complex.normSq_apply] at this
      linear_combination -this
    have e' : (moebiusPattern (rowCentre q) (a / 2) t).im =
        (moebiusPattern (rowCentre q) (a / 2) t').im :=
      (sq_eq_sq₀ (hcos t ht) (hcos t' ht')).1 (by
        have h2 := hsq t'
        simp only at e
        rw [← e] at h2
        linarith [hsq t])
    obtain ⟨k, hk⟩ := moebiusPattern_injective hc (a / 2) (Complex.ext e e')
    have hk1 : |(k : ℝ)| < 1 := by
      rw [abs_lt]; constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
    rw [Int.abs_lt_one_iff.1 (by exact_mod_cast hk1 : |k| < 1)] at hk
    simpa using hk.symm
  refine ContinuousOn.strictAntiOn_of_injOn_Icc h0.le ?_ hcont.continuousOn hinj
  obtain ⟨N, hN, hre, -⟩ := moebiusPattern_parts hc (a / 2) 0
  obtain ⟨N', hN', hre', -⟩ := moebiusPattern_parts hc (a / 2) a
  have hsin : 0 < Real.sin (π * a) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by nlinarith [Real.pi_pos])
  have hc2 := (sq_lt_one_iff_abs_lt_one (rowCentre q)).2 hc
  show (moebiusPattern _ _ a).re ≤ (moebiusPattern _ _ 0).re
  rw [hre, hre', show 2 * π * ((0 : ℝ) - a / 2) = -(π * a) by ring,
    show 2 * π * (a - a / 2) = π * a by ring, Real.sin_neg]
  refine le_trans (div_nonpos_of_nonpos_of_nonneg ?_ hN'.le) (div_nonneg ?_ hN.le) <;> nlinarith

include hq in
/-- The row deforms through separated patterns to the circle of its centre. -/
theorem isSeparatedPattern_rowFamily {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsSeparatedPattern q fun t => (1 - u) • (rowSystem hq).pattern (lastPos hq) t +
      u • moebiusPattern (rowCentre q) (((q - 1 : ℕ) : ℝ) / q / 2) t := by
  set a := ((q - 1 : ℕ) : ℝ) / q with ha
  set f := (rowSystem hq).pattern (lastPos hq)
  set g := moebiusPattern (rowCentre q) (a / 2)
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hf : IsSeparatedPattern q f :=
    StrandSystem.isSeparatedPattern_pattern _ (minimalPeriod_rowSystem hq)
  have hg : IsSeparatedPattern q g :=
    isSeparatedPattern_moebiusPattern (by omega) (rowCentre_spec hq).1 _
  rcases hu.1.eq_or_lt with rfl | hu0
  · simpa using hf
  have hper : Periodic (fun t => (1 - u) • f t + u • g t) 1 := fun t => by
    simp only [hf.periodic t, hg.periodic t]
  have hqa : (q : ℝ) * a = (q - 1 : ℕ) := by rw [ha]; field_simp
  -- two times in one period, whole multiples of `1 / q` apart
  have key : ∀ x x' : ℝ, 0 ≤ x → x < x' → x' < 1 → ∀ d : ℕ, (q : ℝ) * x' = q * x + d →
      (1 - u) • f x + u • g x ≠ (1 - u) • f x' + u • g x' := by
    intro x x' hx hxx hx1 d hd e
    rcases le_or_gt x' a with h | h
    · have h₁ := re_rowPattern_lt hq hx hxx (by rw [← hqa]; gcongr) hd
      have h₂ : (g x').re < (g x).re :=
        strictAntiOn_re_moebiusPattern hq ⟨hx, hxx.le.trans h⟩ ⟨hx.trans hxx.le, h⟩ hxx
      have := congrArg Complex.re e
      simp at this
      nlinarith [mul_pos hu0 (sub_pos.2 h₂), mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 h₁.le)]
    · have hd0 : 1 ≤ d := by
        have : (0 : ℝ) < d := by nlinarith
        exact_mod_cast this
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
      have hc : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have hxa : x < a := by nlinarith
      have hx0 : 0 < x := by
        refine hx.lt_of_ne fun e0 => ?_
        rw [← e0] at hd
        have : d < q := by exact_mod_cast (by nlinarith : (d : ℝ) < q)
        have : (d : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : d ≤ q - 1)
        nlinarith
      have h₁ := im_rowPattern_nonneg hq hx (by rw [← hqa]; gcongr)
      have h₂ := im_rowPattern_nonpos hq (by rw [← hqa]; gcongr) hx1
      have h₃ : 0 < (g x).im := (im_moebiusPattern_sign hq).1 hx0 hxa
      have h₄ : (g x').im < 0 := (im_moebiusPattern_sign hq).2 h hx1
      have := congrArg Complex.im e
      simp at this
      nlinarith [mul_pos hu0 (sub_pos.2 (h₄.trans h₃)),
        mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 (h₂.trans h₁))]
  refine ⟨hper, fun t k e => ?_⟩
  set x := Int.fract t
  set x' := Int.fract (t + k / q)
  have hfr : ∀ s, (fun t => (1 - u) • f t + u • g t) (Int.fract s) =
      (fun t => (1 - u) • f t + u • g t) s := fun s => by
    show (fun t => (1 - u) • f t + u • g t) (s - ⌊s⌋) = _
    simpa only [mul_one] using hper.sub_int_mul_eq (x := s) ⌊s⌋
  have he : (1 - u) • f x' + u • g x' = (1 - u) • f x + u • g x :=
    (hfr _).trans (e.trans (hfr _).symm)
  set j : ℤ := k + q * (⌊t⌋ - ⌊t + k / q⌋) with hj
  have hjx : (q : ℝ) * x' = q * x + j := by
    simp only [x, x', Int.fract, hj]
    push_cast
    field_simp
    ring
  rcases eq_or_ne j 0 with h | h
  · exact ⟨⌊t + k / q⌋ - ⌊t⌋, by rw [hj] at h; linarith⟩
  exfalso
  obtain ⟨d, hd | hd⟩ := j.eq_nat_or_neg <;> rw [hd] at hjx h <;> push_cast at hjx
  · have : (0 : ℝ) < d := by
      exact_mod_cast Nat.pos_of_ne_zero (by simpa using h)
    exact key x x' (Int.fract_nonneg _) (by nlinarith) (Int.fract_lt_one _) d hjx he.symm
  · have : (0 : ℝ) < d := by
      exact_mod_cast Nat.pos_of_ne_zero (by simpa using h)
    exact key x' x (Int.fract_nonneg _) (by nlinarith) (Int.fract_lt_one _) d (by linarith) he

end SatelliteClosure

end Canon
