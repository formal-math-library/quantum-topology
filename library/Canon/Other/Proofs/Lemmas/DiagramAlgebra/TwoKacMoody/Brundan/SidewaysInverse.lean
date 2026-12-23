import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Brundan.Sideways
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Brundan.ZigzagNeg

/-!
# The leftward sideways crossing

The crossing turned by the second cup and the second cap is the inverse of the comparison for
distinct colours, and minus the entry `crossInv` of the inverse comparison for a single colour.

## Main statements

* `Canon.TwoKacMoody.Brundan.cupL_mul_cross_mul_capL`: distinct colours.
* `Canon.TwoKacMoody.Brundan.cupL_mul_cross_mul_capL_self`: a single colour.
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
/-- The two boundaries of a generator have equal weights. -/
lemma seqWeight_target (R : RootDatum D X) (g : Generator I) :
    R.seqWeight g.target = R.seqWeight g.source := by
  cases g <;> simp [Generator.source, Generator.target, add_comm]

/-- A second cup moves below a generator on its left. -/
lemma el_mul_cupLA {g : Generator I} {u v r l : SignedSequence I} {j : I} (m : SignedSequence I)
    (hr : r = m ++ v) (hl : l = u ++ g.target ++ m) :
    el R P lam u g r * cupLA C lam l j v =
      cupLA C lam (u ++ g.source ++ m) j v * el R P lam u g (m ++ pos j :: neg j :: v) := by
  subst hr hl
  have h := el_mul_loc (R := R) (P := P) (lam := lam) (g := g) (u := u) (v := v) (r := m ++ v)
    (l := u ++ g.target ++ m) (x := []) m (by simp) rfl
    (cupLDiagram_mem C j (lam + R.seqWeight v))
  simpa [cupLA] using h

/-- A second cup moves below a generator on its right. -/
lemma el_mul_cupLA_left {g : Generator I} {u v r l : SignedSequence I} {j : I}
    (m : SignedSequence I) (hl : l = u ++ m) (hr : r = m ++ g.target ++ v) :
    el R P lam l g v * cupLA C lam u j r =
      cupLA C lam u j (m ++ g.source ++ v) * el R P lam (u ++ pos j :: neg j :: m) g v := by
  subst hr hl
  have h := el_mul_loc_left (R := R) (P := P) (lam := lam) (g := g) (u := u) (v := v)
    (l := u ++ m) (r := m ++ g.target ++ v) (x := []) m (by simp) rfl
    (cupLDiagram_mem C j (lam + R.seqWeight (m ++ g.target ++ v)))
  have hw : R.seqWeight (m ++ g.source ++ v) = R.seqWeight (m ++ g.target ++ v) := by
    simp [seqWeight_target]
  rw [cupLA, cupLA, hw]
  simpa using h

/-- A second cap moves below a generator on its left. -/
lemma el_mul_capLA {g : Generator I} {u v r l : SignedSequence I} {j : I} (m : SignedSequence I)
    (hr : r = m ++ neg j :: pos j :: v) (hl : l = u ++ g.target ++ m) :
    el R P lam u g r * capLA C lam l j v =
      capLA C lam (u ++ g.source ++ m) j v * el R P lam u g (m ++ v) := by
  subst hr hl
  have h := el_mul_loc (R := R) (P := P) (lam := lam) (g := g) (u := u) (v := v)
    (r := m ++ neg j :: pos j :: v) (l := u ++ g.target ++ m) (x := [neg j, pos j]) m (by simp) rfl
    (capLDiagram_mem C j (lam + R.seqWeight v))
  simpa [capLA] using h

/-- A second cap moves below a generator on its right. -/
lemma el_mul_capLA_left {g : Generator I} {u v r l : SignedSequence I} {j : I}
    (m : SignedSequence I) (hl : l = u ++ neg j :: pos j :: m) (hr : r = m ++ g.target ++ v) :
    el R P lam l g v * capLA C lam u j r =
      capLA C lam u j (m ++ g.source ++ v) * el R P lam (u ++ m) g v := by
  subst hr hl
  have h := el_mul_loc_left (R := R) (P := P) (lam := lam) (g := g) (u := u) (v := v)
    (l := u ++ neg j :: pos j :: m) (r := m ++ g.target ++ v) (x := [neg j, pos j]) m (by simp) rfl
    (capLDiagram_mem C j (lam + R.seqWeight (m ++ g.target ++ v)))
  have hw : R.seqWeight (m ++ g.source ++ v) = R.seqWeight (m ++ g.target ++ v) := by
    simp [seqWeight_target]
  rw [capLA, capLA, hw]
  simpa using h

/-- A second cap moves below a comparison on its right. -/
lemma capLA_mul_sigma (u : SignedSequence I) (i j l : I) (v : SignedSequence I) :
    capLA C lam u l (pos i :: neg j :: v) * sigmaA R P lam u i j v =
      sigmaA R P lam (u ++ [neg l, pos l]) i j v * capLA C lam u l (neg j :: pos i :: v) := by
  simp only [sigmaA, mul_assoc]
  rw [el_mul_capLA_left C (g := .counit j) [neg j, pos i] ?_ ?_]
  · simp only [Generator.source, List.append_assoc, List.cons_append,
      List.nil_append]
    rw [← mul_assoc (el R P lam (u ++ [neg l, pos l, neg j]) (.cross j i) _),
      el_mul_capLA_left C (g := .cross j i) [neg j] ?_ ?_]
    · simp only [Generator.source, List.cons_append,
        List.nil_append, mul_assoc]
      rw [← mul_assoc (el R P lam (u ++ [neg l, pos l]) (.unit j) _),
        el_mul_capLA_left C (g := .unit j) [] ?_ ?_]
      · simp [Generator.source, mul_assoc]
      all_goals simp [Generator.target]
    all_goals simp [Generator.target]
  all_goals simp [Generator.target]

/-- A second cup moves below a comparison on its left. -/
lemma sigma_mul_cupLA (u : SignedSequence I) (i j l : I) (v : SignedSequence I) :
    sigmaA R P lam u i j v * cupLA C lam (u ++ [neg j, pos i]) l v =
      cupLA C lam (u ++ [pos i, neg j]) l v * sigmaA R P lam u i j (pos l :: neg l :: v) := by
  simp only [sigmaA, mul_assoc]
  rw [el_mul_cupLA C (g := .counit j) [] ?_ ?_]
  · simp only [Generator.source, List.append_assoc, List.cons_append,
      List.nil_append, List.append_nil]
    rw [← mul_assoc (el R P lam (u ++ [neg j]) (.cross j i) _),
      el_mul_cupLA C (g := .cross j i) [neg j] ?_ ?_]
    · simp only [Generator.source, List.append_assoc, List.cons_append,
        List.nil_append, mul_assoc]
      rw [← mul_assoc (el R P lam u (.unit j) _),
        el_mul_cupLA C (g := .unit j) [pos i, neg j] ?_ ?_]
      · simp [Generator.source, mul_assoc]
      all_goals simp [Generator.target]
    all_goals simp [Generator.target]
  all_goals simp [Generator.target]

/-- The leftward sideways crossing of distinct colours is the inverse of the comparison. -/
theorem cupL_mul_cross_mul_capL {i j : I} (hij : i ≠ j) (u v : SignedSequence I) :
    cupLA C lam (u ++ [neg j, pos i]) j v *
        (tauA R P lam (u ++ [neg j]) i j (neg j :: v) *
          capLA C lam u j (pos i :: neg j :: v)) =
      sigmaInvA R P lam u i j v := by
  set Φ := cupLA C lam (u ++ [neg j, pos i]) j v *
    (tauA R P lam (u ++ [neg j]) i j (neg j :: v) * capLA C lam u j (pos i :: neg j :: v)) with hΦ
  have hT := cupL_mul_cross_mul_sigma_of_ne (lam := lam) C hij (u ++ [neg j]) v
  have hz := cupL_mul_capL_neg (lam := lam) C u j (pos i :: v)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hT hz
  have hσ : Φ * sigmaA R P lam u i j v = e R P lam (u ++ neg j :: pos i :: v) := by
    rw [hΦ, mul_assoc, mul_assoc, capLA_mul_sigma, ← mul_assoc (tauA _ _ _ _ _ _ _), ← mul_assoc,
      hT, hz]
  have he : Φ * e R P lam (u ++ pos i :: neg j :: v) = Φ := by
    rw [hΦ, mul_assoc, mul_assoc, capL_mul_e C rfl]
  rw [← he, ← sigma_mul_inv u hij v, ← mul_assoc, hσ, e_mul_el (by simp [Generator.source])]

/-- The dotted counit after the leftward sideways crossing of one colour. -/
lemma sideways_mul_xpow_mul_eps {i : I} {u v : SignedSequence I} {m : ℕ}
    (hm : (m : ℤ) < height R lam i v) :
    cupLA C lam (u ++ [neg i, pos i]) i v *
        (tauA R P lam (u ++ [neg i]) i i (neg i :: v) *
          capLA C lam u i (pos i :: neg i :: v)) *
        (xA R P lam u i (neg i :: v) ^ m * epsA R P lam u i v) = 0 := by
  have hx : SemiconjBy (capLA C lam u i (pos i :: neg i :: v)) (xA R P lam u i (neg i :: v))
      (xA R P lam (u ++ [neg i, pos i]) i (neg i :: v)) := by
    have h := el_mul_capLA_left (lam := lam) C (g := .dot i) (u := u) (v := neg i :: v) (j := i)
      (l := u ++ [neg i, pos i]) (r := pos i :: neg i :: v) [] rfl
      (by simp [Generator.target])
    simpa [SemiconjBy, Generator.source] using h.symm
  have hε := el_mul_capLA_left (lam := lam) C (g := .counit i) (u := u) (v := v) (j := i)
    (l := u ++ [neg i, pos i]) (r := v) [] rfl (by simp [Generator.target])
  have hc := cupL_mul_tau_mul_xpow_mul_eps (lam := lam) C (i := i) (u := u ++ [neg i]) (v := v)
    (f := m) (by omega)
  simp only [Generator.source, List.append_assoc, List.cons_append,
    List.nil_append, List.append_nil] at hε hc
  rw [mul_assoc, mul_assoc, ← mul_assoc (capLA _ _ _ _ _), (hx.pow_right m).eq, mul_assoc, ← hε,
    ← mul_assoc (xA R P lam _ i _ ^ m), ← mul_assoc (tauA _ _ _ _ _ _ _), ← mul_assoc, hc,
    if_neg (by omega), zero_mul]

/-- The dotted unit before the leftward sideways crossing of one colour. -/
lemma eta_mul_xpow_mul_sideways {i : I} {u v : SignedSequence I} {m : ℕ}
    (hm : (m : ℤ) < -height R lam i v) :
    etaA R P lam u i v * (xA R P lam (u ++ [neg i]) i v ^ m *
      (cupLA C lam (u ++ [neg i, pos i]) i v *
        (tauA R P lam (u ++ [neg i]) i i (neg i :: v) *
          capLA C lam u i (pos i :: neg i :: v)))) = 0 := by
  have hh : height R lam i (neg i :: v) = height R lam i v - 2 := by
    rw [height_cons_neg, D.a_self]
  have hx : SemiconjBy (cupLA C lam (u ++ [neg i, pos i]) i v)
      (xA R P lam (u ++ [neg i]) i (pos i :: neg i :: v)) (xA R P lam (u ++ [neg i]) i v) := by
    have h := el_mul_cupLA (lam := lam) C (g := .dot i) (u := u ++ [neg i]) (v := v) (j := i)
      (l := u ++ [neg i, pos i]) (r := v) [] rfl (by simp [Generator.target])
    simpa [SemiconjBy, Generator.source] using h.symm
  have hη := el_mul_cupLA (lam := lam) C (g := .unit i) (u := u) (v := v) (j := i)
    (l := u ++ [neg i, pos i]) (r := v) [] rfl (by simp [Generator.target])
  have hc := eta_mul_xpow_mul_tau_mul_capL (lam := lam) C (i := i) (u := u) (v := neg i :: v)
    (s := m) (by omega)
  simp only [Generator.source,
    List.nil_append, List.append_nil] at hη hc
  rw [← mul_assoc (xA R P lam _ i _ ^ m), ← (hx.pow_right m).eq, mul_assoc, ← mul_assoc, hη,
    mul_assoc, hc, if_neg (by omega), mul_zero]

/-- The leftward sideways crossing of one colour is minus the entry `crossInv`. -/
theorem cupL_mul_cross_mul_capL_self (u : SignedSequence I) (i : I) (v : SignedSequence I) :
    cupLA C lam (u ++ [neg i, pos i]) i v *
        (tauA R P lam (u ++ [neg i]) i i (neg i :: v) *
          capLA C lam u i (pos i :: neg i :: v)) =
      -sigmaInvA R P lam u i i v := by
  set Φ := cupLA C lam (u ++ [neg i, pos i]) i v *
    (tauA R P lam (u ++ [neg i]) i i (neg i :: v) * capLA C lam u i (pos i :: neg i :: v)) with hΦ
  rcases le_or_gt 0 (height R lam i v) with hn | hn
  · have hT := cupL_mul_cross_mul_sigma (lam := lam) C (i := i) (u := u ++ [neg i]) (v := v) hn
    have hz := cupL_mul_capL_neg (lam := lam) C u i (pos i :: v)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hT hz
    have hσ : Φ * sigmaA R P lam u i i v = -e R P lam (u ++ neg i :: pos i :: v) := by
      rw [hΦ, mul_assoc, mul_assoc, capLA_mul_sigma, ← mul_assoc (tauA _ _ _ _ _ _ _), ← mul_assoc,
        hT, arrows_neg_mul, hz]
    have he : Φ * e R P lam (u ++ pos i :: neg i :: v) = Φ := by
      rw [hΦ, mul_assoc, mul_assoc, capL_mul_e C rfl]
    rw [← he, ← rho_mul_inv, mul_add, ← mul_assoc, hσ, arrows_neg_mul,
      e_mul_el (by simp [Generator.source]), Finset.mul_sum, Finset.sum_eq_zero, add_zero]
    intro m hm
    rw [Finset.mem_range] at hm
    rw [← mul_assoc, sideways_mul_xpow_mul_eps C (by omega), zero_mul]
  · have hh : height R lam i (neg i :: v) = height R lam i v - 2 := by
      rw [height_cons_neg, D.a_self]
    have hT := sigma_mul_cross_mul_capL (lam := lam) C (i := i) (u := u) (v := neg i :: v)
      (by omega)
    have hz := cupL_mul_capL_neg (lam := lam) C (u ++ [pos i]) i v
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hT hz
    have hσ : sigmaA R P lam u i i v * Φ = -e R P lam (u ++ pos i :: neg i :: v) := by
      rw [hΦ, ← mul_assoc, sigma_mul_cupLA, mul_assoc, hT, arrows_mul_neg, hz]
    have he : e R P lam (u ++ neg i :: pos i :: v) * Φ = Φ := by
      rw [hΦ, ← mul_assoc, e_mul_cupL C (by simp)]
    rw [← he, ← inv_mul_rho, add_mul, mul_assoc, hσ, arrows_mul_neg,
      el_mul_e (by simp [Generator.target]), Finset.sum_mul, Finset.sum_eq_zero, add_zero]
    intro m hm
    rw [Finset.mem_range] at hm
    rw [mul_assoc, mul_assoc, eta_mul_xpow_mul_sideways C (by omega), mul_zero]

end TwoKacMoody.Brundan

end Canon

end
