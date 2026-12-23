import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Brundan.SidewaysInverse

/-!
# Cyclicity of the crossing

The downward crossing, defined with the unit and the counit, is also the upward crossing turned by
the second cups and caps. For distinct colours this is the mate of the move of a strand over the
second cup; for one colour the move over the cup gives it for height at least two and the move
under the cap for height at most two.

## Main statements

* `Canon.TwoKacMoody.Brundan.cupL_mul_cross_mul_capL_eq_tauD`: crossing cyclicity.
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

/-- The comparison is a local 2-arrow. -/
lemma loc_sigma (u : SignedSequence I) (i j : I) (v : SignedSequence I) :
    loc R P lam u v [pos i, neg j] (sigma k R.toGeneralized (Generator.degree R) i j) =
      sigmaA R P lam u i j v := by
  rw [loc_apply, ← e_mul_sigma_mul (x := u ++ [pos i, neg j] ++ v) (u := u) (v := v) (i := i)
    (j := j) (R := R) (P := P) (lam := lam) (by simp) 1 |>.trans (mul_one _), mul_one]
  simp [sigma, sigmaA, whisker_slice, mul_assoc]

/-- A comparison above another one on its right. -/
lemma sigma_mul_sigma_disjoint (u : SignedSequence I) (i j a b : I) (v : SignedSequence I) :
    sigmaA R P lam u i j (pos a :: neg b :: v) * sigmaA R P lam (u ++ [neg j, pos i]) a b v =
      sigmaA R P lam (u ++ [pos i, neg j]) a b v * sigmaA R P lam u i j (neg b :: pos a :: v) := by
  have h := localArrow_slide (S := A R P) (lam := lam) u [] v (sigma_mem i j)
    (sigma_mem a b)
  rw [← loc_sigma, ← loc_sigma, ← loc_sigma, ← loc_sigma]
  simpa using h

/-- A comparison above a generator on its right. -/
lemma sigma_mul_el_left {g : Generator I} {u v r l : SignedSequence I} {i j : I}
    (m : SignedSequence I) (hr : r = m ++ g.source ++ v) (hl : l = u ++ neg j :: pos i :: m) :
    sigmaA R P lam u i j r * el R P lam l g v =
      el R P lam (u ++ pos i :: neg j :: m) g v *
        sigmaA R P lam u i j (m ++ g.target ++ v) := by
  subst hr hl
  have h := localArrow_slide (S := A R P) (lam := lam) u m v (sigma_mem i j)
    (slice_mem (k := k) (R := R) g)
  rw [← loc_sigma, ← loc_sigma, ← loc_slice, ← loc_slice]
  simpa using h

/-- A generator above a comparison on its right. -/
lemma el_mul_sigma' {g : Generator I} {u v r l : SignedSequence I} {i j : I}
    (m : SignedSequence I) (hr : r = m ++ pos i :: neg j :: v) (hl : l = u ++ g.target ++ m) :
    el R P lam u g r * sigmaA R P lam l i j v =
      sigmaA R P lam (u ++ g.source ++ m) i j v *
        el R P lam u g (m ++ neg j :: pos i :: v) := by
  simpa using el_mul_sigma (R := R) (P := P) (lam := lam) m hr hl 1

/-- A downward crossing above a generator on its left. -/
lemma el_mul_tauD {g : Generator I} {u v r l : SignedSequence I} {i j : I} (m : SignedSequence I)
    (hr : r = m ++ neg i :: neg j :: v) (hl : l = u ++ g.target ++ m) :
    el R P lam u g r * tauD R P lam l i j v =
      tauD R P lam (u ++ g.source ++ m) i j v * el R P lam u g (m ++ neg j :: neg i :: v) := by
  subst hr hl
  have h := localArrow_slide (S := A R P) (lam := lam) u m v
    (slice_mem (k := k) (R := R) g) (crossDownDiagram_mem i j)
  rw [← loc_crossDownDiagram, ← loc_crossDownDiagram, ← loc_slice, ← loc_slice]
  simpa using h

/-- A generator above a downward crossing on its right. -/
lemma tauD_mul_el {g : Generator I} {u v r l : SignedSequence I} {i j : I} (m : SignedSequence I)
    (hr : r = m ++ g.source ++ v) (hl : l = u ++ neg j :: neg i :: m) :
    tauD R P lam u i j r * el R P lam l g v =
      el R P lam (u ++ neg i :: neg j :: m) g v *
        tauD R P lam u i j (m ++ g.target ++ v) := by
  subst hr hl
  have h := localArrow_slide (S := A R P) (lam := lam) u m v (crossDownDiagram_mem i j)
    (slice_mem (k := k) (R := R) g)
  rw [← loc_crossDownDiagram, ← loc_crossDownDiagram, ← loc_slice, ← loc_slice]
  simpa using h

/-- A second cap moves below a downward crossing on its right. -/
lemma capLA_mul_tauD (u : SignedSequence I) (i j l : I) (v : SignedSequence I) :
    capLA C lam u l (neg i :: neg j :: v) * tauD R P lam u i j v =
      tauD R P lam (u ++ [neg l, pos l]) i j v * capLA C lam u l (neg j :: neg i :: v) := by
  have h := localArrow_slide (S := A R P) (lam := lam) u [] v
    (capLDiagram_mem C l (lam + R.seqWeight (neg i :: neg j :: v))) (crossDownDiagram_mem i j)
  have hw : R.seqWeight (neg j :: neg i :: v) = R.seqWeight (neg i :: neg j :: v) := by
    simp [add_left_comm]
  rw [capLA, capLA, hw, ← loc_crossDownDiagram, ← loc_crossDownDiagram]
  simpa using h

/-- A second cup moves below a downward crossing on its left. -/
lemma tauD_mul_cupLA (u : SignedSequence I) (i j l : I) (v : SignedSequence I) :
    tauD R P lam u i j v * cupLA C lam (u ++ [neg j, neg i]) l v =
      cupLA C lam (u ++ [neg i, neg j]) l v * tauD R P lam u i j (pos l :: neg l :: v) := by
  have h := localArrow_slide (S := A R P) (lam := lam) u [] v (crossDownDiagram_mem i j)
    (cupLDiagram_mem C l (lam + R.seqWeight v))
  rw [cupLA, cupLA, ← loc_crossDownDiagram, ← loc_crossDownDiagram]
  simpa using h

/-- The mate of a strand over the second cup: for a sign `s`, the move of a strand of colour `j`
over the cup of colour `i` gives the move of the comparison over it. -/
lemma cupL_mul_tauD_mul_sigma {u v : SignedSequence I} {i j : I} {s : k}
    (h : cupLA C lam (u ++ [neg j, pos j]) i (neg j :: v) *
        (tauA R P lam (u ++ [neg j]) j i (neg i :: neg j :: v) *
          sigmaA R P lam (u ++ [neg j, pos i]) j i (neg j :: v)) =
      s • cupLA C lam (u ++ [neg j]) i (pos j :: neg j :: v)) :
    cupLA C lam u i (neg j :: v) *
        (tauD R P lam (u ++ [pos i]) i j v * sigmaA R P lam u i j (neg i :: v)) =
      s • cupLA C lam (u ++ [neg j]) i v := by
  set η := etaA R P lam u j (neg j :: v) with hη
  set ε := epsA R P lam (u ++ [neg j, pos i, neg i]) j v with hε
  have e₁ : η * (cupLA C lam (u ++ [neg j]) i (pos j :: neg j :: v) * ε) =
      cupLA C lam (u ++ [neg j]) i v := by
    have h₁ := el_mul_cupLA_left (lam := lam) C (g := .counit j) (u := u ++ [neg j]) (v := v)
      (j := i) (l := u ++ [neg j]) (r := v) [] (by simp) (by simp [Generator.target])
    have h₂ := zigzag_neg (R := R) (P := P) (lam := lam) u j v
    simp only [Generator.source, List.append_assoc, List.cons_append, List.nil_append] at h₁
    rw [hη, hε, ← h₁, ← mul_assoc, h₂, e_mul_cupL C (by simp)]
  have e₂ : η * (cupLA C lam (u ++ [neg j, pos j]) i (neg j :: v) *
      (tauA R P lam (u ++ [neg j]) j i (neg i :: neg j :: v) *
        sigmaA R P lam (u ++ [neg j, pos i]) j i (neg j :: v)) * ε) =
      cupLA C lam u i (neg j :: v) *
        (tauD R P lam (u ++ [pos i]) i j v * sigmaA R P lam u i j (neg i :: v)) := by
    have h₁ := el_mul_cupLA (lam := lam) C (g := .unit j) (u := u) (v := neg j :: v) (j := i)
      (l := u ++ [neg j, pos j]) (r := neg j :: v) [] rfl (by simp [Generator.target])
    have h₂ := eta_mul_sigma (R := R) (P := P) (lam := lam) u i j (neg i :: neg j :: v)
    have h₃ := sigma_mul_sigma_disjoint (R := R) (P := P) (lam := lam) u i j j i (neg j :: v)
    have h₄ := sigma_mul_el_left (R := R) (P := P) (lam := lam) (g := .counit j) (u := u) (v := v)
      (i := i) (j := j) (r := neg i :: pos j :: neg j :: v) (l := u ++ [neg j, pos i, neg i])
      [neg i] (by simp [Generator.source]) (by simp)
    simp only [Generator.source, Generator.target, List.cons_append,
      List.nil_append, List.append_nil] at h₁ h₂ h₃ h₄
    simp only [mul_assoc]
    rw [hη, ← mul_assoc (etaA _ _ _ _ _ _), h₁, mul_assoc, ← mul_assoc (etaA _ _ _ _ _ _), ← h₂,
      mul_assoc, ← mul_assoc (sigmaA R P lam u i j _), h₃, mul_assoc, hε, h₄]
    simp [tauD, sigmaA, mul_assoc]
  rw [← e₂, h, smul_mul_assoc, mul_smul_comm, e₁]

/-- The second cup carries the inverse comparison to the downward crossing, for distinct
colours. -/
theorem cupL_mul_sigmaInv {i j : I} (hij : i ≠ j) (u v : SignedSequence I) :
    cupLA C lam (u ++ [neg j]) i v * sigmaInvA R P lam u i j (neg i :: v) =
      cupLA C lam u i (neg j :: v) * tauD R P lam (u ++ [pos i]) i j v := by
  have hT := cupL_mul_cross_mul_sigma_of_ne (lam := lam) C hij.symm (u ++ [neg j]) (neg j :: v)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hT
  have h := cupL_mul_tauD_mul_sigma (lam := lam) C (u := u) (v := v) (i := i) (j := j) (s := 1)
    (by rw [one_smul]; exact hT)
  rw [one_smul] at h
  rw [← h, mul_assoc, mul_assoc, sigma_mul_inv u hij, tauD_mul_e (by simp)]

/-- The second cup carries the entry `crossInv` to minus the downward crossing, at height at
least two. -/
theorem cupL_mul_sigmaInv_self {u v : SignedSequence I} {i : I}
    (hn : 2 ≤ height R lam i v) :
    cupLA C lam (u ++ [neg i]) i v * sigmaInvA R P lam u i i (neg i :: v) =
      -(cupLA C lam u i (neg i :: v) * tauD R P lam (u ++ [pos i]) i i v) := by
  have hh : height R lam i (neg i :: v) = height R lam i v - 2 := by
    rw [height_cons_neg, D.a_self]
  have hT := cupL_mul_cross_mul_sigma (lam := lam) C (i := i) (u := u ++ [neg i])
    (v := neg i :: v) (by omega)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hT
  have h := cupL_mul_tauD_mul_sigma (lam := lam) C (u := u) (v := v) (i := i) (j := i) (s := -1)
    (by rw [arrows_neg_one_smul]; exact hT)
  rw [arrows_neg_one_smul] at h
  set Y := cupLA C lam u i (neg i :: v) * tauD R P lam (u ++ [pos i]) i i v with hY
  have hYe : Y * e R P lam (u ++ pos i :: neg i :: neg i :: v) = Y := by
    rw [hY, mul_assoc, tauD_mul_e (by simp)]
  have hσ : Y * sigmaA R P lam u i i (neg i :: v) = -cupLA C lam (u ++ [neg i]) i v := by
    rw [hY, mul_assoc]
    exact h
  have hε : ∀ m : ℕ, (m : ℤ) < height R lam i (neg i :: v) →
      Y * (xA R P lam u i (neg i :: neg i :: v) ^ m * epsA R P lam u i (neg i :: v)) = 0 := by
    intro m hm
    have hx : Commute (xA R P lam u i (neg i :: neg i :: v))
        (tauD R P lam (u ++ [pos i]) i i v) := by
      have h := el_mul_tauD (R := R) (P := P) (lam := lam) (g := .dot i) (u := u) (v := v)
        (i := i) (j := i) (r := neg i :: neg i :: v) (l := u ++ [pos i]) [] rfl
        (by simp [Generator.target])
      simpa [Commute, SemiconjBy, Generator.source] using h
    rw [hY, mul_assoc, ← mul_assoc (tauD _ _ _ _ _ _ _), ← (hx.pow_left m).eq, mul_assoc,
      tauD_mul_eps, ← mul_assoc, ← mul_assoc, mul_assoc (cupLA _ _ _ _ _), xpow_mul_sigma, mul_sub,
      ← mul_assoc, cupL_mul_sigma_of_pos C (by omega), zero_mul, zero_sub, Finset.mul_sum,
      Finset.sum_eq_zero, neg_zero, zero_mul]
    intro s hs
    rw [Finset.mem_range] at hs
    simp only [← mul_assoc]
    rw [mul_assoc (cupLA _ _ _ _ _), ← cwA_eq, cwA_of_lt C (by omega) (by omega),
      if_neg (by omega)]
    simp
  have hr := congrArg (Y * ·) (rho_mul_inv (R := R) (P := P) (lam := lam) u i (neg i :: v))
  simp only [mul_add, hYe, ← mul_assoc Y, hσ, Finset.mul_sum, arrows_neg_mul] at hr
  rw [← hr, Finset.sum_eq_zero fun m hm => ?_, add_zero, neg_neg]
  rw [Finset.mem_range] at hm
  rw [mul_assoc Y, hε m (by omega), zero_mul]

/-- A unit above a downward crossing bends it to the comparison. -/
lemma eta_mul_tauD (u : SignedSequence I) (i j : I) (v : SignedSequence I) :
    etaA R P lam (u ++ [neg i]) j v * tauD R P lam u i j (pos j :: v) =
      etaA R P lam u j (neg i :: v) * sigmaA R P lam (u ++ [neg j]) j i v := by
  have h₁ := el_swap_symm (R := R) (P := P) (lam := lam) (g := .unit j) (h := .unit j) (u := u)
    (v := v) (l := u ++ [neg i]) (r := neg i :: neg j :: pos j :: v) [neg i]
    (b := sigmaA R P lam (u ++ [neg j]) j i (neg j :: pos j :: v) *
      epsA R P lam (u ++ [neg j, neg i]) j (pos j :: v))
    (by simp [Generator.source]) (by simp [Generator.target])
  have h₂ := sigma_mul_el_left (R := R) (P := P) (lam := lam) (g := .unit j) (u := u ++ [neg j])
    (v := v) (i := j) (j := i) (r := v) (l := u ++ [neg j, neg i, pos j]) []
    (by simp [Generator.source]) (by simp)
  have h₃ := zigzag_pos (R := R) (P := P) (lam := lam) (u ++ [neg j, neg i]) j v
  simp only [Generator.source, Generator.target, List.append_assoc, List.cons_append,
    List.nil_append, List.append_nil] at h₁ h₂ h₃
  have ht : tauD R P lam u i j (pos j :: v) =
      etaA R P lam u j (neg i :: neg j :: pos j :: v) *
        (sigmaA R P lam (u ++ [neg j]) j i (neg j :: pos j :: v) *
          epsA R P lam (u ++ [neg j, neg i]) j (pos j :: v)) := by
    simp [tauD, sigmaA, mul_assoc]
  rw [ht, h₁, ← mul_assoc (el R P lam (u ++ [neg j, pos j, neg i]) _ _), ← h₂, mul_assoc, h₃,
    sigmaA_mul_e (by simp)]

/-- The entry `crossInv` carries the second cap to minus the downward crossing, at non-positive
height. -/
theorem sigmaInv_mul_capL_self {u v : SignedSequence I} {i : I}
    (hn : height R lam i v ≤ 0) :
    sigmaInvA R P lam (u ++ [neg i]) i i v * capLA C lam u i (neg i :: v) =
      -(tauD R P lam u i i (pos i :: v) * capLA C lam (u ++ [neg i]) i v) := by
  have hh : height R lam i (neg i :: v) = height R lam i v - 2 := by
    rw [height_cons_neg, D.a_self]
  set Y := tauD R P lam u i i (pos i :: v) * capLA C lam (u ++ [neg i]) i v with hY
  have hσ : sigmaA R P lam (u ++ [neg i]) i i v * Y = -capLA C lam u i (neg i :: v) := by
    have hT := sigma_mul_cross_mul_capL (lam := lam) C (i := i) (u := u ++ [neg i])
      (v := neg i :: v) (by omega)
    have h₁ := el_mul_capLA (lam := lam) C (g := .unit i) (u := u) (v := neg i :: v) (j := i)
      (l := u ++ [neg i, pos i]) (r := neg i :: pos i :: neg i :: v) [] rfl
      (by simp [Generator.target])
    have h₂ := el_mul_capLA_left (lam := lam) C (g := .counit i) (u := u ++ [neg i]) (v := v)
      (j := i) (l := u ++ [neg i, neg i, pos i]) (r := v) [] (by simp)
      (by simp [Generator.target])
    have h₃ := sigma_mul_eps (R := R) (P := P) (lam := lam) (u ++ [neg i, neg i]) i i v
    have h₄ := sigma_mul_sigma_disjoint (R := R) (P := P) (lam := lam) (u ++ [neg i]) i i i i v
    have h₅ := el_mul_sigma' (R := R) (P := P) (lam := lam) (g := .unit i) (u := u) (v := v)
      (i := i) (j := i) (r := neg i :: pos i :: neg i :: v) (l := u ++ [neg i, pos i, neg i])
      [neg i] rfl (by simp [Generator.target])
    have hz := zigzag_neg (R := R) (P := P) (lam := lam) u i v
    simp only [Generator.source, List.append_assoc, List.cons_append,
      List.nil_append, List.append_nil] at hT h₁ h₂ h₃ h₄ h₅
    have hK : capLA C lam u i (neg i :: v) =
        etaA R P lam u i (neg i :: pos i :: neg i :: v) *
          (capLA C lam (u ++ [neg i, pos i]) i (neg i :: v) * epsA R P lam (u ++ [neg i]) i v) := by
      rw [← capL_mul_e C (x := u ++ neg i :: v) (lam := lam) rfl, ← hz, ← mul_assoc, ← mul_assoc,
        ← h₁]
    rw [hK, ← arrows_mul_neg, ← arrows_neg_mul, ← hT, mul_assoc, mul_assoc, ← h₂,
      ← mul_assoc (tauA _ _ _ _ _ _ _), ← h₃, mul_assoc,
      ← mul_assoc (sigmaA R P lam (u ++ [neg i]) i i (pos i :: neg i :: v)), h₄,
      mul_assoc, ← mul_assoc (etaA _ _ _ _ _ _), h₅, hY]
    simp [tauD, sigmaA, mul_assoc]
  have hη : ∀ m : ℕ, (m : ℤ) < -height R lam i v →
      etaA R P lam (u ++ [neg i]) i v * (xA R P lam (u ++ [neg i, neg i]) i v ^ m * Y) = 0 := by
    intro m hm
    have hx : SemiconjBy (tauD R P lam u i i (pos i :: v))
        (xA R P lam (u ++ [neg i, neg i]) i v) (xA R P lam (u ++ [neg i, neg i]) i v) := by
      have h := tauD_mul_el (R := R) (P := P) (lam := lam) (g := .dot i) (u := u) (v := v)
        (i := i) (j := i) (r := pos i :: v) (l := u ++ [neg i, neg i]) [] rfl rfl
      simpa [SemiconjBy, Generator.target] using h
    have hxσ := xpow_mul_sigma (R := R) (P := P) (lam := lam) (u ++ [neg i]) i v m
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hxσ
    rw [hY, ← mul_assoc (_ ^ m), ← (hx.pow_right m).eq, mul_assoc, ← mul_assoc, eta_mul_tauD,
      mul_assoc, ← mul_assoc (sigmaA _ _ _ _ _ _ _), sub_eq_iff_eq_add.1 hxσ.symm, add_mul,
      mul_assoc, sigma_mul_capL_of_neg C (by omega), mul_zero, zero_add, Finset.sum_mul,
      Finset.sum_eq_zero, mul_zero]
    intro s hs
    rw [Finset.mem_range] at hs
    simp only [mul_assoc]
    have hc := ccwA_eq (lam := lam) C (u := u ++ [neg i]) (v := v) (i := i) (m - 1 - s)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hc
    rw [← hc, ccwA_of_lt C (by omega) (by omega), if_neg (by omega)]
    simp
  have hYe : e R P lam (u ++ neg i :: neg i :: pos i :: v) * Y = Y := by
    rw [hY, ← mul_assoc, e_mul_tauD (by simp)]
  have hr := congrArg (· * Y) (inv_mul_rho (R := R) (P := P) (lam := lam) (u ++ [neg i]) i v)
  simp only [List.append_assoc, List.cons_append, List.nil_append, add_mul, hYe, mul_assoc,
    hσ, Finset.sum_mul, arrows_mul_neg] at hr
  rw [← hr, Finset.sum_eq_zero fun m hm => ?_, add_zero, neg_neg]
  rw [Finset.mem_range] at hm
  rw [hη m (by omega), mul_zero]

/-- The upward crossing turned by the second cups and caps is the downward crossing. -/
theorem cupL_mul_cross_mul_capL_eq_tauD (u : SignedSequence I) (i j : I) (v : SignedSequence I) :
    cupLA C lam (u ++ [neg i, neg j]) i v *
        (cupLA C lam (u ++ [neg i, neg j, pos i]) j (neg i :: v) *
          (tauA R P lam (u ++ [neg i, neg j]) i j (neg j :: neg i :: v) *
            (capLA C lam (u ++ [neg i]) j (pos i :: neg j :: neg i :: v) *
              capLA C lam u i (neg j :: neg i :: v)))) =
      tauD R P lam u i j v := by
  have hcup : cupLA C lam (u ++ [neg i]) i (neg j :: v) *
      (tauD R P lam (u ++ [neg i, pos i]) i j v * capLA C lam u i (neg j :: neg i :: v)) =
      tauD R P lam u i j v := by
    rw [← capLA_mul_tauD, ← mul_assoc, cupL_mul_capL_neg, e_mul_tauD rfl]
  rcases eq_or_ne i j with rfl | hij
  · have hS := cupL_mul_cross_mul_capL_self (lam := lam) C (u ++ [neg i]) i (neg i :: v)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hS
    rw [← mul_assoc (tauA _ _ _ _ _ _ _), ← mul_assoc (cupLA C lam _ i (neg i :: v)), hS,
      arrows_neg_mul, arrows_mul_neg]
    rcases le_or_gt 2 (height R lam i v) with hn | hn
    · have h := cupL_mul_sigmaInv_self (lam := lam) C (u := u ++ [neg i]) hn
      simp only [List.append_assoc, List.cons_append, List.nil_append] at h
      rw [← mul_assoc, h, arrows_neg_mul, neg_neg, mul_assoc, hcup]
    · have h := sigmaInv_mul_capL_self (lam := lam) C (u := u) (v := neg i :: v) (i := i)
        (by rw [height_cons_neg, D.a_self]; omega)
      have hz := cupL_mul_capL_neg (lam := lam) C (u ++ [neg i]) i v
      simp only [List.append_assoc, List.cons_append, List.nil_append] at hz
      rw [h, arrows_mul_neg, neg_neg, ← mul_assoc, ← tauD_mul_cupLA, mul_assoc, hz,
        tauD_mul_e (by simp)]
  · have hS := cupL_mul_cross_mul_capL (lam := lam) C hij (u ++ [neg i]) (neg i :: v)
    have h := cupL_mul_sigmaInv (lam := lam) C hij (u ++ [neg i]) v
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hS h
    rw [← mul_assoc (tauA _ _ _ _ _ _ _), ← mul_assoc (cupLA C lam _ j (neg i :: v)), hS,
      ← mul_assoc, h, mul_assoc, hcup]

end TwoKacMoody.Brundan

end Canon

end
