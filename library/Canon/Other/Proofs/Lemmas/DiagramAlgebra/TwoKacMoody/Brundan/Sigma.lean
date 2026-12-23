import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Brundan.Relations

/-!
# The comparison 2-arrows

The pitchfork moves of the comparison `sigma` across units and counits, and the way dots of both
strands move through it.
-/

noncomputable section

namespace Canon

namespace TwoKacMoody.Brundan

open SignedIndex TwoPresentation
open GradedTwoQuiver hiding degree source target

variable {I X k : Type*} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [CommRing k]
  {D : CartanDatum I} {R : RootDatum D X} {P : KLRParameters D k} {lam : X}

/-- A unit slides over the comparison into a crossing. -/
lemma eta_mul_sigma (u : SignedSequence I) (i j : I) (v : SignedSequence I) :
    etaA R P lam (u ++ [pos i]) j v * sigmaA R P lam u i j (pos j :: v) =
      etaA R P lam u j (pos i :: v) * tauA R P lam (u ++ [neg j]) j i v := by
  simp only [sigmaA, mul_assoc]
  rw [el_swap_symm (g := .unit j) (h := .unit j) [pos i] ?_ ?_]
  · simp only [Generator.source, Generator.target, List.append_assoc, List.cons_append,
    List.nil_append, List.append_nil]
    congr 1
    rw [el_swap_symm (g := .cross j i) (h := .unit j) [] ?_ ?_]
    · simp only [Generator.source, Generator.target, List.append_assoc, List.cons_append,
    List.nil_append, List.append_nil]
      have h := zigzag_pos (R := R) (P := P) (lam := lam) (u ++ [neg j, pos i]) j v
      simp only [List.append_assoc, List.cons_append, List.nil_append] at h
      rw [h, el_mul_e (by simp [Generator.target])]
    all_goals simp [Generator.source, Generator.target]
  all_goals simp [Generator.source, Generator.target]

/-- A counit slides over the comparison into a crossing. -/
lemma sigma_mul_eps (u : SignedSequence I) (i j : I) (v : SignedSequence I) :
    sigmaA R P lam (u ++ [pos j]) i j v * epsA R P lam u j (pos i :: v) =
      tauA R P lam u j i (neg j :: v) * epsA R P lam (u ++ [pos i]) j v := by
  simp only [sigmaA, mul_assoc]
  rw [el_swap_symm' (g := .counit j) (h := .counit j) [pos i] ?_ ?_]
  · simp only [Generator.source, Generator.target, List.append_assoc, List.cons_append,
    List.nil_append, List.append_nil]
    rw [el_swap_symm (g := .counit j) (h := .cross j i) [] ?_ ?_]
    · simp only [Generator.source, Generator.target, List.cons_append,
    List.nil_append, List.append_nil]
      rw [← mul_assoc, zigzag_pos u j (pos i :: neg j :: v),
        e_mul_el_mul (by simp [Generator.source])]
    all_goals simp [Generator.source, Generator.target]
  all_goals simp [Generator.source, Generator.target]

variable (R P lam) in
/-- The dot on a downward strand: the mate of the dot. -/
def xD (u : SignedSequence I) (i : I) (v : SignedSequence I) : (A R P).Arrows lam :=
  etaA R P lam u i (neg i :: v) * xA R P lam (u ++ [neg i]) i (neg i :: v) *
    epsA R P lam (u ++ [neg i]) i v

lemma e_mul_xD {x u : SignedSequence I} {i : I} {v : SignedSequence I}
    (h : x = u ++ neg i :: v) : e R P lam x * xD R P lam u i v = xD R P lam u i v := by
  rw [xD, mul_assoc, ← mul_assoc (e R P lam x), e_mul_el (by simp [h, Generator.source])]

lemma xD_mul_e {x u : SignedSequence I} {i : I} {v : SignedSequence I}
    (h : x = u ++ neg i :: v) : xD R P lam u i v * e R P lam x = xD R P lam u i v := by
  rw [xD, mul_assoc, el_mul_e (by simp [h, Generator.target])]

/-- A downward dot moves below a generator on its left. -/
lemma el_mul_xD {g : Generator I} {u v r l : SignedSequence I} {i : I} (m : SignedSequence I)
    (hr : r = m ++ neg i :: v) (hl : l = u ++ g.target ++ m) :
    el R P lam u g r * xD R P lam l i v =
      xD R P lam (u ++ g.source ++ m) i v * el R P lam u g r := by
  subst hr hl
  simp only [xD, mul_assoc]
  rw [el_swap (h := .unit i) m ?_ ?_]
  · simp only [Generator.source, Generator.target, List.append_assoc, List.cons_append,
    List.nil_append]
    congr 1
    rw [el_swap (h := .dot i) (m ++ [neg i]) ?_ ?_]
    · simp only [Generator.source, Generator.target, List.append_assoc, List.cons_append,
    List.nil_append]
      congr 1
      rw [el_swap' (h := .counit i) (m ++ [neg i]) ?_ ?_]
      · simp [Generator.source, Generator.target]
      all_goals simp [Generator.source, Generator.target]
    all_goals simp [Generator.source, Generator.target]
  all_goals simp [Generator.source, Generator.target]

/-- A downward dot moves below a generator on its right. -/
lemma el_mul_xD_left {h : Generator I} {u v r l : SignedSequence I} {i : I}
    (m : SignedSequence I) (hl : l = u ++ neg i :: m) (hr : r = m ++ h.target ++ v) :
    el R P lam l h v * xD R P lam u i r =
      xD R P lam u i (m ++ h.source ++ v) * el R P lam l h v := by
  subst hl hr
  simp only [xD, mul_assoc]
  rw [el_swap_symm (g := .unit i) (neg i :: m) ?_ ?_]
  · simp only [Generator.source, Generator.target, List.append_assoc, List.cons_append,
    List.nil_append]
    congr 1
    rw [el_swap_symm (g := .dot i) (neg i :: m) ?_ ?_]
    · simp only [Generator.source, Generator.target, List.append_assoc, List.cons_append,
    List.nil_append]
      congr 1
      rw [el_swap_symm' (g := .counit i) m ?_ ?_]
      · simp [Generator.source, Generator.target]
      all_goals simp [Generator.source, Generator.target]
    all_goals simp [Generator.source, Generator.target]
  all_goals simp [Generator.source, Generator.target]

/-- A dot moves across a counit. -/
lemma xD_mul_eps (u : SignedSequence I) (i : I) (v : SignedSequence I) :
    xD R P lam (u ++ [pos i]) i v * epsA R P lam u i v =
      xA R P lam u i (neg i :: v) * epsA R P lam u i v := by
  simp only [xD, mul_assoc]
  rw [el_swap_symm' (g := .counit i) (h := .counit i) [] ?_ ?_]
  · simp only [Generator.source, Generator.target, List.append_assoc, List.cons_append,
    List.nil_append, List.append_nil]
    rw [el_swap_symm (g := .counit i) (h := .dot i) [] ?_ ?_]
    · simp only [Generator.source, Generator.target, List.cons_append,
    List.nil_append, List.append_nil]
      rw [← mul_assoc, zigzag_pos u i (neg i :: v), e_mul_el_mul (by simp [Generator.source])]
    all_goals simp [Generator.source, Generator.target]
  all_goals simp [Generator.source, Generator.target]

/-- A dot moves across a unit. -/
lemma eta_mul_xD (u : SignedSequence I) (i : I) (v : SignedSequence I) :
    etaA R P lam u i v * xD R P lam u i (pos i :: v) =
      etaA R P lam u i v * xA R P lam (u ++ [neg i]) i v := by
  simp only [xD, mul_assoc]
  rw [el_swap_symm (g := .unit i) (h := .unit i) [] ?_ ?_]
  · simp only [Generator.source, Generator.target,
    List.nil_append, List.append_nil]
    congr 1
    rw [el_swap_symm (g := .dot i) (h := .unit i) [] ?_ ?_]
    · simp only [Generator.source, Generator.target, List.append_assoc, List.cons_append,
    List.nil_append, List.append_nil]
      have h := zigzag_pos (R := R) (P := P) (lam := lam) (u ++ [neg i]) i v
      simp only [List.append_assoc, List.cons_append, List.nil_append] at h
      rw [h, el_mul_e (by simp [Generator.target])]
    all_goals simp [Generator.source, Generator.target]
  all_goals simp [Generator.source, Generator.target]

/-- The unit followed by the counit of one colour, moved apart. -/
lemma eta_mul_eps (u : SignedSequence I) (i : I) (v : SignedSequence I) :
    etaA R P lam u i (pos i :: neg i :: v) * epsA R P lam (u ++ [neg i, pos i]) i v =
      epsA R P lam u i v * etaA R P lam u i v := by
  rw [el_swap' (g := .unit i) (h := .counit i) [] ?_ ?_]
  · simp [Generator.source, Generator.target]
  all_goals simp [Generator.source, Generator.target]

open scoped Classical in
/-- The upper dot moves through the comparison up to a counit followed by a unit. -/
lemma xA_mul_sigma (u : SignedSequence I) (i j : I) (v : SignedSequence I) :
    xA R P lam u i (neg j :: v) * sigmaA R P lam u i j v =
      sigmaA R P lam u i j v * xA R P lam (u ++ [neg j]) i v -
        if i = j then epsA R P lam u i v * etaA R P lam u i v else 0 := by
  simp only [sigmaA, mul_assoc]
  rw [el_swap_symm (g := .unit j) (h := .dot i) [] ?_ ?_]
  · simp only [Generator.source, Generator.target, List.cons_append,
    List.nil_append, List.append_nil]
    rw [el_swap_symm' (g := .dot i) (h := .counit j) [] ?_ ?_]
    · simp only [Generator.source, Generator.target, List.append_assoc, List.cons_append,
        List.nil_append, List.append_nil]
      rcases eq_or_ne i j with rfl | hij
      · rw [if_pos rfl, ← eta_mul_eps, ← mul_sub]
        congr 1
        have h := nilHecke_right (R := R) (P := P) (lam := lam) (u ++ [neg i]) i (neg i :: v)
        simp only [List.append_assoc, List.cons_append, List.nil_append] at h
        have h' := congrArg (· * epsA R P lam (u ++ [neg i, pos i]) i v) h
        simp only [sub_mul, mul_assoc] at h'
        rw [e_mul_el (by simp [Generator.source])] at h'
        exact (sub_eq_iff_eq_add.1 h') ▸ (add_sub_cancel_left _ _).symm
      · rw [if_neg hij, sub_zero]
        congr 1
        have h := dotSlide_right (R := R) (P := P) (lam := lam) (u ++ [neg j]) hij.symm (neg j :: v)
        simp only [List.append_assoc, List.cons_append, List.nil_append] at h
        rw [← mul_assoc, ← mul_assoc, h]
    all_goals simp [Generator.source, Generator.target]
  all_goals simp [Generator.source, Generator.target]

/-- A downward dot moves above a generator on its left. -/
lemma xD_mul_el {g : Generator I} {u v r l : SignedSequence I} {i : I} (m : SignedSequence I)
    (hl : l = u ++ g.source ++ m) (hr : r = m ++ neg i :: v) :
    xD R P lam l i v * el R P lam u g r =
      el R P lam u g r * xD R P lam (u ++ g.target ++ m) i v := by
  subst hl
  rw [el_mul_xD m hr rfl]

open scoped Classical in
/-- The lower dot moves through the comparison up to a counit followed by a unit. -/
lemma xD_mul_sigma (u : SignedSequence I) (i j : I) (v : SignedSequence I) :
    xD R P lam (u ++ [pos i]) j v * sigmaA R P lam u i j v =
      sigmaA R P lam u i j v * xD R P lam u j (pos i :: v) -
        if i = j then epsA R P lam u i v * etaA R P lam u i v else 0 := by
  simp only [sigmaA, mul_assoc]
  rw [← mul_assoc, xD_mul_el [pos i] ?_ ?_]
  · simp only [Generator.target, List.append_assoc, List.cons_append,
    List.nil_append]
    rw [mul_assoc, ← mul_assoc (xD R P lam (u ++ [neg j, pos j, pos i]) j v), xD_mul_el [] ?_ ?_]
    · simp only [Generator.target, List.append_assoc, List.cons_append,
    List.nil_append, List.append_nil]
      have he := xD_mul_eps (R := R) (P := P) (lam := lam) (u ++ [neg j, pos i]) j v
      simp only [List.append_assoc, List.cons_append, List.nil_append] at he
      rw [mul_assoc, he, el_mul_xD_left [pos i] ?_ ?_]
      · simp only [Generator.source, List.cons_append,
    List.nil_append]
        rw [← mul_assoc (el R P lam (u ++ [neg j]) _ _) (xD R P lam u j _), el_mul_xD_left [] ?_ ?_]
        · simp only [Generator.source, List.cons_append,
    List.nil_append]
          rw [mul_assoc (xD R P lam u j _), ← mul_assoc (el R P lam u (.unit j) _)
            (xD R P lam u j _)]
          have hu := eta_mul_xD (R := R) (P := P) (lam := lam) u j (pos i :: neg j :: v)
          rw [hu]
          rcases eq_or_ne i j with rfl | hij
          · rw [if_pos rfl, ← eta_mul_eps, mul_assoc, ← mul_sub]
            congr 1
            have h := nilHecke_left (R := R) (P := P) (lam := lam) (u ++ [neg i]) i (neg i :: v)
            simp only [List.append_assoc, List.cons_append, List.nil_append] at h
            have h' := congrArg (· * epsA R P lam (u ++ [neg i, pos i]) i v) h
            simp only [sub_mul, mul_assoc] at h'
            rw [e_mul_el (by simp [Generator.source])] at h'
            rw [eq_sub_iff_add_eq, add_comm]
            exact (sub_eq_iff_eq_add.1 h').symm
          · rw [if_neg hij, sub_zero, mul_assoc]
            congr 1
            have h := dotSlide_left (R := R) (P := P) (lam := lam) (u ++ [neg j]) hij.symm
              (neg j :: v)
            simp only [List.append_assoc, List.cons_append, List.nil_append] at h
            rw [← mul_assoc, ← mul_assoc, h]
        all_goals simp [Generator.target]
      all_goals simp [Generator.target]
    all_goals simp [Generator.source]
  all_goals simp [Generator.source]

end TwoKacMoody.Brundan

end Canon

end
