import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Brundan.Local

/-!
# The comparison and crossings

Two comparisons in a row form one crossing strand bent by a unit and a counit, so the quiver Hecke
braid relations give the moves of a crossing through a pair of comparisons.

## Main statements

* `Canon.TwoKacMoody.Brundan.sigma_mul_sigma`: two comparisons in a row.
* `Canon.TwoKacMoody.Brundan.cross_mul_sigma_mul_sigma`: a crossing moves through them.
* `Canon.TwoKacMoody.Brundan.cross_mul_sigma_mul_sigma_sub`: the exception.
-/

noncomputable section

namespace Canon

namespace TwoKacMoody.Brundan

open SignedIndex TwoPresentation
open GradedTwoQuiver hiding degree source target

variable {I X k : Type*} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [CommRing k]
  {D : CartanDatum I} {R : RootDatum D X} {P : KLRParameters D k} {lam : X}

/-- A comparison moves below a generator on its left. -/
lemma el_mul_sigma {g : Generator I} {u v r l : SignedSequence I} {i j : I} (m : SignedSequence I)
    (hr : r = m ++ pos i :: neg j :: v) (hl : l = u ++ g.target ++ m)
    (c : (A R P).Arrows lam) :
    el R P lam u g r * (sigmaA R P lam l i j v * c) =
      sigmaA R P lam (u ++ g.source ++ m) i j v *
        (el R P lam u g (m ++ neg j :: pos i :: v) * c) := by
  subst hr hl
  simp only [sigmaA, mul_assoc]
  rw [el_swap (g := g) (h := .unit j) m ?_ ?_]
  · simp only [Generator.source, Generator.target, List.append_assoc, List.cons_append,
      List.nil_append]
    rw [el_swap (g := g) (h := .cross j i) (m ++ [neg j]) ?_ ?_]
    · simp only [Generator.source, Generator.target, List.append_assoc, List.cons_append,
        List.nil_append]
      rw [el_swap (g := g) (h := .counit j) (m ++ [neg j, pos i]) ?_ ?_]
      · simp [Generator.source, Generator.target, List.append_assoc]
      all_goals simp [Generator.source, Generator.target]
    all_goals simp [Generator.source, Generator.target]
  all_goals simp [Generator.source, Generator.target]

/-- A comparison moves above a generator on its left. -/
lemma sigma_mul_el {g : Generator I} {u v r l : SignedSequence I} {i j : I} (m : SignedSequence I)
    (hl : l = u ++ g.source ++ m) (hr : r = m ++ neg j :: pos i :: v)
    (c : (A R P).Arrows lam) :
    sigmaA R P lam l i j v * (el R P lam u g r * c) =
      el R P lam u g (m ++ pos i :: neg j :: v) *
        (sigmaA R P lam (u ++ g.target ++ m) i j v * c) := by
  subst hl hr
  rw [el_mul_sigma m rfl rfl c]

/-- The identity of the bottom path of a comparison is absorbed. -/
lemma e_mul_sigma_mul {x u v : SignedSequence I} {i j : I} (h : x = u ++ pos i :: neg j :: v)
    (c : (A R P).Arrows lam) :
    e R P lam x * (sigmaA R P lam u i j v * c) = sigmaA R P lam u i j v * c := by
  simp only [sigmaA, mul_assoc]
  rw [e_mul_el_mul (by simp [h, Generator.source])]

/-- The identity of the top path of a comparison is absorbed. -/
lemma sigmaA_mul_e {x u v : SignedSequence I} {i j : I} (h : x = u ++ neg j :: pos i :: v) :
    sigmaA R P lam u i j v * e R P lam x = sigmaA R P lam u i j v := by
  simp only [sigmaA, mul_assoc]
  rw [el_mul_e (by simp [h, Generator.target])]

/-- Two comparisons in a row bend one strand around two. -/
lemma sigma_mul_sigma (u : SignedSequence I) (a b c : I) (v : SignedSequence I) :
    sigmaA R P lam (u ++ [pos a]) b c v * sigmaA R P lam u a c (pos b :: v) =
      etaA R P lam u c (pos a :: pos b :: neg c :: v) *
        (tauA R P lam (u ++ [neg c]) c a (pos b :: neg c :: v) *
          (tauA R P lam (u ++ [neg c, pos a]) c b (neg c :: v) *
            epsA R P lam (u ++ [neg c, pos a, pos b]) c v)) := by
  conv_lhs => arg 2; rw [sigmaA]
  simp only [mul_assoc]
  rw [sigma_mul_el (g := .unit c) [pos a] ?_ ?_]
  · simp only [Generator.target, List.append_assoc, List.cons_append,
      List.nil_append]
    congr 1
    rw [sigma_mul_el (g := .cross c a) [] ?_ ?_]
    · simp only [Generator.target, List.append_assoc, List.cons_append,
        List.nil_append, List.append_nil]
      congr 1
      have h := sigma_mul_eps (R := R) (P := P) (lam := lam) (u ++ [neg c, pos a]) b c v
      simp only [List.append_assoc, List.cons_append, List.nil_append] at h
      exact h
    all_goals simp [Generator.source]
  all_goals simp [Generator.source]

/-- A downward crossing followed by a counit is a comparison followed by a counit. -/
lemma tauD_mul_eps (u : SignedSequence I) (x y : I) (v : SignedSequence I) :
    tauD R P lam (u ++ [pos y]) x y v * epsA R P lam u y (neg x :: v) =
      sigmaA R P lam u y x (neg y :: v) * epsA R P lam (u ++ [neg x]) y v := by
  simp only [tauD, sigmaA, mul_assoc]
  rw [el_swap_symm' (g := .counit y) (h := .counit y) [neg x] ?_ ?_]
  · simp only [Generator.source, Generator.target, List.append_assoc, List.cons_append,
      List.nil_append, List.append_nil]
    rw [el_swap_symm (g := .counit y) (h := .counit x) [neg x, pos y] ?_ ?_]
    · simp only [Generator.source, Generator.target, List.cons_append,
        List.nil_append, List.append_nil]
      rw [el_swap_symm (g := .counit y) (h := .cross x y) [neg x] ?_ ?_]
      · simp only [Generator.source, Generator.target, List.cons_append,
          List.nil_append, List.append_nil]
        rw [el_swap_symm (g := .counit y) (h := .unit x) [] ?_ ?_]
        · simp only [Generator.source, Generator.target,
            List.nil_append, List.append_nil]
          rw [← mul_assoc, zigzag_pos u y (neg x :: neg y :: v),
            e_mul_el_mul (by simp [Generator.source])]
        all_goals simp [Generator.source, Generator.target]
      all_goals simp [Generator.source, Generator.target]
    all_goals simp [Generator.source, Generator.target]
  all_goals simp [Generator.source, Generator.target]

/-- The crossing below two comparisons, with all strands bent to a braid word. -/
lemma cross_mul_sigma_mul_sigma_eq (u : SignedSequence I) (a b c : I) (v : SignedSequence I) :
    tauA R P lam u a b (neg c :: v) *
        (sigmaA R P lam (u ++ [pos b]) a c v * sigmaA R P lam u b c (pos a :: v)) =
      etaA R P lam u c (pos a :: pos b :: neg c :: v) *
        (tauA R P lam (u ++ [neg c, pos c]) a b (neg c :: v) *
            tauA R P lam (u ++ [neg c]) c b (pos a :: neg c :: v) *
            tauA R P lam (u ++ [neg c, pos b]) c a (neg c :: v) *
          epsA R P lam (u ++ [neg c, pos b, pos a]) c v) := by
  rw [sigma_mul_sigma, el_swap_symm (g := .unit c) (h := .cross a b) [] ?_ ?_]
  · simp only [Generator.source, Generator.target, List.cons_append,
      List.nil_append, List.append_nil, mul_assoc]
  all_goals simp [Generator.source, Generator.target]

/-- The crossing above two comparisons, with all strands bent to a braid word. -/
lemma sigma_mul_sigma_mul_cross_eq (u : SignedSequence I) (a b c : I) (v : SignedSequence I) :
    sigmaA R P lam (u ++ [pos a]) b c v *
        (sigmaA R P lam u a c (pos b :: v) * tauA R P lam (u ++ [neg c]) a b v) =
      etaA R P lam u c (pos a :: pos b :: neg c :: v) *
        (tauA R P lam (u ++ [neg c]) c a (pos b :: neg c :: v) *
            tauA R P lam (u ++ [neg c, pos a]) c b (neg c :: v) *
            tauA R P lam (u ++ [neg c]) a b (pos c :: neg c :: v) *
          epsA R P lam (u ++ [neg c, pos b, pos a]) c v) := by
  rw [← mul_assoc, sigma_mul_sigma]
  simp only [mul_assoc]
  rw [el_swap_symm' (g := .cross a b) (h := .counit c) [] ?_ ?_]
  · simp [Generator.source, Generator.target]
  all_goals simp [Generator.source, Generator.target]

/-- A crossing moves through two comparisons. -/
theorem cross_mul_sigma_mul_sigma (u : SignedSequence I) (a b c : I) (h : c = b → c = a)
    (v : SignedSequence I) :
    tauA R P lam u a b (neg c :: v) *
        (sigmaA R P lam (u ++ [pos b]) a c v * sigmaA R P lam u b c (pos a :: v)) =
      sigmaA R P lam (u ++ [pos a]) b c v *
        (sigmaA R P lam u a c (pos b :: v) * tauA R P lam (u ++ [neg c]) a b v) := by
  rw [cross_mul_sigma_mul_sigma_eq, sigma_mul_sigma_mul_cross_eq]
  have hb := braid_move (R := R) (P := P) (lam := lam) (u ++ [neg c]) c a b h (neg c :: v)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hb
  rw [hb]

/-- A crossing of colour `j`, `i` moves through two comparisons with colour `i` up to the
divided difference of the parameters. -/
theorem cross_mul_sigma_mul_sigma_sub (u : SignedSequence I) {i j : I} (hij : i ≠ j)
    (v : SignedSequence I) :
    tauA R P lam u j i (neg i :: v) *
        (sigmaA R P lam (u ++ [pos i]) j i v * sigmaA R P lam u i i (pos j :: v)) =
      sigmaA R P lam (u ++ [pos j]) i i v *
          (sigmaA R P lam u j i (pos i :: v) * tauA R P lam (u ++ [neg i]) j i v) -
        etaA R P lam u i (pos j :: pos i :: neg i :: v) *
          (KLR.dividedDiff (P.Q i j) (xA R P lam (u ++ [neg i]) i (pos j :: pos i :: neg i :: v))
              (xA R P lam (u ++ [neg i, pos i]) j (pos i :: neg i :: v))
              (xA R P lam (u ++ [neg i, pos i, pos j]) i (neg i :: v)) *
            epsA R P lam (u ++ [neg i, pos i, pos j]) i v) := by
  rw [cross_mul_sigma_mul_sigma_eq, sigma_mul_sigma_mul_cross_eq]
  have hb := sub_eq_iff_eq_add.1
    (braid_difference (R := R) (P := P) (lam := lam) (u ++ [neg i]) hij (neg i :: v))
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hb
  rw [hb, add_mul, mul_add, mul_assoc (e R P lam _), el_mul_e_mul (by simp [Generator.target]),
    add_sub_cancel_left]

end TwoKacMoody.Brundan

end Canon

end
