import Canon.Other.Proofs.DiagramAlgebra.CategorifiedQuantumGroup.Cyclic
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.ArrowInterchange

/-!
# Dotted curls in the cyclic categorified quantum group

In the regime where the curls vanish, a sideways crossing of one colour kills a cap or a cup with
few dots, and the fake bubbles invert the dotted circles. These are the facts that make the two
decompositions of a pair of opposite strands into inverse matrices.

## Main statements

* `Canon.CategorifiedQuantumGroup.sideFE_dots_capP`, `cupP_dots_sideEF`,
  `cupN_dots_sideFE`, `sideEF_dots_capN`: the vanishing composites.
* `Canon.CategorifiedQuantumGroup.clockwise_grassmann`,
  `counterclockwise_grassmann`: the fake bubbles invert the circles.
-/

noncomputable section

namespace Canon

namespace CategorifiedQuantumGroup

open SignedIndex TwoPresentation
open GradedTwoQuiver hiding degree source target

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I} {R : RootDatum D X}
  {P : KLRParameters D k} (C : BubbleParameters R P) {lam : X}

/-- A slice in the algebra of 2-arrows of `U(g)`. -/
def sl (lam : X) (l : SignedSequence I) (g : Generator I) (r : SignedSequence I) :
    (cyclicPresentation C).Arrows lam :=
  (cyclicPresentation C).sliceArrow lam ⟨l, g, r⟩

/-- A combination of diagrams in the algebra of 2-arrows of `U(g)`. -/
def toU (lam : X) : (quiver R).DiagramAlgebra k →ₐ[k] (cyclicPresentation C).Arrows lam :=
  (cyclicPresentation C).toArrows lam

/-- The identity of a path in the algebra of 2-arrows of `U(g)`. -/
def idU (lam : X) (x : SignedSequence I) : (cyclicPresentation C).Arrows lam :=
  (cyclicPresentation C).idArrow lam x

lemma toU_slice (l : SignedSequence I) (g : Generator I) (r : SignedSequence I) :
    toU C lam ((quiver R).slice k l g r) = sl C lam l g r :=
  toArrows_slice (S := cyclicPresentation C) l g r

lemma idU_mul_sl {x : SignedSequence I} (l : SignedSequence I) (g : Generator I)
    (r : SignedSequence I) (h : x = l ++ g.source ++ r) :
    idU C lam x * sl C lam l g r = sl C lam l g r :=
  idArrow_mul_sliceArrow_eq (S := cyclicPresentation C) l g r h

lemma sl_mul_idU {x : SignedSequence I} (l : SignedSequence I) (g : Generator I)
    (r : SignedSequence I) (h : x = l ++ g.target ++ r) :
    sl C lam l g r * idU C lam x = sl C lam l g r :=
  sliceArrow_mul_idArrow_eq (S := cyclicPresentation C) l g r h

lemma idU_mul_self (x : SignedSequence I) : idU C lam x * idU C lam x = idU C lam x :=
  idArrow_mul_self (S := cyclicPresentation C) x

/-- Two slices separated by the path `m` can be stacked in either order. -/
lemma sl_swap {g h : Generator I} {u v r l r' l' : SignedSequence I} (m : SignedSequence I)
    (hr : r = m ++ h.source ++ v) (hl : l = u ++ g.target ++ m)
    (hl' : l' = u ++ g.source ++ m) (hr' : r' = m ++ h.target ++ v) :
    sl C lam u g r * sl C lam l h v = sl C lam l' h v * sl C lam u g r' :=
  sliceArrow_swap (S := cyclicPresentation C) m hr hl hl' hr'

/-- The form of `sl_swap` with the two sides exchanged. -/
lemma sl_swap_symm {g h : Generator I} {u v r l r' l' : SignedSequence I} (m : SignedSequence I)
    (hl' : l' = u ++ g.source ++ m) (hr' : r' = m ++ h.target ++ v)
    (hr : r = m ++ h.source ++ v) (hl : l = u ++ g.target ++ m) :
    sl C lam l' h v * sl C lam u g r' = sl C lam u g r * sl C lam l h v :=
  (sl_swap C m hr hl hl' hr').symm

lemma idU_mul_toU_mul {a b : (quiver R).DiagramAlgebra k}
    (ha : a ∈ (quiver R).diagrams k [] []) (hb : b ∈ (quiver R).diagrams k [] []) :
    idU C lam [] * toU C lam (a * b) = idU C lam [] * toU C lam a * (idU C lam [] * toU C lam b) :=
  idArrow_mul_toArrows_mul (S := cyclicPresentation C) ha hb

lemma idU_mul_toU_comm {a b : (quiver R).DiagramAlgebra k}
    (ha : a ∈ (quiver R).diagrams k [] []) (hb : b ∈ (quiver R).diagrams k [] []) :
    idU C lam [] * toU C lam a * (idU C lam [] * toU C lam b) =
      idU C lam [] * toU C lam b * (idU C lam [] * toU C lam a) :=
  idArrow_mul_toArrows_comm (S := cyclicPresentation C) ha hb

/-- A relation of `U(g)` with strands added on both sides, as an equation of 2-arrows. -/
lemma toU_relation {w : X} {u v s t : SignedSequence I} {a b : (quiver R).DiagramAlgebra k}
    (hw : lam + R.seqWeight v = w) (h : CyclicRelation C w s t a b) :
    idU C lam (u ++ s ++ v) * toU C lam ((quiver R).whisker k u v a) =
      idU C lam (u ++ s ++ v) * toU C lam ((quiver R).whisker k u v b) := by
  subst hw
  exact Congr.toArrows_whisker (S := cyclicPresentation C)
    (Congr.of_relation_sub (S := cyclicPresentation C) h.relation)
    h.mem_diagrams.1 h.mem_diagrams.2

section Moves

variable (i : I)

/-- A dot moves down through the sideways crossing from `F E` to `E F`. -/
lemma sideFE_dot :
    sl C lam [neg i, pos i] (.cup (pos i)) [] * sl C lam [neg i] (.crossUp i i) [neg i] *
        sl C lam [] (.cap (neg i)) [pos i, neg i] * sl C lam [] (.dot (pos i)) [neg i] =
      sl C lam [neg i] (.dot (pos i)) [] *
          (sl C lam [neg i, pos i] (.cup (pos i)) [] * sl C lam [neg i] (.crossUp i i) [neg i] *
            sl C lam [] (.cap (neg i)) [pos i, neg i]) -
        sl C lam [] (.cap (neg i)) [] * sl C lam [] (.cup (pos i)) [] := by
  have hN := toU_relation C (u := [neg i]) (v := [neg i]) (lam := lam) rfl
    (CyclicRelation.nilHeckeLeft _ i)
  simp only [dotAt, map_sub, map_mul, map_one, whisker_slice, mul_sub, toU_slice, mul_one,
    List.append_nil, List.cons_append, List.nil_append] at hN
  have e1 : idU C lam [neg i, pos i, pos i, neg i] *
      sl C lam [neg i] (.dot (pos i)) [pos i, neg i] =
      sl C lam [neg i] (.dot (pos i)) [pos i, neg i] :=
    idU_mul_sl C _ _ _ rfl
  have e2 : idU C lam [neg i, pos i, pos i, neg i] * sl C lam [neg i] (.crossUp i i) [neg i] =
      sl C lam [neg i] (.crossUp i i) [neg i] :=
    idU_mul_sl C _ _ _ rfl
  rw [← mul_assoc, ← mul_assoc, e1, e2] at hN
  have e3 : idU C lam [neg i, pos i, pos i, neg i] * sl C lam [] (.cap (neg i)) [pos i, neg i] =
      sl C lam [] (.cap (neg i)) [pos i, neg i] :=
    idU_mul_sl C _ _ _ rfl
  have s1 : sl C lam [] (.cap (neg i)) [pos i, neg i] * sl C lam [] (.dot (pos i)) [neg i] =
      sl C lam [neg i, pos i] (.dot (pos i)) [neg i] * sl C lam [] (.cap (neg i)) [pos i, neg i] :=
    sl_swap C [] rfl rfl rfl rfl
  have s2 : sl C lam [neg i] (.dot (pos i)) [] * sl C lam [neg i, pos i] (.cup (pos i)) [] =
      sl C lam [neg i, pos i] (.cup (pos i)) [] * sl C lam [neg i] (.dot (pos i)) [pos i, neg i] :=
    sl_swap C [] rfl rfl rfl rfl
  have s3 : sl C lam [neg i, pos i] (.cup (pos i)) [] *
        sl C lam [] (.cap (neg i)) [pos i, neg i] =
      sl C lam [] (.cap (neg i)) [] * sl C lam [] (.cup (pos i)) [] :=
    sl_swap_symm C [] rfl rfl rfl rfl
  rw [← s3, ← mul_assoc (sl C lam [neg i] (.dot (pos i)) []), ← mul_assoc
    (sl C lam [neg i] (.dot (pos i)) []), s2, mul_assoc, s1]
  have h2 := congrArg (fun a => sl C lam [neg i, pos i] (.cup (pos i)) [] * a *
    sl C lam [] (.cap (neg i)) [pos i, neg i]) hN
  simp only [mul_sub, sub_mul, ← mul_assoc] at h2 ⊢
  rw [mul_assoc _ (idU C lam _) _, e3] at h2
  rw [sub_eq_iff_eq_add] at h2
  rw [h2]
  abel

/-- A dot moves up through the sideways crossing from `E F` to `F E`. -/
lemma dot_sideEF :
    sl C lam [] (.dot (pos i)) [neg i] *
        (sl C lam [] (.cup (neg i)) [pos i, neg i] * sl C lam [neg i] (.crossUp i i) [neg i] *
          sl C lam [neg i, pos i] (.cap (pos i)) []) =
      sl C lam [] (.cup (neg i)) [pos i, neg i] * sl C lam [neg i] (.crossUp i i) [neg i] *
          sl C lam [neg i, pos i] (.cap (pos i)) [] * sl C lam [neg i] (.dot (pos i)) [] -
        sl C lam [] (.cap (pos i)) [] * sl C lam [] (.cup (neg i)) [] := by
  have hN := toU_relation C (u := [neg i]) (v := [neg i]) (lam := lam) rfl
    (CyclicRelation.nilHeckeRight _ i)
  simp only [dotAt, map_sub, map_mul, map_one, whisker_slice, mul_sub, toU_slice, mul_one,
    List.append_nil, List.cons_append, List.nil_append] at hN
  have e1 : idU C lam [neg i, pos i, pos i, neg i] * sl C lam [neg i] (.crossUp i i) [neg i] =
      sl C lam [neg i] (.crossUp i i) [neg i] :=
    idU_mul_sl C _ _ _ rfl
  have e2 : idU C lam [neg i, pos i, pos i, neg i] *
        sl C lam [neg i, pos i] (.dot (pos i)) [neg i] =
      sl C lam [neg i, pos i] (.dot (pos i)) [neg i] :=
    idU_mul_sl C _ _ _ rfl
  rw [← mul_assoc, ← mul_assoc, e1, e2] at hN
  have e3 : idU C lam [neg i, pos i, pos i, neg i] * sl C lam [neg i, pos i] (.cap (pos i)) [] =
      sl C lam [neg i, pos i] (.cap (pos i)) [] :=
    idU_mul_sl C _ _ _ rfl
  have s1 : sl C lam [] (.dot (pos i)) [neg i] * sl C lam [] (.cup (neg i)) [pos i, neg i] =
      sl C lam [] (.cup (neg i)) [pos i, neg i] * sl C lam [neg i, pos i] (.dot (pos i)) [neg i] :=
    sl_swap_symm C [] rfl rfl rfl rfl
  have s2 : sl C lam [neg i, pos i] (.cap (pos i)) [] * sl C lam [neg i] (.dot (pos i)) [] =
      sl C lam [neg i] (.dot (pos i)) [pos i, neg i] * sl C lam [neg i, pos i] (.cap (pos i)) [] :=
    sl_swap_symm C [] rfl rfl rfl rfl
  have s3 : sl C lam [] (.cup (neg i)) [pos i, neg i] *
        sl C lam [neg i, pos i] (.cap (pos i)) [] =
      sl C lam [] (.cap (pos i)) [] * sl C lam [] (.cup (neg i)) [] :=
    sl_swap C [] rfl rfl rfl rfl
  rw [← s3, mul_assoc _ (sl C lam [neg i, pos i] (.cap (pos i)) []) _, s2, ← mul_assoc,
    ← mul_assoc,
    s1]
  have h2 := congrArg (fun a => sl C lam [] (.cup (neg i)) [pos i, neg i] * a *
    sl C lam [neg i, pos i] (.cap (pos i)) []) hN
  simp only [mul_sub, sub_mul, ← mul_assoc] at h2 ⊢
  rw [mul_assoc _ (idU C lam _) _, e3] at h2
  rw [← h2]
  abel

end Moves

section Vanishing

variable {i : I} {m : ℕ}

/-- The clockwise circle with few dots vanishes. -/
lemma circleP_eq_zero (h : (m : ℤ) < R.coroot i lam - 1) :
    sl C lam [] (.cup (pos i)) [] * sl C lam [] (.dot (pos i)) [neg i] ^ m *
      sl C lam [] (.cap (pos i)) [] = 0 := by
  have h' := toU_relation C (u := []) (v := []) (lam := lam) (by simp)
    (CyclicRelation.clockwiseNegative lam i m h)
  simp only [clockwiseCircle, map_mul, map_pow, whisker_slice, map_zero, mul_zero, toU_slice,
    List.append_nil] at h'
  rwa [← mul_assoc, ← mul_assoc, idU_mul_sl C [] _ [] (x := []) rfl] at h'

/-- The counterclockwise circle with few dots vanishes. -/
lemma circleN_eq_zero (h : (m : ℤ) < -R.coroot i lam - 1) :
    sl C lam [] (.cup (neg i)) [] * sl C lam [neg i] (.dot (pos i)) [] ^ m *
      sl C lam [] (.cap (neg i)) [] = 0 := by
  have h' := toU_relation C (u := []) (v := []) (lam := lam) (by simp)
    (CyclicRelation.counterclockwiseNegative lam i m h)
  simp only [counterclockwiseCircle, map_mul, map_pow, whisker_slice, map_zero, mul_zero, toU_slice,
    List.append_nil] at h'
  rwa [← mul_assoc, ← mul_assoc, idU_mul_sl C [] _ [] (x := []) rfl] at h'

/-- The right curl to the right of a downward strand vanishes. -/
lemma curlRight_eq_zero (h : 1 ≤ R.coroot i lam) :
    sl C lam [neg i, pos i] (.cup (pos i)) [] * sl C lam [neg i] (.crossUp i i) [neg i] *
      sl C lam [neg i, pos i] (.cap (pos i)) [] = 0 := by
  have h' := toU_relation C (u := [neg i]) (v := []) (lam := lam) (by simp)
    (CyclicRelation.curlRight lam i)
  rw [show (1 - R.coroot i lam).toNat = 0 by omega] at h'
  simp only [map_mul, whisker_slice, Finset.range_zero, Finset.sum_empty, neg_zero, map_zero,
    mul_zero, toU_slice, List.append_nil, List.nil_append, List.cons_append] at h'
  have e : idU C lam [neg i, pos i] * sl C lam [neg i, pos i] (.cup (pos i)) [] =
      sl C lam [neg i, pos i] (.cup (pos i)) [] := idU_mul_sl C _ _ _ rfl
  rwa [← mul_assoc, ← mul_assoc, e] at h'

/-- The left curl to the left of a downward strand vanishes. -/
lemma curlLeft_eq_zero (h : R.coroot i lam ≤ -1) :
    sl C lam [] (.cup (neg i)) [pos i, neg i] * sl C lam [neg i] (.crossUp i i) [neg i] *
      sl C lam [] (.cap (neg i)) [pos i, neg i] = 0 := by
  have h' := toU_relation C (u := []) (v := [neg i]) (lam := lam)
    (w := lam + R.seqWeight [neg i]) rfl (CyclicRelation.curlLeft _ i)
  rw [show lam + R.seqWeight [neg i] + R.root i = lam by simp [RootDatum.seqWeight], show (R.coroot i lam + 1).toNat = 0 by omega] at h'
  simp only [map_mul, whisker_slice, Finset.range_zero, Finset.sum_empty, map_zero,
    mul_zero, toU_slice, List.append_nil, List.nil_append, List.cons_append] at h'
  have e : idU C lam [pos i, neg i] * sl C lam [] (.cup (neg i)) [pos i, neg i] =
      sl C lam [] (.cup (neg i)) [pos i, neg i] := idU_mul_sl C _ _ _ rfl
  rwa [← mul_assoc, ← mul_assoc, e] at h'

/-- The crossing from `F E` to `E F` kills a counit with few dots. -/
lemma sideFE_dots_capP (h : (m : ℤ) < R.coroot i lam) :
    sl C lam [neg i, pos i] (.cup (pos i)) [] * sl C lam [neg i] (.crossUp i i) [neg i] *
        sl C lam [] (.cap (neg i)) [pos i, neg i] * sl C lam [] (.dot (pos i)) [neg i] ^ m *
      sl C lam [] (.cap (pos i)) [] = 0 := by
  induction m with
  | zero =>
    have s : sl C lam [] (.cap (neg i)) [pos i, neg i] * sl C lam [] (.cap (pos i)) [] =
        sl C lam [neg i, pos i] (.cap (pos i)) [] * sl C lam [] (.cap (neg i)) [] :=
      sl_swap C [] rfl rfl rfl rfl
    rw [pow_zero, mul_one, mul_assoc _ (sl C lam [] (.cap (neg i)) [pos i, neg i]), s,
      ← mul_assoc,
      curlRight_eq_zero C (by omega), zero_mul]
  | succ m ih =>
    have h0 := circleP_eq_zero C (lam := lam) (i := i) (m := m) (by omega)
    rw [pow_succ', ← mul_assoc _ (sl C lam [] (.dot (pos i)) [neg i]), sideFE_dot, sub_mul,
      sub_mul, mul_assoc (sl C lam [neg i] (.dot (pos i)) []) _ _,
      mul_assoc (sl C lam [neg i] (.dot (pos i)) []) _ _, ih (by omega),
      mul_assoc (sl C lam [] (.cap (neg i)) []) _ _,
      mul_assoc (sl C lam [] (.cap (neg i)) []) _ _, h0, mul_zero, mul_zero, sub_zero]

/-- A cup with few dots kills the crossing from `E F` to `F E`. -/
lemma cupP_dots_sideEF (h : (m : ℤ) < R.coroot i lam) :
    sl C lam [] (.cup (pos i)) [] * sl C lam [] (.dot (pos i)) [neg i] ^ m *
      (sl C lam [] (.cup (neg i)) [pos i, neg i] * sl C lam [neg i] (.crossUp i i) [neg i] *
        sl C lam [neg i, pos i] (.cap (pos i)) []) = 0 := by
  induction m with
  | zero =>
    have s : sl C lam [] (.cup (pos i)) [] * sl C lam [] (.cup (neg i)) [pos i, neg i] =
        sl C lam [] (.cup (neg i)) [] * sl C lam [neg i, pos i] (.cup (pos i)) [] :=
      sl_swap_symm C [] rfl rfl rfl rfl
    rw [pow_zero, mul_one, ← mul_assoc, ← mul_assoc, s, mul_assoc, mul_assoc,
      ← mul_assoc (sl C lam [neg i, pos i] (.cup (pos i)) []), curlRight_eq_zero C (by omega),
      mul_zero]
  | succ m ih =>
    have h0 := circleP_eq_zero C (lam := lam) (i := i) (m := m) (by omega)
    rw [pow_succ, ← mul_assoc _ _ (sl C lam [] (.dot (pos i)) [neg i]), mul_assoc _
      (sl C lam [] (.dot (pos i)) [neg i]), dot_sideEF, mul_sub, ← mul_assoc _ _
      (sl C lam [neg i] (.dot (pos i)) []), ih (by omega), ← mul_assoc, h0, zero_mul, zero_mul,
      sub_zero]

/-- A unit with few dots kills the crossing from `F E` to `E F`. -/
lemma cupN_dots_sideFE (h : (m : ℤ) < -R.coroot i lam) :
    sl C lam [] (.cup (neg i)) [] * sl C lam [neg i] (.dot (pos i)) [] ^ m *
      (sl C lam [neg i, pos i] (.cup (pos i)) [] * sl C lam [neg i] (.crossUp i i) [neg i] *
        sl C lam [] (.cap (neg i)) [pos i, neg i]) = 0 := by
  induction m with
  | zero =>
    have s : sl C lam [] (.cup (neg i)) [] * sl C lam [neg i, pos i] (.cup (pos i)) [] =
        sl C lam [] (.cup (pos i)) [] * sl C lam [] (.cup (neg i)) [pos i, neg i] :=
      sl_swap C [] rfl rfl rfl rfl
    rw [pow_zero, mul_one, ← mul_assoc, ← mul_assoc, s, mul_assoc, mul_assoc,
      ← mul_assoc (sl C lam [] (.cup (neg i)) [pos i, neg i]), curlLeft_eq_zero C (by omega),
      mul_zero]
  | succ m ih =>
    have h0 := circleN_eq_zero C (lam := lam) (i := i) (m := m) (by omega)
    have hd := sideFE_dot C (lam := lam) i
    rw [eq_sub_iff_add_eq] at hd
    rw [pow_succ, ← mul_assoc _ _ (sl C lam [neg i] (.dot (pos i)) []), mul_assoc _
      (sl C lam [neg i] (.dot (pos i)) []), ← hd, mul_add, ← mul_assoc _ _
      (sl C lam [] (.dot (pos i)) [neg i]), ih (by omega), ← mul_assoc, h0, zero_mul, zero_mul,
      add_zero]

/-- The crossing from `E F` to `F E` kills a cap with few dots. -/
lemma sideEF_dots_capN (h : (m : ℤ) < -R.coroot i lam) :
    sl C lam [] (.cup (neg i)) [pos i, neg i] * sl C lam [neg i] (.crossUp i i) [neg i] *
        sl C lam [neg i, pos i] (.cap (pos i)) [] * sl C lam [neg i] (.dot (pos i)) [] ^ m *
      sl C lam [] (.cap (neg i)) [] = 0 := by
  induction m with
  | zero =>
    have s : sl C lam [neg i, pos i] (.cap (pos i)) [] * sl C lam [] (.cap (neg i)) [] =
        sl C lam [] (.cap (neg i)) [pos i, neg i] * sl C lam [] (.cap (pos i)) [] :=
      sl_swap_symm C [] rfl rfl rfl rfl
    rw [pow_zero, mul_one, mul_assoc _ (sl C lam [neg i, pos i] (.cap (pos i)) []), s,
      ← mul_assoc,
      curlLeft_eq_zero C (by omega), zero_mul]
  | succ m ih =>
    have h0 := circleN_eq_zero C (lam := lam) (i := i) (m := m) (by omega)
    have hd := dot_sideEF C (lam := lam) i
    rw [eq_sub_iff_add_eq] at hd
    rw [pow_succ', ← mul_assoc _ (sl C lam [neg i] (.dot (pos i)) []), ← hd, add_mul, add_mul,
      mul_assoc (sl C lam [] (.dot (pos i)) [neg i]) _ _,
      mul_assoc (sl C lam [] (.dot (pos i)) [neg i]) _ _, ih (by omega),
      mul_assoc (sl C lam [] (.cap (pos i)) []) _ _,
      mul_assoc (sl C lam [] (.cap (pos i)) []) _ _, h0, mul_zero, mul_zero, add_zero]

end Vanishing

section Grassmann

/-- The fake bubbles that the recursion defines invert the circles, in any ring. -/
lemma sum_fake_mul_circle {A : Type*} [Ring A] [Algebra k A] (e : A) (c : kˣ) (N : ℕ)
    (F z : ℕ → A) (he : e * e = e) (hF : F 0 = (c⁻¹ : kˣ).1 • e)
    (hrec : ∀ j, j + 1 < N →
      F (j + 1) = -(c⁻¹ : kˣ).1 •
        ∑ a ∈ Finset.range (j + 1), F a * z (N - 1 + (j + 1 - a)))
    (hFe : ∀ j, F j * e = F j) (hneg : ∀ s, s + 1 < N → z s = 0)
    (hdeg : 1 ≤ N → z (N - 1) = (c : k) • e) {m l : ℕ} (hm : m < N) (hl : l < N) :
    ∑ b ∈ Finset.range (N - m), F (N - 1 - m - b) * z (b + l) = if m = l then e else 0 := by
  have key : ∀ T, T < N → ∑ a ∈ Finset.range (T + 1), F a * z (N - 1 + (T - a)) =
      if T = 0 then e else 0 := by
    intro T hT
    rw [Finset.sum_range_succ, Nat.sub_self, Nat.add_zero, hdeg (by omega)]
    cases T with
    | zero => simp [hF, he, smul_smul]
    | succ j =>
      rw [if_neg (Nat.succ_ne_zero j), mul_smul_comm, hFe, hrec j hT, smul_smul, mul_neg,
        Units.mul_inv, neg_smul, one_smul, add_neg_cancel]
  rw [← Finset.sum_range_reflect]
  rcases lt_or_ge l m with hlm | hlm
  · rw [if_neg (by omega)]
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [Finset.mem_range] at ha
    rw [hneg _ (by omega), mul_zero]
  · have hk := key (l - m) (by omega)
    simp only [show (l - m = 0) = (m = l) from propext
      ⟨fun h => by omega, fun h => by omega⟩] at hk
    rw [← hk]
    refine (Finset.sum_subset (s₁ := Finset.range (l - m + 1)) (fun a ha => ?_)
      fun a ha ha' => ?_).symm.trans (Finset.sum_congr rfl fun a ha => ?_)
    · simp only [Finset.mem_range] at ha ⊢; omega
    · simp only [Finset.mem_range] at ha ha'
      rw [hneg _ (by omega), mul_zero]
    · simp only [Finset.mem_range] at ha
      congr 2 <;> omega

/-- The class of the clockwise circle. -/
lemma idU_mul_clockwiseCircle (i : I) (s : ℕ) :
    idU C lam [] * toU C lam (clockwiseCircle k R i s) =
      sl C lam [] (.cup (pos i)) [] * sl C lam [] (.dot (pos i)) [neg i] ^ s *
        sl C lam [] (.cap (pos i)) [] := by
  simp only [clockwiseCircle, map_mul, map_pow, toU_slice]
  rw [← mul_assoc, ← mul_assoc, idU_mul_sl C [] _ [] (x := []) rfl]

/-- The class of the counterclockwise circle. -/
lemma idU_mul_counterclockwiseCircle (i : I) (s : ℕ) :
    idU C lam [] * toU C lam (counterclockwiseCircle k R i s) =
      sl C lam [] (.cup (neg i)) [] * sl C lam [neg i] (.dot (pos i)) [] ^ s *
        sl C lam [] (.cap (neg i)) [] := by
  simp only [counterclockwiseCircle, map_mul, map_pow, toU_slice]
  rw [← mul_assoc, ← mul_assoc, idU_mul_sl C [] _ [] (x := []) rfl]

/-- A closed combination absorbs the identity of the empty path on the right. -/
lemma idU_mul_toU_mul_idU {a : (quiver R).DiagramAlgebra k}
    (ha : a ∈ (quiver R).diagrams k [] []) :
    idU C lam [] * toU C lam a * idU C lam [] = idU C lam [] * toU C lam a := by
  have h : idU C lam [] * toU C lam a = (cyclicPresentation C).arrow lam [] [] ⟨a, ha⟩ :=
    idArrow_mul_toArrows (S := cyclicPresentation C) ha
  rw [h, idU, arrow_mul_idArrow]

variable {i : I} {m l : ℕ}

/-- The fake counterclockwise bubbles invert the clockwise circles. -/
lemma clockwise_grassmann (hm : (m : ℤ) < R.coroot i lam) (hl : (l : ℤ) < R.coroot i lam) :
    ∑ b ∈ Finset.range ((R.coroot i lam).toNat - m),
        idU C lam [] * toU C lam
            (scaledCounterclockwiseBubble C i lam ((R.coroot i lam).toNat - 1 - m - b)) *
          (sl C lam [] (.cup (pos i)) [] * sl C lam [] (.dot (pos i)) [neg i] ^ (b + l) *
            sl C lam [] (.cap (pos i)) []) =
      if m = l then idU C lam [] else 0 := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, R.coroot i lam = N :=
    ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
  have hfake : ∀ j, j < N → scaledCounterclockwiseBubble C i lam j =
      fakeScaledCounterclockwiseBubble C i lam j := fun j hj => by
    rw [scaledCounterclockwiseBubble, if_neg (by omega)]
  rw [show (R.coroot i lam).toNat = N by omega]
  refine sum_fake_mul_circle (idU C lam []) (C.c lam i) N
    (fun j => idU C lam [] * toU C lam (scaledCounterclockwiseBubble C i lam j))
    (fun s => sl C lam [] (.cup (pos i)) [] * sl C lam [] (.dot (pos i)) [neg i] ^ s *
      sl C lam [] (.cap (pos i)) []) (idU_mul_self C _) ?_ (fun j hj => ?_)
    (fun j => idU_mul_toU_mul_idU C (scaledCounterclockwiseBubble_mem_diagrams C i lam j))
    (fun s hs => circleP_eq_zero C (by omega)) (fun h => ?_) (by omega) (by omega)
  · rw [hfake 0 (by omega), fakeScaledCounterclockwiseBubble, map_smul, map_one, mul_smul_comm,
      mul_one]
  · rw [hfake _ hj, fakeScaledCounterclockwiseBubble, map_smul, map_sum, mul_smul_comm,
      Finset.mul_sum, Finset.sum_range]
    refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
    rw [idU_mul_toU_mul C
      (hfake a (by omega) ▸ scaledCounterclockwiseBubble_mem_diagrams C i lam a)
      (clockwiseCircle_mem_diagrams i _), idU_mul_clockwiseCircle, hfake a (by omega)]
    congr 4
    omega
  · have h' := toU_relation C (u := []) (v := []) (lam := lam) (by simp)
      (CyclicRelation.clockwiseDegreeZero lam i (by omega))
    simp only [whisker_nil_nil, map_smul, map_one, List.append_nil, mul_smul_comm, mul_one] at h'
    rw [idU_mul_clockwiseCircle, show (R.coroot i lam - 1).toNat = N - 1 by omega] at h'
    exact h'

/-- The fake clockwise bubbles invert the counterclockwise circles. -/
lemma counterclockwise_grassmann (hm : (m : ℤ) < -R.coroot i lam)
    (hl : (l : ℤ) < -R.coroot i lam) :
    ∑ a ∈ Finset.range ((-R.coroot i lam).toNat - l),
        sl C lam [] (.cup (neg i)) [] * sl C lam [neg i] (.dot (pos i)) [] ^ (m + a) *
            sl C lam [] (.cap (neg i)) [] *
          (idU C lam [] * toU C lam
            (scaledClockwiseBubble C i lam ((-R.coroot i lam).toNat - 1 - l - a))) =
      if m = l then idU C lam [] else 0 := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, -R.coroot i lam = N :=
    ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
  have hfake : ∀ j, j < N → scaledClockwiseBubble C i lam j =
      fakeScaledClockwiseBubble C i lam j := fun j hj => by
    rw [scaledClockwiseBubble, if_neg (by omega)]
  rw [show (-R.coroot i lam).toNat = N by omega,
    show (if m = l then idU C lam [] else 0) = (if l = m then idU C lam [] else 0) by
      simp [eq_comm]]
  have h := sum_fake_mul_circle (idU C lam []) (C.c lam i)⁻¹ N
    (fun j => idU C lam [] * toU C lam (scaledClockwiseBubble C i lam j))
    (fun s => sl C lam [] (.cup (neg i)) [] * sl C lam [neg i] (.dot (pos i)) [] ^ s *
      sl C lam [] (.cap (neg i)) []) (idU_mul_self C _) ?_ (fun j hj => ?_)
    (fun j => idU_mul_toU_mul_idU C (scaledClockwiseBubble_mem_diagrams C i lam j))
    (fun s hs => circleN_eq_zero C (by omega)) (fun h => ?_) (m := l) (l := m) (by omega)
    (by omega)
  · rw [← h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [add_comm m a, ← idU_mul_counterclockwiseCircle, idU_mul_toU_comm C
      (counterclockwiseCircle_mem_diagrams i _) (scaledClockwiseBubble_mem_diagrams C i lam _)]
  · rw [hfake 0 (by omega), fakeScaledClockwiseBubble, map_smul, map_one, mul_smul_comm,
      mul_one, inv_inv]
  · rw [hfake _ hj, fakeScaledClockwiseBubble, map_smul, map_sum, mul_smul_comm,
      Finset.mul_sum, Finset.sum_range, inv_inv]
    refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
    rw [idU_mul_toU_mul C
      (hfake a (by omega) ▸ scaledClockwiseBubble_mem_diagrams C i lam a)
      (counterclockwiseCircle_mem_diagrams i _), idU_mul_counterclockwiseCircle,
      hfake a (by omega)]
    congr 4
    omega
  · have h' := toU_relation C (u := []) (v := []) (lam := lam) (by simp)
      (CyclicRelation.counterclockwiseDegreeZero lam i (by omega))
    simp only [whisker_nil_nil, map_smul, map_one, List.append_nil, mul_smul_comm, mul_one] at h'
    rw [idU_mul_counterclockwiseCircle, show (-R.coroot i lam - 1).toNat = N - 1 by omega] at h'
    exact h'

end Grassmann

end CategorifiedQuantumGroup

end Canon

end
