import Canon.Other.Proofs.DiagramAlgebra.CategorifiedQuantumGroup.Cyclic
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Brundan.Local
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The second cups and caps of a 2-Kac–Moody algebra

For bubble scalars `C` the entries of the inverse comparisons give a cup `1 → E F` and a cap
`F E → 1` and with them dotted circles. In terms of these the entries of the inverse comparisons are
combinations with fake bubbles as coefficients, and the composites with the comparison are the sums
that occur in the curl relations of the categorified quantum group.

## Main statements

* `Canon.TwoKacMoody.Brundan.cupInv_eq_sum`, `Canon.TwoKacMoody.Brundan.capInv_eq_sum`.
* `Canon.TwoKacMoody.Brundan.cupL_mul_sigma`, `Canon.TwoKacMoody.Brundan.sigma_mul_capL`.
-/

noncomputable section

namespace Canon

namespace TwoKacMoody

/-- A convolution inverse on the left solves a convolution equation. -/
lemma sum_antidiagonal_inverse_mul {B : Type*} [Semiring B] {E : B} (F W S T : ℕ → B) (j : ℕ)
    (hFW : ∀ d, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, F p.1 * W p.2 = if d = 0 then E else 0)
    (hT : ∀ l ≤ j, T l = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal l, W p.1 * S p.2) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, F p.1 * T p.2 = E * S j := by
  open PowerSeries in
  have h : (mk F * mk W : PowerSeries B) = C E := by
    ext d
    rw [coeff_mul, coeff_C]
    simpa using hFW d
  have h' := congrArg (PowerSeries.coeff j) (mul_assoc (PowerSeries.mk F) (PowerSeries.mk W)
    (PowerSeries.mk S))
  rw [h, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mul j (PowerSeries.mk F)]
    at h'
  rw [h']
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [hT p.2 (Finset.HasAntidiagonal.mem_antidiagonal.1 hp ▸ Nat.le_add_left _ _),
    PowerSeries.coeff_mul, PowerSeries.coeff_mk]
  simp

/-- A convolution inverse on the right solves a convolution equation. -/
lemma sum_antidiagonal_mul_inverse {B : Type*} [Semiring B] {E : B} (F W S T : ℕ → B) (j : ℕ)
    (hWF : ∀ d, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, W p.1 * F p.2 = if d = 0 then E else 0)
    (hT : ∀ l ≤ j, T l = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal l, S p.1 * W p.2) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, T p.1 * F p.2 = S j * E := by
  open PowerSeries in
  have h : (mk W * mk F : PowerSeries B) = C E := by
    ext d
    rw [coeff_mul, coeff_C]
    simpa using hWF d
  have h' := congrArg (PowerSeries.coeff j) (mul_assoc (PowerSeries.mk S) (PowerSeries.mk W)
    (PowerSeries.mk F))
  rw [h, PowerSeries.coeff_mul_C, PowerSeries.coeff_mk,
    PowerSeries.coeff_mul j (PowerSeries.mk S * PowerSeries.mk W)] at h'
  rw [← h']
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [hT p.1 (Finset.HasAntidiagonal.mem_antidiagonal.1 hp ▸ Nat.le_add_right _ _),
    PowerSeries.coeff_mul, PowerSeries.coeff_mk]
  simp

namespace Brundan

open SignedIndex TwoPresentation CategorifiedQuantumGroup
open GradedTwoQuiver hiding degree source target

variable {I X k : Type*} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [CommRing k]
  {D : CartanDatum I} {R : RootDatum D X} {P : KLRParameters D k}
  (C : BubbleParameters R P) {lam : X}

open TwoKacMoody (Generator)

/-- The second cup of colour `i` in a region of weight `x`. -/
def cupLDiagram (i : I) (x : X) : (qA R).DiagramAlgebra k :=
  if 0 < R.coroot i x then
    (C.c x i : k) • (qA R).slice k [] (Generator.cupInv i (R.coroot i x - 1).toNat) []
  else -(C.c x i : k) • ((qA R).slice k [] (Generator.unit i) [] *
    (qA R).slice k [neg i] (Generator.dot i) [] ^ (-R.coroot i x).toNat *
    (qA R).slice k [] (Generator.crossInv i i) [])

/-- The second cap of colour `i` in a region of weight `x`. -/
def capLDiagram (i : I) (x : X) : (qA R).DiagramAlgebra k :=
  if R.coroot i x < 0 then
    ((C.c x i)⁻¹ : kˣ).1 • (qA R).slice k [] (Generator.capInv i (-R.coroot i x - 1).toNat) []
  else ((C.c x i)⁻¹ : kˣ).1 • ((qA R).slice k [] (Generator.crossInv i i) [] *
    (qA R).slice k [] (Generator.dot i) [neg i] ^ (R.coroot i x).toNat *
    (qA R).slice k [] (Generator.counit i) [])

/-- The clockwise circle with `m` dots in a region of weight `x`. -/
def cwDiagram (i : I) (x : X) (m : ℕ) : (qA R).DiagramAlgebra k :=
  cupLDiagram C i x * (qA R).slice k [] (Generator.dot i) [neg i] ^ m *
    (qA R).slice k [] (Generator.counit i) []

/-- The counterclockwise circle with `m` dots in a region of weight `x`. -/
def ccwDiagram (i : I) (x : X) (m : ℕ) : (qA R).DiagramAlgebra k :=
  (qA R).slice k [] (Generator.unit i) [] * (qA R).slice k [neg i] (Generator.dot i) [] ^ m *
    capLDiagram C i x

/-- The fake clockwise bubble of degree index `j` in a region of weight `x`. -/
def fcwDiagram (i : I) (x : X) : ℕ → (qA R).DiagramAlgebra k
  | 0 => (C.c x i : k) • 1
  | j + 1 => -(C.c x i : k) • ∑ l : Fin (j + 1),
      fcwDiagram i x l * ccwDiagram C i x (((j + 1 - l : ℕ) : ℤ) - R.coroot i x - 1).toNat

/-- The fake counterclockwise bubble of degree index `j` in a region of weight `x`. -/
def fccwDiagram (i : I) (x : X) : ℕ → (qA R).DiagramAlgebra k
  | 0 => ((C.c x i)⁻¹ : kˣ).1 • 1
  | j + 1 => -((C.c x i)⁻¹ : kˣ).1 • ∑ l : Fin (j + 1),
      fccwDiagram i x l * cwDiagram C i x (((j + 1 - l : ℕ) : ℤ) + R.coroot i x - 1).toNat

lemma cupLDiagram_mem (i : I) (x : X) :
    cupLDiagram C i x ∈ (qA R).diagrams k [] [pos i, neg i] := by
  unfold cupLDiagram
  split_ifs <;> refine Submodule.smul_mem _ _ ?_
  · exact slice_mem_diagrams_of_eq _ _ _ rfl rfl
  · exact mul_mem_diagrams (y := [neg i, pos i]) (mul_mem_diagrams (y := [neg i, pos i])
      (slice_mem_diagrams_of_eq _ _ _ rfl rfl)
      (pow_mem_diagrams (slice_mem_diagrams_of_eq _ _ _ rfl rfl) _))
      (slice_mem_diagrams_of_eq _ _ _ rfl rfl)

lemma capLDiagram_mem (i : I) (x : X) :
    capLDiagram C i x ∈ (qA R).diagrams k [neg i, pos i] [] := by
  unfold capLDiagram
  split_ifs <;> refine Submodule.smul_mem _ _ ?_
  · exact slice_mem_diagrams_of_eq _ _ _ rfl rfl
  · exact mul_mem_diagrams (y := [pos i, neg i]) (mul_mem_diagrams (y := [pos i, neg i])
      (slice_mem_diagrams_of_eq _ _ _ rfl rfl)
      (pow_mem_diagrams (slice_mem_diagrams_of_eq _ _ _ rfl rfl) _))
      (slice_mem_diagrams_of_eq _ _ _ rfl rfl)

lemma cwDiagram_mem (i : I) (x : X) (m : ℕ) :
    cwDiagram C i x m ∈ (qA R).diagrams k [] [] :=
  mul_mem_diagrams (y := [pos i, neg i]) (mul_mem_diagrams (cupLDiagram_mem C i x)
    (pow_mem_diagrams (slice_mem_diagrams_of_eq _ _ _ rfl rfl) _))
    (slice_mem_diagrams_of_eq _ _ _ rfl rfl)

lemma ccwDiagram_mem (i : I) (x : X) (m : ℕ) :
    ccwDiagram C i x m ∈ (qA R).diagrams k [] [] :=
  mul_mem_diagrams (y := [neg i, pos i]) (mul_mem_diagrams (y := [neg i, pos i])
    (slice_mem_diagrams_of_eq _ _ _ rfl rfl)
    (pow_mem_diagrams (slice_mem_diagrams_of_eq _ _ _ rfl rfl) _)) (capLDiagram_mem C i x)

lemma fcwDiagram_mem (i : I) (x : X) (j : ℕ) :
    fcwDiagram C i x j ∈ (qA R).diagrams k [] [] := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j <;> rw [fcwDiagram] <;> refine Submodule.smul_mem _ _ ?_
    · exact one_mem_diagrams _
    · exact Submodule.sum_mem _ fun l _ => mul_mem_diagrams (ih l l.2) (ccwDiagram_mem C i x _)

lemma fccwDiagram_mem (i : I) (x : X) (j : ℕ) :
    fccwDiagram C i x j ∈ (qA R).diagrams k [] [] := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j <;> rw [fccwDiagram] <;> refine Submodule.smul_mem _ _ ?_
    · exact one_mem_diagrams _
    · exact Submodule.sum_mem _ fun l _ => mul_mem_diagrams (ih l l.2) (cwDiagram_mem C i x _)

variable (lam)

/-- The scalar of colour `i` in the region to the left of the path `v`. -/
abbrev cc (i : I) (v : SignedSequence I) : kˣ := C.c (lam + R.seqWeight v) i

/-- The second cup between the paths `u` and `v`. -/
def cupLA (u : SignedSequence I) (i : I) (v : SignedSequence I) : (A R P).Arrows lam :=
  loc R P lam u v [] (cupLDiagram C i (lam + R.seqWeight v))

/-- The second cap between the paths `u` and `v`. -/
def capLA (u : SignedSequence I) (i : I) (v : SignedSequence I) : (A R P).Arrows lam :=
  loc R P lam u v [neg i, pos i] (capLDiagram C i (lam + R.seqWeight v))

/-- The clockwise circle with `m` dots between the paths `u` and `v`. -/
def cwA (u : SignedSequence I) (i : I) (v : SignedSequence I) (m : ℕ) : (A R P).Arrows lam :=
  loc R P lam u v [] (cwDiagram C i (lam + R.seqWeight v) m)

/-- The counterclockwise circle with `m` dots between the paths `u` and `v`. -/
def ccwA (u : SignedSequence I) (i : I) (v : SignedSequence I) (m : ℕ) : (A R P).Arrows lam :=
  loc R P lam u v [] (ccwDiagram C i (lam + R.seqWeight v) m)

/-- The fake clockwise bubble between the paths `u` and `v`. -/
def fcwA (u : SignedSequence I) (i : I) (v : SignedSequence I) (j : ℕ) : (A R P).Arrows lam :=
  loc R P lam u v [] (fcwDiagram C i (lam + R.seqWeight v) j)

/-- The fake counterclockwise bubble between the paths `u` and `v`. -/
def fccwA (u : SignedSequence I) (i : I) (v : SignedSequence I) (j : ℕ) : (A R P).Arrows lam :=
  loc R P lam u v [] (fccwDiagram C i (lam + R.seqWeight v) j)

variable {lam} {u v : SignedSequence I} {i : I}

lemma e_mul_cupL {x : SignedSequence I} (h : x = u ++ v) :
    e R P lam x * cupLA C lam u i v = cupLA C lam u i v :=
  e_mul_loc (by simp [h]) _

lemma cupL_mul_e {x : SignedSequence I} (h : x = u ++ pos i :: neg i :: v) :
    cupLA C lam u i v * e R P lam x = cupLA C lam u i v :=
  loc_mul_e (by simp [h]) (cupLDiagram_mem C _ _)

lemma e_mul_capL {x : SignedSequence I} (h : x = u ++ neg i :: pos i :: v) :
    e R P lam x * capLA C lam u i v = capLA C lam u i v :=
  e_mul_loc (by simp [h]) _

lemma capL_mul_e {x : SignedSequence I} (h : x = u ++ v) :
    capLA C lam u i v * e R P lam x = capLA C lam u i v :=
  loc_mul_e (by simp [h]) (capLDiagram_mem C _ _)

/-- The identity of a path commutes with a dot on one of its upward strands. -/
lemma commute_e_xA {x u v : SignedSequence I} {i : I} (h : x = u ++ pos i :: v) :
    Commute (e R P lam x) (xA R P lam u i v) := by
  rw [Commute, SemiconjBy, e_mul_el (by simp [h, Generator.source]),
    el_mul_e (by simp [h, Generator.target])]

lemma e_mul_xpow {x u v : SignedSequence I} {i : I} (h : x = u ++ pos i :: v) (m : ℕ)
    {b : (A R P).Arrows lam} (hb : e R P lam x * b = b) :
    e R P lam x * (xA R P lam u i v ^ m * b) = xA R P lam u i v ^ m * b := by
  rw [← mul_assoc, ((commute_e_xA h).pow_right m).eq, mul_assoc, hb]

lemma cupL_of_pos (h : 0 < height R lam i v) :
    cupLA C lam u i v =
      (cc C lam i v : k) • cupInvA R P lam u i (height R lam i v - 1).toNat v := by
  rw [cupLA, cupLDiagram, if_pos (show 0 < R.coroot i (lam + R.seqWeight v) from h), map_smul]
  exact congrArg _ (loc_slice u v (Generator.cupInv i _))

lemma cupL_of_nonpos (h : height R lam i v ≤ 0) :
    cupLA C lam u i v = -(cc C lam i v : k) • (etaA R P lam u i v *
      (xA R P lam (u ++ [neg i]) i v ^ (-height R lam i v).toNat *
        sigmaInvA R P lam u i i v)) := by
  rw [cupLA, cupLDiagram, if_neg (show ¬0 < R.coroot i (lam + R.seqWeight v) from not_lt.2 h),
    map_smul]
  congr 1
  rw [loc_apply, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, whisker_slice,
    whisker_slice, whisker_slice, toA_slice, toA_slice, toA_slice]
  simp only [List.append_nil, List.nil_append]
  rw [mul_assoc, e_mul_el_mul (by simp [Generator.source])]
  rfl

lemma capL_of_neg (h : height R lam i v < 0) :
    capLA C lam u i v = ((cc C lam i v)⁻¹ : kˣ).1 •
      capInvA R P lam u i (-height R lam i v - 1).toNat v := by
  rw [capLA, capLDiagram, if_pos (show R.coroot i (lam + R.seqWeight v) < 0 from h), map_smul]
  exact congrArg _ (loc_slice u v (Generator.capInv i _))

lemma capL_of_nonneg (h : 0 ≤ height R lam i v) :
    capLA C lam u i v = ((cc C lam i v)⁻¹ : kˣ).1 • (sigmaInvA R P lam u i i v *
      (xA R P lam u i (neg i :: v) ^ (height R lam i v).toNat * epsA R P lam u i v)) := by
  rw [capLA, capLDiagram, if_neg (show ¬R.coroot i (lam + R.seqWeight v) < 0 from not_lt.2 h),
    map_smul]
  congr 1
  rw [loc_apply, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, whisker_slice,
    whisker_slice, whisker_slice, toA_slice, toA_slice, toA_slice]
  simp only [List.append_nil, List.nil_append]
  rw [mul_assoc, e_mul_el_mul (by simp [Generator.source])]
  rfl

lemma cwA_eq (m : ℕ) :
    cwA C lam u i v m =
      cupLA C lam u i v * (xA R P lam u i (neg i :: v) ^ m * epsA R P lam u i v) := by
  rw [cwA, cwDiagram, mul_assoc,
    ← localArrow_mul (S := A R P) u v (cupLDiagram_mem C i _), ← cupLA]
  refine congrArg (cupLA C lam u i v * ·) ?_
  change loc R P lam u v [pos i, neg i] _ = _
  rw [loc_apply, map_mul, map_mul, map_pow, map_pow, whisker_slice, whisker_slice, toA_slice,
    toA_slice]
  simp only [List.append_nil, List.nil_append, List.cons_append, List.append_assoc]
  exact e_mul_xpow rfl m (e_mul_el (by simp [Generator.source]))

lemma ccwA_eq (m : ℕ) :
    ccwA C lam u i v m =
      etaA R P lam u i v * (xA R P lam (u ++ [neg i]) i v ^ m * capLA C lam u i v) := by
  have h₀ : (qA R).slice k [] (Generator.unit i) [] ∈ (qA R).diagrams k [] [neg i, pos i] :=
    slice_mem_diagrams_of_eq _ _ _ rfl rfl
  have h₁ : (qA R).slice k [neg i] (Generator.dot i) [] ^ m ∈
      (qA R).diagrams k [neg i, pos i] [neg i, pos i] :=
    pow_mem_diagrams (slice_mem_diagrams_of_eq _ _ _ rfl rfl) m
  rw [ccwA, ccwDiagram, mul_assoc, ← localArrow_mul (S := A R P) u v h₀,
    ← localArrow_mul (S := A R P) u v h₁]
  rw [show (A R P).localArrow lam u v [] ((qA R).slice k [] (Generator.unit i) []) =
    etaA R P lam u i v from loc_slice u v (Generator.unit i), ← capLA]
  refine congrArg (etaA R P lam u i v * ·) ?_
  change loc R P lam u v [neg i, pos i] _ * _ = _
  rw [loc_apply, map_pow, map_pow, whisker_slice, toA_slice]
  simp only [List.nil_append, List.cons_append, List.append_assoc, mul_assoc]
  exact e_mul_xpow (by simp) m (e_mul_capL C (by simp))

lemma fcwA_zero : fcwA C lam u i v 0 = (cc C lam i v : k) • e R P lam (u ++ v) := by
  rw [fcwA, fcwDiagram, map_smul, loc_one]
  simp

lemma fccwA_zero :
    fccwA C lam u i v 0 = ((cc C lam i v)⁻¹ : kˣ).1 • e R P lam (u ++ v) := by
  rw [fccwA, fccwDiagram, map_smul, loc_one]
  simp

lemma fcwA_succ (j : ℕ) :
    fcwA C lam u i v (j + 1) = -(cc C lam i v : k) • ∑ l : Fin (j + 1),
      fcwA C lam u i v l *
        ccwA C lam u i v (((j + 1 - l : ℕ) : ℤ) - height R lam i v - 1).toNat := by
  rw [fcwA, fcwDiagram, map_smul, map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun l _ =>
    (localArrow_mul (S := A R P) u v (fcwDiagram_mem C i _ l) _).symm)

lemma fccwA_succ (j : ℕ) :
    fccwA C lam u i v (j + 1) = -((cc C lam i v)⁻¹ : kˣ).1 • ∑ l : Fin (j + 1),
      fccwA C lam u i v l *
        cwA C lam u i v (((j + 1 - l : ℕ) : ℤ) + height R lam i v - 1).toNat := by
  rw [fccwA, fccwDiagram, map_smul, map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun l _ =>
    (localArrow_mul (S := A R P) u v (fccwDiagram_mem C i _ l) _).symm)

/-- A clockwise circle of negative degree vanishes and that of degree zero is the scalar. -/
lemma cwA_of_lt (hn : 0 < height R lam i v) {m : ℕ} (hm : (m : ℤ) < height R lam i v) :
    cwA C lam u i v m =
      if (m : ℤ) = height R lam i v - 1 then (cc C lam i v : k) • e R P lam (u ++ v) else 0 := by
  rw [cwA_eq, cupL_of_pos C hn, smul_mul_assoc, cupInv_mul_dottedCounit u i v (by omega) hm]
  split_ifs <;> first | rfl | omega | simp

/-- A counterclockwise circle of negative degree vanishes and that of degree zero is the inverse
scalar. -/
lemma ccwA_of_lt (hn : height R lam i v < 0) {m : ℕ} (hm : (m : ℤ) < -height R lam i v) :
    ccwA C lam u i v m = if (m : ℤ) = -height R lam i v - 1 then
      ((cc C lam i v)⁻¹ : kˣ).1 • e R P lam (u ++ v) else 0 := by
  rw [ccwA_eq, capL_of_neg C hn, mul_smul_comm, mul_smul_comm, ← mul_assoc,
    dottedUnit_mul_capInv u i v hm (by omega)]
  split_ifs <;> first | rfl | omega | simp

/-- The dotted counit meets the comparison. -/
lemma xpow_mul_sigma (u : SignedSequence I) (i : I) (v : SignedSequence I) (m : ℕ) :
    xA R P lam u i (neg i :: v) ^ m * sigmaA R P lam u i i v =
      sigmaA R P lam u i i v * xA R P lam (u ++ [neg i]) i v ^ m -
        ∑ s ∈ Finset.range m, xA R P lam u i (neg i :: v) ^ s *
          (epsA R P lam u i v * etaA R P lam u i v) *
            xA R P lam (u ++ [neg i]) i v ^ (m - 1 - s) := by
  have h := xA_mul_sigma (R := R) (P := P) (lam := lam) u i i v
  rw [if_pos rfl, sub_eq_add_neg] at h
  rw [pow_mul_eq_mul_pow_add h m, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
  rw [mul_assoc, mul_assoc]
  rw [arrows_neg_mul, arrows_mul_neg]

/-- The second cup is killed by the comparison when the height is positive. -/
lemma cupL_mul_sigma_of_pos (h : 0 < height R lam i v) :
    cupLA C lam u i v * sigmaA R P lam u i i v = 0 := by
  rw [cupL_of_pos C h, smul_mul_assoc, cupInv_mul_sigma u i v (by omega), smul_zero]

/-- The comparison kills the second cap when the height is negative. -/
lemma sigma_mul_capL_of_neg (h : height R lam i v < 0) :
    sigmaA R P lam u i i v * capLA C lam u i v = 0 := by
  rw [capL_of_neg C h, mul_smul_comm, sigma_mul_capInv u i v (by omega), smul_zero]

/-- The dotted second cup in terms of the entries of the inverse comparison. -/
lemma cupL_mul_xpow {l : ℕ} (hl : (l : ℤ) < height R lam i v) :
    cupLA C lam u i v * xA R P lam u i (neg i :: v) ^ l =
      ∑ m ∈ Finset.range (height R lam i v).toNat,
        cwA C lam u i v (l + m) * cupInvA R P lam u i m v := by
  have hn : 0 < height R lam i v := by omega
  set x := xA R P lam u i (neg i :: v) with hx
  have hs : cupLA C lam u i v * (x ^ l * (sigmaA R P lam u i i v * sigmaInvA R P lam u i i v)) =
      0 := by
    rw [← mul_assoc (x ^ l), hx, xpow_mul_sigma, sub_mul, mul_sub, mul_assoc,
      ← mul_assoc (cupLA C lam u i v), cupL_mul_sigma_of_pos C hn, zero_mul, zero_sub,
      Finset.sum_mul, Finset.mul_sum, neg_eq_zero]
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [Finset.mem_range] at hs
    simp only [← mul_assoc]
    rw [mul_assoc (cupLA C lam u i v), ← cwA_eq, cwA_of_lt C hn (by omega), if_neg (by omega)]
    simp
  have h := congrArg (fun z => cupLA C lam u i v * (x ^ l * z))
    (rho_mul_inv (R := R) (P := P) (lam := lam) u i v)
  simp only [mul_add, hs, zero_add, Finset.mul_sum] at h
  rw [← ((commute_e_xA (R := R) (P := P) rfl).pow_right l).eq, ← mul_assoc,
    cupL_mul_e C rfl] at h
  rw [← h]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [cwA_eq, pow_add]
  simp only [mul_assoc, hx]

/-- The dotted second cap in terms of the entries of the inverse comparison. -/
lemma xpow_mul_capL {l : ℕ} (hl : (l : ℤ) < -height R lam i v) :
    xA R P lam (u ++ [neg i]) i v ^ l * capLA C lam u i v =
      ∑ m ∈ Finset.range (-height R lam i v).toNat,
        capInvA R P lam u i m v * ccwA C lam u i v (m + l) := by
  have hn : height R lam i v < 0 := by omega
  set x := xA R P lam (u ++ [neg i]) i v with hx
  have hT : sigmaA R P lam u i i v * x ^ l =
      xA R P lam u i (neg i :: v) ^ l * sigmaA R P lam u i i v +
        ∑ s ∈ Finset.range l, xA R P lam u i (neg i :: v) ^ s *
          (epsA R P lam u i v * etaA R P lam u i v) * x ^ (l - 1 - s) := by
    rw [hx, xpow_mul_sigma, sub_add_cancel]
  have hs : sigmaInvA R P lam u i i v * sigmaA R P lam u i i v *
      (x ^ l * capLA C lam u i v) = 0 := by
    rw [mul_assoc, ← mul_assoc (sigmaA R P lam u i i v), hT, add_mul,
      mul_assoc _ (sigmaA _ _ _ _ _ _ _),
      sigma_mul_capL_of_neg C hn, mul_zero, zero_add, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [Finset.mem_range] at hs
    simp only [mul_assoc]
    rw [← ccwA_eq, ccwA_of_lt C hn (by omega), if_neg (by omega)]
    simp
  have h := congrArg (fun z => z * (x ^ l * capLA C lam u i v))
    (inv_mul_rho (R := R) (P := P) (lam := lam) u i v)
  simp only [add_mul, hs, zero_add, Finset.sum_mul] at h
  rw [e_mul_xpow (by simp) l (e_mul_capL C rfl)] at h
  rw [← h]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [ccwA_eq, pow_add]
  simp only [mul_assoc, hx]

lemma commute_fcwA_ccwA (j m : ℕ) :
    Commute (fcwA C lam u i v j) (ccwA C lam u i v m) :=
  localArrow_commute (S := A R P) u v (fcwDiagram_mem C i _ j) (ccwDiagram_mem C i _ m)

lemma fcwA_mul_e (j : ℕ) : fcwA C lam u i v j * e R P lam (u ++ v) = fcwA C lam u i v j :=
  loc_mul_e (by simp) (fcwDiagram_mem C i _ j)

lemma fccwA_mul_e (j : ℕ) : fccwA C lam u i v j * e R P lam (u ++ v) = fccwA C lam u i v j :=
  loc_mul_e (by simp) (fccwDiagram_mem C i _ j)

/-- The fake counterclockwise bubbles invert the clockwise circles. -/
lemma sum_fccwA_mul_cwA (hn : 0 < height R lam i v) (d : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
        fccwA C lam u i v p.1 * cwA C lam u i v ((height R lam i v).toNat - 1 + p.2) =
      if d = 0 then e R P lam (u ++ v) else 0 := by
  have h0 : cwA C lam u i v ((height R lam i v).toNat - 1) =
      (cc C lam i v : k) • e R P lam (u ++ v) := by
    rw [cwA_of_lt C hn (by omega), if_pos (by omega)]
  cases d with
  | zero => simp [h0, fccwA_zero, smul_smul]
  | succ j =>
    rw [if_neg (Nat.succ_ne_zero j), Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ]
    simp only [Nat.sub_self, add_zero, h0]
    rw [mul_smul_comm, fccwA_mul_e, fccwA_succ, smul_smul, mul_neg (cc C lam i v : k),
      Units.mul_inv, arrows_neg_one_smul, Fin.sum_univ_eq_sum_range (fun l => fccwA C lam u i v l *
        cwA C lam u i v (((j + 1 - l : ℕ) : ℤ) + height R lam i v - 1).toNat),
      ← sub_eq_add_neg, sub_eq_zero]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    congr 2
    omega

/-- The fake clockwise bubbles invert the counterclockwise circles. -/
lemma sum_ccwA_mul_fcwA (hn : height R lam i v < 0) (d : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
        ccwA C lam u i v ((-height R lam i v).toNat - 1 + p.1) * fcwA C lam u i v p.2 =
      if d = 0 then e R P lam (u ++ v) else 0 := by
  have h0 : ccwA C lam u i v ((-height R lam i v).toNat - 1) =
      ((cc C lam i v)⁻¹ : kˣ).1 • e R P lam (u ++ v) := by
    rw [ccwA_of_lt C hn (by omega), if_pos (by omega)]
  rw [← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap, ← (commute_fcwA_ccwA C _ _).eq]
  cases d with
  | zero => simp [h0, fcwA_zero, smul_smul]
  | succ j =>
    rw [if_neg (Nat.succ_ne_zero j), Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ]
    simp only [Nat.sub_self, add_zero, h0]
    rw [mul_smul_comm, fcwA_mul_e, fcwA_succ, smul_smul, mul_neg ((cc C lam i v)⁻¹ : kˣ).1,
      Units.inv_mul, arrows_neg_one_smul, Fin.sum_univ_eq_sum_range (fun l => fcwA C lam u i v l *
        ccwA C lam u i v (((j + 1 - l : ℕ) : ℤ) - height R lam i v - 1).toNat),
      ← sub_eq_add_neg, sub_eq_zero]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    congr 2
    omega

/-- The entries `cupInv` in terms of the dotted second cup. -/
theorem cupInv_eq_sum (u : SignedSequence I) (i : I) (v : SignedSequence I) (m : ℕ) :
    cupInvA R P lam u i m v =
      ∑ b ∈ Finset.range ((height R lam i v).toNat - m),
        fccwA C lam u i v ((height R lam i v).toNat - 1 - m - b) *
          (cupLA C lam u i v * xA R P lam u i (neg i :: v) ^ b) := by
  by_cases hm : height R lam i v ≤ m
  · rw [cupInv_eq_zero u i v hm, show (height R lam i v).toNat - m = 0 by omega]
    simp
  have hn : 0 < height R lam i v := by omega
  set N := (height R lam i v).toNat with hN
  have h := sum_antidiagonal_inverse_mul (E := e R P lam (u ++ v))
    (fun d => fccwA C lam u i v d) (fun d => cwA C lam u i v (N - 1 + d))
    (fun s => cupInvA R P lam u i (N - 1 - s) v)
    (fun l => cupLA C lam u i v * xA R P lam u i (neg i :: v) ^ l) (N - 1 - m)
    (sum_fccwA_mul_cwA C hn) ?_
  · rw [show N - 1 - (N - 1 - m) = m by omega, e_mul_el (by simp [Generator.source]),
      ← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    refine h.symm.trans ?_
    rw [show N - m = (N - 1 - m) + 1 by omega]
    simp
  intro l hl
  rw [cupL_mul_xpow C (by omega), ← Finset.sum_range_reflect,
    ← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← hN, ← Finset.sum_subset (Finset.range_subset_range.2 (show l + 1 ≤ N by omega)) fun s hs hs'
      => ?_]
  · refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_range] at hs
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [show l + (N - 1 - s) = N - 1 + (l - s) by omega]
  · rw [Finset.mem_range] at hs hs'
    rw [cwA_of_lt C hn (by omega), if_neg (by omega), zero_mul]

/-- The entries `capInv` in terms of the dotted second cap. -/
theorem capInv_eq_sum (u : SignedSequence I) (i : I) (v : SignedSequence I) (m : ℕ) :
    capInvA R P lam u i m v =
      ∑ a ∈ Finset.range ((-height R lam i v).toNat - m),
        xA R P lam (u ++ [neg i]) i v ^ a * capLA C lam u i v *
          fcwA C lam u i v ((-height R lam i v).toNat - 1 - m - a) := by
  by_cases hm : -height R lam i v ≤ m
  · rw [capInv_eq_zero u i v hm, show (-height R lam i v).toNat - m = 0 by omega]
    simp
  have hn : height R lam i v < 0 := by omega
  set N := (-height R lam i v).toNat with hN
  have h := sum_antidiagonal_mul_inverse (E := e R P lam (u ++ v))
    (fun d => fcwA C lam u i v d) (fun d => ccwA C lam u i v (N - 1 + d))
    (fun s => capInvA R P lam u i (N - 1 - s) v)
    (fun l => xA R P lam (u ++ [neg i]) i v ^ l * capLA C lam u i v) (N - 1 - m)
    (sum_ccwA_mul_fcwA C hn) ?_
  · rw [show N - 1 - (N - 1 - m) = m by omega, el_mul_e (by simp [Generator.target]),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    refine h.symm.trans ?_
    rw [show N - m = (N - 1 - m) + 1 by omega]
  intro l hl
  rw [xpow_mul_capL C (by omega), ← Finset.sum_range_reflect,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← hN,
    ← Finset.sum_subset (Finset.range_subset_range.2 (show l + 1 ≤ N by omega)) fun s hs hs' => ?_]
  · refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_range] at hs
    rw [show N - 1 - s + l = N - 1 + (l - s) by omega]
  · rw [Finset.mem_range] at hs hs'
    rw [ccwA_of_lt C hn (by omega), if_neg (by omega), mul_zero]

/-- The dotted unit meets an entry `capInv` in a fake bubble. -/
lemma smul_dottedUnit_mul_capInv (u : SignedSequence I) (i : I) (v : SignedSequence I) {q : ℕ}
    (hq : q < (-height R lam i v).toNat) :
    (cc C lam i v : k) • (etaA R P lam u i v *
        (xA R P lam (u ++ [neg i]) i v ^ (-height R lam i v).toNat *
          capInvA R P lam u i q v)) =
      -fcwA C lam u i v ((-height R lam i v).toNat - q) := by
  set N := (-height R lam i v).toNat with hN
  rw [capInv_eq_sum C u i v q, ← hN, show N - q = (N - q - 1) + 1 by omega, fcwA_succ,
    arrows_neg_smul, neg_neg, Fin.sum_univ_eq_sum_range (fun l => fcwA C lam u i v l *
      ccwA C lam u i v (((N - q - 1 + 1 - l : ℕ) : ℤ) - height R lam i v - 1).toNat),
    ← Finset.sum_range_reflect _ (N - q - 1 + 1), Finset.mul_sum, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun a ha => ?_)
  rw [Finset.mem_range] at ha
  rw [show N - 1 - q - (N - q - 1 + 1 - 1 - a) = a by omega, (commute_fcwA_ccwA C _ _).eq,
    show (((N - q - 1 + 1 - a : ℕ) : ℤ) - height R lam i v - 1).toNat =
      N + (N - q - 1 + 1 - 1 - a) by omega, ccwA_eq, pow_add]
  simp only [mul_assoc]

/-- The second cup meets the comparison in the sum of the right curl. -/
theorem cupL_mul_sigma (u : SignedSequence I) (i : I) (v : SignedSequence I) :
    cupLA C lam u i v * sigmaA R P lam u i i v =
      -∑ f ∈ Finset.range (1 - height R lam i v).toNat,
        fcwA C lam u i v ((-height R lam i v).toNat - f) *
          (etaA R P lam u i v * xA R P lam (u ++ [neg i]) i v ^ f) := by
  rcases lt_or_ge 0 (height R lam i v) with hn | hn
  · rw [cupL_mul_sigma_of_pos C hn, show (1 - height R lam i v).toNat = 0 by omega]
    simp
  set N := (-height R lam i v).toNat with hN
  have hsum := eq_sub_of_add_eq (inv_mul_rho (R := R) (P := P) (lam := lam) u i v)
  rw [cupL_of_nonpos C hn, ← hN, show (1 - height R lam i v).toNat = N + 1 by omega,
    Finset.sum_range_succ, Nat.sub_self, fcwA_zero, smul_mul_assoc, smul_mul_assoc, mul_assoc,
    mul_assoc, hsum, e_mul_el_mul (by simp [Generator.source]), ← hN, arrows_neg_smul, neg_inj,
    mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum, smul_sub, Finset.smul_sum,
    ← ((commute_e_xA (R := R) (P := P) (by simp)).pow_right N).eq,
    el_mul_e_mul (by simp [Generator.target]), sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
  refine congrArg (· + _) (Finset.sum_congr rfl fun q hq => ?_)
  rw [Finset.mem_range] at hq
  have h := smul_dottedUnit_mul_capInv C u i v hq
  rw [← hN, eq_comm, neg_eq_iff_eq_neg] at h
  rw [h, arrows_neg_mul, neg_inj, smul_mul_assoc]
  simp only [mul_assoc]

/-- The counit with dots meets an entry `cupInv` in a fake bubble. -/
lemma smul_cupInv_mul_dottedCounit (u : SignedSequence I) (i : I) (v : SignedSequence I) {q : ℕ}
    (hq : q < (height R lam i v).toNat) :
    ((cc C lam i v)⁻¹ : kˣ).1 • (cupInvA R P lam u i q v *
        (xA R P lam u i (neg i :: v) ^ (height R lam i v).toNat * epsA R P lam u i v)) =
      -fccwA C lam u i v ((height R lam i v).toNat - q) := by
  set N := (height R lam i v).toNat with hN
  rw [cupInv_eq_sum C u i v q, ← hN, show N - q = (N - q - 1) + 1 by omega, fccwA_succ,
    arrows_neg_smul, neg_neg, Fin.sum_univ_eq_sum_range (fun l => fccwA C lam u i v l *
      cwA C lam u i v (((N - q - 1 + 1 - l : ℕ) : ℤ) + height R lam i v - 1).toNat),
    ← Finset.sum_range_reflect _ (N - q - 1 + 1), Finset.sum_mul]
  refine congrArg _ (Finset.sum_congr rfl fun a ha => ?_)
  rw [Finset.mem_range] at ha
  rw [show N - 1 - q - (N - q - 1 + 1 - 1 - a) = a by omega,
    show (((N - q - 1 + 1 - a : ℕ) : ℤ) + height R lam i v - 1).toNat =
      (N - q - 1 + 1 - 1 - a) + N by omega, cwA_eq, pow_add]
  simp only [mul_assoc]

/-- The comparison meets the second cap in the sum of the left curl. -/
theorem sigma_mul_capL (u : SignedSequence I) (i : I) (v : SignedSequence I) :
    sigmaA R P lam u i i v * capLA C lam u i v =
      ∑ f ∈ Finset.range (height R lam i v + 1).toNat,
        xA R P lam u i (neg i :: v) ^ f * epsA R P lam u i v *
          fccwA C lam u i v ((height R lam i v).toNat - f) := by
  rcases lt_or_ge (height R lam i v) 0 with hn | hn
  · rw [sigma_mul_capL_of_neg C hn, show (height R lam i v + 1).toNat = 0 by omega]
    simp
  set N := (height R lam i v).toNat with hN
  have hsum := eq_sub_of_add_eq (rho_mul_inv (R := R) (P := P) (lam := lam) u i v)
  rw [capL_of_nonneg C hn, ← hN, show (height R lam i v + 1).toNat = N + 1 by omega,
    Finset.sum_range_succ, Nat.sub_self, fccwA_zero, mul_smul_comm, mul_smul_comm,
    ← mul_assoc, hsum, ← hN, sub_mul, Finset.sum_mul, smul_sub, Finset.smul_sum,
    e_mul_xpow rfl N (e_mul_el (by simp [Generator.source])),
    mul_assoc (xA R P lam u i (neg i :: v) ^ N), el_mul_e (by simp [Generator.target]),
    sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
  refine congrArg (· + _) (Finset.sum_congr rfl fun q hq => ?_)
  rw [Finset.mem_range] at hq
  have h := smul_cupInv_mul_dottedCounit C u i v hq
  rw [← hN, eq_comm, neg_eq_iff_eq_neg] at h
  rw [h, arrows_mul_neg, neg_inj, mul_smul_comm]
  simp only [mul_assoc]

end Brundan

end TwoKacMoody

end Canon

end
