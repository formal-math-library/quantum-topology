import Canon.Other.Proofs.Lemmas.KnotPolynomial.GaussSum.Quadratic
import Canon.Other.Proofs.Lemmas.KnotPolynomial.GaussSum.ResolutionColouring
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Gauss sums on the resolutions of a shaded diagram

For a prime `p` a resolution gets the sum, over the differences of potentials on the shaded
faces, of Gauss weights at straight crossings, of `√p` times a delta at smoothings that join
shaded faces and of one at the others. Up to the normalisation, its squared modulus is the number
of colourings of the resolution.
-/

noncomputable section

open Finset Module

namespace Canon

/-- The weight at a crossing of a difference `t` of shaded potentials, by the passage `j`,
whether the first corner is shaded and whether the slots `1` and `3` are lower. -/
def crossingWeight (p : ℕ) [NeZero p] (j : Fin 3) (sh b : Bool) (t : ZMod p) : ℂ :=
  if j = 2 then ZMod.stdAddChar ((if sh ^^ b then 1 else -1) * t ^ 2)
  else if decide (j = 0) = sh then (if t = 0 then (Real.sqrt p : ℂ) else 0)
  else 1

namespace UnorientedDiagram

variable {D : UnorientedDiagram}

namespace Shading

variable (s : D.Shading) (p : ℕ) [Fact p.Prime]

open Classical in
/-- The unnormalised Gauss sum of a resolution. -/
def stateSum (π : Fin D.numCrossings → Fin 3) (o : Fin D.numCrossings → Bool) : ℂ :=
  ∑ k : s.faceDiffs (ZMod p), ∏ c, crossingWeight p (π c) (s.shaded (c, 0)) (o c) (k.1 c)

/-- The normalised Gauss sum of a resolution, `1` on a circle. -/
def gaussValue (π : Fin D.numCrossings → Fin 3) (o : Fin D.numCrossings → Bool) : ℂ :=
  ((Real.sqrt p ^ ((D.numPieces : ℤ) - 1 - finrank (ZMod p) (s.faceDiffs (ZMod p))) : ℝ) : ℂ) *
    s.stateSum p π o

variable {s} {p}

/-- The relation of a resolution on a pair of differences, crossing by crossing. -/
theorem stepRelation_eq_zero_iff {F : Type*} [Field F] (j : Fin 3) (sh b : Bool) (k l : F) :
    stepRelation F j b (if sh then k else l) (if sh then l else k) = 0 ↔
      ((j ≠ 2 ∧ decide (j = 0) = sh → k = 0) ∧ (j ≠ 2 ∧ decide (j = 0) ≠ sh → l = 0) ∧
        (j = 2 → l = (if b then -1 else 1) * k)) := by
  fin_cases j <;> cases sh <;> cases b <;> simp [stepRelation] <;>
    constructor <;> intro h <;>
      first | linear_combination h | linear_combination -h

/-- The squared modulus of the Gauss sum of a resolution. -/
theorem normSq_stateSum (hp : p ≠ 2) (hD : D.IsPlanar) (π : Fin D.numCrossings → Fin 3)
    (o : Fin D.numCrossings → Bool) :
    Complex.normSq (s.stateSum p π o) =
      (p : ℝ) ^ finrank (ZMod p) (s.faceDiffs (ZMod p)) *
        (p : ℝ) ^ finrank (ZMod p) (s.stepPairs (ZMod p) π o) := by
  classical
  let J : Fin D.numCrossings → Prop := fun c => π c ≠ 2 ∧ decide (π c = 0) = s.shaded (c, 0)
  let ε : Fin D.numCrossings → ZMod p := fun c => if s.shaded (c, 0) ^^ o c then 1 else -1
  let W : (s.faceDiffs (ZMod p) × (Fin D.numCrossings → ZMod p)) → Fin D.numCrossings → ZMod p :=
    fun v c =>
    if π c = 2 then ε c * v.1.1 c else if J c then v.2 c else 0
  let Z : (s.faceDiffs (ZMod p) × (Fin D.numCrossings → ZMod p)) → Fin D.numCrossings → ZMod p :=
    fun v c => if J c then v.1.1 c else 0
  let Q : (s.faceDiffs (ZMod p) × (Fin D.numCrossings → ZMod p)) → ZMod p := fun v => ∑ c,
    (if π c = 2 then ε c * v.1.1 c ^ 2 else if J c then 2 * v.2 c * v.1.1 c else 0)
  let B : (s.faceDiffs (ZMod p) × (Fin D.numCrossings → ZMod p)) →
    (s.faceDiffs (ZMod p) × (Fin D.numCrossings → ZMod p)) →+ ZMod p := fun v => AddMonoidHom.mk'
    (fun y => ∑ c, 2 * (W v c * y.1.1 c + Z v c * y.2 c)) fun y y' => by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun c _ => ?_
      simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply]
      ring
  have hB : ∀ x y, Q (x + y) = Q x + Q y + B y x := fun x y => by
    simp only [Q, B, W, Z, AddMonoidHom.mk'_apply, ← sum_add_distrib, Prod.fst_add, Prod.snd_add,
      Submodule.coe_add, Pi.add_apply]
    refine sum_congr rfl fun c _ => ?_
    by_cases h2 : π c = 2
    · simp [h2, J]; ring
    · by_cases hJ : J c <;> simp [h2, hJ]; ring
  have hQ : ∀ x, B x x = 2 * Q x := fun x => by
    simp only [Q, B, W, Z, AddMonoidHom.mk'_apply, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    by_cases h2 : π c = 2
    · simp only [h2, show ¬ J c from fun h => h.1 h2, if_true, if_false]; ring
    · by_cases hJ : J c <;> simp only [h2, hJ, if_true, if_false] <;> ring
  -- summing over the auxiliary variables gives the weights
  let f : Fin D.numCrossings → ℝ := fun c => if J c then Real.sqrt p else p
  have hraw : ∑ v, ZMod.stdAddChar (Q v) = ((∏ c, f c : ℝ) : ℂ) * s.stateSum p π o := by
    rw [stateSum, Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    push_cast
    simp only [Q, stdAddChar_sum]
    rw [← prod_mul_distrib, ← Fintype.prod_sum fun c w => ZMod.stdAddChar
      (if π c = 2 then ε c * k.1 c ^ 2 else if J c then 2 * w * k.1 c else 0)]
    refine prod_congr rfl fun c _ => ?_
    by_cases h2 : π c = 2
    · simp [h2, J, f, crossingWeight, ε]
    · by_cases hJ : J c
      · have hs : decide (π c = 0) = s.shaded (c, 0) := hJ.2
        simp only [h2, if_false, hJ, if_true, f, crossingWeight, hs]
        have hsum := AddChar.sum_mulShift (2 * k.1 c) (ZMod.isPrimitive_stdAddChar p)
        simp only [ZMod.card] at hsum
        rw [sum_congr rfl fun w _ => show ZMod.stdAddChar (2 * w * k.1 c) =
          ZMod.stdAddChar (w * (2 * k.1 c)) by ring_nf, hsum]
        have h20 : (2 : ZMod p) ≠ 0 := fun h => hp ((Nat.prime_dvd_prime_iff_eq Fact.out
          Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h)))
        by_cases hk : k.1 c = 0
        · simp [hk, ← Complex.ofReal_mul]
        · simp [hk, h20]
      · have hs : decide (π c = 0) ≠ s.shaded (c, 0) := fun e => hJ ⟨h2, e⟩
        simp [h2, hJ, f, crossingWeight, hs]
  -- the radical is that of pairs of differences, with free values off the joins
  have hrad : ∀ y : (s.faceDiffs (ZMod p) × (Fin D.numCrossings → ZMod p)), (∀ x, B y x = 0) ↔
      (∀ c, J c → y.1.1 c = 0) ∧ (fun c => s.sign (ZMod p) c * W y c) ∈ s.swap.faceDiffs
        (ZMod p) := by
    intro y
    have h20 : (2 : ZMod p) ≠ 0 := fun h => hp ((Nat.prime_dvd_prime_iff_eq Fact.out
      Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h)))
    rw [mem_faceDiffs_iff (s := s.swap) hD, swap_swap]
    have hsgn : ∀ c (a b : ZMod p), s.swap.sign (ZMod p) c * (s.sign (ZMod p) c * a) * b =
        -(a * b) :=
      fun c a b => by rw [sign_swap]; linear_combination -(a * b) * s.sign_mul_self (F := ZMod p) c
    simp only [hsgn, sum_neg_distrib, neg_eq_zero]
    refine ⟨fun h => ⟨fun c hc => ?_, fun l hl => ?_⟩, fun ⟨h1, h2⟩ x => ?_⟩
    · have := h (0, Pi.single c 1)
      simp only [B, AddMonoidHom.mk'_apply, ZeroMemClass.coe_zero, Pi.zero_apply, mul_zero,
        zero_add] at this
      rw [Fintype.sum_eq_single c fun d hd => by simp [hd]] at this
      simpa [Z, hc, h20] using this
    · have := h (⟨l, hl⟩, 0)
      simpa [B, ← mul_sum, h20] using this
    · simp only [B, AddMonoidHom.mk'_apply, ← mul_sum, sum_add_distrib, h2 x.1.1 x.1.2, zero_add]
      rw [sum_eq_zero, mul_zero]
      intro c _
      by_cases hc : J c <;> simp [Z, hc, h1]
  have hε : ∀ c, s.sign (ZMod p) c * ε c = if o c then -1 else 1 := fun c => by
    unfold sign; simp only [ε]; cases s.shaded (c, 0) <;> cases o c <;> simp
  let e : {y : (s.faceDiffs (ZMod p) × (Fin D.numCrossings → ZMod p)) // ∀ x, B y x = 0} ≃
      s.stepPairs (ZMod p) π o × ({c // ¬ J c} → ZMod p) :=
    { toFun := fun y => (⟨(y.1.1.1, fun c => s.sign (ZMod p) c * W y.1 c), y.1.1.2,
          ((hrad y.1).1 y.2).2, fun c => by
            refine (stepRelation_eq_zero_iff _ _ _ _ _).2
              ⟨fun h => ((hrad y.1).1 y.2).1 c h, fun ⟨h2, hs⟩ => ?_, fun h2 => ?_⟩
            · simp [W, h2, J, hs]
            · simp only [W, h2, if_true, ← mul_assoc, hε]⟩, fun c => y.1.2 c.1)
      invFun := fun q => ⟨(⟨q.1.1.1, q.1.2.1⟩, fun c =>
          if h : J c then s.sign (ZMod p) c * q.1.1.2 c else q.2 ⟨c, h⟩), by
        refine (hrad _).2 ⟨fun c hc => ((stepRelation_eq_zero_iff _ _ _ _ _).1
            (q.1.2.2.2 c)).1 hc, ?_⟩
        refine Eq.mpr (congrArg (· ∈ s.swap.faceDiffs (ZMod p)) (funext fun c => ?_)) q.1.2.2.1
        obtain ⟨-, hl, hst⟩ := (stepRelation_eq_zero_iff _ _ _ _ _).1 (q.1.2.2.2 c)
        by_cases h2 : π c = 2
        · simp only [W, h2, if_true, ← mul_assoc, hε, hst h2]
        · by_cases hc : J c
          · simp [W, h2, hc, ← mul_assoc, sign_mul_self]
          · simp [W, h2, hc, hl ⟨h2, fun e => hc ⟨h2, e⟩⟩]⟩
      left_inv := fun y => by
        refine Subtype.ext (Prod.ext rfl (funext fun c => ?_))
        by_cases hc : J c
        · simp [W, hc, hc.1, ← mul_assoc, sign_mul_self]
        · simp [hc]
      right_inv := fun q => by
        refine Prod.ext (Subtype.ext (Prod.ext rfl (funext fun c => ?_)))
          (funext fun c => by simp [c.2])
        obtain ⟨-, hl, hst⟩ := (stepRelation_eq_zero_iff _ _ _ _ _).1 (q.1.2.2.2 c)
        by_cases h2 : π c = 2
        · simp only [W, h2, if_true, ← mul_assoc, hε, hst h2]
        · by_cases hc : J c
          · simp [W, h2, hc, ← mul_assoc, sign_mul_self]
          · simp [W, h2, hc, hl ⟨h2, fun e => hc ⟨h2, e⟩⟩] }
  have h := normSq_sum_stdAddChar hp Q B hB hQ
  rw [hraw, map_mul, Complex.normSq_ofReal, Nat.card_congr e, Nat.card_prod, Nat.card_fun,
    Nat.card_zmod, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod,
    Fintype.card_prod, ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod p),
    Nat.card_zmod, Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.card_eq_fintype_card] at h
  push_cast at h
  have hf : (∏ c, f c) * (∏ c, f c) =
      (p : ℝ) ^ D.numCrossings * (p : ℝ) ^ Fintype.card {c // ¬ J c} := by
    rw [← prod_mul_distrib, Fintype.card_subtype, ← prod_const,
      show (p : ℝ) ^ D.numCrossings = ∏ _c : Fin D.numCrossings, (p : ℝ) by simp, prod_filter,
      ← prod_mul_distrib]
    refine prod_congr rfl fun c _ => ?_
    by_cases hc : J c <;> simp [f, hc, Real.mul_self_sqrt]
  rw [hf] at h
  have hne : (p : ℝ) ^ D.numCrossings * (p : ℝ) ^ Fintype.card {c // ¬ J c} ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne p)))
      (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne p)))
  refine mul_left_cancel₀ hne (h.trans ?_)
  ring

/-- The squared modulus of the normalised sum is a `p`-th of the number of colourings, free
circles included. -/
theorem normSq_gaussValue (hp : p ≠ 2) (hD : D.IsPlanar) (π : Fin D.numCrossings → Fin 3)
    (o : Fin D.numCrossings → Bool) :
    Complex.normSq (s.gaussValue p π o) =
      (p : ℝ) ^ ((finrank (ZMod p) (D.stateColourings (ZMod p) π o) + D.numFreeCircles : ℕ) : ℤ) /
        p := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  rw [gaussValue, map_mul, Complex.normSq_ofReal, normSq_stateSum hp hD,
    s.finrank_stateColourings (ZMod p) hD π o, ← mul_zpow, Real.mul_self_sqrt hp0.le,
    ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hp0.ne', ← zpow_add₀ hp0.ne',
    div_eq_mul_inv, ← zpow_sub_one₀ hp0.ne']
  congr 1
  unfold numPieces
  omega

end Shading

end UnorientedDiagram

end Canon
