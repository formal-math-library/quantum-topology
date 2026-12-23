/-
The normalised bracket of a tangle diagram code is determined by the normalised brackets of its
closures.
-/
import Canon.Lemmas.Tangle.ClosureSum
import Canon.Lemmas.Tangle.PlanarResolve
import Canon.Lemmas.Tangle.ClosureGeometry
import Canon.Lemmas.Tangle.CupReach
import Canon.Lemmas.Tangle.ClosureSwap
import Canon.Lemmas.Tangle.SwapCounts
import Canon.Lemmas.Tangle.ClosureCups
import Canon.Lemmas.Tangle.BracketReindex
import Canon.Lemmas.Tangle.ClosurePlanar

/-!
# Brackets of tangle diagram codes from brackets of their closures

A tangle diagram code with `2 N` end points on the bottom line is closed up to a link diagram
code by joining the end points in consecutive pairs; before that, crossings may be added at
neighbouring end points along a word.  This file shows that the normalised brackets of these
closures determine the normalised bracket of the code, when the closures are planar.

The closed state sum of the code, as a function of the pairing `κ` that closes it up, changes by an
explicit operator when a crossing is added (`TangleB.RawPD.swapOp`): a combination of the identity
and of the operator of a cup and a cap (`TangleB.RawPD.capOp`), which satisfies the Temperley–Lieb
relation `e * e = (q + q⁻¹) • e`.  Two crossings with different strands in front cancel, and two
crossings with the same strand in front are a combination of the identity and a cup and a cap with
coefficient `q - q⁻¹`.  So if the closed state sums of two codes agree at the consecutive pairs
after a fixed word followed by every doubled word, they agree after every word of cups and caps,
that is, at every crossingless pairing, since every crossingless pairing is obtained from the
consecutive pairs by cups and caps.  Finally the pairing between crossingless pairings that counts
closed curves is nondegenerate, and the resolutions of a code that satisfies Euler's formula are
crossingless.

## Main results

* `TangleB.RawPD.capOp_mul_self`, `TangleB.RawPD.swapOp_not_mul_swapOp`,
  `TangleB.RawPD.swapOp_true_mul_self`: the relations between the operators.
* `TangleB.RawPD.vanishesOnDiagrams_of_append_doubled`: separation of the crossingless pairings by
  the words made of a fixed word and a doubled word.
* `TangleB.RawPD.closedFun_swapWord`: the closed state sums of a code with crossings added.
* `TangleB.RawPD.closedSum_eq_sum_coeffSum`: the closed state sum is the pairing of the coefficients
  of the bracket with the closing pairing.
* `TangleB.RawPD.normalizedBracket_eq_of_closeCups`,
  `TangleB.RawPD.normalizedBracket_eq_of_closures`: two oriented codes whose closures have equal
  normalised brackets have equal normalised brackets.
-/

open Equiv LaurentPolynomial

namespace TemperleyLiebB

variable {α : Type*} [DecidableEq α]

/-- A cup and a cap turn a pairing into a pairing. -/
theorem cupCapAt_involutive (u v : α) {κ : Perm α} (h : ∀ x, κ (κ x) = x) (x : α) :
    cupCapAt u v κ (cupCapAt u v κ x) = x := by
  simp only [cupCapAt, Perm.mul_apply, swap_apply_self, h]

/-- A cup and a cap create no fixed point. -/
theorem cupCapAt_apply_ne (u v : α) {κ : Perm α} (h : ∀ x, κ x ≠ x) (x : α) :
    cupCapAt u v κ x ≠ x := by
  intro hx
  apply h (swap (κ u) v x)
  simp only [cupCapAt, Perm.mul_apply] at hx
  have := congrArg (swap (κ u) v) hx
  rwa [swap_apply_self] at this

/-- A cup and a cap at two points that are joined already change nothing. -/
theorem cupCapAt_of_apply_eq {u v : α} {κ : Perm α} (h : κ u = v) : cupCapAt u v κ = κ := by
  ext x
  simp [cupCapAt, h]

end TemperleyLiebB

namespace TangleB

namespace RawPD

open TemperleyLiebB

variable {N : ℕ}

/-- The pairings of `2 N` end points on the bottom line: the involutions without fixed points. -/
abbrev Matching (N : ℕ) : Type :=
  {κ : Perm (Fin (2 * N) ⊕ Fin 0) // (∀ x, κ (κ x) = x) ∧ ∀ x, κ x ≠ x}

/-- The bottom end point at the position `k`. -/
def endL (k : Fin (2 * N - 1)) : Fin (2 * N) ⊕ Fin 0 :=
  Sum.inl ⟨k, by have := k.isLt; omega⟩

/-- The bottom end point at the position `k + 1`. -/
def endR (k : Fin (2 * N - 1)) : Fin (2 * N) ⊕ Fin 0 :=
  Sum.inl ⟨k + 1, by have := k.isLt; omega⟩

/-- The two end points of a position are different. -/
theorem endL_ne_endR (k : Fin (2 * N - 1)) : endL k ≠ endR k := fun h => by
  have := congrArg Fin.val (Sum.inl_injective h)
  simp at this

/-- The pairing with a cup and a cap at the positions `k` and `k + 1`. -/
def Matching.cupCap (k : Fin (2 * N - 1)) (κ : Matching N) : Matching N :=
  ⟨cupCapAt (endL k) (endR k) κ.1, cupCapAt_involutive _ _ κ.2.1, cupCapAt_apply_ne _ _ κ.2.2⟩

/-- The pairing of the bottom end points in consecutive pairs. -/
def Matching.cups (N : ℕ) : Matching N :=
  ⟨cupsPerm N, cupsPerm_cupsPerm N, cupsPerm_ne N⟩

/-- The operator on functions of pairings given by a cup and a cap at the positions `k` and
`k + 1`: a closed curve, with value `q + q⁻¹`, appears when the two end points were joined. -/
noncomputable def capOp (k : Fin (2 * N - 1)) :
    Module.End ℤ[T;T⁻¹] (Matching N → ℤ[T;T⁻¹]) where
  toFun F := fun κ => (if κ.1 (endL k) = endR k then T 1 + T (-1) else 1) * F (κ.cupCap k)
  map_add' F G := by
    funext κ
    simp only [Pi.add_apply, mul_add]
  map_smul' c F := by
    funext κ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The value of the operator of a cup and a cap. -/
theorem capOp_apply (k : Fin (2 * N - 1)) (F : Matching N → ℤ[T;T⁻¹]) (κ : Matching N) :
    capOp k F κ = (if κ.1 (endL k) = endR k then T 1 + T (-1) else 1) * F (κ.cupCap k) := rfl

/-- Two cups and caps at the same place are one, and a closed curve. -/
theorem capOp_mul_self (k : Fin (2 * N - 1)) :
    capOp k * capOp k =
      ((T 1 + T (-1) : ℤ[T;T⁻¹]) • capOp k : Module.End ℤ[T;T⁻¹] (Matching N → ℤ[T;T⁻¹])) := by
  refine LinearMap.ext fun F => funext fun κ => ?_
  have h1 : (κ.cupCap k).1 (endL k) = endR k :=
    cupCapAt_apply_left κ.2.2 (endL_ne_endR k)
  have h2 : (κ.cupCap k).cupCap k = κ.cupCap k := Subtype.ext (cupCapAt_of_apply_eq h1)
  simp only [Module.End.mul_apply, capOp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    if_pos h1, h2]
  ring

/-- The operator on functions of pairings given by a crossing at the positions `k` and `k + 1`:
the sum of its two resolutions with their weights. -/
noncomputable def swapOp (x : Fin (2 * N - 1) × Bool) :
    Module.End ℤ[T;T⁻¹] (Matching N → ℤ[T;T⁻¹]) :=
  (if x.2 then -T (-1) else 1 : ℤ[T;T⁻¹]) • (1 : Module.End ℤ[T;T⁻¹] (Matching N → ℤ[T;T⁻¹])) +
    (if x.2 then 1 else -T (-1) : ℤ[T;T⁻¹]) • capOp x.1

/-- The product of two combinations of the identity and a cup and a cap at one place. -/
theorem smul_one_add_smul_capOp_mul (k : Fin (2 * N - 1)) (a b a' b' : ℤ[T;T⁻¹]) :
    (a • (1 : Module.End ℤ[T;T⁻¹] (Matching N → ℤ[T;T⁻¹])) + b • capOp k) *
        (a' • (1 : Module.End ℤ[T;T⁻¹] (Matching N → ℤ[T;T⁻¹])) + b' • capOp k) =
      (a * a') • (1 : Module.End ℤ[T;T⁻¹] (Matching N → ℤ[T;T⁻¹])) +
        (a * b' + b * a' + b * b' * (T 1 + T (-1))) • capOp k := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul,
    capOp_mul_self]
  module

/-- Two crossings at the same place with different strands in front cancel, up to `-q⁻¹`. -/
theorem swapOp_not_mul_swapOp (k : Fin (2 * N - 1)) (f : Bool) :
    swapOp (N := N) (k, !f) * swapOp (k, f) =
      (-T (-1) : ℤ[T;T⁻¹]) • (1 : Module.End ℤ[T;T⁻¹] (Matching N → ℤ[T;T⁻¹])) := by
  have hT : (T (-1) : ℤ[T;T⁻¹]) * T 1 = 1 := by rw [← T_add]; simp
  have key : ∀ a b a' b' : ℤ[T;T⁻¹], a * a' = -T (-1) →
      a * b' + b * a' + b * b' * (T 1 + T (-1)) = 0 →
      (a • (1 : Module.End ℤ[T;T⁻¹] (Matching N → ℤ[T;T⁻¹])) + b • capOp k) *
        (a' • (1 : Module.End ℤ[T;T⁻¹] (Matching N → ℤ[T;T⁻¹])) + b' • capOp k) =
      (-T (-1) : ℤ[T;T⁻¹]) • (1 : Module.End ℤ[T;T⁻¹] (Matching N → ℤ[T;T⁻¹])) := by
    intro a b a' b' h1 h2
    rw [smul_one_add_smul_capOp_mul, h1, h2, zero_smul, add_zero]
  cases f
  · have h2 : (-T (-1) : ℤ[T;T⁻¹]) * -T (-1) + 1 * 1 + 1 * -T (-1) * (T 1 + T (-1)) = 0 := by
      linear_combination (-1 : ℤ[T;T⁻¹]) * hT
    have := key (-T (-1)) 1 1 (-T (-1)) (by ring) h2
    simpa only [swapOp, Bool.not_false, if_true, Bool.false_eq_true, if_false] using this
  · have h2 : (1 : ℤ[T;T⁻¹]) * 1 + -T (-1) * -T (-1) + -T (-1) * 1 * (T 1 + T (-1)) = 0 := by
      linear_combination (-1 : ℤ[T;T⁻¹]) * hT
    have := key 1 (-T (-1)) (-T (-1)) 1 (by ring) h2
    simpa only [swapOp, Bool.not_true, if_true, Bool.false_eq_true, if_false] using this

/-- Two crossings at the same place with the same strand in front: a full twist. -/
theorem swapOp_true_mul_self (k : Fin (2 * N - 1)) :
    swapOp (N := N) (k, true) * swapOp (k, true) =
      (T (-2) : ℤ[T;T⁻¹]) • (1 : Module.End ℤ[T;T⁻¹] (Matching N → ℤ[T;T⁻¹])) +
        (T 1 - T (-1) : ℤ[T;T⁻¹]) • capOp k := by
  have hTT : (T (-1) : ℤ[T;T⁻¹]) * T (-1) = T (-2) := by rw [← T_add]; rfl
  simp only [swapOp, if_true]
  rw [smul_one_add_smul_capOp_mul]
  congr 2
  · linear_combination hTT
  · ring

/-- The operator of a word of crossings: the first letter acts first. -/
noncomputable def wordOp : List (Fin (2 * N - 1) × Bool) →
    Module.End ℤ[T;T⁻¹] (Matching N → ℤ[T;T⁻¹])
  | [] => 1
  | x :: w => wordOp w * swapOp x

/-- The operator of a concatenation of words. -/
theorem wordOp_append (w w' : List (Fin (2 * N - 1) × Bool)) :
    wordOp (w ++ w') = wordOp w' * wordOp w := by
  induction w with
  | nil => simp [wordOp]
  | cons x w ih => simp only [List.cons_append, wordOp, ih, mul_assoc]

/-- The word with the letters in the opposite order and the other strands in front. -/
def invWord (w : List (Fin (2 * N - 1) × Bool)) : List (Fin (2 * N - 1) × Bool) :=
  (w.map fun x => (x.1, !x.2)).reverse

/-- The operator of the opposite word undoes the operator of a word, up to a power of `-q⁻¹`. -/
theorem wordOp_invWord_mul (w : List (Fin (2 * N - 1) × Bool)) :
    wordOp (invWord w) * wordOp w =
      ((-T (-1)) ^ w.length : ℤ[T;T⁻¹]) • (1 : Module.End ℤ[T;T⁻¹] (Matching N → ℤ[T;T⁻¹])) := by
  induction w with
  | nil => simp [invWord, wordOp]
  | cons x w ih =>
    have e : invWord (x :: w) = invWord w ++ [(x.1, !x.2)] := by simp [invWord]
    have e1 : wordOp ([(x.1, !x.2)] : List (Fin (2 * N - 1) × Bool)) = swapOp (x.1, !x.2) := by
      simp [wordOp]
    rw [e, wordOp_append, e1]
    show swapOp (x.1, !x.2) * wordOp (invWord w) * (wordOp w * swapOp x) = _
    rw [mul_assoc, ← mul_assoc (wordOp (invWord w)), ih, smul_mul_assoc, one_mul, mul_smul_comm,
      show x = (x.1, x.2) from rfl, swapOp_not_mul_swapOp, smul_smul, List.length_cons, pow_succ]

/-- The operator of the doubled word of a list of positions with a new first position. -/
theorem wordOp_doubled_cons (k : Fin (2 * N - 1)) (u : List (Fin (2 * N - 1))) :
    wordOp (doubled (k :: u)) = wordOp (doubled u) * (swapOp (k, true) * swapOp (k, true)) := by
  show wordOp ((k, true) :: (k, true) :: doubled u) = _
  simp only [wordOp, mul_assoc]

/-- The coefficients of a power of the variable. -/
theorem coeff_T (m k : ℤ) : (T m : ℤ[T;T⁻¹]).coeff k = if m = k then 1 else 0 := by
  rw [T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- `q - q⁻¹` is not zero. -/
theorem T_one_sub_T_neg_one_ne_zero : (T 1 - T (-1) : ℤ[T;T⁻¹]) ≠ 0 := by
  intro h
  have h' := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff 1) h
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, coeff_T] at h'
  simp at h'

/-- `q + q⁻¹` is not zero. -/
theorem T_one_add_T_neg_one_ne_zero : (T 1 + T (-1) : ℤ[T;T⁻¹]) ≠ 0 := by
  intro h
  have h' := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff 1) h
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, coeff_T] at h'
  simp at h'

/-! ### Functions that vanish on the crossingless pairings -/

/-- A function of pairings vanishes on the crossingless ones. -/
def VanishesOnDiagrams (F : Matching N → ℤ[T;T⁻¹]) : Prop :=
  ∀ κ : Matching N, IsDiagram ⇑κ.1 → F κ = 0

/-- A cup and a cap of a crossingless pairing is crossingless, so the operator of a cup and a
cap preserves the functions that vanish on the crossingless pairings. -/
theorem VanishesOnDiagrams.capOp {F : Matching N → ℤ[T;T⁻¹]} (h : VanishesOnDiagrams F)
    (k : Fin (2 * N - 1)) : VanishesOnDiagrams (capOp k F) := by
  intro κ hκ
  have hk : (k : ℕ) + 1 < 2 * N := by have := k.isLt; omega
  rw [capOp_apply, h (κ.cupCap k) (hκ.cupCapAt k hk), mul_zero]

/-- The operator of a crossing preserves the functions that vanish on the crossingless
pairings. -/
theorem VanishesOnDiagrams.swapOp {F : Matching N → ℤ[T;T⁻¹]} (h : VanishesOnDiagrams F)
    (x : Fin (2 * N - 1) × Bool) : VanishesOnDiagrams (swapOp x F) := by
  intro κ hκ
  simp only [TangleB.RawPD.swapOp, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, h κ hκ, h.capOp x.1 κ hκ, mul_zero, add_zero]

/-- The operator of a word preserves the functions that vanish on the crossingless pairings. -/
theorem VanishesOnDiagrams.wordOp {F : Matching N → ℤ[T;T⁻¹]} (h : VanishesOnDiagrams F)
    (w : List (Fin (2 * N - 1) × Bool)) : VanishesOnDiagrams (wordOp w F) := by
  induction w generalizing F with
  | nil => exact h
  | cons x w ih => exact ih (h.swapOp x)

/-- If the operators of all doubled words send a function of pairings to functions that vanish at
the consecutive pairs, so do they send its image under a cup and a cap. -/
theorem wordOp_doubled_capOp {F : Matching N → ℤ[T;T⁻¹]}
    (hF : ∀ u : List (Fin (2 * N - 1)), wordOp (doubled u) F (Matching.cups N) = 0)
    (k : Fin (2 * N - 1)) (u : List (Fin (2 * N - 1))) :
    wordOp (doubled u) (capOp k F) (Matching.cups N) = 0 := by
  have e : (T 1 - T (-1) : ℤ[T;T⁻¹]) • capOp k F =
      (swapOp (k, true) * swapOp (k, true)) F - (T (-2) : ℤ[T;T⁻¹]) • F := by
    rw [swapOp_true_mul_self]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply]
    abel
  have h1 := congrArg (fun G => wordOp (doubled u) G (Matching.cups N)) e
  simp only [map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h1
  have h2 : wordOp (doubled u) ((swapOp (k, true) * swapOp (k, true)) F) (Matching.cups N) =
      wordOp (doubled (k :: u)) F (Matching.cups N) := by
    rw [wordOp_doubled_cons]
    rfl
  rw [h2, hF, hF, mul_zero, sub_zero] at h1
  exact (mul_eq_zero.1 h1).resolve_left T_one_sub_T_neg_one_ne_zero

/-- **Separation by full twists.**  A function of pairings whose images under the operators of
all doubled words vanish at the consecutive pairs vanishes on all crossingless pairings. -/
theorem vanishesOnDiagrams_of_doubled {F : Matching N → ℤ[T;T⁻¹]}
    (hF : ∀ u : List (Fin (2 * N - 1)), wordOp (doubled u) F (Matching.cups N) = 0) :
    VanishesOnDiagrams F := by
  intro κ hκ
  have key : ∀ ρ : Perm (Fin (2 * N) ⊕ Fin 0), IsDiagram ⇑ρ →
      ∀ (hρ : (∀ x, ρ (ρ x) = x) ∧ ∀ x, ρ x ≠ x) (G : Matching N → ℤ[T;T⁻¹]),
        (∀ u : List (Fin (2 * N - 1)), wordOp (doubled u) G (Matching.cups N) = 0) →
        G ⟨ρ, hρ⟩ = 0 := by
    refine isDiagram_induction_cups
      (P := fun ρ => ∀ (hρ : (∀ x, ρ (ρ x) = x) ∧ ∀ x, ρ x ≠ x) (G : Matching N → ℤ[T;T⁻¹]),
        (∀ u : List (Fin (2 * N - 1)), wordOp (doubled u) G (Matching.cups N) = 0) →
        G ⟨ρ, hρ⟩ = 0) ?_ ?_
    · intro hρ G hG
      exact hG []
    · intro ρ k hk hρd ih hρ' G hG
      have hρ : (∀ x, ρ (ρ x) = x) ∧ ∀ x, ρ x ≠ x := ⟨hρd.1, hρd.2.1⟩
      have h1 := ih hρ (capOp ⟨k, by omega⟩ G) (wordOp_doubled_capOp hG ⟨k, by omega⟩)
      rw [capOp_apply] at h1
      have hne : (if (⟨ρ, hρ⟩ : Matching N).1 (endL ⟨k, by omega⟩) = endR ⟨k, by omega⟩
          then (T 1 + T (-1) : ℤ[T;T⁻¹]) else 1) ≠ 0 := by
        split
        · exact T_one_add_T_neg_one_ne_zero
        · exact one_ne_zero
      exact (mul_eq_zero.1 h1).resolve_left hne
  exact key κ.1 hκ κ.2 F hF

/-- **Separation by closures.**  Let `w₀` be a word of crossings.  A function of pairings whose
images under the operators of the words `w₀` followed by a doubled word all vanish at the
consecutive pairs vanishes on all crossingless pairings. -/
theorem vanishesOnDiagrams_of_append_doubled {G : Matching N → ℤ[T;T⁻¹]}
    (w₀ : List (Fin (2 * N - 1) × Bool))
    (hG : ∀ u : List (Fin (2 * N - 1)), wordOp (w₀ ++ doubled u) G (Matching.cups N) = 0) :
    VanishesOnDiagrams G := by
  have h1 : VanishesOnDiagrams (wordOp w₀ G) := vanishesOnDiagrams_of_doubled fun u => by
    have := hG u
    rwa [wordOp_append] at this
  have h2 := h1.wordOp (invWord w₀)
  intro κ hκ
  have h3 := h2 κ hκ
  have e : wordOp (invWord w₀) (wordOp w₀ G) = ((-T (-1)) ^ w₀.length : ℤ[T;T⁻¹]) • G := by
    have := congrArg (fun A : Module.End ℤ[T;T⁻¹] (Matching N → ℤ[T;T⁻¹]) => A G)
      (wordOp_invWord_mul w₀)
    simpa using this
  rw [e, Pi.smul_apply, smul_eq_mul] at h3
  have hne : ((-T (-1)) ^ w₀.length : ℤ[T;T⁻¹]) ≠ 0 :=
    pow_ne_zero _ (neg_ne_zero.2 (isUnit_T (-1)).ne_zero)
  exact (mul_eq_zero.1 h3).resolve_left hne

/-! ### The closed state sums of a diagram with crossings added -/

/-- The closed state sums of a diagram code, as a function of the pairing of its end points. -/
noncomputable def closedFun (D : RawPD (2 * N) 0) : Matching N → ℤ[T;T⁻¹] :=
  fun κ => closedSum D ⇑κ.1

/-- The closed state sums of a diagram with a crossing added at two neighbouring bottom end
points. -/
theorem closedFun_swapAt (D : RawPD (2 * N) 0) (x : Fin (2 * N - 1) × Bool) :
    closedFun (D.swapAt x) = swapOp x (closedFun D) := by
  funext κ
  have hk : (x.1 : ℕ) + 1 < 2 * N := by have := x.1.isLt; omega
  have h := closedSum_swap D x.1 hk x.2 κ.1 κ.2.1 κ.2.2
  simp only [TangleB.RawPD.swapOp, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, capOp_apply]
  rw [← mul_assoc]
  exact h

/-- The closed state sums of a diagram with crossings added along a word. -/
theorem closedFun_swapWord (D : RawPD (2 * N) 0) (w : List (Fin (2 * N - 1) × Bool)) :
    closedFun (D.swapWord w) = wordOp w (closedFun D) := by
  induction w generalizing D with
  | nil => rfl
  | cons x w ih =>
    show closedFun ((D.swapAt x).swapWord w) = wordOp w (swapOp x (closedFun D))
    rw [ih, closedFun_swapAt]

/-! ### The coefficients of the bracket -/

section Coeff

variable {a b : ℕ}

/-- The sum of the weights of the resolutions of a diagram code whose curves pair the end points
as `ρ` does: the coefficient of `ρ` in the bracket. -/
noncomputable def coeffSum (D : RawPD a b) (ρ : Perm (Fin a ⊕ Fin b)) : ℤ[T;T⁻¹] :=
  ∑ s : D.State, if D.partnerPerm s = ρ then
    (-T (-1)) ^ (Finset.univ.filter fun c => s c = true).card *
      (T 1 + T (-1)) ^ D.numCircles s else 0

/-- The closed state sum is the pairing of the coefficients of the bracket with the closing
pairing. -/
theorem closedSum_eq_sum_coeffSum (D : RawPD a b) (κ : Perm (Fin a ⊕ Fin b))
    (hκ : ∀ p, κ (κ p) = p) (hκf : ∀ p, κ p ≠ p) :
    closedSum D ⇑κ =
      ∑ ρ, coeffSum D ρ * (T 1 + T (-1)) ^ StateCircles.numCircles (⇑ρ) (⇑κ) := by
  simp only [coeffSum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq Finset.univ (D.partnerPerm s), if_pos (Finset.mem_univ _), mul_assoc,
    ← pow_add]
  have h := D.numCircles_add_numCircles s κ hκ hκf
  have e : StateCircles.numCircles (⇑(D.partnerPerm s)) (⇑κ) =
      StateCircles.numCircles (D.partner s) (⇑κ) := rfl
  rw [e, h]

/-- A pairing with a nonzero coefficient is the pairing of the end points by a resolution. -/
theorem exists_partnerPerm_eq_of_coeffSum_ne_zero (D : RawPD a b) {ρ : Perm (Fin a ⊕ Fin b)}
    (h : coeffSum D ρ ≠ 0) : ∃ s : D.State, D.partnerPerm s = ρ := by
  obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_contra hne
  exact hs (if_neg fun e => hne ⟨s, e⟩)

/-- The coefficients of the bracket of a diagram code all of whose resolutions pair the end
points without crossings. -/
theorem bracket_apply_of_isDiagram (D : RawPD a b) (hd : ∀ s, IsDiagram (D.partner s))
    (δ : Diagram a b) :
    D.bracket δ = coeffSum D (Function.Involutive.toPerm δ.1 δ.2.1) := by
  have e : D.bracket = ∑ s : D.State, Finsupp.single (D.pairing s (hd s))
      ((-T (-1)) ^ (Finset.univ.filter fun c => s c = true).card *
        (T 1 + T (-1)) ^ D.numCircles s) :=
    Finset.sum_congr rfl fun s _ => dif_pos (hd s)
  rw [e, Finsupp.finsetSum_apply, coeffSum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finsupp.single_apply]
  have hiff : D.pairing s (hd s) = δ ↔ D.partnerPerm s = Function.Involutive.toPerm δ.1 δ.2.1 := by
    constructor
    · intro h
      ext p
      have := congrArg (fun d : Diagram a b => d.1 p) h
      exact this
    · intro h
      apply Subtype.ext
      funext p
      have := congrArg (fun π : Perm (Fin a ⊕ Fin b) => π p) h
      exact this
  by_cases h : D.pairing s (hd s) = δ
  · rw [if_pos h, if_pos (hiff.1 h)]
  · rw [if_neg h, if_neg fun h' => h (hiff.2 h')]

end Coeff

/-! ### The orientation counts of a diagram with crossings added -/

/-- The number of crossings of `x`-type among the crossings added along a word, for the
directions `c` of the strands at the end points. -/
def xWord : List (Fin (2 * N - 1) × Bool) → (Fin (2 * N) ⊕ Fin 0 → Bool) → ℕ
  | [], _ => 0
  | x :: w, c => (if x.2 = (c (endL x.1) == c (endR x.1)) then 1 else 0) +
      xWord w fun p => c (Equiv.swap (endL x.1) (endR x.1) p)

/-- The number of crossings of `y`-type among the crossings added along a word, for the
directions `c` of the strands at the end points. -/
def yWord : List (Fin (2 * N - 1) × Bool) → (Fin (2 * N) ⊕ Fin 0 → Bool) → ℕ
  | [], _ => 0
  | x :: w, c => (if x.2 = (c (endL x.1) == c (endR x.1)) then 0 else 1) +
      yWord w fun p => c (Equiv.swap (endL x.1) (endR x.1) p)

/-- The number `x` of a diagram with crossings added along a word. -/
theorem xCount_swapWord (w : List (Fin (2 * N - 1) × Bool)) {D : RawPD (2 * N) 0}
    (o : D.Orientation) :
    (D.swapWord w).xCount (o.swapWord w) = D.xCount o + xWord w fun p => o.out (Sum.inr p) := by
  induction w generalizing D with
  | nil => rfl
  | cons x w ih =>
    have hk : (x.1 : ℕ) + 1 < 2 * N := by have := x.1.isLt; omega
    show ((D.swapAt x).swapWord w).xCount ((o.swapAt x).swapWord w) = _
    rw [ih (o.swapAt x)]
    have h1 : (D.swapAt x).xCount (o.swapAt x) = _ := xCount_swap D o x.1 hk x.2
    have h2 : (fun p => (o.swapAt x).out (Sum.inr p)) =
        fun p => o.out (Sum.inr (Equiv.swap (endL x.1) (endR x.1) p)) :=
      funext fun p => o.swap_out_end x.1 hk x.2 p
    rw [h1, h2, xWord, add_assoc]
    rfl

/-- The number `y` of a diagram with crossings added along a word. -/
theorem yCount_swapWord (w : List (Fin (2 * N - 1) × Bool)) {D : RawPD (2 * N) 0}
    (o : D.Orientation) :
    (D.swapWord w).yCount (o.swapWord w) = D.yCount o + yWord w fun p => o.out (Sum.inr p) := by
  induction w generalizing D with
  | nil => rfl
  | cons x w ih =>
    have hk : (x.1 : ℕ) + 1 < 2 * N := by have := x.1.isLt; omega
    show ((D.swapAt x).swapWord w).yCount ((o.swapAt x).swapWord w) = _
    rw [ih (o.swapAt x)]
    have h1 : (D.swapAt x).yCount (o.swapAt x) = _ := yCount_swap D o x.1 hk x.2
    have h2 : (fun p => (o.swapAt x).out (Sum.inr p)) =
        fun p => o.out (Sum.inr (Equiv.swap (endL x.1) (endR x.1) p)) :=
      funext fun p => o.swap_out_end x.1 hk x.2 p
    rw [h1, h2, yWord, add_assoc]
    rfl

/-- The factor `(-1) ^ x * q ^ (2 x - y)` of the normalised bracket. -/
noncomputable def unitFactor (x y : ℕ) : ℤ[T;T⁻¹] :=
  (-1) ^ x * T (2 * (x : ℤ) - y)

/-- The factor is multiplicative in the two counts. -/
theorem unitFactor_add (x y x' y' : ℕ) :
    unitFactor (x + x') (y + y') = unitFactor x y * unitFactor x' y' := by
  unfold unitFactor
  have e : (2 * ((x + x' : ℕ) : ℤ) - ((y + y' : ℕ) : ℤ)) =
      (2 * (x : ℤ) - y) + (2 * (x' : ℤ) - y') := by push_cast; ring
  rw [e, T_add, pow_add]
  ring

/-- The factor is not zero. -/
theorem unitFactor_ne_zero (x y : ℕ) : unitFactor x y ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (isUnit_T _).ne_zero

/-- The normalised bracket is the bracket times the factor of the two counts. -/
theorem normalizedBracket_eq_unitFactor_smul {a b : ℕ} (D : RawPD a b) (o : D.Orientation) :
    D.normalizedBracket o = unitFactor (D.xCount o) (D.yCount o) • D.bracket := rfl

/-! ### The main theorem -/

/-- The diagram without points. -/
def emptyDiagram : Diagram 0 0 :=
  ⟨id, fun _ => rfl, fun x => isEmptyElim x, fun x => isEmptyElim x⟩

/-- The normalised bracket of a diagram closed by cups, in terms of the closed state sum of the
diagram. -/
theorem normalizedBracket_closeCups_apply (D : RawPD (2 * N) 0) (o : D.Orientation)
    (h : ∀ j : Fin N, o.out (cupPair D.numCrossings j).2 = !o.out (cupPair D.numCrossings j).1)
    (e : Diagram 0 0) :
    D.closeCups.normalizedBracket (o.closeCups h) e =
      unitFactor (D.xCount o) (D.yCount o) * closedSum D (cupsPerm N) := by
  rw [normalizedBracket_eq_unitFactor_smul, Finsupp.smul_apply, smul_eq_mul, bracket_closeCups,
    xCount_closeCups, yCount_closeCups]

/-- From the equality of the normalised brackets of the closures along a word to the equality
of the closed state sums with the factors of the two diagrams. -/
theorem unitFactor_mul_closedSum_swapWord {P P' : RawPD (2 * N) 0} {o : P.Orientation}
    {o' : P'.Orientation} (hends : ∀ p, o.out (Sum.inr p) = o'.out (Sum.inr p))
    (w : List (Fin (2 * N - 1) × Bool))
    (h : ∀ j : Fin N, (o.swapWord w).out (cupPair _ j).2 = !(o.swapWord w).out (cupPair _ j).1)
    (h' : ∀ j : Fin N, (o'.swapWord w).out (cupPair _ j).2 =
      !(o'.swapWord w).out (cupPair _ j).1)
    (hK : (P.swapWord w).closeCups.normalizedBracket ((o.swapWord w).closeCups h) =
      (P'.swapWord w).closeCups.normalizedBracket ((o'.swapWord w).closeCups h')) :
    unitFactor (P.xCount o) (P.yCount o) * closedSum (P.swapWord w) (cupsPerm N) =
      unitFactor (P'.xCount o') (P'.yCount o') * closedSum (P'.swapWord w) (cupsPerm N) := by
  have h1 := congrArg (fun f : Diagram 0 0 →₀ ℤ[T;T⁻¹] => f emptyDiagram) hK
  simp only [normalizedBracket_closeCups_apply, xCount_swapWord, yCount_swapWord,
    unitFactor_add] at h1
  have e : (fun p => o'.out (Sum.inr p)) = fun p => o.out (Sum.inr p) :=
    funext fun p => (hends p).symm
  rw [e] at h1
  have hne := unitFactor_ne_zero (xWord w fun p => o.out (Sum.inr p))
    (yWord w fun p => o.out (Sum.inr p))
  apply mul_right_cancel₀ hne
  linear_combination h1

/-- **The normalised bracket is determined by the closures.**  Let `P` and `P'` be two oriented
tangle diagram codes with `2 N` end points on the bottom line and none on the top line, with the
same directions at the end points.  Suppose that each of them, with crossings added along some
word that begins with the sweep and then closed by cups, is a planar link diagram code, and that
for some word `w₀` the closures by cups of the two diagrams with crossings added along `w₀` and
then along any doubled word have equal normalised brackets.  Then `P` and `P'` have equal
normalised brackets. -/
theorem normalizedBracket_eq_of_closeCups (P P' : RawPD (2 * N) 0) (o : P.Orientation)
    (o' : P'.Orientation) (hends : ∀ p, o.out (Sum.inr p) = o'.out (Sum.inr p))
    (hP : ∃ v, ((P.swapWord (sweep (2 * N) ++ v)).closeCups.rawLinkCode).IsPlanar)
    (hP' : ∃ v, ((P'.swapWord (sweep (2 * N) ++ v)).closeCups.rawLinkCode).IsPlanar)
    (hK : ∃ w₀ : List (Fin (2 * N - 1) × Bool), ∀ u : List (Fin (2 * N - 1)),
      ∃ (h : ∀ j : Fin N, (o.swapWord (w₀ ++ doubled u)).out (cupPair _ j).2 =
          !(o.swapWord (w₀ ++ doubled u)).out (cupPair _ j).1)
        (h' : ∀ j : Fin N, (o'.swapWord (w₀ ++ doubled u)).out (cupPair _ j).2 =
          !(o'.swapWord (w₀ ++ doubled u)).out (cupPair _ j).1),
        (P.swapWord (w₀ ++ doubled u)).closeCups.normalizedBracket
            ((o.swapWord (w₀ ++ doubled u)).closeCups h) =
          (P'.swapWord (w₀ ++ doubled u)).closeCups.normalizedBracket
            ((o'.swapWord (w₀ ++ doubled u)).closeCups h')) :
    P.normalizedBracket o = P'.normalizedBracket o' := by
  classical
  obtain ⟨v, hv⟩ := hP
  obtain ⟨v', hv'⟩ := hP'
  obtain ⟨w₀, hw₀⟩ := hK
  have hd : ∀ s, IsDiagram (P.partner s) :=
    isDiagram_partner_of_euler (euler_of_isPlanar_closeCups P v hv)
  have hd' : ∀ s, IsDiagram (P'.partner s) :=
    isDiagram_partner_of_euler (euler_of_isPlanar_closeCups P' v' hv')
  set c := unitFactor (P.xCount o) (P.yCount o) with hc
  set c' := unitFactor (P'.xCount o') (P'.yCount o') with hc'
  -- the difference of the closed state sums vanishes on the crossingless pairings
  have hG : VanishesOnDiagrams (c • closedFun P - c' • closedFun P') := by
    refine vanishesOnDiagrams_of_append_doubled w₀ fun u => ?_
    obtain ⟨h, h', hK⟩ := hw₀ u
    have key := unitFactor_mul_closedSum_swapWord hends (w₀ ++ doubled u) h h' hK
    rw [map_sub, map_smul, map_smul, ← closedFun_swapWord, ← closedFun_swapWord]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, closedFun, Matching.cups]
    rw [← hc, ← hc'] at key
    rw [key, sub_self]
  -- the coefficients agree
  have hX : ∀ ρ : Perm (Fin (2 * N) ⊕ Fin 0), c * coeffSum P ρ - c' * coeffSum P' ρ = 0 := by
    refine StateSum.eq_zero_of_sum_mul_pow_eq_zero {ρ | IsDiagram ⇑ρ} _ ?_ ?_
    · intro ρ hρ
      have hor : coeffSum P ρ ≠ 0 ∨ coeffSum P' ρ ≠ 0 := by
        by_contra hcon
        obtain ⟨h1, h2⟩ := not_or.1 hcon
        rw [not_not.1 h1, not_not.1 h2] at hρ
        simp at hρ
      have hdiag : IsDiagram ⇑ρ := by
        rcases hor with h | h
        · obtain ⟨s, rfl⟩ := exists_partnerPerm_eq_of_coeffSum_ne_zero P h
          exact hd s
        · obtain ⟨s, rfl⟩ := exists_partnerPerm_eq_of_coeffSum_ne_zero P' h
          exact hd' s
      exact ⟨hdiag, hdiag.1, hdiag.2.1⟩
    · intro κ hκ hκi hκf
      have h1 := hG ⟨κ, hκi, hκf⟩ hκ
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, closedFun] at h1
      rw [closedSum_eq_sum_coeffSum P κ hκi hκf, closedSum_eq_sum_coeffSum P' κ hκi hκf,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      ring
  refine Finsupp.ext fun δ => ?_
  rw [normalizedBracket_eq_unitFactor_smul, normalizedBracket_eq_unitFactor_smul,
    Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
    bracket_apply_of_isDiagram P hd, bracket_apply_of_isDiagram P' hd']
  exact sub_eq_zero.1 (hX _)

/-- Bending the top line down to the right of the bottom line keeps the places of the end points
on the boundary of the strip. -/
theorem boundaryPos_bendEquiv {a b c : ℕ} (h : a + b = c) (p : Fin a ⊕ Fin b) :
    boundaryPos (bendEquiv a b h p) = boundaryPos p := by
  rcases p with i | j
  · rfl
  · simp only [bendEquiv_inr, boundaryPos, Fin.val_cast, Fin.val_natAdd, Fin.val_rev]
    have := j.isLt
    omega

/-- **Invariance of the normalised bracket from the closures.**  Let `P` and `P'` be two
oriented tangle diagram codes with the same directions at their end points, `2 N` in number.
Bend the top line down to the right of the bottom line, add crossings at neighbouring bottom end
points along a word, and join the bottom end points in consecutive pairs.  Let `W` be a set of
words for which the two closed-up codes are planar link diagram codes with equal normalised
brackets, and suppose that `W` contains a word that begins with the sweep, and all the words
made of a fixed word `w0` followed by letters written twice.  Then `P` and `P'` have equal
normalised brackets. -/
theorem normalizedBracket_eq_of_closures {a b N : ℕ} (hc : a + b = 2 * N) (P P' : RawPD a b)
    (o : P.Orientation) (o' : P'.Orientation)
    (hends : ∀ p, o.out (Sum.inr p) = o'.out (Sum.inr p))
    (W : Set (List (ℕ × Bool)))
    (hsweep : ∃ v, sweepWord (2 * N) ++ v ∈ W)
    (w0 : List (ℕ × Bool))
    (hdbl : ∀ u : List (ℕ × Bool × Bool),
      w0 ++ (u.flatMap fun x => [(x.1, x.2.1), (x.1, x.2.2)]) ∈ W)
    (hK : ∀ w ∈ W, ∀ X X' : Σ D : RawPD (2 * N) 0, D.Orientation,
      X = swapLetters ⟨P.reindex (bendEquiv a b hc), o.reindex (bendEquiv a b hc)⟩ w →
      X' = swapLetters ⟨P'.reindex (bendEquiv a b hc), o'.reindex (bendEquiv a b hc)⟩ w →
      ∃ (h : ∀ j : Fin N, X.2.out (cupPair X.1.numCrossings j).2 =
          !X.2.out (cupPair X.1.numCrossings j).1)
        (h' : ∀ j : Fin N, X'.2.out (cupPair X'.1.numCrossings j).2 =
          !X'.2.out (cupPair X'.1.numCrossings j).1),
        X.1.closeCups.rawLinkCode.IsPlanar ∧ X'.1.closeCups.rawLinkCode.IsPlanar ∧
          X.1.closeCups.normalizedBracket (X.2.closeCups h) =
            X'.1.closeCups.normalizedBracket (X'.2.closeCups h')) :
    P.normalizedBracket o = P'.normalizedBracket o' := by
  set e := bendEquiv a b hc with he
  apply normalizedBracket_eq_of_reindex e (boundaryPos_bendEquiv hc)
  -- the hypothesis in terms of words of positions of end points
  have key : ∀ w ∈ W,
      ∃ (h : ∀ j : Fin N, ((o.reindex e).swapWord (finWord (2 * N) w)).out (cupPair _ j).2 =
          !((o.reindex e).swapWord (finWord (2 * N) w)).out (cupPair _ j).1)
        (h' : ∀ j : Fin N, ((o'.reindex e).swapWord (finWord (2 * N) w)).out (cupPair _ j).2 =
          !((o'.reindex e).swapWord (finWord (2 * N) w)).out (cupPair _ j).1),
        ((P.reindex e).swapWord (finWord (2 * N) w)).closeCups.rawLinkCode.IsPlanar ∧
          ((P'.reindex e).swapWord (finWord (2 * N) w)).closeCups.rawLinkCode.IsPlanar ∧
          ((P.reindex e).swapWord (finWord (2 * N) w)).closeCups.normalizedBracket
              (((o.reindex e).swapWord (finWord (2 * N) w)).closeCups h) =
            ((P'.reindex e).swapWord (finWord (2 * N) w)).closeCups.normalizedBracket
              (((o'.reindex e).swapWord (finWord (2 * N) w)).closeCups h') :=
    fun w hw => hK w hw ⟨_, _⟩ ⟨_, _⟩ (swapLetters_eq ⟨P.reindex e, o.reindex e⟩ w).symm
      (swapLetters_eq ⟨P'.reindex e, o'.reindex e⟩ w).symm
  obtain ⟨v, hv⟩ := hsweep
  have hsw : finWord (2 * N) (sweepWord (2 * N) ++ v) = sweep (2 * N) ++ finWord (2 * N) v := by
    rw [finWord_append, finWord_sweepWord]
  refine normalizedBracket_eq_of_closeCups (P.reindex e) (P'.reindex e) (o.reindex e)
    (o'.reindex e) (fun p => hends (e.symm p)) ⟨finWord (2 * N) v, ?_⟩ ⟨finWord (2 * N) v, ?_⟩
    ⟨finWord (2 * N) w0, fun u => ?_⟩
  · obtain ⟨-, -, h1, -, -⟩ := key _ hv
    rwa [hsw] at h1
  · obtain ⟨-, -, -, h1, -⟩ := key _ hv
    rwa [hsw] at h1
  · have h1 := key _ (hdbl (u.map fun k : Fin (2 * N - 1) => (k.val, true, true)))
    rw [finWord_append, finWord_flatMap_pair] at h1
    obtain ⟨h, h', -, -, h2⟩ := h1
    exact ⟨h, h', h2⟩

end RawPD

end TangleB
