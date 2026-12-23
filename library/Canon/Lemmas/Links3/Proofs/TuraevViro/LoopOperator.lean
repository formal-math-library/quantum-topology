import Canon.Bridge.Proofs.TuraevViro.StateSum
import Canon.Published3.TuraevViro.LoopOperator
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.LoopBasic

/-!
# The operator of a loop about a puncture

The proof on fundamental shadow links lets a loop about a puncture of a sphere act on the functions
of three even colours by `TuraevViro.ShadowLink.loopOp`.  At the square of the variable `A` this is
the official curve operator `Published3.loopOperator` at every admissible triple of colours, and `0`
at the others.

## Main results

* `Published3.Links.LoopOperator.loopOp_eq_loopOperator`: the operators agree.
-/

noncomputable section

open Canon.RobertsDouble TuraevViro

namespace Published3.Links.LoopOperator

variable {r : ℕ} (A : ℂˣ)

/-- Admissible triples in the rotated order. -/
theorem admissible_rotate {i j k : ℕ} : Admissible r i j k ↔ Admissible r j k i := by
  simp only [Admissible, Nat.even_iff]
  omega

/-- Admissible triples with two colours exchanged. -/
theorem admissible_swap {i j k : ℕ} : Admissible r i j k ↔ Admissible r i k j := by
  simp only [Admissible, Nat.even_iff]
  omega

/-- The reciprocal trihedral coefficient. -/
theorem triangleInv_sq (hr : 2 ≤ r) (i j k : ℕ) : triangleInv r (A ^ 2) i j k =
    if Admissible r i j k then (theta A i j k)⁻¹ else 0 := by
  classical
  rw [triangleInv_rotate, triangleInv_swap, triangleInv, theta_eq_other]
  exact if_congr ((admissible_iff_other hr k j i).symm.trans
    (admissible_rotate.trans (admissible_rotate.trans admissible_swap))) rfl rfl

variable (r) in
/-- The coefficient of the theta graph with the new colours `b` and `c`. -/
def coefficient (i j k p b c : ℕ) : ℂ :=
  if Admissible r i b c ∧ Admissible r j p b ∧ Admissible r k p c then
    (-1) ^ b * QuantumGroup.qInt (A ^ 2) (b + 1) * ((-1) ^ c * QuantumGroup.qInt (A ^ 2) (c + 1)) /
      (theta A j p b * theta A k p c) * (tet A i j k p c b / theta A i b c) ^ 2
  else 0

/-- The coefficient of a pair of new colours. -/
theorem coefficient_eq (hr : 2 ≤ r) (i j k p b c : ℕ) :
    Canon.colorWeight (A ^ 2) b * Canon.colorWeight (A ^ 2) c *
          triangleInv r (A ^ 2) i b c ^ 2 * triangleInv r (A ^ 2) j b p *
        triangleInv r (A ^ 2) k c p * tetrahedronTerm r (A ^ 2) i j k p c b ^ 2 =
      if Admissible r i j k then coefficient r A i j k p b c else 0 := by
  have hT : ∀ l m, triangleInv r (A ^ 2) l m p = triangleInv r (A ^ 2) l p m := fun l m => by
    rw [triangleInv_rotate, triangleInv_rotate, triangleInv_swap]
  have hS : Canon.IsAdmissibleSextuple r i j k p c b ↔ Admissible r i j k ∧
      Admissible r i b c ∧ Admissible r j p b ∧ Admissible r k p c := by
    simp only [Canon.IsAdmissibleSextuple, ← admissible_iff_other hr]
    rw [admissible_swap (i := i) (j := c)]
    tauto
  rw [hT, hT, triangleInv_sq A hr, triangleInv_sq A hr, triangleInv_sq A hr, tetrahedronTerm,
    ← tet_eq_other, Canon.colorWeight, Canon.colorWeight, ← qInt_natCast_eq_other,
    ← qInt_natCast_eq_other, Nat.cast_add_one, Nat.cast_add_one, coefficient]
  by_cases h0 : Admissible r i j k
  · by_cases h : Admissible r i b c ∧ Admissible r j p b ∧ Admissible r k p c
    · rw [if_pos h0, if_pos h, if_pos (hS.2 ⟨h0, h⟩), if_pos h.1, if_pos h.2.1, if_pos h.2.2]
      ring
    · rw [if_pos h0, if_neg h, if_neg fun hs => h (hS.1 hs).2]
      ring
  · rw [if_neg h0, if_neg fun hs => h0 (hS.1 hs).1]
    ring

/-- A sum over the even colours of terms that vanish at the other numbers. -/
theorem sum_colour (g : ℕ → ℂ) (hg : ∀ b, g b ≠ 0 → b + 2 ≤ r ∧ Even b) :
    ∑ b : Colour r, g b.1 = ∑ b ∈ Finset.range r, g b := by
  refine (Finset.sum_coe_sort _ g).trans (Finset.sum_congr_of_eq_on_inter (fun b _ hb => ?_)
    (fun b _ hb => ?_) fun _ _ _ => rfl)
  · by_contra h
    exact hb (Finset.mem_range.2 (by have := (hg b h).1; omega))
  · by_contra h
    exact hb (Finset.mem_filter.2 ⟨Finset.mem_Iic.2 (by have := (hg b h).1; omega), (hg b h).2⟩)

/-- **The operator of a loop.** -/
theorem loopOp_eq_loopOperator (hr : 2 ≤ r) (j : Fin 3) (p : Colour r) (f : (Fin 3 → ℕ) → ℂ)
    (x : Fin 3 → Colour r) :
    ShadowLink.loopOp (A ^ 2) j p (fun y => f fun i => (y i).1) x =
      if Admissible r (x 0).1 (x 1).1 (x 2).1 then
        loopOperator r A j p.1 f fun i => (x i).1
      else 0 := by
  have h0 : Admissible r (x 0).1 (x 1).1 (x 2).1 ↔
      Admissible r (x j).1 (x (j + 1)).1 (x (j + 2)).1 := by
    fin_cases j
    · rfl
    · exact admissible_rotate
    · exact admissible_rotate.trans admissible_rotate
  have hf (b c : Colour r) : (fun i => (Function.update (Function.update x (j + 1) b) (j + 2) c
      i).1) = Function.update (Function.update (fun i => (x i).1) (j + 1) b.1) (j + 2) c.1 :=
    (Function.comp_update Subtype.val _ (j + 2) c).trans
      (congrArg (Function.update · (j + 2) c.1) (Function.comp_update Subtype.val x (j + 1) b))
  simp only [ShadowLink.loopOp, coefficient_eq A hr, hf, ← h0]
  split_ifs with h
  · have he (i : Colour r) : Even i.1 := (Finset.mem_filter.1 i.2).2
    let g (b c : ℕ) := coefficient r A (x j).1 (x (j + 1)).1 (x (j + 2)).1 p.1 b c *
      f (Function.update (Function.update (fun i => (x i).1) (j + 1) b) (j + 2) c)
    have hg : loopOperator r A j p.1 f (fun i => (x i).1) =
        ∑ b ∈ Finset.range r, ∑ c ∈ Finset.range r, g b c := by
      simp only [g, coefficient, loopOperator, ite_mul, zero_mul]
    have hc (b c : ℕ) (h : g b c ≠ 0) : Admissible r (x j).1 b c ∧
        Admissible r (x (j + 1)).1 p.1 b ∧ Admissible r (x (j + 2)).1 p.1 c := by
      by_contra hn
      exact h (by simp only [g, coefficient, if_neg hn, zero_mul])
    have hp {i b : ℕ} (hi : Even i) (h : Admissible r i p.1 b) : b + 2 ≤ r ∧ Even b := by
      have := he p
      simp only [Admissible, Nat.even_iff] at h hi this ⊢
      omega
    rw [hg]
    refine (Finset.sum_congr rfl fun b _ => sum_colour (g b.1) fun c h =>
      hp (he _) (hc _ _ h).2.2).trans
        (sum_colour (fun b => ∑ c ∈ Finset.range r, g b c) fun b h => ?_)
    obtain ⟨c, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact hp (he _) (hc _ _ h).2.1
  · simp

end Published3.Links.LoopOperator
