import Canon.Lemmas.Subfactor.ADE.CupInsertion
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# The ladder as a sum over the vertices of one strand

The partial ladder `CupInsertion.ladder j` at a closed walk `M` is the sum, over the choices `q`
of the vertices at the places `2, …, j + 1`, of the products of `j` cells with the cup at the
place `1` of the changed walk (`CupInsertion.ladder_eq_sum_prod`).
-/

open Finset

namespace Subfactor

namespace CupInsertion

variable {V : Type*}

/-- The weighted cell whose upper edge is `(x, x')` and whose lower edge is `(y, y')`: the
identity part with coefficient `ε` and the cup-cap part with coefficient `ε⁻¹`. -/
noncomputable def weightedCell [DecidableEq V] (μ : V → ℝ) (ε : ℂ) (x y x' y' : V) : ℂ :=
  (if y = x' then ε else 0) + (if x = y' then ε⁻¹ * ((μ y / μ x : ℝ) : ℂ) else 0)

/-- The sequence `M` with the places `2, …, j + 1` changed to the values of `q`. -/
def splice {n j : ℕ} (M : ZMod (n + 2) → V) (q : Fin j → V) : ZMod (n + 2) → V :=
  fun i => if h : 2 ≤ i.val ∧ i.val < j + 2 then q ⟨i.val - 2, by omega⟩ else M i

variable {n j : ℕ}

/-- Inside the changed places the spliced sequence takes the values of `q`. -/
theorem splice_natCast (M : ZMod (n + 2) → V) (q : Fin j → V) (hj : j ≤ n) (t : Fin j) :
    splice M q ((t.val : ZMod (n + 2)) + 2) = q t := by
  have hv : ((t.val : ZMod (n + 2)) + 2).val = t.val + 2 := by
    rw [show (t.val : ZMod (n + 2)) + 2 = ((t.val + 2 : ℕ) : ZMod (n + 2)) by push_cast; rfl,
      ZMod.val_natCast_of_lt (by omega)]
  rw [splice, dif_pos (by omega)]
  congr 1
  ext
  simp [hv]

/-- Outside the changed places the spliced sequence agrees with the given one. -/
theorem splice_of_not (M : ZMod (n + 2) → V) (q : Fin j → V) {i : ZMod (n + 2)}
    (h : ¬ (2 ≤ i.val ∧ i.val < j + 2)) : splice M q i = M i :=
  dif_neg h

/-- At the first place after the changed ones the spliced sequence agrees with the given one. -/
theorem splice_end (M : ZMod (n + 2) → V) (q : Fin j → V) (hj : j ≤ n) :
    splice M q ((j : ZMod (n + 2)) + 2) = M ((j : ZMod (n + 2)) + 2) := by
  refine splice_of_not M q fun h => ?_
  rw [show (j : ZMod (n + 2)) + 2 = ((j + 2 : ℕ) : ZMod (n + 2)) by push_cast; rfl] at h
  rcases Nat.lt_or_ge (j + 2) (n + 2) with h' | h'
  · rw [ZMod.val_natCast_of_lt h'] at h
    omega
  · rw [show j + 2 = n + 2 by omega, ZMod.natCast_self, ZMod.val_zero] at h
    omega

/-- Changing the last place first and the others afterwards is one splice. -/
theorem splice_snoc (M : ZMod (n + 2) → V) (q : Fin j → V) (b : V) (hj : j + 1 ≤ n) :
    splice M (Fin.snoc q b : Fin (j + 1) → V) =
      splice (Function.update M ((j : ZMod (n + 2)) + 2) b) q := by
  funext i
  have hv : ((j : ZMod (n + 2)) + 2).val = j + 2 := by
    rw [show (j : ZMod (n + 2)) + 2 = ((j + 2 : ℕ) : ZMod (n + 2)) by push_cast; rfl,
      ZMod.val_natCast_of_lt (by omega)]
  by_cases h : 2 ≤ i.val ∧ i.val < j + 2
  · simp only [splice, dif_pos h, dif_pos (show 2 ≤ i.val ∧ i.val < j + 1 + 2 by omega)]
    rw [show (⟨i.val - 2, by omega⟩ : Fin (j + 1)) = Fin.castSucc ⟨i.val - 2, by omega⟩ from rfl,
      Fin.snoc_castSucc]
  · by_cases hi : i.val = j + 2
    · have hij : i = (j : ZMod (n + 2)) + 2 := ZMod.val_injective _ (hi.trans hv.symm)
      subst hij
      rw [splice_of_not _ q h, Function.update_self, splice, dif_pos (by omega)]
      rw [show (⟨((j : ZMod (n + 2)) + 2).val - 2, _⟩ : Fin (j + 1)) = Fin.last j from
        Fin.ext (by simp [hv]), Fin.snoc_last]
    · rw [splice_of_not _ q h, splice_of_not _ _ (by omega), Function.update_of_ne]
      intro h'
      rw [h'] at hi
      exact hi hv

/-- A sum over tuples of length `j + 1`, by the last entry. -/
theorem sum_snoc {A : Type*} [AddCommMonoid A] [Fintype V] (F : (Fin (j + 1) → V) → A) :
    ∑ q, F q = ∑ b, ∑ q : Fin j → V, F (Fin.snoc q b) := by
  rw [← (Fin.snocEquiv fun _ : Fin (j + 1) => V).sum_comp, Fintype.sum_prod_type]
  rfl

variable [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj] {μ : V → ℝ}
  [NeZero n] {g : (ZMod n → V) → ℂ}

omit [NeZero n] in
/-- The ladders vanish off the closed walks. -/
theorem ladder_eq_zero {ε : ℂ} {M : ZMod (n + 2) → V} (hM : ¬ IsClosedWalk adj M) :
    ∀ j, ladder adj μ g ε j M = 0
  | 0 => if_neg fun h => hM h.1
  | j + 1 => by
    simp only [ladder]
    rw [ladder_eq_zero hM j, cupCap, if_neg fun h => hM h.1]
    simp

omit [NeZero n] in
/-- **The ladder as a sum of products of cells.** -/
theorem ladder_eq_sum_prod (hadj : ∀ {a b}, adj a b → adj b a) (ε : ℂ) :
    ∀ j ≤ n, ∀ M : ZMod (n + 2) → V, IsClosedWalk adj M →
      ladder adj μ g ε j M = ∑ q : Fin j → V,
        (∏ t : Fin j, weightedCell μ ε (M ((t.val : ZMod (n + 2)) + 1))
          (M ((t.val : ZMod (n + 2)) + 2)) (splice M q ((t.val : ZMod (n + 2)) + 2))
          (splice M q ((t.val : ZMod (n + 2)) + 3))) * ins adj μ g 1 (splice M q)
  | 0, _, M, _ => by
    have : ∀ q : Fin 0 → V, splice M q = M := fun q =>
      funext fun i => splice_of_not M q (by omega)
    simp [ladder, this]
  | j + 1, hj, M, hM => by
    have ih := ladder_eq_sum_prod hadj ε j (by omega)
    set J : ZMod (n + 2) := (j : ZMod (n + 2)) + 2 with hJ
    have hJ1 : J - 1 = (j : ZMod (n + 2)) + 1 := by rw [hJ]; ring
    have hJ3 : J + 1 = ((j + 1 : ℕ) : ZMod (n + 2)) + 2 := by rw [hJ]; push_cast; ring
    have hstep : ladder adj μ g ε (j + 1) M = ∑ b, weightedCell μ ε (M (J - 1)) (M J) b (M (J + 1)) *
        ladder adj μ g ε j (Function.update M J b) := by
      simp only [ladder]
      rw [cupCap]
      simp only [weightedCell, add_mul, Finset.sum_add_distrib]
      congr 1
      · simp [ite_mul]
      · rw [← hJ]
        by_cases hδ : M (J - 1) = M (J + 1)
        · rw [if_pos ⟨hM, hδ⟩, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [if_pos hδ]
          ring
        · simp [hδ]
    rw [hstep, sum_snoc]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hsp : ∀ q : Fin j → V, splice M (Fin.snoc q b : Fin (j + 1) → V) =
        splice (Function.update M J b) q := fun q => splice_snoc M q b hj
    have hprod : ∀ q : Fin j → V, (∏ t : Fin (j + 1), weightedCell μ ε
          (M ((t.val : ZMod (n + 2)) + 1)) (M ((t.val : ZMod (n + 2)) + 2))
          (splice M (Fin.snoc q b : Fin (j + 1) → V) ((t.val : ZMod (n + 2)) + 2))
          (splice M (Fin.snoc q b : Fin (j + 1) → V) ((t.val : ZMod (n + 2)) + 3))) =
        weightedCell μ ε (M (J - 1)) (M J) b (M (J + 1)) * ∏ t : Fin j, weightedCell μ ε
          (Function.update M J b ((t.val : ZMod (n + 2)) + 1))
          (Function.update M J b ((t.val : ZMod (n + 2)) + 2))
          (splice (Function.update M J b) q ((t.val : ZMod (n + 2)) + 2))
          (splice (Function.update M J b) q ((t.val : ZMod (n + 2)) + 3)) := by
      intro q
      rw [Fin.prod_univ_castSucc, mul_comm]
      congr 1
      · simp only [Fin.val_last]
        congr 1
        · rw [hJ1]
        · rw [hsp, splice_end _ _ (by omega), ← hJ, Function.update_self]
        · have e : (j : ZMod (n + 2)) + 3 = ((j + 1 : ℕ) : ZMod (n + 2)) + 2 := by push_cast; ring
          rw [e, splice_end _ _ hj, hJ3]
      · refine Finset.prod_congr rfl fun t _ => ?_
        simp only [Fin.val_castSucc, hsp]
        congr 1
        · refine (Function.update_of_ne (fun h => ?_) _ _).symm
          have h' : ((t.val + 1 : ℕ) : ZMod (n + 2)) = (j + 2 : ℕ) := by push_cast; exact h
          have := natCast_inj_of_lt (by omega) (by omega) h'
          omega
        · refine (Function.update_of_ne (fun h => ?_) _ _).symm
          have h' : ((t.val + 2 : ℕ) : ZMod (n + 2)) = (j + 2 : ℕ) := by push_cast; exact h
          have := natCast_inj_of_lt (by omega) (by omega) h'
          omega
    simp only [hprod]
    simp only [hsp]
    by_cases hw : IsClosedWalk adj (Function.update M J b)
    · rw [ih _ hw, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    · rw [ladder_eq_zero hw, mul_zero]
      refine (Finset.sum_eq_zero fun q _ => ?_).symm
      by_cases hq : IsClosedWalk adj (splice (Function.update M J b) q)
      · have hb : adj b (M (J + 1)) := by
          have h' := hq J
          rw [hJ3] at h' ⊢
          rw [hJ] at h'
          rw [splice_end _ _ (by omega), Function.update_self] at h'
          rwa [← hsp, splice_end _ _ hj] at h'
        have hcell : weightedCell μ ε (M (J - 1)) (M J) b (M (J + 1)) = 0 := by
          rw [weightedCell, if_neg, if_neg, add_zero]
          · exact fun h => hw ((isClosedWalk_update hadj hM h b).2 (h ▸ hb))
          · intro h
            subst h
            rw [Function.update_eq_self] at hw
            exact hw hM
        rw [hcell, zero_mul, zero_mul]
      · rw [ins, if_neg fun h => hq h.1, mul_zero]

end CupInsertion

end Subfactor
