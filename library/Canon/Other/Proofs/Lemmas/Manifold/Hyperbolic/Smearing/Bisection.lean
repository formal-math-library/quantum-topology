import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Tactic.Module

/-!
# Functions of simplices that vanish by bisection

Bisecting three times at the longest diagonal cuts the simplex of a path with steps `a, b, c`
into eight simplices of paths whose steps are the halves of `a, b, c` with signs, in some order.
So a function of simplices that is at most additive under bisections and is small against the cube
of the size on these simplices vanishes.

## Main results

* `Canon.eq_zero_of_bisection`
-/

noncomputable section

open Set

namespace Canon

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The vertices of the path from a point with three given steps. -/
def stepTuple (o : E) (u : Fin 3 → E) : Fin 4 → E :=
  ![o, o + u 0, o + u 0 + u 1, o + u 0 + u 1 + u 2]

/-- The steps with signs, in any order. -/
def stepVariants (u : Fin 3 → E) : Set (Fin 3 → E) :=
  {u' | ∃ (τ : Equiv.Perm (Fin 3)) (δ : Fin 3 → ℝ), (∀ j, δ j = 1 ∨ δ j = -1) ∧
    u' = fun j => δ j • u (τ j)}

/-- The halves of variants are variants of the halves. -/
theorem stepVariants_trans {u u' u'' : Fin 3 → E} (h' : u' ∈ stepVariants u)
    (h'' : u'' ∈ stepVariants u') : u'' ∈ stepVariants u := by
  obtain ⟨τ, δ, hδ, rfl⟩ := h'
  obtain ⟨τ', δ', hδ', rfl⟩ := h''
  refine ⟨τ'.trans τ, fun j => δ' j * δ (τ' j), fun j => ?_, funext fun j => ?_⟩
  · rcases hδ' j with h1 | h1 <;> rcases hδ (τ' j) with h2 | h2 <;> simp [h1, h2]
  · simp [smul_smul]

variable {s : Set E} {ψ : (Fin 4 → E) → ℝ}

/-- A function that is at most additive under bisections is at most the sum over the eight
pieces. -/
theorem abs_le_eight_mul (hs : Convex ℝ s)
    (hperm : ∀ (σ : Equiv.Perm (Fin 4)) v, |ψ (v ∘ σ)| = |ψ v|)
    (hbis : ∀ x y p q : E, x ∈ s → y ∈ s → p ∈ s → q ∈ s → |ψ ![x, p, q, y]| ≤
      |ψ ![x, p, q, midpoint ℝ x y]| + |ψ ![y, p, q, midpoint ℝ x y]|)
    {o : E} {u : Fin 3 → E} (hmem : ∀ i, stepTuple o u i ∈ s) {B : ℝ}
    (hB : ∀ o', ∀ u' ∈ stepVariants u, (∀ i, stepTuple o' ((2⁻¹ : ℝ) • u') i ∈ s) →
      |ψ (stepTuple o' ((2⁻¹ : ℝ) • u'))| ≤ B) :
    |ψ (stepTuple o u)| ≤ 8 * B := by
  -- reorderings
  have hswap : ∀ a b c d : E, |ψ ![a, b, c, d]| = |ψ ![a, b, d, c]| := fun a b c d => by
    rw [← hperm (Equiv.swap 2 3)]
    congr 2; ext i; fin_cases i <;> rfl
  have hrot : ∀ a b c d : E, |ψ ![a, b, c, d]| = |ψ ![a, c, d, b]| := fun a b c d => by
    rw [← hperm (Equiv.swap 1 2 * Equiv.swap 2 3)]
    congr 2; ext i; fin_cases i <;> rfl
  have hflip : ∀ a b c d : E, |ψ ![a, b, c, d]| = |ψ ![a, d, c, b]| := fun a b c d => by
    rw [← hperm (Equiv.swap 1 3)]
    congr 2; ext i; fin_cases i <;> rfl
  have hfirst : ∀ a b c d : E, |ψ ![a, b, c, d]| = |ψ ![b, c, d, a]| := fun a b c d => by
    rw [← hperm (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3)]
    congr 2; ext i; fin_cases i <;> rfl
  obtain ⟨p, hp⟩ : ∃ p, p = o + u 0 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = o + u 0 + u 1 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = o + u 0 + u 1 + u 2 := ⟨_, rfl⟩
  have ho' : o ∈ s := hmem 0
  have hp' : p ∈ s := hp ▸ hmem 1
  have hq' : q ∈ s := hq ▸ hmem 2
  have hr' : r ∈ s := hr ▸ hmem 3
  set z := midpoint ℝ o r with hz
  set w := midpoint ℝ o q with hw
  set v := midpoint ℝ p r with hv
  have hz' : z ∈ s := hs.midpoint_mem ho' hr'
  have hw' : w ∈ s := hs.midpoint_mem ho' hq'
  have hv' : v ∈ s := hs.midpoint_mem hp' hr'
  -- a piece, read as a path
  have hpiece : ∀ (x y c d : E) (τ : Equiv.Perm (Fin 3)) (δ : Fin 3 → ℝ),
      (∀ j, δ j = 1 ∨ δ j = -1) → x ∈ s → y ∈ s → c ∈ s → d ∈ s →
      y - x = (2⁻¹ * δ 0) • u (τ 0) → c - y = (2⁻¹ * δ 1) • u (τ 1) →
      d - c = (2⁻¹ * δ 2) • u (τ 2) → |ψ ![x, d, c, y]| ≤ B := by
    intro x y c d τ δ hδ hx hy hc hd e0 e1 e2
    have e : stepTuple x ((2⁻¹ : ℝ) • fun j => δ j • u (τ j)) = ![x, y, c, d] := by
      ext i
      fin_cases i <;> simp [stepTuple, smul_smul, ← e0, ← e1, ← e2]
    rw [hflip, ← e]
    refine hB _ _ ⟨τ, δ, hδ, rfl⟩ fun i => ?_
    rw [e]
    fin_cases i <;> assumption
  have bound1 : |ψ ![o, p, z, w]| ≤ 2 * B := by
    rw [hrot]
    refine (hbis o p z w ho' hp' hz' hw').trans ?_
    have hm := hs.midpoint_mem ho' hp'
    have b1 := hpiece o (midpoint ℝ o p) w z (Equiv.refl _) ![1, 1, 1]
      (fun j => by fin_cases j <;> simp) ho' hm hw' hz'
      (by simp [midpoint_eq_smul_add, hp]; module)
      (by simp [hw, midpoint_eq_smul_add, hp, hq])
      (by simp [hz, hw, midpoint_eq_smul_add, hq, hr])
    have b2 := hpiece p (midpoint ℝ o p) w z (Equiv.refl _) ![-1, 1, 1]
      (fun j => by fin_cases j <;> simp) hp' hm hw' hz'
      (by simp [midpoint_eq_smul_add, hp]; module)
      (by simp [hw, midpoint_eq_smul_add, hp, hq])
      (by simp [hz, hw, midpoint_eq_smul_add, hq, hr])
    linarith
  have bound2 : |ψ ![q, p, z, w]| ≤ 2 * B := by
    rw [hrot]
    refine (hbis q p z w hq' hp' hz' hw').trans ?_
    have hm := hs.midpoint_mem hq' hp'
    have b1 := hpiece q (midpoint ℝ q p) w z (Equiv.swap 0 1) ![-1, -1, 1]
      (fun j => by fin_cases j <;> simp) hq' hm hw' hz'
      (by simp [midpoint_eq_smul_add, hp, hq]; module)
      (by simp [hw, midpoint_eq_smul_add, hp, hq]; module)
      (by simp [hz, hw, midpoint_eq_smul_add, hq, hr, Equiv.swap_apply_of_ne_of_ne])
    have b2 := hpiece p (midpoint ℝ q p) w z (Equiv.swap 0 1) ![1, -1, 1]
      (fun j => by fin_cases j <;> simp) hp' hm hw' hz'
      (by simp [midpoint_eq_smul_add, hp, hq]; module)
      (by simp [hw, midpoint_eq_smul_add, hp, hq]; module)
      (by simp [hz, hw, midpoint_eq_smul_add, hq, hr, Equiv.swap_apply_of_ne_of_ne])
    linarith
  have bound3 : |ψ ![p, q, z, v]| ≤ 2 * B := by
    rw [hrot]
    refine (hbis p q z v hp' hq' hz' hv').trans ?_
    have hm := hs.midpoint_mem hp' hq'
    have b1 := hpiece p (midpoint ℝ p q) v z (Equiv.swap 0 1 * Equiv.swap 1 2) ![1, 1, -1]
      (fun j => by fin_cases j <;> simp) hp' hm hv' hz'
      (by simp [midpoint_eq_smul_add, hp, hq, Equiv.swap_apply_of_ne_of_ne]; module)
      (by simp [hv, midpoint_eq_smul_add, hp, hq, hr, Equiv.swap_apply_of_ne_of_ne])
      (by simp [hz, hv, midpoint_eq_smul_add, hp, hr])
    have b2 := hpiece q (midpoint ℝ p q) v z (Equiv.swap 0 1 * Equiv.swap 1 2) ![-1, 1, -1]
      (fun j => by fin_cases j <;> simp) hq' hm hv' hz'
      (by simp [midpoint_eq_smul_add, hp, hq, Equiv.swap_apply_of_ne_of_ne]; module)
      (by simp [hv, midpoint_eq_smul_add, hp, hq, hr, Equiv.swap_apply_of_ne_of_ne])
      (by simp [hz, hv, midpoint_eq_smul_add, hp, hr])
    linarith
  have bound4 : |ψ ![r, q, z, v]| ≤ 2 * B := by
    rw [hrot]
    refine (hbis r q z v hr' hq' hz' hv').trans ?_
    have hm := hs.midpoint_mem hr' hq'
    have b1 := hpiece r (midpoint ℝ r q) v z (Equiv.swap 0 2) ![-1, -1, -1]
      (fun j => by fin_cases j <;> simp) hr' hm hv' hz'
      (by simp [midpoint_eq_smul_add, hq, hr]; module)
      (by simp [hv, midpoint_eq_smul_add, hp, hq, hr, Equiv.swap_apply_of_ne_of_ne]; module)
      (by simp [hz, hv, midpoint_eq_smul_add, hp, hr])
    have b2 := hpiece q (midpoint ℝ r q) v z (Equiv.swap 0 2) ![1, -1, -1]
      (fun j => by fin_cases j <;> simp) hq' hm hv' hz'
      (by simp [midpoint_eq_smul_add, hq, hr]; module)
      (by simp [hv, midpoint_eq_smul_add, hp, hq, hr, Equiv.swap_apply_of_ne_of_ne]; module)
      (by simp [hz, hv, midpoint_eq_smul_add, hp, hr])
    linarith
  have h1 : |ψ ![o, p, q, z]| ≤ 4 * B := by
    rw [hswap]
    refine (hbis o q p z ho' hq' hp' hz').trans ?_
    linarith
  have h2 : |ψ ![r, p, q, z]| ≤ 4 * B := by
    rw [hfirst]
    refine (hbis p r q z hp' hr' hq' hz').trans ?_
    linarith
  have h0 := hbis o r p q ho' hr' hp' hq'
  rw [stepTuple, ← hr, ← hq, ← hp]
  linarith

/-- A function of simplices in a convex set that is at most additive under bisections and is
small against the cube of the size on the iterated pieces vanishes. -/
theorem eq_zero_of_bisection (hs : Convex ℝ s)
    (hperm : ∀ (σ : Equiv.Perm (Fin 4)) v, |ψ (v ∘ σ)| = |ψ v|)
    (hbis : ∀ x y p q : E, x ∈ s → y ∈ s → p ∈ s → q ∈ s → |ψ ![x, p, q, y]| ≤
      |ψ ![x, p, q, midpoint ℝ x y]| + |ψ ![y, p, q, midpoint ℝ x y]|)
    {o : E} {u : Fin 3 → E} (hmem : ∀ i, stepTuple o u i ∈ s)
    (hsmall : ∀ ε > 0, ∃ k : ℕ, ∀ o', ∀ u' ∈ stepVariants u,
      (∀ i, stepTuple o' ((2⁻¹ : ℝ) ^ k • u') i ∈ s) →
        |ψ (stepTuple o' ((2⁻¹ : ℝ) ^ k • u'))| ≤ ε / 8 ^ k) :
    ψ (stepTuple o u) = 0 := by
  have hiter : ∀ (k : ℕ) (B : ℝ) (o : E) (v : Fin 3 → E), (∀ i, stepTuple o v i ∈ s) →
      (∀ o', ∀ u' ∈ stepVariants v, (∀ i, stepTuple o' ((2⁻¹ : ℝ) ^ k • u') i ∈ s) →
        |ψ (stepTuple o' ((2⁻¹ : ℝ) ^ k • u'))| ≤ B) → |ψ (stepTuple o v)| ≤ 8 ^ k * B := by
    intro k
    induction k with
    | zero =>
      intro B o v hv hB
      have h := hB o v ⟨Equiv.refl _, fun _ => 1, fun _ => Or.inl rfl, by simp⟩ (by simpa using hv)
      simpa using h
    | succ k ih =>
      intro B o v hv hB
      rw [pow_succ', mul_assoc]
      refine abs_le_eight_mul hs hperm hbis hv fun o' u' hu' hu's => ih B o' _ hu's ?_
      intro o'' u'' hu'' hu''s
      obtain ⟨τ, δ, hδ, rfl⟩ := hu''
      have e : (2⁻¹ : ℝ) ^ k • (fun j => δ j • ((2⁻¹ : ℝ) • u') (τ j)) =
          (2⁻¹ : ℝ) ^ (k + 1) • fun j => δ j • u' (τ j) := by
        funext j
        simp only [Pi.smul_apply, smul_smul]
        ring_nf
      rw [e] at hu''s ⊢
      exact hB _ _ (stepVariants_trans hu' ⟨τ, δ, hδ, rfl⟩) hu''s
  refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨k, hk⟩ := hsmall ε hε
  refine (hiter k (ε / 8 ^ k) o u hmem hk).trans (le_of_eq ?_)
  field_simp
  ring

end Canon

end
