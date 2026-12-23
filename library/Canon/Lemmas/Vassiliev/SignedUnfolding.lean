/-
Reversing coordinates of a family of curves that unfolds double points in Euclidean 3-space.
-/
import Canon.Lemmas.Vassiliev.LinkingOrder

/-!
# Unfoldings and positive unfoldings

A family of curves `G u`, `u ∈ ℝ ^ k`, in Euclidean 3-space that unfolds `k` double points
(`Vassiliev.IsCurveUnfolding`) passes the two branches of the `j`-th double point through each
other as `u j` passes `0`; the triple product of the two velocities and of the velocity of
separation (`Vassiliev.wallTriple`) does not vanish on the wall `u j = 0`, so it has a constant
sign there.  Reading the family backwards in the `j`-th coordinate changes this sign on the `j`-th
wall and on no other.  So every unfolding becomes one with positive triple products on all walls
after reversing some coordinates, and the alternating sum of any function of curves over the
corners `(± 1, …, ± 1)` changes by a sign only.

Everything is stated for plain functions, so that it can be used to test the notions of complete
resolution and of Vassiliev invariant.

## Main results

* `Vassiliev.IsCurveUnfolding.comp_negCoord`: an unfolding read backwards in one coordinate is an
  unfolding.
* `Vassiliev.wallTriple_comp_negCoord_self`, `Vassiliev.wallTriple_comp_negCoord_of_ne`: the effect
  on the triple products.
* `Vassiliev.IsCurveUnfolding.sum_corner_eq_zero_of_forall_pos`: if the alternating sum of a
  function of curves over the corners vanishes for all unfoldings with positive triple products,
  it vanishes for all unfoldings.
* `Vassiliev.IsCurveUnfolding.exists_negCoords_pos`: every unfolding has positive triple products
  on all walls after reversing some coordinates (`Vassiliev.negCoords`);
  `Vassiliev.Cube.sum_xor`: the effect on alternating sums over the corners.
-/

open Function Finset Knot
open scoped ContDiff

noncomputable section

namespace Vassiliev

variable {n k : ℕ}

/-- The family of curves `G u`, `u ∈ ℝ ^ k`, in `ℝ³` unfolds the curves `γ` at the pairs of
parameter points `br j true`, `br j false`: it is jointly smooth, `G 0 = γ`, every `G u` has
nowhere vanishing velocity, two parameter points have the same image under `G u` exactly when
they are the same point of the circles `ℝ / 2πℤ` or the two points of a pair with `u j = 0`, and on
the wall `u j = 0` the velocities of the two branches through the `j`-th pair and the velocity at
which they separate as `u j` varies are linearly independent. -/
def IsCurveUnfolding (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (br : Fin k → Bool → Fin n × ℝ)
    (G : (Fin k → ℝ) → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ i, ContDiff ℝ ∞ fun x : (Fin k → ℝ) × ℝ => G x.1 i x.2) ∧ (∀ i t, G 0 i t = γ i t) ∧
    (∀ u i t, deriv (G u i) t ≠ 0) ∧
    (∀ (u : Fin k → ℝ) (p q : Fin n × ℝ), G u p.1 p.2 = G u q.1 q.2 ↔
      (p.1 = q.1 ∧ ∃ m : ℤ, p.2 - q.2 = m * (2 * Real.pi)) ∨ ∃ j b, u j = 0 ∧
        (p.1 = (br j b).1 ∧ ∃ m : ℤ, p.2 - (br j b).2 = m * (2 * Real.pi)) ∧
        (q.1 = (br j !b).1 ∧ ∃ m : ℤ, q.2 - (br j !b).2 = m * (2 * Real.pi))) ∧
    ∀ (u : Fin k → ℝ) (j : Fin k), u j = 0 → LinearIndependent ℝ
      ![deriv (G u (br j true).1) (br j true).2, deriv (G u (br j false).1) (br j false).2,
        deriv (fun s => G (update u j s) (br j true).1 (br j true).2) 0 -
          deriv (fun s => G (update u j s) (br j false).1 (br j false).2) 0]

variable {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} {br : Fin k → Bool → Fin n × ℝ}
  {G : (Fin k → ℝ) → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- Reversing the `j`-th coordinate reverses the velocity at which a point of the family moves as
that coordinate passes `0`. -/
theorem deriv_comp_negCoord_update_self (G : (Fin k → ℝ) → Fin n → ℝ → EuclideanSpace ℝ (Fin 3))
    (j : Fin k) (u : Fin k → ℝ) (i : Fin n) (t : ℝ) :
    deriv (fun s => G (negCoord j (update u j s)) i t) 0 =
      -deriv (fun s => G (update (negCoord j u) j s) i t) 0 := by
  have e : (fun s => G (negCoord j (update u j s)) i t) =
      fun s => (fun r => G (update (negCoord j u) j r) i t) (-s) :=
    funext fun s => by rw [negCoord_update_self]
  rw [e]
  have h := deriv_comp_neg (fun r => G (update (negCoord j u) j r) i t) 0
  rw [neg_zero] at h
  exact h

/-- The triple product on the `j`-th wall of a family read backwards in the `j`-th coordinate is
the opposite of that of the family. -/
theorem wallTriple_comp_negCoord_self (G : (Fin k → ℝ) → Fin n → ℝ → EuclideanSpace ℝ (Fin 3))
    (br : Fin k → Bool → Fin n × ℝ) (j : Fin k) (u : Fin k → ℝ) :
    wallTriple (fun u => G (negCoord j u)) br j u = -wallTriple G br j (negCoord j u) := by
  unfold wallTriple
  rw [deriv_comp_negCoord_update_self, deriv_comp_negCoord_update_self, ← neg_sub',
    tripleProduct_eq, tripleProduct_eq]
  simp only [PiLp.neg_apply]
  ring

/-- The triple product on another wall of a family read backwards in the `j`-th coordinate is
that of the family. -/
theorem wallTriple_comp_negCoord_of_ne (G : (Fin k → ℝ) → Fin n → ℝ → EuclideanSpace ℝ (Fin 3))
    (br : Fin k → Bool → Fin n × ℝ) {j l : Fin k} (h : l ≠ j) (u : Fin k → ℝ) :
    wallTriple (fun u => G (negCoord j u)) br l u = wallTriple G br l (negCoord j u) := by
  unfold wallTriple
  simp only [negCoord_update_of_ne h]

namespace IsCurveUnfolding

/-- The triple products on the walls of an unfolding do not vanish. -/
theorem wallTriple_ne_zero (h : IsCurveUnfolding γ br G) (u : Fin k → ℝ) (j : Fin k)
    (hu : u j = 0) : wallTriple G br j u ≠ 0 :=
  tripleProduct_ne_zero_of_linearIndependent (h.2.2.2.2 u j hu)

/-- An unfolding read backwards in one coordinate is an unfolding. -/
theorem comp_negCoord (h : IsCurveUnfolding γ br G) (j : Fin k) :
    IsCurveUnfolding γ br fun u => G (negCoord j u) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun i => ?_, fun i t => ?_, fun u i t => h3 _ i t, fun u p q => ?_, fun u l hl => ?_⟩
  · have e : ContDiff ℝ ∞ fun x : (Fin k → ℝ) × ℝ => (negCoord j x.1, x.2) :=
      ((contDiff_negCoord j).comp contDiff_fst).prodMk contDiff_snd
    exact (h1 i).comp e
  · show G (negCoord j 0) i t = γ i t
    rw [negCoord_zero]
    exact h2 i t
  · rw [h4 (negCoord j u) p q]
    simp only [negCoord_apply_eq_zero_iff]
  · have h := h5 (negCoord j u) l ((negCoord_apply_eq_zero_iff j l u).2 hl)
    by_cases hjl : l = j
    · subst hjl
      rw [deriv_comp_negCoord_update_self, deriv_comp_negCoord_update_self, ← neg_sub']
      exact linearIndependent_neg_third h
    · simp only [negCoord_update_of_ne hjl]
      exact h

/-- If the triple products of an unfolding are positive at the origin, they are positive on all
walls. -/
theorem wallTriple_pos (h : IsCurveUnfolding γ br G) (h0 : ∀ j, 0 < wallTriple G br j 0)
    (u : Fin k → ℝ) (j : Fin k) (hu : u j = 0) : 0 < wallTriple G br j u := by
  have hs := sign_wallTriple_eq h.1 j (fun v hv => h.wallTriple_ne_zero v j hv) hu
    (rfl : (0 : Fin k → ℝ) j = 0)
  rw [Real.sign_of_pos (h0 j)] at hs
  by_contra hneg
  have hlt : wallTriple G br j u < 0 :=
    lt_of_le_of_ne (not_lt.1 hneg) (h.wallTriple_ne_zero u j hu)
  rw [Real.sign_of_neg hlt] at hs
  norm_num at hs

/-- **Positive unfoldings suffice.**  Let `g` be a function of families of curves with values in
an abelian group.  If the alternating sum of `g` over the corners `(± 1, …, ± 1)` vanishes for
every unfolding of `γ` all of whose triple products on the walls are positive, then it vanishes for
every unfolding of `γ`: reversing the coordinates with a negative triple product gives a positive
unfolding and changes the alternating sum by a sign. -/
theorem sum_corner_eq_zero_of_forall_pos {A : Type*} [AddCommGroup A]
    (g : (Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) → A)
    (H : ∀ G, IsCurveUnfolding γ br G → (∀ u j, u j = 0 → 0 < wallTriple G br j u) →
      ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (univ.filter fun j => ε j = false).card •
        g (G fun j => if ε j then 1 else -1) = 0)
    (h : IsCurveUnfolding γ br G) :
    ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (univ.filter fun j => ε j = false).card •
      g (G fun j => if ε j then 1 else -1) = 0 := by
  induction hm : (univ.filter fun j => wallTriple G br j 0 < 0).card generalizing G with
  | zero =>
    refine H G h (h.wallTriple_pos fun j => ?_)
    have hj : j ∉ univ.filter fun j => wallTriple G br j 0 < 0 := by
      rw [card_eq_zero.1 hm]
      exact notMem_empty j
    simp only [mem_filter, mem_univ, true_and, not_lt] at hj
    exact lt_of_le_of_ne hj (h.wallTriple_ne_zero 0 j rfl).symm
  | succ m ih =>
    obtain ⟨j, hj⟩ : (univ.filter fun j => wallTriple G br j 0 < 0).Nonempty := by
      rw [← card_pos, hm]
      exact Nat.succ_pos m
    simp only [mem_filter, mem_univ, true_and] at hj
    have hset : (univ.filter fun l => wallTriple (fun u => G (negCoord j u)) br l 0 < 0) =
        (univ.filter fun l => wallTriple G br l 0 < 0).erase j := by
      ext l
      simp only [mem_filter, mem_univ, true_and, mem_erase]
      by_cases hl : l = j
      · subst hl
        rw [wallTriple_comp_negCoord_self, negCoord_zero]
        constructor
        · intro h'
          linarith
        · intro h'
          exact absurd rfl h'.1
      · rw [wallTriple_comp_negCoord_of_ne G br hl, negCoord_zero]
        simp [hl]
    have hcard : (univ.filter fun l => wallTriple (fun u => G (negCoord j u)) br l 0 < 0).card
        = m := by
      rw [hset, card_erase_of_mem (by simpa using hj), hm]
      rfl
    have h1 := ih (h.comp_negCoord j) hcard
    simp only [negCoord_corner] at h1
    have h2 := Cube.sum_flip (fun ε : Fin k → Bool => g (G fun l => if ε l then 1 else -1)) j
    have h3 : (∑ η : Fin k → Bool, (-1 : ℤ) ^ Cube.numFalse η •
        g (G fun l => if Cube.flip j η l then 1 else -1)) = 0 := h1
    rw [h3] at h2
    exact neg_eq_zero.1 h2.symm

end IsCurveUnfolding

/-! ### Reversing several coordinates -/

/-- The parity of the number of `false` entries of a vertex of a cube, as a product of signs. -/
theorem Cube.neg_one_pow_card_false_eq_prod {ι : Type*} [Fintype ι] (η : ι → Bool) :
    (-1 : ℤ) ^ (univ.filter fun i => η i = false).card = ∏ i, if η i then 1 else -1 := by
  rw [← prod_const, prod_filter]
  refine prod_congr rfl fun i _ => ?_
  cases η i <;> simp

/-- Exchanging the entries of the vertices at the coordinates marked by `σ` multiplies the
alternating sum over the vertices of a cube by `-1` for each marked coordinate. -/
theorem Cube.sum_xor {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*} [AddCommGroup A]
    (f : (ι → Bool) → A) (σ : ι → Bool) :
    ∑ η : ι → Bool, (-1 : ℤ) ^ (univ.filter fun i => η i = false).card •
        f (fun i => xor (σ i) (η i)) =
      (-1 : ℤ) ^ (univ.filter fun i => σ i = true).card •
        ∑ η : ι → Bool, (-1 : ℤ) ^ (univ.filter fun i => η i = false).card • f η := by
  have hinv : ∀ η : ι → Bool, (fun i => xor (σ i) (xor (σ i) (η i))) = η := fun η => by
    funext i
    cases σ i <;> cases η i <;> rfl
  have hsign : ∀ η : ι → Bool,
      (-1 : ℤ) ^ (univ.filter fun i => xor (σ i) (η i) = false).card =
        (-1 : ℤ) ^ (univ.filter fun i => σ i = true).card *
          (-1 : ℤ) ^ (univ.filter fun i => η i = false).card := by
    intro η
    rw [Cube.neg_one_pow_card_false_eq_prod, Cube.neg_one_pow_card_false_eq_prod,
      ← prod_const, prod_filter, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    cases σ i <;> cases η i <;> simp
  rw [smul_sum]
  refine Fintype.sum_equiv (Equiv.mk (fun (η : ι → Bool) i => xor (σ i) (η i))
    (fun (η : ι → Bool) i => xor (σ i) (η i)) hinv hinv) _ _ fun η => ?_
  simp only [Equiv.coe_fn_mk]
  rw [hsign, ← mul_smul, ← mul_assoc, ← mul_pow]
  simp

/-- The point `u` of `ℝ ^ k` with the coordinates marked by `σ` reversed. -/
def negCoords (σ : Fin k → Bool) (u : Fin k → ℝ) : Fin k → ℝ :=
  fun l => if σ l then -u l else u l

theorem negCoords_zero (σ : Fin k → Bool) : negCoords σ 0 = 0 := by
  funext l
  simp [negCoords]

/-- A coordinate vanishes after the reversal exactly when it vanishes before. -/
theorem negCoords_apply_eq_zero_iff (σ : Fin k → Bool) (u : Fin k → ℝ) (l : Fin k) :
    negCoords σ u l = 0 ↔ u l = 0 := by
  unfold negCoords
  split_ifs
  · exact neg_eq_zero
  · exact Iff.rfl

/-- Moving along one coordinate before the reversal is moving along it, forwards or backwards,
after the reversal. -/
theorem negCoords_update (σ : Fin k → Bool) (u : Fin k → ℝ) (j : Fin k) (s : ℝ) :
    negCoords σ (update u j s) = update (negCoords σ u) j (if σ j then -s else s) := by
  funext l
  by_cases h : l = j
  · subst h
    simp [negCoords]
  · simp [negCoords, update_of_ne h]

/-- The reversal carries the corner `u l = ± 1` named by a sequence of truth values to the corner
named by the sequence with the marked entries exchanged. -/
theorem negCoords_corner (σ ε : Fin k → Bool) :
    negCoords σ (fun l => if ε l then (1 : ℝ) else -1) =
      fun l => if xor (σ l) (ε l) then (1 : ℝ) else -1 := by
  funext l
  unfold negCoords
  by_cases hσ : σ l = true <;> by_cases hε : ε l = true <;> simp [hσ, hε]

/-- The reversal of some coordinates is a smooth map. -/
theorem contDiff_negCoords (σ : Fin k → Bool) : ContDiff ℝ ∞ (negCoords σ) := by
  rw [contDiff_pi]
  intro l
  unfold negCoords
  split_ifs
  · exact (contDiff_apply ℝ ℝ l).neg
  · exact contDiff_apply ℝ ℝ l

/-- Reversing coordinates reverses the velocity at which a point of the family moves as a marked
coordinate passes `0`, and keeps it for the other coordinates. -/
theorem deriv_comp_negCoords_update (G : (Fin k → ℝ) → Fin n → ℝ → EuclideanSpace ℝ (Fin 3))
    (σ : Fin k → Bool) (j : Fin k) (u : Fin k → ℝ) (i : Fin n) (t : ℝ) :
    deriv (fun s => G (negCoords σ (update u j s)) i t) 0 =
      (if σ j then (-1 : ℝ) else 1) • deriv (fun s => G (update (negCoords σ u) j s) i t) 0 := by
  simp only [negCoords_update]
  cases σ j
  · simp
  · simp only [if_true, neg_smul, one_smul]
    have h := deriv_comp_neg (fun r => G (update (negCoords σ u) j r) i t) 0
    rw [neg_zero] at h
    exact h

/-- The triple product on the `j`-th wall of a family with some coordinates reversed is that of
the family, with the opposite sign if the `j`-th coordinate is reversed. -/
theorem wallTriple_comp_negCoords (G : (Fin k → ℝ) → Fin n → ℝ → EuclideanSpace ℝ (Fin 3))
    (br : Fin k → Bool → Fin n × ℝ) (σ : Fin k → Bool) (j : Fin k) (u : Fin k → ℝ) :
    wallTriple (fun u => G (negCoords σ u)) br j u =
      (if σ j then (-1 : ℝ) else 1) * wallTriple G br j (negCoords σ u) := by
  unfold wallTriple
  rw [deriv_comp_negCoords_update, deriv_comp_negCoords_update, ← smul_sub,
    tripleProduct_smul_right]

namespace IsCurveUnfolding

/-- An unfolding read backwards in some coordinates is an unfolding. -/
theorem comp_negCoords (h : IsCurveUnfolding γ br G) (σ : Fin k → Bool) :
    IsCurveUnfolding γ br fun u => G (negCoords σ u) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun i => ?_, fun i t => ?_, fun u i t => h3 _ i t, fun u p q => ?_, fun u l hl => ?_⟩
  · have e : ContDiff ℝ ∞ fun x : (Fin k → ℝ) × ℝ => (negCoords σ x.1, x.2) :=
      ((contDiff_negCoords σ).comp contDiff_fst).prodMk contDiff_snd
    exact (h1 i).comp e
  · show G (negCoords σ 0) i t = γ i t
    rw [negCoords_zero]
    exact h2 i t
  · rw [h4 (negCoords σ u) p q]
    simp only [negCoords_apply_eq_zero_iff]
  · have h := h5 (negCoords σ u) l ((negCoords_apply_eq_zero_iff σ u l).2 hl)
    rw [deriv_comp_negCoords_update, deriv_comp_negCoords_update, ← smul_sub]
    cases σ l
    · simpa using h
    · simp only [if_true, neg_smul, one_smul]
      exact linearIndependent_neg_third h

/-- **Every unfolding becomes positive after reversing some coordinates**: those whose wall
carries a negative triple product. -/
theorem exists_negCoords_pos (h : IsCurveUnfolding γ br G) :
    ∃ σ : Fin k → Bool, IsCurveUnfolding γ br (fun u => G (negCoords σ u)) ∧
      ∀ (u : Fin k → ℝ) (j : Fin k), u j = 0 →
        0 < wallTriple (fun u => G (negCoords σ u)) br j u := by
  classical
  refine ⟨fun j => decide (wallTriple G br j 0 < 0), h.comp_negCoords _,
    (h.comp_negCoords _).wallTriple_pos fun j => ?_⟩
  rw [wallTriple_comp_negCoords, negCoords_zero]
  by_cases hj : wallTriple G br j 0 < 0
  · simp only [hj, decide_true, if_true]
    linarith
  · simp only [hj, decide_false, Bool.false_eq_true, if_false, one_mul]
    exact lt_of_le_of_ne (not_lt.1 hj) (h.wallTriple_ne_zero 0 j rfl).symm

end IsCurveUnfolding

end Vassiliev
