/-
The pairing of two homomorphisms to the integers on a labelled boundary chain.
-/
import Canon.Lemmas.LowDimensionalTopology.BoundarySign.TreePrimitive
import Canon.Lemmas.LowDimensionalTopology.ListedGroup.Pairing
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.LinearCombination

/-!
# The pairing of a boundary component at the level of groups

Labels in a group `G` on the pairs of vertices of signed triangles, multiplicative on each
triangle, evaluate two-cocycles of `G` on the boundary chain and coboundaries to zero.  On the cup
product of two homomorphisms to the integers this is the cup pairing of the two cocycles that they
give on the pairs.  Automorphisms that change two-cocycles by coboundaries keep the pairing.

## Main definitions and results

* `LowDimensionalTopology.BoundarySign.IsLabelling`, `chainValue`, `cup`, `cupPairing`.
* `LowDimensionalTopology.BoundarySign.cupPairing_eq_pairing`: the link with the computed pairing.
* `LowDimensionalTopology.BoundarySign.chainValue_comp`: invariance.
* `LowDimensionalTopology.BoundarySign.cupPairing_comp_conj`: inner automorphisms.
* `LowDimensionalTopology.BoundarySign.cupPairing_comp_of_tree`: automorphisms realised on a tree.
-/

open LowDimensionalTopology.ListedGroup

namespace LowDimensionalTopology.BoundarySign

variable {G : Type*} [Group G] {T U : List (List ℕ)} {s : List Bool} {l : ℕ → ℕ → G}

/-- Labels of the pairs that multiply on the listed triangles. -/
def IsLabelling (U : List (List ℕ)) (l : ℕ → ℕ → G) : Prop :=
  ∀ u ∈ U, l (u.getD 0 0) (u.getD 1 0) * l (u.getD 1 0) (u.getD 2 0) =
    l (u.getD 0 0) (u.getD 2 0)

/-- The value of a two-cochain of the group on the labelled chain. -/
def chainValue (T : List (List ℕ)) (s : List Bool) (U : List (List ℕ)) (l : ℕ → ℕ → G)
    (w : G → G → ℤ) : ℤ :=
  chainEval (signedFaces T s) fun u =>
    bif U.any (fun v => decide (v = u)) then
      w (l (u.getD 0 0) (u.getD 1 0)) (l (u.getD 1 0) (u.getD 2 0)) else 0

/-- The cup product of two homomorphisms to the integers. -/
def cup (c e : G →* Multiplicative ℤ) (a b : G) : ℤ := (c a).toAdd * (e b).toAdd

/-- The cup product is a cocycle. -/
theorem isTwoCocycle_cup (c e : G →* Multiplicative ℤ) :
    IsTwoCocycle fun a b => (cup c e a b : ℚ) := fun a b d => by
  simp only [cup, map_mul, toAdd_mul]
  push_cast
  ring

/-- The pairing of two homomorphisms. -/
def cupPairing (T : List (List ℕ)) (s : List Bool) (U : List (List ℕ)) (l : ℕ → ℕ → G)
    (c e : G →* Multiplicative ℤ) : ℤ :=
  chainValue T s U l (cup c e)

/-- The pairing is that of the values of the homomorphisms on the labels. -/
theorem cupPairing_eq_pairing (c e : G →* Multiplicative ℤ) :
    cupPairing T s U l c e =
      pairing T s U (fun x y => (c (l x y)).toAdd) (fun x y => (e (l x y)).toAdd) :=
  rfl

/-- The values of a homomorphism on a labelling are a cocycle. -/
theorem IsLabelling.coboundary_eq_zero (hl : IsLabelling U l) (c : G →* Multiplicative ℤ)
    {u : List ℕ} (hu : u ∈ U) : coboundary (fun x y => (c (l x y)).toAdd) u = 0 := by
  simp only [coboundary, ← hl u hu, map_mul, toAdd_mul]
  ring

/-- **Coboundaries evaluate to zero**, also those of rational cochains: a multiple of the
cochain is integral on the labels. -/
theorem chainValue_eq_of_primitive (h : boundsTest T s U = true) (hl : IsLabelling U l)
    {w w' : G → G → ℤ} {φ : G → ℚ}
    (hφ : IsPrimitive (fun a b => ((w' a b - w a b : ℤ) : ℚ)) φ) :
    chainValue T s U l w' = chainValue T s U l w := by
  let L := U.flatMap fun u => [l (u.getD 0 0) (u.getD 1 0), l (u.getD 1 0) (u.getD 2 0),
    l (u.getD 0 0) (u.getD 2 0)]
  let N : ℕ := (L.map fun g => (φ g).den).prod
  have hN : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.2
    (List.prod_ne_zero fun h0 => by simp [(φ _).den_nz] at h0)
  let φ' : G → ℤ := fun g => ((N : ℚ) * φ g).num
  have hint : ∀ g ∈ L, (φ' g : ℚ) = N * φ g := fun g hg => by
    obtain ⟨m, hm⟩ := List.dvd_prod (List.mem_map_of_mem (f := fun g => (φ g).den) hg)
    have e : (N : ℚ) * φ g = ((m * (φ g).num : ℤ) : ℚ) := by
      rw [show N = (φ g).den * m from hm, Nat.cast_mul, Int.cast_mul, Int.cast_natCast,
        mul_comm ((φ g).den : ℚ), mul_assoc, Rat.den_mul_eq_num]
    simp only [φ', e, Rat.num_intCast]
  have h0 := chainEval_coboundary h fun x y => φ' (l x y)
  have key : (fun u => (N : ℤ) * bif U.any (fun v => decide (v = u)) then
        w' (l (u.getD 0 0) (u.getD 1 0)) (l (u.getD 1 0) (u.getD 2 0)) else 0) =
      fun u => ((N : ℤ) * bif U.any (fun v => decide (v = u)) then
        w (l (u.getD 0 0) (u.getD 1 0)) (l (u.getD 1 0) (u.getD 2 0)) else 0) +
        -1 * (bif U.any (fun v => decide (v = u)) then coboundary (fun x y => φ' (l x y)) u
            else 0) := by
    funext u
    cases hU : U.any fun v => decide (v = u)
    · simp
    · obtain ⟨v, hv, hvu⟩ := List.any_eq_true.1 hU
      have huU : u ∈ U := of_decide_eq_true hvu ▸ hv
      have hu := hl u huU
      have h1 := hφ (l (u.getD 0 0) (u.getD 1 0)) (l (u.getD 1 0) (u.getD 2 0))
      rw [hu] at h1
      simp only [cond_true, coboundary]
      apply Int.cast_injective (α := ℚ)
      push_cast
      rw [hint _ (List.mem_flatMap.2 ⟨u, huU, by simp⟩),
        hint _ (List.mem_flatMap.2 ⟨u, huU, by simp⟩),
            hint _ (List.mem_flatMap.2 ⟨u, huU, by simp⟩)]
      push_cast at h1
      linear_combination -(N : ℚ) * h1
  have hmul : ∀ (k : ℤ) (f : List ℕ → ℤ), chainEval (signedFaces T s) (fun u => k * f u) =
      k * chainEval (signedFaces T s) f := fun k f => by
    induction signedFaces T s with
    | nil => simp [chainEval]
    | cons q C ih =>
      simp only [chainEval, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      ring
  refine mul_left_cancel₀ hN ?_
  rw [chainValue, chainValue, ← hmul, ← hmul, key, chainEval_add, hmul (-1), h0]
  ring

/-- An endomorphism that changes a two-cocycle by a coboundary keeps its value. -/
theorem chainValue_comp (h : boundsTest T s U = true) (hl : IsLabelling U l) (α : G →* G)
    {w : G → G → ℤ} {φ : G → ℚ}
    (hφ : IsPrimitive (fun a b => (w (α a) (α b) : ℚ) - w a b) φ) :
    chainValue T s U (fun x y => α (l x y)) w = chainValue T s U l w :=
  chainValue_eq_of_primitive (w' := fun a b => w (α a) (α b)) h hl (by simpa using hφ)

/-- Composing both homomorphisms is labelling by the image. -/
theorem cupPairing_comp {H : Type*} [Group H] (f : G →* H) (c e : H →* Multiplicative ℤ) :
    cupPairing T s U l (c.comp f) (e.comp f) = cupPairing T s U (fun x y => f (l x y)) c e :=
  rfl

/-- Inner automorphisms keep the pairing. -/
theorem cupPairing_comp_conj (h : boundsTest T s U = true) (hl : IsLabelling U l) (k : G)
    (c e : G →* Multiplicative ℤ) :
    cupPairing T s U (fun x y => k * l x y * k⁻¹) c e = cupPairing T s U l c e := by
  obtain ⟨φ, hφ⟩ := exists_primitive_conj_sub (isTwoCocycle_cup c e) k
  exact chainValue_comp (w := cup c e) h hl (MulAut.conj k).toMonoidHom hφ

/-- **An automorphism realised on a tree by translations of the edges keeps the pairing.** -/
theorem cupPairing_comp_of_tree {V : Type*} [Nonempty V] [MulAction G V] {R : SimpleGraph V}
    (hR : R.IsTree) (hadj : ∀ (g : G) {x y : V}, R.Adj x y → R.Adj (g • x) (g • y))
    (h : boundsTest T s U = true) (hl : IsLabelling U l) (α : G ≃* G) (σ : V → V)
    (hσ : ∀ g v, σ (g • v) = α g • σ v)
    (hedge : ∀ x y, R.Adj x y → ∃ k : G, σ x = k • x ∧ σ y = k • y ∧
      ∀ g : G, s(g • x, g • y) = s(x, y) → α g = k * g * k⁻¹)
    (c e : G →* Multiplicative ℤ)
    (hloc : ∀ v : V, ∃ φ : G → ℚ,
      ∀ a b, a • v = v → b • v = v → φ (a * b) = φ a + φ b + (cup c e a b : ℚ)) :
    cupPairing T s U (fun x y => α (l x y)) c e = cupPairing T s U l c e := by
  obtain ⟨φ, hφ⟩ :=
    exists_primitive_comp_sub hR hadj (isTwoCocycle_cup c e) hloc α σ hσ hedge
  exact chainValue_comp (w := cup c e) h hl α.toMonoidHom hφ

end LowDimensionalTopology.BoundarySign
