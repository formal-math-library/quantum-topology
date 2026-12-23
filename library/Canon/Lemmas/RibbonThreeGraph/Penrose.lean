/-
The weight of trivalent ribbon graphs given by the Lie algebra of the cross product: the signed
number of edge colourings with three colours.
-/
import Canon.Combinatorics.RibbonThreeGraph.Moves
import Canon.Lemmas.RibbonThreeGraph.Examples
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.FinCases

/-!
# The cross product weight of trivalent ribbon graphs

The structure constants of the Lie algebra of the cross product on a space of dimension three
are the values `leviCivita i j k` of the alternating symbol. Contracting one copy of this tensor
per vertex of a trivalent ribbon graph along the edges gives an integer, here `penrose`: the sum
over all colourings of the edges with three colours of the product over the vertices of the
symbol of the three colours at the vertex, taken in the cyclic order.

## Main results

* `FockGoncharov.TrivalentRibbonGraph.penrose_reverseAt`: reversing the cyclic order at a vertex
  changes the sign of the weight.
* `FockGoncharov.TrivalentRibbonGraph.penrose_ihx`: the weights of a graph and of the graphs `H`
  and `X` at an edge satisfy `I - H + X = 0`; this is the Jacobi identity.
* `FockGoncharov.TrivalentRibbonGraph.penrose_eq_of_equiv`: isomorphic graphs have the same
  weight.
* `FockGoncharov.TrivalentRibbonGraph.penrose_planarTheta`, `penrose_twistedTheta`,
  `penrose_dumbbell`: the weights `-6`, `6` and `0` of the graphs with two vertices.
-/

namespace FockGoncharov

/-- The alternating symbol on three colours: `1` on the cyclic triples `(i, i + 1, i + 2)`,
`-1` on the triples `(i, i + 2, i + 1)` and `0` on the triples with a repeated colour. -/
def leviCivita (i j k : Fin 3) : ℤ :=
  if j = i + 1 ∧ k = i + 2 then 1 else if j = i + 2 ∧ k = i + 1 then -1 else 0

/-- The alternating symbol does not change under a cyclic rotation of its three arguments. -/
theorem leviCivita_rotate : ∀ i j k : Fin 3, leviCivita j k i = leviCivita i j k := by decide

/-- The alternating symbol changes sign when its last two arguments are exchanged. -/
theorem leviCivita_swap₂₃ : ∀ i j k : Fin 3, leviCivita i k j = -leviCivita i j k := by decide

/-- The alternating symbol changes sign when its first two arguments are exchanged. -/
theorem leviCivita_swap₁₂ : ∀ i j k : Fin 3, leviCivita j i k = -leviCivita i j k := by decide

/-- The alternating symbol changes sign when its first and last arguments are exchanged. -/
theorem leviCivita_swap₁₃ : ∀ i j k : Fin 3, leviCivita k j i = -leviCivita i j k := by decide

/-- The cube of every value of the alternating symbol is that value. -/
theorem leviCivita_mul_self_mul_self :
    ∀ i j k : Fin 3, leviCivita i j k * leviCivita i j k * leviCivita i j k = leviCivita i j k := by
  decide

/-- The Jacobi identity for the alternating symbol, summed over the colour of the middle edge,
which is written `x + j` with `j` running over the three colours. -/
theorem leviCivita_jacobi : ∀ x a b c e : Fin 3,
    ∑ j : Fin 3, (leviCivita (x + j) a b * leviCivita (x + j) c e -
      leviCivita (x + j) b c * leviCivita (x + j) e a +
      leviCivita (x + j) a c * leviCivita (x + j) e b) = 0 := by
  decide

namespace TrivalentRibbonGraph

variable {E : Type*} (Γ : TrivalentRibbonGraph E)

/-- The second half-edge after `d` at its vertex is not `d`. -/
theorem rot_rot_ne (d : E × Bool) : Γ.rot (Γ.rot d) ≠ d := by
  intro h
  refine Γ.rot_ne d ?_
  have h3 := Γ.rot_rot_rot d
  rw [h] at h3
  exact h3

/-- The three half-edges at a vertex are different. -/
theorem rot_pow_injective (d : E × Bool) {i j : Fin 3}
    (h : (Γ.rot ^ (i : ℕ)) d = (Γ.rot ^ (j : ℕ)) d) : i = j := by
  have h1 := Γ.rot_ne d
  have h2 := Γ.rot_rot_ne d
  have h3 := Γ.rot_ne (Γ.rot d)
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, h1, h2, h3, h1.symm, h2.symm, h3.symm] at h ⊢

/-- A half-edge and its images under the powers of the rotation lie at one vertex. -/
theorem sameCycle_rot_pow (d : E × Bool) (n : ℕ) : Γ.rot.SameCycle d ((Γ.rot ^ n) d) :=
  ⟨n, by rw [zpow_natCast]⟩

/-- The factor of a vertex in the weight of a colouring `k` of the half-edges: the alternating
symbol of the colours of `d` and of the next two half-edges at its vertex. -/
def vertexTerm (k : E × Bool → Fin 3) (d : E × Bool) : ℤ :=
  leviCivita (k d) (k (Γ.rot d)) (k (Γ.rot (Γ.rot d)))

/-- The factor of a vertex does not depend on the half-edge chosen at the vertex. -/
theorem vertexTerm_rot (k : E × Bool → Fin 3) (d : E × Bool) :
    Γ.vertexTerm k (Γ.rot d) = Γ.vertexTerm k d := by
  unfold vertexTerm
  rw [Γ.rot_rot_rot, leviCivita_rotate]

variable [Fintype E]

/-- The weight of a colouring `k` of the half-edges: the product of the factors of the vertices,
each vertex being counted once for each of its three half-edges; the cube of a factor is the
factor. -/
def penroseTerm (k : E × Bool → Fin 3) : ℤ :=
  ∏ d : E × Bool, Γ.vertexTerm k d

/-- Reattaching the half-edges through `τ` amounts to colouring the half-edge `d` with the
colour of `τ d`. -/
theorem penroseTerm_reattach (τ : Equiv.Perm (E × Bool)) (k : E × Bool → Fin 3) :
    (Γ.reattach τ).penroseTerm k = Γ.penroseTerm (k ∘ τ) := by
  unfold penroseTerm
  refine (Fintype.prod_equiv τ _ _ fun d => ?_).symm
  change leviCivita (k (τ d)) (k (τ (Γ.rot d))) (k (τ (Γ.rot (Γ.rot d)))) =
    leviCivita (k (τ d)) (k (τ (Γ.rot (τ.symm (τ d)))))
      (k (τ (Γ.rot (τ.symm (τ (Γ.rot (τ.symm (τ d))))))))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

variable [DecidableEq E]

/-- The cross product weight of a trivalent ribbon graph: the sum over the colourings of the
edges with three colours of the weights of the colourings. -/
def penrose : ℤ :=
  ∑ c : E → Fin 3, Γ.penroseTerm fun d => c d.1

/-- The weight of the reattached graph. -/
theorem penrose_reattach (τ : Equiv.Perm (E × Bool)) :
    (Γ.reattach τ).penrose = ∑ c : E → Fin 3, Γ.penroseTerm ((fun d => c d.1) ∘ τ) := by
  unfold penrose
  exact Finset.sum_congr rfl fun c _ => Γ.penroseTerm_reattach τ _

/-- Exchanging the colours of the two half-edges after `d₀` at its vertex changes the sign of
the weight of a colouring. -/
theorem penroseTerm_comp_swap (d₀ : E × Bool) (k : E × Bool → Fin 3) :
    Γ.penroseTerm (k ∘ Equiv.swap (Γ.rot d₀) (Γ.rot (Γ.rot d₀))) = -Γ.penroseTerm k := by
  have h01 : d₀ ≠ Γ.rot d₀ := (Γ.rot_ne d₀).symm
  have h02 : d₀ ≠ Γ.rot (Γ.rot d₀) := (Γ.rot_rot_ne d₀).symm
  have h12 : Γ.rot d₀ ≠ Γ.rot (Γ.rot d₀) := (Γ.rot_ne (Γ.rot d₀)).symm
  have hs0 : Equiv.swap (Γ.rot d₀) (Γ.rot (Γ.rot d₀)) d₀ = d₀ :=
    Equiv.swap_apply_of_ne_of_ne h01 h02
  have hs1 : Equiv.swap (Γ.rot d₀) (Γ.rot (Γ.rot d₀)) (Γ.rot d₀) = Γ.rot (Γ.rot d₀) :=
    Equiv.swap_apply_left _ _
  have hs2 : Equiv.swap (Γ.rot d₀) (Γ.rot (Γ.rot d₀)) (Γ.rot (Γ.rot d₀)) = Γ.rot d₀ :=
    Equiv.swap_apply_right _ _
  have key : ∀ d, Γ.vertexTerm (k ∘ Equiv.swap (Γ.rot d₀) (Γ.rot (Γ.rot d₀))) d =
      (if d = d₀ ∨ d = Γ.rot d₀ ∨ d = Γ.rot (Γ.rot d₀) then -1 else 1) * Γ.vertexTerm k d := by
    intro d
    unfold vertexTerm
    simp only [Function.comp_apply]
    by_cases h0 : d = d₀
    · subst h0
      rw [if_pos (Or.inl rfl), hs0, hs1, hs2, leviCivita_swap₂₃, neg_one_mul]
    by_cases h1 : d = Γ.rot d₀
    · subst h1
      rw [if_pos (Or.inr (Or.inl rfl)), hs1, hs2, Γ.rot_rot_rot, hs0, leviCivita_swap₁₂,
        neg_one_mul]
    by_cases h2 : d = Γ.rot (Γ.rot d₀)
    · subst h2
      rw [if_pos (Or.inr (Or.inr rfl)), hs2, Γ.rot_rot_rot, hs0, hs1, leviCivita_swap₁₃,
        neg_one_mul]
    · have hr0 : Γ.rot d ≠ d₀ := fun h => h2 (by rw [← h, Γ.rot_rot_rot])
      have hr1 : Γ.rot d ≠ Γ.rot d₀ := fun h => h0 (Γ.rot.injective h)
      have hr2 : Γ.rot d ≠ Γ.rot (Γ.rot d₀) := fun h => h1 (Γ.rot.injective h)
      have hrr1 : Γ.rot (Γ.rot d) ≠ Γ.rot d₀ := fun h => hr0 (Γ.rot.injective h)
      have hrr2 : Γ.rot (Γ.rot d) ≠ Γ.rot (Γ.rot d₀) := fun h => hr1 (Γ.rot.injective h)
      rw [if_neg (by tauto), Equiv.swap_apply_of_ne_of_ne h1 h2,
        Equiv.swap_apply_of_ne_of_ne hr1 hr2, Equiv.swap_apply_of_ne_of_ne hrr1 hrr2, one_mul]
  have hcard : (Finset.univ.filter fun d : E × Bool =>
      d = d₀ ∨ d = Γ.rot d₀ ∨ d = Γ.rot (Γ.rot d₀)).card = 3 := by
    have : (Finset.univ.filter fun d : E × Bool =>
        d = d₀ ∨ d = Γ.rot d₀ ∨ d = Γ.rot (Γ.rot d₀)) = {d₀, Γ.rot d₀, Γ.rot (Γ.rot d₀)} := by
      ext d
      simp
    rw [this, Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  unfold penroseTerm
  rw [Finset.prod_congr rfl fun d _ => key d, Finset.prod_mul_distrib, Finset.prod_ite,
    Finset.prod_const, Finset.prod_const_one, mul_one, hcard]
  norm_num

/-- Reversing the cyclic order at a vertex changes the sign of the weight: the antisymmetry
relation. -/
theorem penrose_reverseAt (d : E × Bool) : (Γ.reverseAt d).penrose = -Γ.penrose := by
  unfold reverseAt
  rw [penrose_reattach, penrose, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun c _ => Γ.penroseTerm_comp_swap d _

/-! ### The IHX relation -/

/-- The three half-edges at the vertex of the half-edge `x`. -/
def star (x : E × Bool) : Finset (E × Bool) :=
  {x, Γ.rot x, Γ.rot (Γ.rot x)}

omit [Fintype E] in
/-- The three factors of a vertex multiply to the factor of the vertex. -/
theorem prod_star (k : E × Bool → Fin 3) (x : E × Bool) :
    ∏ d ∈ Γ.star x, Γ.vertexTerm k d = Γ.vertexTerm k x := by
  unfold star
  rw [Finset.prod_insert (by simp [(Γ.rot_ne x).symm, (Γ.rot_rot_ne x).symm]),
    Finset.prod_insert (by simp [(Γ.rot_ne (Γ.rot x)).symm]), Finset.prod_singleton,
    Γ.vertexTerm_rot, Γ.vertexTerm_rot, Γ.vertexTerm_rot, ← mul_assoc]
  exact leviCivita_mul_self_mul_self _ _ _

omit [Fintype E] in
/-- The half-edges at a vertex are closed under the rotation. -/
theorem rot_mem_star {d x : E × Bool} : Γ.rot d ∈ Γ.star x ↔ d ∈ Γ.star x := by
  simp only [star, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h | h)
    · exact Or.inr (Or.inr (by rw [← h, Γ.rot_rot_rot]))
    · exact Or.inl (Γ.rot.injective h)
    · exact Or.inr (Or.inl (Γ.rot.injective h))
  · rintro (h | h | h)
    · exact Or.inr (Or.inl (by rw [h]))
    · exact Or.inr (Or.inr (by rw [h]))
    · exact Or.inl (by rw [h, Γ.rot_rot_rot])

/-- The weight of a colouring splits into the factors of two different vertices and the
factors of the other vertices. -/
theorem penroseTerm_eq_mul (k : E × Bool → Fin 3) (u v : E × Bool)
    (h : Disjoint (Γ.star u) (Γ.star v)) :
    Γ.penroseTerm k = Γ.vertexTerm k u * Γ.vertexTerm k v *
      ∏ d ∈ (Γ.star u ∪ Γ.star v)ᶜ, Γ.vertexTerm k d := by
  unfold penroseTerm
  rw [← Finset.prod_mul_prod_compl (Γ.star u ∪ Γ.star v), Finset.prod_union h, prod_star,
    prod_star]

/-- The factors of the vertices other than those of `u` and `v` depend only on the colours of
the half-edges at these other vertices. -/
theorem prod_compl_congr (k k' : E × Bool → Fin 3) (u v : E × Bool)
    (hk : ∀ d, d ∉ Γ.star u ∪ Γ.star v → k' d = k d) :
    ∏ d ∈ (Γ.star u ∪ Γ.star v)ᶜ, Γ.vertexTerm k' d =
      ∏ d ∈ (Γ.star u ∪ Γ.star v)ᶜ, Γ.vertexTerm k d := by
  refine Finset.prod_congr rfl fun d hd => ?_
  rw [Finset.mem_compl] at hd
  have h1 : Γ.rot d ∉ Γ.star u ∪ Γ.star v := by
    simpa only [Finset.mem_union, rot_mem_star] using hd
  have h2 : Γ.rot (Γ.rot d) ∉ Γ.star u ∪ Γ.star v := by
    simpa only [Finset.mem_union, rot_mem_star] using hd
  unfold vertexTerm
  rw [hk d hd, hk _ h1, hk _ h2]

/-- The local form of the IHX relation for a colouring of the half-edges: the three weights
differ only in the factors of the two vertices of the edge. -/
theorem penroseTerm_ihx_local (k : E × Bool → Fin 3) (u v a b c e : E × Bool)
    (ha : Γ.rot u = a) (hb : Γ.rot a = b) (hc : Γ.rot v = c) (he : Γ.rot c = e)
    (hne : ¬Γ.rot.SameCycle u v) :
    Γ.penroseTerm k - Γ.penroseTerm (k ∘ (Equiv.swap a b * Equiv.swap b c * Equiv.swap c e)) +
        Γ.penroseTerm (k ∘ (Equiv.swap b c * Equiv.swap c e)) =
      (leviCivita (k u) (k a) (k b) * leviCivita (k v) (k c) (k e) -
        leviCivita (k u) (k b) (k c) * leviCivita (k v) (k e) (k a) +
        leviCivita (k u) (k a) (k c) * leviCivita (k v) (k e) (k b)) *
      ∏ d ∈ (Γ.star u ∪ Γ.star v)ᶜ, Γ.vertexTerm k d := by
  have su : Γ.rot.SameCycle u u := Equiv.Perm.SameCycle.refl _ _
  have sa : Γ.rot.SameCycle u a := by
    rw [← ha]
    exact Equiv.Perm.sameCycle_apply_right.2 su
  have sb : Γ.rot.SameCycle u b := by
    rw [← hb]
    exact Equiv.Perm.sameCycle_apply_right.2 sa
  have sv : Γ.rot.SameCycle v v := Equiv.Perm.SameCycle.refl _ _
  have sc : Γ.rot.SameCycle v c := by
    rw [← hc]
    exact Equiv.Perm.sameCycle_apply_right.2 sv
  have se : Γ.rot.SameCycle v e := by
    rw [← he]
    exact Equiv.Perm.sameCycle_apply_right.2 sc
  have cross : ∀ x y, Γ.rot.SameCycle u x → Γ.rot.SameCycle v y → x ≠ y := by
    intro x y hx hy hxy
    refine hne (hx.trans ?_)
    rw [hxy]
    exact hy.symm
  have hua : u ≠ a := by
    rw [← ha]
    exact (Γ.rot_ne u).symm
  have hub : u ≠ b := by
    rw [← hb, ← ha]
    exact (Γ.rot_rot_ne u).symm
  have hab : a ≠ b := by
    rw [← hb]
    exact (Γ.rot_ne a).symm
  have hvc : v ≠ c := by
    rw [← hc]
    exact (Γ.rot_ne v).symm
  have hve : v ≠ e := by
    rw [← he, ← hc]
    exact (Γ.rot_rot_ne v).symm
  have hce : c ≠ e := by
    rw [← he]
    exact (Γ.rot_ne c).symm
  have huv : u ≠ v := cross _ _ su sv
  have huc : u ≠ c := cross _ _ su sc
  have hue : u ≠ e := cross _ _ su se
  have hav : a ≠ v := cross _ _ sa sv
  have hac : a ≠ c := cross _ _ sa sc
  have hae : a ≠ e := cross _ _ sa se
  have hbv : b ≠ v := cross _ _ sb sv
  have hbc : b ≠ c := cross _ _ sb sc
  have hbe : b ≠ e := cross _ _ sb se
  have hstu : Γ.star u = {u, a, b} := by
    unfold star
    rw [ha, hb]
  have hstv : Γ.star v = {v, c, e} := by
    unfold star
    rw [hc, he]
  have hdisj : Disjoint (Γ.star u) (Γ.star v) := by
    rw [hstu, hstv, Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
    rcases hx with rfl | rfl | rfl <;> rcases hx' with h | h | h <;>
      first
      | exact huv h | exact huc h | exact hue h | exact hav h | exact hac h | exact hae h
      | exact hbv h | exact hbc h | exact hbe h
  -- the two permutations on the six half-edges
  have hHu : (Equiv.swap a b * Equiv.swap b c * Equiv.swap c e) u = u := by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne huc hue,
      Equiv.swap_apply_of_ne_of_ne hub huc, Equiv.swap_apply_of_ne_of_ne hua hub]
  have hHa : (Equiv.swap a b * Equiv.swap b c * Equiv.swap c e) a = b := by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hac hae,
      Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left]
  have hHb : (Equiv.swap a b * Equiv.swap b c * Equiv.swap c e) b = c := by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hbc hbe,
      Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
  have hHv : (Equiv.swap a b * Equiv.swap b c * Equiv.swap c e) v = v := by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hvc hve,
      Equiv.swap_apply_of_ne_of_ne hbv.symm hvc, Equiv.swap_apply_of_ne_of_ne hav.symm hbv.symm]
  have hHc : (Equiv.swap a b * Equiv.swap b c * Equiv.swap c e) c = e := by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hbe.symm hce.symm,
      Equiv.swap_apply_of_ne_of_ne hae.symm hbe.symm]
  have hHe : (Equiv.swap a b * Equiv.swap b c * Equiv.swap c e) e = a := by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
      Equiv.swap_apply_right, Equiv.swap_apply_right]
  have hXu : (Equiv.swap b c * Equiv.swap c e) u = u := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne huc hue,
      Equiv.swap_apply_of_ne_of_ne hub huc]
  have hXa : (Equiv.swap b c * Equiv.swap c e) a = a := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hac hae,
      Equiv.swap_apply_of_ne_of_ne hab hac]
  have hXb : (Equiv.swap b c * Equiv.swap c e) b = c := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hbc hbe, Equiv.swap_apply_left]
  have hXv : (Equiv.swap b c * Equiv.swap c e) v = v := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hvc hve,
      Equiv.swap_apply_of_ne_of_ne hbv.symm hvc]
  have hXc : (Equiv.swap b c * Equiv.swap c e) c = e := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hbe.symm hce.symm]
  have hXe : (Equiv.swap b c * Equiv.swap c e) e = b := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_right]
  have hfix : ∀ d, d ∉ Γ.star u ∪ Γ.star v → d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ d ≠ e := by
    intro d hd
    rw [hstu, hstv] at hd
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hd
    exact ⟨hd.1.2.1, hd.1.2.2, hd.2.2.1, hd.2.2.2⟩
  have hfixH : ∀ d, d ∉ Γ.star u ∪ Γ.star v →
      (k ∘ (Equiv.swap a b * Equiv.swap b c * Equiv.swap c e)) d = k d := by
    intro d hd
    obtain ⟨h1, h2, h3, h4⟩ := hfix d hd
    rw [Function.comp_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne h3 h4, Equiv.swap_apply_of_ne_of_ne h2 h3,
      Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hfixX : ∀ d, d ∉ Γ.star u ∪ Γ.star v →
      (k ∘ (Equiv.swap b c * Equiv.swap c e)) d = k d := by
    intro d hd
    obtain ⟨h1, h2, h3, h4⟩ := hfix d hd
    rw [Function.comp_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h3 h4,
      Equiv.swap_apply_of_ne_of_ne h2 h3]
  have e1 : Γ.vertexTerm k u = leviCivita (k u) (k a) (k b) := by
    unfold vertexTerm
    rw [ha, hb]
  have e2 : Γ.vertexTerm k v = leviCivita (k v) (k c) (k e) := by
    unfold vertexTerm
    rw [hc, he]
  have e3 : Γ.vertexTerm (k ∘ (Equiv.swap a b * Equiv.swap b c * Equiv.swap c e)) u =
      leviCivita (k u) (k b) (k c) := by
    unfold vertexTerm
    rw [ha, hb, Function.comp_apply, Function.comp_apply, Function.comp_apply, hHu, hHa, hHb]
  have e4 : Γ.vertexTerm (k ∘ (Equiv.swap a b * Equiv.swap b c * Equiv.swap c e)) v =
      leviCivita (k v) (k e) (k a) := by
    unfold vertexTerm
    rw [hc, he, Function.comp_apply, Function.comp_apply, Function.comp_apply, hHv, hHc, hHe]
  have e5 : Γ.vertexTerm (k ∘ (Equiv.swap b c * Equiv.swap c e)) u =
      leviCivita (k u) (k a) (k c) := by
    unfold vertexTerm
    rw [ha, hb, Function.comp_apply, Function.comp_apply, Function.comp_apply, hXu, hXa, hXb]
  have e6 : Γ.vertexTerm (k ∘ (Equiv.swap b c * Equiv.swap c e)) v =
      leviCivita (k v) (k e) (k b) := by
    unfold vertexTerm
    rw [hc, he, Function.comp_apply, Function.comp_apply, Function.comp_apply, hXv, hXc, hXe]
  rw [Γ.penroseTerm_eq_mul k u v hdisj, Γ.penroseTerm_eq_mul _ u v hdisj,
    Γ.penroseTerm_eq_mul (k ∘ (Equiv.swap b c * Equiv.swap c e)) u v hdisj,
    Γ.prod_compl_congr k _ u v hfixH, Γ.prod_compl_congr k _ u v hfixX, e1, e2, e3, e4, e5, e6]
  ring

/-- Adding `j` to the colour of the edge `e₀` of a colouring of the edges. -/
def recolour (e₀ : E) (j : Fin 3) : (E → Fin 3) ≃ (E → Fin 3) where
  toFun col i := if i = e₀ then col i + j else col i
  invFun col i := if i = e₀ then col i - j else col i
  left_inv col := by
    funext i
    by_cases h : i = e₀ <;> simp [h]
  right_inv col := by
    funext i
    by_cases h : i = e₀ <;> simp [h]

omit [Fintype E] in
/-- Recolouring at the edge `e₀` by `j` adds `j` to the colour of `e₀` and leaves the colours of the
other edges unchanged. -/
theorem recolour_apply (e₀ : E) (j : Fin 3) (col : E → Fin 3) (i : E) :
    recolour e₀ j col i = if i = e₀ then col i + j else col i :=
  rfl

omit [Fintype E] [DecidableEq E] in
/-- A half-edge of the edge of `u` is `u` or the other half-edge of that edge. -/
theorem eq_or_eq_otherEnd_of_fst_eq {d u : E × Bool} (h : d.1 = u.1) :
    d = u ∨ d = otherEnd u := by
  rcases d with ⟨e, b⟩
  rcases u with ⟨e', b'⟩
  cases h
  cases b <;> cases b' <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- The sum over the edge colourings of the local form of the IHX relation vanishes: summing
over the colour of the edge gives the Jacobi identity. -/
theorem sum_penroseTerm_ihx (u v a b c e : E × Bool) (hv : v = otherEnd u)
    (ha : Γ.rot u = a) (hb : Γ.rot a = b) (hc : Γ.rot v = c) (he : Γ.rot c = e)
    (hne : ¬Γ.rot.SameCycle u v) :
    ∑ col : E → Fin 3, (Γ.penroseTerm (fun d => col d.1) -
      Γ.penroseTerm ((fun d => col d.1) ∘ (Equiv.swap a b * Equiv.swap b c * Equiv.swap c e)) +
      Γ.penroseTerm ((fun d => col d.1) ∘ (Equiv.swap b c * Equiv.swap c e))) = 0 := by
  have hv1 : v.1 = u.1 := by
    rw [hv]
    rfl
  have hedge : ∀ x : E × Bool, x ≠ u → x ≠ v → x.1 ≠ u.1 := by
    intro x h1 h2 h
    rcases eq_or_eq_otherEnd_of_fst_eq h with h' | h'
    · exact h1 h'
    · exact h2 (by rw [hv, h'])
  have su : Γ.rot.SameCycle u u := Equiv.Perm.SameCycle.refl _ _
  have sa : Γ.rot.SameCycle u a := by
    rw [← ha]
    exact Equiv.Perm.sameCycle_apply_right.2 su
  have sb : Γ.rot.SameCycle u b := by
    rw [← hb]
    exact Equiv.Perm.sameCycle_apply_right.2 sa
  have sv : Γ.rot.SameCycle v v := Equiv.Perm.SameCycle.refl _ _
  have sc : Γ.rot.SameCycle v c := by
    rw [← hc]
    exact Equiv.Perm.sameCycle_apply_right.2 sv
  have se : Γ.rot.SameCycle v e := by
    rw [← he]
    exact Equiv.Perm.sameCycle_apply_right.2 sc
  have cross : ∀ x y, Γ.rot.SameCycle u x → Γ.rot.SameCycle v y → x ≠ y := by
    intro x y hx hy hxy
    refine hne (hx.trans ?_)
    rw [hxy]
    exact hy.symm
  have ha1 : a.1 ≠ u.1 := by
    refine hedge a ?_ (cross _ _ sa sv)
    rw [← ha]
    exact Γ.rot_ne u
  have hb1 : b.1 ≠ u.1 := by
    refine hedge b ?_ (cross _ _ sb sv)
    rw [← hb, ← ha]
    exact Γ.rot_rot_ne u
  have hc1 : c.1 ≠ u.1 := by
    refine hedge c (cross _ _ su sc).symm ?_
    rw [← hc]
    exact Γ.rot_ne v
  have he1 : e.1 ≠ u.1 := by
    refine hedge e (cross _ _ su se).symm ?_
    rw [← he, ← hc]
    exact Γ.rot_rot_ne v
  have hcompl : ∀ x, x ∉ Γ.star u ∪ Γ.star v → x.1 ≠ u.1 := by
    intro x hx
    refine hedge x ?_ ?_
    · rintro rfl
      exact hx (Finset.mem_union_left _ (by simp [star]))
    · rintro rfl
      exact hx (Finset.mem_union_right _ (by simp [star]))
  obtain ⟨F, hF⟩ : ∃ F : (E → Fin 3) → ℤ, ∀ col, F col = Γ.penroseTerm (fun d => col d.1) -
      Γ.penroseTerm ((fun d => col d.1) ∘ (Equiv.swap a b * Equiv.swap b c * Equiv.swap c e)) +
      Γ.penroseTerm ((fun d => col d.1) ∘ (Equiv.swap b c * Equiv.swap c e)) :=
    ⟨_, fun _ => rfl⟩
  have hloc : ∀ col : E → Fin 3, ∑ j : Fin 3, F (recolour u.1 j col) = 0 := by
    intro col
    have hj : ∀ j : Fin 3, F (recolour u.1 j col) =
        (leviCivita (col u.1 + j) (col a.1) (col b.1) *
            leviCivita (col u.1 + j) (col c.1) (col e.1) -
          leviCivita (col u.1 + j) (col b.1) (col c.1) *
            leviCivita (col u.1 + j) (col e.1) (col a.1) +
          leviCivita (col u.1 + j) (col a.1) (col c.1) *
            leviCivita (col u.1 + j) (col e.1) (col b.1)) *
        ∏ d ∈ (Γ.star u ∪ Γ.star v)ᶜ, Γ.vertexTerm (fun d => col d.1) d := by
      intro j
      rw [hF, Γ.penroseTerm_ihx_local _ u v a b c e ha hb hc he hne,
        Γ.prod_compl_congr (fun d => col d.1) (fun d => recolour u.1 j col d.1) u v
          (fun x hx => by rw [recolour_apply, if_neg (hcompl x hx)])]
      rw [hv1, recolour_apply, recolour_apply, recolour_apply, recolour_apply, recolour_apply,
        if_pos rfl, if_neg ha1, if_neg hb1, if_neg hc1, if_neg he1]
    rw [Finset.sum_congr rfl fun j _ => hj j, ← Finset.sum_mul, leviCivita_jacobi, zero_mul]
  have h3 : ∑ _j : Fin 3, ∑ col : E → Fin 3, F col = 0 := by
    calc ∑ _j : Fin 3, ∑ col : E → Fin 3, F col
        = ∑ j : Fin 3, ∑ col : E → Fin 3, F (recolour u.1 j col) :=
          Finset.sum_congr rfl fun j _ => ((recolour u.1 j).sum_comp F).symm
      _ = ∑ col : E → Fin 3, ∑ j : Fin 3, F (recolour u.1 j col) := Finset.sum_comm
      _ = 0 := Finset.sum_eq_zero fun col _ => hloc col
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  rw [Finset.sum_congr rfl fun col _ => (hF col).symm]
  exact (mul_eq_zero.mp h3).resolve_left (by norm_num)

/-- The weights of a graph and of the graphs `H` and `X` of the IHX relation at an edge with
ends at two different vertices satisfy `I - H + X = 0`. -/
theorem penrose_ihx (d : E × Bool) (hne : ¬Γ.rot.SameCycle d (otherEnd d)) :
    Γ.penrose - (Γ.ihxH d).penrose + (Γ.ihxX d).penrose = 0 := by
  unfold ihxH ihxX
  rw [penrose_reattach, penrose_reattach, penrose, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Γ.sum_penroseTerm_ihx d (otherEnd d) _ _ _ _ rfl rfl rfl rfl rfl hne

end TrivalentRibbonGraph

/-! ### Isomorphic graphs -/

section Iso

variable {E E' : Type*}

/-- A bijection of the half-edges that respects the edges sends the half-edges of an edge to
half-edges of one edge. -/
theorem fst_apply_eq (f : E × Bool ≃ E' × Bool) (hf : ∀ d, f (otherEnd d) = otherEnd (f d))
    (d : E × Bool) : (f d).1 = (f (d.1, false)).1 := by
  rcases d with ⟨e, b⟩
  cases b
  · rfl
  · change (f (otherEnd (e, false))).1 = _
    rw [hf]
    rfl

/-- The bijection of the edges given by a bijection of the half-edges that respects the
edges. -/
def edgeEquiv (f : E × Bool ≃ E' × Bool) (hf : ∀ d, f (otherEnd d) = otherEnd (f d)) :
    E ≃ E' where
  toFun e := (f (e, false)).1
  invFun e' := (f.symm (e', false)).1
  left_inv e := by
    have hf' : ∀ d', f.symm (otherEnd d') = otherEnd (f.symm d') := fun d' =>
      (Equiv.symm_apply_eq f).2 (by rw [hf, Equiv.apply_symm_apply])
    change (f.symm ((f (e, false)).1, false)).1 = e
    rw [← fst_apply_eq f.symm hf' (f (e, false)), Equiv.symm_apply_apply]
  right_inv e' := by
    change (f ((f.symm (e', false)).1, false)).1 = e'
    rw [← fst_apply_eq f hf (f.symm (e', false)), Equiv.apply_symm_apply]

variable [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']

/-- Isomorphic trivalent ribbon graphs have the same weight. -/
theorem TrivalentRibbonGraph.penrose_eq_of_equiv (Γ : TrivalentRibbonGraph E)
    (Γ' : TrivalentRibbonGraph E') (f : E × Bool ≃ E' × Bool)
    (hf : ∀ d, f (otherEnd d) = otherEnd (f d)) (hrot : ∀ d, f (Γ.rot d) = Γ'.rot (f d)) :
    Γ.penrose = Γ'.penrose := by
  unfold TrivalentRibbonGraph.penrose
  refine Fintype.sum_equiv ((edgeEquiv f hf).arrowCongr (Equiv.refl (Fin 3))) _ _ fun col => ?_
  unfold TrivalentRibbonGraph.penroseTerm
  refine Fintype.prod_equiv f _ _ fun d => ?_
  have key : ∀ x : E × Bool,
      ((edgeEquiv f hf).arrowCongr (Equiv.refl (Fin 3)) col) (f x).1 = col x.1 := by
    intro x
    change col ((edgeEquiv f hf).symm (f x).1) = col x.1
    congr 1
    rw [Equiv.symm_apply_eq]
    exact fst_apply_eq f hf x
  change leviCivita (col d.1) (col (Γ.rot d).1) (col (Γ.rot (Γ.rot d)).1) =
    leviCivita (((edgeEquiv f hf).arrowCongr (Equiv.refl (Fin 3)) col) (f d).1)
      (((edgeEquiv f hf).arrowCongr (Equiv.refl (Fin 3)) col) (Γ'.rot (f d)).1)
      (((edgeEquiv f hf).arrowCongr (Equiv.refl (Fin 3)) col) (Γ'.rot (Γ'.rot (f d))).1)
  rw [← hrot, ← hrot, key, key, key]

end Iso

/-! ### The graphs with two vertices -/

namespace TrivalentRibbonGraph

/-- The weight of the planar theta graph. -/
theorem penrose_planarTheta : planarTheta.penrose = -6 := by
  decide

/-- The weight of the twisted theta graph. -/
theorem penrose_twistedTheta : twistedTheta.penrose = 6 := by
  decide

/-- The weight of the dumbbell. -/
theorem penrose_dumbbell : dumbbell.penrose = 0 := by
  decide

end TrivalentRibbonGraph

end FockGoncharov
